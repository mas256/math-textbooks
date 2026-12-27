// 漸化式と積分の2つのページに同じ操作をして、画面の動きがそろっていることを確かめる。
const { chromium } = require('playwright');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const { localMathJax } = require('../../practice/tests/mathjax.cjs');
const integralURL = process.env.INTEGRAL_BASE_URL || (process.env.RECURRENCE_TEST_ORIGIN || 'http://127.0.0.1:8787') + '/integral/';

const PAGES = [
  {name: 'recurrence', url: new URL('../recurrence/', integralURL).href, levels: [1,1,2,2,3,3,3,4,4,4,5,5,6,6], hex: false},
  {name: 'integral', url: integralURL, levels: [1,1,2,2,3,3,3,3,4,4,4,4,5,5], hex: true},
];
const ACTIONS = ['ヒント','答え','Equashare','TeX','リンク'];

(async () => {
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || process.env.PLAYWRIGHT_CHROMIUM_EXECUTABLE_PATH});
  try {
    for (const target of PAGES) await check(browser, target);  // 順に：クリップボードは共有される
    console.log('Both generators share one UI: five actions, links, hints, 14-question batches, restored URLs, filters and 390px layout.');
  } finally {
    await browser.close();
  }
})().catch(error => { console.error(error); process.exit(1); });

async function check(browser, {name, url, levels}) {
  const context = await browser.newContext({viewport: {width: 1280, height: 900}, serviceWorkers: 'block',
    permissions: ['clipboard-read', 'clipboard-write']});
  await localMathJax(context);
  const page = await context.newPage();
  page.setDefaultTimeout(30000);
  const errors = [];
  page.on('pageerror', error => errors.push(error.message));
  const label = text => `${name}: ${text}`;
  const clipboard = () => page.evaluate(() => navigator.clipboard.readText());
  const problemLink = id => url + '?problem=' + id;
  const shownId = async () => new URL(page.url()).searchParams.get('problem');
  const ids = () => page.locator('.batch-question').evaluateAll(cards => cards.map(card => card.dataset.problemId));
  const ready = async () => {
    await page.waitForFunction(() => document.querySelector('.exercise').getAttribute('aria-busy') === 'false'
      && !document.querySelector('#generate-batch').disabled);
    await page.waitForFunction(() => document.querySelector('#problem-content mjx-container'));
  };
  const noErrors = async () => assert.equal(await page.locator('mjx-merror,[data-mml-node="merror"],[data-mjx-error]').count(), 0, label('math'));
  const noOverflow = async text => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), label(text));
  const texts = selector => page.locator(selector).evaluateAll(nodes => nodes.filter(n => n.offsetParent).map(n => n.textContent));
  async function showHints(button, box) {
    for (let i = 0; i < 12 && !await button.isDisabled(); i++) {
      await button.click();
      if (!await button.isDisabled()) assert.equal(await button.textContent(), '次のヒント', label('next hint'));
    }
    assert.equal(await button.textContent(), 'ヒント表示済み', label('hints'));
    assert.ok(await box.isVisible(), label('hint box'));
  }
  async function copy(button, expected) {
    const before = await button.textContent();
    await button.click();
    await page.waitForFunction(() => document.querySelector('#action-status').textContent === 'リンクをコピーしました');
    assert.equal(await button.textContent(), 'コピーしました', label('copied'));
    assert.equal(await clipboard(), expected, label('copied URL'));
    return before;
  }
  async function equashare(button, id) {
    const [request, popup] = await Promise.all([
      context.waitForEvent('request', r => r.url().includes('/equashare/?prefill=')),
      page.waitForEvent('popup'), button.click()]);
    const source = new URL(request.url()).searchParams.get('prefill');
    assert.ok(source.startsWith(`\\text{問題 ${id.toUpperCase()}（Lv`), label('Equashare ' + source));
    assert.ok(source.split('\n').length >= 3, label('Equashare lines'));
    await popup.close();
  }
  async function download(button, id) {
    const [file] = await Promise.all([page.waitForEvent('download'), button.click()]);
    assert.equal(file.suggestedFilename(), `${name}-${id}.tex`);
    assert.ok(fs.readFileSync(await file.path(), 'utf8').includes('\\begin{document}'), label('TeX'));
  }

  // One question.
  await page.goto(url);
  await ready();
  assert.deepEqual(await texts('#single-actions button'), ACTIONS, label('actions'));
  assert.deepEqual(await texts('.export-bar button'), ['印刷'], label('bottom bar'));
  assert.equal(await page.locator('#problem-level').textContent(), 'Lv.2');
  const first = await shownId();
  await showHints(page.locator('#hint-button'), page.locator('#hints .hint'));
  await page.locator('#answer-button').click();
  await page.waitForFunction(() => document.querySelector('#answer-formula mjx-container'));
  for (const id of ['method-title', 'method-observation', 'solution-steps', 'answer-formula', 'revealed-family']) {
    assert.ok((await page.locator('#' + id).innerHTML()).trim(), label(id));
  }
  await download(page.locator('#download-tex'), first);
  await equashare(page.locator('#open-equashare'), first);
  await copy(page.locator('#copy-link'), problemLink(first));
  await page.locator('#copy-link', {hasText: /^リンク$/}).waitFor({timeout: 4000});
  await page.evaluate(() => { navigator.clipboard.writeText = () => Promise.reject(new Error('denied')); });
  await page.locator('#copy-link').click();
  assert.equal(await page.locator('.link-fallback').inputValue(), problemLink(first), label('fallback'));
  await noErrors();

  // A shared link opens that question.
  await page.goto(problemLink(first));
  await ready();
  assert.equal(await page.locator('#problem-id').textContent(), first.toUpperCase());
  assert.equal(await page.locator('#answer').isVisible(), false);

  // A batch of 14.
  await page.locator('#generate-batch').click();
  await page.waitForFunction(() => document.querySelectorAll('.batch-question').length === 14);
  await page.waitForFunction(() => !document.querySelector('#generate-batch').disabled);
  const cards = page.locator('.batch-question');
  const batch = await ids();
  assert.equal(new Set(batch).size, 14, label('unique'));
  assert.deepEqual(await cards.evaluateAll(all => all.map(card => Number(card.dataset.level))), levels, label('levels'));
  assert.deepEqual(await texts('.export-bar button'), ['この問題セットのリンクをコピー', '印刷'], label('set bar'));
  assert.equal(await page.locator('#single-actions').isVisible(), false);
  const shared = page.url();
  assert.equal(new URL(shared).searchParams.get('batch'), batch.join(','));
  for (let i = 0; i < 14; i++) {
    const card = cards.nth(i), button = action => card.locator(`[data-action="${action}"]`);
    assert.deepEqual(await card.locator('.question-actions button').allTextContents(), ACTIONS, label('card actions'));
    await showHints(button('hint'), card.locator('.question-hint'));
    await button('answer').click();
    await card.locator('.question-answer mjx-container').first().waitFor();
    await copy(button('link'), problemLink(batch[i]));
  }
  await download(cards.nth(3).locator('[data-action="tex"]'), batch[3]);
  await equashare(cards.nth(13).locator('[data-action="equashare"]'), batch[13]);
  await page.waitForTimeout(500);
  await noErrors();
  await copy(page.locator('#copy-set-link'), shared);
  await page.setViewportSize({width: 390, height: 844});
  await noOverflow('batch at 390px');
  await page.setViewportSize({width: 1280, height: 900});
  await page.goto(shared);
  await page.waitForFunction(() => document.querySelectorAll('.batch-question').length === 14);
  assert.deepEqual(await ids(), batch, label('restored batch'));
  await page.goto(problemLink(batch[13]));
  await ready();
  assert.equal(await cards.count(), 0);
  assert.equal(await page.locator('#problem-id').textContent(), batch[13].toUpperCase());

  // Levels, missing problems and the family filter.
  await page.goto(url + '?level=4');
  await ready();
  assert.equal(await page.locator('#problem-level').textContent(), 'Lv.4');
  await page.goto(url + '?problem=removed-problem');
  await ready();
  assert.equal(await page.locator('#action-status').textContent(), '指定された問題がないため、別の問題を表示しました。');
  await page.goto(url + '?batch=removed,problems');
  await ready();
  assert.equal(await page.locator('#action-status').textContent(), '指定されたまとめ問題を復元できないため、1問を表示しました。');
  const families = await page.locator('#family optgroup option').evaluateAll(all => all.map(o => o.value));
  let empty = null;
  for (const family of families) {
    await page.locator('#family').selectOption(family);
    for (let level = 1; level <= 5 && !empty; level++) {
      await page.locator(`[data-level="${level}"]`).click();
      if (await page.locator('#generate').isDisabled()) empty = family;
    }
    if (empty) break;
  }
  assert.ok(empty, label('an empty combination'));
  assert.equal(await page.locator('#selection-count').textContent(), 'この組合せの問題はまだありません');
  await page.locator('#all-levels').click();
  assert.equal(await page.locator('#generate').isDisabled(), false);
  // 1問しかない系統では同じ問題がまた出るので、URL から問題を消しておき、入るのを待つ。
  await page.evaluate(() => history.replaceState(null, '', location.pathname));
  await page.locator('#generate').click();
  await page.waitForFunction(() => new URL(location.href).searchParams.get('problem'));
  await page.setViewportSize({width: 390, height: 844});
  await page.locator('#answer-button').click();
  await page.waitForFunction(() => document.querySelector('#answer mjx-container'));
  await page.locator('.recipe-details:visible > summary').click();
  await noOverflow('question at 390px');
  await noErrors();

  if (name === 'integral') await checkRecipes(page, url, ready);
  assert.deepEqual(errors, [], label('page errors'));
  await context.close();
}

// Old #r= links and saved Recipe JSON.
async function checkRecipes(page, url, ready) {
  await page.setViewportSize({width: 1280, height: 900});
  await page.goto(url);
  await ready();
  const id = await page.locator('#problem-id').textContent();
  await page.locator('#recipe-details > summary').click();
  const [file] = await Promise.all([page.waitForEvent('download'), page.locator('#download-recipe').click()]);
  const recipe = fs.readFileSync(await file.path(), 'utf8');
  await page.goto(url + '?level=1');
  await ready();
  await page.goto('about:blank');
  await page.goto(url + '#r=' + Buffer.from(JSON.stringify(JSON.parse(recipe))).toString('base64url'));
  await ready();
  assert.equal(await page.locator('#problem-id').textContent(), id);
  assert.equal(page.url(), url + '?problem=' + id.toLowerCase());
  await page.locator('#generate').click();
  await page.locator('#replay-box > summary').click();
  await page.locator('#recipe-input').fill(recipe);
  await page.locator('#replay-button').click();
  await page.waitForFunction(id => document.querySelector('#problem-id').textContent === id, id);
  await page.locator('.about:not(#replay-box) > summary').click();
  assert.match(await page.locator('#history-count').textContent(), /出題の記録：[1-9]\d*問/);
  await page.locator('#clear-history').click();
  assert.equal(await page.locator('#history-count').textContent(), '出題の記録：0問');
}
