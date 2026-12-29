// The pages of the app. APP_URL is the test server (cargo run --example serve);
// with APP_CDP it attaches to the running app itself through WebView2.
const { chromium } = require('playwright');
const assert = require('node:assert/strict');
const cdp = process.env.APP_CDP;
const base = cdp ? 'http://app.localhost/' : process.env.APP_URL || 'http://127.0.0.1:8790/';
const shots = process.env.APP_SCREENSHOTS;

(async () => {
  const browser = cdp ? await chromium.connectOverCDP(cdp) : await chromium.launch();
  const context = cdp ? browser.contexts()[0] : await browser.newContext({viewport: {width: 1200, height: 820}});
  const page = cdp ? context.pages()[0] : await context.newPage();
  page.setDefaultTimeout(20000);
  const errors = [], outside = [];
  const watch = p => {
    p.on('pageerror', e => errors.push(`${p.url().slice(0, 90)} ${e.stack}`));
    p.on('console', m => { if (m.type() === 'error') errors.push(m.text()); });
    p.on('request', r => { if (!r.url().startsWith(base) && !/^(blob|data|about):/.test(r.url())) outside.push(r.url()); });
  };
  watch(page);
  const drawn = () => page.waitForFunction(() => {
    const boxes = [...document.querySelectorAll('#problem-content .math-block')];
    return boxes.length && boxes.every(b => b.querySelector('mjx-container'));
  });
  const id = () => page.locator('#problem-id').textContent();
  const statement = () => page.locator('#problem-content').evaluate(n => [...n.querySelectorAll('mjx-container path')].map(p => p.getAttribute('d')).join());
  const shot = async name => { if (shots) await page.screenshot({path: `${shots}/${name}.png`, fullPage: true}); };

  try {
  if (cdp) await page.waitForURL(base + 'recurrence/**');
  for (const [name, levels, title] of [['recurrence', 6, '漸化式'], ['integral', 5, '積分']]) {
    await page.goto(base + name + '/');
    await drawn();
    assert.equal(await page.title(), `${title}の問題生成 — 数学演習ラボ`);
    assert.equal(await page.locator('#math-warning').isVisible(), false);
    await page.waitForFunction(() => !document.getElementById('generate-batch').disabled);
    // Every level, with its hint and answer.
    for (let level = 1; level <= levels; level++) {
      await page.locator(`[data-level="${level}"]`).click();
      const before = await id();
      await page.locator('#generate').click();
      await page.waitForFunction(old => document.getElementById('problem-id').textContent !== old, before);
      await drawn();
      assert.equal(await page.locator('#problem-level').textContent(), `Lv.${level}`);
      const made = await id();
      assert.match(made, level === 6 ? /^L6-/ : name === 'integral' ? /^\d\d-\d\d-\d{3}$/ : /^\d\d-\d\d-\d{4,6}$/);
      await page.locator('#hint-button').click();
      await page.locator('#answer-button').click();
      await page.waitForFunction(() => document.querySelector('#answer .answer-formula mjx-container, #answer .solution-steps mjx-container'));
      assert.equal(await page.locator('mjx-merror,[data-mml-node="merror"]').count(), 0, made);
      if (level === 5) await shot(name);
      // The number opens the same problem again.
      const drawing = await statement();
      await page.locator('#open-id').fill(made);
      await page.locator('.open-form button').click();
      await page.waitForURL(url => url.searchParams.get('problem') === made);
      await page.waitForFunction(want => document.getElementById('problem-id').textContent === want, made);
      await drawn();
      assert.equal(await statement(), drawing, made);
    }
    // The set, and its numbers.
    await page.locator('#generate-batch').click();
    await page.waitForFunction(() => document.querySelectorAll('.batch-question').length === 14);
    await drawn();
    const ids = await page.locator('.batch-question').evaluateAll(cards => cards.map(c => c.dataset.problemId));
    assert.equal(new Set(ids).size, 14);
    await page.locator('#open-id').fill(ids.join(','));
    await page.locator('.open-form button').click();
    await page.waitForURL(url => url.searchParams.has('batch'));
    await page.waitForFunction(() => document.querySelectorAll('.batch-question').length === 14);
    assert.deepEqual(await page.locator('.batch-question').evaluateAll(cards => cards.map(c => c.dataset.problemId)), ids);
    if (name === 'recurrence') await shot('batch');
  }
  // A link of the web site opens the page it belongs to; an old id too.
  for (const [text, want] of [['https://mas256.github.io/math-textbooks/recurrence/?problem=82eddc196cab', '09-02-001'],
    ['https://mas256.github.io/math-textbooks/integral/?problem=45-05-003', '45-05-003']]) {
    await page.locator('#open-id').fill(text);
    await page.locator('.open-form button').click();
    await page.waitForFunction(id => document.getElementById('problem-id')?.textContent === id, want);
    await drawn();
  }
  // a wrong number is reported, and does not break the page
  await page.goto(base + 'recurrence/?problem=99-99-5000');
  await page.locator('#action-status').filter({hasText: '指定された問題がない'}).waitFor();
  // Copying gives the number, not an address.
  if (!cdp) await context.grantPermissions(['clipboard-read', 'clipboard-write']);
  await page.locator('#copy-link').click();
  await page.locator('#action-status').filter({hasText: '番号をコピーしました'}).waitFor();
  if (!cdp) {
    assert.equal(await page.evaluate(() => navigator.clipboard.readText()), await id());
    // The TeX file
    const saved = page.waitForEvent('download');
    await page.locator('#download-tex').click();
    assert.match((await saved).suggestedFilename(), /^recurrence-.*\.tex$/);
  }
  // Equashare opens in a second window with the problem in it.
  const opened = context.waitForEvent('page');
  await page.locator('#open-equashare').click();
  const equashare = await opened;
  watch(equashare);
  await equashare.waitForFunction(() => document.querySelector('#input')?.value.includes('問題') && document.querySelector('#preview svg'));
  if (shots) await equashare.screenshot({path: `${shots}/equashare.png`});
  // in the app this would leave the window without a page
  if (!cdp) await equashare.close();
  if (!cdp) for (const width of [360, 390]) {
    await page.setViewportSize({width, height: 700});
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), `overflow at ${width}`);
  }
  assert.deepEqual(outside, [], 'the app must not use the network');
  assert.deepEqual(errors.filter(e => !/status of 40[04]/.test(e)), []);
  console.log('App checks passed: both generators, every level, numbers, sets, site links, Equashare, no network');
  } catch (error) {
    console.error('at', page.url(), await id().catch(() => ''), errors);
    await shot('failure');
    throw error;
  }
  if (cdp) process.exit(0);
  await browser.close();
})().catch(error => { console.error(error); process.exit(1); });
