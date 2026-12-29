const { chromium } = require('playwright');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const { localMathJax } = require('../../practice/tests/mathjax.cjs');
const baseURL = process.env.RECURRENCE_BASE_URL || (process.env.RECURRENCE_TEST_ORIGIN || 'http://127.0.0.1:8787') + '/recurrence/';

(async () => {
  const {textbookText, mathTextParts, equashareSource, numberProblems} = await import('../model.mjs');
  fs.mkdirSync('recurrence/build',{recursive:true});
  const browser = await chromium.launch({executablePath:process.env.CHROMIUM_PATH || process.env.PLAYWRIGHT_CHROMIUM_EXECUTABLE_PATH});
  const page = await browser.newPage({viewport:{width:1440,height:1050},deviceScaleFactor:1,serviceWorkers:'block'});
  await localMathJax(page.context());
  const bank=numberProblems(JSON.parse(fs.readFileSync('recurrence/bank/problems.json','utf8')),
    JSON.parse(fs.readFileSync('recurrence/ids.json','utf8')));
  const authored=JSON.parse(fs.readFileSync('recurrence/authored/level6.json','utf8'));
  const families=[...new Set(bank.problems.map(p=>p.family))];
  // A family served only at Lv5 exercises the empty Lv1 filter.
  const lv5Only=families.find(f=>bank.problems.filter(p=>p.family===f).every(p=>p.level===5));
  assert.ok(lv5Only,'The bank needs a family that appears only at Lv5.');
  const statementMath=p=>1+p.statement.recurrences_tex.length;
  const first=bank.problems.find(p=>p.level===2);
  const errors=[];
  page.on('pageerror',e=>errors.push(e.message));
  await page.goto(baseURL+'?problem='+first.id);
  await page.locator('#bank-status').filter({hasText:'Lean検証済み'}).waitFor();
  await page.waitForFunction(n=>document.querySelectorAll('#problem-content mjx-container').length===n,statementMath(first));
  // Compare single math atoms: MathJax 4 may split a compound inline
  // expression into multiple SVGs to allow line breaking within prose.
  const sizing = await page.evaluate(async () => {
    const result = [];
    for (const tex of [String.raw`\frac{1}{2}`, String.raw`\sum_{k=1}^{n}`, String.raw`\int_0^1`]) {
      const inline = await MathJax.tex2svgPromise(tex, {display:false});
      const display = await MathJax.tex2svgPromise(tex, {display:true});
      const probe = document.createElement('p');
      probe.textContent = '前 \\(' + tex + '\\) 後';
      document.body.append(probe);
      await MathJax.typesetPromise([probe]);
      const actual = probe.querySelector('mjx-container');
      result.push({
        tex,
        inlineBox:inline.querySelector('svg').getAttribute('viewBox'),
        displayBox:display.querySelector('svg').getAttribute('viewBox'),
        actualBox:actual.querySelector('svg').getAttribute('viewBox'),
        inlinePlacement:actual.getAttribute('display'),
        prose:probe.firstChild.textContent + probe.lastChild.textContent,
        errors:probe.querySelectorAll('[data-mml-node="merror"],[data-mjx-error]').length,
      });
      MathJax.typesetClear([probe]);
      probe.remove();
    }
    return result;
  });
  for (const sample of sizing) {
    assert.equal(sample.errors,0,sample.tex);
    assert.equal(sample.inlineBox,sample.displayBox,'Display style: '+sample.tex);
    assert.equal(sample.actualBox,sample.displayBox,'Typeset prose: '+sample.tex);
    assert.equal(sample.inlinePlacement,null,'Inline placement: '+sample.tex);
    assert.equal(sample.prose,'前  後');
  }
  assert.equal(await page.locator('#answer').isVisible(),false);
  assert.equal(await page.locator('#problem-content').textContent().then(t=>t.includes('階比型')),false);
  assert.deepEqual(await page.locator('#single-actions button').allTextContents(),['ヒント','答え','Equashare','TeX','リンク']);
  async function checkEquasharePreview(editor,problem) {
    await editor.evaluate(source=>new Promise((resolve,reject)=>{
      const preview=document.querySelector('#preview');
      const timeout=setTimeout(()=>{observer.disconnect();reject(new Error('Equashare preview did not update'));},10000);
      const observer=new MutationObserver(()=>{
        observer.disconnect(); clearTimeout(timeout); resolve();
      });
      observer.observe(preview,{childList:true});
      const input=document.querySelector('#input');
      input.value=source; input.dispatchEvent(new Event('input',{bubbles:true}));
    }),equashareSource(problem));
    if (/フォント|[Ff]ont/.test(await editor.locator('#status').textContent())) {
      await editor.waitForFunction(()=>document.querySelector('#status').textContent==='');
    }
    assert.equal(await editor.locator('#status').textContent(),'','Equashare '+problem.id);
    assert.equal(await editor.locator('#preview [data-mml-node="merror"],#preview [data-mjx-error]').count(),0,problem.id);
  }
  async function openInEquashare(problem, button = page.locator('#open-equashare')) {
    const popup=page.waitForEvent('popup');
    await button.click();
    const editor=await popup;
    editor.on('pageerror',e=>errors.push(e.message));
    await editor.waitForFunction(source=>document.querySelector('#input')?.value===source,equashareSource(problem));
    await checkEquasharePreview(editor,problem);
    assert.equal(new URL(editor.url()).pathname,new URL('../equashare/',page.url()).pathname);
    assert.equal(new URL(editor.url()).search,'');
    assert.equal(await editor.evaluate(()=>window.opener),null);
    return editor;
  }
  const editor=await openInEquashare(first);
  // Render every exported problem using the distributed Equashare parser, including
  // cases environments, partial-sum definitions, fractions and positivity conditions.
  for (const problem of [...bank.problems, ...authored.problems]) {
    await checkEquasharePreview(editor,problem);
  }
  await editor.close();
  await page.screenshot({path:'recurrence/build/desktop.png',fullPage:true});
  await page.locator('#hint-button').click();
  assert.equal(await page.locator('.hint').count(),1);
  assert.ok((await page.locator('.hint').textContent()).startsWith('方針'));
  assert.equal(await page.locator('#hint-button').isDisabled(),true);
  assert.equal(await page.locator('#answer').isVisible(),false);
  await page.locator('#answer-button').click();
  await page.waitForFunction(()=>document.querySelector('#answer-formula mjx-container'));
  assert.equal(await page.locator('#answer').isVisible(),true);
  assert.equal(await page.locator('#method-observation').textContent(), '方針：'+textbookText(first.routes[0].hint));
  assert.equal(await page.locator('#method-choice').isVisible(),false);
  assert.ok((await page.locator('#score-info').textContent()).includes('登録済みの候補'));
  for (const alternate of await page.locator('.alternate').all()) {
    await alternate.locator('summary').click();
    assert.ok(!(await alternate.textContent()).includes('スコア')); 
    assert.ok((await alternate.textContent()).includes('方針：'));
  }
  await page.locator('#answer-button').click();
  assert.equal(await page.locator('#answer').isVisible(),false);
  assert.ok((await page.locator('#bank-status').textContent()).includes(`${bank.problems.length} 問 / Lean検証済み`));
  await page.locator('#family').selectOption(lv5Only);
  await page.locator('[data-level="1"]').click();
  assert.equal(await page.locator('#generate').isDisabled(),true);
  await page.locator('[data-level="5"]').click();
  await page.locator('#generate').click();
  assert.ok((await page.locator('#problem-level').textContent()).includes('5'));
  assert.equal(await page.locator('.exercise').count(),1);
  assert.equal(await page.locator('#answer').isVisible(),false);
  assert.equal(await page.locator('.hint').count(),0);
  const previousId=new URL(page.url()).searchParams.get('problem');
  await page.locator('#generate').click();
  assert.notEqual(new URL(page.url()).searchParams.get('problem'),previousId);
  assert.equal(await page.locator('.exercise').count(),1);
  await page.locator('#answer-button').click();
  await page.waitForFunction(()=>document.querySelector('#answer-formula mjx-container'));
  const downloadPromise=page.waitForEvent('download');
  await page.locator('#download-tex').click();
  const download=await downloadPromise;
  await download.saveAs('recurrence/build/example.tex');
  const exported=fs.readFileSync('recurrence/build/example.tex','utf8');
  assert.ok(exported.includes('\\section*{解答}'));
  assert.ok(exported.includes('{jsbook}'));
  assert.ok(exported.includes('\\begin{multicols*}{2}'));
  assert.ok(!exported.includes('スコア'));
  const current=bank.problems.find(p=>p.id===new URL(page.url()).searchParams.get('problem'));
  const answerEditor=await openInEquashare(current);
  assert.equal(await answerEditor.locator('#input').inputValue(),equashareSource(current));
  await answerEditor.close();
  await page.locator('#all-levels').click();
  await page.locator('#family').selectOption('all');
  assert.deepEqual(await page.locator('#family optgroup').first().locator('option').evaluateAll(o=>o.map(x=>x.value)).then(v=>v.sort()),[...families].sort());
  for(const family of families) {
    await page.locator('#family').selectOption(family);
    await page.locator('#generate').click();
    await page.locator('#answer-button').click();
    await page.waitForFunction(()=>document.querySelector('#answer-formula mjx-container'));
    assert.equal(await page.locator('mjx-merror,[data-mml-node="merror"]').count(),0,family);
  }
  const multiple=bank.problems.find(p=>p.routes.length>1);
  assert.ok(multiple,'The bank must exercise alternative-method comparisons.');
  await page.goto(baseURL+'?problem='+multiple.id);
  await page.waitForFunction(()=>!document.querySelector('#answer-button').disabled);
  await page.locator('#answer-button').click();
  assert.equal(await page.locator('.alternate').count(),Math.min(2,multiple.routes.length-1));
  for (const alternate of await page.locator('.alternate').all()) {
    await alternate.locator('summary').click();
    assert.ok(!(await alternate.textContent()).includes('スコア')); 
    assert.ok((await alternate.textContent()).includes('方針：'));
  }
  const formulas=[...new Set([...bank.problems.flatMap(p=>[...p.statement.initials_tex,...p.statement.recurrences_tex,p.answer_tex,
    ...p.routes.flatMap(r=>[r.hint,...r.steps].flatMap(text=>mathTextParts(textbookText(text)).filter(part=>part.type!=='text').map(part=>part.text))) ]),
    ...authored.problems.flatMap(p => [p.statement,p.hint,p.answer,...p.solution]
      .flatMap(text => mathTextParts(text).filter(part => part.type !== 'text').map(part => part.text)))])];
  const renderingErrors=await page.evaluate(async formulas=>{
    const errors=[];
    for(const tex of formulas) {
      try {
        const result=await MathJax.tex2svgPromise(tex,{display:true});
        if(result.querySelector('[data-mml-node="merror"],[data-mjx-error]')) errors.push(tex);
      } catch(e) { errors.push(tex+': '+e.message); }
    }
    return errors;
  },formulas);
  assert.deepEqual(renderingErrors,[],'Every statement, answer and registered route must render.');
  await page.locator('#generation-details summary').click();
  const summary=await page.locator('#generation-summary').textContent();
  assert.ok(summary.includes(`乱数の種 ${bank.seed}`),summary);
  for (const level of [1,2,3,4,5]) {
    assert.ok(summary.includes(`Lv.${level}：${bank.problems.filter(p=>p.level===level).length}問`),summary);
  }
  await page.setViewportSize({width:375,height:900});
  const widest=bank.problems.reduce((a,b)=>a.classification.metrics.nodes>b.classification.metrics.nodes?a:b);
  await page.goto(baseURL+'?problem='+widest.id);
  await page.waitForFunction(n=>document.querySelectorAll('#problem-content mjx-container').length===n,statementMath(widest));
  assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=window.innerWidth));
  await page.screenshot({path:'recurrence/build/mobile.png',fullPage:true});
  // On a phone the problem sits below the settings; generating must reveal it.
  await page.evaluate(()=>window.scrollTo(0,0));
  await page.locator('#generate').click();
  // The page end can stop the scroll a little short of the top.
  await page.waitForFunction(()=>{const top=document.querySelector('.exercise').getBoundingClientRect().top; return top>-2 && top<innerHeight/4;});
  assert.equal(await page.evaluate(()=>document.activeElement.id),'problem-title');
  // Long display equations break at operators instead of overflowing.
  const overflowing=await page.evaluate(()=>[...document.querySelectorAll('#problem-content .math-block')].filter(b=>b.scrollWidth>b.clientWidth+2).length);
  assert.equal(overflowing,0,'Problem equations fit the phone width');
  await page.locator('#answer-button').click();
  await page.waitForFunction(()=>document.querySelector('#answer-formula mjx-container'));
  await page.screenshot({path:'recurrence/build/mobile-answer.png',fullPage:true});
  assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=window.innerWidth));
  // Expanded explanations introduce longer equations than the statements.
  // Exercise the longest main explanation in every family on a phone.
  for (const family of families) {
    const examples=bank.problems.filter(p=>p.family===family);
    const longest=examples.reduce((a,b)=>a.routes[0].steps.join('').length>b.routes[0].steps.join('').length?a:b);
    await page.goto(baseURL+'?problem='+longest.id);
    await page.locator('#answer-button').waitFor({state:'visible'});
    await page.waitForFunction(()=>!document.querySelector('#answer-button').disabled);
    await page.locator('#answer-button').click();
    await page.waitForFunction(()=>document.querySelector('#answer-formula mjx-container'));
    assert.equal(await page.locator('mjx-merror,[data-mml-node="merror"]').count(),0,family);
    assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=window.innerWidth),'mobile '+family);
  }
  await checkAuthored(page, authored, openInEquashare);
  await checkBatch(page, [...bank.problems, ...authored.problems], openInEquashare, lv5Only);
  assert.deepEqual(errors,[]);
  console.log(`Browser checks passed: ${formulas.length} formulas, ${bank.problems.length + authored.problems.length} Equashare problems, every family, hints, filters, exports, comparison, mobile layout and 14-question batches.`);
  await browser.close();
})().catch(e=>{console.error(e);process.exit(1);});

async function checkAuthored(page, authored, openInEquashare) {
  await page.locator('#family').selectOption('all');
  await page.locator('#level-six').click();
  assert.ok((await page.locator('#selection-count').textContent()).includes('60 問'));
  await page.locator('#generate').click();
  assert.equal(await page.locator('#problem-level').textContent(), 'Lv.6');
  assert.ok(!(await page.locator('#bank-status').textContent()).includes('Lean検証済み'));
  assert.equal(await page.locator('#recipe-details').isVisible(), false);
  assert.equal(await page.locator('#authored-details').isVisible(), true);
  for (const category of authored.categories) {
    await page.locator('#family').selectOption('authored:' + category.id);
    await page.locator('#generate').click();
    const id = new URL(page.url()).searchParams.get('problem');
    assert.equal(authored.problems.find(p => p.id === id).category, category.id);
    await page.locator('#hint-button').click();
    assert.equal(await page.locator('.hint').count(), 1);
    await page.locator('#answer-button').click();
    await page.waitForFunction(() => document.querySelector('.authored-solution mjx-container'));
    assert.equal(await page.locator('#single-answer').isVisible(), false);
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth), category.id);
    assert.equal(await page.locator('mjx-merror,[data-mml-node="merror"]').count(), 0);
  }
  const shared = page.url();
  const event = page.waitForEvent('download');
  await page.locator('#download-tex').click();
  const download = await event;
  const tex = fs.readFileSync(await download.path(), 'utf8');
  assert.ok(tex.includes('（Lv6）') && tex.includes('方針・解答・解法'));
  const id = new URL(shared).searchParams.get('problem');
  const editor = await openInEquashare(authored.problems.find(p => p.id === id));
  await editor.close();
  await page.goto(shared);
  await page.waitForFunction(() => document.querySelector('#problem-level').textContent === 'Lv.6');
  await page.waitForFunction(() => document.querySelector('#problem-content mjx-container'));
  assert.equal(await page.locator('#problem-id').textContent(), id);
  assert.equal(await page.locator('#answer').isVisible(), false);
  await page.screenshot({path:'recurrence/build/level6-mobile.png',fullPage:true});
}

async function checkBatch(page, problems, openInEquashare, lv5Only) {
  const {texDocument} = await import('../model.mjs');
  await page.locator('#family').selectOption(lv5Only);
  await page.locator('[data-level="1"]').click();
  assert.equal(await page.locator('#generate').isDisabled(), true);
  await page.waitForFunction(() => !document.querySelector('#generate-batch').disabled);
  await page.locator('#generate-batch').click();
  await page.waitForFunction(() => document.querySelectorAll('.batch-question mjx-container').length >= 26);
  const questions = page.locator('.batch-question');
  assert.equal(await questions.count(), 14);
  assert.deepEqual(await questions.evaluateAll(cards => cards.map(card => Number(card.dataset.level))),
    [1,1,2,2,3,3,3,4,4,4,5,5,6,6]);
  const ids = await questions.evaluateAll(cards => cards.map(card => card.dataset.problemId));
  assert.equal(new Set(ids).size, 14);
  assert.equal(await page.locator('#answer').isVisible(), false);
  assert.equal(await page.locator('#recipe-details').isVisible(), false);
  assert.equal(await page.locator('#single-actions').isVisible(), false);
  assert.equal(await questions.locator('.question-actions button').count(), 70);
  assert.equal(await questions.locator('.question-hint:visible,.question-answer:visible').count(), 0);
  const first = questions.nth(0), second = questions.nth(1), fixed = questions.nth(13);
  const button = (card, action) => card.locator(`[data-action="${action}"]`);
  assert.deepEqual(await first.locator('.question-actions button').allTextContents(), ['ヒント','答え','Equashare','TeX','リンク']);
  assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
  await page.screenshot({path:'recurrence/build/batch-mobile.png',fullPage:true});
  const shared = page.url();
  async function checkDownload(card, index, withAnswer) {
    const event = page.waitForEvent('download');
    await button(card, 'tex').click();
    const download = await event;
    const tex = fs.readFileSync(await download.path(), 'utf8');
    assert.equal(download.suggestedFilename(), `recurrence-${ids[index]}.tex`);
    assert.equal(tex, texDocument(problems.find(p => p.id === ids[index]), withAnswer));
  }
  await checkDownload(first, 0, false);
  await button(first, 'hint').click();
  assert.equal(await first.locator('.question-hint').isVisible(), true);
  assert.equal(await questions.locator('.question-hint:visible').count(), 1);
  assert.equal(await questions.locator('.question-answer:visible').count(), 0);
  assert.equal(await button(first, 'hint').getAttribute('aria-expanded'), 'true');
  await button(second, 'answer').click();
  await second.locator('.question-answer mjx-container').first().waitFor();
  assert.equal(await first.locator('.question-answer').isVisible(), false);
  assert.equal(await first.locator('.question-hint').isVisible(), true);
  assert.equal(await questions.locator('.question-answer:visible').count(), 1);
  // Another question's open answer must not leak into this question's TeX.
  await checkDownload(first, 0, false);
  await checkDownload(second, 1, true);
  let editor = await openInEquashare(problems.find(p => p.id === ids[1]), button(second, 'equashare'));
  await editor.close();
  await button(fixed, 'answer').click();
  await fixed.locator('.question-answer mjx-container').first().waitFor();
  assert.equal(await questions.locator('.question-answer:visible').count(), 2);
  assert.equal(await fixed.locator('.solution-note a').count(), 1);
  await checkDownload(fixed, 13, true);
  editor = await openInEquashare(problems.find(p => p.id === ids[13]), button(fixed, 'equashare'));
  await editor.close();
  assert.equal(await page.locator('mjx-merror,[data-mml-node="merror"]').count(), 0);
  for (const width of [320,375,1440]) {
    await page.setViewportSize({width,height:900});
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth), `batch width ${width}`);
  }
  await page.screenshot({path:'recurrence/build/batch-controls-desktop.png',fullPage:true});
  await page.setViewportSize({width:375,height:900});
  await page.screenshot({path:'recurrence/build/batch-controls-mobile.png',fullPage:true});
  await page.emulateMedia({media:'print'});
  assert.equal(await page.locator('.controls').isVisible(), false);
  assert.equal(await page.locator('.batch-question:visible').count(), 14);
  assert.equal(await questions.locator('.question-actions:visible,.question-hint:visible').count(), 0);
  assert.equal(await questions.locator('.question-answer:visible').count(), 2);
  await page.emulateMedia({media:'screen'});
  assert.equal(await button(first, 'hint').isDisabled(), true);
  assert.equal(await button(first, 'hint').textContent(), 'ヒント表示済み');
  await button(second, 'answer').click();
  assert.equal(await second.locator('.question-answer').isVisible(), false);
  assert.equal(await fixed.locator('.question-answer').isVisible(), true);
  assert.equal(await button(second, 'answer').getAttribute('aria-expanded'), 'false');
  await checkDownload(second, 1, false);
  await button(second, 'answer').click();
  await second.locator('.question-answer mjx-container').first().waitFor();
  await checkDownload(second, 1, true);
  await page.locator('#generate-batch').click();
  const nextIds = await questions.evaluateAll(cards => cards.map(card => card.dataset.problemId));
  assert.ok(nextIds.every(id => !ids.includes(id)));
  assert.equal(await questions.locator('.question-hint:visible,.question-answer:visible').count(), 0);
  assert.equal(await page.locator('#answer').isVisible(), false);
  await page.goto(shared);
  await page.waitForFunction(() => document.querySelectorAll('.batch-question').length === 14);
  assert.deepEqual(await questions.evaluateAll(cards => cards.map(card => card.dataset.problemId)), ids);
  assert.equal(await questions.locator('.question-hint:visible,.question-answer:visible').count(), 0);
  await page.locator('#generate').click();
  assert.equal(await questions.count(), 0);
  assert.equal(await page.locator('#recipe-details').isVisible(), true);
  assert.equal(await page.locator('#single-actions').isVisible(), true);
  assert.equal(await page.locator('#open-equashare').isVisible(), true);
  assert.equal(await page.locator('#download-tex').isVisible(), true);
  await page.locator('#answer-button').click();
  assert.equal(await page.locator('#single-answer').isVisible(), true);
  assert.equal(await page.locator('#batch-answers').isVisible(), false);
  // An unavailable fixed bank must not yield a partial batch or break single practice.
  await page.route(/\/data\/level6\.json(\?|$)/, route => route.fulfill({status:503,body:''}));
  await page.goto(baseURL+'?batch=missing');
  await page.waitForFunction(() => document.querySelector('#batch-status').textContent.includes('取得できません'));
  await page.waitForFunction(() => !document.querySelector('#generate').disabled);
  assert.equal(await page.locator('#generate-batch').isDisabled(), true);
  assert.equal(await questions.count(), 0);
  await page.locator('#generate').click();
  assert.equal(await page.locator('#problem-title').textContent(), '問題');
}
