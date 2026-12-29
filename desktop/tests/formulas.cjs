// Opens one problem of every kind and all the fixed ones in the test server
// (cargo run --example serve) and looks for formulas or files that fail.
const { chromium } = require('playwright');
const { readFileSync } = require('node:fs');
const { join } = require('node:path');
const base = process.env.APP_URL || 'http://127.0.0.1:8790/';
const data = join(__dirname, '../dist/recurrence/data');
const read = name => JSON.parse(readFileSync(join(data, name), 'utf8'));

(async () => {
  const browser = await chromium.launch();
  const context = await browser.newContext();
  const first = await context.newPage();
  await first.goto(base + 'integral/');
  const integrals = await first.evaluate(async () => {
    const engine = await import('/integral/engine/integral_lab.js');
    await engine.default();
    const ids = [], two = n => String(n).padStart(2, '0');
    for (let family = 1; family < 100; family++) {
      for (let kind = 1; kind < 100; kind++) {
        const id = `${two(family)}-${two(kind)}-001`;
        const found = JSON.parse(engine.find(id));
        // a problem that two kinds share has the smaller number
        if (found.ok) ids.push(found.value.id);
      }
    }
    return ids;
  });
  const queue = [
    ...read('level6.json').problems.map(p => `recurrence/?problem=${p.id}`),
    ...Object.values(read('ids.json').variants).map(v => `recurrence/?problem=${v.code}-5000`),
    ...integrals.map(id => `integral/?problem=${id}`),
  ];
  const total = queue.length, failures = [];
  await first.close();
  await Promise.all(Array.from({length: 4}, async () => {
    const page = await context.newPage();
    let path;
    page.on('pageerror', e => failures.push(`${path}: ${e.message}`));
    page.on('response', r => { if (r.status() >= 400) failures.push(`${path}: ${r.status()} ${r.url()}`); });
    while ((path = queue.shift())) {
      try {
        await page.goto(base + path);
        const id = path.split('=')[1];
        await page.waitForFunction(want => document.getElementById('problem-id').textContent === want
          && document.querySelector('#problem-content mjx-container'), id, {timeout: 15000});
        await page.click('#answer-button');
        await page.waitForFunction(() => document.querySelector('#answer mjx-container') && window.MathJax.startup.promise, null, {timeout: 15000});
        await page.evaluate(() => window.MathJax.startup.promise);
        const bad = await page.locator('mjx-merror,[data-mjx-error]').evaluateAll(all => all.map(e => e.getAttribute('data-mjx-error') || e.textContent));
        if (bad.length) failures.push(`${path}: ${bad[0]}`);
      } catch (error) { failures.push(`${path}: ${error.message.split('\n')[0]}`); }
    }
  }));
  await browser.close();
  console.log(`${total} problems opened (${integrals.length} kinds of integrals), ${failures.length} failures`);
  if (failures.length) { console.error(failures.slice(0, 30).join('\n')); process.exitCode = 1; }
})();
