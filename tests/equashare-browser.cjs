// Browser check for the Equashare web app in an assembled site (site/equashare/),
// built from the commit in equashare-lock.json. Typing LaTeX with Japanese text must
// render an SVG preview without errors and load the CJK font from the app's own path.
const { chromium } = require('playwright');
const assert = require('node:assert/strict');
const fs = require('node:fs');

const base = process.env.EQUASHARE_TEST_URL || 'http://127.0.0.1:8788/equashare/';
const lock = JSON.parse(fs.readFileSync('equashare-lock.json', 'utf8'));

(async () => {
  const browser = await chromium.launch({executablePath: process.env.PLAYWRIGHT_CHROMIUM_EXECUTABLE_PATH});
  const page = await browser.newPage();
  const errors = [];
  const failed = [];
  const fonts = [];
  page.on('pageerror', (e) => errors.push(e.message));
  page.on('console', (m) => { if (m.type() === 'error') errors.push(m.text()); });
  page.on('response', (r) => {
    if (r.status() >= 400) failed.push(`${r.status()} ${r.url()}`);
    if (r.url().includes('/fonts/NotoSerifJP')) fonts.push(r);
  });
  try {
    await page.goto(base);
    assert.match(await page.title(), new RegExp(lock.version.replace(/\./g, '\\.')), 'The page title shows the locked version');
    const input = page.locator('textarea').first();
    await input.fill('\\frac{a}{b} = 日本語');
    await page.waitForFunction(() => document.querySelectorAll('svg path').length > 0, null, {timeout: 15000});
    await page.waitForTimeout(1000);
    assert.ok(fonts.length > 0, 'The CJK font was requested');
    for (const r of fonts) {
      assert.equal(r.status(), 200, `CJK font: ${r.url()}`);
      assert.ok(new URL(r.url()).pathname.startsWith(new URL(base).pathname), `CJK font is served from the app path: ${r.url()}`);
    }
    assert.equal(await page.locator('[data-mjx-error]').count(), 0, 'No LaTeX errors in the preview');
    assert.deepEqual(failed, [], 'No failed requests');
    assert.deepEqual(errors, [], 'No page errors');
    console.log(`Equashare ${lock.version} (${lock.revision.slice(0, 7)}) renders at ${base}`);
  } finally {
    await browser.close();
  }
})().catch((e) => { console.error(e); process.exit(1); });
