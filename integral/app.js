// 積分のアダプター：問題は worker.js の中の WebAssembly エンジンがその場で作る。
import { BATCH_COUNTS, HISTORY_LIMIT, equashareSource, inline, countProblems, familyGroups,
  pickLevel, historyItem, makeBatch, batchFromIds, decodeRecipe } from './model.mjs';
import { startPractice, el, mathBlock, mathProse, download } from '../practice/practice.js';

const $ = id => document.getElementById(id);
const HISTORY_KEY = 'integral:history';
const state = { catalog: [], current: null };

// ---------- engine worker ----------
const worker = new Worker(new URL('./worker.js', import.meta.url), { type: 'module' });
let nextId = 1, failure = null;
const pending = new Map();
worker.onmessage = ({ data: { id, ok, value, error } }) => {
  const p = pending.get(id);
  if (!p) return;
  pending.delete(id);
  if (ok) p.resolve(value);
  else p.reject(new Error(error));
};
worker.onerror = () => {
  failure = new Error('生成エンジンを読み込めませんでした。');
  for (const p of pending.values()) p.reject(failure);
  pending.clear();
};
function call(op, args = {}) {
  if (failure) return Promise.reject(failure);
  const id = nextId++;
  return new Promise((resolve, reject) => {
    pending.set(id, { resolve, reject });
    worker.postMessage({ id, op, args });
  });
}

// ---------- history ----------
function loadHistory() {
  try {
    const list = JSON.parse(localStorage.getItem(HISTORY_KEY) ?? '[]');
    return Array.isArray(list) ? list : [];
  } catch {
    return [];
  }
}
function saveHistory(list) {
  try {
    localStorage.setItem(HISTORY_KEY, JSON.stringify(list.slice(-HISTORY_LIMIT)));
  } catch { /* storage may be unavailable */ }
  updateHistoryCount();
}
function updateHistoryCount() {
  $('history-count').textContent = `出題の記録：${loadHistory().length}問`;
}
const remember = problems => saveHistory([...loadHistory(), ...problems.map(historyItem)]);

const generate = (level, family, history) =>
  call('generate', { level, family, seed: Math.floor(Math.random() * 2 ** 52), history });

// ---------- view ----------
const completeRoutes = p => p.routes.filter(r => r.complete);

function statement(p) {
  return [...mathProse(p.statement).childNodes, ...(p.display ? [mathBlock(p.display)] : [])];
}

// The operations one by one; last, the key transformation where the problem has one.
function hints(p) {
  const operations = completeRoutes(p)[0]?.operations ?? [];
  const total = operations.length + (p.concrete_hint ? 1 : 0);
  return Array.from({length: total}, (_, i) => [
    el('strong', `ヒント ${i + 1} / ${total}`), operations.slice(0, i + 1).join(' → '),
    ...(i >= operations.length ? [mathProse(`この問題の鍵：${p.concrete_hint}`)] : []),
  ]);
}

const steps = list => list.map(step => [
  ...(step.text ? [mathProse(step.text)] : []), ...(step.math ? [mathBlock(step.math)] : [])]);

function solution(p) {
  const [main, ...others] = completeRoutes(p);
  return {title: main.label, observation: inline(p.concrete_hint ?? p.hint), steps: steps(main.steps),
    answer: mathBlock(p.answer), family: `${p.pattern_label} › ${p.family_label} › ${p.variant_label}（${p.chapter}）`,
    alternates: others.map(r => ({title: r.label, observation: r.operations.join(' → '), steps: steps(r.steps)}))};
}

function details(p) {
  state.current = p;
  $('recipe-details').hidden = !p;
  if (!p) return;
  const blocks = $('block-list');
  blocks.replaceChildren();
  (completeRoutes(p)[0]?.operations ?? []).forEach((operation, i) => {
    if (i) blocks.append(el('span', '→', 'block-arrow'));
    blocks.append(el('span', operation, 'block'));
  });
  const row = (tag, values) => {
    const tr = el('tr');
    tr.append(...values.map(value => el(tag, String(value))));
    return tr;
  };
  const table = el('table', undefined, 'score-table'), head = el('thead'), body = el('tbody');
  head.append(row('th', ['解法', 'スコア', 'Lv', '検査']));
  body.append(...p.routes.map(r => row('td', [(r.alternative ? '別解：' : '') + r.label, r.score,
    r.level ? `Lv${r.level}` : '—', r.complete ? '済' : '—'])));
  table.append(head, body);
  const wrapper = el('div', undefined, 'math-block'); wrapper.append(table);
  const kind = {indefinite: '不定積分', definite: '定積分'}[p.kind] ?? p.kind;
  $('score-info').replaceChildren(el('p', `種類：${kind}・難易度 Lv${p.level}（スコア ${p.score}）・Lean区分 ${p.lean_tier}`, 'details-note'), wrapper);
  const checks = el('ul', undefined, 'check-list');
  checks.append(...p.checks.map(c => el('li', `${c.passed ? '✓' : '✗'} ${c.kind}：${c.detail}`)));
  $('proof-info').replaceChildren(el('p', '答えの検査', 'details-note'), checks);
}

// ---------- practice ----------
const find = id => call('find', { id }).catch(() => null);

const practice = startPractice({
  name: 'integral',
  batchCounts: BATCH_COUNTS,
  levelText: {0: '基本から最難関まで、すべての問題を含みます。', 1: '基本の公式と、見てすぐわかる置換・部分積分の問題。',
    2: '定番の手法を組み合わせるか、小さな工夫を1つ加える問題。', 3: '有名な技巧を1つ使う問題。',
    4: '見抜きにくい技巧を使うか、技巧を重ねる問題。', 5: '見抜きにくい技巧に、部分積分と置換を重ねる最難関の問題。'},
  async load() {
    const [catalog, versions] = await Promise.all([call('catalog'), call('versions')]);
    state.catalog = catalog;
    $('family-count').textContent = catalog.length;
    $('variant-count').textContent = catalog.reduce((n, f) => n + f.variants.length, 0);
    $('engine-version').textContent = `生成エンジン v${versions.engine} / 生成規則 ${versions.rules}`;
    $('replay-button').disabled = false;
  },
  async batchReady() { return '問題はこの端末でその場で作ります。'; },
  families: () => familyGroups(state.catalog),
  count: (level, family) => countProblems(state.catalog, level, family),
  async levelReady() { return true; },
  status: () => `${countProblems(state.catalog, 0)} 問 / 出題前に答えを検査`,
  async next(level, family) {
    const p = await generate(pickLevel(state.catalog, level, family), family === 'all' ? '' : family, loadHistory());
    remember([p]);
    return p;
  },
  find,
  async batch() {
    const problems = await makeBatch((level, history) => generate(level, '', history), loadHistory());
    remember(problems);
    return problems;
  },
  restoreBatch: ids => batchFromIds(find, ids),
  async shared() {
    const recipe = decodeRecipe(location.hash);
    if (!recipe) return null;
    const problem = await call('replay', { recipe });
    return { problem, notice: problem.notice };
  },
  statement, hints, solution, details,
  tex: (p, answers) => call('tex', { recipe: p.recipe, answers }),
  equashare: equashareSource,
});

updateHistoryCount();
$('clear-history').addEventListener('click', () => saveHistory([]));
$('download-recipe').addEventListener('click', () =>
  download(JSON.stringify(state.current.recipe, null, 2), 'json', state.current.id, 'application/json'));
$('replay-button').addEventListener('click', async () => {
  let recipe;
  try {
    recipe = JSON.parse($('recipe-input').value);
  } catch {
    $('replay-status').textContent = 'JSON を読めません';
    return;
  }
  try {
    const p = await call('replay', { recipe });
    practice.show(p, p.notice);
    $('replay-status').textContent = p.notice ? `再現しました（#${p.id}）。問題の上の注意を確認してください` : `再現しました（#${p.id}）`;
  } catch (error) {
    $('replay-status').textContent = `再現できませんでした：${error.message}`;
  }
});
