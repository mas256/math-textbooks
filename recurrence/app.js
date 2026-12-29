// 漸化式のアダプター：Lv1〜5は公開済みの問題バンク、Lv6は固定問題。
import { poolFor, chooseProblem, validateBank, texDocument, routeComparison, textbookText,
  chooseBatch, batchFromIds, numberProblems, findProblem, validateAuthoredBank, problemInstruction, equashareSource,
  BATCH_COUNTS } from './model.mjs';
import { startPractice, el, mathBlock, mathProse, download } from '../practice/practice.js';

const $ = id => document.getElementById(id);
const state = { bank: null, manifest: null, authored: null, current: null, seen: new Set(), batchSeen: new Map() };
let authoredLoaded;

// The deployed bank is tied to the site revision, so the browser may keep it until the next deploy.
function dataVersion() {
  const revision = document.querySelector('meta[name="recurrence-site-revision"]')?.content;
  return revision ? '?v=' + encodeURIComponent(revision) : '';
}

async function loadAuthored() {
  const response = await fetch('./data/level6.json' + dataVersion());
  if (!response.ok) throw new Error('難易度6の固定問題を取得できませんでした。');
  state.authored = validateAuthoredBank(await response.json());
  $('level-six').disabled = false;
}

async function load() {
  authoredLoaded = loadAuthored();
  authoredLoaded.catch(() => {});
  const responses = await Promise.all(['manifest.json', 'problems.json', 'ids.json'].map(path => fetch('./data/' + path + dataVersion())));
  for (const r of responses) if (!r.ok) throw new Error('問題データを取得できませんでした。');
  const manifest = await responses[0].json();
  const bytes = await responses[1].arrayBuffer();
  const digest = await crypto.subtle.digest('SHA-256', bytes);
  const hash = [...new Uint8Array(digest)].map(b => b.toString(16).padStart(2,'0')).join('');
  if (hash !== manifest.bank_sha256) throw new Error('検証情報と問題データが一致しません。再読み込みしてください。');
  state.manifest = manifest;
  state.bank = numberProblems(validateBank(JSON.parse(new TextDecoder().decode(bytes)), manifest), await responses[2].json());
  renderGenerationSummary();
}

function families() {
  const present = new Set(state.bank.problems.map(p => p.family));
  const groups = [{label: '難易度1〜5（生成問題）',
    options: Object.entries(state.bank.families).filter(([key]) => present.has(key))}];
  if (state.authored) groups.push({label: '難易度6（固定問題）',
    options: state.authored.categories.map(c => ['authored:' + c.id, c.label])});
  return groups;
}

function status(p) {
  if (!p) return `生成${state.bank.problems.length}問＋固定${state.authored.problems.length}問から出題`;
  if (p.level === 6) return `固定${state.authored.problems.length}問・${state.authored.categories.length}分野 / 解説付き`;
  return `${state.manifest.count} 問 / Lean検証済み`;
}

async function find(id) {
  if (id.startsWith('L6-')) await authoredLoaded.catch(() => {});
  const p = findProblem(state.bank, state.authored, id);
  if (p) state.seen.add(p.id);
  return p ?? null;
}

async function restoreBatch(ids) {
  await authoredLoaded;
  const problems = batchFromIds(state.bank, state.authored, ids);
  for (const p of problems) {
    if (!state.batchSeen.has(p.level)) state.batchSeen.set(p.level, new Set());
    state.batchSeen.get(p.level).add(p.id);
  }
  return problems;
}

function statement(p) {
  if (p.level === 6) return [...mathProse(p.statement).childNodes];
  return [el('p', problemInstruction(p)), mathBlock(p.statement.initials_tex.join(',\\quad ')),
    ...p.statement.recurrences_tex.map(tex => mathBlock(tex)),
    el('p', 'n は 1 以上の整数とする。', 'question-line')];
}

const hints = p => [[el('strong', '方針'), mathProse(p.level === 6 ? p.hint : textbookText(p.routes[0].hint))]];

function sourceLink(p) {
  const link = el('a', '出典：' + p.source.location);
  link.href = p.source.url; link.target = '_blank'; link.rel = 'noopener noreferrer';
  return link;
}

const steps = list => list.map(step => [mathProse(textbookText(step))]);

function solution(p) {
  if (p.level === 6) {
    return {authored: true, title: p.title, observation: p.hint, answer: mathProse(p.answer),
      steps: p.solution.map(step => [mathProse(step)]), source: sourceLink(p)};
  }
  const [main, ...others] = p.routes;
  return {title: main.title, observation: textbookText(main.hint), steps: steps(main.steps),
    answer: mathBlock(p.answer_tex), family: p.family_label,
    alternates: others.slice(0, 2).map(r => ({title: r.title, observation: textbookText(r.hint), steps: steps(r.steps)}))};
}

function renderRecipe(p) {
  const list = $('block-list');
  list.replaceChildren(el('span', p.recipe.core.kind, 'block'));
  for (const b of p.recipe.blocks) list.append(el('span', '→', 'block-arrow'), el('span', b.kind, 'block'));
  const table = el('table', undefined, 'score-table');
  const head = el('tr');
  for (const title of ['解法', '操作 B', '発見 R', '計算 A', '条件 T', '式 P', '未評価 U', '合計']) head.append(el('th', title));
  const thead = el('thead'); thead.append(head); table.append(thead);
  const tbody = el('tbody');
  for (const r of p.routes) {
    const row = el('tr');
    for (const value of [r.title, ...['B','R','A','T','P','U'].map(k => r.parts[k]), r.total_score]) row.append(el('td', String(value)));
    tbody.append(row);
  }
  table.append(tbody);
  const wrapper = el('div', undefined, 'math-block'); wrapper.append(table);
  const c = p.classification;
  $('score-info').replaceChildren(wrapper, el('p', `教育上の難易度スコア：${c.score} → Lv.${p.level}。数値の扱いやすさ：${c.numeric_cost}（低いほど簡単）。分類の目安：${c.reason}。出題の細分類：${p.variant.label}。`, 'details-note'));
  const comparison = routeComparison(p.routes);
  $('score-info').append(el('p', comparison.reason + ' スコアは暫定値です。', 'details-note'),
    ...comparison.alternatives.map(note => el('p', note, 'details-note')));
  const metrics = c.metrics;
  $('score-info').append(el('p', `完成式の評価：多項式係数の最高次数 ${metrics.coefficient_degree}、指数の次数 ${metrics.exponent_degree}、式の要素数 ${metrics.nodes}、分数の深さ ${metrics.fraction_depth}。`, 'details-note'));
  const proof = $('proof-info');
  $('download-lean').hidden = !p.lean;
  if (!p.lean) {
    proof.textContent = `検証：n=${p.finite_check.first_index ?? 1}〜${p.finite_check.checked_terms} の厳密計算。その場で作った問題のため、Leanでは証明していません。`;
    return;
  }
  proof.replaceChildren(document.createTextNode(`検証：Lean ${p.lean.lean_version} / mathlib v4.19.0（公理：${p.lean.axioms.join('、') || 'なし'}）、n=${p.finite_check.first_index ?? 1}〜${p.finite_check.checked_terms} の厳密計算　`));
  const run = runLink();
  if (run) proof.append(run);
}

function details(p) {
  state.current = p;
  $('recipe-details').hidden = !p || p.level === 6;
  $('authored-details').hidden = p?.level !== 6;
  if (p?.level === 6) $('authored-info').replaceChildren(el('p', p.title), sourceLink(p));
  else if (p) renderRecipe(p);
}

function runLink() {
  if (!/^\d+$/.test(String(state.manifest.run_id))) return null;
  const link = el('a', '生成・検証の実行記録 ↗');
  link.href = `https://github.com/mas256/math-textbooks/actions/runs/${state.manifest.run_id}`;
  link.target = '_blank'; link.rel = 'noopener noreferrer';
  return link;
}

function renderGenerationSummary() {
  const {manifest, bank} = state;
  const counts = Object.entries(manifest.counts).map(([level, count]) => `Lv.${level}：${count}問`).join('、');
  const generated = manifest.generated_at ? new Date(manifest.generated_at).toLocaleString('ja-JP', {timeZone:'Asia/Tokyo'}) + '（日本時間）' : '記録なし';
  const families = new Set(bank.problems.map(p => p.family)).size;
  const variants = new Set(bank.problems.map(p => p.variant.id)).size;
  const summary = $('generation-summary');
  summary.replaceChildren(
    el('p', `生成日時：${generated}。漸化式エンジン v${manifest.engine_version}（コミット ${String(manifest.engine_revision).slice(0, 12)}）、乱数の種 ${manifest.seed}。`),
    el('p', `${counts}。${families}系統・${variants}細分類から、出題の偏りを抑えて選んでいます。`),
    el('p', `全問で、Recipeの再生成、一般項と初期条件・漸化式・定義域条件の n=1〜${manifest.finite_checked_terms} の厳密計算、Lean ${manifest.lean_version} による初期値・全ての添字での漸化式・一意性・定義域条件の証明を通過しています。Lean検証に失敗して除外した候補：${manifest.lean_rejected.length}件。`),
    el('p', '問題は更新を依頼したときにまとめて作り直します。更新すると、以前の問題へのリンクは使えなくなります。難易度6の固定問題は更新しても変わりません。', 'details-note'));
  const run = runLink();
  if (run) summary.append(run);
}

$('download-recipe').addEventListener('click', () => download(JSON.stringify(state.current.recipe,null,2), 'json', state.current.id, 'application/json'));
$('download-lean').addEventListener('click', () => download(state.current.lean.source, 'lean', state.current.id));

const site = {
  name: 'recurrence',
  batchCounts: BATCH_COUNTS,
  levelText: {0: '基本から発展まで、すべての問題を含みます。', 1: '等差・等比数列、定数の数列、一次式の階差を扱います。',
    2: '不動点、階比と階乗、二次式の階差、定数の二階差を扱います。', 3: '基本的な3項間と重根、指数係数の階比、特解、連立の分離、総和の消去、逆数型を扱います。',
    4: '一次分数、倍率による正規化、定数項を含む3項間、正規化する連立を扱います。', 5: '逆数と変数係数、階差と総和、部分和の正規化、対数と二重の階差など、変形を組み合わせる発展問題です。',
    6: 'ガウス型・隣接4項間・非隣接型・ニュートン法など、事前作成した難問を扱います。'},
  load, families, status, find, restoreBatch, statement, hints, solution, details,
  async batchReady() {
    await authoredLoaded;
    return `難易度6は固定問題${state.authored.problems.length}問から選びます。`;
  },
  async levelReady(level) {
    if (level === 6) await authoredLoaded.catch(() => {});
    return level < 6 || Boolean(state.authored);
  },
  count: (level, family) => poolFor(state.bank, level, family, state.authored).length,
  async next(level, family) {
    return chooseProblem(poolFor(state.bank, level, family, state.authored), state.seen, Math.random, state.bank.selection_weights);
  },
  async batch() { return chooseBatch(state.bank, state.authored, state.batchSeen); },
  async tex(p, withAnswer) { return texDocument(p, withAnswer); },
  equashare: equashareSource,
};

// The desktop app makes the problems on the spot; the site serves the verified bank.
startPractice(window.desktopApp ? (await import('../desktop/recurrence.mjs')).onTheSpot(site, state) : site);
