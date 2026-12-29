// 問題生成ページの共通の画面。各ページは、問題の出どころ（アダプター）を startPractice に渡す。
// adapter = {
//   name                         保存するファイル名の接頭辞
//   levelText, batchCounts       難易度の説明（0はすべて）、まとめて出題の難易度ごとの問題数
//   load()                       1問出題できるようになるまで待つ。失敗は例外
//   batchReady()                 まとめて出題の準備。戻り値は #batch-status の文
//   families()                   系統の選択肢 [{label, options: [[value, label]]}]
//   count(level, family)         出題できる問題数（level 0 はすべて）
//   poolText(level, family)      問題数の代わりに表示する文（省略可）
//   levelReady(level)            その難易度を選べるか
//   status(problem)              右上の状態表示（null はまとめて表示中）
//   next(level, family), find(id)         問題（find は、なければ null）
//   batch(), restoreBatch(ids)            まとめて出題の問題の配列
//   shared()                     ページ独自のリンク {problem, notice} か null（省略可）
//   statement(p)                 問題文のノードの配列
//   hints(p)                     ヒントの段階ごとのノードの配列
//   solution(p)                  {title, observation, steps: [[ノード]], answer: ノード,
//                                 alternates: [{title, observation, steps}], family} か
//                                 固定の解説 {authored: true, title, observation, answer, steps, source}
//   details(p)                   問題の下の折りたたみ（null はまとめて表示中）
//   tex(p, withAnswer), equashare(p)      TeX文書、Equashareに渡す数式
// }
import { mathTextParts, batchSummary, requestFrom, problemUrl } from './text.mjs';

const $ = id => document.getElementById(id);
let adapter;
const state = { level: 2, family: 'all', current: null, batch: null, hints: 0, busy: false, batchOk: false };
let mathQueue = Promise.resolve();
// The desktop app (desktop/) has no address to share: there the problems are shared by number.
const share = window.desktopApp ? {name: '番号', of: ids => ids}
  : {name: 'リンク', of: (ids, key) => problemUrl(location.href, ids, key)};

export function el(tag, text, className) {
  const node = document.createElement(tag);
  if (text !== undefined) node.textContent = text;
  if (className) node.className = className;
  return node;
}

export function mathBlock(tex, className = 'math-block') {
  return el('div', '\\[' + tex + '\\]', className);
}

export function mathProse(text) {
  const box = el('div', undefined, 'math-prose');
  let paragraph = null;
  const append = node => {
    if (!paragraph) { paragraph = el('p'); box.append(paragraph); }
    paragraph.append(node);
  };
  for (const part of mathTextParts(text)) {
    if (part.type === 'display') {
      box.append(mathBlock(part.text)); paragraph = null;
    } else if (part.type === 'inline') {
      append(document.createTextNode('\\(' + part.text + '\\)'));
    } else {
      part.text.split(/\n\s*\n/g).forEach((text, i) => {
        if (i) paragraph = null;
        if (text.trim() || paragraph) append(document.createTextNode(text.replaceAll('\n', ' ')));
      });
    }
  }
  return box;
}

function showScrollHints() {
  for (const box of document.querySelectorAll('.math-block')) {
    if (!box.querySelector('mjx-container')) continue;
    const wide = box.scrollWidth > box.clientWidth + 2;
    let hint = box.nextElementSibling?.classList.contains('scroll-help') ? box.nextElementSibling : null;
    if (wide) {
      box.tabIndex = 0;
      if (!hint) { hint = el('p', '長い数式は横にスクロールできます。', 'scroll-help'); box.after(hint); }
    } else {
      box.removeAttribute('tabindex');
      hint?.remove();
    }
  }
}

export function typeset(nodes) {
  mathQueue = mathQueue.then(async () => {
    for (let attempt = 0; !window.MathJax?.startup?.promise && attempt < 150; attempt++) {
      await new Promise(resolve => setTimeout(resolve, 100));
    }
    if (!window.MathJax?.startup?.promise) throw new Error('MathJax is unavailable');
    await window.MathJax.startup.promise;
    if (!window.MathJax.typesetPromise) throw new Error('MathJax is unavailable');
    await window.MathJax.typesetPromise(nodes);
    showScrollHints();
    $('math-warning').hidden = true;
  }).catch(() => { $('math-warning').hidden = false; });
}

export function download(text, extension, id, mime = 'text/plain;charset=utf-8') {
  const link = el('a');
  const url = URL.createObjectURL(new Blob([text], {type:mime}));
  link.href = url; link.download = `${adapter.name}-${id}.${extension}`;
  document.body.append(link); link.click(); link.remove();
  setTimeout(() => URL.revokeObjectURL(url), 1000);
}

async function downloadTex(p, withAnswer) {
  try { download(await adapter.tex(p, withAnswer), 'tex', p.id); }
  catch (error) { $('action-status').textContent = 'TeXを作れませんでした：' + error.message; }
}

function openEquashare(p) {
  const url = new URL('../equashare/', location.href);
  url.searchParams.set('prefill', adapter.equashare(p));
  window.open(url.href, '_blank', 'noopener,noreferrer');
}

// Copy a link; where the clipboard is unavailable, offer it in a field after `anchor`.
async function copyLink(button, label, url, anchor) {
  if (anchor.nextElementSibling?.classList.contains('link-fallback')) anchor.nextElementSibling.remove();
  $('action-status').textContent = '';
  try {
    await navigator.clipboard.writeText(url);
    button.textContent = 'コピーしました';
    $('action-status').textContent = share.name + 'をコピーしました';
    clearTimeout(button.restore);
    button.restore = setTimeout(() => { button.textContent = label; }, 2000);
  } catch {
    const field = el('input', undefined, 'link-fallback');
    field.readOnly = true; field.value = url;
    field.setAttribute('aria-label', share.name);
    anchor.after(field);
    field.select();
    $('action-status').textContent = `コピーできませんでした。表示した${share.name}を選択してコピーしてください`;
  }
}

// Show the next stage of the hints in `box`.
function nextHint(p, box, button, stage) {
  const stages = adapter.hints(p);
  if (stage >= stages.length) return stage;
  box.replaceChildren(...stages[stage]);
  const done = stage + 1 === stages.length;
  button.disabled = done;
  button.textContent = done ? 'ヒント表示済み' : '次のヒント';
  return stage + 1;
}

function stepList(steps) {
  const list = el('ol', undefined, 'solution-steps');
  list.append(...stepItems(steps));
  return list;
}
function stepItems(steps) {
  return steps.map(nodes => { const item = el('li'); item.append(...nodes); return item; });
}

function alternateBoxes(alternates = []) {
  return alternates.map(route => {
    const box = el('details', undefined, 'alternate');
    box.append(el('summary', '別解：' + route.title), el('p', '方針：' + route.observation, 'method-observation'),
      stepList(route.steps));
    box.addEventListener('toggle', () => { if (box.open) typeset([box]); });
    return box;
  });
}

function solutionCard(p, s = adapter.solution(p)) {
  const card = el('div', undefined, s.authored ? 'authored-solution' : 'generated-solution');
  card.dataset.problemId = p.id;
  const observation = el('div', undefined, 'method-observation');
  observation.append(el('strong', '方針'), mathProse(s.observation));
  const answer = el('div', undefined, 'answer-formula');
  answer.append(s.answer);
  card.append(el('p', s.title, 'method-title'), observation);
  if (s.authored) {
    const source = el('p', undefined, 'solution-note');
    source.append(s.source);
    card.append(answer, stepList(s.steps), source);
  } else {
    card.append(stepList(s.steps), answer, ...alternateBoxes(s.alternates), el('p', '問題の型：' + s.family, 'solution-note'));
  }
  return card;
}

function toggleAnswer() {
  const p = state.current;
  if (!p) return;
  const open = $('answer').hidden;
  $('answer').hidden = !open;
  $('answer-button').setAttribute('aria-expanded', String(open));
  $('answer-button').textContent = open ? '答えを閉じる' : '答え';
  if (!open) return;
  if (window.MathJax?.typesetClear) window.MathJax.typesetClear([$('answer')]);
  const s = adapter.solution(p);
  $('single-answer').hidden = Boolean(s.authored);
  $('batch-answers').hidden = !s.authored;
  if (s.authored) {
    $('batch-answers').replaceChildren(solutionCard(p, s)); typeset([$('answer')]); return;
  }
  $('method-title').textContent = s.title;
  $('method-observation').textContent = '方針：' + s.observation;
  $('solution-steps').replaceChildren(...stepItems(s.steps));
  $('answer-formula').replaceChildren(s.answer);
  $('revealed-family').textContent = s.family;
  $('alternate-container').replaceChildren(...alternateBoxes(s.alternates));
  typeset([$('answer')]);
}

function batchHeading(p, index) {
  const heading = el('div', undefined, 'batch-question-heading');
  heading.append(el('h3', `問題 ${index + 1}`), el('span', `Lv.${p.level}`, 'pill'), el('span', p.id.toUpperCase(), 'problem-id'));
  return heading;
}

function questionControls(p, index) {
  const box = el('div', undefined, 'question-tools');
  const actions = el('div', undefined, 'question-actions');
  actions.setAttribute('role', 'group');
  actions.setAttribute('aria-label', `問題 ${index + 1} の操作`);
  const hint = el('div', undefined, 'question-hint hint');
  const answer = el('section', undefined, 'question-answer');
  hint.id = `question-${p.id}-hint`; answer.id = `question-${p.id}-answer`;
  hint.hidden = true; answer.hidden = true;
  const button = (label, action, title) => {
    const node = el('button', label, 'secondary-button');
    node.type = 'button'; node.dataset.action = action;
    if (title) node.title = title;
    actions.append(node);
    return node;
  };
  const controls = (node, panel) => {
    node.id = `question-${p.id}-${node.dataset.action}-button`;
    node.setAttribute('aria-controls', panel.id);
    node.setAttribute('aria-expanded', 'false');
    panel.setAttribute('aria-labelledby', node.id);
    panel.setAttribute('role', 'region');
    return node;
  };
  const hintButton = controls(button('ヒント', 'hint'), hint);
  let stage = 0;
  hintButton.addEventListener('click', () => {
    stage = nextHint(p, hint, hintButton, stage);
    hint.hidden = false;
    hintButton.setAttribute('aria-expanded', 'true');
    typeset([hint]);
  });
  const answerButton = controls(button('答え', 'answer'), answer);
  answerButton.addEventListener('click', () => {
    const open = answer.hidden;
    if (open && !answer.hasChildNodes()) answer.append(solutionCard(p));
    answer.hidden = !open;
    answerButton.setAttribute('aria-expanded', String(open));
    answerButton.textContent = open ? '答えを閉じる' : '答え';
    if (open) typeset([answer]);
  });
  button('Equashare', 'equashare', 'この問題をEquashareで開く（新しいタブ）').addEventListener('click', () => openEquashare(p));
  button('TeX', 'tex', 'この問題のTeXを保存（答えを開いている場合は解答も含む）')
    .addEventListener('click', () => downloadTex(p, !answer.hidden));
  const link = button(share.name, 'link', `この問題の${share.name}をコピー`);
  link.addEventListener('click', () => copyLink(link, share.name, share.of(p.id), actions));
  box.append(actions, hint, answer);
  return box;
}

function resetExercise() {
  if (window.MathJax?.typesetClear) window.MathJax.typesetClear([$('problem-content'), $('answer'), $('hints')]);
  state.hints = 0;
  $('hints').replaceChildren();
  $('answer').hidden = true;
  $('answer-button').setAttribute('aria-expanded', 'false');
  $('answer-button').textContent = '答え';
  $('hint-button').textContent = 'ヒント';
  $('copy-link').textContent = share.name;
  clearTimeout($('copy-link').restore);
  for (const field of document.querySelectorAll('.link-fallback')) field.remove();
  for (const box of document.querySelectorAll('.recipe-details')) box.open = false;
  $('action-status').textContent = '';
  $('notice').hidden = true;
  for (const id of ['hint-button','answer-button','open-equashare','download-tex','copy-link','copy-set-link','print-problem']) $(id).disabled = false;
}

function updateStatus() {
  $('bank-status').textContent = adapter.status(state.current);
}

function renderProblem(p) {
  resetExercise();
  state.current = p; state.batch = null;
  updateStatus();
  $('problem-title').textContent = '問題';
  $('problem-level').textContent = `Lv.${p.level}`;
  $('problem-id').textContent = p.id.toUpperCase();
  const content = $('problem-content');
  content.replaceChildren(...adapter.statement(p));
  $('single-actions').hidden = false;
  $('copy-set-link').hidden = true;
  adapter.details(p);
  history.replaceState(null, '', problemUrl(location.href, p.id));
  typeset([content]);
}

function renderBatch(problems) {
  resetExercise();
  state.batch = problems; state.current = null;
  updateStatus();
  const levels = Object.keys(adapter.batchCounts);
  $('problem-title').textContent = 'まとめて演習';
  $('problem-level').textContent = `Lv.${levels[0]}〜${levels.at(-1)}`;
  $('problem-id').textContent = `全${problems.length}問`;
  $('single-actions').hidden = true;
  $('copy-set-link').hidden = false;
  adapter.details(null);
  $('action-status').textContent = `${problems.length}問を出題しました`;
  const content = $('problem-content');
  content.replaceChildren(...problems.map((p, i) => {
    const card = el('section', undefined, 'batch-question');
    card.dataset.level = p.level; card.dataset.problemId = p.id;
    const statement = el('div');
    statement.append(...adapter.statement(p));
    card.append(batchHeading(p, i), statement, questionControls(p, i));
    return card;
  }));
  history.replaceState(null, '', problemUrl(location.href, problems.map(p => p.id).join(','), 'batch'));
  typeset([content]);
}

function updatePool() {
  const count = adapter.count(state.level, state.family);
  $('selection-count').textContent = !count ? 'この組合せの問題はまだありません'
    : adapter.poolText?.(state.level, state.family) ?? `${count} 問から出題できます`;
  $('generate').disabled = state.busy || !count;
  $('level-help').textContent = adapter.levelText[state.level];
  for (const button of document.querySelectorAll('button[data-level]')) {
    button.setAttribute('aria-pressed', String(Number(button.dataset.level) === state.level));
  }
  $('all-levels').setAttribute('aria-pressed', String(state.level === 0));
}

// Call again when the adapter gains families or levels.
function refresh() {
  const select = $('family');
  const keep = select.value;
  select.replaceChildren(select.options[0], ...adapter.families().map(({label, options}) => {
    const group = el('optgroup'); group.label = label;
    for (const [value, text] of options) {
      const option = el('option', text); option.value = value; group.append(option);
    }
    return group;
  }));
  select.value = keep;
  select.disabled = false;
  updatePool();
}

// In the one-column layout the problem appears below the settings; bring it
// into view and move focus to it so the result of the button is visible.
function revealExercise() {
  if (!window.matchMedia('(max-width: 700px)').matches) return;
  const heading = $('problem-title');
  heading.tabIndex = -1;
  heading.closest('.exercise').scrollIntoView({behavior: 'smooth', block: 'start'});
  heading.focus({preventScroll: true});
}

// Generation may take a moment; ignore further requests until it has finished.
async function generate(task, render, statusId) {
  if (state.busy) return;
  state.busy = true;
  $('generate').disabled = true;
  $('generate-batch').disabled = true;
  $('bank-status').textContent = '問題を作成中…';
  try {
    const result = await task();
    if (result) { render(result); revealExercise(); }
  } catch (error) {
    $(statusId).textContent = error.message;
  } finally {
    state.busy = false;
    $('generate-batch').disabled = !state.batchOk;
    updateStatus();
    updatePool();
  }
}

async function load() {
  try {
    await adapter.load();
    refresh();
    adapter.batchReady().then(text => {
      state.batchOk = true;
      $('generate-batch').disabled = state.busy;
      $('batch-status').textContent = text;
      refresh();
    }).catch(error => { $('batch-status').textContent = error.message + ' まとめて出題するには再読み込みしてください。'; });
    const request = requestFrom(location.href, document.querySelectorAll('button[data-level]').length);
    if (request.level && await adapter.levelReady(request.level)) state.level = request.level;
    let restored = false, problem = null, notice = '', warning = '';
    if (request.batch) {
      try {
        renderBatch(await adapter.restoreBatch(request.batch));
        restored = true;
      } catch {
        warning = '指定されたまとめ問題を復元できないため、1問を表示しました。';
      }
    }
    if (!restored) {
      try {
        const shared = await adapter.shared?.();
        if (shared) ({problem, notice} = shared);
      } catch (error) {
        warning = `リンクの問題を再現できませんでした：${error.message}`;
      }
      if (request.problem) {
        problem = await adapter.find(request.problem);
        if (!problem) warning = '指定された問題がないため、別の問題を表示しました。';
      }
      if (problem) state.level = problem.level;
      updatePool();
      show(problem ?? await adapter.next(state.level, state.family), notice);
    }
    updatePool();
    if (warning) $('action-status').textContent = warning;
    document.querySelector('.exercise').setAttribute('aria-busy','false');
  } catch (error) {
    state.batchOk = false;
    $('generate').disabled = true;
    $('generate-batch').disabled = true;
    $('bank-status').textContent = '問題を読み込めません';
    $('load-error').textContent = error.message + ' 時間をおいて再読み込みしてください。';
    $('load-error').hidden = false;
    $('selection-count').textContent = '出題できる問題がありません';
    $('batch-status').textContent = `難易度1〜5の問題を読み込めないため、まとめて出題できません。`;
    $('problem-content').replaceChildren();
    document.querySelector('.exercise').setAttribute('aria-busy','false');
  }
}

function show(problem, notice = '') {
  state.level = problem.level;
  renderProblem(problem);
  $('notice').textContent = notice;
  $('notice').hidden = !notice;
  updatePool();
}

export function startPractice(source) {
  adapter = source;
  $('batch-help').textContent = batchSummary(adapter.batchCounts) + '上の設定にかかわらず出題します。';
  document.querySelectorAll('button[data-level]').forEach(button => button.addEventListener('click', () => {
    state.level = Number(button.dataset.level); updatePool();
  }));
  $('all-levels').addEventListener('click', () => { state.level = 0; updatePool(); });
  $('family').addEventListener('change', () => { state.family = $('family').value; updatePool(); });
  $('generate').addEventListener('click', () => generate(() => adapter.next(state.level, state.family), renderProblem, 'action-status'));
  $('generate-batch').addEventListener('click', () => generate(() => adapter.batch(), renderBatch, 'batch-status'));
  $('hint-button').addEventListener('click', () => {
    if (!state.current) return;
    const box = $('hints').firstChild ?? el('div', undefined, 'hint');
    $('hints').append(box);
    state.hints = nextHint(state.current, box, $('hint-button'), state.hints);
    typeset([box]);
  });
  $('answer-button').addEventListener('click', toggleAnswer);
  $('open-equashare').addEventListener('click', () => openEquashare(state.current));
  $('download-tex').addEventListener('click', () => downloadTex(state.current, !$('answer').hidden));
  $('copy-link').addEventListener('click', () =>
    copyLink($('copy-link'), share.name, share.of(state.current.id), $('single-actions')));
  $('copy-set-link').addEventListener('click', () =>
    copyLink($('copy-set-link'), `この問題セットの${share.name}をコピー`, share.of(state.batch.map(p => p.id).join(','), 'batch'),
      $('copy-set-link').parentElement));
  $('print-problem').addEventListener('click', () => window.print());
  $('retry-math').addEventListener('click', () => {
    const nodes = [$('problem-content'), $('answer'), $('hints')];
    if (window.MathJax?.typesetPromise) { typeset(nodes); return; }
    $('mathjax-script')?.remove();
    const script = document.createElement('script'); script.id = 'mathjax-script';
    script.src = 'https://cdn.jsdelivr.net/npm/mathjax@4.0.0/tex-svg.js';
    script.addEventListener('load', () => typeset(nodes));
    document.head.append(script);
  });
  window.addEventListener('resize', showScrollHints);
  load();
  return {show};
}
