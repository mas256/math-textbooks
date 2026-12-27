// 積分の問題生成の、DOMを使わない処理。問題そのものは worker.js の中のエンジンが作る。
import { mathTextParts, escapeTex } from '../practice/text.mjs';

// まとめて出題の難易度ごとの問題数。画面の説明もここから作る。
export const BATCH_COUNTS = Object.freeze({1:2, 2:2, 3:4, 4:4, 5:2});
export const HISTORY_LIMIT = 2000;
const LEVELS = Object.keys(BATCH_COUNTS).map(Number);

// Equashare renders one formula per line; `$…$` in the statement joins the same line.
export function equashareSource(p) {
  const statement = mathTextParts(p.statement).map(part => part.type === 'text'
    ? '\\text{' + escapeTex(part.text.replace(/\s+/g, ' ')) + '}' : part.text).join('');
  return ['\\text{問題 ' + p.id.toUpperCase() + '（Lv' + p.level + '）}', statement,
    ...(p.display ? [p.display] : [])].join('\n') + '\n';
}

// The engine writes `$…$` in its sentences; the page typesets \(…\).
export const inline = text => mathTextParts(text)
  .map(part => part.type === 'text' ? part.text : '\\(' + part.text + '\\)').join('');

const variantsAt = (family, level) => family.variants.reduce((sum, v) =>
  sum + LEVELS.filter(l => level === 0 || l === level).reduce((n, l) => n + (v.by_level[l] ?? 0), 0), 0);

export const countProblems = (catalog, level, family = 'all') => catalog
  .filter(f => family === 'all' || f.id === family).reduce((sum, f) => sum + variantsAt(f, level), 0);

export function familyGroups(catalog) {
  const groups = new Map();
  for (const f of catalog) {
    if (!groups.has(f.pattern_label)) groups.set(f.pattern_label, []);
    groups.get(f.pattern_label).push([f.id, f.label]);
  }
  return [...groups].map(([label, options]) => ({label, options}));
}

// 「すべての難易度」は、その系統がある難易度から等確率で選ぶ。
export function pickLevel(catalog, level, family, random = Math.random) {
  if (level) return level;
  const levels = LEVELS.filter(l => countProblems(catalog, l, family));
  return levels[Math.floor(random() * levels.length)];
}

export const historyItem = p => ({id: p.id, family: p.family, variant: p.variant, level: p.level});

// A batch in difficulty order without repeats; `generate(level, history)` makes one problem.
export async function makeBatch(generate, history) {
  const used = [...history];
  const problems = [];
  for (const level of LEVELS) {
    for (let i = 0; i < BATCH_COUNTS[level]; i++) {
      let p = await generate(level, used);
      for (let retry = 0; problems.some(q => q.id === p.id); retry++) {
        if (retry === 20) throw new Error(`難易度${level}の問題数が足りないため、まとめて出題できません。`);
        used.push(historyItem(p));
        p = await generate(level, used);
      }
      problems.push(p); used.push(historyItem(p));
    }
  }
  return problems;
}

// 難易度の見直しで組の配分が変わっても、以前のリンクは開ける。
export async function batchFromIds(find, ids) {
  const total = Object.values(BATCH_COUNTS).reduce((sum, n) => sum + n, 0);
  const problems = ids.length === total && new Set(ids).size === total ? await Promise.all(ids.map(find)) : [];
  if (problems.length !== total || problems.some(p => !p)) {
    throw new Error('指定されたまとめ問題を復元できません。');
  }
  return problems;
}

// 以前のページの #r=<base64url の Recipe> のリンク。
export function decodeRecipe(hash) {
  const match = hash.match(/^#r=([A-Za-z0-9_-]+)$/);
  if (!match) return null;
  const bytes = Uint8Array.from(atob(match[1].replace(/-/g, '+').replace(/_/g, '/')), c => c.charCodeAt(0));
  return JSON.parse(new TextDecoder().decode(bytes));
}
