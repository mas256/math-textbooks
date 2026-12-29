// アプリでの漸化式の出どころ：Lv1〜5 は内蔵のエンジンがその場で作る。
// サイトの問題（番号が3桁）と Lv6 の固定問題は、サイトと同じデータから開く。
import { BATCH_COUNTS, chooseProblem } from '../recurrence/model.mjs';

const HISTORY_KEY = 'recurrence:history';
const HISTORY_LIMIT = 600;
const FIXED = 6;

async function call(op, args = {}) {
  const response = await fetch('/api/recurrence', {method: 'POST', body: JSON.stringify({op, ...args})});
  const value = await response.json();
  if (!response.ok) throw new Error(value.error);
  return value;
}

function history() {
  try {
    const list = JSON.parse(localStorage.getItem(HISTORY_KEY) ?? '[]');
    return Array.isArray(list) ? list : [];
  } catch { return []; }
}
function remember(problems) {
  const added = problems.filter(p => p.problem_hash).map(p => ({hash: p.problem_hash, variant: p.variant.id}));
  try { localStorage.setItem(HISTORY_KEY, JSON.stringify([...history(), ...added].slice(-HISTORY_LIMIT))); } catch { /* 記録できなくても使える */ }
}

export function onTheSpot(site, state) {
  let catalog;
  const fixed = family => family === 'all' ? state.authored?.problems ?? []
    : (state.authored?.problems ?? []).filter(p => 'authored:' + p.category === family);
  const kinds = (level, family) => catalog.families.filter(f => family === 'all' || f.id === family)
    .reduce((sum, f) => sum + (level ? f.variants[level] ?? 0 : Object.values(f.variants).reduce((a, b) => a + b, 0)), 0);
  const levels = family => [1, 2, 3, 4, 5].filter(level => kinds(level, family))
    .concat(fixed(family).length ? [FIXED] : []);
  const generate = (level, family, past) => call('generate', {level, family: family === 'all' ? null : family, history: past});
  const find = async id => /^\d+-\d+-\d{4,}$/.test(id) ? call('find', {id}).catch(() => null) : site.find(id);

  return {
    ...site,
    async load() {
      [catalog] = await Promise.all([call('catalog'), site.load()]);
    },
    families: () => [{label: '難易度1〜5（その場で生成）', options: catalog.families.map(f => [f.id, f.label])},
      ...site.families().slice(1)],
    count: (level, family) => (level === FIXED ? 0 : kinds(level, family)) + (level && level !== FIXED ? 0 : fixed(family).length),
    poolText(level, family) {
      const generated = level === FIXED ? 0 : kinds(level, family), ready = level && level !== FIXED ? 0 : fixed(family).length;
      return [generated && `${generated} 種類の型から生成します`, ready && `固定問題 ${ready} 問から選びます`].filter(Boolean).join('。');
    },
    status: p => p?.level === FIXED ? site.status(p) : `${kinds(0, 'all')} 種類の型 / 出題前に答えを検査`,
    async next(level, family) {
      const choices = levels(family), chosen = level || choices[Math.floor(Math.random() * choices.length)];
      if (chosen === FIXED) return chooseProblem(fixed(family), state.seen);
      const p = await generate(chosen, family, history());
      remember([p]);
      return p;
    },
    find,
    async batch() {
      const past = history(), problems = [];
      for (const [level, count] of Object.entries(BATCH_COUNTS)) {
        for (let i = 0; i < count; i++) {
          const p = Number(level) === FIXED ? chooseProblem(state.authored.problems, state.seen) : await generate(Number(level), 'all', past);
          if (p.problem_hash) past.push({hash: p.problem_hash, variant: p.variant.id});
          problems.push(p);
        }
      }
      remember(problems);
      return problems;
    },
    async restoreBatch(ids) {
      await site.batchReady();
      const problems = await Promise.all(ids.map(find));
      if (problems.some(p => !p)) throw new Error('指定されたまとめ問題を復元できません。');
      return problems;
    },
  };
}
