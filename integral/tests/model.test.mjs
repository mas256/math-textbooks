import test from 'node:test';
import assert from 'node:assert/strict';
import { BATCH_COUNTS, equashareSource, countProblems, familyGroups, pickLevel, makeBatch,
  batchFromIds, decodeRecipe } from '../model.mjs';
import { batchSummary, requestFrom, problemUrl } from '../../practice/text.mjs';

const problem = (id, level) => ({id, level, family: 'f', variant: 'v'});

test('Equashare receives one formula per line, with the statement formulas in its text', () => {
  assert.equal(equashareSource({id: 'ab12', level: 3, statement: '次の不定積分を求めよ。ただし $x>0$ とする。',
    display: '\\int \\log x \\, dx'}),
  '\\text{問題 AB12（Lv3）}\n\\text{次の不定積分を求めよ。ただし }x>0\\text{ とする。}\n\\int \\log x \\, dx\n');
  assert.equal(equashareSource({id: 'a', level: 5, statement: '$f(x)=x^3$ の逆関数の積分を求めよ。', display: null}),
    '\\text{問題 A（Lv5）}\nf(x)=x^3\\text{ の逆関数の積分を求めよ。}\n');
});

test('a batch holds the fixed number of problems per level without repeats', async () => {
  assert.equal(batchSummary(BATCH_COUNTS), '計14問：難易度1・2・5を各2問、3・4を各4問。');
  let next = 0;
  const seen = [];
  const problems = await makeBatch(async (level, history) => {
    seen.push(history.length);
    // The second draw repeats the first one and must be replaced.
    return problem(String(next++ === 1 ? 0 : next), level);
  }, [problem('old', 1)]);
  assert.deepEqual(problems.map(p => p.level), [1,1,2,2,3,3,3,3,4,4,4,4,5,5]);
  assert.equal(new Set(problems.map(p => p.id)).size, 14);
  assert.equal(seen[0], 1);
  await assert.rejects(makeBatch(async level => problem('same', level), []), /難易度1の問題数が足りない/);

  const find = async id => problems.find(p => p.id === id) ?? null;
  const ids = problems.map(p => p.id);
  assert.deepEqual(await batchFromIds(find, ids), problems);
  for (const bad of [ids.slice(1), [...ids.slice(1), ids[1]], [...ids.slice(1), 'missing']]) {
    await assert.rejects(batchFromIds(find, bad), /復元できません/);
  }
});

test('the URL restores a problem, a batch, a level or an old Recipe link', () => {
  const page = 'https://example.com/integral/';
  assert.deepEqual(requestFrom(page + '?problem=ab', 5), {problem: 'ab', batch: null, level: null});
  assert.deepEqual(requestFrom(page + '?batch=a,b&level=2', 5), {problem: null, batch: ['a','b'], level: null});
  assert.deepEqual(requestFrom(page + '?level=4', 5), {problem: null, batch: null, level: 4});
  assert.equal(requestFrom(page + '?level=6', 5).level, null);
  assert.equal(problemUrl(page + '?level=4#r=abc', 'ab'), page + '?problem=ab');
  const recipe = {family: 'f', note: '積分'};
  assert.deepEqual(decodeRecipe('#r=' + Buffer.from(JSON.stringify(recipe)).toString('base64url')), recipe);
  assert.equal(decodeRecipe('#main'), null);
});

test('families are grouped by pattern and counted per level', () => {
  const catalog = [
    {id: 'a', label: 'A', pattern_label: 'P', variants: [{by_level: {1: 2, 3: 1}}]},
    {id: 'b', label: 'B', pattern_label: 'P', variants: [{by_level: {5: 4}}]},
  ];
  assert.deepEqual(familyGroups(catalog), [{label: 'P', options: [['a','A'], ['b','B']]}]);
  assert.equal(countProblems(catalog, 0), 7);
  assert.equal(countProblems(catalog, 1, 'a'), 2);
  assert.equal(countProblems(catalog, 1, 'b'), 0);
  assert.equal(pickLevel(catalog, 2, 'all'), 2);
  assert.equal(pickLevel(catalog, 0, 'a', () => 0.99), 3);
  assert.equal(pickLevel(catalog, 0, 'b', () => 0), 5);
});
