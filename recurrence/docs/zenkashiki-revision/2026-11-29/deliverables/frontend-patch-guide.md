# `math-textbooks/recurrence` フロントエンド改修コード・実装ガイド

## 1. `model.mjs` 拡張コード

### 1.1 `parseFamilyFilter` と `poolFor`（カンマ区切り複数 `family` 対応）

```javascript
/**
 * familyFilter 文字列を正規化する。
 * @param {string | string[] | null | undefined} familyFilter
 * @returns {{ mode: 'all' } | { mode: 'set', keys: Set<string>, families: string[], authoredIds: string[] }}
 */
export function parseFamilyFilter(familyFilter) {
  if (!familyFilter) return { mode: 'all' };

  const rawList = Array.isArray(familyFilter)
    ? familyFilter
    : String(familyFilter).split(',');

  const tokens = rawList.map((s) => s.trim()).filter(Boolean);
  if (tokens.length === 0 || tokens.includes('all')) {
    return { mode: 'all' };
  }

  const keys = new Set(tokens);
  const families = [];
  const authoredIds = [];

  for (const key of keys) {
    if (key.startsWith('authored:')) {
      const id = key.slice('authored:'.length).trim();
      if (id) authoredIds.push(id);
    } else {
      families.push(key);
    }
  }

  if (families.length === 0 && authoredIds.length === 0) {
    return { mode: 'all' };
  }
  return { mode: 'set', keys, families, authoredIds };
}

/**
 * level / familyFilter に合致する問題プールを返す。
 * 現行 bank.problems / authored.problems 構造に準拠。
 */
export function poolFor(bank, level = 0, familyFilter = 'all', authored = null) {
  const parsed = parseFamilyFilter(familyFilter);
  const lv = Number.isInteger(level) ? level : 0;
  const allProblems = [...(bank?.problems ?? []), ...(authored?.problems ?? [])];

  return allProblems.filter((p) => {
    const pLevel = p.level ?? 6;
    const levelMatch = lv === 0 || pLevel === lv;
    if (!levelMatch) return false;
    if (parsed.mode === 'all') return true;
    const key = p.family ?? (p.category ? `authored:${p.category}` : '');
    return parsed.keys.has(key);
  });
}
```

### 1.2 `FAMILY_TEXTBOOK_MAP`（全42種 `family` ＋ 現行 `level6.json` 11種 ＋ 新規提案カテゴリ）

```javascript
export const FAMILY_TEXTBOOK_MAP = Object.freeze({
  // --- 第一部 第1章 基本型と「変形」の哲学 ---
  arithmetic:                { part: '第一部', chapter: '第1章', section: '1.1', title: '等差型・等比型・階差型・階比型' },
  geometric:                 { part: '第一部', chapter: '第1章', section: '1.1', title: '等差型・等比型・階差型・階比型' },
  arithmetic_difference:     { part: '第一部', chapter: '第1章', section: '1.1', title: '等差型・等比型・階差型・階比型' },
  polynomial_difference:     { part: '第一部', chapter: '第1章', section: '1.1', title: '等差型・等比型・階差型・階比型' },
  cases_arithmetic:          { part: '第一部', chapter: '第1章', section: '1.1', title: '等差型・等比型・階差型・階比型' },
  cases_geometric:           { part: '第一部', chapter: '第1章', section: '1.1', title: '等差型・等比型・階差型・階比型' },
  cases_reset:               { part: '第一部', chapter: '第1章', section: '1.1', title: '等差型・等比型・階差型・階比型' },
  scaled_constant:           { part: '第一部', chapter: '第1章', section: '1.2', title: '定数型と不変量' },
  cases_constant:            { part: '第一部', chapter: '第1章', section: '1.2', title: '定数型と不変量' },

  // --- 第一部 第2章 線形2項間漸化式 ---
  affine:                    { part: '第一部', chapter: '第2章', section: '2.1', title: '特性方程式型' },
  cases_affine:              { part: '第一部', chapter: '第2章', section: '2.1', title: '特性方程式型' },
  cases_affine_fixed:        { part: '第一部', chapter: '第2章', section: '2.1', title: '特性方程式型' },
  polynomial_forcing:        { part: '第一部', chapter: '第2章', section: '2.2', title: '非斉次型' },
  shifted_scaled:            { part: '第一部', chapter: '第2章', section: '2.2', title: '非斉次型' },
  difference_scaled:         { part: '第一部', chapter: '第2章', section: '2.2', title: '非斉次型' },
  cases_exponential_forcing: { part: '第一部', chapter: '第2章', section: '2.2', title: '非斉次型' },
  factorial_ratio:           { part: '第一部', chapter: '第2章', section: '2.3', title: '係数が n に依存する型' },
  ratio_power:               { part: '第一部', chapter: '第2章', section: '2.3', title: '係数が n に依存する型' },
  scaled_affine:             { part: '第一部', chapter: '第2章', section: '2.3', title: '係数が n に依存する型' },

  // --- 第一部 第3章 非線形2項間漸化式 ---
  reciprocal_affine:         { part: '第一部', chapter: '第3章', section: '3.1', title: '逆数型・べき乗対数型' },
  reciprocal_forcing:        { part: '第一部', chapter: '第3章', section: '3.1', title: '逆数型・べき乗対数型' },
  reciprocal_scaled:         { part: '第一部', chapter: '第3章', section: '3.1', title: '逆数型・べき乗対数型' },
  cases_logarithmic:         { part: '第一部', chapter: '第3章', section: '3.1', title: '逆数型・べき乗対数型' },
  cases_shifted_logarithmic: { part: '第一部', chapter: '第3章', section: '3.1', title: '逆数型・べき乗対数型' },
  mobius:                    { part: '第一部', chapter: '第3章', section: '3.2', title: '一次分数型' },

  // --- 第一部 第4章 多項間・連立・特殊な漸化式 ---
  second_order:              { part: '第一部', chapter: '第4章', section: '4.1', title: '隣接3項間・隣接多項型・非隣接2項型' },
  forced_second:             { part: '第一部', chapter: '第4章', section: '4.1', title: '隣接3項間・隣接多項型・非隣接2項型' },
  scaled_second_order:       { part: '第一部', chapter: '第4章', section: '4.1', title: '隣接3項間・隣接多項型・非隣接2項型' },
  multiplicative_second:     { part: '第一部', chapter: '第4章', section: '4.1', title: '隣接3項間・隣接多項型・非隣接2項型' },
  cases_second_distinct:     { part: '第一部', chapter: '第4章', section: '4.1', title: '隣接3項間・隣接多項型・非隣接2項型' },
  cases_second_repeated:     { part: '第一部', chapter: '第4章', section: '4.1', title: '隣接3項間・隣接多項型・非隣接2項型' },
  cases_second_forced:       { part: '第一部', chapter: '第4章', section: '4.1', title: '隣接3項間・隣接多項型・非隣接2項型' },
  cases_second_single_mode:  { part: '第一部', chapter: '第4章', section: '4.1', title: '隣接3項間・隣接多項型・非隣接2項型' },
  cases_second_zero:         { part: '第一部', chapter: '第4章', section: '4.1', title: '隣接3項間・隣接多項型・非隣接2項型' },
  coupled_symmetric:         { part: '第一部', chapter: '第4章', section: '4.2', title: '連立漸化式' },
  coupled_weighted:          { part: '第一部', chapter: '第4章', section: '4.2', title: '連立漸化式' },
  coupled_forced:            { part: '第一部', chapter: '第4章', section: '4.2', title: '連立漸化式' },
  coupled_scaled:            { part: '第一部', chapter: '第4章', section: '4.2', title: '連立漸化式' },
  pure_sum:                  { part: '第一部', chapter: '第4章', section: '4.3', title: '和 S_n を含む漸化式・立式と確率漸化式' },
  pure_sum_scaled:           { part: '第一部', chapter: '第4章', section: '4.3', title: '和 S_n を含む漸化式・立式と確率漸化式' },
  sum_relation:              { part: '第一部', chapter: '第4章', section: '4.3', title: '和 S_n を含む漸化式・立式と確率漸化式' },
  weighted_sum:              { part: '第一部', chapter: '第4章', section: '4.3', title: '和 S_n を含む漸化式・立式と確率漸化式' },

  // --- Lv.6 authored カテゴリ（現行 level6.json の実 id 11種） ---
  'authored:gauss':               { part: '第一部', chapter: '第4章', section: '4.4', title: 'ガウス記号を含む漸化式' },
  'authored:four_term':           { part: '第一部', chapter: '第4章', section: '4.1', title: '隣接3項間・隣接多項型・非隣接2項型' },
  'authored:newton':              { part: '第四部', chapter: '第14章', section: '14.1', title: 'ニュートン法と平方根の計算' },
  'authored:symmetric':           { part: '第一部', chapter: '第3章', section: '3.3', title: '三角関数・双曲線関数置換と対称式' },
  'authored:trigonometric':       { part: '第一部', chapter: '第3章', section: '3.3', title: '三角関数・双曲線関数置換と対称式' },
  'authored:nonadjacent':         { part: '第一部', chapter: '第4章', section: '4.1', title: '隣接3項間・隣接多項型・非隣接2項型' },
  'authored:two_dimensional':     { part: '第四部', chapter: '第13章', section: '13.3', title: '2変数漸化式と数え上げ' },
  'authored:generating_functions': { part: '第三部', chapter: '第10章', section: '10.1', title: '形式的べき級数と母関数' },
  'authored:number_theory':       { part: '第四部', chapter: '第13章', section: '13.1', title: '連分数とユークリッドの互除法' },
  'authored:advanced_extensions': { part: '第二部', chapter: '第6章', section: '6.2', title: '発展・入試難関演習' },
  'authored:other':               { part: '第二部', chapter: '第6章', section: '6.2', title: '発展・入試難関演習' },
});
```

### 1.3 `formatSumNotation(text, family)`（総和の $\sum \to S_n$ 表示変換）

```javascript
export const SUM_NOTATION_FAMILIES = new Set([
  'pure_sum',
  'pure_sum_scaled',
  'sum_relation',
  'weighted_sum',
  'difference_scaled',
]);

/**
 * 総和系問題の TeX 配列・文字列内の \sum_{k=1}^{...} a_k を S_{...} 表記へ変換する。
 */
export function formatSumTex(tex, family) {
  if (typeof tex !== 'string' || !SUM_NOTATION_FAMILIES.has(family)) {
    return tex;
  }
  return tex.replace(
    /\\sum_\{k=1\}\^\{(1|n\+1|n)\}\s*a_\{?k\}?/g,
    (_, upper) => `S_{${upper}}`
  );
}

/**
 * statement オブジェクト（initials_tex / recurrences_tex）に S_n 表記と定義文を適用する。
 */
export function formatSumStatement(statement, family) {
  if (!statement || !SUM_NOTATION_FAMILIES.has(family)) return statement;
  const initials_tex = (statement.initials_tex ?? []).map((t) => formatSumTex(t, family));
  const recurrences_tex = (statement.recurrences_tex ?? []).map((t) => formatSumTex(t, family));
  const note = 'ただし，S_n = \\sum_{k=1}^{n} a_k とする．';
  const instruction = statement.instruction?.includes('S_n')
    ? statement.instruction
    : `${statement.instruction ?? ''}\n${note}`.trim();

  return { ...statement, instruction, initials_tex, recurrences_tex };
}
```

---

## 2. `app.js` / `index.html` 改修のポイント

### 2.1 `index.html` 追加要素
```html
<!-- 演習ヘッダ付近 -->
<div class="exercise-meta">
  <span id="from-badge" class="badge badge-from" hidden></span>
  <span id="problem-family" class="badge badge-family"></span>
</div>

<!-- 解答エリア (#answer 内) -->
<p id="textbook-ref" class="textbook-ref" hidden></p>
```

### 2.2 `app.js` 改修関数（`parseUrlParams`・`renderFromBadge`・`renderFamilyHint`・`renderTextbookRef`・`history.replaceState`）
* `load()` 内で `bank` と `authored` の両方を `Promise.allSettled` で読み込んだ後に `parseUrlParams()` を実行する。
* 優先順位：`?problem=` ＞ `?batch=` ＞ `?family=`（カンマ区切り可）＋ `?level=0..6` ＋ `?mode=batch` ＋ `?blind=1` ＋ `?from=<sec>`。
* `?blind=1` 時は解答を開くまで `#problem-family` を「型：非表示（型判別モード）」とし、解答を開いたタイミングで `#revealed-family` と `#textbook-ref`（`FAMILY_TEXTBOOK_MAP` 参照）を同時に表示する。
* `renderProblem()` 内の `history.replaceState` では `?problem=<ID>&level=<L>` に加えて `family`・`blind`・`from` を維持する。
