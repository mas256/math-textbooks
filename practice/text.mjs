// 問題生成の2つのページ（recurrence/・integral/）が共有する、DOMを使わない処理。

// Authored prose uses $...$ and \[...\]; generated explanations use \(...\).
// Return text/math tokens rather than interpreting arbitrary HTML or Markdown.
export function mathTextParts(text) {
  const parts = [];
  const pattern = /\\\[([\s\S]*?)\\\]|\\\(([\s\S]*?)\\\)|\$([^$]*?)\$/g;
  let start = 0;
  for (const match of text.matchAll(pattern)) {
    if (match.index > start) parts.push({type:'text', text:text.slice(start, match.index)});
    parts.push({type:match[1] === undefined ? 'inline' : 'display', text:match[1] ?? match[2] ?? match[3]});
    start = match.index + match[0].length;
  }
  if (start < text.length) parts.push({type:'text', text:text.slice(start)});
  return parts;
}

export const escapeTex = text => text.replace(/[\\%&#_${}~^]/g, char => ({
  '\\':'\\textbackslash{}', '~':'\\textasciitilde{}', '^':'\\textasciicircum{}'
}[char] || '\\' + char));

// 「計14問：難易度1・2を各2問、3・4を各4問。」を、まとめて出題の組の定数から作る。
export function batchSummary(counts) {
  const groups = new Map();
  for (const [level, count] of Object.entries(counts)) {
    if (!groups.has(count)) groups.set(count, []);
    groups.get(count).push(level);
  }
  const total = Object.values(counts).reduce((sum, n) => sum + n, 0);
  return `計${total}問：難易度${[...groups].map(([count, levels]) => `${levels.join('・')}を各${count}問`).join('、')}。`;
}

// URL で指定された出題。level は問題も組も指定されていないときだけ使う。
export function requestFrom(href, maxLevel) {
  const params = new URL(href).searchParams;
  const problem = params.get('problem');
  const batch = params.get('batch');
  const level = Number(params.get('level'));
  return {problem, batch: batch ? batch.split(',') : null,
    level: !problem && !batch && Number.isInteger(level) && level >= 1 && level <= maxLevel ? level : null};
}

export function problemUrl(href, ids, key = 'problem') {
  const url = new URL(href);
  url.search = ''; url.hash = '';
  url.searchParams.set(key, ids);
  return url.href;
}
