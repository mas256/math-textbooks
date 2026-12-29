// アプリの外枠。サイトの shell.js の代わりに使う（教科書の一覧や検索はない）。
const THEME_KEY = "bookshelf:theme";
const page = document.body.dataset.page;
const PAGES = { recurrence: "漸化式", integral: "積分" };

const el = (tag, props = {}, ...children) => {
  const node = document.createElement(tag);
  for (const [name, value] of Object.entries(props)) if (value !== undefined) node.setAttribute(name, value);
  node.append(...children);
  return node;
};

// 番号、番号をコンマで並べたもの、または教科書サイトの共有リンクから、開く URL を作る。
export function target(text, current = page) {
  let ids = text.trim(), kind = current;
  if (/^https?:/.test(ids)) {
    let url;
    try { url = new URL(ids); } catch { return null; }
    kind = Object.keys(PAGES).find((name) => url.pathname.includes(`/${name}/`));
    ids = url.searchParams.get("problem") ?? url.searchParams.get("batch") ?? "";
  }
  const list = ids.split(/[,、\s]+/).filter(Boolean);
  if (!kind || !list.length || !list.every((id) => /^[0-9A-Za-z]+(-[0-9A-Za-z]+)*$/.test(id))) return null;
  return `../${kind}/?${list.length > 1 ? "batch" : "problem"}=${list.join(",")}`;
}

const link = (href, label, props = {}) => el("a", { href, ...props }, el("span", {}, label));
const input = el("input", { type: "text", id: "open-id", placeholder: "番号か共有リンク", autocomplete: "off", spellcheck: "false" });
const status = el("p", { class: "open-status", role: "status" });
const form = el("form", { class: "open-form" },
  el("label", { for: "open-id", class: "shell-nav-label" }, `${PAGES[page]}の番号から開く`),
  el("div", { class: "open-row" }, input, el("button", { type: "submit" }, "開く")), status);
form.addEventListener("submit", (event) => {
  event.preventDefault();
  const url = target(input.value);
  if (url) location.href = url;
  else status.textContent = "番号か共有リンクを入れてください。";
});

document.getElementById("shell-sidebar").replaceChildren(
  el("a", { class: "shell-brand", href: "../recurrence/" },
    el("span", { class: "shell-brand-mark", "aria-hidden": "true" }, el("span"), el("span"), el("span")), "数学演習ラボ"),
  el("nav", { class: "shell-nav", "aria-label": "アプリ内" },
    el("div", { class: "shell-nav-group" },
      ...Object.entries(PAGES).map(([name, label]) =>
        link(`../${name}/`, `${label}の問題生成`, { "aria-current": name === page ? "page" : undefined }))),
    el("div", { class: "shell-nav-group" },
      el("p", { class: "shell-nav-label" }, "道具"),
      link("../equashare/", "Equashare", { target: "_blank" })),
    form),
  el("div", { class: "shell-sidebar-foot" },
    link("https://mas256.github.io/math-textbooks/", "数学書の本棚（Web）", { target: "_blank" }),
    link("../licenses.txt", "使っているソフトウェア", { target: "_blank" })));

const menuButton = document.getElementById("menu-toggle");
const backdrop = el("div", { class: "shell-backdrop" });
document.body.append(backdrop);
const setMenu = (open) => {
  document.body.classList.toggle("shell-open", open);
  menuButton.setAttribute("aria-expanded", String(open));
  if (open) document.querySelector("#shell-sidebar a").focus();
};
menuButton.addEventListener("click", () => setMenu(!document.body.classList.contains("shell-open")));
backdrop.addEventListener("click", () => setMenu(false));
document.addEventListener("keydown", (event) => {
  if (event.key === "Escape" && document.body.classList.contains("shell-open")) { setMenu(false); menuButton.focus(); }
});

const themeButton = document.getElementById("theme-toggle");
const applyTheme = (theme) => {
  document.documentElement.dataset.theme = theme;
  themeButton.textContent = theme === "dark" ? "☀" : "☾";
  themeButton.setAttribute("aria-label", theme === "dark" ? "明るい表示に切り替え" : "暗い表示に切り替え");
  themeButton.title = themeButton.getAttribute("aria-label");
};
applyTheme(document.documentElement.dataset.theme === "light" ? "light" : "dark");
themeButton.addEventListener("click", () => {
  const next = document.documentElement.dataset.theme === "light" ? "dark" : "light";
  applyTheme(next);
  try { localStorage.setItem(THEME_KEY, next); } catch { /* 保存できなくても使える */ }
});
