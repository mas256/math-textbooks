// 本棚の各ページで共通に使うデータの読み込みと整形。
// books.json の一覧と、各教科書の Pages が公開する catalog.json を扱う。

export const SITE_ROOT = new URL("./", import.meta.url);
const LAST_OPENED_KEY = "bookshelf:last-opened";
const SEMVER = /^v\d+\.\d+\.\d+$/;

export function siteUrl(path) {
  return new URL(path, SITE_ROOT).href;
}

// 組み立て後のサイトは books/<id>/、リポジトリ直下での確認時は book.html?id=<id> を使う。
export function bookUrl(book) {
  const pattern = document.querySelector('meta[name="bookshelf-book-path"]')?.content || "book.html?id={id}";
  return siteUrl(pattern.replace("{id}", encodeURIComponent(book.id)));
}

export function bookColor(index) {
  return `var(--book-${index % 6})`;
}

// 取得したデータはこの端末に保存し、次回からは保存分をすぐ使う。
// 保存分を使ったときも毎回取り直し、内容が変わっていれば開いているページに反映する。
const CACHE_PREFIX = "bookshelf:cache:";
const KEEP_MS = 30 * 24 * 60 * 60 * 1000;
export const REVISION = document.querySelector('meta[name="bookshelf-revision"]')?.content || "dev";

function readCache(key) {
  try {
    const entry = JSON.parse(localStorage.getItem(CACHE_PREFIX + key) || "null");
    if (entry && Date.now() - entry.at < KEEP_MS) return entry;
  } catch {
    // Unreadable storage behaves like an empty cache.
  }
  return null;
}

function writeCache(key, data) {
  try {
    localStorage.setItem(CACHE_PREFIX + key, JSON.stringify({ at: Date.now(), data }));
  } catch {
    // Storage may be full or disabled; the data was still used for this page.
  }
}

// Stale-while-revalidate: `first` is a valid saved copy (or the network response), and
// `update` resolves to newer data when the server has something else, otherwise to null.
function cachedJson(key, url, validate) {
  const refresh = async () => {
    // "no-cache" asks the server every time; unchanged files are answered without a body.
    const response = await fetch(url, { cache: "no-cache" });
    if (!response.ok) throw new Error(new URL(url).pathname + ": " + response.status);
    const data = await response.json();
    const value = validate(data);
    writeCache(key, data);
    return { data, value };
  };
  const hit = readCache(key);
  if (hit) {
    try {
      const value = validate(hit.data);
      const saved = JSON.stringify(hit.data);
      const update = refresh()
        .then((fresh) => (JSON.stringify(fresh.data) === saved ? null : fresh.value))
        .catch(() => null);
      return { first: Promise.resolve(value), update };
    } catch {
      // A saved copy that no longer validates is ignored.
    }
  }
  return { first: refresh().then((fresh) => fresh.value), update: Promise.resolve(null) };
}

function validateBooks(books) {
  if (!Array.isArray(books)) throw new Error("books.json must be an array");
  return books.map((book, index) => ({ ...book, index }));
}

let booksPromise;
export function loadBooks() {
  // The key includes the deployed revision so a new deploy reads the new list at once.
  booksPromise ??= cachedJson("books:" + REVISION, siteUrl("books.json"), validateBooks).first;
  try {
    for (const key of Object.keys(localStorage)) {
      if (key.startsWith(CACHE_PREFIX + "books:") && key !== CACHE_PREFIX + "books:" + REVISION) localStorage.removeItem(key);
    }
  } catch {
    // Nothing to clean up without storage.
  }
  return booksPromise;
}

const catalogs = new Map();
function catalogEntry(book) {
  if (!catalogs.has(book.site)) {
    const site = new URL(book.site);
    const entry = site.protocol !== "https:"
      ? { first: Promise.reject(new Error("Pages URLはHTTPSで指定してください")), update: Promise.resolve(null) }
      : cachedJson("catalog:" + book.site, new URL("catalog.json", site).href, validateCatalog);
    catalogs.set(book.site, entry);
    entry.update.then((catalog) => {
      if (catalog) entry.first = Promise.resolve(catalog);
    });
  }
  return catalogs.get(book.site);
}

export function loadCatalog(book) {
  return catalogEntry(book).first;
}

// 保存分を表示した後に新しい公開情報が届いたときだけ、render をもう一度呼ぶ。
export function onCatalogUpdate(book, render) {
  catalogEntry(book).update.then((catalog) => {
    if (catalog) render(catalog);
  });
}

export function pdfUrl(book, info, development = false, page = 0) {
  // Encode the title as a filename, including characters such as # and %.
  const url = new URL(encodeURIComponent(info.pdf), book.site);
  if (development) url.searchParams.set("sha", info.sha256);
  if (page > 0) url.hash = "page=" + page;
  return url.href;
}

function cleanToc(entries, depth = 1) {
  if (!Array.isArray(entries)) return [];
  const result = [];
  for (const entry of entries) {
    if (!entry || typeof entry.title !== "string" || !entry.title.trim()) continue;
    const item = { title: entry.title.trim() };
    if (Number.isInteger(entry.page) && entry.page > 0) item.page = entry.page;
    if (depth < 2) {
      if (typeof entry.part === "string" && entry.part.trim()) item.part = entry.part.trim();
      const sections = cleanToc(entry.sections, depth + 1);
      if (sections.length) item.sections = sections;
    }
    result.push(item);
  }
  return result;
}

function cleanHistory(rows) {
  if (!Array.isArray(rows)) return [];
  return rows.filter((row) => row && SEMVER.test(row.version) && Number.isFinite(Date.parse(row.published_at)));
}

export function validateCatalog(catalog) {
  if (catalog.schema_version !== 1 || typeof catalog.title !== "string" || !catalog.title) {
    throw new Error("公開PDF情報の形式が正しくありません");
  }
  if (!catalog.release) throw new Error("正式Release情報がありません");
  for (const [kind, info] of [["release", catalog.release], ["latest", catalog.latest]]) {
    if (!info) continue;
    if (!SEMVER.test(info.version)
      || !/^[a-f0-9]{64}$/.test(info.sha256)
      || !Number.isFinite(Date.parse(info.updated_at))) {
      throw new Error("公開PDFのバージョン・日時・SHA-256が正しくありません");
    }
    const expected = (kind === "latest" ? "latest-" : "") + catalog.title + "-" + info.version + ".pdf";
    if (info.pdf !== expected || /[\\/]/.test(info.pdf)) {
      throw new Error("公開PDFのファイル名が正しくありません");
    }
    if (info.mobile) {
      const mobileExpected = (kind === "latest" ? "latest-" : "")
        + catalog.title + "-スマホ版-" + info.version + ".pdf";
      if (info.mobile.pdf !== mobileExpected || !/^[a-f0-9]{64}$/.test(info.mobile.sha256)) {
        throw new Error("スマホ版PDFのファイル名・SHA-256が正しくありません");
      }
    }
  }
  // 目次と版の履歴は表示を補うだけなので、不正な項目は捨てて読み込みは続ける。
  return { ...catalog, toc: cleanToc(catalog.toc), history: cleanHistory(catalog.history) };
}

// 目次の左端に出す番号。章のある本では章の番号に合わせ(序章は節が0.1からなので00)、
// 章でない項目は空にする。章のない本では上からの順番を出す。
export function tocNumbers(toc) {
  const chapters = toc.map((entry) => /^第\s*(\d+)\s*章/.exec(entry.title)?.[1]
    ?? (/^序章/.test(entry.title) ? "0" : null));
  const numbered = chapters.some((number) => number !== null);
  return toc.map((_, index) => (numbered ? chapters[index] ?? "" : String(index + 1)))
    .map((number) => number && number.padStart(2, "0"));
}

export function chapterCount(catalog) {
  return catalog.toc.filter((entry) => /^第\s*\d+\s*章/.test(entry.title)).length;
}

const dateFormat = new Intl.DateTimeFormat("ja-JP", {
  timeZone: "Asia/Tokyo", year: "numeric", month: "2-digit", day: "2-digit",
});
const dateTimeFormat = new Intl.DateTimeFormat("ja-JP", {
  timeZone: "Asia/Tokyo", year: "numeric", month: "2-digit", day: "2-digit",
  hour: "2-digit", minute: "2-digit", hourCycle: "h23",
});

export function formatDate(value) {
  return dateFormat.format(new Date(value));
}

export function timeElement(value) {
  const time = document.createElement("time");
  time.dateTime = value;
  time.textContent = formatDate(value);
  time.title = dateTimeFormat.format(new Date(value)) + " JST";
  return time;
}

export function el(tag, attributes = {}, ...children) {
  const node = document.createElement(tag);
  for (const [key, value] of Object.entries(attributes)) {
    if (value === undefined || value === null || value === false) continue;
    if (key === "class") node.className = value;
    else if (key === "style") node.style.cssText = value;
    else if (key === "dataset") Object.assign(node.dataset, value);
    else if (key.startsWith("on")) node.addEventListener(key.slice(2), value);
    else node.setAttribute(key, value === true ? "" : value);
  }
  node.append(...children.flat().filter((child) => child !== undefined && child !== null && child !== false));
  return node;
}

// PDFへのリンク。押したときに「この端末で前回開いた本」として記録する。
export function readingLink(book, href, label, kind, attributes = {}) {
  return el("a", {
    href,
    target: "_blank",
    rel: "noopener noreferrer",
    dataset: { bookId: book.id, kind },
    ...attributes,
  }, label);
}

export function disabledLink(label, attributes = {}) {
  return el("a", { "aria-disabled": "true", ...attributes }, label);
}

export function recordOpened(bookId, kind) {
  try {
    localStorage.setItem(LAST_OPENED_KEY, JSON.stringify({ id: bookId, kind, at: new Date().toISOString() }));
  } catch {
    // Storage can be unavailable (private browsing); the shelf still works without it.
  }
}

export function readLastOpened() {
  try {
    const value = JSON.parse(localStorage.getItem(LAST_OPENED_KEY) || "null");
    if (value && typeof value.id === "string" && Number.isFinite(Date.parse(value.at))) return value;
  } catch {
    // Ignore unreadable or malformed storage.
  }
  return null;
}

document.addEventListener("click", (event) => {
  const link = event.target.closest?.("a[data-book-id][data-kind][href]");
  if (link) recordOpened(link.dataset.bookId, link.dataset.kind);
});
