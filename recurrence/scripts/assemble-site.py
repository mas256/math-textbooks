#!/usr/bin/env python3
"""Assemble the same static files tested locally and uploaded to Pages."""
import html
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[2]
# A regeneration run deploys the bank commit it created, not the dispatch commit.
revision = os.environ.get("SITE_REVISION") or os.environ.get("GITHUB_SHA") or subprocess.check_output(
    ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True
).strip()
if not re.fullmatch(r"[0-9a-f]{40}", revision):
    raise ValueError("Expected a full site commit SHA")
source = ROOT / "recurrence"
lock = json.loads((source / "engine-lock.json").read_text())
manifest = json.loads((source / "bank" / "manifest.json").read_text())
if manifest.get("engine_revision") != lock["revision"] or manifest.get("engine_version") != lock["version"]:
    raise ValueError("The problem bank was not generated with the locked engine; regenerate it")
integral = ROOT / "integral"
engine = Path(os.environ.get("INTEGRAL_ENGINE") or integral / "engine")
if not (engine / "integral_lab_bg.wasm").is_file():
    raise FileNotFoundError(f"Build the integral engine first; {engine} has no integral_lab_bg.wasm (see integral/README.md)")
site = ROOT / "site"
if site.exists():
    shutil.rmtree(site)
site.mkdir()
SHARED = ("shell.css", "shell.js", "lib.js", "styles.css", "app.js", "book.js")
for name in ("index.html", "books.json") + SHARED:
    shutil.copyfile(ROOT / name, site / name)
# All pages import the same versioned lib.js so they share one module instance.
for name in ("shell.js", "app.js", "book.js"):
    path = site / name
    path.write_text(path.read_text().replace('from "./lib.js"', f'from "./lib.js?v={revision}"'))
BOOK_PATH = '<meta name="bookshelf-book-path" content="books/{id}/">' + f'<meta name="bookshelf-revision" content="{revision}">'
(site / "sw.js").write_text((ROOT / "sw.js").read_text().replace("__REVISION__", revision))


def versioned(text, prefix=""):
    names = "|".join(re.escape(prefix + name) for name in SHARED)
    return re.sub(r'((?:src|href)="(?:' + names + r'))(?:\?[^"\s]*)?"',
                  lambda m: m[1] + "?v=" + revision + '"', text)


books = json.loads((ROOT / "books.json").read_text(encoding="utf-8"))
template = (ROOT / "book.html").read_text(encoding="utf-8")
seen = set()
for book in books:
    book_id = book.get("id", "")
    if not re.fullmatch(r"[a-z0-9][a-z0-9-]*", book_id) or book_id in seen:
        raise ValueError(f"Invalid or duplicate book id: {book_id!r}")
    seen.add(book_id)
    title = html.escape(book["title"])
    page = template.replace('<meta charset="utf-8">', '<meta charset="utf-8">\n  <base href="../../">', 1)
    page = page.replace("<title>教科書 — 数学書の本棚</title>",
                        f"<title>{title} — 数学書の本棚</title>\n"
                        f'  <meta name="book-id" content="{html.escape(book_id)}">\n  {BOOK_PATH}', 1)
    page = page.replace('<h1 id="book-title">教科書</h1>', f'<h1 id="book-title">{title}</h1>', 1)
    page = page.replace('<span aria-current="page" id="crumb-title">…</span>',
                        f'<span aria-current="page" id="crumb-title">{title}</span>', 1)
    target_dir = site / "books" / book_id
    target_dir.mkdir(parents=True)
    (target_dir / "index.html").write_text(versioned(page), encoding="utf-8")
# The Equashare web app is built from the commit in equashare-lock.json into equashare/
# (.github/actions/build-equashare); it is not committed to this repository.
equashare = Path(os.environ.get("EQUASHARE_DIST") or ROOT / "equashare")
if not (equashare / "index.html").is_file():
    raise FileNotFoundError(f"Build the Equashare web app first; {equashare} has no index.html (see README)")
shutil.copytree(equashare, site / "equashare")
def copy(folder, names):
    (site / folder).mkdir()
    for name in names:
        shutil.copyfile(ROOT / folder / name, site / folder / name)


def add_version(path, *names):
    """Append ?v= to quoted references; sw.js keeps versioned URLs unchanged."""
    text = path.read_text()
    for name in names:
        text, count = re.subn("(['\"])" + re.escape(name) + "\\1", lambda m: m[1] + name + "?v=" + revision + m[1], text)
        if not count:
            raise ValueError(f"{path} does not refer to {name}")
    path.write_text(text)


copy("practice", ("practice.css", "practice.js", "text.mjs", "mathjax-config.js"))
add_version(site / "practice/practice.js", "./text.mjs")
copy("recurrence", ("index.html", "textbook.html", "app.js", "model.mjs"))
target = site / "recurrence"
(target / "data").mkdir()
for name in ("problems.json", "manifest.json"):
    shutil.copyfile(source / "bank" / name, target / "data" / name)
shutil.copyfile(source / "ids.json", target / "data/ids.json")
shutil.copyfile(source / "authored/level6.json", target / "data/level6.json")
copy("integral", ("index.html", "app.js", "model.mjs", "worker.js"))
shutil.copytree(engine, site / "integral/engine")
index = site / "index.html"
index.write_text(versioned(index.read_text()).replace("</head>", "  " + BOOK_PATH + "\n</head>", 1))
for folder in ("recurrence", "integral"):
    target = site / folder
    index = target / "index.html"
    add_version(index, "../practice/practice.css", "../practice/mathjax-config.js", "app.js")
    text = index.read_text()
    if folder == "recurrence":
        text = text.replace("</head>", '<meta name="recurrence-site-revision" content="' + revision + '"></head>')
    index.write_text(versioned(text, "../").replace("</head>", BOOK_PATH + "</head>", 1))
    add_version(target / "app.js", "./model.mjs", "../practice/practice.js")
    add_version(target / "model.mjs", "../practice/text.mjs")
add_version(site / "integral/app.js", "./worker.js")
add_version(site / "integral/worker.js", "./engine/integral_lab.js")
# The wasm-bindgen glue resolves the module relative to itself, which drops its query.
add_version(site / "integral/engine/integral_lab.js", "integral_lab_bg.wasm")
print(f"Assembled Pages site {revision} with problem bank seed {manifest['seed']}")
