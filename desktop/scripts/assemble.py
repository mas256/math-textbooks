#!/usr/bin/env python3
"""Make desktop/dist, the pages inside the app, from the assembled site.

  python3 recurrence/scripts/assemble-site.py
  MATHJAX_DIR=... python3 desktop/scripts/assemble.py

MATHJAX_DIR holds the npm packages mathjax@4.0.0 (as package/) and
@mathjax/mathjax-newcm-font@4.0.0 (as font/package/), since the app works
without a network.
"""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[2]
SITE, WEB, DIST = ROOT / "site", ROOT / "desktop/web", ROOT / "desktop/dist"
MATHJAX = Path(os.environ["MATHJAX_DIR"])


def replace(text: str, old: str, new: str, count: int = 1) -> str:
    if text.count(old) != count:
        raise ValueError(f"expected {count} of {old!r}, found {text.count(old)}")
    return text.replace(old, new)


def cut(text: str, start: str, end: str) -> str:
    """Remove from `start` to the first `end` after it."""
    i = text.index(start)
    return text[:i] + text[text.index(end, i) + len(end):]


if DIST.exists():
    shutil.rmtree(DIST)
DIST.mkdir()
for folder in ("recurrence", "integral", "practice", "equashare"):
    shutil.copytree(SITE / folder, DIST / folder)
(DIST / "recurrence/textbook.html").unlink()
shutil.copyfile(SITE / "shell.css", DIST / "shell.css")
(DIST / "desktop").mkdir()
for name in ("shell.js", "app.css", "recurrence.mjs"):
    shutil.copyfile(WEB / name, DIST / "desktop" / name)
(DIST / "index.html").write_text('<!doctype html><meta charset="utf-8"><meta http-equiv="refresh" content="0;url=recurrence/">\n')
shutil.copyfile(MATHJAX / "package/tex-svg.js", DIST / "practice/tex-svg.js")
shutil.copytree(MATHJAX / "font/package/svg/dynamic", DIST / "practice/font/svg/dynamic")
# commands such as boldsymbol are loaded the first time a formula uses them
shutil.copytree(MATHJAX / "package/input/tex/extensions", DIST / "practice/input/tex/extensions")
(DIST / "practice/a11y").mkdir()
shutil.copyfile(MATHJAX / "package/a11y/assistive-mml.js", DIST / "practice/a11y/assistive-mml.js")

# The pages carry ?v=REVISION for the caches of the web site. The app has none.
for path in [p for p in DIST.rglob("*") if p.suffix in (".html", ".js", ".mjs") and "equashare" not in p.parts]:
    if "a11y" in path.parts or "font" in path.parts or path.name == "tex-svg.js":
        continue
    path.write_text(re.sub(r"\?v=[0-9a-f]{40}", "", path.read_text()))

config = DIST / "practice/mathjax-config.js"
# MathJax has no Japanese speech. Instead of its English one, each formula gets
# hidden MathML, which screen readers read in their own language.
config.write_text(replace(config.read_text(), "window.MathJax = {\n",
    "window.MathJax = {\n"
    "  loader: { load: ['a11y/assistive-mml'], paths: { 'mathjax-newcm': new URL('font', document.currentScript.src).href } },\n"
    "  options: { enableSpeech: false, enableBraille: false, enableEnrichment: false, enableComplexity: false, enableExplorer: false,\n"
    "    enableAssistiveMml: true, menuOptions: { settings: { speech: false, braille: false, enrich: false, assistiveMml: true } } },\n"))
practice = DIST / "practice/practice.js"
practice.write_text(replace(practice.read_text(), "https://cdn.jsdelivr.net/npm/mathjax@4.0.0/tex-svg.js", "../practice/tex-svg.js"))

for page in ("recurrence", "integral"):
    path = DIST / page / "index.html"
    text = path.read_text()
    text = re.sub(r'  <link [^>]*https://fonts\.[^>]*>\n', "", text)
    text = cut(text, '  <script type="speculationrules">', "</script>\n")
    text = re.sub(r'<meta name="bookshelf-[^>]*>', "", text)
    text = replace(text, "https://cdn.jsdelivr.net/npm/mathjax@4.0.0/tex-svg.js", "../practice/tex-svg.js")
    text = replace(text, '<script type="module" src="../shell.js"></script>',
        '<link rel="stylesheet" href="../desktop/app.css">\n  <script>window.desktopApp = true</script>\n'
        '  <script type="module" src="../desktop/shell.js"></script>')
    text = replace(text, " — 数学書の本棚</title>", " — 数学演習ラボ</title>")
    text = replace(text, "（新しいタブ）", "")
    text = replace(text, 'title="この問題のリンクをコピー">リンク<', 'title="この問題の番号をコピー">番号<')
    text = replace(text, "この問題セットのリンクをコピー", "この問題セットの番号をコピー")
    text = cut(text, '<a href="../">数学書の本棚へ戻る', "</a>")
    if page == "recurrence":
        text = replace(text, "Leanで初期値・全ての添字での漸化式・一般項の一意性・分母や正値の条件を証明しています。別解の途中式は有限項の厳密計算で確認したもので、Leanの証明対象ではありません。",
            "教科書サイトの問題（番号の最後が3桁）は、Leanで初期値・全ての添字での漸化式・一般項の一意性・分母や正値の条件を証明しています。その場で作った問題は、有限項の厳密計算で確かめています。")
        text = replace(text, "（Rust）が登録した解法の型から作った問題です。更新を依頼したときにまとめて生成し、全問をLeanで検証してから公開します。次の更新までは同じ問題から出題します。",
            "（Rust）が、登録した解法の型と係数を選んで、その場で作ります。答えは出題の前に、初期条件と漸化式を n=1〜20 の厳密計算で確かめます。番号の最後が3桁の問題は、教科書サイトと同じ問題です。")
        text = replace(text, "難易度6は事前作成した固定問題で、更新しても変わりません。", "難易度6は事前作成した固定問題です。")
        text = replace(text, "同じ設定では、出題済みの問題を一巡するまで重複させません。", "最近出した問題を避け、まだ出していない型から順に選びます。")
        text = replace(text, "検証済みの問題を準備しています。", "問題を準備しています。")
        text = cut(text, '    <details id="generation-details"', "</details>\n")
    else:
        text = replace(text, "問題は、ブラウザーの中で動く生成エンジン", "問題は、アプリの中で動く生成エンジン")
    path.write_text(text)

# The summary of the bank is not shown in the app.
app = DIST / "recurrence/app.js"
app.write_text(replace(app.read_text(), "  renderGenerationSummary();\n", ""))

def crate_licenses() -> str:
    """The licenses of the Rust libraries in the app, from their sources."""
    run = subprocess.run(["cargo", "metadata", "--format-version", "1", "--locked", "--filter-platform", "x86_64-pc-windows-gnu"],
                         cwd=ROOT / "desktop", capture_output=True, text=True, check=True)
    texts: dict[str, list[str]] = {}
    for package in json.loads(run.stdout)["packages"]:
        if not (package["source"] or "").startswith("registry"):
            continue
        files = [p for p in Path(package["manifest_path"]).parent.iterdir()
                 if p.is_file() and re.match(r"(LICEN[SC]E|COPYING|NOTICE)", p.name, re.I)]
        # one license is enough where the user may choose
        chosen = [p for p in files if "MIT" in p.name.upper()] or files
        body = "\n\n".join(p.read_text(errors="replace").strip() for p in sorted(chosen)) or f"License: {package['license']}"
        texts.setdefault(body, []).append(f"{package['name']} {package['version']}（{package['license']}）")
    return "\n\n".join(f"{'=' * 70}\n" + "\n".join(names) + f"\n{'=' * 70}\n\n{body}" for body, names in texts.items())


mathjax_license = f"{'=' * 70}\nMathJax 4.0.0、MathJax NewCM font 4.0.0\n{'=' * 70}\n\n" + (MATHJAX / "package/LICENSE").read_text()
(DIST / "licenses.txt").write_text("\n\n".join([(WEB / "licenses.txt").read_text(), mathjax_license, crate_licenses()]))

outside = [f"{p.relative_to(DIST)}: {m}" for p in DIST.rglob("*") if p.suffix in (".html", ".css") and "equashare" not in p.parts
           for m in re.findall(r'(?:src|<link[^>]*href)="(https?:[^"]*)"|url\(["\']?(https?:[^)]*)', p.read_text()) if any(m)]
if outside:
    raise SystemExit("the pages load something from outside:\n" + "\n".join(outside))
size = sum(p.stat().st_size for p in DIST.rglob("*") if p.is_file())
print(f"desktop/dist: {sum(p.is_file() for p in DIST.rglob('*'))} files, {size / 1e6:.1f} MB")
