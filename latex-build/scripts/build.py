#!/usr/bin/env python3
"""LaTeXの原稿を組む。select は変更に関係する文書の選択、documents はそのビルド、book は教科書1冊、finish は教科書の検査と記録。"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from pathlib import Path

OUT = Path("out")
BUILT_LIST = OUT / "built.json"
SELECTED_LIST = OUT / "selected.json"
LATEX_FLAGS = "-halt-on-error -interaction=nonstopmode -file-line-error %O %S"
DOCUMENT_CLASS = re.compile(r"^[^%\n]*\\documentclass\s*(?:\[([^\]]*)\])?\s*\{([^}]*)\}", re.M)
ENGINES = ("platex", "uplatex", "lualatex", "pdflatex", "xelatex")
MAGIC = re.compile(r"^%\s*!TEX\s+(?:TS-)?program\s*=\s*(\w+)", re.M | re.I)


def read(path):
    return path.read_text(encoding="utf-8-sig", errors="replace")


def engine_of(text):
    """原稿のエンジンを決める。`% !TEX program = uplatex` の指定が最優先、次に文書クラス。"""
    magic = MAGIC.search(text)
    if magic:
        return magic.group(1).lower()
    found = DOCUMENT_CLASS.search(text)
    options, name = (found.group(1) or ""), found.group(2)
    options = re.sub(r"%.*", "", options)
    preamble = text.split(r"\begin{document}")[0]
    if name.startswith("ltj") or re.search(r"^[^%\n]*\\usepackage[^\n]*\{(luatexja|fontspec)", preamble, re.M):
        return "lualatex"
    if "uplatex" in [item.strip() for item in options.split(",")] or name.startswith("uj") or name.startswith("ut"):
        return "uplatex"
    return "platex"


def decode(line):
    """pLaTeXは日本語のファイル名をEUCで出すので、行ごとに読み分ける。"""
    try:
        return line.decode("utf-8")
    except UnicodeDecodeError:
        return line.decode("euc_jp", errors="replace")


def latexmk(tex, environment, engine=""):
    """リポジトリごとの .latexmkrc は読まず、ここの設定だけで組む。"""
    engine = engine or engine_of(read(tex))
    if engine not in ENGINES:
        raise ValueError(f"対応していないエンジンの指定です: {engine}")
    command = ["latexmk", "-norc"]
    if engine == "lualatex":
        command += ["-lualatex", f"-lualatex=lualatex {LATEX_FLAGS}"]
    elif engine == "pdflatex":
        command += ["-pdf", f"-pdflatex=pdflatex {LATEX_FLAGS}"]
    elif engine == "xelatex":
        command += ["-pdfxe", f"-xelatex=xelatex {LATEX_FLAGS}"]
    else:
        bib, index = ("upbibtex", "upmendex") if engine == "uplatex" else ("pbibtex", "mendex")
        command += ["-pdfdvi", f"-latex={engine} {LATEX_FLAGS}",
                    "-e", "$dvipdf = 'dvipdfmx %O -o %D %S';",
                    "-e", f"$bibtex = '{bib} %O %B'; $makeindex = '{index} %O -o %D %S';"]
    command += ["-e", "$max_repeat = 5;", tex.name]
    result = subprocess.run(command, cwd=tex.parent, env={**os.environ, "max_print_line": "1000", **environment},
                            stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return engine, result.returncode, "\n".join(map(decode, result.stdout.splitlines()))


def log_problems(log):
    """PDFはできても見過ごせない警告。"""
    problems = []
    for label, pattern in (("未解決の参照", r"There were undefined references|Citation .* undefined"),
                           ("重複したラベル", r"Label .* multiply defined"),
                           ("フォントにない文字", r"Missing character:")):
        if re.search(pattern, log):
            problems.append(label)
    return problems


def first_error(output):
    for line in output.splitlines():
        if re.match(r"(! |dvipdfmx:fatal: |.+\.(tex|sty|cls):\d+: )", line):
            return line.strip()[:200]
    return "ログを確認してください"


def tracked(pattern):
    names = subprocess.check_output(["git", "ls-files", "-z", "--", pattern]).decode().split("\0")
    return [Path(name) for name in names if name]


def git(*arguments):
    return subprocess.run(["git", *arguments], check=True, text=True, stdout=subprocess.PIPE).stdout.strip()


def sources_of(tex, every):
    """この文書に関わるファイル。自分自身と、同じフォルダー以下の部品・図(ほかの文書とそのPDF、説明文は除く)。"""
    others = [other for other in every if other != tex and other.is_relative_to(tex.parent)]
    outputs = [document.with_suffix(".pdf") for document in [tex, *others]]
    return [f":(top,literal){tex.parent}", ":(top,exclude,glob)**/*.md",
            *(f":(top,exclude,literal){path}" for path in [*others, *outputs])]


def source_time(sources):
    """関わるファイルの最終コミット日時。同じ原稿から同じPDFを作るため、\\today とPDFの日時に使う。"""
    return git("log", "-1", "--format=%ct", "--", *sources)


def needs_build(tex, every):
    """PDFがないか、PDFの元になったコミットより後に関わるファイルが変わっていれば組む。

    Pushの差分でなくPDFの記録と比べるので、途中の実行が飛ばされたり失敗したりしても漏れない。
    """
    pdf = str(tex.with_suffix(".pdf"))
    if not git("ls-files", "--", f":(top,literal){pdf}"):
        return True
    commit, built_from = (git("log", "-1", "--format=%H%n%(trailers:key=Built-From,valueonly)", "--",
                              f":(top,literal){pdf}") + "\n").split("\n")[:2]
    base = built_from.strip() or commit
    if subprocess.run(["git", "merge-base", "--is-ancestor", base, "HEAD"], stderr=subprocess.DEVNULL).returncode:
        return True
    return bool(git("rev-list", "-1", f"{base}..HEAD", "--", *sources_of(tex, every)))


def select():
    """組む文書を決める。BUILD_ALL=true なら全文書。"""
    every = [tex for tex in tracked("*.tex") if DOCUMENT_CLASS.search(read(tex))]
    if not every:
        sys.exit("\\documentclass のある .tex がありません")
    targets = every if os.environ.get("BUILD_ALL") == "true" else [tex for tex in every if needs_build(tex, every)]
    OUT.mkdir(exist_ok=True)
    SELECTED_LIST.write_text(json.dumps({"every": [str(tex) for tex in every], "targets": [str(tex) for tex in targets]},
                                        ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"全{len(every)}件のうち{len(targets)}件を組みます", *targets, sep="\n")
    output("GITHUB_OUTPUT", f"count={len(targets)}\n")


def output(variable, text):
    if os.environ.get(variable):
        with open(os.environ[variable], "a", encoding="utf-8") as stream:
            stream.write(text)


def convert_svgs(folder, stamp):
    """svgパッケージが inkscape=false で読む変換済みPDF(svg-inkscape/)を用意する。"""
    target = folder / "svg-inkscape"
    for svg in sorted(folder.rglob("*.svg")):
        target.mkdir(exist_ok=True)
        subprocess.run(["rsvg-convert", "-f", "pdf", "-o", str(target / f"{svg.stem}_svg-raw.pdf"), str(svg)],
                       check=True, env={**os.environ, **stamp})


def build_document(tex, every):
    stamp = source_time(sources_of(tex, every))
    environment = {"SOURCE_DATE_EPOCH": stamp, "FORCE_SOURCE_DATE": "1"} if stamp else {}
    try:
        engine, status, text = latexmk(tex, environment)
    except ValueError as error:
        return {"tex": str(tex), "engine": "", "ok": False, "note": str(error)}
    pdf = tex.with_suffix(".pdf")
    if status != 0 or not pdf.is_file():
        return {"tex": str(tex), "engine": engine, "ok": False, "note": first_error(text), "output": text}
    copy = OUT / pdf
    copy.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(pdf, copy)
    return {"tex": str(tex), "engine": engine, "ok": True,
            "note": "、".join(log_problems(read(tex.with_suffix(".log"))))}


def documents():
    selected = json.loads(SELECTED_LIST.read_text(encoding="utf-8"))
    every, targets = ([Path(name) for name in selected[key]] for key in ("every", "targets"))
    # 同じフォルダーの文書は変換済みの図を共有するので、並列に組む前にまとめて変換する。
    for folder in sorted({tex.parent for tex in targets if re.search(r"\\includesvg", read(tex))}):
        convert_svgs(folder, {"SOURCE_DATE_EPOCH": "0"})
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        results = list(pool.map(lambda tex: build_document(tex, every), targets))
    failed = [result for result in results if not result["ok"]]
    for result in failed:
        print(f"::group::失敗: {result['tex']}\n{result.pop('output', '')}\n::endgroup::")
        print(f"::error file={result['tex']}::{result['note']}")
    BUILT_LIST.write_text(json.dumps(results, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    rows = "\n".join(f"| {'✅' if r['ok'] else '❌'} | `{r['tex']}` | {r['engine']} | {r['note'].replace('|', chr(92) + '|')} |"
                     for r in sorted(results, key=lambda r: (r["ok"], r["tex"])))
    summary = (f"## 対象の{len(results)}件中 {len(results) - len(failed)}件を組みました(全{len(every)}件)\n\n"
               f"| 結果 | 原稿 | エンジン | 備考 |\n|---|---|---|---|\n{rows}\n")
    print(summary)
    output("GITHUB_STEP_SUMMARY", summary)
    output("GITHUB_OUTPUT", f"failed={len(failed)}\n")


def book(main, engine):
    tex = Path(main)
    if not tex.is_file():
        sys.exit(f"教科書の入口がありません: {main}")
    OUT.mkdir(exist_ok=True)
    _, status, output = latexmk(tex, {}, engine)
    print(output)
    if status != 0:
        sys.exit(f"::error file={main}::{first_error(output)}")
    shutil.copyfile(tex.with_suffix(".pdf"), OUT / "main.pdf")
    shutil.copyfile(tex.with_suffix(".log"), OUT / "main.log")
    problems = log_problems(read(OUT / "main.log"))
    if problems:
        sys.exit(f"::error file={main}::{'、'.join(problems)}があります")


def embedded_fonts(pdf):
    table = subprocess.check_output(["pdffonts", str(pdf)], text=True)
    name = "fonts.txt" if pdf.stem == "main" else f"fonts-{pdf.stem}.txt"
    (OUT / name).write_text(table, encoding="utf-8")
    rows = [line.split() for line in table.splitlines()[2:] if line.strip()]
    # 末尾5列は emb sub uni object番号 世代。
    missing = [row[0] for row in rows if row[-5] != "yes"]
    if missing:
        sys.exit(f"::error::{pdf.name}: 埋め込まれていないフォント: {missing}")
    if not any("HaranoAji" in row[0] for row in rows):
        sys.exit(f"::error::{pdf.name}: 原ノ味フォントがありません")
    return {row[0] for row in rows}


def version(command):
    return subprocess.run([command, "--version"], text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, check=True).stdout.splitlines()[0]


def finish():
    """out/ の全PDFを検査し、Release・Pagesの処理が読む build-info.json を書く。"""
    pdfs = sorted(OUT.glob("*.pdf"))
    fonts = set().union(*(embedded_fonts(pdf) for pdf in pdfs))
    engine = "lualatex" if "LuaHBTeX" in read(OUT / "main.log")[:200] else "uplatex"
    info = {
        "commit": os.environ["COMMIT"],
        "built_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "image": os.environ["TEX_IMAGE"],
        "toolchain": os.environ["TEX_IMAGE"],
        "tex": version(engine),
        "dvipdfmx": version("dvipdfmx"),
        "fonts": sorted(fonts),
        "pdfs": {"a4" if pdf.stem == "main" else pdf.stem: {"sha256": hashlib.sha256(pdf.read_bytes()).hexdigest()}
                 for pdf in pdfs},
    }
    text = json.dumps(info, ensure_ascii=False, indent=2) + "\n"
    (OUT / "build-info.json").write_text(text, encoding="utf-8")
    print(text)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("select")
    commands.add_parser("documents")
    book_parser = commands.add_parser("book")
    book_parser.add_argument("main")
    book_parser.add_argument("--engine", default="")
    commands.add_parser("finish")
    arguments = parser.parse_args()
    if arguments.command == "select":
        select()
    elif arguments.command == "documents":
        documents()
    elif arguments.command == "book":
        book(arguments.main, arguments.engine)
    else:
        finish()
