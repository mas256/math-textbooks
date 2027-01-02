#!/usr/bin/env python3
"""build.py documents が組んだPDFを、原稿と同じフォルダーにコミットする。"""
import argparse
import json
import subprocess
import sys
import time
from pathlib import Path

NAME = "github-actions[bot]"
EMAIL = "41898282+github-actions[bot]@users.noreply.github.com"


def git(*arguments, check=True):
    return subprocess.run(["git", *arguments], check=check, text=True, stdout=subprocess.PIPE).stdout


def stale_pdfs(every):
    """原稿が消えたり改名されたりして残ったPDF。自動で格納したものだけを対象にし、手で置いたPDFは残す。"""
    sources = {str(Path(tex).with_suffix(".pdf")) for tex in every}
    for pdf in filter(None, git("ls-files", "-z", "--", "*.pdf").split("\0")):
        if pdf not in sources and git("log", "-1", "--format=%ae", "--", pdf).strip() == EMAIL:
            yield pdf


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--push", metavar="BRANCH")
    branch = parser.parse_args().push
    results = json.loads(Path("out/built.json").read_text(encoding="utf-8"))
    every = json.loads(Path("out/selected.json").read_text(encoding="utf-8"))["every"]
    built_from = git("rev-parse", "HEAD").strip()
    for pdf in list(stale_pdfs(every)):
        git("rm", "-q", "--", pdf)
    built = [str(Path(result["tex"]).with_suffix(".pdf")) for result in results if result["ok"]]
    if built:
        # 手元で組んだPDFを誤って入れないよう .gitignore では *.pdf を除外しているので、-f で加える。
        git("add", "-f", "--", *built)
    changed = [name for name in git("diff", "--cached", "--name-only", "-z").split("\0") if name]
    if not changed:
        print("PDFの内容は変わっていません")
        return
    git("-c", f"user.name={NAME}", "-c", f"user.email={EMAIL}", "commit", "-q",
        "-m", f"PDFを更新する({len(changed)}件)", "-m", f"Built-From: {built_from}")
    print("\n".join(changed))
    if not branch:
        return
    # ビルド中にほかのコミットが入ったときは、その上に載せ直す。
    for attempt in range(5):
        if subprocess.run(["git", "push", "origin", f"HEAD:refs/heads/{branch}"]).returncode == 0:
            return
        time.sleep(2 * (attempt + 1))
        git("fetch", "-q", "origin", branch)
        git("-c", f"user.name={NAME}", "-c", f"user.email={EMAIL}", "rebase", "-q", "FETCH_HEAD")
    sys.exit("PDFをpushできませんでした")


if __name__ == "__main__":
    main()
