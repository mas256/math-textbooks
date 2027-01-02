#!/usr/bin/env python3
"""tests/ の原稿を組んだ結果が期待どおりかを確かめる。"""
import json
import sys
from pathlib import Path

if sys.argv[1] == "documents":
    results = {Path(r["tex"]).name: r for r in json.loads(Path("out/built.json").read_text(encoding="utf-8"))}
    expected = {"日本語.tex": ("platex", True), "uplatex.tex": ("uplatex", True), "lualatex.tex": ("lualatex", True),
                "broken.tex": ("platex", False), "main.tex": ("platex", True)}
    actual = {name: (r["engine"], r["ok"]) for name, r in results.items()}
    assert actual == expected, actual
    for result in results.values():
        assert Path(result["tex"]).with_suffix(".pdf").is_file() == result["ok"], result
else:
    info = json.loads(Path("out/build-info.json").read_text(encoding="utf-8"))
    assert list(info["pdfs"]) == ["a4"] and info["commit"] and info["tex"].startswith("e-upTeX"), info
    assert Path("out/fonts.txt").is_file()
print("期待どおりです")
