#!/usr/bin/env python3
"""Number the Lv1-5 problems: writes recurrence/ids.json, which the page reads.

An id is family-variant-problem, as 09-03-001, in the same form as the ids of
the integral problems. The bank itself keeps the ids of the engine (the first
12 digits of the hash of the problem), because its checks compare the files.
A number is never moved or given to another problem: what is new in the bank is
added at the end, and what left the bank stays in the file.

  python3 recurrence/scripts/ids.py          # add the missing numbers
  python3 recurrence/scripts/ids.py --check  # fail if any is missing
  python3 recurrence/scripts/ids.py --variants FILE
      # also number the variants in FILE (family/variant, one a line), which the
      # desktop app can generate although the bank has no problem of them
"""
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "ids.json"


def add_missing(ledger: dict, bank: dict) -> int:
    """Add the families, variants and problems of the bank that have no number."""
    families, variants = ledger["families"], ledger["variants"]
    for family in bank["families"]:
        families.setdefault(family, max(families.values(), default=0) + 1)
    numbered = {h for v in variants.values() for h in v["problems"]}
    # profile_10 comes after profile_9
    def order(p):
        return [int(s) if s.isdigit() else s for s in re.split(r"(\d+)", p["variant"]["id"])]
    added = 0
    for p in sorted((p for p in bank["problems"] if p["id"] not in numbered), key=order):
        name, family = p["variant"]["id"], f"{families[p['family']]:02}"
        if name not in variants:
            used = [int(v["code"][3:]) for v in variants.values() if v["code"][:2] == family]
            variants[name] = {"code": f"{family}-{max(used, default=0) + 1:02}", "problems": []}
        variants[name]["problems"].append(p["id"])
        added += 1
    codes = [v["code"] for v in variants.values()]
    hashes = [h for v in variants.values() for h in v["problems"]]
    assert len(set(families.values())) == len(families), "two families share a number"
    assert len(set(codes)) == len(codes) and len(set(hashes)) == len(hashes), "a number or a problem is listed twice"
    return added


def add_variants(ledger: dict, names: list[str]) -> None:
    for name in names:
        family = f"{ledger['families'][name.split('/')[0]]:02}"
        if name not in ledger["variants"]:
            used = [int(v["code"][3:]) for v in ledger["variants"].values() if v["code"][:2] == family]
            ledger["variants"][name] = {"code": f"{family}-{max(used, default=0) + 1:02}", "problems": []}


def text(ledger: dict) -> str:
    """JSON with one family or variant a line, so that a diff shows what was added."""
    def block(items):
        return ",\n".join(f"    {json.dumps(k)}: {json.dumps(v)}" for k, v in items)
    variants = sorted(ledger["variants"].items(), key=lambda item: item[1]["code"])
    return ('{\n  "families": {\n' + block(ledger["families"].items())
            + '\n  },\n  "variants": {\n' + block(variants) + "\n  }\n}\n")


def main() -> None:
    ledger = json.loads(OUT.read_text()) if OUT.exists() else {"families": {}, "variants": {}}
    bank = json.loads((ROOT / "bank" / "problems.json").read_text())
    added = add_missing(ledger, bank)
    total = sum(len(v["problems"]) for v in ledger["variants"].values())
    if "--check" in sys.argv:
        print(f"{len(bank['problems'])} problems in the bank, {added} without a number")
        raise SystemExit(1 if added else 0)
    if "--variants" in sys.argv:
        add_variants(ledger, Path(sys.argv[sys.argv.index("--variants") + 1]).read_text().split())
    OUT.write_text(text(ledger))
    print(f"{added} numbers added, {total} in all")


if __name__ == "__main__":
    main()
