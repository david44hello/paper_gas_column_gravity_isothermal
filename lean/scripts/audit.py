#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. See LICENSE.
# Version 1.10. Adapt the audit for the column package and match the comparison targets to the map, probes and Lean output.
import csv
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(test, reason):
    if not test:
        raise SystemExit(reason)


def targets():
    config = json.loads((ROOT / "comparator.json").read_text())
    names = config["theorem_names"]
    require(len(names) == len(set(names)) > 0, "Empty or duplicate comparison target")
    require(set(config["permitted_axioms"]) == ALLOWED, "Unexpected axiom list")
    require(config["definition_names"] == [], "Unexpected definition placeholder")
    return names


def scan(names):
    with (ROOT / "CLAIM_MAP.tsv").open() as source:
        rows = csv.DictReader(source, delimiter="\t")
        roster = {r["lean_declaration"] for r in rows if r["comparator"] == "yes"}
    require(roster == set(names), f"Unmatched claims {roster ^ set(names)}")
    probe = (ROOT / "PrintAxioms.lean").read_text()
    require(re.findall(r"^#print axioms (\S+)", probe, re.M) == names, "Probe mismatch")
    challenge = ROOT / "Challenge.lean"
    files = list((ROOT / "Column").rglob("*.lean")) + list(ROOT.glob("*.lean"))
    require(challenge in files, "Missing comparison statements")
    for path in files:
        code = path.read_text()
        forbidden = r"(?m)^\s*(?:private\s+)?axiom\b|\b(?:admit|sorryAx|unsafe|native_decide|implemented_by|extern|csimp|debug\.skipKernelTC)\b"
        require(not re.search(forbidden, code), f"Unexpected proof construct in {path}")
        stubs = len(re.findall(r"\bsorry\b", code))
        require(stubs == (len(names) if path == challenge else 0), f"Unexpected open proof in {path}")
    print(f"Source checks passed for {len(names)} comparison targets.")


def check_output(names, text):
    found = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
    require([n for n, _ in found] == names, "Incomplete or unexpected axiom list")
    for name, symbols in found:
        extra = {s.strip() for s in symbols.split(",") if s.strip()} - ALLOWED
        require(not extra, f"Unexpected axioms for {name} {extra}")


def main():
    names = targets()
    if sys.argv[1:] in (["--test"], ["--scan"]):
        scan(names)
    elif sys.argv[1:] == ["--axioms"]:
        text = sys.stdin.read()
        sys.stdout.write(text)
        check_output(names, text)
    else:
        raise SystemExit("Use --scan, --test or --axioms")


if __name__ == "__main__":
    main()
