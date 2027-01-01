#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
# Version 1.00. Rebuild the proof library and check the named comparisons.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
python3 -B scripts/audit.py --scan
if [[ ${1:-} == --test ]]; then exit 0; fi
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic.olean ]]; then
    if [[ -L .lake/packages || -L .lake/packages/mathlib ]]; then
        echo 'The linked dependencies are missing the Mathlib build.' >&2
        exit 1
    fi
    lake exe cache get
fi
lake --no-cache build
lake --no-cache env lean PrintAxioms.lean | python3 -B scripts/audit.py --axioms
lake --no-cache comparator
echo 'All named comparisons passed.'
