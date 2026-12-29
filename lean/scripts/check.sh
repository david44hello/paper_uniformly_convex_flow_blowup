#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."

for file in lean-toolchain lakefile.toml lake-manifest.json GradientFlowBlowup5D.lean RegistryChallenge.lean RegistrySolution.lean comparator.json CLAIM_MAP.tsv PrintAxioms.lean; do
    if [[ ! -s "$file" ]]; then
        echo "Missing or empty release input: $file" >&2
        exit 1
    fi
done

if [[ -s FROZEN_STATEMENTS_SHA256SUMS ]]; then
    (cd .. && sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS)
fi

python3 -B scripts/audit.py --scan

if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
    if [[ -L .lake/packages || -L .lake/packages/mathlib ]]; then
        echo 'The linked package cache is missing Mathlib.olean.' >&2
        exit 1
    fi
    lake exe cache get
fi
lake --no-cache build GradientFlowBlowup5D RegistryChallenge RegistrySolution
lake env lean PrintAxioms.lean
python3 -B scripts/audit.py
echo 'PASS Build, source scan and mapped declaration audit.'
