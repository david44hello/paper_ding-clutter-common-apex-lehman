#!/usr/bin/env bash
# Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."

for file in lean-toolchain lakefile.toml lake-manifest.json DingClutter.lean CLAIM_MAP.tsv; do
    if [[ ! -s "$file" ]]; then
        echo "Missing or empty release input: $file" >&2
        exit 1
    fi
done

export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
python3 -B scripts/audit.py --scan

# Lake resolves dependencies from the committed manifest on a fresh checkout.
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
    if [[ -L .lake/packages || -L .lake/packages/mathlib ]]; then
        echo 'The linked package cache is missing Mathlib.olean.' >&2
        exit 1
    fi
    lake exe cache get
fi
lake --no-cache build
python3 -B scripts/audit.py
echo 'PASS Build, source scan and mapped declaration audit.'
