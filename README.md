# Exclusions for Ding's (1993) Clutter Conjecture: Common-Apex (Ranks 3–8) and Infinite Lehman-Minor Families

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (December 20, 2026; 34 pages; first version December 6, 2026; wording update, mathematics and Lean source unchanged)  
**Lean 4 formalization & Palomar registration:** `v2.00` / `v2.02` (`PALOMAR-2026-12-07-000030` v1)

## Paper (Version `v3`)

- **Manuscript (34 pages, 4 figures):** [`ding_clutter_common_apex_lehman_v3.pdf`](ding_clutter_common_apex_lehman_v3.pdf) (MD5 `5756f4a0992dfb55250e3bf2597a36d0`)
  - Hexagon Math: https://hexagonmath.org/2612.00717
  - Zenodo (`v3`): https://doi.org/10.5281/zenodo.25455358 · Zenodo (all versions): https://doi.org/10.5281/zenodo.24899156
  - Companion paper: https://hexagonmath.org/2612.00674
- **Standalone LaTeX source:** [`ding_clutter_common_apex_lehman_v3.tex`](ding_clutter_common_apex_lehman_v3.tex) (MD5 `bf568eae331fa53db474cb99e13b0ebe`)

## Summary

A clutter is a finite family of pairwise incomparable subsets of a ground set. For an integer `r ≥ 1`, its `r`-cover number `τ_r` is the minimum total multiplicity of a vertex multiset hitting every edge at least `r` times, with ordinary covering number `τ := τ_1`. In 1993, Guoli Ding proved that every minor-minimal clutter satisfying `τ_2 < 2τ` either contains a degenerate projective plane `J_k` (`k ≥ 2`) as a minor or has minimum edges and minimum covers obeying Alfred Lehman's square-matrix core identity, and conjectured that the same dichotomy holds for every integer `r ≥ 2`.

This paper establishes three structural advances for `r ≥ 3`:
1. Logical equivalence of Ding's unweighted conjecture with characterizing minor-minimal `non-r-ideal` clutters for all `r ≥ 2`, an all-rank unweighted gap bound `rτ − τ_r ≤ k − 2`, and an all-`r` (`r ≥ 3`) family of Lehman-core clutters that are not minimally non-ideal (whose 14-vertex `r = 3` member is confirmed minor-minimal by exhaustive computer search, refuting the minimal-non-ideal strengthening, while every `r ≥ 4` member has a triangle minor).
2. Universal order and edge-size bounds plus complete pure-hand elimination of all common-apex counterexamples of minimum edge size `r` for `r = 3, 4, 5, 6, 7, 8`.
3. All-rank exclusions of infinite sharp-order (`m = rs + 1`) proper Lehman-minor families under pure deletions (`r ≥ 3`) and under `(|D|, |C|) ∈ {(2, 1), (2, 2)}` (`r ≥ 4`), together with quantitative excess and parity laws when `m > rs + 1`.

## Lean 4 Formalization and Palomar Registry

These results are verified in Lean 4 using only Lean's three standard axioms, checked with `lake comparator` using `nanoda 0.4.32`, and registered on Palomar at https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000030&version=1 (registration covers the eleven main results only, tag `v2.02`; all 9 supporting results are also proved unconditionally and checked by `lake comparator` in the Lean source).

- **Palomar entry:** [`PALOMAR-2026-12-07-000030` (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000030&version=1) — registered on commit `5e962a6d` (tag `v2.02`), comparing all 11 main results (Theorems 3.2, 3.3, 3.5, 4.1, 4.3, 4.5, 5.2, 5.4, 5.5; Proposition 3.4; Corollary 4.6). The `lean/` and `comparator/` trees are byte-identical to registered tag `v2.02`.
- **[lean/](lean/)** (tagged snapshot: [`v2.00/lean`](https://github.com/david44hello/paper_ding-clutter-common-apex-lehman/tree/v2.00/lean)) — Lean 4.35.0 formalization (`DingClutter`, Mathlib `v4.35.0`): all 20 numbered results of the paper are proved unconditionally from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external hypotheses, zero `native_decide`, and zero `sorry`. Start with [lean/README.md](lean/README.md).
- **[comparator/](comparator/)** — 20-target full-library `lake comparator` challenge and configuration for `DingClutter.Paper.Statements`. See [comparator/README.md](comparator/README.md).

## Contents

- `ding_clutter_common_apex_lehman_v3.pdf` — Focused paper (`v3`, 34 pages, 4 figures).
- `ding_clutter_common_apex_lehman_v3.tex` — Complete standalone LaTeX source (`v3`).
- `lean/` — Lean 4 formalization, Palomar registry challenge/solution pair (`RegistryChallenge.lean`, `RegistrySolution.lean`, `formalization.yaml`), and verification scripts.
- `comparator/` — Full 20-target `lake comparator` challenge and configuration.
- `LICENSE` and `NOTICE` — Apache License 2.0 (applies to repository code, Lean 4 formalization, and comparator infrastructure).

## Rights

- **Paper PDF and LaTeX source (`ding_clutter_common_apex_lehman_v3.pdf`, `ding_clutter_common_apex_lehman_v3.tex`):** Copyright (C) Dave Goel. All rights reserved.
- **Lean 4 formalization, comparator, and repository code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (41 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 16:05:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980952** (`2026-12-20 16:21:22 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
