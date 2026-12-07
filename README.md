# Exclusions for Ding's (1993) Clutter Conjecture: Common-Apex (Ranks 3–8) and Infinite Lehman-Minor Families

**Author:** Dave Goel  
**Version:** 2.02 (December 7, 2026; 34 pages; first version December 6, 2026)  
**Lean 4 formalization & Palomar registration:** `v2.00` (December 7, 2026; `PALOMAR-2026-12-07-000030` v1)

## Paper (Version 2.02)

- **Manuscript (34 pages, 4 figures):** [`ding_clutter_common_apex_lehman_v2.02_2f3df440.pdf`](ding_clutter_common_apex_lehman_v2.02_2f3df440.pdf)
  - Hexagon Math: https://hexagonmath.org/2612.00717
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24899156
  - Companion paper: https://hexagonmath.org/2612.00674
- **Standalone LaTeX source:** [`ding_clutter_common_apex_lehman_v2.02.tex`](ding_clutter_common_apex_lehman_v2.02.tex) (reproduces the PDF identically)

## Summary

A clutter is a finite family of pairwise incomparable subsets of a ground set. For an integer $r \ge 1$, its $r$-cover number $\tau_r$ is the minimum total multiplicity of a vertex multiset hitting every edge at least $r$ times, with ordinary covering number $\tau := \tau_1$. In 1993, Guoli Ding proved that every minor-minimal clutter satisfying $\tau_2 < 2\tau$ either contains a degenerate projective plane $J_k$ ($k \ge 2$) as a minor or has minimum edges and minimum covers obeying Alfred Lehman's square-matrix core identity, and conjectured that the same dichotomy holds for every integer $r \ge 2$.

This paper establishes three structural advances for $r \ge 3$:
1. Logical equivalence of Ding's unweighted conjecture with characterizing minor-minimal non-$r$-ideal clutters for all $r \ge 2$, an all-rank unweighted gap bound $r\tau - \tau_r \le k - 2$, and an all-$r$ ($r \ge 3$) family of Lehman-core clutters that are not minimally non-ideal (whose $14$-vertex $r = 3$ member is confirmed minor-minimal by exhaustive computer search, refuting the minimal-non-ideal strengthening, while every $r \ge 4$ member has a triangle minor).
2. Universal order and edge-size bounds plus complete pure-hand elimination of all common-apex counterexamples of minimum edge size $r$ for $r = 3, 4, 5, 6, 7, 8$.
3. All-rank exclusions of infinite sharp-order ($m = rs + 1$) proper Lehman-minor families under pure deletions ($r \ge 3$) and under $(|D|, |C|) \in \{(2, 1), (2, 2)\}$ ($r \ge 4$), together with quantitative excess and parity laws when $m > rs + 1$.

## Lean 4 Formalization and Palomar Registry

- **Palomar entry:** [`PALOMAR-2026-12-07-000030` (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000030&version=1) — registered on commit `5e962a6d` (tag `v2.02`), comparing all 11 flagship results (Theorems 3.2, 3.3, 3.5, 4.1, 4.3, 4.5, 5.2, 5.4, 5.5; Proposition 3.4; Corollary 4.6) directly in `lean/RegistryChallenge.lean` vs. `lean/RegistrySolution.lean` via `lake comparator` using `nanoda 0.4.32`. The `lean/` and `comparator/` trees on `main` (tag `v2.00`) are byte-identical to registered tag `v2.02`.
- **[lean/](lean/)** (tagged snapshot: [`v2.00/lean`](https://github.com/david44hello/paper_ding-clutter-common-apex-lehman/tree/v2.00/lean)) — Lean 4.35.0 formalization (library `DingClutter`, Mathlib `v4.35.0`): all 20 numbered results of the paper (the 11 Palomar-registered flagships plus all 9 supporting results: Lemmas 2.2–2.4, 4.2, 4.4, 5.1, and 5.3, Example 3.1, and Corollary 3.6) are proved unconditionally from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external hypotheses, zero `native_decide`, and zero `sorry` in `lean/DingClutter/` and `lean/RegistrySolution.lean`. Start with [lean/README.md](lean/README.md) and [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md).
- **[comparator/](comparator/)** — 20-target full-library `lake comparator` challenge and configuration for `DingClutter.Paper.Statements`. See [comparator/README.md](comparator/README.md).

## Contents

- `ding_clutter_common_apex_lehman_v2.02_2f3df440.pdf` — Focused paper (version 2.02, 34 pages, 4 figures; Hexagon Math https://hexagonmath.org/2612.00717; Zenodo all versions https://doi.org/10.5281/zenodo.24899156).
- `ding_clutter_common_apex_lehman_v2.02.tex` — Complete standalone LaTeX source (version 2.02; reproduces the PDF identically).
- `lean/` — Lean 4 formalization, Palomar registry challenge/solution pair (`RegistryChallenge.lean`, `RegistrySolution.lean`, `formalization.yaml`), and verification scripts.
- `comparator/` — Full 20-target `lake comparator` challenge and configuration.
- `LICENSE` and `NOTICE` — Apache License 2.0 (applies to repository code, Lean 4 formalization, and comparator infrastructure).

## Rights

- **Paper PDF and LaTeX source (`ding_clutter_common_apex_lehman_v2.02_2f3df440.pdf`, `ding_clutter_common_apex_lehman_v2.02.tex`):** Copyright (C) Dave Goel. All rights reserved.
- **Lean 4 formalization, comparator, and repository code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
