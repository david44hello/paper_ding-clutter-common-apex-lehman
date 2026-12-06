# What to read: Lean 4 formalization guide

This guide explains the definitions, statement surface, module layout, proof routes, Mathlib dependencies, and independent verification checks for the Lean 4 formalization of *Exclusions for Ding's (1993) Clutter Conjecture: Common-Apex (Ranks 3–8) and Infinite Lehman-Minor Families*.

## 1. What is proved (100% unconditional, zero external hypotheses)

All 20 mapped declarations in `DingClutter/Paper/Statements.lean` are proved unconditionally from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external hypotheses, zero `native_decide`, and zero `sorry` in `lean/DingClutter/` and `lean/RegistrySolution.lean`:

- **Section 2 (Polyhedral & Lehman-core foundations):**
  - `lemma_2_2_r_ideal_polyhedral` (Lemma 2.2)
  - `lemma_2_3_Jk_and_lehman_bounds` (Lemma 2.3)
  - `lemma_2_4_basic_mm_structure` (Lemma 2.4)
- **Section 3 (Weighted equivalence, non-mni Lehman cores, and scalar gap bound):**
  - `example_3_1_H5_unweighted_minimal` (Example 3.1)
  - `theorem_3_2_weighted_equivalence` (Theorem 3.2 — Palomar flagship)
  - `theorem_3_3_NStar_family` (Theorem 3.3 — Palomar flagship)
  - `proposition_3_4_N3star_minor_minimal` (Proposition 3.4 — Palomar flagship)
  - `theorem_3_5_scalar_gap_bound` (Theorem 3.5 — Palomar flagship)
  - `corollary_3_6_r3_scalar_consequences` (Corollary 3.6)
- **Section 4 (Universal common-apex theory and exclusions for $r = 3, \dots, 8$):**
  - `theorem_4_1_common_apex_structure` (Theorem 4.1 — Palomar flagship)
  - `lemma_4_2_contraction_deletion_ceiling` (Lemma 4.2)
  - `theorem_4_3_boundary_exclusion_r6789` (Theorem 4.3 — Palomar flagship)
  - `lemma_4_4_allr_common_apex_tools` (Lemma 4.4)
  - `theorem_4_5_U1_6_and_r8_exclusion` (Theorem 4.5 — Palomar flagship)
  - `corollary_4_6_common_apex_exclusion_r3_to_r8` (Corollary 4.6 — Palomar flagship)
- **Section 5 (All-rank sharp and nonsharp Lehman-minor exclusions):**
  - `lemma_5_1_sharp_displacement` (Lemma 5.1)
  - `theorem_5_2_sharp_pure_deletion` (Theorem 5.2 — Palomar flagship)
  - `lemma_5_3_protected_deletion` (Lemma 5.3)
  - `theorem_5_4_sharp_dc_exclusions` (Theorem 5.4 — Palomar flagship)
  - `theorem_5_5_nonsharp_excess_and_parity` (Theorem 5.5 — Palomar flagship)

## 2. Where the definitions live

The entire trust surface consists of two definition modules and one statement module (zero proof modules imported by `comparator/Challenge.lean`, and zero project imports in `lean/RegistryChallenge.lean`):

- `DingClutter/Defs/Core.lean`: intrinsic definitions of `Clutter α`, `ofMinimal`, `IsCover`, `IsMinCover`, `blocker`, `delete`, `contract`, `minor`, `IsIso`, `HasMinor`, `HasProperMinor`, `IsRCover`, `tauWeighted` (`ℕ∞`), `tauRW`, `tauW`, `tauR`, `tau`, `IsRIdeal`, `IsIdeal`, `IsMinorMinimalNonRIdeal`, `IsMNI`, `IsMinorMinimalTauRGap`, `coveringPolyhedron`, `intCoveringPolyhedron`, `minEdgeSize`, `minEdges`, `minEdgesClutter`, `minSizeCovers`, `HasLehmanCore`, `linkClutter`, `nextEdgeSize`, `commonApexU1`, `linkStar`, `minEdgeStar`, `sinkSet`, `sinkNeighbors`, `privateEdges`, `privateMinEdges`, `IsActiveRoot`, `privateOrdinaryTraces`, `minPrivateTraceSize`, and `IsGoodCoverAt`.
- `DingClutter/Defs/Constructions.lean`: explicit clutter constructions `Jk`, `H5`, `circulant` ($C_m^k$), `NStar` ($\mathcal{N}_r^*$), `nStarW`, and `nStarTriangleK`.
- `DingClutter/Paper/Statements.lean`: all 20 numbered statements, discharged directly from `DingClutter/Proofs/`.

## 3. Proof module map and Mathlib dependencies

The proof library builds on Mathlib's `Finset`, `ENat`, `Matrix.det`, convex separation (`geometric_hahn_banach_point_closed`), rational/real linear algebra, and finite-combinatorics primitives. Across 14 proof modules in `DingClutter/Proofs/`:

1. `DingClutter/Proofs/Basic.lean`: foundational API for `Clutter`, covers, minimal covers, deletion/contraction commutativity, minor transitivity, blocker involution, isomorphism invariance, and `ENat` weighted cover numbers.
2. `DingClutter/Proofs/Polyhedral.lean`: **Lemmas 2.2, 2.3, and 2.4** — polyhedral characterization of $r$-idealness via Mathlib's `geometric_hahn_banach_point_closed` and rational scaling, monotonicity and minor-closure, $J_k$ non-$r$-idealness, polymorphic Lehman-core nonsingularity and $A^T B = J + d I$, and minor-minimal structure (`z* > 0`, unique `y* = 1_V`, link-cover floor, no twins, complement witness).
3. `DingClutter/Proofs/Equivalence.lean`: **Example 3.1, Theorem 3.2, Theorem 3.5, and Corollary 3.6** — $\mathcal{H}_5$ verification, parallel replication $\mathcal{N}^{[w]}$ preserving covers and $J_k$-freeness, exact all-$r$ equivalence of Ding's conjecture and weighted $r$-idealness, and the all-$r$ scalar gap bound with rank-$3$ consequences.
4. `DingClutter/Proofs/NStarCerts.lean`: 8 explicit kernel-checked `decide` 1-cover peeling trees (`PeelTree`) certifying both $2$-idealness and $3$-idealness of the four representative $1$-vertex minors of $\mathcal{N}_3^*$ (zero `native_decide`).
5. `DingClutter/Proofs/NStar.lean`: **Theorem 3.3 and Proposition 3.4** — all-$r \ge 3$ $\mathcal{N}_r^*$ Lehman core, non-mni deletion $C_{2r+1}^{r+1}$, $r = 3$ vs $r \ge 4$ blocker comparison, $r \ge 4$ $C_3^2 \cong J_2$ collapse, and $\mathcal{N}_3^*$ $2$-idealness + minor-minimal non-$3$-idealness via `+2 mod 14` symmetry and `NStarCerts`.
6. `DingClutter/Proofs/ClutterBasics.lean`: auxiliary cover, link, and minor lemmas supporting Sections 4–5.
7. `DingClutter/Proofs/CommonApexBase.lean`: **Theorem 4.1 and Lemma 4.2** — exact-transversal packing, universal $\tau(\mathcal{N}_0) = 1$, multi-sink descent, quadratic rank floor $r \ge (\Delta + 1)^2 + 2 \ge 6$, sharpened order ceiling $n \le (r - 1)\lfloor r / 2 \rfloor + 1$, and contraction-deletion cover ceiling.
8. `DingClutter/Proofs/Balinski.lean`: self-contained Lean proof of Balinski's half-integral extreme-point decomposition on the fractional matching/cover polytope.
9. `DingClutter/Proofs/CommonApexBoundary.lean`: **Theorem 4.3** — boundary exclusion ($\Delta = 1, n = 3r - 2, |U_1| = r - 1$) for $r \in \{6, 7, 8, 9\}$ via Balinski $2$-coloring averaging and complete common-apex closure for $r \in \{3, 4, 5, 6, 7\}$.
10. `DingClutter/Proofs/CommonApexExclusion.lean`: **Lemma 4.4, Theorem 4.5, and Corollary 4.6** — co-star disjointness, weighted-cover certificate, all-even-$r$ maximum-order parity exclusion, repeated-block coupling, universal $|U_1| \ge 7$ for $r \ge 8$, exclusion of $r = 8, |U_1| = 7$, and complete common-apex closure $\tau(\mathcal{N}_r) \ge 2$ for $r \in \{3, 4, 5, 6, 7, 8\}$.
11. `DingClutter/Proofs/LehmanBasics.lean`: polymorphic Lehman-core linear algebra and the one-hole law.
12. `DingClutter/Proofs/LehmanSharpPure.lean`: **Lemma 5.1 and Theorem 5.2** — sharp-order private-trace uniqueness, bad-label matrix identities, displacement bound, and all-$r \ge 3$ sharp-order pure-deletion exclusions.
13. `DingClutter/Proofs/LehmanSharpDC.lean`: **Lemma 5.3 and Theorem 5.4** — protected-deletion obstruction and all-rank $r \ge 4$ sharp-order $(2, 1)$ noncycle and $(2, 2)$ exclusions.
14. `DingClutter/Proofs/LehmanNonsharp.lean`: **Theorem 5.5** — nonsharp excess bound, repeated-label avoidance/exactness, thin three-cover odd-cycle avoidance, and wider odd-cycle even-run parity and unique shortest trace laws.

## 4. Proof-route transparency and kernel `decide` scope

- **Mathlib dependencies credited explicitly:** Lemma 2.2 uses Mathlib's `geometric_hahn_banach_point_closed` for separating a point from the closed convex cone/polyhedron $Q_{\mathrm{int}}(H)$ rather than re-proving Hahn–Banach from scratch. Lemma 2.3 and `LehmanBasics.lean` use Mathlib's `Matrix.det` and finite linear algebra over `ℚ`.
- **Kernel-checked `decide` in `NStarCerts.lean`:** For Proposition 3.4 ($\mathcal{N}_3^*$ minor-minimality), the paper notes a finite verification of $3$-idealness of the four representative $1$-vertex minors. In Lean, `NStarCerts.lean` discharges this completely inside Lean's kernel without `native_decide` and without $3^{14}$ enumeration by certifying 8 explicit bounded-depth 1-cover peeling trees (`PeelTree`) via kernel `decide` (covering both $2$-idealness and $3$-idealness of all four representative $1$-vertex minors), proved sound in `NStar.lean` to imply `IsRIdeal (NStar 3).minor ... 3` (and `IsRIdeal (NStar 3) 2`). Elsewhere `decide` appears only for small concrete finite-set arithmetic on $H_5$ (`Example 3.1`), `N_3*`, and small rank membership checks (`r ∈ {3, 4, 5, 6, 7, 8}`). Zero `native_decide` appears anywhere in the repository.

## 5. Independent verification

Every proof and statement in this release was independently checked from an empty `.lake/build/` directory on Linux (`Lean 4.35.0`, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`):

- **Cold `bash scripts/check.sh`, `RegistrySolution`, and `RegistryChallenge`:** Exit `0`, `2,389` jobs (`~18m 05s`), clean working tree, `RegistrySolution` (`2,389` jobs, `6.34 s`, `1.05 GB` RSS), `RegistryChallenge` (`995` jobs, `6.88 s`, `0.92 GB` RSS), and independent axiom/type probe (`TOTAL_CHECKED=20 BAD=0`) confirming all `20/20` mapped `DingClutter.*` declarations depend strictly on `propext`, `Classical.choice`, and `Quot.sound`.
- **Whole-library `bash scripts/kernel_replay.sh` (`6/6` export checkers accepted):** `leanchecker` olean replay accepted all `17` declaration-bearing modules (`+ 1` confirmed declaration-free parent `DingClutter`, `287 s`, `2.5 GB` RSS) plus `RegistrySolution` (`11.53 s`, `2.52 GB` RSS); `leanexport` covered `524/524` safe names (`missing=0`, `3` skipped unsafe/partial compiler helpers, `28,940` declaration records, `273,069,655` bytes, SHA-256 `043cc79843b5572e50fb1ef6fd53d0bc15877fec0dc285a621578066c61b795e`); all six configured export checkers accepted the export (`leanchecker --from-export` `142 s`, `leanchecker-paranoid --from-export` `166 s`, `lean4lean --import` `28,937` declarations in `149 s`, bundled `nanoda` `30,460` declarations in `97 s`, `con-leche --verified` `28,940` declarations in `348 s` / `4.4 GB` RSS, and `con-ron --verified` `28,940` declarations in `162 s` / `9.7 GB` RSS).
- **Standalone `nanoda 0.4.32`:** Accepted the retained whole-library export (`30,460` declarations, zero typechecker errors, `1m 19s`, `0.58 GB` RSS; binary SHA-256 `9b5b5be43b3f7d205ffaf4205a7cf1d537ab7cfd3c8414bf4114638bb0a5cb31`).
- **6-mode sandboxed `lake comparator` + negative control (`7/7` PASS):** Passed all three modes (standard with bundled `nanoda`, 6-kernel `--paranoid`, and external `nanoda 0.4.32`) on both the 11-target Palomar registry flagship pair (`lean/RegistryChallenge.lean` vs `lean/RegistrySolution.lean`, `lean/comparator.json`; `--paranoid`: `lean4lean` `28,701`, `con-leche`/`con-ron` `28,704`) and the 20-target full library pair (`comparator/Challenge.lean` vs `DingClutter`, `comparator/comparator.json`; `--paranoid`: `lean4lean` `28,799`, `con-leche`/`con-ron` `28,802`), each returning `Your solution is okay!`; a negative control mutating `nStarOrder` from `2*r + 1` to `2*r + 2` in `RegistryChallenge.lean` was properly refused (`exit 1`, `Const does not match between challenge and target 'DingClutter.nStarOrder'`). See `../comparator/README.md` for exact `nanoda 0.4.32` settings.

Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
