# Audit Notes

Target paper text: `ding_clutter_common_apex_lehman_v1.02.tex` (v1.02, 31 pp., 1,304 lines, Zenodo `10.5281/zenodo.24899157`, TeX MD5 `72372fba16e5656417898b36311fc52f`, PDF `ding_clutter_common_apex_lehman_v1.02_d500fd9d.pdf` MD5 `d500fd9d6d43cb03ba152716fef24093`).

## Scope & Axiom Summary

- All 20 mapped declarations in `DingClutter.Paper.Statements` (listed in `CLAIM_MAP.tsv`) are proved unconditionally from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external hypotheses, zero `native_decide`, and zero `sorry` in `lean/DingClutter/` and `lean/RegistrySolution.lean`.
- `lean/RegistryChallenge.lean` (603 lines, 28.4 KiB, `module` mode, Mathlib-only imports) leaves all 11 flagship theorem proofs open (`sorry`) for Palomar `lake comparator` verification against `lean/RegistrySolution.lean`; `comparator/Challenge.lean` leaves all 20 library theorem proofs open (`sorry`) for `lake comparator` verification against `DingClutter`.
- Unmapped rows in `CLAIM_MAP.tsv`: Section 1 historical background, conjecture statement, and Open Problem Garden transcription remarks (lines 69–263), and Section 6 expository discussion and open problems (lines 1217–1255).

## Definition Fidelity & Proof-Strategy Notes

1. **Same-type finite clutters (`Clutter α`):** Defined with `ground : Finset α`, `edges : Finset (Finset α)`, `subset_ground`, and `antichain` so deletions (`H.delete D`), contractions (`H.contract C`), and minors (`H.minor D C`) stay in `Clutter α` without subtype casts, while `Clutter.IsIso` gives isomorphism invariance across arbitrary vertex types.
2. **Zero-junk `ENat` weighted cover number (`tauWeighted`):** Defined in `ℕ∞` as `⨅ y, ⨅ (_ : H.IsRCover r y), ((∑ v ∈ H.ground, w v * y v : ℕ) : ENat)`. Consequently `IsRIdeal H r` holds automatically on degenerate minors (`H.edges = ∅` gives `0 = r * 0`; `∅ ∈ H.edges` gives `⊤ = r * ⊤` for `r ≥ 1`), matching Cornuéjols (2001) and minor-closure without natural-number infimum junk values.
3. **Universe-clean quantification in Theorem 3.2 and Lemma 2.3:** Quantified over `Clutter ℕ` (every finite clutter is isomorphic to a clutter on `ℕ`), avoiding universe-polymorphic `Prop` issues while preserving full mathematical generality.
4. **Pure-kernel verification of Proposition 3.4 ($\mathcal{N}_3^*$ minor-minimality):** Rather than invoking `native_decide` or exhaustive $3^{14}$ enumeration, `DingClutter/Proofs/NStarCerts.lean` encodes 8 explicit 1-cover peeling trees (`PeelTree`) checked directly by Lean's kernel (`decide`), proving $2$- and $3$-idealness of the four representative $1$-vertex minors $\mathcal{N}_3^* \setminus \{0\}, \mathcal{N}_3^* / \{0\}, \mathcal{N}_3^* \setminus \{1\}, \mathcal{N}_3^* / \{1\}$; `+2 mod 14` automorphism symmetry then covers all $28$ one-vertex minors and minor-closure covers all proper minors.
5. **Polyhedral separation and Balinski half-integrality:** Lemma 2.2 derives blocker-witness duality and $Q(H) = Q_{\mathrm{int}}(H)$ directly from Mathlib's `geometric_hahn_banach_point_closed` and rational scaling (`Polyhedral.lean`). Theorem 4.3 uses a self-contained Lean proof of Balinski's half-integral extreme-point decomposition (`Balinski.lean`).

Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
