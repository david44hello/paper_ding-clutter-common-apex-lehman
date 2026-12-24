<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-07-000030](https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000030&version=1).**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again for the theorems in its entry | registered December 7, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_ding-clutter-common-apex-lehman/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization of *Exclusions for Ding's (1993) Clutter Conjecture: Common-Apex (Ranks 3–8) and Infinite Lehman-Minor Families*

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_ding-clutter-common-apex-lehman).

This Lean 4 library proves unconditionally from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external hypotheses, zero `native_decide`, and zero `sorry` in `lean/DingClutter/` and `lean/RegistrySolution.lean`, all 20 numbered results in `DingClutter.Paper.Statements`: polyhedral and Lehman-core foundations (Lemmas 2.2–2.4), Example 3.1 ($\mathcal{H}_5$), exact weighted equivalence of Ding's conjecture for all $r \ge 2$ (Theorem 3.2), the infinite non-mni Lehman-core family $\mathcal{N}_r^*$ and $r \ge 4$ collapse (Theorem 3.3), the minor-minimal non-$3$-ideal $14$-vertex witness $\mathcal{N}_3^*$ (Proposition 3.4), the all-$r$ scalar gap bound and rank-$3$ consequences (Theorem 3.5, Corollary 3.6), universal common-apex theory and complete common-apex exclusion $\tau(\mathcal{N}_r) \ge 2$ for $r \in \{3, 4, 5, 6, 7, 8\}$ together with $|U_1| \ge 7$ for all $r \ge 8$ and boundary exclusion at $r = 9$ (Theorems 4.1, 4.3, 4.5, Lemmas 4.2, 4.4, Corollary 4.6), and all-rank sharp and nonsharp Lehman-minor exclusions (Lemmas 5.1, 5.3, Theorems 5.2, 5.4, 5.5).

For a reader's guide to the definitions, module structure, proof routes, and multi-kernel verification receipts, see [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

Install Lean via [`elan`](https://github.com/leanprover/elan) and run from this directory (`lean/`):

```sh
bash scripts/check.sh
```

Expected final output lines:

```text
PASS Source scan and claim-map format.
Audited 20 distinct declarations across 20 mapped rows (2 unmapped).
PASS Published AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
