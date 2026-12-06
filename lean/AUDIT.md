# Kernel axiom audit

Lean reported dependencies for 20 distinct declarations in 20 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 2.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `DingClutter.corollary_3_6_r3_scalar_consequences` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `DingClutter.corollary_4_6_common_apex_exclusion_r3_to_r8` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `DingClutter.example_3_1_H5_unweighted_minimal` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `DingClutter.lemma_2_2_r_ideal_polyhedral` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `DingClutter.lemma_2_3_Jk_and_lehman_bounds` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `DingClutter.lemma_2_4_basic_mm_structure` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `DingClutter.lemma_4_2_contraction_deletion_ceiling` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `DingClutter.lemma_4_4_allr_common_apex_tools` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `DingClutter.lemma_5_1_sharp_displacement` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `DingClutter.lemma_5_3_protected_deletion` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `DingClutter.proposition_3_4_N3star_minor_minimal` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `DingClutter.theorem_3_2_weighted_equivalence` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `DingClutter.theorem_3_3_NStar_family` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `DingClutter.theorem_3_5_scalar_gap_bound` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `DingClutter.theorem_4_1_common_apex_structure` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `DingClutter.theorem_4_3_boundary_exclusion_r6789` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `DingClutter.theorem_4_5_U1_6_and_r8_exclusion` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `DingClutter.theorem_5_2_sharp_pure_deletion` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `DingClutter.theorem_5_4_sharp_dc_exclusions` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `DingClutter.theorem_5_5_nonsharp_excess_and_parity` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
