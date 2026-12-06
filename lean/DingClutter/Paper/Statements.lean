/-
Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import DingClutter.Defs.Core
public import DingClutter.Defs.Constructions
import DingClutter.Proofs.Polyhedral
import DingClutter.Proofs.Equivalence
import DingClutter.Proofs.NStar
import DingClutter.Proofs.CommonApexBase
import DingClutter.Proofs.CommonApexBoundary
import DingClutter.Proofs.CommonApexExclusion
import DingClutter.Proofs.LehmanSharpPure
import DingClutter.Proofs.LehmanSharpDC
import DingClutter.Proofs.LehmanNonsharp

/-!
# Formal Statements of All 20 Numbered Results

Statement-first specification of every numbered lemma, example, proposition, theorem, and
corollary in *Exclusions for Ding's (1993) Clutter Conjecture: Common-Apex (Ranks 3–8)
and Infinite Lehman-Minor Families*:

- Section 2: `lemma_2_2_r_ideal_polyhedral`, `lemma_2_3_Jk_and_lehman_bounds`,
  `lemma_2_4_basic_mm_structure`
- Section 3: `example_3_1_H5_unweighted_minimal`, `theorem_3_2_weighted_equivalence`,
  `theorem_3_3_NStar_family`, `proposition_3_4_N3star_minor_minimal`,
  `theorem_3_5_scalar_gap_bound`, `corollary_3_6_r3_scalar_consequences`
- Section 4: `theorem_4_1_common_apex_structure`, `lemma_4_2_contraction_deletion_ceiling`,
  `theorem_4_3_boundary_exclusion_r6789`, `lemma_4_4_allr_common_apex_tools`,
  `theorem_4_5_U1_6_and_r8_exclusion`, `corollary_4_6_common_apex_exclusion_r3_to_r8`
- Section 5: `lemma_5_1_sharp_displacement`, `theorem_5_2_sharp_pure_deletion`,
  `lemma_5_3_protected_deletion`, `theorem_5_4_sharp_dc_exclusions`,
  `theorem_5_5_nonsharp_excess_and_parity`
-/

@[expose] public section

open scoped BigOperators

namespace DingClutter

variable {α : Type*} [DecidableEq α]

/-! ## Section 2: Preliminaries and Polyhedral Foundations -/

/-- Lemma 2.2 (`lem:r-ideal-poly`): Polyhedral characterization, blocker-witness duality,
monotonicity (`r`-ideal implies `k`-ideal and minor-closed), and idealness characterization. -/
theorem lemma_2_2_r_ideal_polyhedral (H : Clutter α)
    (hne : H.edges.Nonempty) (hnempty : ∅ ∉ H.edges) (r : ℕ) (hr : 1 ≤ r) :
    (H.IsRIdeal r ↔
      ∀ y : α → ℕ, H.IsRCover r y →
        (fun v => if v ∈ H.ground then (y v : ℝ) / (r : ℝ) else 0) ∈ H.intCoveringPolyhedron) ∧
    (¬ H.IsRIdeal r ↔
      ∃ z ∈ H.blocker.coveringPolyhedron, ∃ y : α → ℕ, H.IsRCover r y ∧
        (∑ v ∈ H.ground, z v * (y v : ℝ)) < (r : ℝ)) ∧
    (H.IsRIdeal r →
      (∀ k : ℕ, 1 ≤ k → k ≤ r → H.IsRIdeal k) ∧
      ∀ D C : Finset α, D ⊆ H.ground → C ⊆ H.ground → Disjoint D C →
        (H.minor D C).IsRIdeal r) ∧
    (H.IsIdeal ↔ H.coveringPolyhedron = H.intCoveringPolyhedron) :=
  Clutter.lemma_2_2_r_ideal_polyhedral_proved H hne hnempty r hr

/-- Lemma 2.3 (`lem:Jk-lehman`): `J_k` obstruction and Lehman core matrix/order bounds. -/
theorem lemma_2_3_Jk_and_lehman_bounds :
    (∀ k : ℕ, 2 ≤ k → ∀ r : ℕ, 2 ≤ r → ¬ (Jk k).IsRIdeal r) ∧
    (∀ (H : Clutter ℕ) (k r : ℕ), 2 ≤ k → 2 ≤ r →
      H.IsMinorMinimalNonRIdeal r → H.HasMinor (Jk k) → Clutter.IsIso H (Jk k)) ∧
    (∀ (M : Clutter ℕ) (A B : Fin M.ground.card → Finset ℕ)
       (v : Fin M.ground.card ≃ {x // x ∈ M.ground}),
      let n' := M.ground.card
      let r₀ := M.minEdgeSize
      let s₀ := M.tau
      let d := r₀ * s₀ - n'
      M.edges.Nonempty → 2 ≤ r₀ → 2 ≤ s₀ → n' < r₀ * s₀ →
      M.minEdges.card = n' → M.minSizeCovers.card = n' →
      (∀ i, A i ∈ M.minEdges) → Function.Injective A →
      (∀ j, B j ∈ M.minSizeCovers) → Function.Injective B →
      (∀ i j, (A i ∩ B j).card = 1 + if i = j then d else 0) →
      let Amat : Matrix (Fin n') (Fin n') ℚ := Matrix.of (fun i j => if (v j).1 ∈ A i then 1 else 0)
      let Bmat : Matrix (Fin n') (Fin n') ℚ := Matrix.of (fun i j => if (v j).1 ∈ B i then 1 else 0)
      d ≤ min r₀ s₀ - 1 ∧
      (r₀ - 1) * s₀ + 1 ≤ n' ∧
      Amat.det ≠ 0 ∧
      Bmat.det ≠ 0 ∧
      Amat.transpose * Bmat = Matrix.of (fun i j => (1 : ℚ) + if i = j then (d : ℚ) else 0) ∧
      (∀ r : ℕ, r + 1 ≤ r₀ → r * s₀ + 1 ≤ n' ∧ r * M.tau < n')) :=
  Clutter.lemma_2_3_Jk_and_lehman_bounds_proved

/-- Lemma 2.4 (`lem:basic-mm`): Basic structure of minor-minimal non-`r`-ideal clutters
with minimum edge size `r ≥ 3`. -/
theorem lemma_2_4_basic_mm_structure (r : ℕ) (hr : 3 ≤ r) (N : Clutter α)
    (hmm : N.IsMinorMinimalNonRIdeal r) (hmin : N.minEdgeSize = r)
    (z : α → ℝ) (hz : z ∈ N.blocker.coveringPolyhedron)
    (hgap : ∃ y : α → ℕ, N.IsRCover r y ∧ (∑ v ∈ N.ground, z v * (y v : ℝ)) < (r : ℝ))
    (yStar : α → ℕ) (hyStar : N.IsRCover r yStar)
    (hyMin : ∀ y : α → ℕ, N.IsRCover r y →
      (∑ v ∈ N.ground, z v * (yStar v : ℝ)) ≤ (∑ v ∈ N.ground, z v * (y v : ℝ))) :
    let δ : ℝ := (r : ℝ) - ∑ v ∈ N.ground, z v * (yStar v : ℝ)
    (0 < δ) ∧
    (∀ v ∈ N.ground, 0 < z v) ∧
    (∀ v ∈ N.ground, yStar v = 1) ∧
    (∀ y : α → ℕ, N.IsRCover r y →
      (∑ v ∈ N.ground, z v * (y v : ℝ)) = (∑ v ∈ N.ground, z v * (yStar v : ℝ)) →
      ∀ v ∈ N.ground, y v = 1) ∧
    (∑ v ∈ N.ground, z v = (r : ℝ) - δ) ∧
    (∀ v ∈ N.ground, ∃ h ∈ N.minEdges, v ∈ h) ∧
    (∀ s ∈ N.ground, ∀ C : Finset α, (N.linkClutter s).IsCover C →
      z s + δ ≤ ∑ v ∈ C, z v) ∧
    (∀ a ∈ N.ground, ∀ b ∈ N.ground, a ≠ b → N.minEdgeStar a ≠ N.minEdgeStar b) ∧
    (∀ T : Finset α, T.Nonempty → N.IsCover T →
      ∃ F ∈ N.edges, (F \ T).card ≤ r - 2) :=
  Clutter.lemma_2_4_basic_mm_structure_proved r hr N hmm hmin z hz hgap yStar hyStar hyMin

/-! ## Section 3: Weighted Equivalence, Non-mni Lehman Cores, and Scalar Gap Bound -/

/-- Example 3.1 (`ex:H5`): The 5-vertex clutter `H_5` is minor-minimal with `τ_2 < 2τ`,
neither equals any `J_k` nor satisfies Lehman's core property, and has `J_3` as a proper minor. -/
theorem example_3_1_H5_unweighted_minimal :
    H5.edges = H5Edges ∧
    H5.tau = 3 ∧
    H5.tauR 2 ≤ 5 ∧
    H5.IsMinorMinimalTauRGap 2 ∧
    (∀ k : ℕ, 2 ≤ k → ¬ Clutter.IsIso H5 (Jk k)) ∧
    ¬ H5.HasLehmanCore ∧
    H5.HasProperMinor (Jk 3) :=
  Clutter.example_3_1_H5_unweighted_minimal_proved

/-- Theorem 3.2 (`thm:equiv`): Exact polyhedral equivalence of Ding's unweighted conjecture
at rank `r` and weighted `r`-idealness characterization, for all `r ≥ 2`. -/
theorem theorem_3_2_weighted_equivalence (r : ℕ) (hr : 2 ≤ r) :
    (∀ H : Clutter ℕ,
      (∀ k : ℕ, 2 ≤ k → ¬ H.HasMinor (Jk k)) →
      H.IsMinorMinimalTauRGap r →
      H.HasLehmanCore) ↔
    (∀ N : Clutter ℕ,
      N.IsMinorMinimalNonRIdeal r →
      (∃ k : ℕ, 2 ≤ k ∧ Clutter.IsIso N (Jk k)) ∨
      (N.HasLehmanCore ∧ N.minEdgeSize ≤ r)) :=
  Clutter.theorem_3_2_weighted_equivalence_proved r hr

/-- Theorem 3.3 (`thm:Nrstar`): All-`r` (`r ≥ 3`) non-mni Lehman-core family `N_r*`
and `r ≥ 4` explicit `C_3^2 ≅ J_2` triangle-minor collapse. -/
theorem theorem_3_3_NStar_family (r : ℕ) (hr : 3 ≤ r) :
    let n := nStarOrder r
    let W := nStarW r
    let Mdel := (NStar r).delete (Finset.range n \ W)
    -- (1) Clutter, min edge size r, tau = 2r - 1, tau_r = n < r * tau
    ((NStar r).edges = NStarEdges r ∧
      (NStar r).minEdgeSize = r ∧
      (NStar r).tau = 2 * r - 1 ∧
      (NStar r).tauR r = n ∧
      n = r * (2 * r - 1) - 1 ∧
      n < r * (NStar r).tau) ∧
    -- (2) Lehman core property with r_0 = r, s_0 = 2r - 1, d = 1
    (NStar r).HasLehmanCore ∧
    -- (3) Not mni: proper deletion on W is C_{2r+1}^{r+1}, non-ideal; r=3 vs r>=4 blocker relation
    (¬ (NStar r).IsMNI ∧
      Clutter.IsIso Mdel (circulant (2 * r + 1) (r + 1)) ∧
      ¬ (circulant (2 * r + 1) (r + 1)).IsIdeal ∧
      (circulant (2 * r + 1) (r + 1)).tau = 2 ∧
      (r = 3 → Clutter.IsIso (circulant 7 4) (circulant 7 2).blocker) ∧
      (4 ≤ r → ∃ f : ℕ → ℕ,
        Set.BijOn f (Finset.range (2 * r + 1) : Set ℕ) (Finset.range (2 * r + 1) : Set ℕ) ∧
        (circulant (2 * r + 1) (r + 1)).edges.image (Finset.image f) ⊂
          (circulant (2 * r + 1) 2).blocker.edges)) ∧
    -- (4) Failure of minor-minimality for all r >= 4 via explicit C_3^2 ≅ J_2 minor
    (4 ≤ r →
      let L := r - 1
      let K := nStarTriangleK r
      let Mtri := (NStar r).minor (Finset.range n \ K) (K \ ({0, 1, L} : Finset ℕ))
      ¬ (NStar r).IsMinorMinimalNonRIdeal r ∧
      Clutter.IsIso Mtri (circulant 3 2) ∧
      Clutter.IsIso (circulant 3 2) (Jk 2) ∧
      (circulant 3 2).tau = 2 ∧
      (circulant 3 2).tauR r = (3 * r + 1) / 2 ∧
      (circulant 3 2).tauR r < 2 * r) :=
  Clutter.theorem_3_3_NStar_family_proved r hr

/-- Proposition 3.4 (`prop:N3star-minimal`): At `r = 3, n = 14`, `N_3*` (`21` edges) is
`2`-ideal and minor-minimal non-`3`-ideal, yet not minimally non-ideal. -/
theorem proposition_3_4_N3star_minor_minimal :
    (NStar 3).ground.card = 14 ∧
    (NStar 3).edges.card = 21 ∧
    (NStar 3).IsRIdeal 2 ∧
    (NStar 3).IsMinorMinimalNonRIdeal 3 ∧
    ¬ (NStar 3).IsMNI ∧
    Clutter.IsIso ((NStar 3).delete (Finset.range 14 \ nStarW 3)) (circulant 7 4) ∧
    Clutter.IsIso (circulant 7 4) (circulant 7 2).blocker :=
  Clutter.proposition_3_4_N3star_minor_minimal_proved

/-- Theorem 3.5 (`thm:gap-bound`): All-`r` (`r ≥ 3`) scalar gap bound `r τ(N) ≤ n + k - 2`. -/
theorem theorem_3_5_scalar_gap_bound (r : ℕ) (hr : 3 ≤ r) (N : Clutter α)
    (hmin : N.minEdgeSize = r)
    (hprop : ∀ D C : Finset α, D ⊆ N.ground → C ⊆ N.ground → Disjoint D C → (D ∪ C).Nonempty →
      (N.minor D C).IsRIdeal r)
    (S : Finset α) (hS : N.minEdgesClutter.IsCover S) (hk : 2 ≤ S.card)
    (e : Finset α) (he : e ∈ N.edges) (hdisj : Disjoint e S) :
    r * N.tau ≤ N.ground.card + S.card - 2 ∧
    (N.tauR r < r * N.tau →
      N.tauR r = N.ground.card ∧ r * N.tau - N.tauR r ≤ S.card - 2) :=
  Clutter.theorem_3_5_scalar_gap_bound_proved r hr N hmin hprop S hS hk e he hdisj

/-- Corollary 3.6 (`cor:r3-scalar`): Rank-3 unweighted scalar consequences. -/
theorem corollary_3_6_r3_scalar_consequences (N : Clutter α)
    (hmin : N.minEdgeSize = 3)
    (hprop : ∀ D C : Finset α, D ⊆ N.ground → C ⊆ N.ground → Disjoint D C → (D ∪ C).Nonempty →
      (N.minor D C).IsRIdeal 3) :
    (N.minEdgesClutter.tau = 2 →
      ((∃ S : Finset α, N.minEdgesClutter.IsCover S ∧ S.card = 2 ∧
          ∃ e ∈ N.edges, Disjoint e S) ∨ 6 ≤ N.ground.card) →
      N.tauR 3 = 3 * N.tau) ∧
    (2 ≤ N.minEdgesClutter.tau → N.ground.card ≤ 10 →
      ¬ (N.tauR 3 < 3 * N.tau ∧
        ∃ D C : Finset α, D ⊆ N.ground ∧ C ⊆ N.ground ∧ Disjoint D C ∧ (D ∪ C).Nonempty ∧
          (N.minor D C).HasLehmanCore ∧ 4 ≤ (N.minor D C).minEdgeSize)) :=
  Clutter.corollary_3_6_r3_scalar_consequences_proved N hmin hprop

/-! ## Section 4: Universal Common-Apex Theory and Exclusion for `r = 3, ..., 8` -/

/-- Theorem 4.1 (`thm:base-structure`): All-`r` exact-transversal packing, universal
`τ(N_0) = 1`, multi-sink descent, quadratic rank floor `r ≥ (Δ + 1)² + 2 ≥ 6`,
and sharpened order ceiling `n ≤ (r - 1) ⌊r / 2⌋ + 1`. -/
theorem theorem_4_1_common_apex_structure (r : ℕ) (hr : 3 ≤ r) (N : Clutter α)
    (hmm : N.IsMinorMinimalNonRIdeal r) (hmin : N.minEdgeSize = r)
    (d₀ : α) (hd₀ : d₀ ∈ N.ground) (hapex : ∀ h ∈ N.minEdges, d₀ ∈ h) :
    let W := N.ground.erase d₀
    let Hlink := N.linkClutter d₀
    let N₀ := N.delete {d₀}
    let U₁ := N.commonApexU1 d₀
    let X := W \ U₁
    let Δ := N.nextEdgeSize - r
    N₀.edges.Nonempty ∧
    1 ≤ Δ ∧ N.nextEdgeSize = r + Δ ∧
    -- (1) Exact-transversal packing and order floor
    (∃ (Bset : Finset (Finset α)) (lam : Finset α → ℝ),
      (∀ B ∈ Bset, (N.contract {d₀}).IsMinCover B ∧ 0 < lam B) ∧
      (∑ B ∈ Bset, lam B = 1) ∧
      (∀ w ∈ W, (∑ B ∈ Bset, if w ∈ B then lam B else 0) = 1 / ((r : ℝ) - 1)) ∧
      (∀ B ∈ Bset, ∀ f ∈ Hlink.edges, (B ∩ f).card = 1) ∧
      (∀ B ∈ Bset, Δ + 2 ≤ B.card ∧ 3 ≤ B.card) ∧
      (r - 1) * (Δ + 2) ≤ W.card ∧
      3 * (r - 1) ≤ W.card ∧
      3 * r - 2 ≤ N.ground.card ∧
      -- (2) Universal tau(N_0) = 1 and |U_1| <= r - 1
      U₁.Nonempty ∧ N₀.tau = 1 ∧
      (∀ B ∈ Bset, (B ∩ U₁).card ≤ 1) ∧
      (∀ B ∈ Bset, B.card ≤ U₁.card) ∧
      U₁.card ≤ r - 1 ∧
      -- (3) Multi-sink lower bound and quadratic rank floor
      (∀ v ∈ X, Δ + 1 ≤ (N.sinkSet d₀ v).card) ∧
      (∀ u ∈ U₁, (N.sinkNeighbors d₀ u).card ≤ r - 2) ∧
      (Δ + 1) * W.card ≤ (r + Δ - 1) * U₁.card ∧
      (Δ + 1) ^ 2 + 2 ≤ r ∧
      6 ≤ r ∧
      N.nextEdgeSize ≤ r + Nat.sqrt (r - 2) - 1 ∧
      -- (4) Per-transversal sink partition and sharpened order ceiling
      (∀ B ∈ Bset,
        (∀ v ∈ B \ U₁, N.sinkSet d₀ v ⊆ U₁ \ B) ∧
        (B \ U₁ : Set α).PairwiseDisjoint (fun v => N.sinkSet d₀ v) ∧
        (Δ + 1) * B.card ≤ U₁.card + Δ * (B ∩ U₁).card ∧
        B.card ≤ (r + Δ - 1) / (Δ + 1)) ∧
      (U₁.card = r - 1 ∨ (Δ + 1) * (Δ + 2) ≤ U₁.card) ∧
      N.ground.card ≤ (r - 1) * ((r + Δ - 1) / (Δ + 1)) + 1 ∧
      N.ground.card ≤ (r - 1) * (r / 2) + 1) :=
  Proofs.theorem_4_1_proved Clutter.lemma_2_2_r_ideal_polyhedral_proved
    Clutter.lemma_2_3_Jk_and_lehman_bounds_proved.1 Clutter.lemma_2_4_basic_mm_structure_proved
    r hr N hmm hmin d₀ hd₀ hapex

/-- Lemma 4.2 (`lem:tau-MU1-bound`): Contraction-deletion cover ceiling and zero
`(r - 1)`-partitions for `r ≥ 6`. -/
theorem lemma_4_2_contraction_deletion_ceiling (r : ℕ) (hr : 6 ≤ r) (N : Clutter α)
    (hmm : N.IsMinorMinimalNonRIdeal r) (hmin : N.minEdgeSize = r)
    (d₀ : α) (hd₀ : d₀ ∈ N.ground) (hapex : ∀ h ∈ N.minEdges, d₀ ∈ h)
    (z : α → ℝ) (hz : z ∈ N.blocker.coveringPolyhedron)
    (hgap : (∑ v ∈ N.ground, z v) < (r : ℝ))
    (vStar : α) (hvStar : vStar ∈ N.ground.erase d₀ \ N.commonApexU1 d₀)
    (hvMin : ∀ w ∈ N.ground.erase d₀ \ N.commonApexU1 d₀, z vStar ≤ z w) :
    let W := N.ground.erase d₀
    let Hlink := N.linkClutter d₀
    let N₀ := N.delete {d₀}
    let U₁ := N.commonApexU1 d₀
    let Δ := N.nextEdgeSize - r
    let Hv := Hlink.edges.filter (fun f => vStar ∉ f)
    let Zv := (W.erase vStar).filter (fun w => ∀ f ∈ Hv, w ∉ f)
    Zv = N.sinkSet d₀ vStar ∧
    -- (1) Empty intersection of H_{v*} and cover ceiling on (N_0 / U_1) \ v*
    (∀ x ∈ W, ∃ f ∈ Hv, x ∉ f) ∧
    ((N₀.contract U₁).delete {vStar}).tau ≤ (W.card - 2 * r + Δ + 2) / (Δ + 1) ∧
    -- (2) Specializing to Δ = 1, n = 3r - 2
    (Δ = 1 → N.ground.card = 3 * r - 2 →
      ((N₀.contract U₁).delete {vStar}).tau ≤ r / 2 ∧
      (N₀.contract U₁).tau ≤ r / 2 + 1 ∧
      (U₁.card = r - 1 →
        ¬ ∃ P : Fin (r - 1) → Finset α,
          (∀ i, (N.contract {d₀}).IsMinCover (P i)) ∧
          (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
          Finset.univ.biUnion P = W)) :=
  Proofs.lemma_4_2_proved Clutter.lemma_2_2_r_ideal_polyhedral_proved
    Clutter.lemma_2_3_Jk_and_lehman_bounds_proved.1 Clutter.lemma_2_4_basic_mm_structure_proved
    r hr N hmm hmin d₀ hd₀ hapex z hz hgap vStar hvStar hvMin

/-- Theorem 4.3 (`thm:boundary-r67`): Boundary exclusion (`Δ = 1, n = 3r - 2, |U₁| = r - 1`)
for `r ∈ {6, 7, 8, 9}` and complete common-apex closure for `r ∈ {3, 4, 5, 6, 7}`. -/
theorem theorem_4_3_boundary_exclusion_r6789 :
    (∀ (r : ℕ) (N : Clutter α) (d₀ : α),
      r ∈ ({6, 7, 8, 9} : Finset ℕ) →
      N.IsMinorMinimalNonRIdeal r → N.minEdgeSize = r →
      d₀ ∈ N.ground → (∀ h ∈ N.minEdges, d₀ ∈ h) →
      N.nextEdgeSize = r + 1 →
      N.ground.card = 3 * r - 2 →
      (N.commonApexU1 d₀).card = r - 1 →
      False) ∧
    (∀ (r : ℕ) (N : Clutter α),
      r ∈ ({3, 4, 5, 6, 7} : Finset ℕ) →
      N.IsMinorMinimalNonRIdeal r → N.minEdgeSize = r →
      2 ≤ N.minEdgesClutter.tau) :=
  Proofs.theorem_4_3_proved Clutter.lemma_2_2_r_ideal_polyhedral_proved
    Clutter.lemma_2_3_Jk_and_lehman_bounds_proved.1 Clutter.lemma_2_4_basic_mm_structure_proved

/-- Lemma 4.4 (`lem:allr-tools`): All-rank co-star disjointness, weighted-cover certificate,
all-even-`r` maximum-order parity exclusion, and repeated-block coupling. -/
theorem lemma_4_4_allr_common_apex_tools (r : ℕ) (hr : 4 ≤ r) (N : Clutter α)
    (hmm : N.IsMinorMinimalNonRIdeal r) (hmin : N.minEdgeSize = r)
    (d₀ : α) (hd₀ : d₀ ∈ N.ground) (hapex : ∀ h ∈ N.minEdges, d₀ ∈ h) :
    let W := N.ground.erase d₀
    let N₀ := N.delete {d₀}
    let U₁ := N.commonApexU1 d₀
    let X := W \ U₁
    let s := U₁.card
    let V₂ := X.filter (fun x => (N.sinkSet d₀ x).card = 2)
    -- (1) Co-star disjointness
    (∀ v ∈ V₂, ∀ u₁ u₂ : α, u₁ ≠ u₂ → N.sinkSet d₀ v = {u₁, u₂} →
      Disjoint (N.minEdgeStar u₁) (N.minEdgeStar u₂) ∧
      ∀ j ∈ U₁ \ ({u₁, u₂} : Finset α), ∀ Fj ∈ N.minEdgeStar j, v ∉ Fj →
        u₁ ∉ Fj ∧ u₂ ∉ Fj) ∧
    -- (2) Weighted-cover certificate
    (∀ v ∈ V₂, ∀ u₁ u₂ : α, u₁ ≠ u₂ → N.sinkSet d₀ v = {u₁, u₂} →
      ∀ F : α → Finset α,
      (∀ ℓ ∈ U₁, F ℓ ∈ N.minEdgeStar ℓ) →
      (∀ ℓ ∈ U₁ \ ({u₁, u₂} : Finset α), v ∉ F ℓ) →
      let k : α → ℕ := fun x => (U₁.filter (fun ℓ => x ∈ F ℓ)).card
      let H := N.contract {u₁}
      let y : α → ℕ := fun x => (if x ∈ H.ground then 1 else 0) + (if x = v then 1 else 0)
      let c : α → ℕ := fun x => k x + if x ∈ U₁.erase u₁ then 1 else 0
      H.IsRCover r y ∧
      ∀ (t : Finset (Finset α)) (μ : Finset α → ℝ),
        (∀ T ∈ t, H.IsMinCover T ∧ 0 < μ T) →
        (∑ T ∈ t, μ T = 1) →
        (∀ x ∈ H.ground, (r : ℝ) * (∑ T ∈ t, if x ∈ T then μ T else 0) ≤ (y x : ℝ)) →
        ({d₀, u₂} : Finset α) ∈ t ∧
        (∀ T ∈ t, d₀ ∈ T → T = {d₀, u₂}) ∧
        (r : ℝ) * μ {d₀, u₂} = 1 ∧
        (∑ x ∈ ({d₀, u₂} : Finset α), c x) = s + 2 ∧
        ((r - s + 1 : ℕ) : ℝ) ≤
          ∑ T ∈ t.filter (fun T => (∑ x ∈ T, c x) = s), (r : ℝ) * μ T ∧
        (∀ T ∈ t, (∑ x ∈ T, c x) = s →
          T ⊆ X ∧ N.IsMinCover T ∧ (N₀.contract U₁).IsCover T ∧
          (∀ ℓ ∈ U₁, (T ∩ F ℓ).card = 1) ∧ (∑ x ∈ T, k x) = s)) ∧
    -- (3) All-even-r maximum-order parity exclusion
    (Even r →
      (s = r - 1 → V₂.Nonempty →
        (∀ u ∈ U₁, (N.minEdgeStar u).card = 1) →
        (∀ x ∈ X, Even (N.sinkSet d₀ x).card) → False) ∧
      (N.ground.card = (r - 1).choose 2 + r → False)) ∧
    -- (4) Repeated-block coupling
    (∀ (Bset : Finset (Finset α)) (lam : Finset α → ℝ),
      (∀ B ∈ Bset, (N.contract {d₀}).IsMinCover B ∧ 0 < lam B) →
      (∑ B ∈ Bset, lam B = 1) →
      (∀ w ∈ W, (∑ B ∈ Bset, if w ∈ B then lam B else 0) = 1 / ((r : ℝ) - 1)) →
      (∀ B ∈ Bset, (B ∩ U₁).card ≤ 1) →
      let B₁ := Bset.filter (fun B => (B ∩ U₁).card = 1)
      let B₀ := Bset.filter (fun B => Disjoint B U₁)
      ∀ T : Finset α, T ⊆ X → (N₀.contract U₁).IsCover T →
        1 ≤ T.card → T.card + 2 ≤ s →
        (∀ B ∈ B₀, Disjoint T B) →
        ((1 : ℝ) < ∑ S ∈ T.powerset.filter (fun S => 2 ≤ S.card),
          ∑ B ∈ B₁.filter (fun B => B ∩ T = S), ((r : ℝ) - 1) * lam B) ∧
        3 ≤ T.card) ∧
    (s = r - 1 → 4 ≤ s → 3 ≤ (N₀.contract U₁).tau) :=
  Proofs.lemma_4_4_proved Clutter.lemma_2_2_r_ideal_polyhedral_proved
    Clutter.lemma_2_3_Jk_and_lehman_bounds_proved.1 Clutter.lemma_2_4_basic_mm_structure_proved
    r hr N hmm hmin d₀ hd₀ hapex

/-- Theorem 4.5 (`thm:r8-extinct`): Exclusion of `|U₁| = 6` for all `r ≥ 8` (forcing `|U₁| ≥ 7`)
and complete exclusion of `r = 8, |U₁| = 7`. -/
theorem theorem_4_5_U1_6_and_r8_exclusion :
    (∀ (r : ℕ) (N : Clutter α) (d₀ : α),
      8 ≤ r → N.IsMinorMinimalNonRIdeal r → N.minEdgeSize = r →
      d₀ ∈ N.ground → (∀ h ∈ N.minEdges, d₀ ∈ h) →
      (N.commonApexU1 d₀).card ≠ 6 ∧ 7 ≤ (N.commonApexU1 d₀).card) ∧
    (∀ (N : Clutter α) (d₀ : α),
      N.IsMinorMinimalNonRIdeal 8 → N.minEdgeSize = 8 →
      d₀ ∈ N.ground → (∀ h ∈ N.minEdges, d₀ ∈ h) →
      (N.commonApexU1 d₀).card = 7 → False) :=
  Proofs.theorem_4_5_proved Clutter.lemma_2_2_r_ideal_polyhedral_proved
    Clutter.lemma_2_3_Jk_and_lehman_bounds_proved.1 Clutter.lemma_2_4_basic_mm_structure_proved

/-- Corollary 4.6 (`cor:r3to8`): Complete common-apex exclusion `τ(N_r) ≥ 2` across all six
consecutive ranks `r = 3, 4, 5, 6, 7, 8`. -/
theorem corollary_4_6_common_apex_exclusion_r3_to_r8 (r : ℕ)
    (hr : r ∈ ({3, 4, 5, 6, 7, 8} : Finset ℕ)) (N : Clutter α)
    (hmm : N.IsMinorMinimalNonRIdeal r) (hmin : N.minEdgeSize = r) :
    2 ≤ N.minEdgesClutter.tau :=
  Proofs.corollary_4_6_proved Clutter.lemma_2_2_r_ideal_polyhedral_proved
    Clutter.lemma_2_3_Jk_and_lehman_bounds_proved.1 Clutter.lemma_2_4_basic_mm_structure_proved
    r hr N hmm hmin

/-! ## Section 5: All-Rank Sharp and Nonsharp Lehman-Minor Exclusions -/

/-- Lemma 5.1 (`lem:sharp-displacement`): Sharp-order private-trace uniqueness and
displacement bound for arbitrary `(|D|, |C|)`. -/
theorem lemma_5_1_sharp_displacement (r : ℕ) (hr : 3 ≤ r) (N : Clutter α)
    (hmm : N.IsMinorMinimalNonRIdeal r) (hmin : N.minEdgeSize = r)
    (D C : Finset α) (hD : D ⊆ N.ground) (hC : C ⊆ N.ground) (hDC : Disjoint D C)
    (hD2 : 2 ≤ D.card)
    (hMleh : (N.minor D C).HasLehmanCore)
    (hMq : r + 1 ≤ (N.minor D C).minEdgeSize)
    (hsharp : (N.minor D C).ground.card = r * (N.minor D C).tau + 1)
    (u : α) (hu : N.IsActiveRoot D u) :
    let M := N.minor D C
    let m := M.ground.card
    let s := M.tau
    let d := M.minEdgeSize * s - m
    let h := N.minPrivateTraceSize D C u
    M.minEdgeSize = r + 1 ∧ d = s - 1 ∧
    -- (1) Unique shortest u-private trace P of size h
    (∃! P : Finset α, P ∈ N.privateOrdinaryTraces D C u ∧ P.card = h) ∧
    (∀ P : Finset α, P ∈ N.privateOrdinaryTraces D C u → P.card = h →
      (∀ B ∈ M.minSizeCovers, (B ∩ P).card ≤ 1) ∧
      (∀ B ∈ M.minSizeCovers, (B ∩ P).Nonempty → N.IsGoodCoverAt D C u B) ∧
      -- (2) Matrix identities and h <= r + 1 - d when h > 0
      (∀ (A B : Fin m → Finset α),
        (∀ i, A i ∈ M.minEdges) → Function.Injective A →
        (∀ j, B j ∈ M.minSizeCovers) → Function.Injective B →
        (∀ i j, (A i ∩ B j).card = 1 + if i = j then d else 0) →
        let Iu := Finset.univ.filter (fun i : Fin m => Disjoint (B i) P)
        (∀ i : Fin m, (B i ∩ P).card = if i ∈ Iu then 0 else 1) ∧
        (∀ x ∈ M.ground,
          ((Iu.filter (fun i => x ∈ A i)).card : ℤ) =
            ((r + 1 - h : ℕ) : ℤ) - if x ∈ P then (d : ℤ) else 0)) ∧
      (0 < h → h + d ≤ r + 1) ∧
      -- (3) Displacement bound
      (∀ S ∈ N.privateOrdinaryTraces D C u, S.card < h + d → P ⊆ S) ∧
      (C.card < d → ∀ e ∈ N.privateMinEdges D u, P ⊆ e) ∧
      (C.card ≤ r - 2 → s ≤ C.card + 3)) :=
  Proofs.lemma_5_1_proved Clutter.lemma_2_2_r_ideal_polyhedral_proved
    r hr N hmm hmin D C hD hC hDC hD2 hMleh hMq hsharp u hu

/-- Theorem 5.2 (`thm:sharp-pure`): All-`r ≥ 3` sharp-order pure-deletion exclusions
(`s ≤ 3`, `|D| ≥ 3`, and at `s = 3`: containment, `|S| ≠ 2`, `|D|(r - 1) ≥ 3r + 1`,
and `|D| ≥ 7` at `r = 3`). -/
theorem theorem_5_2_sharp_pure_deletion (r : ℕ) (hr : 3 ≤ r) (N : Clutter α)
    (hmm : N.IsMinorMinimalNonRIdeal r) (hmin : N.minEdgeSize = r)
    (D : Finset α) (hDmin : N.minEdgesClutter.IsMinCover D) (hD2 : 2 ≤ D.card)
    (hMleh : (N.delete D).HasLehmanCore)
    (hMq : r + 1 ≤ (N.delete D).minEdgeSize)
    (hsharp : (N.delete D).ground.card = r * (N.delete D).tau + 1) :
    let M := N.delete D
    let s := M.tau
    let W := M.ground
    -- (1) s <= 3
    s ≤ 3 ∧
    -- (2) |D| >= 3
    3 ≤ D.card ∧
    -- (3) s = 3 containment law, |S| != 2, |D|(r - 1) >= 3r + 1, and r = 3 => |D| >= 7
    (s = 3 →
      (∀ u ∈ D, ∃! Pu : Finset α, Pu.card = r - 1 ∧
        (∀ e ∈ N.privateMinEdges D u, e ∩ W = Pu) ∧ (N.privateMinEdges D u).Nonempty) ∧
      (∀ f ∈ N.minEdges,
        (f ∩ W ⊆ (f ∩ D).biUnion (fun u =>
          ((N.privateMinEdges D u).biUnion (fun e => e ∩ W)))) ∧
        (f ∩ D).card ≠ 2) ∧
      3 * r + 1 ≤ D.card * (r - 1) ∧
      D.card ≠ 3 ∧
      (r ∈ ({3, 4} : Finset ℕ) → D.card ≠ 4) ∧
      (r = 3 → 7 ≤ D.card)) :=
  Proofs.theorem_5_2_proved Clutter.lemma_2_2_r_ideal_polyhedral_proved
    Clutter.lemma_2_4_basic_mm_structure_proved
    r hr N hmm hmin D hDmin hD2 hMleh hMq hsharp

/-- Lemma 5.3 (`lem:protected-del`): Two roots and a protected deletion. -/
theorem lemma_5_3_protected_deletion (r : ℕ) (hr : 3 ≤ r) (N : Clutter α)
    (hmm : N.IsMinorMinimalNonRIdeal r) (hmin : N.minEdgeSize = r)
    (a b : α) (hab : a ≠ b) (C : Finset α)
    (hD : ({a, b} : Finset α) ⊆ N.ground) (hC : C ⊆ N.ground)
    (hDC : Disjoint ({a, b} : Finset α) C) (hCne : C.Nonempty)
    (hDcov : N.minEdgesClutter.IsCover {a, b})
    (htau : 3 ≤ (N.minor {a, b} C).tau)
    (eb : Finset α) (heb : eb ∈ N.privateEdges {a, b} b)
    (H : Finset α)
    (hHdef : H = (N.ground \ ({a, b} ∪ C)).filter (fun w =>
      ∀ e ∈ N.privateMinEdges {a, b} b, w ∈ e))
    (hP0 : eb ∩ (N.ground \ ({a, b} ∪ C)) ⊆ H)
    (witness : α → Finset α)
    (hwit : ∀ c ∈ C, witness c ∈ N.minEdges ∧ a ∈ witness c ∧ c ∈ witness c)
    (K : Finset α)
    (hKdef : K = C.biUnion (fun c => witness c ∩ (N.ground \ ({a, b} ∪ C))))
    (hsite : ((N.ground \ ({a, b} ∪ C)) \ (K ∪ H)).Nonempty) :
    False :=
  Proofs.lemma_5_3_proved Clutter.lemma_2_2_r_ideal_polyhedral_proved
    Clutter.lemma_2_4_basic_mm_structure_proved
    r hr N hmm hmin a b hab C hD hC hDC hCne hDcov htau eb heb H hHdef hP0 witness hwit K hKdef hsite

/-- Theorem 5.4 (`thm:sharp-dc`): All-rank sharp-order `(2, 1)` noncycle and `(2, 2)`
exclusions for all `r ≥ 4`. -/
theorem theorem_5_4_sharp_dc_exclusions (r : ℕ) (hr : 4 ≤ r) (N : Clutter α)
    (hmm : N.IsMinorMinimalNonRIdeal r) (hmin : N.minEdgeSize = r)
    (htau2 : 2 ≤ N.minEdgesClutter.tau)
    (D C : Finset α) (hD : D ⊆ N.ground) (hC : C ⊆ N.ground) (hDC : Disjoint D C)
    (hD2 : D.card = 2) (hC1 : 1 ≤ C.card) (hC2 : C.card ≤ r - 2)
    (hMleh : (N.minor D C).HasLehmanCore)
    (hMq : r + 1 ≤ (N.minor D C).minEdgeSize)
    (hsharp : (N.minor D C).ground.card = r * (N.minor D C).tau + 1) :
    let s := (N.minor D C).tau
    -- (1) Sharp ceiling s <= |C| + 2, and at equality each root misses a special in all r-edges
    s ≤ C.card + 2 ∧
    (s = C.card + 2 →
      ∀ u ∈ D, ∃ c ∈ C, ∀ e ∈ N.minEdges, u ∈ e → c ∉ e) ∧
    -- (2) Sharp noncycle (2, 1) exclusion
    (C.card = 1 → s = 2) ∧
    -- (3) Sharp (2, 2) exclusion for s >= 4
    (C.card = 2 → s ≤ 3) :=
  Proofs.theorem_5_4_proved Clutter.lemma_2_2_r_ideal_polyhedral_proved
    Clutter.lemma_2_4_basic_mm_structure_proved
    r hr N hmm hmin htau2 D C hD hC hDC hD2 hC1 hC2 hMleh hMq hsharp

/-- Theorem 5.5 (`thm:nonsharp`): All-rank nonsharp excess bound, repeated-label
avoidance/exactness theorem, thin three-cover odd-cycle avoidance, and wider odd-cycle
even-run parity / unique shortest trace theorem. -/
theorem theorem_5_5_nonsharp_excess_and_parity (r : ℕ) (hr : 3 ≤ r) (N : Clutter α)
    (hmm : N.IsMinorMinimalNonRIdeal r) (hmin : N.minEdgeSize = r)
    (htau2 : 2 ≤ N.minEdgesClutter.tau)
    (D C : Finset α) (hD : D ⊆ N.ground) (hC : C ⊆ N.ground) (hDC : Disjoint D C)
    (hD2 : 2 ≤ D.card)
    (hMleh : (N.minor D C).HasLehmanCore)
    (hMq : r + 1 ≤ (N.minor D C).minEdgeSize)
    (u : α) (hu : N.IsActiveRoot D u)
    (P : Finset α) (hPmem : P ∈ N.privateOrdinaryTraces D C u)
    (hPmin : P.card = N.minPrivateTraceSize D C u) (hPh : P.card ≤ r - 1) :
    let M := N.minor D C
    let m := M.ground.card
    let q := M.minEdgeSize
    let s := M.tau
    let d := q * s - m
    let h := P.card
    let excess : Finset α → ℕ := fun B =>
      (B ∩ P).card - if N.IsGoodCoverAt D C u B then 1 else 0
    let totalExcess : ℕ := ∑ B ∈ M.minSizeCovers, excess B
    -- (1) Quantitative excess bound whenever d = 1 or q = r + 1
    ((∀ B ∈ M.minSizeCovers, (if N.IsGoodCoverAt D C u B then 1 else 0) ≤ (B ∩ P).card) ∧
      ((d = 1 ∨ q = r + 1) → r * totalExcess ≤ (m - r * s) * (m - h)) ∧
      (q = r + 1 → s = 3 → d = 1 → C.card = 1 → r * totalExcess ≤ 4 * r + 8 ∧
        (9 ≤ r → totalExcess ≤ 4)) ∧
      (q = r + 2 → s = 2 → d = 1 → C.card = 1 → r * totalExcess ≤ 3 * r + 15 ∧
        (16 ≤ r → totalExcess ≤ 3))) ∧
    -- (2) Repeated-label avoidance / exactness theorem
    (∀ L : List (Finset α),
      (∀ B ∈ L, B ∈ M.minSizeCovers) →
      L.length ≤ r →
      (∃ B ∈ L, ¬ N.IsGoodCoverAt D C u B) →
      ∃ S ∈ N.privateOrdinaryTraces D C u,
        (∀ B ∈ L, ¬ N.IsGoodCoverAt D C u B → Disjoint B S) ∧
        (∀ B ∈ L, N.IsGoodCoverAt D C u B → (B ∩ S).card = 1)) ∧
    -- (3a) Thin three-cover odd-cycle avoidance
    (q = r + 1 → s = 3 → d = 1 →
      let badCovers := M.minSizeCovers.filter (fun B => ¬ N.IsGoodCoverAt D C u B)
      let goodCovers := M.minSizeCovers.filter (fun B => N.IsGoodCoverAt D C u B)
      let Zb := badCovers.biUnion id
      let IsForced : α → Prop := fun x =>
        ∃ B ∈ goodCovers, B \ Zb = {x}
      (∀ B ∈ goodCovers, (B \ Zb).Nonempty) ∧
      (5 ≤ r → ∀ B ∈ goodCovers, ∀ v₁ ∈ B, ∀ v₂ ∈ B, v₁ ≠ v₂ →
        ¬ (IsForced v₁ ∧ IsForced v₂)) ∧
      (∀ (k : ℕ) (_ : Odd k) (cyc : ℕ → α) (badList : List (Finset α)),
        (∀ i < k, ∀ j < k, i ≠ j → cyc i ≠ cyc j) →
        (∀ B ∈ badList, B ∈ badCovers) →
        1 ≤ badList.length →
        (∀ i < k, ∃ z ∈ Zb,
          ({cyc i, cyc ((i + 1) % k), z} : Finset α) ∈ goodCovers ∧
          ∃ B ∈ badList, z ∈ B) →
        k + badList.length ≤ r → False)) ∧
    -- (3b) Wider odd-cycle even-run parity and unique shortest trace when o >= 3
    (s = 2 → d = 1 → m = 2 * q - 1 →
      ∀ (v : ℕ → α),
        (∀ i, v (i + m) = v i) →
        Set.InjOn v (Finset.range m : Set ℕ) →
        (Finset.range m).image v = M.ground →
        M.minSizeCovers = (Finset.range m).image (fun i => ({v i, v (i + 1)} : Finset α)) →
        let isGoodEdge : ℕ → Prop := fun i => N.IsGoodCoverAt D C u {v i, v (i + 1)}
        let goodCount := ((Finset.range m).filter (fun i => isGoodEdge i)).card
        (∀ a L : ℕ, 1 ≤ L → L < m →
          ¬ isGoodEdge (a + m - 1) →
          (∀ t < L, isGoodEdge (a + t)) →
          ¬ isGoodEdge (a + L) →
          Even L) ∧
        totalExcess + goodCount = 2 * h ∧
        Even totalExcess ∧
        (q = r + 2 → C.card = 1 → 16 ≤ r → totalExcess ≤ 2) ∧
        (q = r + 2 →
          ∀ (badStarts : Finset ℕ), badStarts ⊆ Finset.range m → 3 ≤ badStarts.card →
            (∀ a ∈ badStarts, ∃ b : ℕ, Odd b ∧ b < m ∧
              isGoodEdge (a + m - 1) ∧
              (∀ t < b, ¬ isGoodEdge (a + t)) ∧
              isGoodEdge (a + b)) →
            totalExcess = 0 ∧
            ∀ P' ∈ N.privateOrdinaryTraces D C u, P'.card = h → P' = P)) :=
  Proofs.theorem_5_5_proved Clutter.lemma_2_2_r_ideal_polyhedral_proved
    r hr N hmm hmin htau2 D C hD hC hDC hD2 hMleh hMq u hu P hPmem hPmin hPh

end DingClutter
