/-
Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import DingClutter.Defs.Core
public import DingClutter.Defs.Constructions
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Elementary Clutter Lemmas for Sections 4 and 5

Purely combinatorial and linear-arithmetic helpers on `Clutter α` used across
the common-apex (`§4`) and Lehman-minor (`§5`) proof modules:
- `minimalize` membership, monotonicity, and `delete`/`contract`/`minor` algebra,
- cover lifting from contractions and minimal-cover extraction,
- `Clutter.IsIso` preservation of `IsRIdeal`,
- tight-edge saturation in fractional cover packings (`packing_tight_edge`),
- lower bound `k ≤ ∑ z v * y v` on any `k`-ideal contraction minor, and
- extraction of an optimal blocker witness `z` minimizing `z · y` over `r`-covers.
-/

@[expose] public section

open scoped BigOperators

namespace DingClutter

namespace Clutter

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-! ### Minimalize & Basic Edge/Ground Helpers -/

lemma mem_minimalize {S : Finset (Finset α)} {e : Finset α} :
    e ∈ minimalize S ↔ e ∈ S ∧ ∀ e' ∈ S, e' ⊆ e → e' = e := by
  simp [minimalize]

lemma exists_minimalize_subset {S : Finset (Finset α)} {e : Finset α} (he : e ∈ S) :
    ∃ e' ∈ minimalize S, e' ⊆ e := by
  induction hn : e.card using Nat.strong_induction_on generalizing e with
  | h n ih =>
    by_cases hmin : ∀ f ∈ S, f ⊆ e → f = e
    · exact ⟨e, mem_minimalize.mpr ⟨he, hmin⟩, Finset.Subset.refl e⟩
    · push Not at hmin
      rcases hmin with ⟨f, hfS, hfsub, hfne⟩
      have hss : f ⊂ e := Finset.ssubset_iff_subset_ne.mpr ⟨hfsub, hfne⟩
      have hcard : f.card < n := hn ▸ Finset.card_lt_card hss
      rcases ih f.card hcard hfS rfl with ⟨e', he'min, he'sub⟩
      exact ⟨e', he'min, Finset.Subset.trans he'sub hfsub⟩

private lemma sdiff_sdiff_eq_sdiff_union_finset (A B C : Finset α) :
    (A \ B) \ C = A \ (B ∪ C) := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

lemma minor_empty_right (H : Clutter α) (D : Finset α) :
    H.minor D ∅ = H.delete D := by
  cases H with
  | mk ground edges sub anti =>
    simp only [minor, delete, contract, Finset.sdiff_empty]
    congr 1
    ext e
    simp only [mem_minimalize, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨f, hf, rfl⟩, _⟩
      exact hf
    · intro he
      refine ⟨⟨e, he, rfl⟩, ?_⟩
      rintro e' ⟨f, hf, rfl⟩ hsub
      exact anti f hf.1 e he.1 hsub

lemma minor_empty_left (H : Clutter α) (C : Finset α) :
    H.minor ∅ C = H.contract C := by
  cases H with
  | mk ground edges sub anti =>
    simp only [minor, delete, contract, Finset.sdiff_empty, Finset.disjoint_empty_right,
      Finset.filter_true]

lemma delete_delete (H : Clutter α) (D₁ D₂ : Finset α) :
    (H.delete D₁).delete D₂ = H.delete (D₁ ∪ D₂) := by
  cases H with
  | mk ground edges sub anti =>
    simp only [delete]
    refine Clutter.mk.injEq .. |>.mpr ⟨sdiff_sdiff_eq_sdiff_union_finset ground D₁ D₂, ?_⟩
    ext e
    simp [Finset.disjoint_union_right, and_assoc]

lemma contract_contract (H : Clutter α) (C₁ C₂ : Finset α) :
    (H.contract C₁).contract C₂ = H.contract (C₁ ∪ C₂) := by
  cases H with
  | mk ground edges sub anti =>
    simp only [contract]
    refine Clutter.mk.injEq .. |>.mpr ⟨sdiff_sdiff_eq_sdiff_union_finset ground C₁ C₂, ?_⟩
    ext e
    simp only [mem_minimalize, Finset.mem_image]
    constructor
    · rintro ⟨⟨f, ⟨⟨g, hg, rfl⟩, _⟩, rfl⟩, hemin⟩
      refine ⟨⟨g, hg, (sdiff_sdiff_eq_sdiff_union_finset g C₁ C₂).symm⟩, ?_⟩
      rintro e' ⟨g', hg', rfl⟩ hsub
      rcases exists_minimalize_subset (S := edges.image (fun x => x \ C₁))
        (Finset.mem_image.mpr ⟨g', hg', rfl⟩) with ⟨f', hf'min, hf'sub⟩
      have h1 : f' \ C₂ ⊆ (g \ C₁) \ C₂ := by
        calc f' \ C₂ ⊆ (g' \ C₁) \ C₂ := Finset.sdiff_subset_sdiff hf'sub (Finset.Subset.refl _)
          _ = g' \ (C₁ ∪ C₂) := sdiff_sdiff_eq_sdiff_union_finset g' C₁ C₂
          _ ⊆ (g \ C₁) \ C₂ := hsub
      have h2 : f' \ C₂ = (g \ C₁) \ C₂ :=
        hemin (f' \ C₂) ⟨f', by simpa [Finset.mem_image] using mem_minimalize.mp hf'min, rfl⟩ h1
      have h3 : (g \ C₁) \ C₂ ⊆ g' \ (C₁ ∪ C₂) := by
        rw [← h2]
        calc f' \ C₂ ⊆ (g' \ C₁) \ C₂ := Finset.sdiff_subset_sdiff hf'sub (Finset.Subset.refl _)
          _ = g' \ (C₁ ∪ C₂) := sdiff_sdiff_eq_sdiff_union_finset g' C₁ C₂
      exact Finset.Subset.antisymm hsub h3
    · rintro ⟨⟨g, hg, rfl⟩, hemin⟩
      rcases exists_minimalize_subset (S := edges.image (fun x => x \ C₁))
        (Finset.mem_image.mpr ⟨g, hg, rfl⟩) with ⟨f, hfmin, hfsub⟩
      have hfsub2 : f \ C₂ ⊆ g \ (C₁ ∪ C₂) := by
        rw [← sdiff_sdiff_eq_sdiff_union_finset g C₁ C₂]
        exact Finset.sdiff_subset_sdiff hfsub (Finset.Subset.refl _)
      rcases mem_minimalize.mp hfmin with ⟨hfimg, _⟩
      rcases Finset.mem_image.mp hfimg with ⟨g₀, hg₀, rfl⟩
      have heq : (g₀ \ C₁) \ C₂ = g \ (C₁ ∪ C₂) := by
        rw [sdiff_sdiff_eq_sdiff_union_finset] at hfsub2 ⊢
        exact hemin (g₀ \ (C₁ ∪ C₂)) ⟨g₀, hg₀, rfl⟩ hfsub2
      refine ⟨⟨g₀ \ C₁, by simpa [Finset.mem_image] using mem_minimalize.mp hfmin, heq⟩, ?_⟩
      rintro e' ⟨f', hf'min, rfl⟩ hsub
      rcases hf'min.1 with ⟨g', hg', rfl⟩
      rw [sdiff_sdiff_eq_sdiff_union_finset] at hsub ⊢
      exact hemin (g' \ (C₁ ∪ C₂)) ⟨g', hg', rfl⟩ hsub

lemma delete_contract_comm (H : Clutter α) {D C : Finset α} (hDC : Disjoint D C) :
    (H.delete D).contract C = (H.contract C).delete D := by
  cases H with
  | mk ground edges sub anti =>
    simp only [delete, contract]
    have hgr : (ground \ D) \ C = (ground \ C) \ D := by
      rw [sdiff_sdiff_eq_sdiff_union_finset, sdiff_sdiff_eq_sdiff_union_finset, Finset.union_comm]
    refine Clutter.mk.injEq .. |>.mpr ⟨hgr, ?_⟩
    ext e
    simp only [mem_minimalize, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨f, ⟨hfE, hfD⟩, rfl⟩, hmin⟩
      refine ⟨⟨⟨f, hfE, rfl⟩, ?_⟩, Disjoint.mono_left Finset.sdiff_subset hfD⟩
      rintro e' ⟨g, hgE, rfl⟩ hsub
      have hgD : Disjoint g D := by
        rw [Finset.disjoint_left]
        intro x hxg hxD
        have hxC : x ∉ C := Finset.disjoint_left.mp hDC hxD
        have : x ∈ f \ C := hsub (Finset.mem_sdiff.mpr ⟨hxg, hxC⟩)
        exact Finset.disjoint_left.mp hfD (Finset.mem_sdiff.mp this).1 hxD
      exact hmin (g \ C) ⟨g, ⟨hgE, hgD⟩, rfl⟩ hsub
    · rintro ⟨⟨⟨f, hfE, rfl⟩, hmin⟩, hfD⟩
      have hfD' : Disjoint f D := by
        rw [Finset.disjoint_left]
        intro x hxf hxD
        have hxC : x ∉ C := Finset.disjoint_left.mp hDC hxD
        exact Finset.disjoint_left.mp hfD (Finset.mem_sdiff.mpr ⟨hxf, hxC⟩) hxD
      refine ⟨⟨f, ⟨hfE, hfD'⟩, rfl⟩, ?_⟩
      rintro e' ⟨g, ⟨hgE, _⟩, rfl⟩ hsub
      exact hmin (g \ C) ⟨g, hgE, rfl⟩ hsub

lemma minor_delete (H : Clutter α) {D C D' : Finset α} (hCD' : Disjoint C D') :
    (H.minor D C).delete D' = H.minor (D ∪ D') C := by
  unfold minor
  rw [← delete_contract_comm (H.delete D) hCD'.symm, delete_delete]

lemma minor_contract (H : Clutter α) (D C C' : Finset α) :
    (H.minor D C).contract C' = H.minor D (C ∪ C') := by
  unfold minor
  rw [contract_contract]

/-! ### Covers, Minimal Covers, and `minEdgeSize` -/

lemma isCover_of_contract {H : Clutter α} {C B : Finset α} (hB : (H.contract C).IsCover B) :
    H.IsCover B := by
  refine ⟨Finset.Subset.trans hB.1 Finset.sdiff_subset, ?_⟩
  intro e he
  rcases exists_minimalize_subset (S := H.edges.image (fun f => f \ C))
    (Finset.mem_image.mpr ⟨e, he, rfl⟩) with ⟨e', he'min, he'sub⟩
  rcases hB.2 e' he'min with ⟨x, hx⟩
  rw [Finset.mem_inter] at hx
  exact ⟨x, Finset.mem_inter.mpr ⟨hx.1, (Finset.mem_sdiff.mp (he'sub hx.2)).1⟩⟩

lemma isMinCover_of_contract {H : Clutter α} {C B : Finset α} (hB : (H.contract C).IsMinCover B) :
    H.IsMinCover B := by
  refine ⟨isCover_of_contract hB.1, ?_⟩
  intro B' _ hB'cov hB'sub
  have hB'ground : B' ⊆ H.ground \ C := Finset.Subset.trans hB'sub hB.1.1
  have hB'con : (H.contract C).IsCover B' := by
    refine ⟨hB'ground, ?_⟩
    intro e' he'
    rcases (mem_minimalize.mp he').1 |> Finset.mem_image.mp with ⟨e, he, rfl⟩
    rcases hB'cov.2 e he with ⟨x, hx⟩
    rw [Finset.mem_inter] at hx
    have hxC : x ∉ C := (Finset.mem_sdiff.mp (hB'ground hx.1)).2
    exact ⟨x, Finset.mem_inter.mpr ⟨hx.1, Finset.mem_sdiff.mpr ⟨hx.2, hxC⟩⟩⟩
  exact hB.2 B' (Finset.mem_powerset.mpr hB'ground) hB'con hB'sub

lemma exists_minCover_subset {H : Clutter α} {B : Finset α} (hB : H.IsCover B) :
    ∃ B' ⊆ B, H.IsMinCover B' := by
  induction hn : B.card using Nat.strong_induction_on generalizing B with
  | h n ih =>
    by_cases hmin : ∀ B' ∈ H.ground.powerset, H.IsCover B' → B' ⊆ B → B' = B
    · exact ⟨B, Finset.Subset.refl B, hB, hmin⟩
    · push Not at hmin
      rcases hmin with ⟨B', _, hB'cov, hB'sub, hB'ne⟩
      have hss : B' ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hB'sub, hB'ne⟩
      have hcard : B'.card < n := hn ▸ Finset.card_lt_card hss
      rcases ih B'.card hcard hB'cov rfl with ⟨B₀, hB₀sub, hB₀min⟩
      exact ⟨B₀, Finset.Subset.trans hB₀sub hB'sub, hB₀min⟩

lemma minEdgeSize_le_card {H : Clutter α} {e : Finset α} (he : e ∈ H.edges) :
    H.minEdgeSize ≤ e.card := by
  have hne : H.edges.Nonempty := ⟨e, he⟩
  unfold minEdgeSize
  simp only [hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem Finset.card he)

lemma edges_nonempty_of_minEdgeSize_pos {H : Clutter α} (hpos : 0 < H.minEdgeSize) :
    H.edges.Nonempty := by
  by_contra h
  unfold minEdgeSize at hpos
  simp only [h, ↓reduceDIte] at hpos
  omega

lemma empty_not_mem_edges_of_minEdgeSize_pos {H : Clutter α} (hpos : 0 < H.minEdgeSize) :
    ∅ ∉ H.edges := by
  intro hmem
  have hle := minEdgeSize_le_card hmem
  simp at hle
  omega

lemma minEdges_nonempty_of_edges_nonempty {H : Clutter α} (hne : H.edges.Nonempty) :
    H.minEdges.Nonempty := by
  unfold minEdges minEdgeSize
  simp only [hne, ↓reduceDIte]
  have hmem := Finset.min'_mem (H.edges.image Finset.card) (hne.image Finset.card)
  rcases Finset.mem_image.mp hmem with ⟨e, he, hcard⟩
  exact ⟨e, Finset.mem_filter.mpr ⟨he, by simp [hcard]⟩⟩

lemma isRCover_const_one {H : Clutter α} {r : ℕ} (h : ∀ e ∈ H.edges, r ≤ e.card) :
    H.IsRCover r (fun _ => 1) := by
  intro e he
  simpa using h e he

/-! ### `Clutter.IsIso` Invariance of `tauWeighted` and `IsRIdeal` -/

/-- Pullback of `tauWeighted` along a clutter isomorphism `f : H₁ → H₂` (no `Nonempty α` needed!). -/
lemma isIso_tauWeighted {H₁ : Clutter α} {H₂ : Clutter β} {f : α → β}
    (hbij : Set.BijOn f (H₁.ground : Set α) (H₂.ground : Set β))
    (hedges : H₂.edges = H₁.edges.image (fun e => e.image f))
    (r : ℕ) (w₂ : β → ℕ) :
    H₂.tauWeighted r w₂ = H₁.tauWeighted r (fun v => w₂ (f v)) := by
  classical
  have hsum_eq : ∀ y₂ : β → ℕ,
      (∑ u ∈ H₂.ground, w₂ u * y₂ u) = ∑ v ∈ H₁.ground, w₂ (f v) * y₂ (f v) := by
    intro y₂
    symm
    refine Finset.sum_nbij f (fun v hv => hbij.mapsTo hv)
      (fun v₁ hv₁ v₂ hv₂ h => hbij.injOn hv₁ hv₂ h)
      (fun u hu => ?_) (fun v _ => rfl)
    rcases hbij.surjOn hu with ⟨v, hv, rfl⟩
    exact ⟨v, hv, rfl⟩
  have hcov_pull : ∀ y₂ : β → ℕ, H₂.IsRCover r y₂ → H₁.IsRCover r (fun v => y₂ (f v)) := by
    intro y₂ hy₂ e he
    have he2 : e.image f ∈ H₂.edges := by rw [hedges]; exact Finset.mem_image_of_mem _ he
    have hcard := hy₂ (e.image f) he2
    have hsum_e : ∑ u ∈ e.image f, y₂ u = ∑ v ∈ e, y₂ (f v) := by
      refine Finset.sum_image ?_
      intro x hx y hy hxy
      exact hbij.injOn (H₁.subset_ground e he hx) (H₁.subset_ground e he hy) hxy
    rwa [hsum_e] at hcard
  have hcov_push : ∀ y₁ : α → ℕ, H₁.IsRCover r y₁ →
      ∃ y₂ : β → ℕ, H₂.IsRCover r y₂ ∧
        (∑ u ∈ H₂.ground, w₂ u * y₂ u) = ∑ v ∈ H₁.ground, w₂ (f v) * y₁ v := by
    intro y₁ hy₁
    let y₂ : β → ℕ := fun u =>
      if hu : u ∈ H₂.ground then y₁ (Classical.choose (hbij.surjOn hu)) else 0
    have hy₂_f : ∀ v ∈ H₁.ground, y₂ (f v) = y₁ v := by
      intro v hv
      have hfv : f v ∈ H₂.ground := hbij.mapsTo hv
      simp only [y₂, hfv, ↓reduceDIte]
      have hspec := Classical.choose_spec (hbij.surjOn hfv)
      have heq : Classical.choose (hbij.surjOn hfv) = v :=
        hbij.injOn hspec.1 hv hspec.2
      rw [heq]
    refine ⟨y₂, ?_, ?_⟩
    · intro e' he'
      rw [hedges] at he'
      rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
      have hsum_e : ∑ u ∈ e.image f, y₂ u = ∑ v ∈ e, y₁ v := by
        rw [Finset.sum_image (fun x hx y hy hxy =>
          hbij.injOn (H₁.subset_ground e he hx) (H₁.subset_ground e he hy) hxy)]
        exact Finset.sum_congr rfl fun v hv => hy₂_f v (H₁.subset_ground e he hv)
      rw [hsum_e]
      exact hy₁ e he
    · rw [hsum_eq y₂]
      exact Finset.sum_congr rfl fun v hv => by rw [hy₂_f v hv]
  apply le_antisymm
  · refine le_iInf fun y₁ => le_iInf fun hy₁ => ?_
    rcases hcov_push y₁ hy₁ with ⟨y₂, hy₂, hsum⟩
    calc H₂.tauWeighted r w₂
        ≤ ((∑ u ∈ H₂.ground, w₂ u * y₂ u : ℕ) : ENat) := iInf₂_le y₂ hy₂
      _ = ((∑ v ∈ H₁.ground, w₂ (f v) * y₁ v : ℕ) : ENat) := by rw [hsum]
  · refine le_iInf fun y₂ => le_iInf fun hy₂ => ?_
    calc H₁.tauWeighted r (fun v => w₂ (f v))
        ≤ ((∑ v ∈ H₁.ground, w₂ (f v) * y₂ (f v) : ℕ) : ENat) :=
          iInf₂_le (fun v => y₂ (f v)) (hcov_pull y₂ hy₂)
      _ = ((∑ u ∈ H₂.ground, w₂ u * y₂ u : ℕ) : ENat) := by rw [hsum_eq]

lemma isIso_isRIdeal_iff {H₁ : Clutter α} {H₂ : Clutter β} (hiso : IsIso H₁ H₂) (r : ℕ) :
    H₁.IsRIdeal r ↔ H₂.IsRIdeal r := by
  classical
  rcases hiso with ⟨f, hbij, hedges⟩
  constructor
  · intro h1 w₂
    rw [isIso_tauWeighted hbij hedges r w₂, isIso_tauWeighted hbij hedges 1 w₂]
    exact h1 (fun v => w₂ (f v))
  · intro h2 w₁
    let w₂ : β → ℕ := fun u =>
      if hu : u ∈ H₂.ground then w₁ (Classical.choose (hbij.surjOn hu)) else 0
    have hw₂_f : ∀ v ∈ H₁.ground, w₂ (f v) = w₁ v := by
      intro v hv
      have hfv : f v ∈ H₂.ground := hbij.mapsTo hv
      simp only [w₂, hfv, ↓reduceDIte]
      have hspec := Classical.choose_spec (hbij.surjOn hfv)
      have heq : Classical.choose (hbij.surjOn hfv) = v := hbij.injOn hspec.1 hv hspec.2
      rw [heq]
    have htau_congr : ∀ k : ℕ, H₁.tauWeighted k w₁ = H₁.tauWeighted k (fun v => w₂ (f v)) := by
      intro k
      unfold tauWeighted
      congr 1; funext y; congr 1; funext _
      congr 1
      exact Finset.sum_congr rfl fun v hv => by dsimp only; rw [hw₂_f v hv]
    rw [htau_congr r, htau_congr 1, ← isIso_tauWeighted hbij hedges r w₂,
      ← isIso_tauWeighted hbij hedges 1 w₂]
    exact h2 w₂

/-! ### Covering Polyhedron, Packing Tightness, and Blocker Witness Extraction -/

lemma sum_blocker_ge_one_of_isCover {N : Clutter α} {z : α → ℝ}
    (hz : z ∈ N.blocker.coveringPolyhedron) {B : Finset α} (hB : N.IsCover B) :
    (1 : ℝ) ≤ ∑ v ∈ B, z v := by
  rcases exists_minCover_subset hB with ⟨B', hB'sub, hB'min⟩
  have hB'edge : B' ∈ N.blocker.edges := by
    simp [blocker, minCovers, hB'min, hB'min.1.1]
  have h1 : (1 : ℝ) ≤ ∑ v ∈ B', z v := hz.2.2 B' hB'edge
  have h2 : ∑ v ∈ B', z v ≤ ∑ v ∈ B, z v := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hB'sub ?_
    intro v hv _
    exact hz.1 v (hB.1 hv)
  linarith

lemma z_dot_ge_of_intCovering {N : Clutter α} {C : Finset α}
    {z : α → ℝ} (hz : z ∈ N.blocker.coveringPolyhedron)
    {k : ℕ} (hk : 1 ≤ k) {y : α → ℕ}
    (hx : (fun v => if v ∈ (N.contract C).ground then (y v : ℝ) / (k : ℝ) else 0) ∈
      (N.contract C).intCoveringPolyhedron) :
    (k : ℝ) ≤ ∑ v ∈ (N.contract C).ground, z v * (y v : ℝ) := by
  rcases hx with ⟨_, t, μ, hμ, hsum1, hdom⟩
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have h1 : (1 : ℝ) ≤ ∑ B ∈ t, μ B * ∑ v ∈ B, z v := by
    calc (1 : ℝ) = ∑ B ∈ t, μ B := hsum1.symm
      _ = ∑ B ∈ t, μ B * 1 := by simp
      _ ≤ ∑ B ∈ t, μ B * ∑ v ∈ B, z v := by
          refine Finset.sum_le_sum fun B hB => ?_
          have hBcov : N.IsCover B := isCover_of_contract (hμ B hB).1.1
          have hBz := sum_blocker_ge_one_of_isCover hz hBcov
          nlinarith [(hμ B hB).2]
  have hswap : ∑ B ∈ t, μ B * ∑ v ∈ B, z v =
      ∑ v ∈ (N.contract C).ground, z v * (∑ B ∈ t, if v ∈ B then μ B else 0) := by
    calc ∑ B ∈ t, μ B * ∑ v ∈ B, z v
        = ∑ B ∈ t, ∑ v ∈ (N.contract C).ground, if v ∈ B then μ B * z v else 0 := by
          refine Finset.sum_congr rfl fun B hB => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext v
          simp only [Finset.mem_filter]
          exact ⟨fun hv => ⟨(hμ B hB).1.1.1 hv, hv⟩, fun h => h.2⟩
      _ = ∑ v ∈ (N.contract C).ground, ∑ B ∈ t, if v ∈ B then μ B * z v else 0 :=
          Finset.sum_comm
      _ = ∑ v ∈ (N.contract C).ground, z v * (∑ B ∈ t, if v ∈ B then μ B else 0) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun B _ => ?_
          split_ifs <;> ring
  have h2 : ∑ v ∈ (N.contract C).ground, z v * (∑ B ∈ t, if v ∈ B then μ B else 0) ≤
      ∑ v ∈ (N.contract C).ground, z v * ((y v : ℝ) / (k : ℝ)) := by
    refine Finset.sum_le_sum fun v hv => ?_
    have hzv : 0 ≤ z v := hz.1 v (Finset.sdiff_subset hv)
    have hd := hdom v hv
    simp only [hv, ↓reduceIte] at hd
    exact mul_le_mul_of_nonneg_left hd hzv
  have h3 : ∑ v ∈ (N.contract C).ground, z v * ((y v : ℝ) / (k : ℝ)) =
      (∑ v ∈ (N.contract C).ground, z v * (y v : ℝ)) / (k : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => by ring
  have h4 : (1 : ℝ) ≤ (∑ v ∈ (N.contract C).ground, z v * (y v : ℝ)) / (k : ℝ) := by
    linarith
  have h5 := (le_div_iff₀ hkpos).mp h4
  linarith

/-- Exact saturation of a tight edge `e` (with `∑ v ∈ e, y v = r`) in an `r`-ideal packing:
every supported cover meets `e` in exactly one vertex, and every vertex `v ∈ e` is saturated
with scaled probability `(r : ℝ) * ∑_{B ∋ v} μ B = y v`. -/
lemma packing_tight_edge {H : Clutter α} {r : ℕ} (hr : 1 ≤ r)
    {y : α → ℕ} {t : Finset (Finset α)} {μ : Finset α → ℝ}
    (hμ : ∀ B ∈ t, H.IsMinCover B ∧ 0 < μ B)
    (hsum1 : ∑ B ∈ t, μ B = 1)
    (hdom : ∀ v ∈ H.ground, (∑ B ∈ t, if v ∈ B then μ B else 0) ≤ (y v : ℝ) / (r : ℝ))
    {e : Finset α} (he : e ∈ H.edges) (htight : ∑ v ∈ e, y v = r) :
    (∀ B ∈ t, (B ∩ e).card = 1) ∧
    (∀ v ∈ e, (∑ B ∈ t, if v ∈ B then μ B else 0) = (y v : ℝ) / (r : ℝ)) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hr)
  have hswap : ∑ B ∈ t, μ B * ((B ∩ e).card : ℝ) =
      ∑ v ∈ e, (∑ B ∈ t, if v ∈ B then μ B else 0) := by
    calc ∑ B ∈ t, μ B * ((B ∩ e).card : ℝ)
        = ∑ B ∈ t, ∑ v ∈ e, if v ∈ B then μ B else 0 := by
          refine Finset.sum_congr rfl fun B _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          congr 2
          congr 1
          ext v; simp [Finset.mem_inter, and_comm]
      _ = ∑ v ∈ e, ∑ B ∈ t, if v ∈ B then μ B else 0 := Finset.sum_comm
  have hlo : (1 : ℝ) ≤ ∑ B ∈ t, μ B * ((B ∩ e).card : ℝ) := by
    calc (1 : ℝ) = ∑ B ∈ t, μ B := hsum1.symm
      _ = ∑ B ∈ t, μ B * 1 := by simp
      _ ≤ ∑ B ∈ t, μ B * ((B ∩ e).card : ℝ) := by
          refine Finset.sum_le_sum fun B hB => ?_
          have hne : (B ∩ e).Nonempty := (hμ B hB).1.1.2 e he
          have h1 : (1 : ℝ) ≤ ((B ∩ e).card : ℝ) := by exact_mod_cast Finset.one_le_card.mpr hne
          nlinarith [(hμ B hB).2]
  have hsum_rhs : ∑ v ∈ e, (y v : ℝ) / (r : ℝ) = 1 := by
    rw [← Finset.sum_div]
    have hcast : ∑ v ∈ e, (y v : ℝ) = (r : ℝ) := by exact_mod_cast htight
    rw [hcast, div_self (ne_of_gt hrpos)]
  have hhi : ∑ v ∈ e, (∑ B ∈ t, if v ∈ B then μ B else 0) ≤ 1 := by
    calc ∑ v ∈ e, (∑ B ∈ t, if v ∈ B then μ B else 0)
        ≤ ∑ v ∈ e, (y v : ℝ) / (r : ℝ) :=
          Finset.sum_le_sum fun v hv => hdom v (H.subset_ground e he hv)
      _ = 1 := hsum_rhs
  have hsum1_mul : ∑ B ∈ t, μ B * 1 = 1 := by simpa using hsum1
  have heq1 : ∑ B ∈ t, μ B * ((B ∩ e).card : ℝ) = ∑ B ∈ t, μ B * 1 := by
    linarith [hsum1_mul, hswap, hlo, hhi]
  have heq2 : ∑ v ∈ e, (∑ B ∈ t, if v ∈ B then μ B else 0) =
      ∑ v ∈ e, (y v : ℝ) / (r : ℝ) := by
    linarith [hswap, hlo, hhi, hsum_rhs]
  constructor
  · intro B hB
    have hterm : μ B * ((B ∩ e).card : ℝ) = μ B * 1 := by
      have hdiff : ∑ B' ∈ t, (μ B' * ((B' ∩ e).card : ℝ) - μ B' * 1) = 0 := by
        rw [Finset.sum_sub_distrib, heq1, sub_self]
      have hnn : ∀ B' ∈ t, 0 ≤ μ B' * ((B' ∩ e).card : ℝ) - μ B' * 1 := by
        intro B' hB'
        have h1 : (1 : ℝ) ≤ ((B' ∩ e).card : ℝ) := by
          exact_mod_cast Finset.one_le_card.mpr ((hμ B' hB').1.1.2 e he)
        nlinarith [(hμ B' hB').2]
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff B hB
      linarith
    have hcard_eq : ((B ∩ e).card : ℝ) = 1 := mul_left_cancel₀ (ne_of_gt (hμ B hB).2) hterm
    exact_mod_cast hcard_eq
  · intro v hv
    have hdiff : ∑ v' ∈ e, ((y v' : ℝ) / (r : ℝ) - ∑ B ∈ t, if v' ∈ B then μ B else 0) = 0 := by
      rw [Finset.sum_sub_distrib, heq2, sub_self]
    have hnn : ∀ v' ∈ e, 0 ≤ (y v' : ℝ) / (r : ℝ) - ∑ B ∈ t, if v' ∈ B then μ B else 0 := by
      intro v' hv'
      linarith [hdom v' (H.subset_ground e he hv')]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff v hv
    linarith

/-- Any `z ∈ N.blocker.coveringPolyhedron` with `∃ y, N.IsRCover r y ∧ z · y < r` admits a
minimizing `r`-cover `yStar` (obtained by clamping values to `≤ r` on the finite ground set). -/
lemma exists_min_rCover {N : Clutter α} {r : ℕ} {z : α → ℝ}
    (hz : z ∈ N.blocker.coveringPolyhedron)
    (hgap : ∃ y : α → ℕ, N.IsRCover r y ∧ (∑ v ∈ N.ground, z v * (y v : ℝ)) < (r : ℝ)) :
    ∃ yStar : α → ℕ, N.IsRCover r yStar ∧
      ∀ y : α → ℕ, N.IsRCover r y →
        (∑ v ∈ N.ground, z v * (yStar v : ℝ)) ≤ (∑ v ∈ N.ground, z v * (y v : ℝ)) := by
  classical
  let toFun : (N.ground → Fin (r + 1)) → (α → ℕ) :=
    fun f v => if hv : v ∈ N.ground then (f ⟨v, hv⟩).val else 0
  let valid : Finset (N.ground → Fin (r + 1)) :=
    Finset.univ.filter (fun f => N.IsRCover r (toFun f))
  have clamp : ∀ y : α → ℕ, N.IsRCover r y →
      ∃ f ∈ valid, (∑ v ∈ N.ground, z v * (toFun f v : ℝ)) ≤
        (∑ v ∈ N.ground, z v * (y v : ℝ)) := by
    intro y hy
    let f : N.ground → Fin (r + 1) :=
      fun ⟨v, _⟩ => ⟨min (y v) r, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    have hcov : N.IsRCover r (toFun f) := by
      intro e he
      by_cases hex : ∃ v ∈ e, r ≤ y v
      · rcases hex with ⟨v, hve, hvy⟩
        have hvG : v ∈ N.ground := N.subset_ground e he hve
        have hfv : toFun f v = r := by simp [toFun, f, hvG, Nat.min_eq_right hvy]
        calc r = toFun f v := hfv.symm
          _ ≤ ∑ u ∈ e, toFun f u := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hve
      · push Not at hex
        have heq : ∑ u ∈ e, toFun f u = ∑ u ∈ e, y u := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have huG : u ∈ N.ground := N.subset_ground e he hu
          simp [toFun, f, huG, Nat.min_eq_left (le_of_lt (hex u hu))]
        rw [heq]
        exact hy e he
    refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov⟩, ?_⟩
    refine Finset.sum_le_sum fun v hv => ?_
    have hzv : 0 ≤ z v := hz.1 v hv
    have hle : (toFun f v : ℝ) ≤ (y v : ℝ) := by
      simp only [toFun, f, hv, ↓reduceDIte]
      exact_mod_cast Nat.min_le_left (y v) r
    exact mul_le_mul_of_nonneg_left hle hzv
  rcases hgap with ⟨y₀, hy₀, _⟩
  rcases clamp y₀ hy₀ with ⟨f₀, hf₀, _⟩
  have hne : valid.Nonempty := ⟨f₀, hf₀⟩
  rcases Finset.exists_min_image valid (fun f => ∑ v ∈ N.ground, z v * (toFun f v : ℝ)) hne with
    ⟨fStar, hfStar, hfMin⟩
  refine ⟨toFun fStar, (Finset.mem_filter.mp hfStar).2, ?_⟩
  intro y hy
  rcases clamp y hy with ⟨f, hf, hle⟩
  exact le_trans (hfMin f hf) hle

end Clutter

end DingClutter
