/-
Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import DingClutter.Defs.Constructions
public import DingClutter.Proofs.Basic
public import DingClutter.Proofs.Polyhedral

/-!
# Section 3 Proofs (Part 1): Weighted Equivalence and Scalar Gap Bound

Unconditional proofs of:
- `example_3_1_H5_unweighted_minimal_proved` (`ex:H5`),
- `theorem_3_2_weighted_equivalence_proved` (`thm:equiv`),
- `theorem_3_5_scalar_gap_bound_proved` (`thm:gap-bound`),
- `corollary_3_6_r3_scalar_consequences_proved` (`cor:r3-scalar`).
-/

@[expose] public section

open scoped BigOperators

namespace DingClutter

namespace Clutter

variable {α : Type*} [DecidableEq α]

/-! ## Helper Lemmas: Elementary Ideal Clutters, Minor-Minimal Extraction, and Gap Rigidity -/

/-- A clutter whose edges are pairwise disjoint is `r`-ideal for every `r ≥ 1`. -/
lemma isRIdeal_of_pairwiseDisjoint_edges (H : Clutter α) (r : ℕ) (hr : 1 ≤ r)
    (hdisj : (H.edges : Set (Finset α)).PairwiseDisjoint id) :
    H.IsRIdeal r := by
  by_cases hempty : ∅ ∈ H.edges
  · exact isRIdeal_of_empty_mem hr hempty
  · rw [isRIdeal_iff_tauRW hempty]
    intro w
    apply le_antisymm
    · have hle := tauWeighted_le_mul_tauWeighted_one H r w
      rw [tauWeighted_eq_cast_tauRW hempty, tauWeighted_eq_cast_tauRW hempty] at hle
      exact_mod_cast hle
    · rcases exists_optimal_isRCover_nat hempty w (r := r) with ⟨y, hy, hcost⟩
      rw [hcost]
      have hne_e : ∀ e ∈ H.edges, e.Nonempty := fun e he =>
        Finset.nonempty_iff_ne_empty.mpr (fun h => hempty (h ▸ he))
      choose pick hpick_mem hpick_min using fun (e : Finset α) (he : e ∈ H.edges) =>
        Finset.exists_min_image e w (hne_e e he)
      let B : Finset α := H.edges.attach.image (fun ⟨e, he⟩ => pick e he)
      have hBcov : H.IsCover B := by
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨⟨e, he⟩, _, rfl⟩
          exact H.subset_ground e he (hpick_mem e he)
        · intro e he
          refine ⟨pick e he, Finset.mem_inter.mpr ⟨?_, hpick_mem e he⟩⟩
          exact Finset.mem_image.mpr ⟨⟨e, he⟩, Finset.mem_attach _ _, rfl⟩
      have htauW : H.tauW w ≤ ∑ v ∈ B, w v := tauW_le_of_isCover hBcov
      have hBsum : ∑ v ∈ B, w v ≤ ∑ e ∈ H.edges.attach, w (pick e.1 e.2) := by
        simpa [B] using Finset.sum_image_le_of_nonneg (s := H.edges.attach)
          (g := fun (e : {x // x ∈ H.edges}) => pick e.1 e.2) (f := w)
          (fun _ _ => Nat.zero_le _)
      have hmul : r * ∑ e ∈ H.edges.attach, w (pick e.1 e.2) ≤
          ∑ e ∈ H.edges.attach, ∑ v ∈ e.1, w v * y v := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro ⟨e, he⟩ _
        have h1 : r * w (pick e he) ≤ (∑ v ∈ e, y v) * w (pick e he) :=
          Nat.mul_le_mul_right _ (hy e he)
        rw [Finset.sum_mul] at h1
        refine h1.trans (Finset.sum_le_sum ?_)
        intro v hv
        rw [Nat.mul_comm (y v)]
        exact Nat.mul_le_mul_right (y v) (hpick_min e he v hv)
      have hbi : ∑ e ∈ H.edges.attach, ∑ v ∈ e.1, w v * y v =
          ∑ v ∈ H.edges.biUnion id, w v * y v := by
        rw [Finset.sum_attach H.edges (fun e => ∑ v ∈ e, w v * y v)]
        exact (Finset.sum_biUnion (fun e₁ he₁ e₂ he₂ hne => hdisj he₁ he₂ hne)).symm
      have hsub : H.edges.biUnion id ⊆ H.ground := by
        intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨e, he, hve⟩
        exact H.subset_ground e he hve
      have hle_ground : ∑ v ∈ H.edges.biUnion id, w v * y v ≤ ∑ v ∈ H.ground, w v * y v :=
        Finset.sum_le_sum_of_subset hsub
      calc r * H.tauW w
          ≤ r * ∑ v ∈ B, w v := Nat.mul_le_mul_left r htauW
        _ ≤ r * ∑ e ∈ H.edges.attach, w (pick e.1 e.2) := Nat.mul_le_mul_left r hBsum
        _ ≤ ∑ e ∈ H.edges.attach, ∑ v ∈ e.1, w v * y v := hmul
        _ = ∑ v ∈ H.edges.biUnion id, w v * y v := hbi
        _ ≤ ∑ v ∈ H.ground, w v * y v := hle_ground

/-- Any complete bipartite clutter `K_{A, B}` (`edges = { {a, b} : a ∈ A, b ∈ B }`) with
disjoint nonempty sides `A, B ⊆ H.ground` is `r`-ideal for every `r`. -/
lemma isRIdeal_of_complete_bipartite (H : Clutter α) (r : ℕ)
    (A B : Finset α) (hA : A ⊆ H.ground) (hB : B ⊆ H.ground)
    (hAB : Disjoint A B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hEdges : H.edges = A.biUnion (fun a => B.image (fun b => ({a, b} : Finset α)))) :
    H.IsRIdeal r := by
  have hempty : ∅ ∉ H.edges := by
    rw [hEdges, Finset.mem_biUnion]
    rintro ⟨a, _, hb⟩
    rcases Finset.mem_image.mp hb with ⟨b, _, hEq⟩
    exact Finset.insert_ne_empty a {b} hEq
  rw [isRIdeal_iff_tauRW hempty]
  intro w
  apply le_antisymm
  · have hle := tauWeighted_le_mul_tauWeighted_one H r w
    rw [tauWeighted_eq_cast_tauRW hempty, tauWeighted_eq_cast_tauRW hempty] at hle
    exact_mod_cast hle
  · rcases exists_optimal_isRCover_nat hempty w (r := r) with ⟨y, hy, hcost⟩
    rw [hcost]
    rcases Finset.exists_min_image A y hAne with ⟨a₀, ha₀A, ha₀min⟩
    rcases Finset.exists_min_image B y hBne with ⟨b₀, hb₀B, hb₀min⟩
    have hab_ne : a₀ ≠ b₀ := fun h => Finset.disjoint_left.mp hAB ha₀A (h ▸ hb₀B)
    have hmem : ({a₀, b₀} : Finset α) ∈ H.edges := by
      rw [hEdges, Finset.mem_biUnion]
      exact ⟨a₀, ha₀A, Finset.mem_image.mpr ⟨b₀, hb₀B, rfl⟩⟩
    have hsum_ab : r ≤ y a₀ + y b₀ := by
      have h := hy {a₀, b₀} hmem
      rwa [Finset.sum_pair hab_ne] at h
    have hAcov : H.IsCover A := by
      refine ⟨hA, fun e he => ?_⟩
      rw [hEdges, Finset.mem_biUnion] at he
      rcases he with ⟨a, ha, hb⟩
      rcases Finset.mem_image.mp hb with ⟨b, _, rfl⟩
      exact ⟨a, Finset.mem_inter.mpr ⟨ha, Finset.mem_insert_self a {b}⟩⟩
    have hBcov : H.IsCover B := by
      refine ⟨hB, fun e he => ?_⟩
      rw [hEdges, Finset.mem_biUnion] at he
      rcases he with ⟨a, _, hb⟩
      rcases Finset.mem_image.mp hb with ⟨b, hbB, rfl⟩
      exact ⟨b, Finset.mem_inter.mpr ⟨hbB, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩⟩
    have htauA : H.tauW w ≤ ∑ v ∈ A, w v := tauW_le_of_isCover hAcov
    have htauB : H.tauW w ≤ ∑ v ∈ B, w v := tauW_le_of_isCover hBcov
    have hA_le : y a₀ * ∑ v ∈ A, w v ≤ ∑ v ∈ A, w v * y v := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv => ?_
      rw [Nat.mul_comm (y a₀)]
      exact Nat.mul_le_mul_left (w v) (ha₀min v hv)
    have hB_le : y b₀ * ∑ v ∈ B, w v ≤ ∑ v ∈ B, w v * y v := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv => ?_
      rw [Nat.mul_comm (y b₀)]
      exact Nat.mul_le_mul_left (w v) (hb₀min v hv)
    have hAB_le : ∑ v ∈ A, w v * y v + ∑ v ∈ B, w v * y v ≤ ∑ v ∈ H.ground, w v * y v := by
      rw [← Finset.sum_union hAB]
      exact Finset.sum_le_sum_of_subset (Finset.union_subset hA hB)
    calc r * H.tauW w
        ≤ (y a₀ + y b₀) * H.tauW w := Nat.mul_le_mul_right _ hsum_ab
      _ = y a₀ * H.tauW w + y b₀ * H.tauW w := Nat.add_mul _ _ _
      _ ≤ y a₀ * ∑ v ∈ A, w v + y b₀ * ∑ v ∈ B, w v :=
          Nat.add_le_add (Nat.mul_le_mul_left _ htauA) (Nat.mul_le_mul_left _ htauB)
      _ ≤ ∑ v ∈ A, w v * y v + ∑ v ∈ B, w v * y v := Nat.add_le_add hA_le hB_le
      _ ≤ ∑ v ∈ H.ground, w v * y v := hAB_le

/-- Every non-`r`-ideal clutter contains a minor-minimal non-`r`-ideal minor. -/
lemma exists_minorMinimalNonRIdeal_minor (H : Clutter α) (r : ℕ) (hnot : ¬ H.IsRIdeal r) :
    ∃ D C : Finset α, D ⊆ H.ground ∧ C ⊆ H.ground ∧ Disjoint D C ∧
      (H.minor D C).IsMinorMinimalNonRIdeal r := by
  induction hn : H.ground.card using Nat.strong_induction_on generalizing H with
  | _ n ih =>
    by_cases hmm : H.IsMinorMinimalNonRIdeal r
    · exact ⟨∅, ∅, Finset.empty_subset _, Finset.empty_subset _, Finset.disjoint_empty_left _,
        by simpa [minor, delete, contract, minimalize_eq_self_of_antichain H.antichain] using hmm⟩
    · unfold IsMinorMinimalNonRIdeal at hmm
      push Not at hmm
      rcases hmm hnot with ⟨D₁, C₁, hD₁, hC₁, hDC₁, hne₁, hnot₁⟩
      have hcard_lt : (H.minor D₁ C₁).ground.card < n := by
        rw [← hn, minor_ground]
        have hsub : H.ground \ (D₁ ∪ C₁) ⊆ H.ground := Finset.sdiff_subset
        rcases hne₁ with ⟨x, hx⟩
        have hxG : x ∈ H.ground := by
          rcases Finset.mem_union.mp hx with h | h
          · exact hD₁ h
          · exact hC₁ h
        have hxNot : x ∉ H.ground \ (D₁ ∪ C₁) := fun hmem => (Finset.mem_sdiff.mp hmem).2 hx
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq =>
          hxNot (hEq.symm ▸ hxG)⟩)
      rcases ih (H.minor D₁ C₁).ground.card hcard_lt (H.minor D₁ C₁) hnot₁ rfl with
        ⟨D₂, C₂, hD₂, hC₂, hDC₂, hmm₂⟩
      rw [minor_ground] at hD₂ hC₂
      have hD₂sub : D₂ ⊆ H.ground := hD₂.trans Finset.sdiff_subset
      have hC₂sub : C₂ ⊆ H.ground := hC₂.trans Finset.sdiff_subset
      have hdisj_D₁C₂ : Disjoint D₁ C₂ := Finset.disjoint_right.mpr fun x hx =>
        fun hxD₁ => (Finset.mem_sdiff.mp (hC₂ hx)).2 (Finset.mem_union_left C₁ hxD₁)
      have hdisj_C₁D₂ : Disjoint C₁ D₂ := Finset.disjoint_right.mpr fun x hx =>
        fun hxC₁ => (Finset.mem_sdiff.mp (hD₂ hx)).2 (Finset.mem_union_right D₁ hxC₁)
      have hdisj_u : Disjoint (D₁ ∪ D₂) (C₁ ∪ C₂) := by
        rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
        exact ⟨⟨hDC₁, hdisj_D₁C₂⟩, ⟨hdisj_C₁D₂.symm, hDC₂⟩⟩
      refine ⟨D₁ ∪ D₂, C₁ ∪ C₂, Finset.union_subset hD₁ hD₂sub,
        Finset.union_subset hC₁ hC₂sub, hdisj_u, ?_⟩
      rwa [← minor_minor H hD₂]

/-- Every clutter with unweighted `τ_r < r τ` contains a minor-minimal `τ_r < r τ` minor. -/
lemma exists_minorMinimalTauRGap_minor (H : Clutter α) (r : ℕ)
    (hgap : H.tauWeighted r (fun _ => 1) < (r : ENat) * H.tauWeighted 1 (fun _ => 1)) :
    ∃ D C : Finset α, D ⊆ H.ground ∧ C ⊆ H.ground ∧ Disjoint D C ∧
      (H.minor D C).IsMinorMinimalTauRGap r := by
  induction hn : H.ground.card using Nat.strong_induction_on generalizing H with
  | _ n ih =>
    by_cases hmm : H.IsMinorMinimalTauRGap r
    · exact ⟨∅, ∅, Finset.empty_subset _, Finset.empty_subset _, Finset.disjoint_empty_left _,
        by simpa [minor, delete, contract, minimalize_eq_self_of_antichain H.antichain] using hmm⟩
    · unfold IsMinorMinimalTauRGap at hmm
      push Not at hmm
      rcases hmm hgap with ⟨D₁, C₁, hD₁, hC₁, hDC₁, hne₁, hneq₁⟩
      have hle₁ := tauWeighted_le_mul_tauWeighted_one (H.minor D₁ C₁) r (fun _ => 1)
      have hgap₁ : (H.minor D₁ C₁).tauWeighted r (fun _ => 1) <
          (r : ENat) * (H.minor D₁ C₁).tauWeighted 1 (fun _ => 1) :=
        lt_of_le_of_ne hle₁ hneq₁
      have hcard_lt : (H.minor D₁ C₁).ground.card < n := by
        rw [← hn, minor_ground]
        have hsub : H.ground \ (D₁ ∪ C₁) ⊆ H.ground := Finset.sdiff_subset
        rcases hne₁ with ⟨x, hx⟩
        have hxG : x ∈ H.ground := by
          rcases Finset.mem_union.mp hx with h | h
          · exact hD₁ h
          · exact hC₁ h
        have hxNot : x ∉ H.ground \ (D₁ ∪ C₁) := fun hmem => (Finset.mem_sdiff.mp hmem).2 hx
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq =>
          hxNot (hEq.symm ▸ hxG)⟩)
      rcases ih (H.minor D₁ C₁).ground.card hcard_lt (H.minor D₁ C₁) hgap₁ rfl with
        ⟨D₂, C₂, hD₂, hC₂, hDC₂, hmm₂⟩
      rw [minor_ground] at hD₂ hC₂
      have hD₂sub : D₂ ⊆ H.ground := hD₂.trans Finset.sdiff_subset
      have hC₂sub : C₂ ⊆ H.ground := hC₂.trans Finset.sdiff_subset
      have hdisj_D₁C₂ : Disjoint D₁ C₂ := Finset.disjoint_right.mpr fun x hx =>
        fun hxD₁ => (Finset.mem_sdiff.mp (hC₂ hx)).2 (Finset.mem_union_left C₁ hxD₁)
      have hdisj_C₁D₂ : Disjoint C₁ D₂ := Finset.disjoint_right.mpr fun x hx =>
        fun hxC₁ => (Finset.mem_sdiff.mp (hD₂ hx)).2 (Finset.mem_union_right D₁ hxC₁)
      have hdisj_u : Disjoint (D₁ ∪ D₂) (C₁ ∪ C₂) := by
        rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
        exact ⟨⟨hDC₁, hdisj_D₁C₂⟩, ⟨hdisj_C₁D₂.symm, hDC₂⟩⟩
      refine ⟨D₁ ∪ D₂, C₁ ∪ C₂, Finset.union_subset hD₁ hD₂sub,
        Finset.union_subset hC₁ hC₂sub, hdisj_u, ?_⟩
      rwa [← minor_minor H hD₂]

/-- If `N` has `τ_r(N) < r τ(N)` and every proper contraction `N / {v}` is `r`-ideal, then
every optimal unweighted `r`-cover of `N` is strictly positive on `N.ground`. -/
lemma optimal_unweighted_rCover_pos {N : Clutter α} {r : ℕ} (hr : 1 ≤ r)
    (_hempty : ∅ ∉ N.edges)
    (hpropC : ∀ v ∈ N.ground, (N.contract {v}).IsRIdeal r)
    (hgap : N.tauR r < r * N.tau)
    {y : α → ℕ} (hy : N.IsRCover r y) (hcost : ∑ v ∈ N.ground, y v = N.tauR r) :
    ∀ v ∈ N.ground, 1 ≤ y v := by
  intro v hv
  by_contra hlt
  have hyv : y v = 0 := by omega
  have hyC : (N.contract {v}).IsRCover r y := by
    intro e' he'
    rcases Finset.mem_image.mp (mem_minimalize.mp he').1 with ⟨e, he, rfl⟩
    have hsum_eq : ∑ u ∈ e \ {v}, y u = ∑ u ∈ e, y u := by
      by_cases hve : v ∈ e
      · have h1 := Finset.add_sum_erase e y hve
        rw [hyv, zero_add] at h1
        simpa [Finset.sdiff_singleton_eq_erase] using h1
      · simp [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hve]
    rw [hsum_eq]
    exact hy e he
  have hemptyC : ∅ ∉ (N.contract {v}).edges := fun h0 =>
    not_isRCover_of_empty_mem hr h0 y hyC
  have htau_le : N.tau ≤ (N.contract {v}).tau := by
    rcases exists_optimal_minSizeCover hemptyC with ⟨B, hB, hBcard⟩
    have hBmin : (N.contract {v}).IsMinCover B :=
      isMinCover_iff_mem_minCovers.mp (Finset.mem_filter.mp hB).1
    have hBN : N.IsCover B := (isCover_contract_iff hBmin.1.1).mp hBmin.1
    rw [hBcard]
    exact tau_le_card_of_isCover hBN
  have hidC : (N.contract {v}).tauR r = r * (N.contract {v}).tau := by
    have h := (isRIdeal_iff_tauRW hemptyC).mp (hpropC v hv) (fun _ => 1)
    simpa [tauR, tau, tauW] using h
  have hle_cost : (N.contract {v}).tauR r ≤ ∑ u ∈ N.ground \ {v}, 1 * y u :=
    tauRW_le_of_isRCover hemptyC hyC
  have hsum_le : ∑ u ∈ N.ground \ {v}, 1 * y u ≤ ∑ u ∈ N.ground, y u := by
    simpa using Finset.sum_le_sum_of_subset (f := y) (Finset.sdiff_subset (s := N.ground) (t := {v}))
  have hmul : r * N.tau ≤ r * (N.contract {v}).tau := Nat.mul_le_mul_left r htau_le
  omega

/-- Under `r ≤ N.minEdgeSize`, proper-contraction `r`-idealness, and `τ_r(N) < r τ(N)`, we
have `τ_r(N) = |V(N)|`. -/
lemma tauR_eq_ground_card_of_gap {N : Clutter α} {r : ℕ} (hr : 1 ≤ r)
    (hmin : r ≤ N.minEdgeSize)
    (hpropC : ∀ v ∈ N.ground, (N.contract {v}).IsRIdeal r)
    (hgap : N.tauR r < r * N.tau) :
    N.tauR r = N.ground.card := by
  have hempty : ∅ ∉ N.edges := minEdgeSize_pos_imp_not_empty_mem (by omega)
  have hle : N.tauR r ≤ N.ground.card := by
    have h1 := tauRW_le_of_isRCover (w := fun _ => 1) hempty (isRCover_ones_of_minEdgeSize hmin)
    simpa [tauR] using h1
  rcases exists_optimal_isRCover_nat hempty (fun _ => 1) (r := r) with ⟨y, hy, hcost⟩
  have hcost' : ∑ v ∈ N.ground, y v = N.tauR r := by simpa [tauR] using hcost.symm
  have hpos := optimal_unweighted_rCover_pos hr hempty hpropC hgap hy hcost'
  have hge : N.ground.card ≤ ∑ v ∈ N.ground, y v := by
    calc N.ground.card = ∑ _v ∈ N.ground, 1 := by simp
      _ ≤ ∑ v ∈ N.ground, y v := Finset.sum_le_sum (fun v hv => hpos v hv)
  omega

/-- Transport a clutter along a function injective on its ground set. -/
def mapInj {β : Type*} [DecidableEq β] (H : Clutter α) (f : α → β)
    (hinj : Set.InjOn f (H.ground : Set α)) : Clutter β where
  ground := H.ground.image f
  edges := H.edges.image (fun e => e.image f)
  subset_ground := by
    intro e' he'
    rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
    exact Finset.image_subset_image (H.subset_ground e he)
  antichain := by
    intro e₁' he₁' e₂' he₂' hsub
    rcases Finset.mem_image.mp he₁' with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_image.mp he₂' with ⟨e₂, he₂, rfl⟩
    have h₁₂ : e₁ ⊆ e₂ := by
      intro x hx
      have hfx : f x ∈ e₂.image f := hsub (Finset.mem_image_of_mem f hx)
      rcases Finset.mem_image.mp hfx with ⟨y, hy, hxy⟩
      have heq := hinj (H.subset_ground e₂ he₂ hy) (H.subset_ground e₁ he₁ hx) hxy
      exact heq ▸ hy
    rw [H.antichain e₁ he₁ e₂ he₂ h₁₂]

lemma isIso_mapInj {β : Type*} [DecidableEq β] (H : Clutter α) (f : α → β)
    (hinj : Set.InjOn f (H.ground : Set α)) :
    IsIso H (H.mapInj f hinj) := by
  refine ⟨f, ?_, rfl⟩
  refine ⟨?_, hinj, ?_⟩
  · intro x hx
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_coe.mp hx))
  · intro y hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨x, hx, rfl⟩
    exact ⟨x, Finset.mem_coe.mpr hx, rfl⟩

/-! ## Section 3.1: Example 3.1 (`ex:H5`) -/

private lemma H5_edges_eq : H5.edges = H5Edges := by
  apply ofMinimal_edges_eq
  · decide
  · decide

private lemma Jk3_tau : (Jk 3).tau = 2 := by
  have hJk3 : (Jk 3).edges = JkEdges 3 := Jk_edges_eq (by omega)
  have hempty : ∅ ∉ (Jk 3).edges := by rw [hJk3]; decide
  have hcov : (Jk 3).IsCover ({0, 1} : Finset ℕ) := by
    unfold IsCover
    rw [hJk3]
    change ({0, 1} : Finset ℕ) ⊆ Finset.range 4 ∧ _
    decide
  have hle : (Jk 3).tau ≤ 2 := tau_le_card_of_isCover hcov
  rcases exists_optimal_minSizeCover hempty with ⟨B, hB, hBcard⟩
  have hBmin : (Jk 3).IsMinCover B :=
    isMinCover_iff_mem_minCovers.mp (Finset.mem_filter.mp hB).1
  have hBmem : B ∈ (Finset.range 4).powerset := Finset.mem_powerset.mpr hBmin.1.1
  have hBcov : ∀ e ∈ JkEdges 3, (B ∩ e).Nonempty := by
    intro e he; exact hBmin.1.2 e (hJk3 ▸ he)
  have hge : 2 ≤ B.card := by
    have hall : ∀ S ∈ (Finset.range 4).powerset,
        (∀ e ∈ JkEdges 3, (S ∩ e).Nonempty) → 2 ≤ S.card := by decide
    exact hall B hBmem hBcov
  omega

private lemma Jk3_tauR_two : (Jk 3).tauR 2 = 4 := by
  have hJk3 : (Jk 3).edges = JkEdges 3 := Jk_edges_eq (by omega)
  have hempty : ∅ ∉ (Jk 3).edges := by rw [hJk3]; decide
  have hle : (Jk 3).tauR 2 ≤ 4 := by
    have h1 := tauRW_le_of_isRCover (H := Jk 3) (r := 2) (w := fun _ => 1)
      hempty (y := fun _ => 1) (by
        intro e he
        rw [hJk3] at he
        have hall : ∀ e ∈ JkEdges 3, 2 ≤ e.card := by decide
        simpa using hall e he)
    simpa [tauR, Jk, ofMinimal] using h1
  rcases exists_optimal_isRCover_nat hempty (fun _ => 1) (r := 2) with ⟨y, hy, hcost⟩
  have h01 : 2 ≤ y 0 + y 1 := by
    have h := hy {0, 1} (by rw [hJk3]; decide)
    simpa [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] using h
  have h02 : 2 ≤ y 0 + y 2 := by
    have h := hy {0, 2} (by rw [hJk3]; decide)
    simpa [Finset.sum_pair (by decide : (0 : ℕ) ≠ 2)] using h
  have h03 : 2 ≤ y 0 + y 3 := by
    have h := hy {0, 3} (by rw [hJk3]; decide)
    simpa [Finset.sum_pair (by decide : (0 : ℕ) ≠ 3)] using h
  have h123 : 2 ≤ y 1 + y 2 + y 3 := by
    have h := hy {1, 2, 3} (by rw [hJk3]; decide)
    have hs : ∑ v ∈ ({1, 2, 3} : Finset ℕ), y v = y 1 + y 2 + y 3 := by
      simp [Finset.sum_insert, add_assoc]
    omega
  have hsum : ∑ v ∈ (Jk 3).ground, 1 * y v = y 0 + y 1 + y 2 + y 3 := by
    change ∑ v ∈ Finset.range 4, 1 * y v = _
    simp [Finset.sum_range_succ, add_assoc]
  rw [hsum] at hcost
  have hle' : (Jk 3).tauRW 2 (fun _ => 1) ≤ 4 := hle
  change (Jk 3).tauRW 2 (fun _ => 1) = 4
  omega

private lemma H5_delete_0_iso_Jk3 : IsIso (H5.delete {0}) (Jk 3) := by
  have hJk3 : (Jk 3).edges = JkEdges 3 := Jk_edges_eq (by omega)
  refine ⟨fun x => x - 1, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      change x ∈ Finset.range 5 \ {0} at hx
      change x - 1 ∈ Finset.range 4
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at hx ⊢
      omega
    · intro x hx y hy hxy
      change x ∈ Finset.range 5 \ {0} at hx
      change y ∈ Finset.range 5 \ {0} at hy
      dsimp only at hxy
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at hx hy
      omega
    · intro y hy
      change y ∈ Finset.range 4 at hy
      refine ⟨y + 1, ?_, by dsimp only; omega⟩
      change y + 1 ∈ Finset.range 5 \ {0}
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at hy ⊢
      omega
  · rw [hJk3]
    change JkEdges 3 = (H5.edges.filter (fun e => Disjoint e {0})).image (fun e => e.image (· - 1))
    rw [H5_edges_eq]
    decide

private lemma H5_delete_1_iso_Jk3 : IsIso (H5.delete {1}) (Jk 3) := by
  have hJk3 : (Jk 3).edges = JkEdges 3 := Jk_edges_eq (by omega)
  let f : ℕ → ℕ := fun x => if x = 0 then 0 else x - 1
  refine ⟨f, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      change x ∈ Finset.range 5 \ {1} at hx
      change f x ∈ Finset.range 4
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton, f] at hx ⊢
      split_ifs <;> omega
    · intro x hx y hy hxy
      change x ∈ Finset.range 5 \ {1} at hx
      change y ∈ Finset.range 5 \ {1} at hy
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton, f] at hx hy hxy
      split_ifs at hxy <;> omega
    · intro y hy
      change y ∈ Finset.range 4 at hy
      by_cases hy0 : y = 0
      · refine ⟨0, ?_, by simp [f, hy0]⟩
        change 0 ∈ Finset.range 5 \ {1}; decide
      · refine ⟨y + 1, ?_, by simp [f]⟩
        change y + 1 ∈ Finset.range 5 \ {1}
        simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at hy ⊢
        omega
  · rw [hJk3]
    change JkEdges 3 = (H5.edges.filter (fun e => Disjoint e {1})).image (fun e => e.image f)
    rw [H5_edges_eq]
    decide

/-- Example 3.1 (`ex:H5`): The 5-vertex clutter `H_5` is minor-minimal with `τ_2 < 2τ`,
neither equals any `J_k` nor satisfies Lehman's core property, and has `J_3` as a proper minor. -/
theorem example_3_1_H5_unweighted_minimal_proved :
    H5.edges = H5Edges ∧
    H5.tau = 3 ∧
    H5.tauR 2 ≤ 5 ∧
    H5.IsMinorMinimalTauRGap 2 ∧
    (∀ k : ℕ, 2 ≤ k → ¬ Clutter.IsIso H5 (Jk k)) ∧
    ¬ H5.HasLehmanCore ∧
    H5.HasProperMinor (Jk 3) := by
  have hE : H5.edges = H5Edges := H5_edges_eq
  have hempty : ∅ ∉ H5.edges := by rw [hE]; decide
  have htau : H5.tau = 3 := by
    have hcov : H5.IsCover ({2, 3, 4} : Finset ℕ) := by
      unfold IsCover
      rw [hE]
      change ({2, 3, 4} : Finset ℕ) ⊆ Finset.range 5 ∧ _
      decide
    have hle : H5.tau ≤ 3 := tau_le_card_of_isCover hcov
    rcases exists_optimal_minSizeCover hempty with ⟨B, hB, hBcard⟩
    have hBmin : H5.IsMinCover B :=
      isMinCover_iff_mem_minCovers.mp (Finset.mem_filter.mp hB).1
    have hBmem : B ∈ (Finset.range 5).powerset := Finset.mem_powerset.mpr hBmin.1.1
    have hBcov : ∀ e ∈ H5Edges, (B ∩ e).Nonempty := fun e he => hBmin.1.2 e (hE ▸ he)
    have hge : 3 ≤ B.card := by
      have hall : ∀ S ∈ (Finset.range 5).powerset,
          (∀ e ∈ H5Edges, (S ∩ e).Nonempty) → 3 ≤ S.card := by decide
      exact hall B hBmem hBcov
    omega
  have htau2 : H5.tauR 2 ≤ 5 := by
    have h1 := tauRW_le_of_isRCover (H := H5) (r := 2) (w := fun _ => 1)
      hempty (y := fun _ => 1) (by
        intro e he
        rw [hE] at he
        have hall : ∀ e ∈ H5Edges, 2 ≤ e.card := by decide
        simpa using hall e he)
    simpa [tauR, H5, ofMinimal] using h1
  have hdel_leaf : ∀ i ∈ ({2, 3, 4} : Finset ℕ), (H5.delete {i}).IsRIdeal 2 := by
    intro i hi
    fin_cases hi
    · apply isRIdeal_of_complete_bipartite _ 2 {0, 1} {3, 4}
      · change ({0, 1} : Finset ℕ) ⊆ Finset.range 5 \ {2}; decide
      · change ({3, 4} : Finset ℕ) ⊆ Finset.range 5 \ {2}; decide
      · decide
      · decide
      · decide
      · change H5.edges.filter (fun e => Disjoint e {2}) = _; rw [hE]; decide
    · apply isRIdeal_of_complete_bipartite _ 2 {0, 1} {2, 4}
      · change ({0, 1} : Finset ℕ) ⊆ Finset.range 5 \ {3}; decide
      · change ({2, 4} : Finset ℕ) ⊆ Finset.range 5 \ {3}; decide
      · decide
      · decide
      · decide
      · change H5.edges.filter (fun e => Disjoint e {3}) = _; rw [hE]; decide
    · apply isRIdeal_of_complete_bipartite _ 2 {0, 1} {2, 3}
      · change ({0, 1} : Finset ℕ) ⊆ Finset.range 5 \ {4}; decide
      · change ({2, 3} : Finset ℕ) ⊆ Finset.range 5 \ {4}; decide
      · decide
      · decide
      · decide
      · change H5.edges.filter (fun e => Disjoint e {4}) = _; rw [hE]; decide
  have hcon_all : ∀ i ∈ Finset.range 5, (H5.contract {i}).IsRIdeal 2 := by
    intro i hi
    fin_cases hi
    · apply isRIdeal_of_pairwiseDisjoint_edges _ 2 (by omega)
      have hEc : (H5.contract {0}).edges = {{2}, {3}, {4}} := by
        change minimalize (H5.edges.image (fun e => e \ {0})) = _; rw [hE]; decide
      rw [hEc]
      intro a ha b hb hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | decide
    · apply isRIdeal_of_pairwiseDisjoint_edges _ 2 (by omega)
      have hEc : (H5.contract {1}).edges = {{2}, {3}, {4}} := by
        change minimalize (H5.edges.image (fun e => e \ {1})) = _; rw [hE]; decide
      rw [hEc]
      intro a ha b hb hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | decide
    · apply isRIdeal_of_pairwiseDisjoint_edges _ 2 (by omega)
      have hEc : (H5.contract {2}).edges = {{0}, {1}, {3, 4}} := by
        change minimalize (H5.edges.image (fun e => e \ {2})) = _; rw [hE]; decide
      rw [hEc]
      intro a ha b hb hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | decide
    · apply isRIdeal_of_pairwiseDisjoint_edges _ 2 (by omega)
      have hEc : (H5.contract {3}).edges = {{0}, {1}, {2, 4}} := by
        change minimalize (H5.edges.image (fun e => e \ {3})) = _; rw [hE]; decide
      rw [hEc]
      intro a ha b hb hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | decide
    · apply isRIdeal_of_pairwiseDisjoint_edges _ 2 (by omega)
      have hEc : (H5.contract {4}).edges = {{0}, {1}, {2, 3}} := by
        change minimalize (H5.edges.image (fun e => e \ {4})) = _; rw [hE]; decide
      rw [hEc]
      intro a ha b hb hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | decide
  have hmm_gap : H5.IsMinorMinimalTauRGap 2 := by
    refine ⟨?_, ?_⟩
    · rw [tauWeighted_eq_cast_tauRW hempty, tauWeighted_eq_cast_tauRW hempty]
      change ((H5.tauR 2 : ℕ) : ENat) < (2 : ENat) * ((H5.tau : ℕ) : ENat)
      exact_mod_cast (by omega : H5.tauR 2 < 2 * H5.tau)
    · intro D C hD hC hDC hne
      by_cases hCne : C.Nonempty
      · rcases hCne with ⟨x, hxC⟩
        have hC_eq : C = {x} ∪ C.erase x := by
          ext y; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
          by_cases hyx : y = x <;> simp [hyx, hxC]
        have hdisj_Dx : Disjoint D {x} :=
          Finset.disjoint_singleton_right.mpr (Finset.disjoint_right.mp hDC hxC)
        have hm_eq : H5.minor D C = (H5.contract {x}).minor D (C.erase x) := by
          conv_lhs => rw [hC_eq]
          rw [minor, ← contract_contract, delete_contract_comm _ hdisj_Dx, minor]
        rw [hm_eq]
        have hid : ((H5.contract {x}).minor D (C.erase x)).IsRIdeal 2 := by
          apply isRIdeal_minor (by omega) (hcon_all x (hC hxC))
          · intro y hy
            exact Finset.mem_sdiff.mpr ⟨hD hy,
              Finset.notMem_singleton.mpr (fun hyx => Finset.disjoint_right.mp hDC hxC (hyx ▸ hy))⟩
          · intro y hy
            exact Finset.mem_sdiff.mpr ⟨hC (Finset.mem_of_mem_erase hy),
              Finset.notMem_singleton.mpr (Finset.ne_of_mem_erase hy)⟩
          · exact Finset.disjoint_of_subset_right (Finset.erase_subset x C) hDC
        exact hid (fun _ => 1)
      · rw [Finset.not_nonempty_iff_eq_empty] at hCne
        subst hCne
        have hDne : D.Nonempty := by simpa using hne
        by_cases hD0 : D = {0}
        · subst hD0
          have hiso : IsIso (H5.minor {0} ∅) (Jk 3) := by
            simpa [minor, contract, minimalize_eq_self_of_antichain (H5.delete {0}).antichain]
              using H5_delete_0_iso_Jk3
          have hJk3 : (Jk 3).edges = JkEdges 3 := Jk_edges_eq (by omega)
          have h0Jk : ∅ ∉ (Jk 3).edges := by rw [hJk3]; decide
          have h0M : ∅ ∉ (H5.minor {0} ∅).edges := by
            intro h0
            rcases hiso with ⟨f, _, hEd⟩
            have : (∅ : Finset ℕ).image f ∈ (Jk 3).edges := hEd ▸ Finset.mem_image_of_mem _ h0
            exact h0Jk (by simpa using this)
          rw [tauWeighted_eq_cast_tauRW h0M, tauWeighted_eq_cast_tauRW h0M]
          change (((H5.minor {0} ∅).tauR 2 : ℕ) : ENat) = (2 : ENat) * (((H5.minor {0} ∅).tau : ℕ) : ENat)
          rw [hiso.tauR_eq 2, hiso.tau_eq, Jk3_tauR_two, Jk3_tau]
          norm_num
        · by_cases hD1 : D = {1}
          · subst hD1
            have hiso : IsIso (H5.minor {1} ∅) (Jk 3) := by
              simpa [minor, contract, minimalize_eq_self_of_antichain (H5.delete {1}).antichain]
                using H5_delete_1_iso_Jk3
            have hJk3 : (Jk 3).edges = JkEdges 3 := Jk_edges_eq (by omega)
            have h0Jk : ∅ ∉ (Jk 3).edges := by rw [hJk3]; decide
            have h0M : ∅ ∉ (H5.minor {1} ∅).edges := by
              intro h0
              rcases hiso with ⟨f, _, hEd⟩
              have : (∅ : Finset ℕ).image f ∈ (Jk 3).edges := hEd ▸ Finset.mem_image_of_mem _ h0
              exact h0Jk (by simpa using this)
            rw [tauWeighted_eq_cast_tauRW h0M, tauWeighted_eq_cast_tauRW h0M]
            change (((H5.minor {1} ∅).tauR 2 : ℕ) : ENat) = (2 : ENat) * (((H5.minor {1} ∅).tau : ℕ) : ENat)
            rw [hiso.tauR_eq 2, hiso.tau_eq, Jk3_tauR_two, Jk3_tau]
            norm_num
          · by_cases hleaf : ∃ x ∈ D, x ∈ ({2, 3, 4} : Finset ℕ)
            · rcases hleaf with ⟨x, hxD, hx234⟩
              have hD_eq : D = {x} ∪ D.erase x := by
                ext y; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
                by_cases hyx : y = x <;> simp [hyx, hxD]
              have hm_eq : H5.minor D ∅ = (H5.delete {x}).minor (D.erase x) ∅ := by
                conv_lhs => rw [hD_eq]
                rw [minor, ← delete_delete, minor]
              rw [hm_eq]
              have hid : ((H5.delete {x}).minor (D.erase x) ∅).IsRIdeal 2 := by
                apply isRIdeal_minor (by omega) (hdel_leaf x hx234)
                · intro y hy
                  exact Finset.mem_sdiff.mpr ⟨hD (Finset.mem_of_mem_erase hy),
                    Finset.notMem_singleton.mpr (Finset.ne_of_mem_erase hy)⟩
                · exact Finset.empty_subset _
                · exact Finset.disjoint_empty_right _
              exact hid (fun _ => 1)
            · have hD01 : D = {0, 1} := by
                have hsub01 : D ⊆ {0, 1} := by
                  intro x hx
                  have hx5 : x ∈ Finset.range 5 := hD hx
                  simp only [Finset.mem_range] at hx5
                  have hnot : x ∉ ({2, 3, 4} : Finset ℕ) := fun h => hleaf ⟨x, hx, h⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hnot ⊢
                  omega
                have h0in : 0 ∈ D := by
                  by_contra h0
                  have hsub1 : D ⊆ {1} := fun x hx => by
                    rcases Finset.mem_insert.mp (hsub01 hx) with rfl | hx1
                    · exact absurd hx h0
                    · exact hx1
                  rcases hDne with ⟨x, hx⟩
                  have hx1 : x = 1 := Finset.mem_singleton.mp (hsub1 hx)
                  apply hD1
                  ext y
                  exact ⟨fun hy => hsub1 hy, fun hy => (Finset.mem_singleton.mp hy) ▸ hx1 ▸ hx⟩
                have h1in : 1 ∈ D := by
                  by_contra h1
                  have hsub0 : D ⊆ {0} := fun x hx => by
                    rcases Finset.mem_insert.mp (hsub01 hx) with rfl | hx1
                    · exact Finset.mem_singleton_self 0
                    · exact absurd (Finset.mem_singleton.mp hx1 ▸ hx) h1
                  rcases hDne with ⟨x, hx⟩
                  have hx0 : x = 0 := Finset.mem_singleton.mp (hsub0 hx)
                  apply hD0
                  ext y
                  exact ⟨fun hy => hsub0 hy, fun hy => (Finset.mem_singleton.mp hy) ▸ hx0 ▸ hx⟩
                ext y
                exact ⟨fun hy => hsub01 hy, fun hy => by
                  rcases Finset.mem_insert.mp hy with rfl | hy1
                  · exact h0in
                  · exact (Finset.mem_singleton.mp hy1) ▸ h1in⟩
              subst hD01
              have hid : (H5.minor {0, 1} ∅).IsRIdeal 2 := by
                apply isRIdeal_of_pairwiseDisjoint_edges _ 2 (by omega)
                have hE01 : (H5.minor {0, 1} ∅).edges = {{2, 3, 4}} := by
                  change minimalize ((H5.edges.filter (fun e => Disjoint e {0, 1})).image (fun e => e \ ∅)) = _
                  rw [hE]; decide
                rw [hE01]
                intro a ha b hb hne
                simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
                exact absurd (ha.trans hb.symm) hne
              exact hid (fun _ => 1)
  refine ⟨hE, htau, htau2, hmm_gap, ?_, ?_, ?_⟩
  · intro k hk hiso
    have hgc := hiso.ground_card
    have hec := hiso.edges_card
    have hH5g : H5.ground.card = 5 := by change (Finset.range 5).card = 5; simp
    have hJkg : (Jk k).ground.card = k + 1 := by change (Finset.range (k + 1)).card = k + 1; simp
    have hk4 : k = 4 := by omega
    subst hk4
    have hH5e : H5.edges.card = 7 := by rw [hE]; decide
    have hJke : (Jk 4).edges.card = 5 := by rw [Jk_edges_eq (by omega)]; decide
    omega
  · intro hleh
    rcases hleh with ⟨_, _, _, _, hminE, _⟩
    have hminSz : H5.minEdgeSize = 2 := by
      apply le_antisymm
      · have h02 : ({0, 2} : Finset ℕ) ∈ H5.edges := by rw [hE]; decide
        exact (minEdgeSize_le h02).trans (by decide)
      · rcases exists_mem_minEdges (by rw [hE]; decide : H5.edges.Nonempty) with ⟨e, he, hec⟩
        have he' : e ∈ H5Edges := hE ▸ (Finset.mem_filter.mp he).1
        have hall : ∀ f ∈ H5Edges, 2 ≤ f.card := by decide
        have := hall e he'
        omega
    have hcard6 : H5.minEdges.card = 6 := by
      unfold minEdges
      rw [hminSz, hE]
      decide
    have hH5g : H5.ground.card = 5 := by change (Finset.range 5).card = 5; simp
    omega
  · refine ⟨{0}, ∅, ?_, Finset.empty_subset _, Finset.disjoint_empty_right _, by decide, ?_⟩
    · change ({0} : Finset ℕ) ⊆ Finset.range 5; decide
    · simpa [minor, contract, minimalize_eq_self_of_antichain (H5.delete {0}).antichain]
        using H5_delete_0_iso_Jk3

/-! ## Section 3.2: Parallel Replication and Theorem 3.2 (`thm:equiv`) -/

/-- Ground set of the parallel replication `K^{[S]}` where each `v ∈ K.ground` is replaced
by the twin set `{(v, i) : i ∈ S v}`. -/
private def parallelRepGround (K : Clutter ℕ) (S : ℕ → Finset ℕ) : Finset (ℕ × ℕ) :=
  K.ground.biUnion (fun v => (S v).image (fun i => (v, i)))

private lemma mem_parallelRepGround {K : Clutter ℕ} {S : ℕ → Finset ℕ} {p : ℕ × ℕ} :
    p ∈ parallelRepGround K S ↔ p.1 ∈ K.ground ∧ p.2 ∈ S p.1 := by
  simp only [parallelRepGround, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨v, hv, i, hi, rfl⟩
    exact ⟨hv, hi⟩
  · rintro ⟨hv, hi⟩
    exact ⟨p.1, hv, p.2, hi, rfl⟩

/-- Parallel replication clutter `K^{[S]}` on `ℕ × ℕ`. -/
private def parallelRepSet (K : Clutter ℕ) (S : ℕ → Finset ℕ) : Clutter (ℕ × ℕ) where
  ground := parallelRepGround K S
  edges := (parallelRepGround K S).powerset.filter (fun E =>
    E.image Prod.fst ∈ K.edges ∧ ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p.2 = q.2)
  subset_ground := fun E hE => Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1
  antichain := by
    intro E₁ hE₁ E₂ hE₂ hsub
    have h1 := (Finset.mem_filter.mp hE₁).2
    have h2 := (Finset.mem_filter.mp hE₂).2
    have himg : E₁.image Prod.fst = E₂.image Prod.fst :=
      K.antichain _ h1.1 _ h2.1 (Finset.image_subset_image hsub)
    apply Finset.Subset.antisymm hsub
    intro q hq
    have hq1 : q.1 ∈ E₁.image Prod.fst := himg ▸ Finset.mem_image_of_mem Prod.fst hq
    rcases Finset.mem_image.mp hq1 with ⟨p, hp, hpq1⟩
    have hpq2 : p.2 = q.2 := h2.2 p (hsub hp) q hq hpq1
    have hpq : p = q := Prod.ext hpq1 hpq2
    exact hpq ▸ hp

private lemma mem_parallelRepSet_edges {K : Clutter ℕ} {S : ℕ → Finset ℕ} {E : Finset (ℕ × ℕ)} :
    E ∈ (parallelRepSet K S).edges ↔
      E ⊆ parallelRepGround K S ∧
      E.image Prod.fst ∈ K.edges ∧
      ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p.2 = q.2 := by
  simp [parallelRepSet, Finset.mem_filter, Finset.mem_powerset]

/-- Exact cover preservation: `τ_r(K^{[S]}) = τ_r^{(w)}(K)` for `w v = (S v).card` whenever
every `S v` (`v ∈ K.ground`) is nonempty and `∅ ∉ K.edges`. -/
private lemma parallelRepSet_tauR_eq (K : Clutter ℕ) (S : ℕ → Finset ℕ) (r : ℕ)
    (hS : ∀ v ∈ K.ground, (S v).Nonempty) (hempty : ∅ ∉ K.edges) :
    ∅ ∉ (parallelRepSet K S).edges ∧
    (parallelRepSet K S).tauR r = K.tauRW r (fun v => (S v).card) := by
  have hemptyP : ∅ ∉ (parallelRepSet K S).edges := by
    intro h0
    have h1 := (mem_parallelRepSet_edges.mp h0).2.1
    exact hempty (by simpa using h1)
  refine ⟨hemptyP, le_antisymm ?_ ?_⟩
  · -- Upper bound: lift an optimal weighted `r`-cover `y` of `K` to `y_tilde (v, i) = y v`
    rcases exists_optimal_isRCover_nat hempty (fun v => (S v).card) (r := r) with ⟨y, hy, hcost⟩
    let yt : ℕ × ℕ → ℕ := fun p => y p.1
    have hyt : (parallelRepSet K S).IsRCover r yt := by
      intro E hE
      rcases mem_parallelRepSet_edges.mp hE with ⟨_, hEe, hinj⟩
      have hsum : ∑ p ∈ E, yt p = ∑ v ∈ E.image Prod.fst, y v := by
        symm
        apply Finset.sum_image
        intro p hp q hq hpq
        exact Prod.ext hpq (hinj p hp q hq hpq)
      rw [hsum]
      exact hy _ hEe
    have hle := tauRW_le_of_isRCover (w := fun _ => 1) hemptyP hyt
    have hsumG : ∑ p ∈ (parallelRepSet K S).ground, 1 * yt p =
        ∑ v ∈ K.ground, (S v).card * y v := by
      change ∑ p ∈ parallelRepGround K S, 1 * y p.1 = _
      unfold parallelRepGround
      rw [Finset.sum_biUnion]
      · apply Finset.sum_congr rfl
        intro v _
        rw [Finset.sum_image (by intro i _ j _ h; exact (Prod.mk.inj h).2)]
        simp
      · intro v₁ _ v₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        rcases Finset.mem_image.mp hp₁ with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨i₂, _, hEq⟩
        exact hne (Prod.mk.inj hEq).1.symm
    rw [hsumG, ← hcost] at hle
    exact hle
  · -- Lower bound: project an optimal unweighted `r`-cover `yt` of `K^{[S]}` by min over twins
    rcases exists_optimal_isRCover_nat hemptyP (fun _ => 1) (r := r) with ⟨yt, hyt, hcost⟩
    choose pick hpick_mem hpick_min using fun (v : ℕ) (hv : v ∈ K.ground) =>
      Finset.exists_min_image (S v) (fun i => yt (v, i)) (hS v hv)
    let y : ℕ → ℕ := fun v => if hv : v ∈ K.ground then yt (v, pick v hv) else 0
    have hy : K.IsRCover r y := by
      intro e he
      let E : Finset (ℕ × ℕ) := e.attach.image (fun ⟨v, hv⟩ => (v, pick v (K.subset_ground e he hv)))
      have hEmem : E ∈ (parallelRepSet K S).edges := by
        rw [mem_parallelRepSet_edges]
        refine ⟨?_, ?_, ?_⟩
        · intro p hp
          rcases Finset.mem_image.mp hp with ⟨⟨v, hv⟩, _, rfl⟩
          exact mem_parallelRepGround.mpr ⟨K.subset_ground e he hv, hpick_mem v (K.subset_ground e he hv)⟩
        · have himg : E.image Prod.fst = e := by
            ext v
            simp only [E, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
            constructor
            · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact hw
            · intro hv; exact ⟨(v, pick v (K.subset_ground e he hv)), ⟨v, hv, rfl⟩, rfl⟩
          rw [himg]; exact he
        · intro p hp q hq hpq
          rcases Finset.mem_image.mp hp with ⟨⟨v, hv⟩, _, rfl⟩
          rcases Finset.mem_image.mp hq with ⟨⟨w, hw⟩, _, rfl⟩
          dsimp only at hpq
          subst hpq
          rfl
      have hsumE : ∑ p ∈ E, yt p = ∑ v ∈ e, y v := by
        have hinj : ∀ a ∈ e.attach, ∀ b ∈ e.attach,
            ((a.1, pick a.1 (K.subset_ground e he a.2)) : ℕ × ℕ) =
            (b.1, pick b.1 (K.subset_ground e he b.2)) → a = b := by
          intro ⟨a, ha⟩ _ ⟨b, hb⟩ _ hEq
          exact Subtype.ext (Prod.mk.inj hEq).1
        rw [Finset.sum_image hinj]
        rw [← Finset.sum_attach e y]
        apply Finset.sum_congr rfl
        intro ⟨v, hv⟩ _
        simp only [y, K.subset_ground e he hv, ↓reduceDIte]
      rw [← hsumE]
      exact hyt E hEmem
    have hle := tauRW_le_of_isRCover (w := fun v => (S v).card) hempty hy
    have hsum_le : ∑ v ∈ K.ground, (S v).card * y v ≤
        ∑ p ∈ (parallelRepSet K S).ground, 1 * yt p := by
      change _ ≤ ∑ p ∈ parallelRepGround K S, 1 * yt p
      unfold parallelRepGround
      rw [Finset.sum_biUnion]
      · apply Finset.sum_le_sum
        intro v hv
        rw [Finset.sum_image (by intro i _ j _ h; exact (Prod.mk.inj h).2)]
        simp only [one_mul, y, hv, ↓reduceDIte]
        calc (S v).card * yt (v, pick v hv)
            = ∑ _i ∈ S v, yt (v, pick v hv) := by simp
          _ ≤ ∑ i ∈ S v, yt (v, i) := Finset.sum_le_sum (fun i hi => hpick_min v hv i hi)
      · intro v₁ _ v₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        rcases Finset.mem_image.mp hp₁ with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨i₂, _, hEq⟩
        exact hne (Prod.mk.inj hEq).1.symm
    exact hle.trans (hsum_le.trans (le_of_eq hcost.symm))

/-- Predicate asserting that `H` equals `K^{[S]}` possibly together with extra isolated vertices. -/
private def IsParallelRepWithIsolated (H : Clutter (ℕ × ℕ)) (K : Clutter ℕ) (S : ℕ → Finset ℕ) : Prop :=
  (∀ v ∈ K.ground, (S v).Nonempty) ∧
  (parallelRepSet K S).ground ⊆ H.ground ∧
  H.edges = (parallelRepSet K S).edges

private lemma isParallelRepWithIsolated_delete_singleton
    {H : Clutter (ℕ × ℕ)} {K : Clutter ℕ} {S : ℕ → Finset ℕ}
    (hrep : IsParallelRepWithIsolated H K S) (p : ℕ × ℕ) :
    ∃ (D : Finset ℕ) (S' : ℕ → Finset ℕ), D ⊆ K.ground ∧
      IsParallelRepWithIsolated (H.delete {p}) (K.delete D) S' := by
  rcases hrep with ⟨hS, hG, hE⟩
  by_cases hpG : p ∈ (parallelRepSet K S).ground
  · rcases mem_parallelRepGround.mp hpG with ⟨hp1, hp2⟩
    by_cases hrem : ((S p.1).erase p.2).Nonempty
    · let S' : ℕ → Finset ℕ := Function.update S p.1 ((S p.1).erase p.2)
      refine ⟨∅, S', Finset.empty_subset _, ?_, ?_, ?_⟩
      · intro v hv
        have hvK : v ∈ K.ground := by simpa [delete] using hv
        by_cases hvp : v = p.1
        · subst hvp; simp [S', hrem]
        · simp [S', hvp, hS v hvK]
      · intro q hq
        rcases mem_parallelRepGround.mp hq with ⟨hq1, hq2⟩
        have hq1K : q.1 ∈ K.ground := by simpa [delete] using hq1
        have hq_ne : q ≠ p := by
          intro hEq
          subst hEq
          simp [S'] at hq2
        have hq2S : q.2 ∈ S q.1 := by
          by_cases hqp : q.1 = p.1
          · rw [hqp] at hq2 ⊢
            simp only [S', Function.update_self] at hq2
            exact Finset.mem_of_mem_erase hq2
          · simpa [S', hqp] using hq2
        exact Finset.mem_sdiff.mpr ⟨hG (mem_parallelRepGround.mpr ⟨hq1K, hq2S⟩),
          Finset.notMem_singleton.mpr hq_ne⟩
      · have hK0 : K.delete ∅ = K := by cases K; simp [delete]
        rw [hK0]
        ext E
        simp only [delete, Finset.mem_filter, hE, mem_parallelRepSet_edges,
          Finset.disjoint_singleton_right]
        constructor
        · rintro ⟨⟨hEsub, hEe, hinj⟩, hpnot⟩
          refine ⟨fun q hq => ?_, hEe, hinj⟩
          rcases mem_parallelRepGround.mp (hEsub hq) with ⟨hq1, hq2⟩
          rw [mem_parallelRepGround]
          refine ⟨hq1, ?_⟩
          by_cases hqp : q.1 = p.1
          · rw [hqp] at hq2 ⊢
            simp only [S', Function.update_self, Finset.mem_erase]
            refine ⟨fun hq2p => hpnot (by
              have : q = p := Prod.ext hqp hq2p
              exact this ▸ hq), hq2⟩
          · simpa [S', hqp] using hq2
        · rintro ⟨hEsub, hEe, hinj⟩
          refine ⟨⟨fun q hq => ?_, hEe, hinj⟩, fun hpE => ?_⟩
          · rcases mem_parallelRepGround.mp (hEsub hq) with ⟨hq1, hq2⟩
            rw [mem_parallelRepGround]
            refine ⟨hq1, ?_⟩
            by_cases hqp : q.1 = p.1
            · rw [hqp] at hq2 ⊢
              simp only [S', Function.update_self] at hq2
              exact Finset.mem_of_mem_erase hq2
            · simpa [S', hqp] using hq2
          · rcases mem_parallelRepGround.mp (hEsub hpE) with ⟨_, hp2'⟩
            simp [S'] at hp2'
    · -- S p.1 = {p.2}, so deleting p deletes p.1 from K
      rw [Finset.not_nonempty_iff_eq_empty] at hrem
      have hSp1 : S p.1 = {p.2} := by
        ext i
        constructor
        · intro hi
          by_contra hne
          have hne' : i ≠ p.2 := Finset.notMem_singleton.mp hne
          have hmem : i ∈ (S p.1).erase p.2 := Finset.mem_erase.mpr ⟨hne', hi⟩
          rw [hrem] at hmem
          exact Finset.notMem_empty i hmem
        · intro hi; rw [Finset.mem_singleton.mp hi]; exact hp2
      refine ⟨{p.1}, S, Finset.singleton_subset_iff.mpr hp1, ?_, ?_, ?_⟩
      · intro v hv
        exact hS v (Finset.mem_sdiff.mp hv).1
      · intro q hq
        rcases mem_parallelRepGround.mp hq with ⟨hq1, hq2⟩
        rcases Finset.mem_sdiff.mp hq1 with ⟨hq1K, hq1ne⟩
        have hq_ne : q ≠ p := fun hEq => hq1ne (Finset.mem_singleton.mpr (hEq ▸ rfl))
        exact Finset.mem_sdiff.mpr ⟨hG (mem_parallelRepGround.mpr ⟨hq1K, hq2⟩),
          Finset.notMem_singleton.mpr hq_ne⟩
      · ext E
        simp only [delete, Finset.mem_filter, hE, mem_parallelRepSet_edges,
          Finset.disjoint_singleton_right]
        constructor
        · rintro ⟨⟨hEsub, hEe, hinj⟩, hpnot⟩
          have hp1not : p.1 ∉ E.image Prod.fst := by
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨q, hqE, hq1⟩
            rcases mem_parallelRepGround.mp (hEsub hqE) with ⟨_, hq2⟩
            rw [hq1, hSp1, Finset.mem_singleton] at hq2
            have : q = p := Prod.ext hq1 hq2
            exact hpnot (this ▸ hqE)
          refine ⟨fun q hq => ?_, ⟨hEe, hp1not⟩, hinj⟩
          rcases mem_parallelRepGround.mp (hEsub hq) with ⟨hq1, hq2⟩
          rw [mem_parallelRepGround]
          refine ⟨Finset.mem_sdiff.mpr ⟨hq1, Finset.notMem_singleton.mpr
            (fun h => hp1not (h ▸ Finset.mem_image_of_mem Prod.fst hq))⟩, hq2⟩
        · rintro ⟨hEsub, ⟨hEe, hp1not⟩, hinj⟩
          refine ⟨⟨fun q hq => ?_, hEe, hinj⟩, fun hpE =>
            hp1not (Finset.mem_image_of_mem Prod.fst hpE)⟩
          rcases mem_parallelRepGround.mp (hEsub hq) with ⟨hq1, hq2⟩
          exact mem_parallelRepGround.mpr ⟨(Finset.mem_sdiff.mp hq1).1, hq2⟩
  · -- p is an isolated vertex outside (parallelRepSet K S).ground
    refine ⟨∅, S, Finset.empty_subset _, ?_, ?_, ?_⟩
    · intro v hv; exact hS v (by simpa [delete] using hv)
    · intro q hq
      have hqG : q ∈ (parallelRepSet K S).ground := by
        rcases mem_parallelRepGround.mp hq with ⟨hq1, hq2⟩
        exact mem_parallelRepGround.mpr ⟨by simpa [delete] using hq1, hq2⟩
      exact Finset.mem_sdiff.mpr ⟨hG hqG, Finset.notMem_singleton.mpr (fun h => hpG (h ▸ hqG))⟩
    · have hK0 : K.delete ∅ = K := by cases K; simp [delete]
      rw [hK0]
      ext E
      simp only [delete, Finset.mem_filter, hE, Finset.disjoint_singleton_right]
      constructor
      · exact fun h => h.1
      · intro hEm
        refine ⟨hEm, fun hpE => hpG ((parallelRepSet K S).subset_ground E hEm hpE)⟩

private lemma isParallelRepWithIsolated_contract_singleton
    {H : Clutter (ℕ × ℕ)} {K : Clutter ℕ} {S : ℕ → Finset ℕ}
    (hrep : IsParallelRepWithIsolated H K S) (p : ℕ × ℕ) :
    ∃ C : Finset ℕ, C ⊆ K.ground ∧
      IsParallelRepWithIsolated (H.contract {p}) (K.contract C) S := by
  rcases hrep with ⟨hS, hG, hE⟩
  by_cases hpG : p ∈ (parallelRepSet K S).ground
  · rcases mem_parallelRepGround.mp hpG with ⟨hp1, hp2⟩
    refine ⟨{p.1}, Finset.singleton_subset_iff.mpr hp1, ?_, ?_, ?_⟩
    · intro v hv; exact hS v (Finset.mem_sdiff.mp hv).1
    · intro q hq
      rcases mem_parallelRepGround.mp hq with ⟨hq1, hq2⟩
      rcases Finset.mem_sdiff.mp hq1 with ⟨hq1K, hq1ne⟩
      have hq_ne : q ≠ p := fun hEq => hq1ne (Finset.mem_singleton.mpr (hEq ▸ rfl))
      exact Finset.mem_sdiff.mpr ⟨hG (mem_parallelRepGround.mpr ⟨hq1K, hq2⟩),
        Finset.notMem_singleton.mpr hq_ne⟩
    · -- Key equality: (H.contract {p}).edges = (parallelRepSet (K.contract {p.1}) S).edges
      have h_right_sub : ∀ F ∈ (parallelRepSet (K.contract {p.1}) S).edges,
          F ∈ (H.contract {p}).edges := by
        intro F hF
        rcases mem_parallelRepSet_edges.mp hF with ⟨hFsub, hFe, hFinj⟩
        have hF_no_p1 : ∀ q ∈ F, q.1 ≠ p.1 := fun q hq =>
          Finset.notMem_singleton.mp (Finset.mem_sdiff.mp (mem_parallelRepGround.mp (hFsub hq)).1).2
        have hp_notF : p ∉ F := fun hpF => hF_no_p1 p hpF rfl
        rcases Finset.mem_image.mp (mem_minimalize.mp hFe).1 with ⟨e, heK, he_eq⟩
        have hF_in_img : F ∈ H.edges.image (fun E => E \ {p}) := by
          rw [Finset.mem_image]
          by_cases hp1e : p.1 ∈ e
          · refine ⟨insert p F, ?_, ?_⟩
            · rw [hE, mem_parallelRepSet_edges]
              refine ⟨?_, ?_, ?_⟩
              · intro q hq
                rcases Finset.mem_insert.mp hq with rfl | hqF
                · exact hpG
                · rcases mem_parallelRepGround.mp (hFsub hqF) with ⟨hq1, hq2⟩
                  exact mem_parallelRepGround.mpr ⟨(Finset.mem_sdiff.mp hq1).1, hq2⟩
              · rw [Finset.image_insert, ← he_eq]
                have hre : insert p.1 (e \ {p.1}) = e := by
                  ext v
                  simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
                  by_cases hv : v = p.1 <;> simp [hv, hp1e]
                rw [hre]; exact heK
              · intro q₁ hq₁ q₂ hq₂ h12
                rcases Finset.mem_insert.mp hq₁ with rfl | hq₁F <;>
                rcases Finset.mem_insert.mp hq₂ with rfl | hq₂F
                · rfl
                · exact absurd h12.symm (hF_no_p1 q₂ hq₂F)
                · exact absurd h12 (hF_no_p1 q₁ hq₁F)
                · exact hFinj q₁ hq₁F q₂ hq₂F h12
            · ext q
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              by_cases hqp : q = p
              · subst hqp; simp [hp_notF]
              · simp [hqp]
          · refine ⟨F, ?_, ?_⟩
            · rw [hE, mem_parallelRepSet_edges]
              refine ⟨?_, ?_, hFinj⟩
              · intro q hq
                rcases mem_parallelRepGround.mp (hFsub hq) with ⟨hq1, hq2⟩
                exact mem_parallelRepGround.mpr ⟨(Finset.mem_sdiff.mp hq1).1, hq2⟩
              · have he_eq' : e \ {p.1} = e := by
                  simp [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hp1e]
                rw [← he_eq, he_eq']; exact heK
            · simp [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hp_notF]
        refine mem_minimalize.mpr ⟨hF_in_img, ?_⟩
        intro F' hF' hF'sub
        rcases Finset.mem_image.mp hF' with ⟨E', hE', rfl⟩
        rw [hE] at hE'
        have hE'e : E'.image Prod.fst ∈ K.edges := (mem_parallelRepSet_edges.mp hE').2.1
        have himg_eq : (E' \ {p}).image Prod.fst = E'.image Prod.fst \ {p.1} := by
          ext v
          simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · rintro ⟨q, ⟨hqE', hqnep⟩, rfl⟩
            exact ⟨⟨q, hqE', rfl⟩, hF_no_p1 q (hF'sub (Finset.mem_sdiff.mpr ⟨hqE', Finset.notMem_singleton.mpr hqnep⟩))⟩
          · rintro ⟨⟨q, hqE', rfl⟩, hq1ne⟩
            exact ⟨q, ⟨hqE', fun hEq => hq1ne (hEq ▸ rfl)⟩, rfl⟩
        have hsub_img : (E'.image Prod.fst \ {p.1}) ⊆ F.image Prod.fst := by
          rw [← himg_eq]
          exact Finset.image_subset_image hF'sub
        have hEq_img : E'.image Prod.fst \ {p.1} = F.image Prod.fst :=
          (mem_minimalize.mp hFe).2 _ (Finset.mem_image_of_mem _ hE'e) hsub_img
        rw [← himg_eq] at hEq_img
        apply Finset.Subset.antisymm hF'sub
        intro q hqF
        have hq1 : q.1 ∈ (E' \ {p}).image Prod.fst := hEq_img.symm ▸ Finset.mem_image_of_mem Prod.fst hqF
        rcases Finset.mem_image.mp hq1 with ⟨q', hq'F', hqq'1⟩
        have hqq'2 : q'.2 = q.2 := hFinj q' (hF'sub hq'F') q hqF hqq'1
        exact (Prod.ext hqq'1 hqq'2) ▸ hq'F'
      ext F
      constructor
      · intro hF
        rcases mem_minimalize.mp hF with ⟨hFimg, hFmin⟩
        rcases Finset.mem_image.mp hFimg with ⟨E, hE_mem, rfl⟩
        rw [hE] at hE_mem
        rcases mem_parallelRepSet_edges.mp hE_mem with ⟨hEsub, hEe, hEinj⟩
        have hno_p1 : ∀ q ∈ E \ {p}, q.1 ≠ p.1 := by
          intro q hq hq1
          rcases Finset.mem_sdiff.mp hq with ⟨hqE, hqnep⟩
          have hqnep' : q ≠ p := Finset.notMem_singleton.mp hqnep
          let E' : Finset (ℕ × ℕ) := insert p (E.erase q)
          have hE'mem : E' ∈ H.edges := by
            rw [hE, mem_parallelRepSet_edges]
            refine ⟨?_, ?_, ?_⟩
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxE
              · exact hpG
              · exact hEsub (Finset.mem_of_mem_erase hxE)
            · have himg : E'.image Prod.fst = E.image Prod.fst := by
                ext v
                simp only [E', Finset.image_insert, Finset.mem_insert, Finset.mem_image,
                  Finset.mem_erase]
                constructor
                · rintro (rfl | ⟨x, ⟨_, hxE⟩, rfl⟩)
                  · exact ⟨q, hqE, hq1⟩
                  · exact ⟨x, hxE, rfl⟩
                · rintro ⟨x, hxE, rfl⟩
                  by_cases hxq : x = q
                  · left; exact hxq ▸ hq1
                  · right; exact ⟨x, ⟨hxq, hxE⟩, rfl⟩
              rw [himg]; exact hEe
            · intro x hx y hy hxy
              rcases Finset.mem_insert.mp hx with rfl | hxE <;>
              rcases Finset.mem_insert.mp hy with rfl | hyE
              · rfl
              · rcases Finset.mem_erase.mp hyE with ⟨hyq, hyE'⟩
                exact absurd (Prod.ext (hxy.symm.trans hq1.symm)
                  (hEinj y hyE' q hqE (hxy.symm.trans hq1.symm))) hyq
              · rcases Finset.mem_erase.mp hxE with ⟨hxq, hxE'⟩
                exact absurd (Prod.ext (hxy.trans hq1.symm)
                  (hEinj x hxE' q hqE (hxy.trans hq1.symm))) hxq
              · exact hEinj x (Finset.mem_of_mem_erase hxE) y (Finset.mem_of_mem_erase hyE) hxy
          have hp_not_erase : p ∉ E.erase q := by
            intro hpE
            have hqp2 : p.2 = q.2 := hEinj p (Finset.mem_of_mem_erase hpE) q hqE hq1.symm
            exact hqnep' (Prod.ext hq1 hqp2.symm)
          have hE'diff : E' \ {p} = E.erase q := by
            ext x
            simp only [E', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_erase]
            by_cases hxp : x = p
            · subst hxp
              have hnot : ¬ (x ≠ q ∧ x ∈ E) := fun h => hp_not_erase (Finset.mem_erase.mpr h)
              simp [hnot]
            · simp [hxp]
          have hsub_er : E' \ {p} ⊆ E \ {p} := by
            rw [hE'diff]
            intro x hx
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hx,
              Finset.notMem_singleton.mpr (fun h => hp_not_erase (h ▸ hx))⟩
          have hEq := hFmin (E' \ {p}) (Finset.mem_image_of_mem _ hE'mem) hsub_er
          rw [hE'diff] at hEq
          have hq_in : q ∈ E.erase q := hEq.symm ▸ hq
          exact (Finset.mem_erase.mp hq_in).1 rfl
        have hFsub : E \ {p} ⊆ parallelRepGround (K.contract {p.1}) S := by
          intro q hq
          rcases mem_parallelRepGround.mp (hEsub (Finset.mem_sdiff.mp hq).1) with ⟨hq1, hq2⟩
          exact mem_parallelRepGround.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hq1, Finset.notMem_singleton.mpr (hno_p1 q hq)⟩, hq2⟩
        have hFinj : ∀ a ∈ E \ {p}, ∀ b ∈ E \ {p}, a.1 = b.1 → a.2 = b.2 :=
          fun a ha b hb => hEinj a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1
        have himg_eq : (E \ {p}).image Prod.fst = E.image Prod.fst \ {p.1} := by
          ext v
          simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · rintro ⟨q, ⟨hqE, hqnep⟩, rfl⟩
            exact ⟨⟨q, hqE, rfl⟩,
              hno_p1 q (Finset.mem_sdiff.mpr ⟨hqE, Finset.notMem_singleton.mpr hqnep⟩)⟩
          · rintro ⟨⟨q, hqE, rfl⟩, hq1ne⟩
            exact ⟨q, ⟨hqE, fun hEq => hq1ne (hEq ▸ rfl)⟩, rfl⟩
        rcases exists_mem_minimalize_subset
          (Finset.mem_image_of_mem (fun e => e \ {p.1}) hEe) with ⟨f₀, hf₀, hf₀sub⟩
        rw [← himg_eq] at hf₀sub
        let F₀ : Finset (ℕ × ℕ) := (E \ {p}).filter (fun q => q.1 ∈ f₀)
        have hF₀img : F₀.image Prod.fst = f₀ := by
          ext v
          simp only [F₀, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨q, ⟨_, hqv⟩, rfl⟩; exact hqv
          · intro hv
            rcases Finset.mem_image.mp (hf₀sub hv) with ⟨q, hq, rfl⟩
            exact ⟨q, ⟨hq, hv⟩, rfl⟩
        have hF₀mem : F₀ ∈ (parallelRepSet (K.contract {p.1}) S).edges := by
          rw [mem_parallelRepSet_edges]
          refine ⟨(Finset.filter_subset _ _).trans hFsub, hF₀img ▸ hf₀,
            fun a ha b hb => hFinj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1⟩
        have hF₀inC := h_right_sub F₀ hF₀mem
        have hF₀eq : F₀ = E \ {p} :=
          hFmin F₀ (mem_minimalize.mp hF₀inC).1 (Finset.filter_subset _ _)
        rw [mem_parallelRepSet_edges]
        refine ⟨hFsub, ?_, hFinj⟩
        rw [← hF₀eq, hF₀img]
        exact hf₀
      · exact h_right_sub F
  · -- p is an isolated vertex outside (parallelRepSet K S).ground
    refine ⟨∅, Finset.empty_subset _, ?_, ?_, ?_⟩
    · intro v hv; exact hS v (by simpa [contract] using hv)
    · intro q hq
      have hqG : q ∈ (parallelRepSet K S).ground := by
        rcases mem_parallelRepGround.mp hq with ⟨hq1, hq2⟩
        exact mem_parallelRepGround.mpr ⟨by simpa [contract] using hq1, hq2⟩
      exact Finset.mem_sdiff.mpr ⟨hG hqG, Finset.notMem_singleton.mpr (fun h => hpG (h ▸ hqG))⟩
    · have hK0 : K.contract ∅ = K := by
        cases K with | mk g e sg ac =>
          simp [contract, minimalize_eq_self_of_antichain ac]
      rw [hK0]
      change minimalize (H.edges.image (fun E => E \ {p})) = (parallelRepSet K S).edges
      have himg : H.edges.image (fun E => E \ {p}) = (parallelRepSet K S).edges := by
        rw [hE]
        ext E
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨E', hE', rfl⟩
          have hp_not : p ∉ E' := fun hpE => hpG ((parallelRepSet K S).subset_ground E' hE' hpE)
          simpa [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hp_not] using hE'
        · intro hEm
          have hp_not : p ∉ E := fun hpE => hpG ((parallelRepSet K S).subset_ground E hEm hpE)
          exact ⟨E, hEm, by simp [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hp_not]⟩
      rw [himg, minimalize_eq_self_of_antichain (parallelRepSet K S).antichain]

/-- Every minor of `K^{[S]}` is a parallel replication of a minor of `K` (up to isolated vertices). -/
private lemma parallelRepSet_minor_structure (K : Clutter ℕ) (S : ℕ → Finset ℕ)
    (hS : ∀ v ∈ K.ground, (S v).Nonempty)
    (D C : Finset (ℕ × ℕ)) (hD : D ⊆ (parallelRepSet K S).ground)
    (hC : C ⊆ (parallelRepSet K S).ground) (hDC : Disjoint D C) :
    ∃ (DK CK : Finset ℕ) (S' : ℕ → Finset ℕ),
      DK ⊆ K.ground ∧ CK ⊆ K.ground ∧ Disjoint DK CK ∧
      IsParallelRepWithIsolated ((parallelRepSet K S).minor D C) (K.minor DK CK) S' := by
  -- Induct on `D.card + C.card` for any `H` satisfying `IsParallelRepWithIsolated H K S`.
  suffices ∀ (m : ℕ) (H : Clutter (ℕ × ℕ)) (K : Clutter ℕ) (S : ℕ → Finset ℕ)
      (D C : Finset (ℕ × ℕ)), D.card + C.card = m →
      IsParallelRepWithIsolated H K S →
      D ⊆ H.ground → C ⊆ H.ground → Disjoint D C →
      ∃ (DK CK : Finset ℕ) (S' : ℕ → Finset ℕ),
        DK ⊆ K.ground ∧ CK ⊆ K.ground ∧ Disjoint DK CK ∧
        IsParallelRepWithIsolated (H.minor D C) (K.minor DK CK) S' by
    exact this (D.card + C.card) (parallelRepSet K S) K S D C rfl ⟨hS, Finset.Subset.refl _, rfl⟩
      hD hC hDC
  intro m
  induction m with
  | zero =>
    intro H K S D C hm hrep _ _ _
    have hD0 : D = ∅ := Finset.card_eq_zero.mp (by omega)
    have hC0 : C = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hD0; subst hC0
    have hH0 : H.minor ∅ ∅ = H := by
      cases H with | mk g e sg ac => simp [minor, delete, contract, minimalize_eq_self_of_antichain ac]
    have hK0 : K.minor ∅ ∅ = K := by
      cases K with | mk g e sg ac => simp [minor, delete, contract, minimalize_eq_self_of_antichain ac]
    rw [hH0]
    exact ⟨∅, ∅, S, Finset.empty_subset _, Finset.empty_subset _, Finset.disjoint_empty_left _,
      by rwa [hK0]⟩
  | succ m ih =>
    intro H K S D C hm hrep hD hC hDC
    by_cases hDne : D.Nonempty
    · rcases hDne with ⟨p, hpD⟩
      have hDeq : D = {p} ∪ D.erase p := by
        ext q; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
        by_cases hqp : q = p <;> simp [hqp, hpD]
      have hm_eq : H.minor D C = (H.delete {p}).minor (D.erase p) C := by
        conv_lhs => rw [hDeq]
        rw [minor, ← delete_delete, minor]
      rcases isParallelRepWithIsolated_delete_singleton hrep p with ⟨D₁, S₁, hD₁, hrep₁⟩
      have hcard : (D.erase p).card + C.card = m := by
        have h1 := Finset.card_erase_of_mem hpD
        have h2 : 1 ≤ D.card := Finset.card_pos.mpr ⟨p, hpD⟩
        omega
      have hD' : D.erase p ⊆ (H.delete {p}).ground := fun q hq =>
        Finset.mem_sdiff.mpr ⟨hD (Finset.mem_of_mem_erase hq),
          Finset.notMem_singleton.mpr (Finset.ne_of_mem_erase hq)⟩
      have hC' : C ⊆ (H.delete {p}).ground := fun q hq =>
        Finset.mem_sdiff.mpr ⟨hC hq,
          Finset.notMem_singleton.mpr (fun h => Finset.disjoint_left.mp hDC hpD (h ▸ hq))⟩
      have hDC' : Disjoint (D.erase p) C :=
        Finset.disjoint_of_subset_left (Finset.erase_subset p D) hDC
      rcases ih (H.delete {p}) (K.delete D₁) S₁ (D.erase p) C hcard hrep₁ hD' hC' hDC' with
        ⟨D₂, C₂, S₂, hD₂, hC₂, hDC₂, hrep₂⟩
      have hD₂K : D₂ ⊆ K.ground := hD₂.trans Finset.sdiff_subset
      have hC₂K : C₂ ⊆ K.ground := hC₂.trans Finset.sdiff_subset
      have hdisj_D₁C₂ : Disjoint D₁ C₂ := Finset.disjoint_right.mpr fun x hx =>
        (Finset.mem_sdiff.mp (hC₂ hx)).2
      have hdisj_u : Disjoint (D₁ ∪ D₂) C₂ :=
        Finset.disjoint_union_left.mpr ⟨hdisj_D₁C₂, hDC₂⟩
      refine ⟨D₁ ∪ D₂, C₂, S₂, Finset.union_subset hD₁ hD₂K, hC₂K, hdisj_u, ?_⟩
      rw [hm_eq]
      simpa [minor, delete_delete] using hrep₂
    · rw [Finset.not_nonempty_iff_eq_empty] at hDne
      subst hDne
      have hCne : C.Nonempty := Finset.card_pos.mp (by simp at hm; omega)
      rcases hCne with ⟨p, hpC⟩
      have hCeq : C = {p} ∪ C.erase p := by
        ext q; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
        by_cases hqp : q = p <;> simp [hqp, hpC]
      have hm_eq : H.minor ∅ C = (H.contract {p}).minor ∅ (C.erase p) := by
        conv_lhs => rw [hCeq]
        rw [minor, ← contract_contract, delete_contract_comm _ (Finset.disjoint_empty_left _), minor]
      rcases isParallelRepWithIsolated_contract_singleton hrep p with ⟨C₁, hC₁, hrep₁⟩
      have hcard : (∅ : Finset (ℕ × ℕ)).card + (C.erase p).card = m := by
        have := Finset.card_erase_of_mem hpC; simp at hm ⊢; omega
      have hC' : C.erase p ⊆ (H.contract {p}).ground := fun q hq =>
        Finset.mem_sdiff.mpr ⟨hC (Finset.mem_of_mem_erase hq),
          Finset.notMem_singleton.mpr (Finset.ne_of_mem_erase hq)⟩
      rcases ih (H.contract {p}) (K.contract C₁) S ∅ (C.erase p) hcard hrep₁
          (Finset.empty_subset _) hC' (Finset.disjoint_empty_left _) with
        ⟨D₂, C₂, S₂, hD₂, hC₂, hDC₂, hrep₂⟩
      have hD₂K : D₂ ⊆ K.ground := hD₂.trans Finset.sdiff_subset
      have hC₂K : C₂ ⊆ K.ground := hC₂.trans Finset.sdiff_subset
      have hdisj_C₁D₂ : Disjoint C₁ D₂ := Finset.disjoint_right.mpr fun x hx =>
        (Finset.mem_sdiff.mp (hD₂ hx)).2
      have hdisj_u : Disjoint D₂ (C₁ ∪ C₂) :=
        Finset.disjoint_union_right.mpr ⟨hdisj_C₁D₂.symm, hDC₂⟩
      refine ⟨D₂, C₁ ∪ C₂, S₂, hD₂K, Finset.union_subset hC₁ hC₂K, hdisj_u, ?_⟩
      rw [hm_eq]
      have hKm : (K.contract C₁).minor D₂ C₂ = K.minor D₂ (C₁ ∪ C₂) := by
        rw [minor, ← delete_contract_comm K hdisj_C₁D₂.symm, contract_contract, minor]
      rwa [hKm] at hrep₂

/-- If `H = K^{[S]}` (no extra isolated vertices) and every `S v` (`v ∈ K.ground`) is a
singleton, then `H ≅ K`. -/
private lemma parallelRepSet_iso_of_card_one (K : Clutter ℕ) (S : ℕ → Finset ℕ)
    (hS : ∀ v ∈ K.ground, (S v).card = 1) :
    IsIso (parallelRepSet K S) K := by
  refine ⟨Prod.fst, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro p hp
      exact (mem_parallelRepGround.mp (Finset.mem_coe.mp hp)).1
    · intro p hp q hq hpq
      rcases mem_parallelRepGround.mp (Finset.mem_coe.mp hp) with ⟨hp1, hp2⟩
      rcases mem_parallelRepGround.mp (Finset.mem_coe.mp hq) with ⟨_, hq2⟩
      rw [← hpq] at hq2
      rcases Finset.card_eq_one.mp (hS p.1 hp1) with ⟨i, hi⟩
      rw [hi, Finset.mem_singleton] at hp2 hq2
      exact Prod.ext hpq (hp2.trans hq2.symm)
    · intro v hv
      rcases Finset.card_eq_one.mp (hS v (Finset.mem_coe.mp hv)) with ⟨i, hi⟩
      exact ⟨(v, i), Finset.mem_coe.mpr (mem_parallelRepGround.mpr
        ⟨Finset.mem_coe.mp hv, hi ▸ Finset.mem_singleton_self i⟩), rfl⟩
  · ext e
    simp only [Finset.mem_image]
    constructor
    · intro he
      choose pick hpick using fun (v : ℕ) (hv : v ∈ K.ground) => Finset.card_eq_one.mp (hS v hv)
      let E : Finset (ℕ × ℕ) := e.attach.image (fun ⟨v, hv⟩ => (v, pick v (K.subset_ground e he hv)))
      refine ⟨E, ?_, ?_⟩
      · rw [mem_parallelRepSet_edges]
        refine ⟨?_, ?_, ?_⟩
        · intro p hp
          rcases Finset.mem_image.mp hp with ⟨⟨v, hv⟩, _, rfl⟩
          exact mem_parallelRepGround.mpr
            ⟨K.subset_ground e he hv, (hpick v (K.subset_ground e he hv)) ▸ Finset.mem_singleton_self _⟩
        · have himg : E.image Prod.fst = e := by
            ext v
            simp only [E, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
            constructor
            · rintro ⟨_, ⟨w, hw, rfl⟩, hEq⟩
              exact hEq ▸ hw
            · intro hv
              exact ⟨(v, pick v (K.subset_ground e he hv)), ⟨v, hv, rfl⟩, rfl⟩
          rw [himg]; exact he
        · intro p hp q hq hpq
          rcases Finset.mem_image.mp hp with ⟨⟨v, hv⟩, _, rfl⟩
          rcases Finset.mem_image.mp hq with ⟨⟨w, hw⟩, _, rfl⟩
          dsimp only at hpq; subst hpq; rfl
      · ext v
        simp only [E, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, hEq⟩
          exact hEq ▸ hw
        · intro hv
          exact ⟨(v, pick v (K.subset_ground e he hv)), ⟨v, hv, rfl⟩, rfl⟩
    · rintro ⟨E, hE, rfl⟩
      exact (mem_parallelRepSet_edges.mp hE).2.1

/-- Deleting an isolated vertex preserves `tauWeighted r w` for all `r` and `w`. -/
private lemma tauWeighted_delete_isolated {H : Clutter α} {x : α}
    (hiso : ∀ e ∈ H.edges, x ∉ e) (r : ℕ) (w : α → ℕ) :
    (H.delete {x}).tauWeighted r w = H.tauWeighted r w := by
  have hE : (H.delete {x}).edges = H.edges := by
    ext e
    simp only [delete, Finset.mem_filter, Finset.disjoint_singleton_right]
    exact ⟨fun h => h.1, fun h => ⟨h, hiso e h⟩⟩
  have hrc : ∀ y : α → ℕ, (H.delete {x}).IsRCover r y ↔ H.IsRCover r y := by
    intro y; unfold IsRCover; rw [hE]
  apply le_antisymm
  · refine le_iInf fun y => le_iInf fun hy => ?_
    have hy' : (H.delete {x}).IsRCover r y := (hrc y).mpr hy
    refine (tauWeighted_le_of_isRCover (w := w) hy').trans ?_
    exact_mod_cast Finset.sum_le_sum_of_subset (f := fun v => w v * y v)
      (Finset.sdiff_subset (s := H.ground) (t := {x}))
  · refine le_iInf fun y => le_iInf fun hy => ?_
    let y' : α → ℕ := fun v => if v = x then 0 else y v
    have hy' : H.IsRCover r y' := by
      intro e he
      have hxne : x ∉ e := hiso e he
      have hsum : ∑ v ∈ e, y' v = ∑ v ∈ e, y v := by
        apply Finset.sum_congr rfl
        intro v hv
        have : v ≠ x := fun h => hxne (h ▸ hv)
        simp [y', this]
      rw [hsum]
      exact (hrc y).mp hy e he
    refine (tauWeighted_le_of_isRCover (w := w) hy').trans ?_
    have hsum : ∑ v ∈ H.ground, w v * y' v = ∑ v ∈ H.ground \ {x}, w v * y v := by
      by_cases hxG : x ∈ H.ground
      · rw [← Finset.add_sum_erase H.ground (fun v => w v * y' v) hxG]
        simp only [y', ↓reduceIte, mul_zero, zero_add, ← Finset.sdiff_singleton_eq_erase]
        apply Finset.sum_congr rfl
        intro v hv
        have : v ≠ x := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hv).2
        simp [this]
      · rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hxG]
        apply Finset.sum_congr rfl
        intro v hv
        have : v ≠ x := fun h => hxG (h ▸ hv)
        simp [y', this]
    rw [hsum]
    rfl

/-- Theorem 3.2 (`thm:equiv`): Exact polyhedral equivalence of Ding's unweighted conjecture
at rank `r` and weighted `r`-idealness characterization, for all `r ≥ 2`. -/
theorem theorem_3_2_weighted_equivalence_proved (r : ℕ) (hr : 2 ≤ r) :
    (∀ H : Clutter ℕ,
      (∀ k : ℕ, 2 ≤ k → ¬ H.HasMinor (Jk k)) →
      H.IsMinorMinimalTauRGap r →
      H.HasLehmanCore) ↔
    (∀ N : Clutter ℕ,
      N.IsMinorMinimalNonRIdeal r →
      (∃ k : ℕ, 2 ≤ k ∧ Clutter.IsIso N (Jk k)) ∨
      (N.HasLehmanCore ∧ N.minEdgeSize ≤ r)) := by
  constructor
  · -- (1) => (2)
    intro hDing N hmm
    by_cases hJk : ∃ k : ℕ, 2 ≤ k ∧ N.HasMinor (Jk k)
    · rcases hJk with ⟨k, hk, hmin⟩
      exact Or.inl ⟨k, hk, lemma_2_3_Jk_minor_eq_poly N hk hr hmm hmin⟩
    · push Not at hJk
      right
      rcases isMinorMinimalNonRIdeal_nonempty (by omega) hmm with ⟨hneN, hemptyN⟩
      -- Case split on whether N has an unweighted tau_r < r * tau gap
      by_cases hgap : N.tauWeighted r (fun _ => 1) < (r : ENat) * N.tauWeighted 1 (fun _ => 1)
      · -- Case A: unweighted gap holds directly on N
        have hmm_gap : N.IsMinorMinimalTauRGap r :=
          ⟨hgap, fun D C hD hC hDC hne => (hmm.2 D C hD hC hDC hne) (fun _ => 1)⟩
        have hleh : N.HasLehmanCore := hDing N hJk hmm_gap
        refine ⟨hleh, ?_⟩
        by_contra hgt
        have hr0 : r + 1 ≤ N.minEdgeSize := by omega
        rcases hleh with ⟨_, hr₀, hs₀, hlt, _, _, A, B, hAmem, hAinj, hBmem, hBinj, hinter⟩
        have hv : Nonempty (Fin N.ground.card ≃ {x // x ∈ N.ground}) :=
          ⟨(Fintype.equivFinOfCardEq (Fintype.card_coe N.ground)).symm⟩
        rcases hv with ⟨v⟩
        have hbounds := lemma_2_3_lehman_bounds_poly N A B v hneN hr₀ hs₀ hlt
          hAmem hAinj hBmem hBinj hinter
        have hrtau_lt : r * N.tau < N.ground.card := (hbounds.2.2.2.2.2 r hr0).2
        have hgap_nat : N.tauR r < r * N.tau := by
          rw [tauWeighted_eq_cast_tauRW hemptyN, tauWeighted_eq_cast_tauRW hemptyN] at hgap
          exact_mod_cast hgap
        have hpropC : ∀ x ∈ N.ground, (N.contract {x}).IsRIdeal r := fun x hx => by
          have hm := hmm.2 ∅ {x} (Finset.empty_subset _) (Finset.singleton_subset_iff.mpr hx)
            (Finset.disjoint_empty_left _) (by simp)
          simpa [minor, delete] using hm
        rcases exists_optimal_isRCover_nat hemptyN (fun _ => 1) (r := r) with ⟨y, hy, hcost⟩
        have hcost' : ∑ x ∈ N.ground, y x = N.tauR r := by simpa [tauR] using hcost.symm
        have hpos := optimal_unweighted_rCover_pos (by omega) hemptyN hpropC hgap_nat hy hcost'
        have hge : N.ground.card ≤ N.tauR r := by
          rw [← hcost']
          calc N.ground.card = ∑ _x ∈ N.ground, 1 := by simp
            _ ≤ ∑ x ∈ N.ground, y x := Finset.sum_le_sum (fun x hx => hpos x hx)
        omega
      · -- Case B: N has no unweighted gap; build parallel replication N^[w] and contradict
        exfalso
        have hnot_id := hmm.1
        rw [isRIdeal_iff_tauRW hemptyN] at hnot_id
        push Not at hnot_id
        rcases hnot_id with ⟨w, hwneq⟩
        have hwle : N.tauRW r w ≤ r * N.tauW w := by
          have h := tauWeighted_le_mul_tauWeighted_one N r w
          rw [tauWeighted_eq_cast_tauRW hemptyN, tauWeighted_eq_cast_tauRW hemptyN] at h
          exact_mod_cast h
        have hwlt : N.tauRW r w < r * N.tauW w := lt_of_le_of_ne hwle hwneq
        -- Every vertex in N.ground has positive weight w v >= 1
        have hwpos : ∀ v ∈ N.ground, 1 ≤ w v := by
          intro v hv
          by_contra hv0
          have hwv0 : w v = 0 := by omega
          have hidD : (N.delete {v}).IsRIdeal r := by
            have hm := hmm.2 {v} ∅ (Finset.singleton_subset_iff.mpr hv) (Finset.empty_subset _)
              (Finset.disjoint_empty_right _) (by simp)
            simpa [minor, contract, minimalize_eq_self_of_antichain (N.delete {v}).antichain] using hm
          have hemptyD : ∅ ∉ (N.delete {v}).edges := fun h0 =>
            hemptyN (Finset.mem_filter.mp h0).1
          have hD_eq : (N.delete {v}).tauRW r w = r * (N.delete {v}).tauW w :=
            (isRIdeal_iff_tauRW hemptyD).mp hidD w
          -- Any r-cover of N is an r-cover of N \ {v} with equal w-cost
          have hle1 : (N.delete {v}).tauRW r w ≤ N.tauRW r w := by
            rcases exists_optimal_isRCover_nat hemptyN w (r := r) with ⟨y, hy, hcost⟩
            have hyD : (N.delete {v}).IsRCover r y := fun e he => hy e (Finset.mem_filter.mp he).1
            have h1 := tauRW_le_of_isRCover (w := w) hemptyD hyD
            have hsum_le : ∑ u ∈ (N.delete {v}).ground, w u * y u ≤ ∑ u ∈ N.ground, w u * y u :=
              Finset.sum_le_sum_of_subset Finset.sdiff_subset
            exact h1.trans (hsum_le.trans (le_of_eq hcost.symm))
          -- Any 1-cover B' of N \ {v} lifts to insert v B' covering N with equal w-cost
          have hle2 : N.tauW w ≤ (N.delete {v}).tauW w := by
            rcases exists_optimal_isMinCover hemptyD w with ⟨B', hB', hB'cost⟩
            have hcov : N.IsCover (insert v B') := by
              refine ⟨Finset.insert_subset_iff.mpr ⟨hv, hB'.1.1.trans Finset.sdiff_subset⟩, ?_⟩
              intro e he
              by_cases hve : v ∈ e
              · exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_insert_self v B', hve⟩⟩
              · have heD : e ∈ (N.delete {v}).edges :=
                  Finset.mem_filter.mpr ⟨he, Finset.disjoint_singleton_right.mpr hve⟩
                rcases hB'.1.2 e heD with ⟨u, hu⟩
                exact ⟨u, Finset.mem_inter.mpr
                  ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hu).1, (Finset.mem_inter.mp hu).2⟩⟩
            have h1 := tauW_le_of_isCover (w := w) hcov
            have hvnotB' : v ∉ B' := fun h =>
              (Finset.mem_sdiff.mp (hB'.1.1 h)).2 (Finset.mem_singleton_self v)
            rw [Finset.sum_insert hvnotB', hwv0, zero_add, ← hB'cost] at h1
            exact h1
          have hmul : r * N.tauW w ≤ r * (N.delete {v}).tauW w := Nat.mul_le_mul_left r hle2
          omega
        -- Build parallel replication P := parallelRepSet N (fun v => Finset.range (w v))
        let S₀ : ℕ → Finset ℕ := fun v => Finset.range (w v)
        have hS₀ : ∀ v ∈ N.ground, (S₀ v).Nonempty := fun v hv =>
          Finset.nonempty_range_iff.mpr (by have := hwpos v hv; omega)
        let P : Clutter (ℕ × ℕ) := parallelRepSet N S₀
        have hP_r := parallelRepSet_tauR_eq N S₀ r hS₀ hemptyN
        have hP_1 := parallelRepSet_tauR_eq N S₀ 1 hS₀ hemptyN
        have hP_empty : ∅ ∉ P.edges := hP_r.1
        have hP_gap : P.tauWeighted r (fun _ => 1) < (r : ENat) * P.tauWeighted 1 (fun _ => 1) := by
          rw [tauWeighted_eq_cast_tauRW hP_empty, tauWeighted_eq_cast_tauRW hP_empty]
          change ((P.tauR r : ℕ) : ENat) < (r : ENat) * ((P.tau : ℕ) : ENat)
          have hScard : (fun v => (S₀ v).card) = w := by ext v; simp [S₀]
          have h1 : P.tauR r = N.tauRW r w := by simpa [P, hScard] using hP_r.2
          have h2 : P.tau = N.tauW w := by simpa [P, tau, tauR, tauW, hScard] using hP_1.2
          rw [h1, h2]
          exact_mod_cast hwlt
        -- Extract a minor-minimal tau_r < r * tau minor H' of P
        rcases exists_minorMinimalTauRGap_minor P r hP_gap with ⟨DP, CP, hDP, hCP, hDCP, hH'mm⟩
        let H' : Clutter (ℕ × ℕ) := P.minor DP CP
        -- H' has the form parallelRepSet K S' (with isolated vertices) for some minor K of N
        rcases parallelRepSet_minor_structure N S₀ hS₀ DP CP hDP hCP hDCP with
          ⟨DN, CN, S', hDN, hCN, hDCN, hH'rep⟩
        let K : Clutter ℕ := N.minor DN CN
        -- H' is J_k-free
        have hH'Jk : ∀ k : ℕ, 2 ≤ k → ¬ H'.HasMinor (Jk k) := by
          intro k hk hmin
          rcases hmin with ⟨D₁, C₁, hD₁, hC₁, hDC₁, hiso⟩
          -- H'.minor D₁ C₁ is a minor of P, hence IsParallelRepWithIsolated (K₂) S₂
          have hD₁' : D₁ ⊆ P.ground \ (DP ∪ CP) := by rwa [← minor_ground]
          have hC₁' : C₁ ⊆ P.ground \ (DP ∪ CP) := by rwa [← minor_ground]
          have hDP' : D₁ ⊆ P.ground := hD₁'.trans Finset.sdiff_subset
          have hCP' : C₁ ⊆ P.ground := hC₁'.trans Finset.sdiff_subset
          have hdisj_DP_C₁ : Disjoint DP C₁ := Finset.disjoint_right.mpr fun p hp hpDP =>
            (Finset.mem_sdiff.mp (hC₁' hp)).2 (Finset.mem_union_left CP hpDP)
          have hdisj_CP_D₁ : Disjoint CP D₁ := Finset.disjoint_right.mpr fun p hp hpCP =>
            (Finset.mem_sdiff.mp (hD₁' hp)).2 (Finset.mem_union_right DP hpCP)
          have hdisj_P : Disjoint (DP ∪ D₁) (CP ∪ C₁) := by
            rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
            exact ⟨⟨hDCP, hdisj_DP_C₁⟩, ⟨hdisj_CP_D₁.symm, hDC₁⟩⟩
          have hMeq : H'.minor D₁ C₁ = P.minor (DP ∪ D₁) (CP ∪ C₁) :=
            minor_minor P hD₁'
          rcases parallelRepSet_minor_structure N S₀ hS₀ (DP ∪ D₁) (CP ∪ C₁)
              (Finset.union_subset hDP hDP') (Finset.union_subset hCP hCP') hdisj_P with
            ⟨DK₂, CK₂, S₂, hDK₂, hCK₂, hDCK₂, ⟨hS₂, hG₂, hE₂⟩⟩
          rw [← hMeq] at hG₂ hE₂
          -- Every vertex of Jk k lies in an edge, so M has no isolated vertices
          have hM_no_iso : ∀ p ∈ (H'.minor D₁ C₁).ground, ∃ E ∈ (H'.minor D₁ C₁).edges, p ∈ E := by
            rcases hiso with ⟨f, hbij, hEd⟩
            intro p hp
            have hfp : f p ∈ (Jk k).ground := hbij.1 hp
            have hJkE := Jk_edges_eq hk
            have hexJk : ∃ e ∈ (Jk k).edges, f p ∈ e := by
              rw [hJkE]
              change f p ∈ Finset.range (k + 1) at hfp
              simp only [Finset.mem_range] at hfp
              by_cases hfp0 : f p = 0
              · refine ⟨{0, 1}, ?_, by simp [hfp0]⟩
                unfold JkEdges
                apply Finset.mem_insert_of_mem
                exact Finset.mem_image.mpr ⟨1, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩, rfl⟩
              · refine ⟨{0, f p}, ?_, by simp⟩
                unfold JkEdges
                apply Finset.mem_insert_of_mem
                exact Finset.mem_image.mpr ⟨f p, Finset.mem_erase.mpr ⟨hfp0, Finset.mem_range.mpr hfp⟩, rfl⟩
            rcases hexJk with ⟨e, he, hfe⟩
            rw [hEd] at he
            rcases Finset.mem_image.mp he with ⟨E, hE, rfl⟩
            rcases Finset.mem_image.mp hfe with ⟨q, hqE, hqp⟩
            have hqeq : q = p := hbij.2.1 ((H'.minor D₁ C₁).subset_ground E hE hqE) hp hqp
            exact ⟨E, hE, hqeq ▸ hqE⟩
          have hG₂_eq : (H'.minor D₁ C₁).ground = (parallelRepSet (N.minor DK₂ CK₂) S₂).ground := by
            apply Finset.Subset.antisymm _ hG₂
            intro p hp
            rcases hM_no_iso p hp with ⟨E, hE, hpE⟩
            rw [hE₂] at hE
            exact (parallelRepSet (N.minor DK₂ CK₂) S₂).subset_ground E hE hpE
          -- Every pair of distinct vertices in Jk k co-occurs in an edge
          have hS₂_one : ∀ v ∈ (N.minor DK₂ CK₂).ground, (S₂ v).card = 1 := by
            intro v hv
            by_contra hne1
            have hge2 : 2 ≤ (S₂ v).card := by have := (hS₂ v hv).card_pos; omega
            rcases Finset.one_lt_card.mp (by omega : 1 < (S₂ v).card) with ⟨i₁, hi₁, i₂, hi₂, h12⟩
            have hp₁ : (v, i₁) ∈ (H'.minor D₁ C₁).ground :=
              hG₂ (mem_parallelRepGround.mpr ⟨hv, hi₁⟩)
            have hp₂ : (v, i₂) ∈ (H'.minor D₁ C₁).ground :=
              hG₂ (mem_parallelRepGround.mpr ⟨hv, hi₂⟩)
            rcases hiso with ⟨f, hbij, hEd⟩
            have hf1 : f (v, i₁) ∈ Finset.range (k + 1) := hbij.1 hp₁
            have hf2 : f (v, i₂) ∈ Finset.range (k + 1) := hbij.1 hp₂
            have hfne : f (v, i₁) ≠ f (v, i₂) := fun h =>
              h12 (Prod.mk.inj (hbij.2.1 hp₁ hp₂ h)).2
            have hco : ∃ e ∈ (Jk k).edges, f (v, i₁) ∈ e ∧ f (v, i₂) ∈ e := by
              rw [Jk_edges_eq hk]
              by_cases h01 : f (v, i₁) = 0
              · refine ⟨{0, f (v, i₂)}, ?_, by simp [h01], by simp⟩
                unfold JkEdges
                apply Finset.mem_insert_of_mem
                exact Finset.mem_image.mpr ⟨f (v, i₂),
                  Finset.mem_erase.mpr ⟨fun h => hfne (h01.trans h.symm), hf2⟩, rfl⟩
              · by_cases h02 : f (v, i₂) = 0
                · refine ⟨{0, f (v, i₁)}, ?_, by simp, by simp [h02]⟩
                  unfold JkEdges
                  apply Finset.mem_insert_of_mem
                  exact Finset.mem_image.mpr ⟨f (v, i₁),
                    Finset.mem_erase.mpr ⟨h01, hf1⟩, rfl⟩
                · refine ⟨(Finset.range (k + 1)).erase 0, Finset.mem_insert_self _ _,
                    Finset.mem_erase.mpr ⟨h01, hf1⟩, Finset.mem_erase.mpr ⟨h02, hf2⟩⟩
            rcases hco with ⟨e, he, h1e, h2e⟩
            rw [hEd] at he
            rcases Finset.mem_image.mp he with ⟨E, hE, rfl⟩
            rcases Finset.mem_image.mp h1e with ⟨q₁, hq₁E, hq₁f⟩
            rcases Finset.mem_image.mp h2e with ⟨q₂, hq₂E, hq₂f⟩
            have hq₁eq : q₁ = (v, i₁) := hbij.2.1 ((H'.minor D₁ C₁).subset_ground E hE hq₁E) hp₁ hq₁f
            have hq₂eq : q₂ = (v, i₂) := hbij.2.1 ((H'.minor D₁ C₁).subset_ground E hE hq₂E) hp₂ hq₂f
            rw [hE₂] at hE
            have hinjE := (mem_parallelRepSet_edges.mp hE).2.2
            exact h12 (hinjE (v, i₁) (hq₁eq ▸ hq₁E) (v, i₂) (hq₂eq ▸ hq₂E) rfl)
          have hMeq_rep : H'.minor D₁ C₁ = parallelRepSet (N.minor DK₂ CK₂) S₂ := by
            cases hM : H'.minor D₁ C₁ with | mk g e sg ac =>
              rw [hM] at hG₂_eq hE₂
              dsimp only at hG₂_eq hE₂
              cases hR : parallelRepSet (N.minor DK₂ CK₂) S₂ with | mk g' e' sg' ac' =>
                rw [hR] at hG₂_eq hE₂
                dsimp only at hG₂_eq hE₂
                subst hG₂_eq; subst hE₂; rfl
          have hisoK : IsIso (H'.minor D₁ C₁) (N.minor DK₂ CK₂) :=
            hMeq_rep ▸ parallelRepSet_iso_of_card_one (N.minor DK₂ CK₂) S₂ hS₂_one
          exact hJk k hk ⟨DK₂, CK₂, hDK₂, hCK₂, hDCK₂, hisoK.symm.trans hiso⟩
        -- Transport H' to Clutter ℕ via injective encoding (a, b) ↦ a * M + b
        let M : ℕ := (H'.ground.image Prod.snd).sup id + 1
        let enc : ℕ × ℕ → ℕ := fun p => p.1 * M + p.2
        have henc_inj : Set.InjOn enc (H'.ground : Set (ℕ × ℕ)) := by
          intro p hp q hq hEq
          have hp2 : p.2 < M := Nat.lt_succ_of_le
            (Finset.le_sup (f := id) (Finset.mem_image_of_mem Prod.snd (Finset.mem_coe.mp hp)))
          have hq2 : q.2 < M := Nat.lt_succ_of_le
            (Finset.le_sup (f := id) (Finset.mem_image_of_mem Prod.snd (Finset.mem_coe.mp hq)))
          dsimp only [enc] at hEq
          have h1 : p.1 = q.1 := by
            have := congr_arg (· / M) hEq
            have hMpos : 0 < M := Nat.succ_pos _
            rw [mul_comm p.1 M, mul_comm q.1 M, Nat.mul_add_div hMpos, Nat.mul_add_div hMpos,
                Nat.div_eq_of_lt hp2, Nat.div_eq_of_lt hq2] at this
            omega
          have h2 : p.2 = q.2 := by rw [h1] at hEq; omega
          exact Prod.ext h1 h2
        let H'_nat : Clutter ℕ := H'.mapInj enc henc_inj
        have hiso_nat : IsIso H' H'_nat := isIso_mapInj H' enc henc_inj
        have hH'nat_Jk : ∀ k : ℕ, 2 ≤ k → ¬ H'_nat.HasMinor (Jk k) := fun k hk hmin =>
          hH'Jk k hk ((IsIso.hasMinor_iff hiso_nat).mpr hmin)
        have hH'nat_mm : H'_nat.IsMinorMinimalTauRGap r := by
          rcases hiso_nat with ⟨f, hbij, hEd⟩
          refine ⟨?_, ?_⟩
          · have h1 : H'_nat.tauWeighted r (fun _ => 1) = H'.tauWeighted r (fun _ => 1) :=
              IsIso.tauWeighted_eq f hbij hEd r (fun _ => 1)
            have h2 : H'_nat.tauWeighted 1 (fun _ => 1) = H'.tauWeighted 1 (fun _ => 1) :=
              IsIso.tauWeighted_eq f hbij hEd 1 (fun _ => 1)
            rw [h1, h2]
            exact hH'mm.1
          · intro D₁ C₁ hD₁ hC₁ hDC₁ hne₁
            -- Pull back (D₁, C₁) along the inverse bijection of f
            have hiso_sym := IsIso.symm ⟨f, hbij, hEd⟩
            rcases hiso_sym with ⟨g, hbij_g, hEd_g⟩
            have hiso_m := IsIso.minor_iso g hbij_g hEd_g hD₁ hC₁
            have hD₁g : D₁.image g ⊆ H'.ground := fun x hx => by
              rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
              exact hbij_g.1 (hD₁ hy)
            have hC₁g : C₁.image g ⊆ H'.ground := fun x hx => by
              rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
              exact hbij_g.1 (hC₁ hy)
            have hDC₁g : Disjoint (D₁.image g) (C₁.image g) := by
              rw [Finset.disjoint_left]
              intro x hxD hxC
              rcases Finset.mem_image.mp hxD with ⟨y₁, hy₁, rfl⟩
              rcases Finset.mem_image.mp hxC with ⟨y₂, hy₂, hEq⟩
              have : y₂ = y₁ := hbij_g.2.1 (hC₁ hy₂) (hD₁ hy₁) hEq
              exact Finset.disjoint_left.mp hDC₁ hy₁ (this ▸ hy₂)
            have hneg : (D₁.image g ∪ C₁.image g).Nonempty := by
              rw [← Finset.image_union]
              exact hne₁.image g
            have heqH' := hH'mm.2 (D₁.image g) (C₁.image g) hD₁g hC₁g hDC₁g hneg
            rcases hiso_m with ⟨fm, hbij_m, hEd_m⟩
            have hm1 : (H'_nat.minor D₁ C₁).tauWeighted r (fun _ => 1) =
                (H'.minor (D₁.image g) (C₁.image g)).tauWeighted r (fun _ => 1) :=
              (IsIso.tauWeighted_eq fm hbij_m hEd_m r (fun _ => 1)).symm
            have hm2 : (H'_nat.minor D₁ C₁).tauWeighted 1 (fun _ => 1) =
                (H'.minor (D₁.image g) (C₁.image g)).tauWeighted 1 (fun _ => 1) :=
              (IsIso.tauWeighted_eq fm hbij_m hEd_m 1 (fun _ => 1)).symm
            rw [hm1, hm2]
            exact heqH'
        -- Apply hypothesis (1) to H'_nat -> H' has Lehman core!
        have hH'leh : H'.HasLehmanCore :=
          (IsIso.hasLehmanCore_iff hiso_nat).mpr (hDing H'_nat hH'nat_Jk hH'nat_mm)
        -- H' has no isolated vertices (deleting one preserves tau_r and tau)
        rcases hH'rep with ⟨hS', hG', hE'⟩
        have hG'_eq : H'.ground = (parallelRepSet K S').ground := by
          apply Finset.Subset.antisymm _ hG'
          intro p hp
          by_contra hpnot
          have hiso_p : ∀ E ∈ H'.edges, p ∉ E := fun E hE hpE => by
            rw [hE'] at hE
            exact hpnot ((parallelRepSet K S').subset_ground E hE hpE)
          have hdel_eq := hH'mm.2 {p} ∅ (Finset.singleton_subset_iff.mpr hp)
            (Finset.empty_subset _) (Finset.disjoint_empty_right _) (by simp)
          have hm_del : H'.minor {p} ∅ = H'.delete {p} := by
            simp [minor, contract, minimalize_eq_self_of_antichain (H'.delete {p}).antichain]
          rw [hm_del, tauWeighted_delete_isolated hiso_p, tauWeighted_delete_isolated hiso_p] at hdel_eq
          exact ne_of_lt hH'mm.1 hdel_eq
        have hE'_eq : H'.edges = (parallelRepSet K S').edges := hE'
        have hH'eq : H' = parallelRepSet K S' := by
          cases hH : H' with | mk g e sg ac =>
            rw [hH] at hG'_eq hE'_eq
            dsimp only at hG'_eq hE'_eq
            cases hR : parallelRepSet K S' with | mk g' e' sg' ac' =>
              rw [hR] at hG'_eq hE'_eq
              dsimp only at hG'_eq hE'_eq
              subst hG'_eq; subst hE'_eq; rfl
        -- No parallel twins in Lehman core H': det(Bmat) != 0 forces (S' v).card = 1
        have hS'_one : ∀ v ∈ K.ground, (S' v).card = 1 := by
          intro v hv
          by_contra hne1
          have hge2 : 2 ≤ (S' v).card := by have := (hS' v hv).card_pos; omega
          rcases Finset.one_lt_card.mp (by omega : 1 < (S' v).card) with ⟨i₁, hi₁, i₂, hi₂, h12⟩
          -- Every minimal cover B of H' satisfies (v, i₁) ∈ B ↔ (v, i₂) ∈ B
          have htwin_cov : ∀ B : Finset (ℕ × ℕ), H'.IsMinCover B →
              ((v, i₁) ∈ B ↔ (v, i₂) ∈ B) := by
            suffices hdir : ∀ (a b : ℕ), a ∈ S' v → b ∈ S' v → a ≠ b →
                ∀ B : Finset (ℕ × ℕ), H'.IsMinCover B → (v, a) ∈ B → (v, b) ∈ B by
              intro B hB
              exact ⟨hdir i₁ i₂ hi₁ hi₂ h12 B hB, hdir i₂ i₁ hi₂ hi₁ h12.symm B hB⟩
            intro a b ha hb hab B hB haB
            by_contra hbB
            have hcov_er : H'.IsCover (B.erase (v, a)) := by
              refine ⟨(Finset.erase_subset _ _).trans hB.1.1, ?_⟩
              intro E hE
              by_cases hvaE : (v, a) ∈ E
              · rw [hH'eq, mem_parallelRepSet_edges] at hE
                let E' : Finset (ℕ × ℕ) := insert (v, b) (E.erase (v, a))
                have hE'mem : E' ∈ H'.edges := by
                  rw [hH'eq, mem_parallelRepSet_edges]
                  refine ⟨?_, ?_, ?_⟩
                  · intro q hq
                    rcases Finset.mem_insert.mp hq with rfl | hqE
                    · exact mem_parallelRepGround.mpr ⟨hv, hb⟩
                    · exact hE.1 (Finset.mem_of_mem_erase hqE)
                  · have himg : E'.image Prod.fst = E.image Prod.fst := by
                      ext u
                      simp only [E', Finset.image_insert, Finset.mem_insert, Finset.mem_image,
                        Finset.mem_erase]
                      constructor
                      · rintro (huv | ⟨q, ⟨_, hqE⟩, rfl⟩)
                        · exact ⟨(v, a), hvaE, huv.symm⟩
                        · exact ⟨q, hqE, rfl⟩
                      · rintro ⟨q, hqE, rfl⟩
                        by_cases hqa : q = (v, a)
                        · left; exact hqa ▸ rfl
                        · right; exact ⟨q, ⟨hqa, hqE⟩, rfl⟩
                    rw [himg]; exact hE.2.1
                  · intro p hp q hq hpq
                    rcases Finset.mem_insert.mp hp with rfl | hpE <;>
                    rcases Finset.mem_insert.mp hq with rfl | hqE
                    · rfl
                    · rcases Finset.mem_erase.mp hqE with ⟨hqa, hqE'⟩
                      have hEq : q = (v, a) :=
                        Prod.ext hpq.symm (hE.2.2 q hqE' (v, a) hvaE hpq.symm)
                      exact absurd hEq hqa
                    · rcases Finset.mem_erase.mp hpE with ⟨hpa, hpE'⟩
                      have hEq : p = (v, a) :=
                        Prod.ext hpq (hE.2.2 p hpE' (v, a) hvaE hpq)
                      exact absurd hEq hpa
                    · exact hE.2.2 p (Finset.mem_of_mem_erase hpE) q (Finset.mem_of_mem_erase hqE) hpq
                rcases hB.1.2 E' hE'mem with ⟨q, hq⟩
                rcases Finset.mem_inter.mp hq with ⟨hqB, hqE'⟩
                rcases Finset.mem_insert.mp hqE' with rfl | hqEr
                · exact absurd hqB hbB
                · rcases Finset.mem_erase.mp hqEr with ⟨hqa, hqE⟩
                  exact ⟨q, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hqa, hqB⟩, hqE⟩⟩
              · rcases hB.1.2 E hE with ⟨q, hq⟩
                rcases Finset.mem_inter.mp hq with ⟨hqB, hqE⟩
                have hqa : q ≠ (v, a) := fun h => hvaE (h ▸ hqE)
                exact ⟨q, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hqa, hqB⟩, hqE⟩⟩
            have hEq := hB.2 (B.erase (v, a))
              (Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hB.1.1))
              hcov_er (Finset.erase_subset _ _)
            exact (Finset.mem_erase.mp (hEq.symm ▸ haB)).1 rfl
          -- Now det(Bmat) = 0 by duplicate columns, contradicting lemma_2_3_lehman_bounds_poly!
          rcases hH'leh with ⟨hneH', hr₀, hs₀, hlt, _, _, A, B, hAmem, hAinj, hBmem, hBinj, hinter⟩
          let eV : Fin H'.ground.card ≃ {x // x ∈ H'.ground} :=
            (Fintype.equivFinOfCardEq (Fintype.card_coe H'.ground)).symm
          have hbounds := lemma_2_3_lehman_bounds_poly H' A B eV hneH' hr₀ hs₀ hlt
            hAmem hAinj hBmem hBinj hinter
          have hBdet : (Matrix.of (fun i j : Fin H'.ground.card =>
              if (eV j).1 ∈ B i then (1 : ℚ) else 0)).det ≠ 0 := hbounds.2.2.2.1
          have hp₁G : (v, i₁) ∈ H'.ground := hG' (mem_parallelRepGround.mpr ⟨hv, hi₁⟩)
          have hp₂G : (v, i₂) ∈ H'.ground := hG' (mem_parallelRepGround.mpr ⟨hv, hi₂⟩)
          let j₁ : Fin H'.ground.card := eV.symm ⟨(v, i₁), hp₁G⟩
          let j₂ : Fin H'.ground.card := eV.symm ⟨(v, i₂), hp₂G⟩
          have hj_ne : j₁ ≠ j₂ := by
            intro hEq
            have := congr_arg eV hEq
            simp only [j₁, j₂, Equiv.apply_symm_apply, Subtype.mk.injEq, Prod.mk.injEq] at this
            exact h12 this.2
          have hcol_eq : ∀ i : Fin H'.ground.card,
              (Matrix.of (fun i j : Fin H'.ground.card =>
                if (eV j).1 ∈ B i then (1 : ℚ) else 0)) i j₁ =
              (Matrix.of (fun i j : Fin H'.ground.card =>
                if (eV j).1 ∈ B i then (1 : ℚ) else 0)) i j₂ := by
            intro i
            simp only [Matrix.of_apply, j₁, j₂, Equiv.apply_symm_apply]
            have hBmin : H'.IsMinCover (B i) :=
              isMinCover_iff_mem_minCovers.mp (Finset.mem_filter.mp (hBmem i)).1
            simp only [htwin_cov (B i) hBmin]
          exact hBdet (Matrix.det_zero_of_column_eq hj_ne hcol_eq)
        -- Therefore H' ≅ K, so K has tau_r < r * tau
        have hisoK : IsIso H' K := hH'eq ▸ parallelRepSet_iso_of_card_one K S' hS'_one
        have hKgap : K.tauWeighted r (fun _ => 1) < (r : ENat) * K.tauWeighted 1 (fun _ => 1) := by
          rcases hisoK with ⟨f, hbij, hEd⟩
          have h1 : K.tauWeighted r (fun _ => 1) = H'.tauWeighted r (fun _ => 1) :=
            IsIso.tauWeighted_eq f hbij hEd r (fun _ => 1)
          have h2 : K.tauWeighted 1 (fun _ => 1) = H'.tauWeighted 1 (fun _ => 1) :=
            IsIso.tauWeighted_eq f hbij hEd 1 (fun _ => 1)
          rw [h1, h2]
          exact hH'mm.1
        by_cases hne : (DN ∪ CN).Nonempty
        · have hidK : K.IsRIdeal r := hmm.2 DN CN hDN hCN hDCN hne
          exact ne_of_lt hKgap (hidK (fun _ => 1))
        · rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hne
          rcases hne with ⟨rfl, rfl⟩
          have hKeqN : K = N := by
            dsimp only [K]
            cases N with | mk g e sg ac =>
              simp [minor, delete, contract, minimalize_eq_self_of_antichain ac]
          rw [hKeqN] at hKgap
          exact hgap hKgap
  · -- (2) => (1)
    intro hChar H hJkFree hmm_gap
    have hnot_id : ¬ H.IsRIdeal r := fun hid => ne_of_lt hmm_gap.1 (hid (fun _ => 1))
    rcases exists_minorMinimalNonRIdeal_minor H r hnot_id with ⟨D, C, hD, hC, hDC, hNmm⟩
    let N : Clutter ℕ := H.minor D C
    rcases hChar N hNmm with ⟨k, hk, hisoJk⟩ | ⟨hNleh, hNr0⟩
    · exact absurd ⟨D, C, hD, hC, hDC, hisoJk⟩ (hJkFree k hk)
    · -- Construct y = q * 1 + t * 1_{B₁} showing tau_r(N) < r * tau(N)
      have ⟨hneN, hr₀, hs₀, hlt, _, _, _⟩ := hNleh
      have hemptyN : ∅ ∉ N.edges := minEdgeSize_pos_imp_not_empty_mem (by omega)
      let q : ℕ := r / N.minEdgeSize
      let t : ℕ := r % N.minEdgeSize
      have hqt : q * N.minEdgeSize + t = r := by
        have := Nat.div_add_mod r N.minEdgeSize
        dsimp only [q, t]
        linarith
      have hq1 : 1 ≤ q := Nat.div_pos hNr0 (by omega)
      rcases exists_optimal_minSizeCover hemptyN with ⟨B₁, hB₁, hB₁card⟩
      have hB₁min : N.IsMinCover B₁ :=
        isMinCover_iff_mem_minCovers.mp (Finset.mem_filter.mp hB₁).1
      let y : ℕ → ℕ := fun v => q + if v ∈ B₁ then t else 0
      have hy : N.IsRCover r y := by
        intro e he
        have he_ge : N.minEdgeSize ≤ e.card := minEdgeSize_le he
        rcases hB₁min.1.2 e he with ⟨u, hu⟩
        rcases Finset.mem_inter.mp hu with ⟨huB, hue⟩
        have hsum : ∑ v ∈ e, y v = q * e.card + t * (e ∩ B₁).card := by
          simp only [y, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
            Finset.sum_ite, mul_zero, add_zero]
          have hfil : e.filter (· ∈ B₁) = e ∩ B₁ := by ext x; simp
          rw [hfil, Nat.mul_comm e.card q, Nat.mul_comm _ t]
        have hinter_pos : 1 ≤ (e ∩ B₁).card :=
          Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨hue, huB⟩⟩
        rw [hsum]
        calc r = q * N.minEdgeSize + t * 1 := by omega
          _ ≤ q * e.card + t * (e ∩ B₁).card :=
              Nat.add_le_add (Nat.mul_le_mul_left q he_ge) (Nat.mul_le_mul_left t hinter_pos)
      have hcost : ∑ v ∈ N.ground, 1 * y v = q * N.ground.card + t * N.tau := by
        simp only [one_mul, y, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
          Finset.sum_ite, mul_zero, add_zero]
        have hfil : N.ground.filter (· ∈ B₁) = B₁ := by
          ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hB₁min.1.1 h, h⟩⟩
        rw [hfil, hB₁card, Nat.mul_comm N.ground.card q, Nat.mul_comm B₁.card t]
      have htauR_le : N.tauR r ≤ q * N.ground.card + t * N.tau := by
        have h := tauRW_le_of_isRCover (w := fun _ => 1) hemptyN hy
        rwa [hcost] at h
      have hNgap_nat : N.tauR r < r * N.tau := by
        have h1 : q * N.ground.card < q * (N.minEdgeSize * N.tau) :=
          Nat.mul_lt_mul_of_pos_left hlt (by omega)
        have h2 : q * (N.minEdgeSize * N.tau) + t * N.tau = r * N.tau := by
          calc q * (N.minEdgeSize * N.tau) + t * N.tau
              = (q * N.minEdgeSize + t) * N.tau := by ring
            _ = r * N.tau := by rw [hqt]
        omega
      have hNgap : N.tauWeighted r (fun _ => 1) < (r : ENat) * N.tauWeighted 1 (fun _ => 1) := by
        rw [tauWeighted_eq_cast_tauRW hemptyN, tauWeighted_eq_cast_tauRW hemptyN]
        exact_mod_cast hNgap_nat
      -- By minor-minimality of H, D ∪ C = ∅, so H = N
      by_cases hne : (D ∪ C).Nonempty
      · exact absurd (hmm_gap.2 D C hD hC hDC hne) (ne_of_lt hNgap)
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hne
        rcases hne with ⟨rfl, rfl⟩
        have hNeq : N = H := by
          dsimp only [N]
          cases H with | mk g e sg ac =>
            simp [minor, delete, contract, minimalize_eq_self_of_antichain ac]
        exact hNeq ▸ hNleh

/-! ## Section 3.3: Scalar Gap Bound (Theorem 3.5) and Rank-3 Consequences (Corollary 3.6) -/

/-- Theorem 3.5 (`thm:gap-bound`): All-`r` (`r ≥ 3`) scalar gap bound `r τ(N) ≤ n + k - 2`. -/
theorem theorem_3_5_scalar_gap_bound_proved (r : ℕ) (hr : 3 ≤ r) (N : Clutter α)
    (hmin : N.minEdgeSize = r)
    (hprop : ∀ D C : Finset α, D ⊆ N.ground → C ⊆ N.ground → Disjoint D C → (D ∪ C).Nonempty →
      (N.minor D C).IsRIdeal r)
    (S : Finset α) (hS : N.minEdgesClutter.IsCover S) (hk : 2 ≤ S.card)
    (e : Finset α) (he : e ∈ N.edges) (hdisj : Disjoint e S) :
    r * N.tau ≤ N.ground.card + S.card - 2 ∧
    (N.tauR r < r * N.tau →
      N.tauR r = N.ground.card ∧ r * N.tau - N.tauR r ≤ S.card - 2) := by
  have hemptyN : ∅ ∉ N.edges := minEdgeSize_pos_imp_not_empty_mem (by omega)
  have hS_sub : S ⊆ N.ground := hS.1
  rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨s, hsS⟩
  let D : Finset α := S.erase s
  have hD_sub : D ⊆ N.ground := (Finset.erase_subset s S).trans hS_sub
  have hD_ne : D.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hsS]; omega)
  let N' : Clutter α := N.delete D
  have hN'_id : N'.IsRIdeal r := by
    have hm := hprop D ∅ hD_sub (Finset.empty_subset _) (Finset.disjoint_empty_right _)
      (by simpa using hD_ne)
    simpa [minor, contract, minimalize_eq_self_of_antichain N'.antichain, N'] using hm
  have he_N' : e ∈ N'.edges :=
    Finset.mem_filter.mpr ⟨he, Finset.disjoint_of_subset_right (Finset.erase_subset s S) hdisj⟩
  have hN'_ne : N'.edges.Nonempty := ⟨e, he_N'⟩
  have hN'_empty : ∅ ∉ N'.edges := fun h0 => hemptyN (Finset.mem_filter.mp h0).1
  -- Claim: there exists x ∈ e such that every r-edge of N containing x meets D = S \ {s}
  have hex_x : ∃ x ∈ e, ∀ h ∈ N.minEdges, x ∈ h → (h ∩ D).Nonempty := by
    by_cases hsurv : ∃ h₀ ∈ N.minEdges, Disjoint h₀ D
    · rcases hsurv with ⟨h₀, hh₀_min, hh₀_disj⟩
      have hs_in_r : ∀ h ∈ N'.edges, h.card = r → s ∈ h := by
        intro h hh hcard
        have hh_min : h ∈ N.minEdges := Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hh).1, hcard.trans hmin.symm⟩
        rcases hS.2 h hh_min with ⟨u, hu⟩
        rcases Finset.mem_inter.mp hu with ⟨huS, huh⟩
        by_contra hs_not
        have huD : u ∈ D := Finset.mem_erase.mpr ⟨fun hEq => hs_not (hEq ▸ huh), huS⟩
        exact Finset.disjoint_left.mp (Finset.mem_filter.mp hh).2 huh huD
      have hN'_rcov : N'.IsRCover r (fun _ => 1) := by
        intro f hf
        have hle : r ≤ f.card := hmin ▸ minEdgeSize_le (Finset.mem_filter.mp hf).1
        simpa using hle
      have hpoly := (lemma_2_2_r_ideal_polyhedral_proved N' hN'_ne hN'_empty r (by omega)).1.mp
        hN'_id (fun _ => 1) hN'_rcov
      rcases hpoly.2 with ⟨t, μ, hμ_pos, hμ_sum, hμ_dom⟩
      -- On any surviving r-edge h of N', equality holds throughout the double sum
      have htight : ∀ h ∈ N'.edges, h.card = r →
          (∀ v ∈ h, (∑ B ∈ t, if v ∈ B then μ B else 0) = 1 / (r : ℝ)) ∧
          (∀ B ∈ t, (B ∩ h).card = 1) := by
        intro h hh hcard
        have hh_sub : h ⊆ N'.ground := N'.subset_ground h hh
        have hswap : ∑ B ∈ t, μ B * ((B ∩ h).card : ℝ) =
            ∑ v ∈ h, ∑ B ∈ t, if v ∈ B then μ B else 0 := by
          have h1 : ∀ B ∈ t, μ B * ((B ∩ h).card : ℝ) =
              ∑ v ∈ h, if v ∈ B then μ B else 0 := by
            intro B _
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
              mul_comm]
            have hfil : h.filter (· ∈ B) = B ∩ h := by
              ext v; simp [and_comm]
            rw [hfil]
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        have hlow : (1 : ℝ) ≤ ∑ B ∈ t, μ B * ((B ∩ h).card : ℝ) := by
          calc (1 : ℝ) = ∑ B ∈ t, μ B := hμ_sum.symm
            _ = ∑ B ∈ t, μ B * 1 := by simp
            _ ≤ ∑ B ∈ t, μ B * ((B ∩ h).card : ℝ) := by
                apply Finset.sum_le_sum
                intro B hB
                have hcov := (hμ_pos B hB).1.1.2 h hh
                have hge1 : (1 : ℝ) ≤ ((B ∩ h).card : ℝ) := by
                  exact_mod_cast Finset.card_pos.mpr hcov
                exact mul_le_mul_of_nonneg_left hge1 (le_of_lt (hμ_pos B hB).2)
        have hup : ∑ v ∈ h, (∑ B ∈ t, if v ∈ B then μ B else 0) ≤ (1 : ℝ) := by
          calc ∑ v ∈ h, (∑ B ∈ t, if v ∈ B then μ B else 0)
              ≤ ∑ v ∈ h, (1 / (r : ℝ)) := Finset.sum_le_sum (fun v hv => by
                  have h := hμ_dom v (hh_sub hv)
                  simpa [hh_sub hv] using h)
            _ = (h.card : ℝ) * (1 / (r : ℝ)) := by simp
            _ = 1 := by
                rw [hcard]
                have hr0 : (r : ℝ) ≠ 0 := by positivity
                field_simp
        have heq_low : ∑ B ∈ t, μ B * ((B ∩ h).card : ℝ) = ∑ B ∈ t, μ B := by linarith
        have heq_up : ∑ v ∈ h, (∑ B ∈ t, if v ∈ B then μ B else 0) =
            ∑ v ∈ h, (1 / (r : ℝ)) := by
          have hr0 : (r : ℝ) ≠ 0 := by positivity
          have h1 : ∑ _v ∈ h, (1 / (r : ℝ)) = 1 := by
            simp only [Finset.sum_const, nsmul_eq_mul, hcard]; field_simp
          linarith
        refine ⟨?_, ?_⟩
        · intro v hv
          have hall := (Finset.sum_eq_sum_iff_of_le (s := h)
            (f := fun v => ∑ B ∈ t, if v ∈ B then μ B else 0)
            (g := fun _ => 1 / (r : ℝ))
            (fun u hu => by
              have h := hμ_dom u (hh_sub hu)
              simpa [hh_sub hu] using h)).mp heq_up
          exact hall v hv
        · intro B hB
          have hall := (Finset.sum_eq_sum_iff_of_le (s := t)
            (f := fun B => μ B)
            (g := fun B => μ B * ((B ∩ h).card : ℝ))
            (fun B' hB' => by
              have hcov := (hμ_pos B' hB').1.1.2 h hh
              have hge1 : (1 : ℝ) ≤ ((B' ∩ h).card : ℝ) := by
                exact_mod_cast Finset.card_pos.mpr hcov
              simpa using mul_le_mul_of_nonneg_left hge1 (le_of_lt (hμ_pos B' hB').2))).mp heq_low.symm
          have hBeq := hall B hB
          have hμB : μ B ≠ 0 := ne_of_gt (hμ_pos B hB).2
          have hcardR : ((B ∩ h).card : ℝ) = 1 := by
            have : μ B * 1 = μ B * ((B ∩ h).card : ℝ) := by linarith
            exact (mul_left_cancel₀ hμB this).symm
          exact_mod_cast hcardR
      have hh₀_N' : h₀ ∈ N'.edges :=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh₀_min).1, hh₀_disj⟩
      have hh₀_card : h₀.card = r := (Finset.mem_filter.mp hh₀_min).2.trans hmin
      have hs_h₀ : s ∈ h₀ := hs_in_r h₀ hh₀_N' hh₀_card
      have hs_sum : (∑ B ∈ t, if s ∈ B then μ B else 0) = 1 / (r : ℝ) :=
        (htight h₀ hh₀_N' hh₀_card).1 s hs_h₀
      have hex_B : ∃ B₀ ∈ t, s ∈ B₀ := by
        by_contra hno
        push Not at hno
        have hzero : (∑ B ∈ t, if s ∈ B then μ B else 0) = 0 :=
          Finset.sum_eq_zero (fun B hB => by simp [hno B hB])
        have hpos : (0 : ℝ) < 1 / (r : ℝ) := by positivity
        linarith
      rcases hex_B with ⟨B₀, hB₀t, hsB₀⟩
      rcases (hμ_pos B₀ hB₀t).1.1.2 e he_N' with ⟨x, hx⟩
      rcases Finset.mem_inter.mp hx with ⟨hxB₀, hxe⟩
      refine ⟨x, hxe, ?_⟩
      intro h hh_min hxh
      by_contra hno
      have hdisj_hD : Disjoint h D := by
        rw [Finset.disjoint_iff_inter_eq_empty]
        exact Finset.not_nonempty_iff_eq_empty.mp hno
      have hh_N' : h ∈ N'.edges :=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh_min).1, hdisj_hD⟩
      have hh_card : h.card = r := (Finset.mem_filter.mp hh_min).2.trans hmin
      have hsh : s ∈ h := hs_in_r h hh_N' hh_card
      have hxs : x ≠ s := fun hEq => Finset.disjoint_left.mp hdisj hxe (hEq ▸ hsS)
      have hpair_sub : ({x, s} : Finset α) ⊆ B₀ ∩ h := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hus
        · exact Finset.mem_inter.mpr ⟨hxB₀, hxh⟩
        · rw [Finset.mem_singleton.mp hus]; exact Finset.mem_inter.mpr ⟨hsB₀, hsh⟩
      have h2le : 2 ≤ (B₀ ∩ h).card := by
        calc 2 = ({x, s} : Finset α).card := (Finset.card_pair hxs).symm
          _ ≤ (B₀ ∩ h).card := Finset.card_le_card hpair_sub
      have h1eq := (htight h hh_N' hh_card).2 B₀ hB₀t
      omega
    · -- No r-edge survives in N': every r-edge of N already meets D
      push Not at hsurv
      have he_ne : e.Nonempty := Finset.card_pos.mp (by
        have := minEdgeSize_le he; omega)
      rcases he_ne with ⟨x, hxe⟩
      refine ⟨x, hxe, ?_⟩
      intro h hh_min _
      have hnd := hsurv h hh_min
      rwa [Finset.not_disjoint_iff_nonempty_inter] at hnd
  rcases hex_x with ⟨x, hxe, hx_hit⟩
  have hxG : x ∈ N.ground := N.subset_ground e he hxe
  have hxnotD : x ∉ D := fun hxD =>
    Finset.disjoint_left.mp hdisj hxe (Finset.mem_of_mem_erase hxD)
  -- Form N'' := N / {x}, which is r-ideal
  let N'' : Clutter α := N.contract {x}
  have hN''_id : N''.IsRIdeal r := by
    have hm := hprop ∅ {x} (Finset.empty_subset _) (Finset.singleton_subset_iff.mpr hxG)
      (Finset.disjoint_empty_left _) (by simp)
    simpa [minor, delete, N''] using hm
  have hD_sub'' : D ⊆ N''.ground := fun u hu =>
    Finset.mem_sdiff.mpr ⟨hD_sub hu, Finset.notMem_singleton.mpr (fun h => hxnotD (h ▸ hu))⟩
  let y : α → ℕ := fun v => (if v ∈ N''.ground then 1 else 0) + (if v ∈ D then 1 else 0)
  have hy'' : N''.IsRCover r y := by
    intro f' hf'
    rcases Finset.mem_image.mp (mem_minimalize.mp hf').1 with ⟨f, hfN, rfl⟩
    have hf'_sub : f \ {x} ⊆ N''.ground := N''.subset_ground _ hf'
    have hsum : ∑ v ∈ f \ {x}, y v = (f \ {x}).card + ((f \ {x}) ∩ D).card := by
      simp only [y, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, smul_eq_mul,
        mul_one, mul_zero, add_zero]
      have h1 : (f \ {x}).filter (· ∈ N''.ground) = f \ {x} :=
        Finset.filter_true_of_mem (fun v hv => hf'_sub hv)
      have h2 : (f \ {x}).filter (· ∈ D) = (f \ {x}) ∩ D := by ext v; simp
      rw [h1, h2]
    rw [hsum]
    have hf_ge : r ≤ f.card := hmin ▸ minEdgeSize_le hfN
    by_cases hxf : x ∈ f
    · have hcard_er : (f \ {x}).card = f.card - 1 := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hxf]
      by_cases hf_eq : f.card = r
      · have hf_min : f ∈ N.minEdges := Finset.mem_filter.mpr ⟨hfN, hf_eq.trans hmin.symm⟩
        rcases hx_hit f hf_min hxf with ⟨u, hu⟩
        rcases Finset.mem_inter.mp hu with ⟨huf, huD⟩
        have hux : u ≠ x := fun h => hxnotD (h ▸ huD)
        have hu_in : u ∈ (f \ {x}) ∩ D :=
          Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨huf, Finset.notMem_singleton.mpr hux⟩, huD⟩
        have hpos : 1 ≤ ((f \ {x}) ∩ D).card := Finset.card_pos.mpr ⟨u, hu_in⟩
        omega
      · omega
    · have hcard_eq : (f \ {x}).card = f.card := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hxf]
      omega
  have hempty'' : ∅ ∉ N''.edges := fun h0 => not_isRCover_of_empty_mem (by omega) h0 y hy''
  have htau_le : N.tau ≤ N''.tau := by
    rcases exists_optimal_minSizeCover hempty'' with ⟨B, hB, hBcard⟩
    have hBmin : N''.IsMinCover B :=
      isMinCover_iff_mem_minCovers.mp (Finset.mem_filter.mp hB).1
    rw [hBcard]
    exact tau_le_card_of_isCover ((isCover_contract_iff hBmin.1.1).mp hBmin.1)
  have hid'' : N''.tauR r = r * N''.tau := by
    have h := (isRIdeal_iff_tauRW hempty'').mp hN''_id (fun _ => 1)
    simpa [tauR, tau, tauW] using h
  have hcost_y : ∑ v ∈ N''.ground, 1 * y v = N''.ground.card + D.card := by
    simp only [one_mul, y, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, smul_eq_mul,
      mul_one, mul_zero, add_zero]
    have h1 : N''.ground.filter (· ∈ N''.ground) = N''.ground :=
      Finset.filter_true_of_mem (fun _ hv => hv)
    have h2 : N''.ground.filter (· ∈ D) = D := by
      ext v; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hD_sub'' h, h⟩⟩
    rw [h1, h2]
  have hN''_card : N''.ground.card = N.ground.card - 1 := by
    change (N.ground \ {x}).card = N.ground.card - 1
    rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hxG]
  have hD_card : D.card = S.card - 1 := Finset.card_erase_of_mem hsS
  have hG_ge : 1 ≤ N.ground.card := Finset.card_pos.mpr ⟨x, hxG⟩
  have hbound : r * N.tau ≤ N.ground.card + S.card - 2 := by
    have h1 : N''.tauR r ≤ ∑ v ∈ N''.ground, 1 * y v :=
      tauRW_le_of_isRCover (w := fun _ => 1) hempty'' hy''
    rw [hcost_y, hN''_card, hD_card] at h1
    have h2 : r * N.tau ≤ r * N''.tau := Nat.mul_le_mul_left r htau_le
    omega
  refine ⟨hbound, ?_⟩
  intro hgap
  have hpropC : ∀ v ∈ N.ground, (N.contract {v}).IsRIdeal r := fun v hv => by
    have hm := hprop ∅ {v} (Finset.empty_subset _) (Finset.singleton_subset_iff.mpr hv)
      (Finset.disjoint_empty_left _) (by simp)
    simpa [minor, delete] using hm
  have htauR_eq : N.tauR r = N.ground.card :=
    tauR_eq_ground_card_of_gap (by omega) (le_of_eq hmin.symm) hpropC hgap
  refine ⟨htauR_eq, by omega⟩

/-- Corollary 3.6 (`cor:r3-scalar`): Rank-3 unweighted scalar consequences. -/
theorem corollary_3_6_r3_scalar_consequences_proved (N : Clutter α)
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
          (N.minor D C).HasLehmanCore ∧ 4 ≤ (N.minor D C).minEdgeSize)) := by
  have hemptyN : ∅ ∉ N.edges := minEdgeSize_pos_imp_not_empty_mem (by omega)
  have hemptyMin : ∅ ∉ N.minEdgesClutter.edges := fun h0 =>
    hemptyN (Finset.mem_filter.mp h0).1
  have hpropC : ∀ v ∈ N.ground, (N.contract {v}).IsRIdeal 3 := fun v hv => by
    have hm := hprop ∅ {v} (Finset.empty_subset _) (Finset.singleton_subset_iff.mpr hv)
      (Finset.disjoint_empty_left _) (by simp)
    simpa [minor, delete] using hm
  constructor
  · -- Part (1)
    intro htau2 hdisj_or
    have hle : N.tauR 3 ≤ 3 * N.tau := by
      have h := tauWeighted_le_mul_tauWeighted_one N 3 (fun _ => 1)
      rw [tauWeighted_eq_cast_tauRW hemptyN, tauWeighted_eq_cast_tauRW hemptyN] at h
      exact_mod_cast h
    by_contra hneq
    have hgap : N.tauR 3 < 3 * N.tau := lt_of_le_of_ne hle hneq
    rcases hdisj_or with ⟨S, hS, hScard, e, he, hdisj⟩ | hn6
    · have hthm := (theorem_3_5_scalar_gap_bound_proved 3 (by omega) N hmin hprop S hS
        (by omega) e he hdisj).2 hgap
      omega
    · rcases exists_optimal_minSizeCover hemptyMin with ⟨S, hS, hScard⟩
      have hSmin : N.minEdgesClutter.IsMinCover S :=
        isMinCover_iff_mem_minCovers.mp (Finset.mem_filter.mp hS).1
      rw [htau2] at hScard
      by_cases hex : ∃ e ∈ N.edges, Disjoint e S
      · rcases hex with ⟨e, he, hdisj⟩
        have hthm := (theorem_3_5_scalar_gap_bound_proved 3 (by omega) N hmin hprop S hSmin.1
          (by omega) e he hdisj).2 hgap
        omega
      · push Not at hex
        have hScovN : N.IsCover S := ⟨hSmin.1.1, fun e he => by
          have hnd := hex e he
          rwa [Finset.not_disjoint_iff_nonempty_inter, Finset.inter_comm] at hnd⟩
        have hNtau_le : N.tau ≤ 2 := hScard ▸ tau_le_card_of_isCover hScovN
        have htauR_eq : N.tauR 3 = N.ground.card :=
          tauR_eq_ground_card_of_gap (by omega) (by omega) hpropC hgap
        omega
  · -- Part (2)
    intro htau2 hn10 ⟨hgap, D, C, hD, hC, hDC, _, hMleh, hM4⟩
    let M : Clutter α := N.minor D C
    rcases hMleh with ⟨hneM, hr₀, hs₀, hlt, _, _, A, B, hAmem, hAinj, hBmem, hBinj, hinter⟩
    let eV : Fin M.ground.card ≃ {x // x ∈ M.ground} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe M.ground)).symm
    have hbounds := lemma_2_3_lehman_bounds_poly M A B eV hneM hr₀ hs₀ hlt
      hAmem hAinj hBmem hBinj hinter
    have hM_ge7 : 7 ≤ M.ground.card := by
      have h1 : (M.minEdgeSize - 1) * M.tau + 1 ≤ M.ground.card := hbounds.2.1
      have hM4' : 4 ≤ M.minEdgeSize := hM4
      have hs₀' : 2 ≤ M.tau := hs₀
      have h2 : 3 * 2 ≤ (M.minEdgeSize - 1) * M.tau :=
        Nat.mul_le_mul (by omega) hs₀'
      omega
    have hcard_split : M.ground.card + D.card + C.card = N.ground.card := by
      have h1 : (N.ground \ D).card + D.card = N.ground.card := by
        rw [Finset.card_sdiff_of_subset hD]; have := Finset.card_le_card hD; omega
      have hCsub : C ⊆ N.ground \ D := fun x hx =>
        Finset.mem_sdiff.mpr ⟨hC hx, Finset.disjoint_right.mp hDC hx⟩
      have h2 : ((N.ground \ D) \ C).card + C.card = (N.ground \ D).card := by
        rw [Finset.card_sdiff_of_subset hCsub]; have := Finset.card_le_card hCsub; omega
      change ((N.ground \ D) \ C).card + D.card + C.card = N.ground.card
      omega
    -- D covers every 3-edge of N
    have hDcov : N.minEdgesClutter.IsCover D := by
      refine ⟨hD, ?_⟩
      intro h hh
      by_contra hno
      have hdisj : Disjoint h D := by
        rw [Finset.disjoint_iff_inter_eq_empty, Finset.inter_comm]
        exact Finset.not_nonempty_iff_eq_empty.mp hno
      have hhD : h ∈ (N.delete D).edges := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh).1, hdisj⟩
      rcases exists_mem_minimalize_subset (Finset.mem_image_of_mem (fun e => e \ C) hhD) with
        ⟨h', hh'M, hh'sub⟩
      have hcard_le : h'.card ≤ 3 := by
        calc h'.card ≤ (h \ C).card := Finset.card_le_card hh'sub
          _ ≤ h.card := Finset.card_le_card Finset.sdiff_subset
          _ = 3 := (Finset.mem_filter.mp hh).2.trans hmin
      have hcard_ge : 4 ≤ h'.card := hM4.trans (minEdgeSize_le hh'M)
      omega
    have hD_ge2 : 2 ≤ D.card := htau2.trans (tau_le_card_of_isCover hDcov)
    -- Pick an edge of N projecting to an edge of M (hence disjoint from D)
    rcases hneM with ⟨f, hfM⟩
    rcases Finset.mem_image.mp (mem_minimalize.mp hfM).1 with ⟨e, heD, _⟩
    rcases Finset.mem_filter.mp heD with ⟨heN, hdisj_eD⟩
    have hthm := (theorem_3_5_scalar_gap_bound_proved 3 (by omega) N hmin hprop D hDcov
      hD_ge2 e heN hdisj_eD).2 hgap
    -- Now 7 + D.card ≤ N.ground.card ≤ 10 and 2 ≤ D.card, so either:
    -- N.ground.card = 9, D.card = 2 => 3 * N.tau - 9 ≤ 0 (contradicts 9 < 3 * N.tau), or
    -- N.ground.card = 10, D.card ≤ 3 => 3 * N.tau - 10 ≤ 1 (forces 3 * N.tau = 11, impossible!)
    omega

end Clutter

end DingClutter
