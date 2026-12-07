/-
Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import DingClutter.Defs.Core
public import DingClutter.Defs.Constructions
public import DingClutter.Proofs.ClutterBasics
public import DingClutter.Proofs.CommonApexBase
public import DingClutter.Proofs.CommonApexBoundary
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 (Part 3): All-Rank Common-Apex Tools, `|U₁| ≥ 7` for `r ≥ 8`, and `r = 8` Closure

Unconditional proofs (parametrized on Section 2) of:
- Lemma 4.4 (`lemma_4_4_allr_common_apex_tools`),
- Theorem 4.5 (`theorem_4_5_U1_6_and_r8_exclusion`), and
- Corollary 4.6 (`corollary_4_6_common_apex_exclusion_r3_to_r8`).
-/

@[expose] public section

open scoped BigOperators

namespace DingClutter

namespace Proofs

variable {α : Type*} [DecidableEq α]

/-! ### Helper: `y = 1_{H.ground} + e_v` is an `r`-cover of `N / {u₁}` -/

private lemma contract_u1_rCover {r : ℕ} (hr : 3 ≤ r) {N : Clutter α}
    (hmin : N.minEdgeSize = r) {d₀ : α} (hapex : ∀ h ∈ N.minEdges, d₀ ∈ h)
    {v u₁ : α} (hv_ne : v ≠ u₁) (hu₁_sink : u₁ ∈ N.sinkSet d₀ v) :
    let H := N.contract {u₁}
    let y : α → ℕ := fun x => (if x ∈ H.ground then 1 else 0) + (if x = v then 1 else 0)
    H.IsRCover r y := by
  dsimp only
  intro e he
  rcases (Clutter.mem_minimalize.mp he).1 |> Finset.mem_image.mp with ⟨g, hgE, rfl⟩
  have hgr : r ≤ g.card := hmin ▸ Clutter.minEdgeSize_le_card hgE
  have hsub : g \ {u₁} ⊆ (N.contract {u₁}).ground :=
    Finset.sdiff_subset_sdiff (N.subset_ground g hgE) (Finset.Subset.refl _)
  have hsum_ones : ∑ x ∈ g \ {u₁}, (if x ∈ (N.contract {u₁}).ground then 1 else 0) = (g \ {u₁}).card := by
    calc ∑ x ∈ g \ {u₁}, (if x ∈ (N.contract {u₁}).ground then 1 else 0)
        = ∑ _x ∈ g \ {u₁}, 1 := Finset.sum_congr rfl fun x hx => if_pos (hsub hx)
      _ = (g \ {u₁}).card := by simp
  rw [Finset.sum_add_distrib, hsum_ones]
  by_cases hu₁g : u₁ ∈ g
  · by_cases hgr_eq : g.card = r
    · have hgmin : g ∈ N.minEdges := Finset.mem_filter.mpr ⟨hgE, by rw [hmin, hgr_eq]⟩
      have hd₀g : d₀ ∈ g := hapex g hgmin
      have hu₁W := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁_sink).1).1
      have hu₁d₀ : u₁ ≠ d₀ := (Finset.mem_erase.mp hu₁W).1
      have hfg : g.erase d₀ ∈ N.linkStar d₀ u₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨hgmin, hd₀g⟩, rfl⟩,
          Finset.mem_erase.mpr ⟨hu₁d₀, hu₁g⟩⟩
      have hvg : v ∈ g := Finset.mem_of_mem_erase
        (Finset.mem_filter.mp ((Finset.mem_filter.mp hu₁_sink).2 hfg)).2
      have hv_in : v ∈ g \ {u₁} := Finset.mem_sdiff.mpr ⟨hvg, Finset.notMem_singleton.mpr hv_ne⟩
      have hcard_sd : (g \ {u₁}).card = r - 1 := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hu₁g, hgr_eq]
      have hsum_v : ∑ x ∈ g \ {u₁}, (if x = v then 1 else 0) = 1 := by simp [hv_in]
      omega
    · have hle := Finset.le_card_sdiff {u₁} g
      simp at hle; omega
  · rw [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_right.mpr hu₁g)]
    omega

/-! ### Lemma 4.4(1): Co-star Disjointness -/

private lemma costar_disjoint_one_side (hL22 : Lemma22Poly α) (hL23Jk : Lemma23Jk)
    (hL24 : Lemma24BasicMM α)
    {r : ℕ} (hr : 4 ≤ r) {N : Clutter α}
    (hmm : N.IsMinorMinimalNonRIdeal r) (hmin : N.minEdgeSize = r)
    {d₀ : α} (hd₀ : d₀ ∈ N.ground) (hapex : ∀ h ∈ N.minEdges, d₀ ∈ h)
    {v u₁ u₂ : α} (hvX : v ∈ N.ground.erase d₀ \ N.commonApexU1 d₀)
    (hu₁₂ : u₁ ≠ u₂) (hsink_eq : N.sinkSet d₀ v = {u₁, u₂}) :
    Disjoint (N.minEdgeStar u₁) (N.minEdgeStar u₂) ∧
    ∀ j ∈ N.commonApexU1 d₀ \ ({u₁, u₂} : Finset α),
      ∀ Fj ∈ N.minEdgeStar j, v ∉ Fj → u₂ ∉ Fj := by
  classical
  set W := N.ground.erase d₀
  set Hlink := N.linkClutter d₀
  set N₀ := N.delete {d₀}
  set U₁ := N.commonApexU1 d₀
  set X := W \ U₁
  set s := U₁.card
  have hr3 : 3 ≤ r := by omega
  have h41 := theorem_4_1_proved hL22 hL23Jk hL24 r hr3 N hmm hmin d₀ hd₀ hapex
  rcases h41 with ⟨hN₀_ne, hΔ1, _, Bset, lam, hlam, hsum_lam, _, _, hBcard_ge,
    _, _, _, hU₁_ne, _, _, hB_le_U₁, hU₁_le, hsink_ge, _, _, _, hr6, _, _, _, _, _⟩
  rcases exists_optimal_mm_witness hL22 hL24 hr3 hmm hmin with ⟨_, _, _, _, hcovmin, _, _, _⟩
  have hu₁_sink : u₁ ∈ N.sinkSet d₀ v := by rw [hsink_eq]; simp
  have hu₂_sink : u₂ ∈ N.sinkSet d₀ v := by rw [hsink_eq]; simp
  have hu₁U₁ : u₁ ∈ U₁ := (Finset.mem_filter.mp hu₁_sink).1
  have hu₂U₁ : u₂ ∈ U₁ := (Finset.mem_filter.mp hu₂_sink).1
  have hU₁_subW : U₁ ⊆ W := Finset.filter_subset _ _
  have hu₁G : u₁ ∈ N.ground := Finset.mem_of_mem_erase (hU₁_subW hu₁U₁)
  have hu₁d₀ : u₁ ≠ d₀ := (Finset.mem_erase.mp (hU₁_subW hu₁U₁)).1
  have hvW : v ∈ W := (Finset.mem_sdiff.mp hvX).1
  have hv_nU₁ : v ∉ U₁ := (Finset.mem_sdiff.mp hvX).2
  have hv_neu₁ : v ≠ u₁ := fun h => hv_nU₁ (h ▸ hu₁U₁)
  have hv_neu₂ : v ≠ u₂ := fun h => hv_nU₁ (h ▸ hu₂U₁)
  have hvd₀ : v ≠ d₀ := (Finset.mem_erase.mp hvW).1
  have hs_ge3 : 3 ≤ s := by
    have hBne : Bset.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty] at hsum_lam; linarith
    rcases hBne with ⟨B, hB⟩
    exact le_trans (hBcard_ge B hB).2 (hB_le_U₁ B hB)
  -- Helper: given an indexed family F : α → Finset α on I := U₁.erase u₂ such that:
  -- F u₁ ∈ minEdgeStar u₁, ∀ j ∈ U₁ \ {u₁, u₂}, F j ∈ minEdgeStar j ∧ v ∉ F j,
  -- and u₂ ∈ F i₀ for some i₀ ∈ I, derive False on H := N.contract {u₁}!
  have hcontra_of_family : ∀ (F : α → Finset α),
      F u₁ ∈ N.minEdgeStar u₁ →
      (∀ j ∈ U₁ \ ({u₁, u₂} : Finset α), F j ∈ N.minEdgeStar j ∧ v ∉ F j) →
      (∃ i₀ ∈ U₁.erase u₂, u₂ ∈ F i₀) → False := by
    intro F hFu₁ hFj ⟨i₀, hi₀, hu₂Fi₀⟩
    let I := U₁.erase u₂
    have hIcard : I.card = s - 1 := Finset.card_erase_of_mem hu₂U₁
    have hI_eq : I = insert u₁ (U₁ \ ({u₁, u₂} : Finset α)) := by
      ext x; simp only [I, Finset.mem_erase, Finset.mem_insert, Finset.mem_sdiff,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hxu₂, hxU⟩
        by_cases hxu₁ : x = u₁
        · left; exact hxu₁
        · right; exact ⟨hxU, fun h => by rcases h with rfl | rfl; exact hxu₁ rfl; exact hxu₂ rfl⟩
      · rintro (rfl | ⟨hxU, hnot⟩)
        · exact ⟨hu₁₂, hu₁U₁⟩
        · exact ⟨fun h => hnot (Or.inr h), hxU⟩
    let H := N.contract {u₁}
    let y : α → ℕ := fun x => (if x ∈ H.ground then 1 else 0) + (if x = v then 1 else 0)
    have hy_cov : H.IsRCover r y := contract_u1_rCover hr3 hmin hapex hv_neu₁ hu₁_sink
    have hH_ideal : H.IsRIdeal r := by
      have h := hmm.2 ∅ {u₁} (Finset.empty_subset _) (Finset.singleton_subset_iff.mpr hu₁G)
        (Finset.disjoint_empty_left _) (by simp)
      rwa [Clutter.minor_empty_left] at h
    -- Note v ∉ F j → u₁ ∉ F j for j ∈ U₁ \ {u₁, u₂}
    have hu₁_nFj : ∀ j ∈ U₁ \ ({u₁, u₂} : Finset α), u₁ ∉ F j := by
      intro j hj hu₁Fj
      have hFmin : F j ∈ N.minEdges := (Finset.mem_filter.mp (hFj j hj).1).1
      have hfg : (F j).erase d₀ ∈ N.linkStar d₀ u₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨F j, Finset.mem_filter.mpr ⟨hFmin, hapex _ hFmin⟩, rfl⟩,
          Finset.mem_erase.mpr ⟨hu₁d₀, hu₁Fj⟩⟩
      exact (hFj j hj).2 (Finset.mem_of_mem_erase
        (Finset.mem_filter.mp ((Finset.mem_filter.mp hu₁_sink).2 hfg)).2)
    let E : α → Finset α := fun i => F i \ {u₁}
    -- Every E i has y-sum = r and contains d₀
    have hE_props : ∀ i ∈ I, d₀ ∈ E i ∧ E i ⊆ H.ground ∧ ∑ x ∈ E i, y x = r := by
      intro i hi
      rw [hI_eq] at hi
      rcases Finset.mem_insert.mp hi with hiu₁ | hiU
      · rw [hiu₁]
        have hmin_f : F u₁ ∈ N.minEdges := (Finset.mem_filter.mp hFu₁).1
        have hFcard : (F u₁).card = r := by rw [← hmin]; exact (Finset.mem_filter.mp hmin_f).2
        have hu₁in : u₁ ∈ F u₁ := (Finset.mem_filter.mp hFu₁).2
        have hd₀in : d₀ ∈ F u₁ := hapex _ hmin_f
        have hv_in : v ∈ F u₁ := by
          have hfg : (F u₁).erase d₀ ∈ N.linkStar d₀ u₁ :=
            Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨F u₁, Finset.mem_filter.mpr ⟨hmin_f, hd₀in⟩, rfl⟩,
              Finset.mem_erase.mpr ⟨hu₁d₀, hu₁in⟩⟩
          exact Finset.mem_of_mem_erase (Finset.mem_filter.mp ((Finset.mem_filter.mp hu₁_sink).2 hfg)).2
        have hsub : E u₁ ⊆ H.ground :=
          Finset.sdiff_subset_sdiff (N.subset_ground _ (Finset.mem_filter.mp hmin_f).1) (Finset.Subset.refl _)
        have hcardE : (E u₁).card = r - 1 := by
          simp only [E, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hu₁in, hFcard]
        have hvE : v ∈ E u₁ := Finset.mem_sdiff.mpr ⟨hv_in, Finset.notMem_singleton.mpr hv_neu₁⟩
        have hsumE : ∑ x ∈ E u₁, y x = r := by
          simp only [y, Finset.sum_add_distrib]
          have h1 : ∑ x ∈ E u₁, (if x ∈ H.ground then 1 else 0) = (E u₁).card := by
            calc _ = ∑ _x ∈ E u₁, 1 := Finset.sum_congr rfl fun x hx => if_pos (hsub hx)
              _ = (E u₁).card := by simp
          have h2 : ∑ x ∈ E u₁, (if x = v then 1 else 0) = 1 := by simp [hvE]
          rw [h1, h2, hcardE]; omega
        exact ⟨Finset.mem_sdiff.mpr ⟨hd₀in, Finset.notMem_singleton.mpr hu₁d₀.symm⟩, hsub, hsumE⟩
      · have hmin_f : F i ∈ N.minEdges := (Finset.mem_filter.mp (hFj i hiU).1).1
        have hFcard : (F i).card = r := by rw [← hmin]; exact (Finset.mem_filter.mp hmin_f).2
        have hd₀in : d₀ ∈ F i := hapex _ hmin_f
        have hu₁_ni : u₁ ∉ F i := hu₁_nFj i hiU
        have hEeq : E i = F i := Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_right.mpr hu₁_ni)
        have hsub : E i ⊆ H.ground :=
          Finset.sdiff_subset_sdiff (N.subset_ground _ (Finset.mem_filter.mp hmin_f).1) (Finset.Subset.refl _)
        have hsumE : ∑ x ∈ E i, y x = r := by
          simp only [y, Finset.sum_add_distrib]
          have h1 : ∑ x ∈ E i, (if x ∈ H.ground then 1 else 0) = (E i).card := by
            calc _ = ∑ _x ∈ E i, 1 := Finset.sum_congr rfl fun x hx => if_pos (hsub hx)
              _ = (E i).card := by simp
          have h2 : ∑ x ∈ E i, (if x = v then 1 else 0) = 0 := by
            rw [hEeq]; simp [(hFj i hiU).2]
          rw [h1, h2, hEeq, hFcard, add_zero]
        exact ⟨hEeq ▸ hd₀in, hsub, hsumE⟩
    -- Define cost c' x := |{i ∈ I : x ∈ E i}| - (if x = d₀ then 1 else 0)
    let c' : α → ℕ := fun x => (I.filter (fun i => x ∈ E i)).card - if x = d₀ then 1 else 0
    have hc'd₀ : c' d₀ = s - 2 := by
      have hfilt : I.filter (fun i => d₀ ∈ E i) = I :=
        Finset.filter_eq_self.mpr fun i hi => (hE_props i hi).1
      simp only [c', hfilt, ↓reduceIte, hIcard]; omega
    have hc'_pos : ∀ x ∈ H.ground, x ≠ d₀ → 1 ≤ c' x := by
      intro x hxH hxd₀
      simp only [c', hxd₀, ↓reduceIte, Nat.sub_zero]
      refine Finset.one_le_card.mpr ?_
      have hxG : x ∈ N.ground := (Finset.mem_sdiff.mp hxH).1
      have hxu₁ : x ≠ u₁ := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hxH).2
      have hxW : x ∈ W := Finset.mem_erase.mpr ⟨hxd₀, hxG⟩
      by_cases hxu₂ : x = u₂
      · subst hxu₂
        exact ⟨i₀, Finset.mem_filter.mpr ⟨hi₀,
          Finset.mem_sdiff.mpr ⟨hu₂Fi₀, Finset.notMem_singleton.mpr hu₁₂.symm⟩⟩⟩
      · by_cases hxU₁ : x ∈ U₁
        · have hxI : x ∈ I := Finset.mem_erase.mpr ⟨hxu₂, hxU₁⟩
          have hxUrem : x ∈ U₁ \ ({u₁, u₂} : Finset α) :=
            Finset.mem_sdiff.mpr ⟨hxU₁, by simp [hxu₁, hxu₂]⟩
          have hxinF : x ∈ F x := (Finset.mem_filter.mp (hFj x hxUrem).1).2
          exact ⟨x, Finset.mem_filter.mpr ⟨hxI,
            Finset.mem_sdiff.mpr ⟨hxinF, Finset.notMem_singleton.mpr hxu₁⟩⟩⟩
        · have hxX : x ∈ X := Finset.mem_sdiff.mpr ⟨hxW, hxU₁⟩
          have hsx2 : 2 ≤ (N.sinkSet d₀ x).card := by have := hsink_ge x hxX; omega
          have hex_i : ∃ i ∈ N.sinkSet d₀ x, i ≠ u₂ := by
            have hne_er : ((N.sinkSet d₀ x).erase u₂).Nonempty := Finset.card_pos.mp (by
              have hle := Finset.card_erase_le (s := N.sinkSet d₀ x) (a := u₂)
              by_cases hu2m : u₂ ∈ N.sinkSet d₀ x
              · rw [Finset.card_erase_of_mem hu2m]; omega
              · rw [Finset.erase_eq_of_notMem hu2m]; omega)
            rcases hne_er with ⟨i, hi⟩
            exact ⟨i, Finset.mem_of_mem_erase hi, (Finset.mem_erase.mp hi).1⟩
          rcases hex_i with ⟨i, hi_sink, hi_neu₂⟩
          have hiI : i ∈ I := Finset.mem_erase.mpr ⟨hi_neu₂, (Finset.mem_filter.mp hi_sink).1⟩
          have hi_in_Fi : F i ∈ N.minEdgeStar i := by
            rw [hI_eq] at hiI
            rcases Finset.mem_insert.mp hiI with rfl | hiU
            · exact hFu₁
            · exact (hFj i hiU).1
          have hiW : i ∈ W := hU₁_subW (Finset.mem_filter.mp hi_sink).1
          have hid₀ : i ≠ d₀ := (Finset.mem_erase.mp hiW).1
          have hfi : (F i).erase d₀ ∈ N.linkStar d₀ i :=
            Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨F i,
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi_in_Fi).1, hapex _ (Finset.mem_filter.mp hi_in_Fi).1⟩, rfl⟩,
              Finset.mem_erase.mpr ⟨hid₀, (Finset.mem_filter.mp hi_in_Fi).2⟩⟩
          have hxFi : x ∈ F i := Finset.mem_of_mem_erase
            (Finset.mem_filter.mp ((Finset.mem_filter.mp hi_sink).2 hfi)).2
          exact ⟨i, Finset.mem_filter.mpr ⟨hiI,
            Finset.mem_sdiff.mpr ⟨hxFi, Finset.notMem_singleton.mpr hxu₁⟩⟩⟩
    -- Every 1-cover y1 of H has ∑ x ∈ H.ground, c' x * y1 x ≥ s - 1
    have htau1_ge : ((s - 1 : ℕ) : ENat) ≤ H.tauWeighted 1 c' := by
      refine le_iInf fun y1 => le_iInf fun hy1 => ?_
      suffices hnat : s - 1 ≤ ∑ x ∈ H.ground, c' x * y1 x by exact_mod_cast hnat
      let T := H.ground.filter (fun x => 1 ≤ y1 x)
      have hTcov : H.IsCover T := by
        refine ⟨Finset.filter_subset _ _, ?_⟩
        intro e he
        have hge := hy1 e he
        by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
        have h0 : ∑ x ∈ e, y1 x = 0 := Finset.sum_eq_zero fun x hx => by
          by_contra hne0
          have hxT : x ∈ T := Finset.mem_filter.mpr ⟨H.subset_ground e he hx, Nat.pos_of_ne_zero hne0⟩
          have : x ∈ T ∩ e := Finset.mem_inter.mpr ⟨hxT, hx⟩
          rw [h] at this; exact Finset.notMem_empty x this
        omega
      have hc'T_le : ∑ x ∈ T, c' x ≤ ∑ x ∈ H.ground, c' x * y1 x := by
        calc ∑ x ∈ T, c' x
            ≤ ∑ x ∈ T, c' x * y1 x := Finset.sum_le_sum fun x hx =>
                Nat.le_mul_of_pos_right _ (Finset.mem_filter.mp hx).2
          _ ≤ ∑ x ∈ H.ground, c' x * y1 x := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      suffices hT_ge : s - 1 ≤ ∑ x ∈ T, c' x by omega
      by_cases hd₀T : d₀ ∈ T
      · -- T hits some e \ {u₁} for e ∈ N₀.edges at x ≠ d₀
        rcases hN₀_ne with ⟨e₀, he₀⟩
        rcases Clutter.exists_minimalize_subset (S := N.edges.image (fun f => f \ {u₁}))
          (Finset.mem_image.mpr ⟨e₀, (Finset.mem_filter.mp he₀).1, rfl⟩) with ⟨e', he'H, he'sub⟩
        rcases hTcov.2 e' he'H with ⟨x, hx⟩
        rw [Finset.mem_inter] at hx
        have hxd₀ : x ≠ d₀ := fun h =>
          Finset.disjoint_singleton_right.mp (Finset.mem_filter.mp he₀).2
            (h ▸ (Finset.mem_sdiff.mp (he'sub hx.2)).1)
        have hsub2 : ({d₀, x} : Finset α) ⊆ T := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hd₀T
          · rw [Finset.mem_singleton.mp hz']; exact hx.1
        have hsum2 : c' d₀ + c' x ≤ ∑ z ∈ T, c' z := by
          calc c' d₀ + c' x = ∑ z ∈ ({d₀, x} : Finset α), c' z := (Finset.sum_pair hxd₀.symm).symm
            _ ≤ ∑ z ∈ T, c' z := Finset.sum_le_sum_of_subset hsub2
        have hcx := hc'_pos x (hTcov.1 hx.1) hxd₀
        omega
      · -- d₀ ∉ T: T hits every E i (i ∈ I)
        have hsum_eq : ∑ x ∈ T, c' x = ∑ i ∈ I, (T ∩ E i).card := by
          calc ∑ x ∈ T, c' x
              = ∑ x ∈ T, (I.filter (fun i => x ∈ E i)).card := by
                refine Finset.sum_congr rfl fun x hx => ?_
                have hxd₀ : x ≠ d₀ := fun h => hd₀T (h ▸ hx)
                simp [c', hxd₀]
            _ = ∑ x ∈ T, ∑ i ∈ I, if x ∈ E i then 1 else 0 := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            _ = ∑ i ∈ I, ∑ x ∈ T, if x ∈ E i then 1 else 0 := Finset.sum_comm
            _ = ∑ i ∈ I, (T ∩ E i).card := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
                have hfilt : T.filter (fun x => x ∈ E i) = T ∩ E i := by ext x; simp
                rw [hfilt]
        rw [hsum_eq, ← hIcard]
        calc I.card = ∑ _i ∈ I, 1 := by simp
          _ ≤ ∑ i ∈ I, (T ∩ E i).card := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hFiE : F i ∈ N.edges := by
                rw [hI_eq] at hi
                rcases Finset.mem_insert.mp hi with rfl | hiU
                · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hFu₁).1).1
                · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hFj i hiU).1).1).1
              rcases Clutter.exists_minimalize_subset (S := N.edges.image (fun f => f \ {u₁}))
                (Finset.mem_image.mpr ⟨F i, hFiE, rfl⟩) with ⟨e', he'H, he'sub⟩
              rcases hTcov.2 e' he'H with ⟨x, hx⟩
              rw [Finset.mem_inter] at hx
              exact Finset.one_le_card.mpr ⟨x, Finset.mem_inter.mpr ⟨hx.1, he'sub hx.2⟩⟩
    -- Compute c' · y = r * (s - 1) - 1 < r * (s - 1) ≤ H.tauWeighted r c', contradiction!
    have hd₀_H : d₀ ∈ H.ground := Finset.mem_sdiff.mpr ⟨hd₀, Finset.notMem_singleton.mpr hu₁d₀.symm⟩
    have hyd₀ : y d₀ = 1 := by simp [y, hd₀_H, hvd₀.symm]
    have hdot_eq : ∑ x ∈ H.ground, c' x * y x + 1 = r * (s - 1) := by
      have h1 : ∀ x ∈ H.ground, c' x * y x + (if x = d₀ then 1 else 0) =
          (I.filter (fun i => x ∈ E i)).card * y x := by
        intro x _
        by_cases hxd₀ : x = d₀
        · rw [hxd₀]
          have hfilt : I.filter (fun i => d₀ ∈ E i) = I :=
            Finset.filter_eq_self.mpr fun i hi => (hE_props i hi).1
          simp only [c', hfilt, ↓reduceIte, hyd₀, mul_one, hIcard]
          omega
        · simp [c', hxd₀]
      have hsum1 : (∑ x ∈ H.ground, c' x * y x) + 1 =
          ∑ x ∈ H.ground, (I.filter (fun i => x ∈ E i)).card * y x := by
        have hadd : (∑ x ∈ H.ground, c' x * y x) + (∑ x ∈ H.ground, if x = d₀ then 1 else 0) =
            ∑ x ∈ H.ground, (c' x * y x + if x = d₀ then 1 else 0) :=
          (Finset.sum_add_distrib).symm
        have hd₀1 : (∑ x ∈ H.ground, if x = d₀ then 1 else 0) = 1 := by simp [hd₀_H]
        rw [← hd₀1, hadd]
        exact Finset.sum_congr rfl h1
      rw [hsum1]
      calc ∑ x ∈ H.ground, (I.filter (fun i => x ∈ E i)).card * y x
          = ∑ x ∈ H.ground, ∑ i ∈ I, if x ∈ E i then y x else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        _ = ∑ i ∈ I, ∑ x ∈ H.ground, if x ∈ E i then y x else 0 := Finset.sum_comm
        _ = ∑ i ∈ I, ∑ x ∈ E i, y x := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext x; simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun hx => ⟨(hE_props i hi).2.1 hx, hx⟩⟩
        _ = ∑ _i ∈ I, r := Finset.sum_congr rfl fun i hi => (hE_props i hi).2.2
        _ = r * (s - 1) := by rw [Finset.sum_const, smul_eq_mul, hIcard, mul_comm]
    have htau_r_le : H.tauWeighted r c' ≤ ((∑ x ∈ H.ground, c' x * y x : ℕ) : ENat) :=
      iInf₂_le y hy_cov
    have htau_r_ge : ((r * (s - 1) : ℕ) : ENat) ≤ H.tauWeighted r c' := by
      rw [hH_ideal c']
      calc ((r * (s - 1) : ℕ) : ENat) = (r : ENat) * ((s - 1 : ℕ) : ENat) := by push_cast; rfl
        _ ≤ (r : ENat) * H.tauWeighted 1 c' := mul_le_mul_of_nonneg_left htau1_ge (Nat.cast_nonneg _)
    have hle_enat : ((r * (s - 1) : ℕ) : ENat) ≤ ((∑ x ∈ H.ground, c' x * y x : ℕ) : ENat) :=
      le_trans htau_r_ge htau_r_le
    have hle_nat : r * (s - 1) ≤ ∑ x ∈ H.ground, c' x * y x := by exact_mod_cast hle_enat
    omega
  -- Helper: for any j ∈ U₁ \ {u₁, u₂}, there exists an r-edge in minEdgeStar j avoiding v
  have hex_avoid : ∀ j ∈ U₁ \ ({u₁, u₂} : Finset α), ∃ Fj ∈ N.minEdgeStar j, v ∉ Fj := by
    intro j hj
    have hjU₁ : j ∈ U₁ := (Finset.mem_sdiff.mp hj).1
    have hj_nsink : j ∉ N.sinkSet d₀ v := by
      rw [hsink_eq]; exact (Finset.mem_sdiff.mp hj).2
    have hnsub : ¬ (N.linkStar d₀ j ⊆ N.linkStar d₀ v) := fun h =>
      hj_nsink (Finset.mem_filter.mpr ⟨hjU₁, h⟩)
    rcases Finset.not_subset.mp hnsub with ⟨f, hfj, hfv⟩
    rcases Finset.mem_filter.mp hfj with ⟨hfH, hjf⟩
    have hv_nf : v ∉ f := fun h => hfv (Finset.mem_filter.mpr ⟨hfH, h⟩)
    have ⟨_, _, hmin_ins, _⟩ := linkClutter_mem_contract (by omega) hmin hfH
    refine ⟨insert d₀ f, Finset.mem_filter.mpr ⟨hmin_ins, Finset.mem_insert_of_mem hjf⟩, ?_⟩
    simp [Finset.mem_insert, hvd₀, hv_nf]
  constructor
  · rw [Finset.disjoint_left]
    intro fStar hf1 hf2
    let F : α → Finset α := fun j =>
      if hj : j ∈ U₁ \ ({u₁, u₂} : Finset α) then Classical.choose (hex_avoid j hj) else fStar
    have hFu₁ : F u₁ ∈ N.minEdgeStar u₁ := by
      have hu₁_nrem : u₁ ∉ U₁ \ ({u₁, u₂} : Finset α) := by simp
      simp [F, hu₁_nrem, hf1]
    have hFj : ∀ j ∈ U₁ \ ({u₁, u₂} : Finset α), F j ∈ N.minEdgeStar j ∧ v ∉ F j := fun j hj => by
      simp only [F, hj, ↓reduceDIte]; exact Classical.choose_spec (hex_avoid j hj)
    have hu₂_in : u₂ ∈ F u₁ := by
      have hu₁_nrem : u₁ ∉ U₁ \ ({u₁, u₂} : Finset α) := by simp
      simp [F, hu₁_nrem, (Finset.mem_filter.mp hf2).2]
    exact hcontra_of_family F hFu₁ hFj ⟨u₁, Finset.mem_erase.mpr ⟨hu₁₂, hu₁U₁⟩, hu₂_in⟩
  · intro j₀ hj₀ Fj₀ hFj₀ hv_nFj₀ hu₂Fj₀
    rcases hcovmin u₁ hu₁G with ⟨Fu₁, hFu₁_min, hu₁_in⟩
    let F : α → Finset α := fun j =>
      if j = j₀ then Fj₀
      else if hj : j ∈ U₁ \ ({u₁, u₂} : Finset α) then Classical.choose (hex_avoid j hj)
      else Fu₁
    have hu₁_nej₀ : u₁ ≠ j₀ := fun h => by
      have := (Finset.mem_sdiff.mp hj₀).2; subst h; simp at this
    have hu₁_nrem : u₁ ∉ U₁ \ ({u₁, u₂} : Finset α) := by simp
    have hFu₁ : F u₁ ∈ N.minEdgeStar u₁ := by
      simp only [F, hu₁_nej₀, hu₁_nrem, ↓reduceIte, ↓reduceDIte]
      exact Finset.mem_filter.mpr ⟨hFu₁_min, hu₁_in⟩
    have hFj : ∀ j ∈ U₁ \ ({u₁, u₂} : Finset α), F j ∈ N.minEdgeStar j ∧ v ∉ F j := by
      intro j hj
      by_cases hjj₀ : j = j₀
      · subst hjj₀; simp [F, hFj₀, hv_nFj₀]
      · simp only [F, hjj₀, hj, ↓reduceIte, ↓reduceDIte]
        exact Classical.choose_spec (hex_avoid j hj)
    have hj₀I : j₀ ∈ U₁.erase u₂ := Finset.mem_erase.mpr
      ⟨fun h => (Finset.mem_sdiff.mp hj₀).2 (by simp [h]), (Finset.mem_sdiff.mp hj₀).1⟩
    exact hcontra_of_family F hFu₁ hFj ⟨j₀, hj₀I, by simp [F, hu₂Fj₀]⟩

/-! ### Lemma 4.4 (`lem:allr-tools`) -/

set_option maxHeartbeats 800000 in
/-- Lemma 4.4 (`lem:allr-tools`): All-rank co-star disjointness, weighted-cover certificate,
all-even-`r` maximum-order parity exclusion, and repeated-block coupling. -/
theorem lemma_4_4_proved (hL22 : Lemma22Poly α) (hL23Jk : Lemma23Jk)
    (hL24 : Lemma24BasicMM α)
    (r : ℕ) (hr : 4 ≤ r) (N : Clutter α)
    (hmm : N.IsMinorMinimalNonRIdeal r) (hmin : N.minEdgeSize = r)
    (d₀ : α) (hd₀ : d₀ ∈ N.ground) (hapex : ∀ h ∈ N.minEdges, d₀ ∈ h) :
    let W := N.ground.erase d₀
    let N₀ := N.delete {d₀}
    let U₁ := N.commonApexU1 d₀
    let X := W \ U₁
    let s := U₁.card
    let V₂ := X.filter (fun x => (N.sinkSet d₀ x).card = 2)
    (∀ v ∈ V₂, ∀ u₁ u₂ : α, u₁ ≠ u₂ → N.sinkSet d₀ v = {u₁, u₂} →
      Disjoint (N.minEdgeStar u₁) (N.minEdgeStar u₂) ∧
      ∀ j ∈ U₁ \ ({u₁, u₂} : Finset α), ∀ Fj ∈ N.minEdgeStar j, v ∉ Fj →
        u₁ ∉ Fj ∧ u₂ ∉ Fj) ∧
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
    (Even r →
      (s = r - 1 → V₂.Nonempty →
        (∀ u ∈ U₁, (N.minEdgeStar u).card = 1) →
        (∀ x ∈ X, Even (N.sinkSet d₀ x).card) → False) ∧
      (N.ground.card = (r - 1).choose 2 + r → False)) ∧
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
    (s = r - 1 → 4 ≤ s → 3 ≤ (N₀.contract U₁).tau) := by
  dsimp only
  set W := N.ground.erase d₀
  set N₀ := N.delete {d₀}
  set U₁ := N.commonApexU1 d₀
  set X := W \ U₁
  set s := U₁.card
  set V₂ := X.filter (fun x => (N.sinkSet d₀ x).card = 2)
  have hr3 : 3 ≤ r := by omega
  have h41 := theorem_4_1_proved hL22 hL23Jk hL24 r hr3 N hmm hmin d₀ hd₀ hapex
  rcases h41 with ⟨hN₀_ne, hΔ1, _, Bset0, lam0, hlam0, hsum_lam0, hdeg_W0, _, hBcard_ge0,
    _, _, _, hU₁_ne, _, hB_U₁0, hB_le_U₁0, hU₁_le, hsink_ge, hNG_le, hrank_ineq, _, hr6, _, _, _, _, _⟩
  have hU₁_subW : U₁ ⊆ W := Finset.filter_subset _ _
  -- Part (1): Co-star disjointness (both sides via u₁ ↔ u₂ symmetry)
  have hpart1 : ∀ v ∈ V₂, ∀ u₁ u₂ : α, u₁ ≠ u₂ → N.sinkSet d₀ v = {u₁, u₂} →
      Disjoint (N.minEdgeStar u₁) (N.minEdgeStar u₂) ∧
      ∀ j ∈ U₁ \ ({u₁, u₂} : Finset α), ∀ Fj ∈ N.minEdgeStar j, v ∉ Fj →
        u₁ ∉ Fj ∧ u₂ ∉ Fj := by
    intro v hvV₂ u₁ u₂ hu₁₂ hsink_eq
    have hvX : v ∈ X := (Finset.mem_filter.mp hvV₂).1
    have hside1 := costar_disjoint_one_side hL22 hL23Jk hL24 hr hmm hmin hd₀ hapex hvX hu₁₂ hsink_eq
    have hsink_swap : N.sinkSet d₀ v = {u₂, u₁} := by rw [hsink_eq, Finset.pair_comm]
    have hside2 := costar_disjoint_one_side hL22 hL23Jk hL24 hr hmm hmin hd₀ hapex hvX hu₁₂.symm hsink_swap
    refine ⟨hside1.1, fun j hj Fj hFj hvn => ?_⟩
    have hj_swap : j ∈ U₁ \ ({u₂, u₁} : Finset α) := by rwa [Finset.pair_comm]
    exact ⟨hside2.2 j hj_swap Fj hFj hvn, hside1.2 j hj Fj hFj hvn⟩
  -- Part (2): Weighted-cover certificate
  have hpart2 : ∀ v ∈ V₂, ∀ u₁ u₂ : α, u₁ ≠ u₂ → N.sinkSet d₀ v = {u₁, u₂} →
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
          (∀ ℓ ∈ U₁, (T ∩ F ℓ).card = 1) ∧ (∑ x ∈ T, k x) = s) := by
    intro v hvV₂ u₁ u₂ hu₁₂ hsink_eq F hF hF_av
    dsimp only
    set k : α → ℕ := fun x => (U₁.filter (fun ℓ => x ∈ F ℓ)).card
    set H := N.contract {u₁}
    set y : α → ℕ := fun x => (if x ∈ H.ground then 1 else 0) + (if x = v then 1 else 0)
    set c : α → ℕ := fun x => k x + if x ∈ U₁.erase u₁ then 1 else 0
    have hvX : v ∈ X := (Finset.mem_filter.mp hvV₂).1
    have hv_nU₁ : v ∉ U₁ := (Finset.mem_sdiff.mp hvX).2
    have hvd₀ : v ≠ d₀ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hvX).1).1
    have hu₁_sink : u₁ ∈ N.sinkSet d₀ v := by rw [hsink_eq]; simp
    have hu₂_sink : u₂ ∈ N.sinkSet d₀ v := by rw [hsink_eq]; simp
    have hu₁U₁ : u₁ ∈ U₁ := (Finset.mem_filter.mp hu₁_sink).1
    have hu₂U₁ : u₂ ∈ U₁ := (Finset.mem_filter.mp hu₂_sink).1
    have hu₁d₀ : u₁ ≠ d₀ := (Finset.mem_erase.mp (hU₁_subW hu₁U₁)).1
    have hu₂d₀ : u₂ ≠ d₀ := (Finset.mem_erase.mp (hU₁_subW hu₂U₁)).1
    have hv_neu₁ : v ≠ u₁ := fun h => hv_nU₁ (h ▸ hu₁U₁)
    have hy_cov : H.IsRCover r y := contract_u1_rCover hr3 hmin hapex hv_neu₁ hu₁_sink
    refine ⟨hy_cov, ?_⟩
    intro t μ hμ hsum1 hdom_r
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hdom : ∀ x ∈ H.ground, (∑ T ∈ t, if x ∈ T then μ T else 0) ≤ (y x : ℝ) / (r : ℝ) := by
      intro x hx; exact (le_div_iff₀ hrpos).mpr (by linarith [hdom_r x hx])
    have ⟨hdisj12, havoid12⟩ := hpart1 v hvV₂ u₁ u₂ hu₁₂ hsink_eq
    -- Key incidence facts for F_ℓ (ℓ ∈ U₁):
    have hF_min : ∀ ℓ ∈ U₁, F ℓ ∈ N.minEdges ∧ ℓ ∈ F ℓ ∧ d₀ ∈ F ℓ ∧ (F ℓ).card = r := by
      intro ℓ hℓ
      have h1 := Finset.mem_filter.mp (hF ℓ hℓ)
      exact ⟨h1.1, h1.2, hapex _ h1.1, by rw [← hmin]; exact (Finset.mem_filter.mp h1.1).2⟩
    have hv_in_Fu₁ : v ∈ F u₁ := by
      have hfg : (F u₁).erase d₀ ∈ N.linkStar d₀ u₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨F u₁, Finset.mem_filter.mpr ⟨(hF_min u₁ hu₁U₁).1, (hF_min u₁ hu₁U₁).2.2.1⟩, rfl⟩,
          Finset.mem_erase.mpr ⟨hu₁d₀, (hF_min u₁ hu₁U₁).2.1⟩⟩
      exact Finset.mem_of_mem_erase (Finset.mem_filter.mp ((Finset.mem_filter.mp hu₁_sink).2 hfg)).2
    have hv_in_Fu₂ : v ∈ F u₂ := by
      have hfg : (F u₂).erase d₀ ∈ N.linkStar d₀ u₂ :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨F u₂, Finset.mem_filter.mpr ⟨(hF_min u₂ hu₂U₁).1, (hF_min u₂ hu₂U₁).2.2.1⟩, rfl⟩,
          Finset.mem_erase.mpr ⟨hu₂d₀, (hF_min u₂ hu₂U₁).2.1⟩⟩
      exact Finset.mem_of_mem_erase (Finset.mem_filter.mp ((Finset.mem_filter.mp hu₂_sink).2 hfg)).2
    have hu₁_nF : ∀ ℓ ∈ U₁.erase u₁, u₁ ∉ F ℓ := by
      intro ℓ hℓ
      rcases Finset.mem_erase.mp hℓ with ⟨hℓ1, hℓU⟩
      by_cases hℓ2 : ℓ = u₂
      · rw [hℓ2]; intro hu₁F
        exact Finset.disjoint_left.mp hdisj12
          (Finset.mem_filter.mpr ⟨(hF_min u₂ hu₂U₁).1, hu₁F⟩) (hF u₂ hu₂U₁)
      · have hℓrem : ℓ ∈ U₁ \ ({u₁, u₂} : Finset α) := Finset.mem_sdiff.mpr ⟨hℓU, by simp [hℓ1, hℓ2]⟩
        exact (havoid12 ℓ hℓrem (F ℓ) (hF ℓ hℓU) (hF_av ℓ hℓrem)).1
    have hu₂_nF : ∀ ℓ ∈ U₁.erase u₂, u₂ ∉ F ℓ := by
      intro ℓ hℓ
      rcases Finset.mem_erase.mp hℓ with ⟨hℓ2, hℓU⟩
      by_cases hℓ1 : ℓ = u₁
      · rw [hℓ1]; intro hu₂F
        exact Finset.disjoint_left.mp hdisj12 (hF u₁ hu₁U₁)
          (Finset.mem_filter.mpr ⟨(hF_min u₁ hu₁U₁).1, hu₂F⟩)
      · have hℓrem : ℓ ∈ U₁ \ ({u₁, u₂} : Finset α) := Finset.mem_sdiff.mpr ⟨hℓU, by simp [hℓ1, hℓ2]⟩
        exact (havoid12 ℓ hℓrem (F ℓ) (hF ℓ hℓU) (hF_av ℓ hℓrem)).2
    -- Values of k d₀, k u₂, c d₀, c u₂
    have hkd₀ : k d₀ = s := by
      simp only [k]; rw [Finset.filter_eq_self.mpr fun ℓ hℓ => (hF_min ℓ hℓ).2.2.1]
    have hku₂ : k u₂ = 1 := by
      have hfilt : U₁.filter (fun ℓ => u₂ ∈ F ℓ) = {u₂} := by
        ext ℓ; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hℓU, hu₂in⟩
          by_contra hne; exact hu₂_nF ℓ (Finset.mem_erase.mpr ⟨hne, hℓU⟩) hu₂in
        · intro h; rw [h]; exact ⟨hu₂U₁, (hF_min u₂ hu₂U₁).2.1⟩
      simp [k, hfilt]
    have hc_T₀ : ∑ x ∈ ({d₀, u₂} : Finset α), c x = s + 2 := by
      rw [Finset.sum_pair hu₂d₀.symm]
      have hd₀_nU : d₀ ∉ U₁.erase u₁ := fun h => (Finset.mem_erase.mp (hU₁_subW (Finset.mem_of_mem_erase h))).1 rfl
      have hu₂_inU : u₂ ∈ U₁.erase u₁ := Finset.mem_erase.mpr ⟨hu₁₂.symm, hu₂U₁⟩
      simp only [c, hkd₀, hku₂, hd₀_nU, hu₂_inU, ↓reduceIte, add_zero]
    -- Projected edges E_ℓ := F ℓ \ {u₁}: y(E_ℓ) = r for ℓ ∈ U₁.erase u₂, and y(E_{u₂}) = r + 1
    have hE_y : ∀ ℓ ∈ U₁,
        (F ℓ \ {u₁}) ⊆ H.ground ∧
        ∑ x ∈ F ℓ \ {u₁}, y x = if ℓ = u₂ then r + 1 else r := by
      intro ℓ hℓ
      have hsub : F ℓ \ {u₁} ⊆ H.ground :=
        Finset.sdiff_subset_sdiff (N.subset_ground _ (Finset.mem_filter.mp (hF_min ℓ hℓ).1).1) (Finset.Subset.refl _)
      refine ⟨hsub, ?_⟩
      simp only [y, Finset.sum_add_distrib]
      have h1 : ∑ x ∈ F ℓ \ {u₁}, (if x ∈ H.ground then 1 else 0) = (F ℓ \ {u₁}).card := by
        calc _ = ∑ _x ∈ F ℓ \ {u₁}, 1 := Finset.sum_congr rfl fun x hx => if_pos (hsub hx)
          _ = (F ℓ \ {u₁}).card := by simp
      rw [h1]
      by_cases hℓ2 : ℓ = u₂
      · rw [hℓ2, if_pos rfl]
        have hu₁n := hu₁_nF u₂ (Finset.mem_erase.mpr ⟨hu₁₂.symm, hu₂U₁⟩)
        rw [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_right.mpr hu₁n)]
        have h2 : ∑ x ∈ F u₂, (if x = v then 1 else 0) = 1 := by simp [hv_in_Fu₂]
        rw [h2, (hF_min u₂ hu₂U₁).2.2.2]
      · rw [if_neg hℓ2]
        by_cases hℓ1 : ℓ = u₁
        · rw [hℓ1]
          have hcard : (F u₁ \ {u₁}).card = r - 1 := by
            rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem (hF_min u₁ hu₁U₁).2.1,
              (hF_min u₁ hu₁U₁).2.2.2]
          have hvin : v ∈ F u₁ \ {u₁} := Finset.mem_sdiff.mpr ⟨hv_in_Fu₁, Finset.notMem_singleton.mpr hv_neu₁⟩
          have h2 : ∑ x ∈ F u₁ \ {u₁}, (if x = v then 1 else 0) = 1 := by simp [hvin]
          rw [hcard, h2]; omega
        · have hu₁n := hu₁_nF ℓ (Finset.mem_erase.mpr ⟨hℓ1, hℓ⟩)
          rw [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_right.mpr hu₁n)]
          have hℓrem : ℓ ∈ U₁ \ ({u₁, u₂} : Finset α) := Finset.mem_sdiff.mpr ⟨hℓ, by simp [hℓ1, hℓ2]⟩
          have h2 : ∑ x ∈ F ℓ, (if x = v then 1 else 0) = 0 := by simp [hF_av ℓ hℓrem]
          rw [h2, (hF_min ℓ hℓ).2.2.2, add_zero]
    -- For every ℓ ∈ U₁.erase u₂, F ℓ \ {u₁} contains an edge e_ℓ ∈ H.edges which is ALSO tight (since y(F ℓ \ {u₁}) = r)!
    have hE_tight : ∀ ℓ ∈ U₁.erase u₂,
        (∀ T ∈ t, (T ∩ (F ℓ \ {u₁})).card = 1) ∧
        (∀ x ∈ F ℓ \ {u₁}, (r : ℝ) * (∑ T ∈ t, if x ∈ T then μ T else 0) = (y x : ℝ)) := by
      intro ℓ hℓ
      have hℓU := Finset.mem_of_mem_erase hℓ
      have hℓne2 : ℓ ≠ u₂ := (Finset.mem_erase.mp hℓ).1
      rcases Clutter.exists_minimalize_subset (S := N.edges.image (fun f => f \ {u₁}))
        (Finset.mem_image.mpr ⟨F ℓ, (Finset.mem_filter.mp (hF_min ℓ hℓU).1).1, rfl⟩) with
        ⟨e', he'H, he'sub⟩
      have hy_full : ∑ x ∈ F ℓ \ {u₁}, y x = r := by simpa [hℓne2] using (hE_y ℓ hℓU).2
      have hy_e' : ∑ x ∈ e', y x = r := by
        have hge := hy_cov e' he'H
        have hle := Finset.sum_le_sum_of_subset he'sub (f := y)
        omega
      -- Since y x ≥ 1 for all x ∈ F ℓ \ {u₁} ⊆ H.ground, e' ⊆ F ℓ \ {u₁} with equal y-sum forces e' = F ℓ \ {u₁}!
      have he'_eq : e' = F ℓ \ {u₁} := by
        by_contra hne
        have hss : e' ⊂ F ℓ \ {u₁} := Finset.ssubset_iff_subset_ne.mpr ⟨he'sub, hne⟩
        rcases Finset.exists_of_ssubset hss with ⟨z, hzF, hzne'⟩
        have hyz : 1 ≤ y z := by
          have hzH := (hE_y ℓ hℓU).1 hzF
          simp [y, hzH]
        have hadd := Finset.add_sum_erase (F ℓ \ {u₁}) y hzF
        have hsub2 : e' ⊆ (F ℓ \ {u₁}).erase z := fun w hw =>
          Finset.mem_erase.mpr ⟨fun h => hzne' (h ▸ hw), he'sub hw⟩
        have hle2 := Finset.sum_le_sum_of_subset hsub2 (f := y)
        omega
      rw [← he'_eq]
      have hpt := Clutter.packing_tight_edge (by omega : 1 ≤ r) hμ hsum1 hdom he'H hy_e'
      refine ⟨hpt.1, fun x hx => ?_⟩
      have hx1 := hpt.2 x hx
      have hrne : (r : ℝ) ≠ 0 := ne_of_gt hrpos
      field_simp at hx1 ⊢
      linarith
    -- Every T ∈ t containing d₀ must equal {d₀, u₂}!
    have hd₀_in_Eu₁ : d₀ ∈ F u₁ \ {u₁} :=
      Finset.mem_sdiff.mpr ⟨(hF_min u₁ hu₁U₁).2.2.1, Finset.notMem_singleton.mpr hu₁d₀.symm⟩
    have hsat_d₀ : (r : ℝ) * (∑ T ∈ t, if d₀ ∈ T then μ T else 0) = 1 := by
      have h := (hE_tight u₁ (Finset.mem_erase.mpr ⟨hu₁₂, hu₁U₁⟩)).2 d₀ hd₀_in_Eu₁
      have hd₀H : d₀ ∈ H.ground := Finset.mem_sdiff.mpr ⟨hd₀, Finset.notMem_singleton.mpr hu₁d₀.symm⟩
      simpa [y, hd₀H, hvd₀.symm] using h
    have hTd₀_eq : ∀ T ∈ t, d₀ ∈ T → T = {d₀, u₂} := by
      intro T hT hd₀T
      -- T avoids every x ∈ H.ground \ {d₀, u₂} because x lies in some F ℓ \ {u₁} (ℓ ∈ U₁.erase u₂) together with d₀!
      have hTsub : T ⊆ {d₀, u₂} := by
        intro x hxT
        by_cases hxd₀ : x = d₀
        · subst hxd₀; exact Finset.mem_insert_self _ _
        · by_cases hxu₂ : x = u₂
          · subst hxu₂; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · exfalso
            -- Find ℓ ∈ U₁.erase u₂ with x ∈ F ℓ \ {u₁}
            have hxH : x ∈ H.ground := (hμ T hT).1.1.1 hxT
            have hxW : x ∈ W := Finset.mem_erase.mpr ⟨hxd₀, (Finset.mem_sdiff.mp hxH).1⟩
            have hxu₁ : x ≠ u₁ := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hxH).2
            have hex_ℓ : ∃ ℓ ∈ U₁.erase u₂, x ∈ F ℓ \ {u₁} := by
              by_cases hxU₁ : x ∈ U₁
              · exact ⟨x, Finset.mem_erase.mpr ⟨hxu₂, hxU₁⟩,
                  Finset.mem_sdiff.mpr ⟨(hF_min x hxU₁).2.1, Finset.notMem_singleton.mpr hxu₁⟩⟩
              · have hxX : x ∈ X := Finset.mem_sdiff.mpr ⟨hxW, hxU₁⟩
                have hsx2 : 2 ≤ (N.sinkSet d₀ x).card := by have := hsink_ge x hxX; omega
                have hne_er : ((N.sinkSet d₀ x).erase u₂).Nonempty := Finset.card_pos.mp (by
                  by_cases hu2m : u₂ ∈ N.sinkSet d₀ x
                  · rw [Finset.card_erase_of_mem hu2m]; omega
                  · rw [Finset.erase_eq_of_notMem hu2m]; omega)
                rcases hne_er with ⟨ℓ, hℓ⟩
                have hℓ_sink : ℓ ∈ N.sinkSet d₀ x := Finset.mem_of_mem_erase hℓ
                have hℓ_neu₂ : ℓ ≠ u₂ := (Finset.mem_erase.mp hℓ).1
                have hℓU₁ : ℓ ∈ U₁ := (Finset.mem_filter.mp hℓ_sink).1
                have hℓd₀ : ℓ ≠ d₀ := (Finset.mem_erase.mp (hU₁_subW hℓU₁)).1
                have hfℓ : (F ℓ).erase d₀ ∈ N.linkStar d₀ ℓ :=
                  Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨F ℓ,
                    Finset.mem_filter.mpr ⟨(hF_min ℓ hℓU₁).1, (hF_min ℓ hℓU₁).2.2.1⟩, rfl⟩,
                    Finset.mem_erase.mpr ⟨hℓd₀, (hF_min ℓ hℓU₁).2.1⟩⟩
                have hxFℓ : x ∈ F ℓ := Finset.mem_of_mem_erase
                  (Finset.mem_filter.mp ((Finset.mem_filter.mp hℓ_sink).2 hfℓ)).2
                exact ⟨ℓ, Finset.mem_erase.mpr ⟨hℓ_neu₂, hℓU₁⟩,
                  Finset.mem_sdiff.mpr ⟨hxFℓ, Finset.notMem_singleton.mpr hxu₁⟩⟩
            rcases hex_ℓ with ⟨ℓ, hℓ, hxEℓ⟩
            have hd₀Eℓ : d₀ ∈ F ℓ \ {u₁} :=
              Finset.mem_sdiff.mpr ⟨(hF_min ℓ (Finset.mem_of_mem_erase hℓ)).2.2.1,
                Finset.notMem_singleton.mpr hu₁d₀.symm⟩
            have h2 : ({d₀, x} : Finset α) ⊆ T ∩ (F ℓ \ {u₁}) := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact Finset.mem_inter.mpr ⟨hd₀T, hd₀Eℓ⟩
              · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_inter.mpr ⟨hxT, hxEℓ⟩
            have hle := Finset.card_le_card h2
            rw [Finset.card_pair (Ne.symm hxd₀), (hE_tight ℓ hℓ).1 T hT] at hle
            omega
      -- T cannot be {d₀} because N₀ is nonempty!
      have hu₂T : u₂ ∈ T := by
        by_contra hu₂nT
        rcases hN₀_ne with ⟨e₀, he₀⟩
        rcases Clutter.exists_minimalize_subset (S := N.edges.image (fun f => f \ {u₁}))
          (Finset.mem_image.mpr ⟨e₀, (Finset.mem_filter.mp he₀).1, rfl⟩) with ⟨e', he'H, he'sub⟩
        rcases (hμ T hT).1.1.2 e' he'H with ⟨x, hx⟩
        rw [Finset.mem_inter] at hx
        have hx2 := hTsub hx.1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
        rcases hx2 with rfl | rfl
        · exact Finset.disjoint_singleton_right.mp (Finset.mem_filter.mp he₀).2
            (Finset.mem_sdiff.mp (he'sub hx.2)).1
        · exact hu₂nT hx.1
      exact Finset.Subset.antisymm hTsub (by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hd₀T
        · rw [Finset.mem_singleton.mp hz']; exact hu₂T)
    -- Therefore {d₀, u₂} ∈ t and r * μ {d₀, u₂} = 1!
    have hT₀_mem : ({d₀, u₂} : Finset α) ∈ t := by
      by_contra hnot
      have h0 : (∑ T ∈ t, if d₀ ∈ T then μ T else 0) = 0 :=
        Finset.sum_eq_zero fun T hT => if_neg fun hd₀T => hnot (hTd₀_eq T hT hd₀T ▸ hT)
      rw [h0, mul_zero] at hsat_d₀; linarith
    have hT₀_wt : (r : ℝ) * μ {d₀, u₂} = 1 := by
      have hsum_s : (∑ T ∈ t, if d₀ ∈ T then μ T else 0) = μ {d₀, u₂} := by
        rw [Finset.sum_eq_single ({d₀, u₂} : Finset α)]
        · simp
        · intro T hT hne; exact if_neg fun hd₀T => hne (hTd₀_eq T hT hd₀T)
        · intro h; exact False.elim (h hT₀_mem)
      rwa [hsum_s] at hsat_d₀
    -- For every T ∈ t \ {{d₀, u₂}}, c(T) ≥ s, and c(T) = s forces all claimed properties!
    have hT_other : ∀ T ∈ t, T ≠ {d₀, u₂} →
        s ≤ ∑ x ∈ T, c x ∧
        ((∑ x ∈ T, c x) = s →
          T ⊆ X ∧ N.IsMinCover T ∧ (N₀.contract U₁).IsCover T ∧
          (∀ ℓ ∈ U₁, (T ∩ F ℓ).card = 1) ∧ (∑ x ∈ T, k x) = s) := by
      intro T hT hTne
      have hd₀_nT : d₀ ∉ T := fun hd => hTne (hTd₀_eq T hT hd)
      have hk_sum : ∑ x ∈ T, k x = ∑ ℓ ∈ U₁, (T ∩ F ℓ).card := by
        calc ∑ x ∈ T, k x
            = ∑ x ∈ T, ∑ ℓ ∈ U₁, if x ∈ F ℓ then 1 else 0 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          _ = ∑ ℓ ∈ U₁, ∑ x ∈ T, if x ∈ F ℓ then 1 else 0 := Finset.sum_comm
          _ = ∑ ℓ ∈ U₁, (T ∩ F ℓ).card := by
              refine Finset.sum_congr rfl fun ℓ _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
              have hfilt : T.filter (fun x => x ∈ F ℓ) = T ∩ F ℓ := by ext x; simp
              rw [hfilt]
      have hhit_all : ∀ ℓ ∈ U₁, 1 ≤ (T ∩ F ℓ).card := by
        intro ℓ hℓ
        have hTcovN : N.IsCover T := Clutter.isCover_of_contract (hμ T hT).1.1
        exact Finset.one_le_card.mpr (hTcovN.2 (F ℓ) (Finset.mem_filter.mp (hF_min ℓ hℓ).1).1)
      have hk_ge_s : s ≤ ∑ x ∈ T, k x := by
        rw [hk_sum]
        calc s = ∑ _ℓ ∈ U₁, 1 := by simp [s]
          _ ≤ ∑ ℓ ∈ U₁, (T ∩ F ℓ).card := Finset.sum_le_sum hhit_all
      have hc_split : ∑ x ∈ T, c x = (∑ x ∈ T, k x) + (T ∩ U₁.erase u₁).card := by
        simp only [c, Finset.sum_add_distrib]
        congr 1
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        have hfilt : T.filter (fun x => x ∈ U₁.erase u₁) = T ∩ U₁.erase u₁ := by ext x; simp
        rw [hfilt]
      refine ⟨by omega, fun hceq => ?_⟩
      have hk_eq_s : ∑ x ∈ T, k x = s := by omega
      have hTU_zero : (T ∩ U₁.erase u₁).card = 0 := by omega
      have hT_subX : T ⊆ X := by
        intro x hxT
        have hxH := (hμ T hT).1.1.1 hxT
        have hxd₀ : x ≠ d₀ := fun h => hd₀_nT (h ▸ hxT)
        have hxu₁ : x ≠ u₁ := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hxH).2
        have hxW : x ∈ W := Finset.mem_erase.mpr ⟨hxd₀, (Finset.mem_sdiff.mp hxH).1⟩
        refine Finset.mem_sdiff.mpr ⟨hxW, fun hxU₁ => ?_⟩
        have hmem : x ∈ T ∩ U₁.erase u₁ := Finset.mem_inter.mpr ⟨hxT, Finset.mem_erase.mpr ⟨hxu₁, hxU₁⟩⟩
        have hpos : 0 < (T ∩ U₁.erase u₁).card := Finset.card_pos.mpr ⟨x, hmem⟩
        omega
      have hTminN : N.IsMinCover T := Clutter.isMinCover_of_contract (hμ T hT).1
      have hTcov_N₀U₁ : (N₀.contract U₁).IsCover T := by
        refine ⟨?_, ?_⟩
        · intro x hxT
          have hxX := hT_subX hxT
          simp only [N₀, Clutter.delete, Clutter.contract, Finset.mem_sdiff, Finset.mem_singleton]
          exact ⟨⟨Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hxX).1,
            (Finset.mem_erase.mp (Finset.mem_sdiff.mp hxX).1).1⟩, (Finset.mem_sdiff.mp hxX).2⟩
        · intro e he
          rcases (Clutter.mem_minimalize.mp he).1 |> Finset.mem_image.mp with ⟨g, hgN₀, rfl⟩
          rcases hTminN.1.2 g (Finset.mem_filter.mp hgN₀).1 with ⟨x, hx⟩
          rw [Finset.mem_inter] at hx
          exact ⟨x, Finset.mem_inter.mpr ⟨hx.1, Finset.mem_sdiff.mpr ⟨hx.2, (Finset.mem_sdiff.mp (hT_subX hx.1)).2⟩⟩⟩
      have hT_exact_F : ∀ ℓ ∈ U₁, (T ∩ F ℓ).card = 1 := by
        intro ℓ hℓ
        have hdiff : ∑ ℓ' ∈ U₁, ((T ∩ F ℓ').card - 1) = 0 := by
          have h1 : ∑ ℓ' ∈ U₁, ((T ∩ F ℓ').card - 1 + 1) = ∑ ℓ' ∈ U₁, (T ∩ F ℓ').card :=
            Finset.sum_congr rfl fun ℓ' hℓ' => Nat.sub_add_cancel (hhit_all ℓ' hℓ')
          rw [Finset.sum_add_distrib] at h1
          simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
          omega
        have h0 := (Finset.sum_eq_zero_iff).mp hdiff ℓ hℓ
        have hge := hhit_all ℓ hℓ
        omega
      exact ⟨hT_subX, hTminN, hTcov_N₀U₁, hT_exact_F, hk_eq_s⟩
    -- Compute c · y = s * r + s and derive q_s ≥ r - s + 1!
    have hcy_eq : ∑ x ∈ H.ground, c x * y x = s * r + s := by
      have hsplit : ∑ x ∈ H.ground, c x * y x =
          (∑ x ∈ H.ground, k x * y x) + (∑ x ∈ H.ground, (if x ∈ U₁.erase u₁ then 1 else 0) * y x) := by
        simp only [c, add_mul, Finset.sum_add_distrib]
      have hk_dot : ∑ x ∈ H.ground, k x * y x = s * r + 1 := by
        calc ∑ x ∈ H.ground, k x * y x
            = ∑ x ∈ H.ground, ∑ ℓ ∈ U₁, if x ∈ F ℓ then y x else 0 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
          _ = ∑ ℓ ∈ U₁, ∑ x ∈ H.ground, if x ∈ F ℓ then y x else 0 := Finset.sum_comm
          _ = ∑ ℓ ∈ U₁, ∑ x ∈ F ℓ \ {u₁}, y x := by
              refine Finset.sum_congr rfl fun ℓ hℓ => ?_
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext x; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton]
              exact ⟨fun ⟨hxH, hxF⟩ => ⟨hxF, Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hxH).2⟩,
                fun ⟨hxF, hxu₁⟩ => ⟨Finset.mem_sdiff.mpr ⟨N.subset_ground _ (Finset.mem_filter.mp (hF_min ℓ hℓ).1).1 hxF, Finset.notMem_singleton.mpr hxu₁⟩, hxF⟩⟩
          _ = ∑ ℓ ∈ U₁, (if ℓ = u₂ then r + 1 else r) := Finset.sum_congr rfl fun ℓ hℓ => (hE_y ℓ hℓ).2
          _ = s * r + 1 := by
              rw [← Finset.add_sum_erase U₁ _ hu₂U₁, if_pos rfl]
              have hrest : ∑ ℓ ∈ U₁.erase u₂, (if ℓ = u₂ then r + 1 else r) = (s - 1) * r := by
                calc _ = ∑ _ℓ ∈ U₁.erase u₂, r := Finset.sum_congr rfl fun ℓ hℓ => if_neg (Finset.mem_erase.mp hℓ).1
                  _ = (U₁.erase u₂).card * r := by rw [Finset.sum_const, smul_eq_mul]
                  _ = (s - 1) * r := by rw [Finset.card_erase_of_mem hu₂U₁]
              rw [hrest]
              have h1 : 1 ≤ s := Finset.one_le_card.mpr hU₁_ne
              have hmul : r + (s - 1) * r = s * r := by
                calc r + (s - 1) * r = 1 * r + (s - 1) * r := by ring
                  _ = (1 + (s - 1)) * r := by rw [add_mul]
                  _ = s * r := by congr 1; omega
              omega
      have hU_dot : ∑ x ∈ H.ground, (if x ∈ U₁.erase u₁ then 1 else 0) * y x = s - 1 := by
        have hsubU : U₁.erase u₁ ⊆ H.ground := fun x hx =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase (hU₁_subW (Finset.mem_of_mem_erase hx)),
            Finset.notMem_singleton.mpr (Finset.mem_erase.mp hx).1⟩
        calc _ = ∑ x ∈ H.ground, if x ∈ U₁.erase u₁ then y x else 0 :=
              Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
          _ = ∑ x ∈ U₁.erase u₁, y x := by
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext x; simp only [Finset.mem_filter]
              exact ⟨fun h => h.2, fun hx => ⟨hsubU hx, hx⟩⟩
          _ = ∑ _x ∈ U₁.erase u₁, 1 := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have hxv : x ≠ v := fun h => hv_nU₁ (h ▸ Finset.mem_of_mem_erase hx)
              simp [y, hsubU hx, hxv]
          _ = s - 1 := by simp [Finset.card_erase_of_mem hu₁U₁, s]
      have h1 : 1 ≤ s := Finset.one_le_card.mpr hU₁_ne
      omega
    -- Inequality: s*r + s = c·y ≥ ∑ T ∈ t, (r * μ T) * c(T) ≥ (s+2)*1 + s*q_s + (s+1)*(r - 1 - q_s)
    set qs : ℝ := ∑ T ∈ t.filter (fun T => (∑ x ∈ T, c x) = s), (r : ℝ) * μ T
    have hupper : ∑ T ∈ t, (r : ℝ) * μ T * ((∑ x ∈ T, c x : ℕ) : ℝ) ≤ (s : ℝ) * (r : ℝ) + (s : ℝ) := by
      have hswap : ∑ T ∈ t, (r : ℝ) * μ T * ((∑ x ∈ T, c x : ℕ) : ℝ) =
          ∑ x ∈ H.ground, (c x : ℝ) * ((r : ℝ) * ∑ T ∈ t, if x ∈ T then μ T else 0) := by
        calc ∑ T ∈ t, (r : ℝ) * μ T * ((∑ x ∈ T, c x : ℕ) : ℝ)
            = ∑ T ∈ t, ∑ x ∈ H.ground, if x ∈ T then (c x : ℝ) * ((r : ℝ) * μ T) else 0 := by
              refine Finset.sum_congr rfl fun T hT => ?_
              push_cast [Finset.mul_sum]
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ (fun x _ => by ring)
              ext x; simp only [Finset.mem_filter]
              exact ⟨fun hx => ⟨(hμ T hT).1.1.1 hx, hx⟩, fun h => h.2⟩
          _ = ∑ x ∈ H.ground, ∑ T ∈ t, if x ∈ T then (c x : ℝ) * ((r : ℝ) * μ T) else 0 :=
              Finset.sum_comm
          _ = ∑ x ∈ H.ground, (c x : ℝ) * ((r : ℝ) * ∑ T ∈ t, if x ∈ T then μ T else 0) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
      rw [hswap]
      calc _ ≤ ∑ x ∈ H.ground, (c x : ℝ) * (y x : ℝ) :=
            Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hdom_r x hx) (Nat.cast_nonneg _)
        _ = (s : ℝ) * (r : ℝ) + (s : ℝ) := by exact_mod_cast hcy_eq
    have hlower : ((s : ℝ) + 2) + (s : ℝ) * qs + ((s : ℝ) + 1) * ((r : ℝ) - 1 - qs) ≤
        ∑ T ∈ t, (r : ℝ) * μ T * ((∑ x ∈ T, c x : ℕ) : ℝ) := by
      let ts := t.filter (fun T => (∑ x ∈ T, c x) = s)
      let t_oth := (t.erase {d₀, u₂}).filter (fun T => (∑ x ∈ T, c x) ≠ s)
      have hT₀_nts : ({d₀, u₂} : Finset α) ∉ ts := by
        intro h; have := (Finset.mem_filter.mp h).2; omega
      have hts_sub_er : ts ⊆ t.erase {d₀, u₂} := fun T hT =>
        Finset.mem_erase.mpr ⟨fun h => hT₀_nts (h ▸ hT), (Finset.mem_filter.mp hT).1⟩
      have hts_eq : ts = (t.erase {d₀, u₂}).filter (fun T => (∑ x ∈ T, c x) = s) := by
        ext T; simp only [ts, Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨hT, hcs⟩ => ⟨⟨fun h => hT₀_nts (h ▸ Finset.mem_filter.mpr ⟨hT, hcs⟩), hT⟩, hcs⟩,
          fun ⟨⟨_, hT⟩, hcs⟩ => ⟨hT, hcs⟩⟩
      have htot_wt : ∑ T ∈ t, (r : ℝ) * μ T = (r : ℝ) := by
        rw [← Finset.mul_sum, hsum1, mul_one]
      have her_wt : ∑ T ∈ t.erase {d₀, u₂}, (r : ℝ) * μ T = (r : ℝ) - 1 := by
        have hsp := Finset.add_sum_erase t (fun T => (r : ℝ) * μ T) hT₀_mem
        linarith
      have hoth_wt : ∑ T ∈ t_oth, (r : ℝ) * μ T = (r : ℝ) - 1 - qs := by
        have hsp := Finset.sum_filter_add_sum_filter_not (t.erase {d₀, u₂})
          (fun T => (∑ x ∈ T, c x) = s) (fun T => (r : ℝ) * μ T)
        rw [← hts_eq] at hsp
        linarith
      rw [← Finset.add_sum_erase t _ hT₀_mem, hc_T₀, hT₀_wt, one_mul]
      rw [← Finset.sum_filter_add_sum_filter_not (t.erase {d₀, u₂}) (fun T => (∑ x ∈ T, c x) = s)]
      rw [← hts_eq]
      have h1 : ∑ T ∈ ts, (r : ℝ) * μ T * ((∑ x ∈ T, c x : ℕ) : ℝ) = (s : ℝ) * qs := by
        calc _ = ∑ T ∈ ts, (r : ℝ) * μ T * (s : ℝ) :=
              Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_filter.mp hT).2]
          _ = (s : ℝ) * qs := by rw [← Finset.sum_mul, mul_comm]
      have h2 : ((s : ℝ) + 1) * ((r : ℝ) - 1 - qs) ≤
          ∑ T ∈ t_oth, (r : ℝ) * μ T * ((∑ x ∈ T, c x : ℕ) : ℝ) := by
        rw [← hoth_wt, Finset.mul_sum]
        refine Finset.sum_le_sum fun T hT => ?_
        rcases Finset.mem_filter.mp hT with ⟨hTer, hcne⟩
        rcases Finset.mem_erase.mp hTer with ⟨hTne, hTt⟩
        have hcge := (hT_other T hTt hTne).1
        have hcge1 : ((s : ℝ) + 1) ≤ ((∑ x ∈ T, c x : ℕ) : ℝ) := by exact_mod_cast (by omega : s + 1 ≤ ∑ x ∈ T, c x)
        have hpos : 0 < (r : ℝ) * μ T := mul_pos hrpos (hμ T hTt).2
        nlinarith
      have hcast_s2 : ((s + 2 : ℕ) : ℝ) = (s : ℝ) + 2 := by push_cast; rfl
      rw [hcast_s2, h1]
      linarith
    have hqs_ge : ((r - s + 1 : ℕ) : ℝ) ≤ qs := by
      have hs_le : s ≤ r - 1 := hU₁_le
      have hs_le_r : s ≤ r := by omega
      have hcast : ((r - s + 1 : ℕ) : ℝ) = (r : ℝ) - (s : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hs_le_r]; simp
      rw [hcast]
      linarith
    refine ⟨hT₀_mem, hTd₀_eq, hT₀_wt, hc_T₀, hqs_ge, ?_⟩
    intro T hT hceq
    have hTne : T ≠ {d₀, u₂} := fun h => by rw [h, hc_T₀] at hceq; omega
    exact (hT_other T hT hTne).2 hceq
  -- Part (3): All-even-r maximum-order parity exclusion
  have hpart3 : Even r →
      (s = r - 1 → V₂.Nonempty →
        (∀ u ∈ U₁, (N.minEdgeStar u).card = 1) →
        (∀ x ∈ X, Even (N.sinkSet d₀ x).card) → False) ∧
      (N.ground.card = (r - 1).choose 2 + r → False) := by
    intro hreven
    have h3a : s = r - 1 → V₂.Nonempty →
        (∀ u ∈ U₁, (N.minEdgeStar u).card = 1) →
        (∀ x ∈ X, Even (N.sinkSet d₀ x).card) → False := by
      intro hs_eq hV₂_ne huniq heven_sig
      rcases hV₂_ne with ⟨v, hvV₂⟩
      have hv_card2 : (N.sinkSet d₀ v).card = 2 := (Finset.mem_filter.mp hvV₂).2
      rcases Finset.card_eq_two.mp hv_card2 with ⟨u₁, u₂, hu₁₂, hsink_eq⟩
      classical
      have hex_F : ∀ ℓ ∈ U₁, ∃ e, e ∈ N.minEdgeStar ℓ := fun ℓ hℓ =>
        Finset.card_pos.mp (by rw [huniq ℓ hℓ]; omega)
      let F : α → Finset α := fun ℓ =>
        if hℓ : ℓ ∈ U₁ then Classical.choose (hex_F ℓ hℓ) else ∅
      have hF : ∀ ℓ ∈ U₁, F ℓ ∈ N.minEdgeStar ℓ := fun ℓ hℓ => by
        simp only [F, hℓ, ↓reduceDIte]; exact Classical.choose_spec (hex_F ℓ hℓ)
      have hF_av : ∀ ℓ ∈ U₁ \ ({u₁, u₂} : Finset α), v ∉ F ℓ := by
        intro ℓ hℓ hvFℓ
        have hℓU := (Finset.mem_sdiff.mp hℓ).1
        have hℓ_nsink : ℓ ∉ N.sinkSet d₀ v := by rw [hsink_eq]; exact (Finset.mem_sdiff.mp hℓ).2
        have hstar_sub : N.linkStar d₀ ℓ ⊆ N.linkStar d₀ v := by
          intro f hf
          rcases Finset.mem_filter.mp hf with ⟨hfH, hℓf⟩
          have ⟨_, _, hmin_ins, _⟩ := linkClutter_mem_contract (by omega) hmin hfH
          have hins_star : insert d₀ f ∈ N.minEdgeStar ℓ :=
            Finset.mem_filter.mpr ⟨hmin_ins, Finset.mem_insert_of_mem hℓf⟩
          rcases Finset.card_eq_one.mp (huniq ℓ hℓU) with ⟨e0, he0⟩
          have heq1 : insert d₀ f = e0 := Finset.mem_singleton.mp (he0 ▸ hins_star)
          have heq2 : F ℓ = e0 := Finset.mem_singleton.mp (he0 ▸ hF ℓ hℓU)
          have hvin : v ∈ insert d₀ f := by rw [heq1, ← heq2]; exact hvFℓ
          have hvd₀ : v ≠ d₀ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvV₂).1).1).1
          rcases Finset.mem_insert.mp hvin with rfl | hvf
          · exact False.elim (hvd₀ rfl)
          · exact Finset.mem_filter.mpr ⟨hfH, hvf⟩
        exact hℓ_nsink (Finset.mem_filter.mpr ⟨hℓU, hstar_sub⟩)
      -- Apply Part (2) on H := N.contract {u₁}
      have ⟨hy_cov, hcert⟩ := hpart2 v hvV₂ u₁ u₂ hu₁₂ hsink_eq F hF hF_av
      have hu₁U₁ : u₁ ∈ U₁ := (Finset.mem_filter.mp (by rw [hsink_eq]; simp : u₁ ∈ N.sinkSet d₀ v)).1
      have hu₁G : u₁ ∈ N.ground := Finset.mem_of_mem_erase (hU₁_subW hu₁U₁)
      have hH_ideal : (N.contract {u₁}).IsRIdeal r := by
        have h := hmm.2 ∅ {u₁} (Finset.empty_subset _) (Finset.singleton_subset_iff.mpr hu₁G)
          (Finset.disjoint_empty_left _) (by simp)
        rwa [Clutter.minor_empty_left] at h
      have hH_ne : (N.contract {u₁}).edges.Nonempty := by
        rcases hN₀_ne with ⟨e₀, he₀⟩
        rcases Clutter.exists_minimalize_subset (S := N.edges.image (fun f => f \ {u₁}))
          (Finset.mem_image.mpr ⟨e₀, (Finset.mem_filter.mp he₀).1, rfl⟩) with ⟨e', he'H, _⟩
        exact ⟨e', he'H⟩
      have hH_nempty : ∅ ∉ (N.contract {u₁}).edges := fun hem => by
        have := hy_cov ∅ hem; simp at this; omega
      rcases (hL22 (N.contract {u₁}) hH_ne hH_nempty r (by omega)).1.mp hH_ideal _ hy_cov with
        ⟨_, t, μ, hμ, hsum1, hdom⟩
      have hdom_r : ∀ x ∈ (N.contract {u₁}).ground,
          (r : ℝ) * (∑ T ∈ t, if x ∈ T then μ T else 0) ≤
            (((if x ∈ (N.contract {u₁}).ground then 1 else 0) + (if x = v then 1 else 0) : ℕ) : ℝ) := by
        intro x hx
        have hd := hdom x hx
        simp only [hx, ↓reduceIte] at hd
        have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
        have := (le_div_iff₀ hrpos).mp hd
        simp only [hx, ↓reduceIte]
        linarith
      rcases hcert t μ hμ hsum1 hdom_r with ⟨_, _, _, _, hqs_ge, hT_props⟩
      have hqs_pos : (0 : ℝ) < ∑ T ∈ t.filter (fun T =>
          (∑ x ∈ T, ((U₁.filter (fun ℓ => x ∈ F ℓ)).card + if x ∈ U₁.erase u₁ then 1 else 0)) = s),
          (r : ℝ) * μ T := by
        have h2 : (2 : ℝ) ≤ ((r - s + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ r - s + 1)
        linarith
      have hfilt_ne : (t.filter (fun T =>
          (∑ x ∈ T, ((U₁.filter (fun ℓ => x ∈ F ℓ)).card + if x ∈ U₁.erase u₁ then 1 else 0)) = s)).Nonempty := by
        by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [h, Finset.sum_empty] at hqs_pos; linarith
      rcases hfilt_ne with ⟨T, hTf⟩
      rcases Finset.mem_filter.mp hTf with ⟨hTt, hTc⟩
      rcases hT_props T hTt hTc with ⟨hTX, _, _, _, hk_sum⟩
      -- For every x ∈ X, (U₁.filter (x ∈ F ·)) = N.sinkSet d₀ x, so its card is EVEN!
      have heven_k : ∀ x ∈ T, Even (U₁.filter (fun ℓ => x ∈ F ℓ)).card := by
        intro x hxT
        have hxX := hTX hxT
        have hxd₀ : x ≠ d₀ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hxX).1).1
        have heq_set : U₁.filter (fun ℓ => x ∈ F ℓ) = N.sinkSet d₀ x := by
          ext ℓ
          simp only [Finset.mem_filter, Clutter.sinkSet]
          constructor
          · rintro ⟨hℓU, hxFℓ⟩
            refine ⟨hℓU, fun f hf => ?_⟩
            rcases Finset.mem_filter.mp hf with ⟨hfH, hℓf⟩
            have ⟨_, _, hmin_ins, _⟩ := linkClutter_mem_contract (by omega) hmin hfH
            have hins_star : insert d₀ f ∈ N.minEdgeStar ℓ :=
              Finset.mem_filter.mpr ⟨hmin_ins, Finset.mem_insert_of_mem hℓf⟩
            rcases Finset.card_eq_one.mp (huniq ℓ hℓU) with ⟨e0, he0⟩
            have h1 : insert d₀ f = e0 := Finset.mem_singleton.mp (he0 ▸ hins_star)
            have h2 : F ℓ = e0 := Finset.mem_singleton.mp (he0 ▸ hF ℓ hℓU)
            have heq : insert d₀ f = F ℓ := h1.trans h2.symm
            have hxin : x ∈ insert d₀ f := heq ▸ hxFℓ
            rcases Finset.mem_insert.mp hxin with rfl | hxf
            · exact False.elim (hxd₀ rfl)
            · exact Finset.mem_filter.mpr ⟨hfH, hxf⟩
          · rintro ⟨hℓU, hstar⟩
            refine ⟨hℓU, ?_⟩
            have hFℓ := hF ℓ hℓU
            have hℓd₀ : ℓ ≠ d₀ := (Finset.mem_erase.mp (hU₁_subW hℓU)).1
            have hf : (F ℓ).erase d₀ ∈ N.linkStar d₀ ℓ :=
              Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨F ℓ,
                Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hFℓ).1, hapex _ (Finset.mem_filter.mp hFℓ).1⟩, rfl⟩,
                Finset.mem_erase.mpr ⟨hℓd₀, (Finset.mem_filter.mp hFℓ).2⟩⟩
            exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hstar hf)).2
        rw [heq_set]; exact heven_sig x hxX
      have hsum_even_gen : ∀ S : Finset α, (∀ x ∈ S, Even (U₁.filter (fun ℓ => x ∈ F ℓ)).card) →
          Even (∑ x ∈ S, (U₁.filter (fun ℓ => x ∈ F ℓ)).card) := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | insert a S ha ih =>
          intro hS
          rw [Finset.sum_insert ha]
          exact (hS a (Finset.mem_insert_self _ _)).add
            (ih fun x hx => hS x (Finset.mem_insert_of_mem hx))
      have hsum_even : Even (∑ x ∈ T, (U₁.filter (fun ℓ => x ∈ F ℓ)).card) := hsum_even_gen T heven_k
      rw [hk_sum, hs_eq] at hsum_even
      rcases hreven with ⟨a, ha⟩
      rcases hsum_even with ⟨b, hb⟩
      omega
    refine ⟨h3a, ?_⟩
    intro hn_eq
    have hWcard : W.card = (r - 1).choose 2 + (r - 1) := by
      have : W.card + 1 = N.ground.card := Finset.card_erase_add_one hd₀; omega
    have h2W : 2 * W.card = r * (r - 1) := by
      have hc2 : 2 * (r - 1).choose 2 = (r - 1) * (r - 2) := by
        have := Nat.choose_two_right (r - 1)
        have hdvd : 2 ∣ (r - 1) * (r - 1 - 1) := Nat.even_mul_pred_self (r - 1) |>.two_dvd
        rw [this, Nat.mul_div_cancel' hdvd]
        have : r - 1 - 1 = r - 2 := by omega
        rw [this]
      have h1 : (r - 1) * (r - 2) + 2 * (r - 1) = r * (r - 1) := by
        have : (r - 2) + 2 = r := by omega
        calc (r - 1) * (r - 2) + 2 * (r - 1) = (r - 1) * ((r - 2) + 2) := by ring
          _ = (r - 1) * r := by rw [this]
          _ = r * (r - 1) := mul_comm _ _
      omega
    set Δ := N.nextEdgeSize - r
    have hΔ1' : 1 ≤ Δ := hΔ1
    have hrank' : (Δ + 1) * W.card ≤ (r + Δ - 1) * s := hrank_ineq
    -- 2 * (Δ + 1) * W.card = (Δ + 1) * r * (r - 1) ≤ 2 * (r + Δ - 1) * s ≤ 2 * (r + Δ - 1) * (r - 1)
    have hΔ_eq1 : Δ = 1 := by
      have h1 : (Δ + 1) * r * (r - 1) ≤ 2 * (r + Δ - 1) * (r - 1) := by
        calc (Δ + 1) * r * (r - 1) = (Δ + 1) * (2 * W.card) := by rw [h2W]; ring
          _ = 2 * ((Δ + 1) * W.card) := by ring
          _ ≤ 2 * ((r + Δ - 1) * s) := Nat.mul_le_mul_left 2 hrank'
          _ ≤ 2 * ((r + Δ - 1) * (r - 1)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hU₁_le)
          _ = 2 * (r + Δ - 1) * (r - 1) := by ring
      have h2 : (Δ + 1) * r ≤ 2 * (r + Δ - 1) := Nat.le_of_mul_le_mul_right h1 (by omega : 0 < r - 1)
      have hexp : (Δ + 1) * r = r * Δ + r := by ring
      by_contra hne
      have hΔ2 : 2 ≤ Δ := by omega
      have hmul1 : 4 * (Δ - 1) ≤ r * (Δ - 1) := Nat.mul_le_mul_right (Δ - 1) hr
      have hmul2 : r * (Δ - 1) + r = r * Δ := by
        calc r * (Δ - 1) + r = r * ((Δ - 1) + 1) := by ring
          _ = r * Δ := by congr 1; omega
      omega
    have hs_eq : s = r - 1 := by
      rw [hΔ_eq1] at hrank'
      have h1 : r * (r - 1) ≤ r * s := by
        have h2 : r + 1 - 1 = r := by omega
        have h3 : (1 + 1) * W.card = 2 * W.card := by ring
        rw [h2, h3, h2W] at hrank'
        omega
      have h2 : r - 1 ≤ s := Nat.le_of_mul_le_mul_left h1 (by omega : 0 < r)
      have hs_le : s ≤ r - 1 := hU₁_le
      omega
    have hXcard : 2 * X.card = (r - 1) * (r - 2) := by
      have hadd : X.card + s = W.card := Finset.card_sdiff_add_card_eq_card hU₁_subW
      have h1 : (r - 1) * (r - 2) + 2 * (r - 1) = r * (r - 1) := by
        have : (r - 2) + 2 = r := by omega
        calc (r - 1) * (r - 2) + 2 * (r - 1) = (r - 1) * ((r - 2) + 2) := by ring
          _ = (r - 1) * r := by rw [this]
          _ = r * (r - 1) := mul_comm _ _
      omega
    -- Double-counting: 2 * X.card ≤ ∑_{x ∈ X} |Σ(x)| = ∑_{u ∈ U₁} |N_G(u)| ≤ s * (r - 2) = 2 * X.card
    have hbip : ∑ x ∈ X, (N.sinkSet d₀ x).card = ∑ u ∈ U₁, (N.sinkNeighbors d₀ u).card := by
      calc ∑ x ∈ X, (N.sinkSet d₀ x).card
          = ∑ x ∈ X, ∑ u ∈ U₁, if u ∈ N.sinkSet d₀ x then 1 else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1; ext u; simp only [Finset.mem_filter]
            exact ⟨fun h => ⟨(Finset.mem_filter.mp h).1, h⟩, fun h => h.2⟩
        _ = ∑ u ∈ U₁, ∑ x ∈ X, if u ∈ N.sinkSet d₀ x then 1 else 0 := Finset.sum_comm
        _ = ∑ u ∈ U₁, (N.sinkNeighbors d₀ u).card := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; rfl
    have hlo : 2 * X.card ≤ ∑ x ∈ X, (N.sinkSet d₀ x).card := by
      calc 2 * X.card = ∑ _x ∈ X, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ X, (N.sinkSet d₀ x).card :=
            Finset.sum_le_sum fun x hx => by have := hsink_ge x hx; omega
    have hhi : ∑ u ∈ U₁, (N.sinkNeighbors d₀ u).card ≤ (r - 2) * s := by
      calc ∑ u ∈ U₁, (N.sinkNeighbors d₀ u).card
          ≤ ∑ _u ∈ U₁, (r - 2) := Finset.sum_le_sum fun u hu => hNG_le u hu
        _ = (r - 2) * s := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have heq_all : ∑ x ∈ X, (N.sinkSet d₀ x).card = 2 * X.card ∧
        ∑ u ∈ U₁, (N.sinkNeighbors d₀ u).card = (r - 2) * s := by
      have : (r - 2) * s = (r - 1) * (r - 2) := by rw [hs_eq, mul_comm]
      omega
    have hsig2 : ∀ x ∈ X, (N.sinkSet d₀ x).card = 2 := by
      intro x hx
      have hdiff : ∑ x' ∈ X, ((N.sinkSet d₀ x').card - 2) = 0 := by
        have h1 : ∑ x' ∈ X, ((N.sinkSet d₀ x').card - 2 + 2) = ∑ x' ∈ X, (N.sinkSet d₀ x').card :=
          Finset.sum_congr rfl fun x' hx' => Nat.sub_add_cancel (by have := hsink_ge x' hx'; omega)
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1
        have hUs : U₁.card * (r - 2) = (r - 2) * s := by change s * (r - 2) = (r - 2) * s; ring
        omega
      have h0 := Finset.sum_eq_zero_iff.mp hdiff x hx
      have hge := hsink_ge x hx
      omega
    have hNG_eq : ∀ u ∈ U₁, (N.sinkNeighbors d₀ u).card = r - 2 := by
      intro u hu
      have hdiff : ∑ u' ∈ U₁, ((r - 2) - (N.sinkNeighbors d₀ u').card) = 0 := by
        have h1 : ∑ u' ∈ U₁, ((r - 2) - (N.sinkNeighbors d₀ u').card + (N.sinkNeighbors d₀ u').card) =
            ∑ _u' ∈ U₁, (r - 2) :=
          Finset.sum_congr rfl fun u' hu' => Nat.sub_add_cancel (hNG_le u' hu')
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1
        have hUs : U₁.card * (r - 2) = (r - 2) * s := by change s * (r - 2) = (r - 2) * s; ring
        omega
      have h0 := Finset.sum_eq_zero_iff.mp hdiff u hu
      have hle := hNG_le u hu
      omega
    -- Every u ∈ U₁ has |minEdgeStar u| = 1 (every h ∈ minEdgeStar u contains {d₀, u} ∪ N_G(u) of card r!)
    have huniq : ∀ u ∈ U₁, (N.minEdgeStar u).card = 1 := by
      intro u hu
      rcases exists_optimal_mm_witness hL22 hL24 hr3 hmm hmin with ⟨_, _, _, _, hcovmin, _, _, _⟩
      rcases hcovmin u (Finset.mem_of_mem_erase (hU₁_subW hu)) with ⟨h0, hh0min, huh0⟩
      have hstar_eq : N.minEdgeStar u = {h0} := by
        ext h
        simp only [Finset.mem_singleton]
        constructor
        · intro hh
          have hsub_both : ∀ g ∈ N.minEdgeStar u,
              insert d₀ (insert u (N.sinkNeighbors d₀ u)) = g := by
            intro g hg
            have hgmin := (Finset.mem_filter.mp hg).1
            have hug := (Finset.mem_filter.mp hg).2
            have hd₀g := hapex g hgmin
            have hud₀ : u ≠ d₀ := (Finset.mem_erase.mp (hU₁_subW hu)).1
            have hsub : insert d₀ (insert u (N.sinkNeighbors d₀ u)) ⊆ g := by
              intro y hy
              rcases Finset.mem_insert.mp hy with rfl | hy1
              · exact hd₀g
              · rcases Finset.mem_insert.mp hy1 with rfl | hyN
                · exact hug
                · have hu_sink := (Finset.mem_filter.mp hyN).2
                  have hfg : g.erase d₀ ∈ N.linkStar d₀ u :=
                    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨hgmin, hd₀g⟩, rfl⟩,
                      Finset.mem_erase.mpr ⟨hud₀, hug⟩⟩
                  exact Finset.mem_of_mem_erase (Finset.mem_filter.mp ((Finset.mem_filter.mp hu_sink).2 hfg)).2
            have hu_nNG : u ∉ N.sinkNeighbors d₀ u := fun h =>
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hu
            have hd₀_nins : d₀ ∉ insert u (N.sinkNeighbors d₀ u) := by
              simp only [Finset.mem_insert]; push Not
              exact ⟨hud₀.symm, fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).1 rfl⟩
            have hcard_l : (insert d₀ (insert u (N.sinkNeighbors d₀ u))).card = r := by
              rw [Finset.card_insert_of_notMem hd₀_nins, Finset.card_insert_of_notMem hu_nNG, hNG_eq u hu]
              omega
            have hcard_g : g.card = r := by rw [← hmin]; exact (Finset.mem_filter.mp hgmin).2
            exact Finset.eq_of_subset_of_card_le hsub (by omega)
          rw [← hsub_both h hh, hsub_both h0 (Finset.mem_filter.mpr ⟨hh0min, huh0⟩)]
        · rintro rfl; exact Finset.mem_filter.mpr ⟨hh0min, huh0⟩
      rw [hstar_eq, Finset.card_singleton]
    have hV₂_ne : V₂.Nonempty := by
      have hprod : 6 ≤ (r - 1) * (r - 2) := Nat.mul_le_mul (by omega : 3 ≤ r - 1) (by omega : 2 ≤ r - 2)
      have hXpos : 0 < X.card := by omega
      rcases Finset.card_pos.mp hXpos with ⟨x, hx⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, hsig2 x hx⟩⟩
    exact h3a hs_eq hV₂_ne huniq (fun x hx => by rw [hsig2 x hx]; exact ⟨1, rfl⟩)
  -- Part (4): Repeated-block coupling (using deterministic minimum-z-cost blocks per bucket!)
  have hpart4 : ∀ (Bset : Finset (Finset α)) (lam : Finset α → ℝ),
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
        3 ≤ T.card := by
    intro Bset lam hlam hsum_lam hdeg_W hB_U₁
    dsimp only
    set B₁ := Bset.filter (fun B => (B ∩ U₁).card = 1)
    set B₀ := Bset.filter (fun B => Disjoint B U₁)
    intro T hTX hTcov hT1 hTle hTB₀
    have hrm1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (6 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr6
      linarith
    have hgr_eq : (N.contract {d₀}).ground = W := by ext x; simp [Clutter.contract, W, and_comm]
    -- Partition Bset = B₁ ⊔ B₀
    have hB_part : ∀ B ∈ Bset, B ∈ B₁ ∨ B ∈ B₀ := by
      intro B hB
      have h1 := hB_U₁ B hB
      by_cases h0 : (B ∩ U₁).card = 0
      · right; exact Finset.mem_filter.mpr ⟨hB, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)⟩
      · left; exact Finset.mem_filter.mpr ⟨hB, by omega⟩
    have hdisj_B10 : Disjoint B₁ B₀ := by
      rw [Finset.disjoint_left]; intro B h1 h0
      have hc := (Finset.mem_filter.mp h1).2
      have hd := Finset.disjoint_iff_inter_eq_empty.mp (Finset.mem_filter.mp h0).2
      rw [hd] at hc; simp at hc
    have hB_union : B₁ ∪ B₀ = Bset := by
      ext B; simp only [Finset.mem_union]
      exact ⟨fun h => by rcases h with h1 | h0; exact (Finset.mem_filter.mp h1).1; exact (Finset.mem_filter.mp h0).1,
        hB_part B⟩
    -- Weights: wt(B₁) = s, wt(B₀) = r - 1 - s
    let wt : Finset α → ℝ := fun B => ((r : ℝ) - 1) * lam B
    have hwt_pos : ∀ B ∈ Bset, 0 < wt B := fun B hB => mul_pos hrm1_pos (hlam B hB).2
    have hwt_B₁ : ∑ B ∈ B₁, wt B = (s : ℝ) := by
      have hdc : (s : ℝ) = ∑ B ∈ Bset, wt B * ((B ∩ U₁).card : ℝ) := by
        calc (s : ℝ) = ∑ _u ∈ U₁, (1 : ℝ) := by simp [s]
          _ = ∑ u ∈ U₁, ((r : ℝ) - 1) * ∑ B ∈ Bset, if u ∈ B then lam B else 0 := by
              refine Finset.sum_congr rfl fun u hu => ?_
              rw [hdeg_W u (hU₁_subW hu)]; field_simp
          _ = ∑ u ∈ U₁, ∑ B ∈ Bset, if u ∈ B then wt B else 0 := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B _ => by split_ifs <;> ring
          _ = ∑ B ∈ Bset, ∑ u ∈ U₁, if u ∈ B then wt B else 0 := Finset.sum_comm
          _ = ∑ B ∈ Bset, wt B * ((B ∩ U₁).card : ℝ) := by
              refine Finset.sum_congr rfl fun B _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
              congr 2; congr 1; ext u; simp [Finset.mem_inter, and_comm]
      rw [hdc, ← hB_union, Finset.sum_union hdisj_B10]
      have h1 : ∑ B ∈ B₁, wt B * ((B ∩ U₁).card : ℝ) = ∑ B ∈ B₁, wt B :=
        Finset.sum_congr rfl fun B hB => by rw [(Finset.mem_filter.mp hB).2]; simp
      have h0 : ∑ B ∈ B₀, wt B * ((B ∩ U₁).card : ℝ) = 0 :=
        Finset.sum_eq_zero fun B hB => by
          rw [Finset.disjoint_iff_inter_eq_empty.mp (Finset.mem_filter.mp hB).2]; simp
      linarith
    have hwt_B₀ : ∑ B ∈ B₀, wt B = ((r - 1 - s : ℕ) : ℝ) := by
      have htot : ∑ B ∈ Bset, wt B = (r : ℝ) - 1 := by
        simp only [wt, ← Finset.mul_sum, hsum_lam, mul_one]
      rw [← hB_union, Finset.sum_union hdisj_B10, hwt_B₁] at htot
      have hcast : ((r - 1 - s : ℕ) : ℝ) = (r : ℝ) - 1 - (s : ℝ) := by
        rw [Nat.cast_sub (show s ≤ r - 1 from hU₁_le), Nat.cast_sub (by omega : 1 ≤ r)]; simp
      linarith
    -- Bucket definitions F_S := B₁.filter (B ∩ T = S) and p S := ∑ B ∈ F_S, wt B
    let FS : Finset α → Finset (Finset α) := fun S => B₁.filter (fun B => B ∩ T = S)
    let p : Finset α → ℝ := fun S => ∑ B ∈ FS S, wt B
    -- Every i ∈ T satisfies ∑_{S ∈ T.powerset, i ∈ S} p S = 1
    have hp_marg : ∀ i ∈ T, ∑ S ∈ T.powerset.filter (fun S => i ∈ S), p S = 1 := by
      intro i hiT
      have hiW : i ∈ W := (Finset.mem_sdiff.mp (hTX hiT)).1
      have hB₀_av : ∑ B ∈ B₀, (if i ∈ B then wt B else 0) = 0 :=
        Finset.sum_eq_zero fun B hB => if_neg (Finset.disjoint_left.mp (hTB₀ B hB) hiT)
      have h1 : ∑ B ∈ B₁, (if i ∈ B then wt B else 0) = 1 := by
        have htot : ∑ B ∈ Bset, (if i ∈ B then wt B else 0) = 1 := by
          have : ∑ B ∈ Bset, (if i ∈ B then wt B else 0) =
              ((r : ℝ) - 1) * ∑ B ∈ Bset, if i ∈ B then lam B else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B _ => by split_ifs <;> ring
          rw [this, hdeg_W i hiW]; field_simp
        rw [← hB_union, Finset.sum_union hdisj_B10, hB₀_av, add_zero] at htot
        exact htot
      rw [← h1]
      -- Partition B₁.filter (i ∈ ·) by B ∩ T = S
      calc ∑ S ∈ T.powerset.filter (fun S => i ∈ S), ∑ B ∈ FS S, wt B
          = ∑ S ∈ T.powerset.filter (fun S => i ∈ S),
              ∑ B ∈ B₁, if B ∩ T = S then wt B else 0 := by
            refine Finset.sum_congr rfl fun S _ => Finset.sum_filter _ _
        _ = ∑ B ∈ B₁, ∑ S ∈ T.powerset.filter (fun S => i ∈ S),
              if B ∩ T = S then wt B else 0 := Finset.sum_comm
        _ = ∑ B ∈ B₁, if i ∈ B then wt B else 0 := by
            refine Finset.sum_congr rfl fun B _ => ?_
            by_cases hiB : i ∈ B
            · rw [if_pos hiB, Finset.sum_eq_single (B ∩ T)]
              · simp
              · intro S _ hne; exact if_neg hne.symm
              · intro h; exact False.elim (h (Finset.mem_filter.mpr
                  ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, Finset.mem_inter.mpr ⟨hiB, hiT⟩⟩))
            · rw [if_neg hiB]
              refine Finset.sum_eq_zero fun S hS => if_neg fun heq => ?_
              have hiS : i ∈ S := (Finset.mem_filter.mp hS).2
              rw [← heq] at hiS; exact hiB (Finset.mem_inter.mp hiS).1
    -- Prove the strict inequality 1 < ∑_{|S| ≥ 2} p S first!
    set P2 := T.powerset.filter (fun S => 2 ≤ S.card)
    have hgt1 : (1 : ℝ) < ∑ S ∈ P2, p S := by
      by_contra hle1
      push Not at hle1
      set q₀ : ℝ := 1 - ∑ S ∈ P2, p S
      have hq₀_nn : 0 ≤ q₀ := by linarith
      -- Express p {i} = q₀ + ∑_{S ∈ P2, i ∉ S} p S for each i ∈ T
      have hp_sing : ∀ i ∈ T, p {i} = q₀ + ∑ S ∈ P2.filter (fun S => i ∉ S), p S := by
        intro i hiT
        have hm := hp_marg i hiT
        have hpart : T.powerset.filter (fun S => i ∈ S) = insert {i} (P2.filter (fun S => i ∈ S)) := by
          ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, P2]
          constructor
          · rintro ⟨hST, hiS⟩
            by_cases h1 : S.card = 1
            · left; rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩
              rw [Finset.mem_singleton.mp hiS]
            · right; have hpos := Finset.one_le_card.mpr ⟨i, hiS⟩
              exact ⟨⟨hST, by omega⟩, hiS⟩
          · rintro (rfl | ⟨⟨hST, _⟩, hiS⟩)
            · exact ⟨Finset.singleton_subset_iff.mpr hiT, Finset.mem_singleton_self i⟩
            · exact ⟨hST, hiS⟩
        have hnsing : ({i} : Finset α) ∉ P2.filter (fun S => i ∈ S) := by simp [P2]
        rw [hpart, Finset.sum_insert hnsing] at hm
        have hP2_sp := Finset.sum_filter_add_sum_filter_not P2 (fun S => i ∈ S) p
        linarith
      -- Express p ∅ = (s - |T|) * q₀ + ∑_{S ∈ P2} (s - 1 - |T| + |S|) * p S
      have hp_sum_all : ∑ S ∈ T.powerset, p S = (s : ℝ) := by
        rw [← hwt_B₁]
        calc ∑ S ∈ T.powerset, ∑ B ∈ FS S, wt B
            = ∑ S ∈ T.powerset, ∑ B ∈ B₁, if B ∩ T = S then wt B else 0 :=
              Finset.sum_congr rfl fun S _ => Finset.sum_filter _ _
          _ = ∑ B ∈ B₁, ∑ S ∈ T.powerset, if B ∩ T = S then wt B else 0 := Finset.sum_comm
          _ = ∑ B ∈ B₁, wt B := by
              refine Finset.sum_congr rfl fun B _ => ?_
              rw [Finset.sum_eq_single (B ∩ T)]
              · simp
              · intro S _ hne; exact if_neg hne.symm
              · intro h; exact False.elim (h (Finset.mem_powerset.mpr Finset.inter_subset_right))
      have hp_empty : p ∅ = ((s : ℝ) - (T.card : ℝ)) * q₀ +
          ∑ S ∈ P2, ((s : ℝ) - 1 - (T.card : ℝ) + (S.card : ℝ)) * p S := by
        -- Partition T.powerset = {∅} ⊔ T.image singleton ⊔ P2
        have hpow_part : ∑ S ∈ T.powerset, p S = p ∅ + (∑ i ∈ T, p {i}) + ∑ S ∈ P2, p S := by
          let P1 := T.image (fun i => ({i} : Finset α))
          have hP1_sum : ∑ S ∈ P1, p S = ∑ i ∈ T, p {i} :=
            Finset.sum_image fun a _ b _ h => Finset.singleton_injective h
          have hdisj1 : Disjoint ({∅} : Finset (Finset α)) P1 := by
            rw [Finset.disjoint_singleton_left]; intro h
            rcases Finset.mem_image.mp h with ⟨a, _, ha⟩
            exact Finset.singleton_ne_empty a ha
          have hdisj2 : Disjoint (insert ∅ P1) P2 := by
            rw [Finset.disjoint_left]; intro S h1 h2
            have hge2 := (Finset.mem_filter.mp h2).2
            rcases Finset.mem_insert.mp h1 with rfl | hP1
            · simp at hge2
            · rcases Finset.mem_image.mp hP1 with ⟨a, _, rfl⟩; simp at hge2
          have hunion : T.powerset = insert ∅ P1 ∪ P2 := by
            ext S; simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_insert, P1, P2,
              Finset.mem_image, Finset.mem_filter]
            constructor
            · intro hST
              by_cases hc0 : S.card = 0
              · left; left; exact Finset.card_eq_zero.mp hc0
              · by_cases hc1 : S.card = 1
                · left; right; rcases Finset.card_eq_one.mp hc1 with ⟨a, rfl⟩
                  exact ⟨a, hST (Finset.mem_singleton_self a), rfl⟩
                · right; exact ⟨hST, by omega⟩
            · rintro ((rfl | ⟨a, ha, rfl⟩) | ⟨hST, _⟩)
              · exact Finset.empty_subset _
              · exact Finset.singleton_subset_iff.mpr ha
              · exact hST
          rw [hunion, Finset.sum_union hdisj2, Finset.sum_insert (Finset.disjoint_singleton_left.mp hdisj1), hP1_sum]
        have hsing_sum : ∑ i ∈ T, p {i} = (T.card : ℝ) * q₀ + ∑ S ∈ P2, ((T.card : ℝ) - (S.card : ℝ)) * p S := by
          calc ∑ i ∈ T, p {i}
              = ∑ i ∈ T, (q₀ + ∑ S ∈ P2.filter (fun S => i ∉ S), p S) :=
                Finset.sum_congr rfl hp_sing
            _ = (T.card : ℝ) * q₀ + ∑ i ∈ T, ∑ S ∈ P2, if i ∉ S then p S else 0 := by
                rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
                congr 1; exact Finset.sum_congr rfl fun i _ => Finset.sum_filter _ _
            _ = (T.card : ℝ) * q₀ + ∑ S ∈ P2, ∑ i ∈ T, if i ∉ S then p S else 0 := by
                rw [Finset.sum_comm]
            _ = (T.card : ℝ) * q₀ + ∑ S ∈ P2, ((T.card : ℝ) - (S.card : ℝ)) * p S := by
                congr 1; refine Finset.sum_congr rfl fun S hS => ?_
                have hST : S ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                have hcard_eq : (T.filter (fun i => i ∉ S)).card = (T \ S).card := by
                  congr 1; ext i; simp [Finset.mem_sdiff]
                have hadd := Finset.card_sdiff_add_card_eq_card hST
                have hcast : ((T \ S).card : ℝ) = (T.card : ℝ) - (S.card : ℝ) := by
                  have hle : S.card ≤ T.card := Finset.card_le_card hST
                  have : (T \ S).card = T.card - S.card := by omega
                  rw [this, Nat.cast_sub hle]
                rw [hcard_eq, hcast]
        have hq₀_id : (s : ℝ) = (s : ℝ) * q₀ + ∑ S ∈ P2, (s : ℝ) * p S := by
          rw [← Finset.mul_sum]; ring
        have hcomb : ((s : ℝ) - (T.card : ℝ)) * q₀ +
            ∑ S ∈ P2, ((s : ℝ) - 1 - (T.card : ℝ) + (S.card : ℝ)) * p S =
            (s : ℝ) - ((T.card : ℝ) * q₀ + ∑ S ∈ P2, ((T.card : ℝ) - (S.card : ℝ)) * p S) -
            ∑ S ∈ P2, p S := by
          have hsum_diff : ∑ S ∈ P2, ((s : ℝ) - 1 - (T.card : ℝ) + (S.card : ℝ)) * p S =
              ∑ S ∈ P2, (s : ℝ) * p S - ∑ S ∈ P2, p S -
              ∑ S ∈ P2, ((T.card : ℝ) - (S.card : ℝ)) * p S := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun S _ => by ring
          linarith
        linarith
      -- Pick optimal blocker witness z (∑ z = r - δ < r)
      rcases exists_optimal_mm_witness hL22 hL24 hr3 hmm hmin with ⟨z, hz, hδpos, _, _, _, _, _⟩
      -- Deterministic helper: given a finite list of blocks L_B1 (with ≤ s - 1 distinct blocks in B₁,
      -- total length s, whose union covers T) plus (r - 1 - s) copies of a single block B_0* ∈ B₀ (when s < r - 1),
      -- the integer vector y := e_{d₀} + ∑_{B ∈ L_B1} 1_B + (r - 1 - s) 1_{B_0*} has nonempty zero set
      -- meeting U₁ and is an r-cover of N / Z, so r ≤ z d₀ + ∑_{B ∈ L_B1} z(B) + (r - 1 - s) * z(B_0*)!
      let zB : Finset α → ℝ := fun B => ∑ v ∈ B, z v
      have hdet_bound : ∀ (LB1 : List (Finset α)),
          LB1.length = s →
          (∀ B ∈ LB1, B ∈ B₁) →
          LB1.toFinset.card < s →
          (∀ i ∈ T, ∃ B ∈ LB1, i ∈ B) →
          (∀ B₀s : Finset α, (s < r - 1 → B₀s ∈ B₀) →
            (r : ℝ) ≤ z d₀ + (LB1.map zB).sum + ((r - 1 - s : ℕ) : ℝ) * zB B₀s) := by
        intro LB1 hLlen hLmem hLdist hLcovT B₀s hB₀s
        set k0 := r - 1 - s
        let y : α → ℕ := fun v =>
          (if v = d₀ then 1 else 0) + (LB1.filter (fun B => v ∈ B)).length +
          if v ∈ B₀s then k0 else 0
        -- Zero set Z := N.ground.filter (y · = 0) meets U₁!
        have hZne : (N.ground.filter (fun v => y v = 0)).Nonempty := by
          -- Union of B ∩ U₁ over B ∈ LB1.toFinset has card ≤ LB1.toFinset.card < s = U₁.card
          let hitU := LB1.toFinset.biUnion (fun B => B ∩ U₁)
          have hhit_le : hitU.card ≤ LB1.toFinset.card := by
            calc hitU.card ≤ ∑ B ∈ LB1.toFinset, (B ∩ U₁).card := Finset.card_biUnion_le
              _ = ∑ _B ∈ LB1.toFinset, 1 := Finset.sum_congr rfl fun B hB =>
                    (Finset.mem_filter.mp (hLmem B (List.mem_toFinset.mp hB))).2
              _ = LB1.toFinset.card := by simp
          have hne_rem : (U₁ \ hitU).Nonempty := Finset.card_pos.mp (by
            have hsub : hitU ⊆ U₁ := fun u hu => by
              rcases Finset.mem_biUnion.mp hu with ⟨B, _, huB⟩; exact (Finset.mem_inter.mp huB).2
            have := Finset.card_sdiff_add_card_eq_card hsub; omega)
          rcases hne_rem with ⟨u, hu⟩
          rcases Finset.mem_sdiff.mp hu with ⟨huU₁, hu_nhit⟩
          have huG : u ∈ N.ground := Finset.mem_of_mem_erase (hU₁_subW huU₁)
          have hud₀ : u ≠ d₀ := (Finset.mem_erase.mp (hU₁_subW huU₁)).1
          have hfilt0 : (LB1.filter (fun B => u ∈ B)).length = 0 := by
            refine List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun B hB => ?_)
            simp only [decide_eq_true_eq]
            intro huB
            exact hu_nhit (Finset.mem_biUnion.mpr ⟨B, List.mem_toFinset.mpr hB, Finset.mem_inter.mpr ⟨huB, huU₁⟩⟩)
          have hk0_0 : (if u ∈ B₀s then k0 else 0) = 0 := by
            by_cases hlt : s < r - 1
            · exact if_neg (Finset.disjoint_right.mp (Finset.mem_filter.mp (hB₀s hlt)).2 huU₁)
            · have hk0z : k0 = 0 := by omega
              simp [hk0z]
          exact ⟨u, Finset.mem_filter.mpr ⟨huG, by simp [y, hud₀, hfilt0, hk0_0]⟩⟩
        let Z := N.ground.filter (fun v => y v = 0)
        -- y is an r-cover of N (hence of N / Z)
        have hy_cov : ∀ e ∈ N.edges, r ≤ ∑ v ∈ e, y v := by
          intro e he
          have hLB1_hit : ∀ (L : List (Finset α)), (∀ B ∈ L, B ∈ B₁) →
              L.length ≤ ∑ v ∈ e, (L.filter (fun B => v ∈ B)).length := by
            intro L; induction L with
            | nil => intro _; simp
            | cons B rest ih =>
              intro hm
              have hB := hm B (List.mem_cons_self)
              have hBcov : N.IsCover B := Clutter.isCover_of_contract (hlam B (Finset.mem_filter.mp hB).1).1.1
              rcases hBcov.2 e he with ⟨x, hx⟩
              rw [Finset.mem_inter] at hx
              have hstep : ∑ v ∈ e, ((B :: rest).filter (fun B' => v ∈ B')).length =
                  ∑ v ∈ e, ((if v ∈ B then 1 else 0) + (rest.filter (fun B' => v ∈ B')).length) :=
                Finset.sum_congr rfl fun v _ => by by_cases h : v ∈ B <;> simp [h, Nat.add_comm]
              rw [hstep, Finset.sum_add_distrib]
              have h1 : 1 ≤ ∑ v ∈ e, (if v ∈ B then 1 else 0) :=
                le_trans (by simp [hx.1]) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx.2)
              have hih := ih (fun B' hB' => hm B' (List.mem_cons_of_mem _ hB'))
              simp only [List.length_cons]; omega
          have hB₀_hit : k0 ≤ ∑ v ∈ e, if v ∈ B₀s then k0 else 0 := by
            by_cases hlt : s < r - 1
            · have hBcov : N.IsCover B₀s :=
                Clutter.isCover_of_contract (hlam B₀s (Finset.mem_filter.mp (hB₀s hlt)).1).1.1
              rcases hBcov.2 e he with ⟨x, hx⟩
              rw [Finset.mem_inter] at hx
              exact le_trans (by simp [hx.1]) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx.2)
            · have : k0 = 0 := by omega
              simp [this]
          by_cases hd₀e : d₀ ∈ e
          · simp only [y, Finset.sum_add_distrib]
            have hd1 : ∑ v ∈ e, (if v = d₀ then 1 else 0) = 1 := by simp [hd₀e]
            have h1 := hLB1_hit LB1 hLmem
            omega
          · -- e ∈ N₀.edges: hits U₁ (weight s), hits T ⊆ X (weight ≥ 1), and hits B₀s outside U₁ (weight ≥ k0)!
            have heN₀ : e ∈ N₀.edges := Finset.mem_filter.mpr ⟨he, Finset.disjoint_singleton_right.mpr hd₀e⟩
            have hU₁_sub : U₁ ⊆ e := fun u hu => (Finset.mem_filter.mp hu).2 e heN₀
            -- e \ U₁ meets T!
            rcases Clutter.exists_minimalize_subset (S := N₀.edges.image (fun f => f \ U₁))
              (Finset.mem_image.mpr ⟨e, heN₀, rfl⟩) with ⟨e', he'con, he'sub⟩
            rcases hTcov.2 e' he'con with ⟨xT, hxT⟩
            rw [Finset.mem_inter] at hxT
            have hxT_sd : xT ∈ e \ U₁ := he'sub hxT.2
            rcases hLcovT xT hxT.1 with ⟨Bx, hBxL, hxTBx⟩
            have hy_LB1_U₁ : ∑ u ∈ U₁, (LB1.filter (fun B => u ∈ B)).length = s := by
              have hgen : ∀ (L : List (Finset α)), (∀ B ∈ L, B ∈ B₁) →
                  ∑ u ∈ U₁, (L.filter (fun B => u ∈ B)).length = L.length := by
                intro L; induction L with
                | nil => intro _; simp
                | cons B rest ih =>
                  intro hm
                  have hB := hm B (List.mem_cons_self)
                  have hstep : ∑ u ∈ U₁, ((B :: rest).filter (fun B' => u ∈ B')).length =
                      ∑ u ∈ U₁, ((if u ∈ B then 1 else 0) + (rest.filter (fun B' => u ∈ B')).length) :=
                    Finset.sum_congr rfl fun u _ => by by_cases h : u ∈ B <;> simp [h, Nat.add_comm]
                  rw [hstep, Finset.sum_add_distrib, ih (fun B' hB' => hm B' (List.mem_cons_of_mem _ hB'))]
                  have h1 : ∑ u ∈ U₁, (if u ∈ B then 1 else 0) = (B ∩ U₁).card := by
                    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
                    congr 1; ext u; simp [Finset.mem_inter, and_comm]
                  rw [h1, (Finset.mem_filter.mp hB).2, List.length_cons]; omega
              rw [hgen LB1 hLmem, hLlen]
            have hy_LB1_xT : 1 ≤ (LB1.filter (fun B => xT ∈ B)).length :=
              List.length_pos_of_mem (List.mem_filter.mpr ⟨hBxL, by simpa using hxTBx⟩)
            have hy_LB1_tot : s + 1 ≤ ∑ v ∈ e, (LB1.filter (fun B => v ∈ B)).length := by
              have hpart : ∑ v ∈ e, (LB1.filter (fun B => v ∈ B)).length =
                  ∑ u ∈ U₁, (LB1.filter (fun B => u ∈ B)).length +
                  ∑ v ∈ e \ U₁, (LB1.filter (fun B => v ∈ B)).length := by
                rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hU₁_sub]
              have hge1 : 1 ≤ ∑ v ∈ e \ U₁, (LB1.filter (fun B => v ∈ B)).length :=
                le_trans hy_LB1_xT (Finset.single_le_sum
                  (f := fun v => (LB1.filter (fun B => v ∈ B)).length) (fun _ _ => Nat.zero_le _) hxT_sd)
              omega
            simp only [y, Finset.sum_add_distrib]
            omega
        -- Proper r-ideal minor N / Z gives r ≤ z · y
        have hNZ_ideal : (N.contract Z).IsRIdeal r := by
          have h := hmm.2 ∅ Z (Finset.empty_subset _) (Finset.filter_subset _ _)
            (Finset.disjoint_empty_left _) (by simpa using hZne)
          rwa [Clutter.minor_empty_left] at h
        have hy_con : (N.contract Z).IsRCover r y := by
          intro e' he'
          rcases (Clutter.mem_minimalize.mp he').1 |> Finset.mem_image.mp with ⟨e, he, rfl⟩
          have heq : ∑ v ∈ e \ Z, y v = ∑ v ∈ e, y v :=
            Finset.sum_subset Finset.sdiff_subset fun v hve hv_nsd => by
              have hvZ : v ∈ Z := by by_contra h; exact hv_nsd (Finset.mem_sdiff.mpr ⟨hve, h⟩)
              exact (Finset.mem_filter.mp hvZ).2
          rw [heq]; exact hy_cov e he
        have hNZ_ne : (N.contract Z).edges.Nonempty := by
          rcases hN₀_ne with ⟨e₀, he₀⟩
          rcases Clutter.exists_minimalize_subset (S := N.edges.image (fun f => f \ Z))
            (Finset.mem_image.mpr ⟨e₀, (Finset.mem_filter.mp he₀).1, rfl⟩) with ⟨e', he', _⟩
          exact ⟨e', he'⟩
        have hNZ_nempty : ∅ ∉ (N.contract Z).edges := fun hem => by
          have := hy_con ∅ hem; simp at this; omega
        have hint := (hL22 (N.contract Z) hNZ_ne hNZ_nempty r (by omega)).1.mp hNZ_ideal y hy_con
        have hge := Clutter.z_dot_ge_of_intCovering hz (by omega : 1 ≤ r) hint
        have hsum_eq : ∑ v ∈ (N.contract Z).ground, z v * (y v : ℝ) =
            ∑ v ∈ N.ground, z v * (y v : ℝ) :=
          Finset.sum_subset Finset.sdiff_subset fun v hvG hv_nsd => by
            have hvZ : v ∈ Z := by by_contra h; exact hv_nsd (Finset.mem_sdiff.mpr ⟨hvG, h⟩)
            rw [(Finset.mem_filter.mp hvZ).2]; simp
        have hz_expand : ∑ v ∈ N.ground, z v * (y v : ℝ) =
            z d₀ + (LB1.map zB).sum + ((r - 1 - s : ℕ) : ℝ) * zB B₀s := by
          have h1 : ∑ v ∈ N.ground, z v * ((if v = d₀ then (1 : ℕ) else 0 : ℕ) : ℝ) = z d₀ := by
            rw [Finset.sum_eq_single d₀]
            · simp
            · intro v _ hne; simp [hne]
            · intro h; exact False.elim (h hd₀)
          have h2 : ∑ v ∈ N.ground, z v * ((LB1.filter (fun B => v ∈ B)).length : ℝ) =
              (LB1.map zB).sum := by
            clear hLlen hLdist hLcovT hZne hy_cov hNZ_ideal hy_con hNZ_ne hNZ_nempty hint hge hsum_eq
            induction LB1 with
            | nil => simp
            | cons B rest ih =>
              have hB := hLmem B (List.mem_cons_self)
              have hBG : B ⊆ N.ground := Finset.Subset.trans (hgr_eq ▸ (hlam B (Finset.mem_filter.mp hB).1).1.1.1)
                (Finset.erase_subset _ _)
              have hstep : ∑ v ∈ N.ground, z v * (((B :: rest).filter (fun B' => v ∈ B')).length : ℝ) =
                  (∑ v ∈ N.ground, if v ∈ B then z v else 0) +
                  ∑ v ∈ N.ground, z v * ((rest.filter (fun B' => v ∈ B')).length : ℝ) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun v _ => ?_
                by_cases hvb : v ∈ B <;> simp [hvb, mul_add, add_comm]
              have hBsum : ∑ v ∈ N.ground, (if v ∈ B then z v else 0) = zB B := by
                rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
                ext v; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun hv => ⟨hBG hv, hv⟩⟩
              rw [hstep, hBsum, ih (fun B' hB' => hLmem B' (List.mem_cons_of_mem _ hB')),
                List.map_cons, List.sum_cons]
          have h3 : ∑ v ∈ N.ground, z v * ((if v ∈ B₀s then k0 else 0 : ℕ) : ℝ) =
              (k0 : ℝ) * zB B₀s := by
            by_cases hlt : s < r - 1
            · have hB₀G : B₀s ⊆ N.ground :=
                Finset.Subset.trans (hgr_eq ▸ (hlam B₀s (Finset.mem_filter.mp (hB₀s hlt)).1).1.1.1)
                  (Finset.erase_subset _ _)
              calc _ = ∑ v ∈ N.ground, if v ∈ B₀s then (k0 : ℝ) * z v else 0 :=
                    Finset.sum_congr rfl fun v _ => by split_ifs <;> simp [mul_comm]
                _ = ∑ v ∈ B₀s, (k0 : ℝ) * z v := by
                    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
                    ext v; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun hv => ⟨hB₀G hv, hv⟩⟩
                _ = (k0 : ℝ) * zB B₀s := by rw [← Finset.mul_sum]
            · have hk0z : k0 = 0 := by omega
              simp [hk0z]
          have hadd : ∑ v ∈ N.ground, z v * (y v : ℝ) =
              ∑ v ∈ N.ground, z v * ((if v = d₀ then (1 : ℕ) else 0 : ℕ) : ℝ) +
              ∑ v ∈ N.ground, z v * ((LB1.filter (fun B => v ∈ B)).length : ℝ) +
              ∑ v ∈ N.ground, z v * ((if v ∈ B₀s then k0 else 0 : ℕ) : ℝ) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => by simp only [y]; push_cast; ring
          rw [hadd, h1, h2, h3]
        linarith
      -- Bucket weighted-mean z-costs: m_S := (∑_{B ∈ FS S} wt B * zB B) / p S (and m₀ for B₀)
      let M_num : Finset α → ℝ := fun S => ∑ B ∈ FS S, wt B * zB B
      let m_avg : Finset α → ℝ := fun S => if p S = 0 then 0 else M_num S / p S
      have hex_min_bucket : ∀ S : Finset α, 0 < p S → ∃ B ∈ FS S, zB B ≤ m_avg S := by
        intro S hppos
        have hne : (FS S).Nonempty := by
          by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
          simp [p, h] at hppos
        rcases Finset.exists_min_image (FS S) zB hne with ⟨Bstar, hBstar, hBmin⟩
        refine ⟨Bstar, hBstar, ?_⟩
        simp only [m_avg, ne_of_gt hppos, ↓reduceIte]
        refine (le_div_iff₀ hppos).mpr ?_
        calc zB Bstar * p S = ∑ B ∈ FS S, wt B * zB Bstar := by
              simp only [p, Finset.mul_sum]; refine Finset.sum_congr rfl fun B _ => by ring
          _ ≤ ∑ B ∈ FS S, wt B * zB B :=
              Finset.sum_le_sum fun B hB => mul_le_mul_of_nonneg_left (hBmin B hB)
                (le_of_lt (hwt_pos B (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1))
      -- Same for B₀: pick B₀s (arbitrary if s = r - 1, min-zB if s < r - 1)
      have hex_B₀s : ∃ B₀s : Finset α, (s < r - 1 → B₀s ∈ B₀) ∧
          ((r - 1 - s : ℕ) : ℝ) * zB B₀s ≤ ∑ B ∈ B₀, wt B * zB B := by
        by_cases hlt : s < r - 1
        · have hB₀_pos : (0 : ℝ) < ∑ B ∈ B₀, wt B := by
            rw [hwt_B₀]; exact_mod_cast (by omega : 0 < r - 1 - s)
          have hB₀_ne : B₀.Nonempty := by
            by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
            rw [h, Finset.sum_empty] at hB₀_pos; linarith
          rcases Finset.exists_min_image B₀ zB hB₀_ne with ⟨B₀s, hB₀s, hmin0⟩
          refine ⟨B₀s, fun _ => hB₀s, ?_⟩
          rw [← hwt_B₀, Finset.sum_mul]
          exact Finset.sum_le_sum fun B hB =>
            mul_le_mul_of_nonneg_left (hmin0 B hB) (le_of_lt (hwt_pos B (Finset.mem_filter.mp hB).1))
        · have hk0 : r - 1 - s = 0 := by omega
          have hB₀_emp : B₀ = ∅ := by
            by_contra h
            rcases Finset.nonempty_iff_ne_empty.mpr h with ⟨B, hB⟩
            have hpos : 0 < ∑ B' ∈ B₀, wt B' :=
              lt_of_lt_of_le (hwt_pos B (Finset.mem_filter.mp hB).1)
                (Finset.single_le_sum (fun B' hB' => le_of_lt (hwt_pos B' (Finset.mem_filter.mp hB').1)) hB)
            rw [hwt_B₀, hk0] at hpos; simp at hpos
          exact ⟨∅, fun h => False.elim (hlt h), by simp [hk0, hB₀_emp]⟩
      rcases hex_B₀s with ⟨B₀s, hB₀s_mem, hB₀s_le⟩
      -- Note p ∅ ≥ 2 > 0
      have hp_nn : ∀ S, 0 ≤ p S := fun S =>
        Finset.sum_nonneg fun B hB => le_of_lt (hwt_pos B (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1)
      have hp_empty_pos : 0 < p ∅ := by
        have h1 : (2 : ℝ) ≤ (s : ℝ) - (T.card : ℝ) := by
          have : (T.card : ℝ) + 2 ≤ (s : ℝ) := by exact_mod_cast hTle
          linarith
        have hsum_nn : 0 ≤ ∑ S ∈ P2, ((s : ℝ) - 1 - (T.card : ℝ) + (S.card : ℝ)) * p S := by
          refine Finset.sum_nonneg fun S hS => ?_
          have hS2 : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hS).2
          have hcoeff : 0 ≤ (s : ℝ) - 1 - (T.card : ℝ) + (S.card : ℝ) := by linarith
          exact mul_nonneg hcoeff (hp_nn S)
        have h2 : (2 : ℝ) * (1 - q₀) ≤ ∑ S ∈ P2, ((s : ℝ) - 1 - (T.card : ℝ) + (S.card : ℝ)) * p S := by
          calc (2 : ℝ) * (1 - q₀) = ∑ S ∈ P2, 2 * p S := by rw [← Finset.mul_sum]; ring
            _ ≤ _ := Finset.sum_le_sum fun S hS => by
                have hS2 : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hS).2
                have hcoeff : 2 ≤ (s : ℝ) - 1 - (T.card : ℝ) + (S.card : ℝ) := by linarith
                exact mul_le_mul_of_nonneg_right hcoeff (hp_nn S)
        have hq_mul : q₀ * 2 ≤ q₀ * ((s : ℝ) - (T.card : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 hq₀_nn
        linarith [hp_empty]
      rcases hex_min_bucket ∅ hp_empty_pos with ⟨B_emp, hB_emp, hB_emp_le⟩
      -- Branch 0 (weight q₀): when q₀ > 0, pick B_{i} ∈ FS {i} for all i ∈ T
      have hbranch0 : q₀ * (r : ℝ) ≤
          q₀ * (z d₀ + (∑ i ∈ T, m_avg {i}) + ((s : ℝ) - (T.card : ℝ)) * m_avg ∅ +
            ((r - 1 - s : ℕ) : ℝ) * zB B₀s) := by
        by_cases hq0 : q₀ = 0
        · rw [hq0]; simp
        · have hqpos : 0 < q₀ := lt_of_le_of_ne hq₀_nn (Ne.symm hq0)
          refine mul_le_mul_of_nonneg_left ?_ hq₀_nn
          have hp_sing_pos : ∀ i ∈ T, 0 < p {i} := fun i hi => by
            rw [hp_sing i hi]
            have hnn : 0 ≤ ∑ S ∈ P2.filter (fun S => i ∉ S), p S :=
              Finset.sum_nonneg fun S _ => hp_nn S
            linarith
          classical
          let Bsing : α → Finset α := fun i =>
            if hi : i ∈ T then Classical.choose (hex_min_bucket {i} (hp_sing_pos i hi)) else ∅
          have hBsing : ∀ i ∈ T, Bsing i ∈ FS {i} ∧ zB (Bsing i) ≤ m_avg {i} := fun i hi => by
            simp only [Bsing, hi, ↓reduceDIte]; exact Classical.choose_spec (hex_min_bucket {i} (hp_sing_pos i hi))
          let LB1 : List (Finset α) := T.toList.map Bsing ++ List.replicate (s - T.card) B_emp
          have hLlen : LB1.length = s := by
            simp only [LB1, List.length_append, List.length_map, Finset.length_toList, List.length_replicate]
            omega
          have hLmem : ∀ B ∈ LB1, B ∈ B₁ := by
            intro B hB
            simp only [LB1, List.mem_append, List.mem_map, Finset.mem_toList, List.mem_replicate] at hB
            rcases hB with ⟨i, hi, rfl⟩ | ⟨_, rfl⟩
            · exact (Finset.mem_filter.mp (hBsing i hi).1).1
            · exact (Finset.mem_filter.mp hB_emp).1
          have hLdist : LB1.toFinset.card < s := by
            have hsub : LB1.toFinset ⊆ insert B_emp (T.image Bsing) := by
              intro B hB
              rw [List.mem_toFinset] at hB
              simp only [LB1, List.mem_append, List.mem_map, Finset.mem_toList, List.mem_replicate] at hB
              rcases hB with ⟨i, hi, rfl⟩ | ⟨_, rfl⟩
              · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem Bsing hi)
              · exact Finset.mem_insert_self _ _
            have hle := Finset.card_le_card hsub
            have h1 : (insert B_emp (T.image Bsing)).card ≤ (T.image Bsing).card + 1 := Finset.card_insert_le _ _
            have h2 : (T.image Bsing).card ≤ T.card := Finset.card_image_le
            omega
          have hLcovT : ∀ i ∈ T, ∃ B ∈ LB1, i ∈ B := by
            intro i hi
            refine ⟨Bsing i, List.mem_append_left _ (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩), ?_⟩
            have heq := (Finset.mem_filter.mp (hBsing i hi).1).2
            have hi_in : i ∈ Bsing i ∩ T := by rw [heq]; exact Finset.mem_singleton_self i
            exact (Finset.mem_inter.mp hi_in).1
          have hdb := hdet_bound LB1 hLlen hLmem hLdist hLcovT B₀s hB₀s_mem
          have hmap_sum : (LB1.map zB).sum ≤ (∑ i ∈ T, m_avg {i}) + ((s : ℝ) - (T.card : ℝ)) * m_avg ∅ := by
            simp only [LB1, List.map_append, List.sum_append, List.map_map, List.map_replicate,
              List.sum_replicate, nsmul_eq_mul]
            have h1 : (T.toList.map (zB ∘ Bsing)).sum = ∑ i ∈ T, zB (Bsing i) := by
              rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
            have h1le : ∑ i ∈ T, zB (Bsing i) ≤ ∑ i ∈ T, m_avg {i} :=
              Finset.sum_le_sum fun i hi => (hBsing i hi).2
            have hcast : ((s - T.card : ℕ) : ℝ) = (s : ℝ) - (T.card : ℝ) :=
              Nat.cast_sub (by omega)
            rw [h1, hcast]
            have h2le : ((s : ℝ) - (T.card : ℝ)) * zB B_emp ≤ ((s : ℝ) - (T.card : ℝ)) * m_avg ∅ :=
              mul_le_mul_of_nonneg_left hB_emp_le (by
                have hTs : (T.card : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : T.card ≤ s)
                linarith)
            linarith
          linarith
      -- Branch S (weight p S) for every S ∈ P2:
      have hbranchS : ∀ S ∈ P2, p S * (r : ℝ) ≤
          p S * (z d₀ + m_avg S + (∑ i ∈ T \ S, m_avg {i}) +
            ((s : ℝ) - 1 - (T.card : ℝ) + (S.card : ℝ)) * m_avg ∅ +
            ((r - 1 - s : ℕ) : ℝ) * zB B₀s) := by
        intro S hS
        by_cases hp0 : p S = 0
        · rw [hp0]; simp
        · have hppos : 0 < p S := lt_of_le_of_ne (hp_nn S) (Ne.symm hp0)
          refine mul_le_mul_of_nonneg_left ?_ (hp_nn S)
          have hST : S ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
          have hS2 : 2 ≤ S.card := (Finset.mem_filter.mp hS).2
          have hp_sing_pos : ∀ i ∈ T \ S, 0 < p {i} := fun i hi => by
            have hiT := (Finset.mem_sdiff.mp hi).1
            have hiS := (Finset.mem_sdiff.mp hi).2
            rw [hp_sing i hiT]
            have hle : p S ≤ ∑ S' ∈ P2.filter (fun S' => i ∉ S'), p S' :=
              Finset.single_le_sum (fun S' _ => hp_nn S') (Finset.mem_filter.mpr ⟨hS, hiS⟩)
            linarith
          rcases hex_min_bucket S hppos with ⟨BS, hBS, hBS_le⟩
          classical
          let Bsing : α → Finset α := fun i =>
            if hi : i ∈ T \ S then Classical.choose (hex_min_bucket {i} (hp_sing_pos i hi)) else ∅
          have hBsing : ∀ i ∈ T \ S, Bsing i ∈ FS {i} ∧ zB (Bsing i) ≤ m_avg {i} := fun i hi => by
            simp only [Bsing, hi, ↓reduceDIte]; exact Classical.choose_spec (hex_min_bucket {i} (hp_sing_pos i hi))
          have hcard_TS : (T \ S).card = T.card - S.card := by
            have := Finset.card_sdiff_add_card_eq_card hST; omega
          set k_emp := s - 1 - (T \ S).card
          let LB1 : List (Finset α) := BS :: ((T \ S).toList.map Bsing ++ List.replicate k_emp B_emp)
          have hLlen : LB1.length = s := by
            simp only [LB1, List.length_cons, List.length_append, List.length_map,
              Finset.length_toList, List.length_replicate]
            omega
          have hLmem : ∀ B ∈ LB1, B ∈ B₁ := by
            intro B hB
            simp only [LB1, List.mem_cons, List.mem_append, List.mem_map, Finset.mem_toList,
              List.mem_replicate] at hB
            rcases hB with rfl | ⟨i, hi, rfl⟩ | ⟨_, rfl⟩
            · exact (Finset.mem_filter.mp hBS).1
            · exact (Finset.mem_filter.mp (hBsing i hi).1).1
            · exact (Finset.mem_filter.mp hB_emp).1
          have hLdist : LB1.toFinset.card < s := by
            have hsub : LB1.toFinset ⊆ insert BS (insert B_emp ((T \ S).image Bsing)) := by
              intro B hB
              rw [List.mem_toFinset] at hB
              simp only [LB1, List.mem_cons, List.mem_append, List.mem_map, Finset.mem_toList,
                List.mem_replicate] at hB
              rcases hB with rfl | ⟨i, hi, rfl⟩ | ⟨_, rfl⟩
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Bsing hi))
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            have hle := Finset.card_le_card hsub
            have h1 := Finset.card_insert_le BS (insert B_emp ((T \ S).image Bsing))
            have h2 := Finset.card_insert_le B_emp ((T \ S).image Bsing)
            have h3 : ((T \ S).image Bsing).card ≤ (T \ S).card := Finset.card_image_le
            omega
          have hLcovT : ∀ i ∈ T, ∃ B ∈ LB1, i ∈ B := by
            intro i hiT
            by_cases hiS : i ∈ S
            · refine ⟨BS, List.mem_cons_self, ?_⟩
              have heq := (Finset.mem_filter.mp hBS).2
              exact (Finset.mem_inter.mp (heq.symm ▸ hiS)).1
            · have hiTS : i ∈ T \ S := Finset.mem_sdiff.mpr ⟨hiT, hiS⟩
              refine ⟨Bsing i, List.mem_cons_of_mem _ (List.mem_append_left _
                (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hiTS, rfl⟩)), ?_⟩
              have heq := (Finset.mem_filter.mp (hBsing i hiTS).1).2
              exact (Finset.mem_inter.mp (by rw [heq]; exact Finset.mem_singleton_self i)).1
          have hdb := hdet_bound LB1 hLlen hLmem hLdist hLcovT B₀s hB₀s_mem
          have hmap_sum : (LB1.map zB).sum ≤ m_avg S + (∑ i ∈ T \ S, m_avg {i}) +
              ((s : ℝ) - 1 - (T.card : ℝ) + (S.card : ℝ)) * m_avg ∅ := by
            simp only [LB1, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
              List.map_map, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
            have h1 : ((T \ S).toList.map (zB ∘ Bsing)).sum = ∑ i ∈ T \ S, zB (Bsing i) := by
              rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
            have h1le : ∑ i ∈ T \ S, zB (Bsing i) ≤ ∑ i ∈ T \ S, m_avg {i} :=
              Finset.sum_le_sum fun i hi => (hBsing i hi).2
            have hk_cast : (k_emp : ℝ) = (s : ℝ) - 1 - (T.card : ℝ) + (S.card : ℝ) := by
              have hS_le_T : S.card ≤ T.card := Finset.card_le_card hST
              have h1' : k_emp + 1 + T.card = s + S.card := by omega
              have h2' : (k_emp : ℝ) + 1 + (T.card : ℝ) = (s : ℝ) + (S.card : ℝ) := by exact_mod_cast h1'
              linarith
            rw [h1, hk_cast]
            have hcoeff_nn : 0 ≤ (s : ℝ) - 1 - (T.card : ℝ) + (S.card : ℝ) := by
              rw [← hk_cast]; exact Nat.cast_nonneg _
            have h2le := mul_le_mul_of_nonneg_left hB_emp_le hcoeff_nn
            linarith
          linarith
      -- Sum hbranch0 and ∑_{S ∈ P2} hbranchS S: LHS = r, RHS = z d₀ + ∑_{B ∈ Bset} wt B * zB B = z(V) = r - δ < r!
      have htot_ineq := add_le_add hbranch0 (Finset.sum_le_sum hbranchS)
      have hlhs : q₀ * (r : ℝ) + ∑ S ∈ P2, p S * (r : ℝ) = (r : ℝ) := by
        rw [← Finset.sum_mul]; ring
      -- Simplify the RHS into z d₀ + ∑_{S ∈ T.powerset} M_num S + ∑_{B ∈ B₀} wt B * zB B
      have hp_mul_m : ∀ S, p S * m_avg S = M_num S := by
        intro S
        by_cases hp0 : p S = 0
        · simp only [m_avg, hp0, ↓reduceIte, mul_zero]
          have hFS_emp : FS S = ∅ := by
            by_contra h
            rcases Finset.nonempty_iff_ne_empty.mpr h with ⟨B, hB⟩
            have hpos : 0 < p S := lt_of_lt_of_le
              (hwt_pos B (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1)
              (Finset.single_le_sum (fun B' hB' => le_of_lt (hwt_pos B' (Finset.mem_filter.mp (Finset.mem_filter.mp hB').1).1)) hB)
            linarith
          simp [M_num, hFS_emp]
        · simp only [m_avg, hp0, ↓reduceIte]; field_simp
      have hrhs_eq :
          q₀ * (z d₀ + (∑ i ∈ T, m_avg {i}) + ((s : ℝ) - (T.card : ℝ)) * m_avg ∅ +
            ((r - 1 - s : ℕ) : ℝ) * zB B₀s) +
          ∑ S ∈ P2, p S * (z d₀ + m_avg S + (∑ i ∈ T \ S, m_avg {i}) +
            ((s : ℝ) - 1 - (T.card : ℝ) + (S.card : ℝ)) * m_avg ∅ +
            ((r - 1 - s : ℕ) : ℝ) * zB B₀s) =
          z d₀ + (M_num ∅ + (∑ i ∈ T, M_num {i}) + ∑ S ∈ P2, M_num S) +
          ((r - 1 - s : ℕ) : ℝ) * zB B₀s := by
        -- Expand each of the 5 terms!
        have hexp_S : ∑ S ∈ P2, p S * (z d₀ + m_avg S + (∑ i ∈ T \ S, m_avg {i}) +
              ((s : ℝ) - 1 - (T.card : ℝ) + (S.card : ℝ)) * m_avg ∅ +
              ((r - 1 - s : ℕ) : ℝ) * zB B₀s) =
            (∑ S ∈ P2, p S) * z d₀ + (∑ S ∈ P2, M_num S) +
            (∑ S ∈ P2, p S * ∑ i ∈ T \ S, m_avg {i}) +
            (∑ S ∈ P2, ((s : ℝ) - 1 - (T.card : ℝ) + (S.card : ℝ)) * p S) * m_avg ∅ +
            (∑ S ∈ P2, p S) * (((r - 1 - s : ℕ) : ℝ) * zB B₀s) := by
          have h1 : ∀ S ∈ P2, p S * (z d₀ + m_avg S + (∑ i ∈ T \ S, m_avg {i}) +
              ((s : ℝ) - 1 - (T.card : ℝ) + (S.card : ℝ)) * m_avg ∅ +
              ((r - 1 - s : ℕ) : ℝ) * zB B₀s) =
              p S * z d₀ + M_num S + p S * (∑ i ∈ T \ S, m_avg {i}) +
              (((s : ℝ) - 1 - (T.card : ℝ) + (S.card : ℝ)) * p S) * m_avg ∅ +
              p S * (((r - 1 - s : ℕ) : ℝ) * zB B₀s) := by
            intro S _; have := hp_mul_m S; ring_nf; linarith
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
        have hsing_comb : q₀ * (∑ i ∈ T, m_avg {i}) + (∑ S ∈ P2, p S * ∑ i ∈ T \ S, m_avg {i}) =
            ∑ i ∈ T, M_num {i} := by
          have hswap : ∑ S ∈ P2, p S * ∑ i ∈ T \ S, m_avg {i} =
              ∑ i ∈ T, (∑ S ∈ P2.filter (fun S => i ∉ S), p S) * m_avg {i} := by
            calc ∑ S ∈ P2, p S * ∑ i ∈ T \ S, m_avg {i}
                = ∑ S ∈ P2, ∑ i ∈ T, if i ∉ S then p S * m_avg {i} else 0 := by
                  refine Finset.sum_congr rfl fun S _ => ?_
                  rw [Finset.mul_sum, ← Finset.sum_filter]
                  refine Finset.sum_congr ?_ (fun _ _ => rfl)
                  ext i; simp [Finset.mem_sdiff]
              _ = ∑ i ∈ T, ∑ S ∈ P2, if i ∉ S then p S * m_avg {i} else 0 := Finset.sum_comm
              _ = ∑ i ∈ T, (∑ S ∈ P2.filter (fun S => i ∉ S), p S) * m_avg {i} := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_mul, ← Finset.sum_filter]
          rw [hswap, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [← hp_mul_m {i}, hp_sing i hi]; ring
        have hemp_comb : q₀ * (((s : ℝ) - (T.card : ℝ)) * m_avg ∅) +
            (∑ S ∈ P2, ((s : ℝ) - 1 - (T.card : ℝ) + (S.card : ℝ)) * p S) * m_avg ∅ = M_num ∅ := by
          rw [← hp_mul_m ∅, hp_empty]; ring
        rw [hexp_S]
        have hq_add : q₀ + ∑ S ∈ P2, p S = 1 := by ring
        have hzd : q₀ * z d₀ + (∑ S ∈ P2, p S) * z d₀ = z d₀ := by
          calc q₀ * z d₀ + (∑ S ∈ P2, p S) * z d₀ = (q₀ + ∑ S ∈ P2, p S) * z d₀ := by ring
            _ = z d₀ := by rw [hq_add, one_mul]
        have hB0d : q₀ * (((r - 1 - s : ℕ) : ℝ) * zB B₀s) +
            (∑ S ∈ P2, p S) * (((r - 1 - s : ℕ) : ℝ) * zB B₀s) =
            ((r - 1 - s : ℕ) : ℝ) * zB B₀s := by
          calc _ = (q₀ + ∑ S ∈ P2, p S) * (((r - 1 - s : ℕ) : ℝ) * zB B₀s) := by ring
            _ = _ := by rw [hq_add, one_mul]
        linarith [hzd, hB0d, hsing_comb, hemp_comb]
      -- Total M_num over ∅, singletons, P2 equals ∑ B ∈ B₁, wt B * zB B
      have hM_tot : M_num ∅ + (∑ i ∈ T, M_num {i}) + ∑ S ∈ P2, M_num S =
          ∑ B ∈ B₁, wt B * zB B := by
        let P1 := T.image (fun i => ({i} : Finset α))
        have hP1_sum : ∑ S ∈ P1, M_num S = ∑ i ∈ T, M_num {i} :=
          Finset.sum_image fun a _ b _ h => Finset.singleton_injective h
        have hdisj1 : Disjoint ({∅} : Finset (Finset α)) P1 := by
          rw [Finset.disjoint_singleton_left]; intro h
          rcases Finset.mem_image.mp h with ⟨a, _, ha⟩; exact Finset.singleton_ne_empty a ha
        have hdisj2 : Disjoint (insert ∅ P1) P2 := by
          rw [Finset.disjoint_left]; intro S h1 h2
          have hge2 := (Finset.mem_filter.mp h2).2
          rcases Finset.mem_insert.mp h1 with rfl | hP1
          · simp at hge2
          · rcases Finset.mem_image.mp hP1 with ⟨a, _, rfl⟩; simp at hge2
        have hunion : T.powerset = insert ∅ P1 ∪ P2 := by
          ext S; simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_insert, P1, P2,
            Finset.mem_image, Finset.mem_filter]
          constructor
          · intro hST
            by_cases hc0 : S.card = 0
            · left; left; exact Finset.card_eq_zero.mp hc0
            · by_cases hc1 : S.card = 1
              · left; right; rcases Finset.card_eq_one.mp hc1 with ⟨a, rfl⟩
                exact ⟨a, hST (Finset.mem_singleton_self a), rfl⟩
              · right; exact ⟨hST, by omega⟩
          · rintro ((rfl | ⟨a, ha, rfl⟩) | ⟨hST, _⟩)
            · exact Finset.empty_subset _
            · exact Finset.singleton_subset_iff.mpr ha
            · exact hST
        have hpart : M_num ∅ + (∑ i ∈ T, M_num {i}) + ∑ S ∈ P2, M_num S = ∑ S ∈ T.powerset, M_num S := by
          rw [hunion, Finset.sum_union hdisj2, Finset.sum_insert (Finset.disjoint_singleton_left.mp hdisj1), hP1_sum]
        rw [hpart]
        calc ∑ S ∈ T.powerset, ∑ B ∈ FS S, wt B * zB B
            = ∑ S ∈ T.powerset, ∑ B ∈ B₁, if B ∩ T = S then wt B * zB B else 0 :=
              Finset.sum_congr rfl fun S _ => Finset.sum_filter _ _
          _ = ∑ B ∈ B₁, ∑ S ∈ T.powerset, if B ∩ T = S then wt B * zB B else 0 := Finset.sum_comm
          _ = ∑ B ∈ B₁, wt B * zB B := by
              refine Finset.sum_congr rfl fun B _ => ?_
              rw [Finset.sum_eq_single (B ∩ T)]
              · simp
              · intro S _ hne; exact if_neg hne.symm
              · intro h; exact False.elim (h (Finset.mem_powerset.mpr Finset.inter_subset_right))
      -- And z d₀ + ∑_{B ∈ Bset} wt B * zB B = ∑_{v ∈ N.ground} z v = r - δ < r!
      have hsum_zV : z d₀ + ∑ B ∈ Bset, wt B * zB B = ∑ v ∈ N.ground, z v := by
        have hW_eq : ∑ B ∈ Bset, wt B * zB B = ∑ w ∈ W, z w := by
          calc ∑ B ∈ Bset, wt B * ∑ v ∈ B, z v
              = ∑ B ∈ Bset, ∑ w ∈ W, if w ∈ B then wt B * z w else 0 := by
                refine Finset.sum_congr rfl fun B hB => ?_
                rw [Finset.mul_sum, ← Finset.sum_filter]
                refine Finset.sum_congr ?_ (fun _ _ => rfl)
                ext w; simp only [Finset.mem_filter]
                exact ⟨fun hw => ⟨hgr_eq ▸ (hlam B hB).1.1.1 hw, hw⟩, fun h => h.2⟩
            _ = ∑ w ∈ W, ∑ B ∈ Bset, if w ∈ B then wt B * z w else 0 := Finset.sum_comm
            _ = ∑ w ∈ W, z w * (((r : ℝ) - 1) * ∑ B ∈ Bset, if w ∈ B then lam B else 0) := by
                refine Finset.sum_congr rfl fun w _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun B _ => by simp only [wt]; split_ifs <;> ring
            _ = ∑ w ∈ W, z w := by
                refine Finset.sum_congr rfl fun w hw => ?_
                rw [hdeg_W w hw]; field_simp
        rw [hW_eq, Finset.add_sum_erase N.ground z hd₀]
      rw [hlhs, hrhs_eq, hM_tot] at htot_ineq
      have hB_tot : ∑ B ∈ B₁, wt B * zB B + ∑ B ∈ B₀, wt B * zB B = ∑ B ∈ Bset, wt B * zB B := by
        rw [← Finset.sum_union hdisj_B10, hB_union]
      linarith
    refine ⟨hgt1, ?_⟩
    -- Deduce 3 ≤ T.card from 1 < ∑_{|S| ≥ 2} p S!
    by_contra hlt3
    have hcases : T.card = 1 ∨ T.card = 2 := by omega
    rcases hcases with hc1 | hc2
    · have hP2_emp : P2 = ∅ := by
        ext S; simp only [P2, Finset.mem_filter, Finset.mem_powerset, Finset.notMem_empty, iff_false]
        rintro ⟨hST, hS2⟩; have := Finset.card_le_card hST; omega
      rw [hP2_emp, Finset.sum_empty] at hgt1; linarith
    · rcases Finset.card_eq_two.mp hc2 with ⟨a, b, hab, rfl⟩
      have hP2_eq : P2 = {{a, b}} := by
        ext S; simp only [P2, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        constructor
        · rintro ⟨hST, hS2⟩
          exact Finset.eq_of_subset_of_card_le hST (by rw [Finset.card_pair hab]; omega)
        · rintro rfl; exact ⟨Finset.Subset.refl _, by rw [Finset.card_pair hab]⟩
      rw [hP2_eq, Finset.sum_singleton] at hgt1
      have hle1 : p {a, b} ≤ 1 := by
        rw [← hp_marg a (Finset.mem_insert_self a {b})]
        exact Finset.single_le_sum (f := p)
          (fun S _ => Finset.sum_nonneg fun B hB =>
            le_of_lt (hwt_pos B (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1))
          (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), Finset.mem_insert_self _ _⟩)
      linarith
  -- Final corollary: s = r - 1 → 4 ≤ s → 3 ≤ (N₀.contract U₁).tau
  refine ⟨hpart1, hpart2, hpart3, hpart4, ?_⟩
  intro hs_eq hs4
  have hN₀U₁_nempty : ∅ ∉ (N₀.contract U₁).edges := by
    intro hem
    rcases (Clutter.mem_minimalize.mp hem).1 |> Finset.mem_image.mp with ⟨e, heN₀, he_eq⟩
    have hcard : r ≤ e.card := hmin ▸ Clutter.minEdgeSize_le_card (Finset.mem_filter.mp heN₀).1
    have hsub : e ⊆ U₁ := Finset.sdiff_eq_empty_iff_subset.mp he_eq
    have hle := Finset.card_le_card hsub; omega
  have hN₀U₁_ne : (N₀.contract U₁).edges.Nonempty := by
    rcases hN₀_ne with ⟨e₀, he₀⟩
    rcases Clutter.exists_minimalize_subset (S := N₀.edges.image (fun f => f \ U₁))
      (Finset.mem_image.mpr ⟨e₀, he₀, rfl⟩) with ⟨e', he', _⟩
    exact ⟨e', he'⟩
  rcases exists_isCover_card_eq_tau hN₀U₁_nempty with ⟨T, hTcov, hTcard⟩
  have hT1 : 1 ≤ T.card := by
    rw [hTcard]; exact one_le_tau_of_edges_nonempty hN₀U₁_ne hN₀U₁_nempty
  by_contra hlt3
  have hTle : T.card + 2 ≤ s := by omega
  have hgr_N₀U₁ : (N₀.contract U₁).ground = X := by
    ext x; simp [N₀, Clutter.delete, Clutter.contract, X, W, Finset.mem_sdiff, Finset.mem_erase, and_comm]
  have hTX : T ⊆ X := hgr_N₀U₁ ▸ hTcov.1
  -- Since s = r - 1, B₀ = ∅ for (Bset0, lam0)!
  have hB₀_emp : ∀ B ∈ Bset0.filter (fun B => Disjoint B U₁), Disjoint T B := by
    intro B hB
    exfalso
    have hB0 : (B ∩ U₁).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp (Finset.mem_filter.mp hB).2)
    have hBt := (Finset.mem_filter.mp hB).1
    have hrm1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (6 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr6
      linarith
    have hdc : ∑ B' ∈ Bset0, lam0 B' * ((B' ∩ U₁).card : ℝ) = 1 := by
      have h1 : (s : ℝ) / ((r : ℝ) - 1) = ∑ B' ∈ Bset0, lam0 B' * ((B' ∩ U₁).card : ℝ) := by
        calc (s : ℝ) / ((r : ℝ) - 1) = ∑ _u ∈ U₁, (1 / ((r : ℝ) - 1)) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ = ∑ u ∈ U₁, ∑ B' ∈ Bset0, if u ∈ B' then lam0 B' else 0 :=
              Finset.sum_congr rfl fun u hu => (hdeg_W0 u (hU₁_subW hu)).symm
          _ = ∑ B' ∈ Bset0, ∑ u ∈ U₁, if u ∈ B' then lam0 B' else 0 := Finset.sum_comm
          _ = ∑ B' ∈ Bset0, lam0 B' * ((B' ∩ U₁).card : ℝ) := by
              refine Finset.sum_congr rfl fun B' _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
              congr 2; congr 1; ext u; simp [Finset.mem_inter, and_comm]
      rw [← h1, hs_eq, Nat.cast_sub (by omega : 1 ≤ r)]; simp [div_self (ne_of_gt hrm1_pos)]
    have hstrict : ∑ B' ∈ Bset0, lam0 B' * ((B' ∩ U₁).card : ℝ) < ∑ B' ∈ Bset0, lam0 B' * 1 := by
      refine Finset.sum_lt_sum (fun B' hB' => ?_) ⟨B, hBt, ?_⟩
      · have h1 : ((B' ∩ U₁).card : ℝ) ≤ 1 := by exact_mod_cast hB_U₁0 B' hB'
        exact mul_le_mul_of_nonneg_left h1 (le_of_lt (hlam0 B' hB').2)
      · rw [hB0]; simp [(hlam0 B hBt).2]
    have hsum1 : ∑ B' ∈ Bset0, lam0 B' * 1 = 1 := by simpa using hsum_lam0
    linarith
  have hge3 := (hpart4 Bset0 lam0 hlam0 hsum_lam0 hdeg_W0 hB_U₁0 T hTX hTcov hT1 hTle hB₀_emp).2
  omega

/-! ### Theorem 4.5 (`thm:r8-extinct`) and Corollary 4.6 (`cor:r3to8`) -/

set_option maxHeartbeats 2400000 in
/-- Theorem 4.5 (`thm:r8-extinct`): Exclusion of `|U₁| = 6` for all `r ≥ 8` (forcing `|U₁| ≥ 7`)
and complete exclusion of `r = 8, |U₁| = 7`. -/
theorem theorem_4_5_proved (hL22 : Lemma22Poly α) (hL23Jk : Lemma23Jk)
    (hL24 : Lemma24BasicMM α) :
    (∀ (r : ℕ) (N : Clutter α) (d₀ : α),
      8 ≤ r → N.IsMinorMinimalNonRIdeal r → N.minEdgeSize = r →
      d₀ ∈ N.ground → (∀ h ∈ N.minEdges, d₀ ∈ h) →
      (N.commonApexU1 d₀).card ≠ 6 ∧ 7 ≤ (N.commonApexU1 d₀).card) ∧
    (∀ (N : Clutter α) (d₀ : α),
      N.IsMinorMinimalNonRIdeal 8 → N.minEdgeSize = 8 →
      d₀ ∈ N.ground → (∀ h ∈ N.minEdges, d₀ ∈ h) →
      (N.commonApexU1 d₀).card = 7 → False) := by
  classical
  constructor
  · -- Part (1): For r ≥ 8, |U₁| ≠ 6 (and hence |U₁| ≥ 7)
    intro r N d₀ hr8 hmm hmin hd₀ hapex
    have hr3 : 3 ≤ r := by omega
    have hr4 : 4 ≤ r := by omega
    set W := N.ground.erase d₀
    set N₀ := N.delete {d₀}
    set U₁ := N.commonApexU1 d₀
    set X := W \ U₁
    set Δ := N.nextEdgeSize - r
    have h41 := theorem_4_1_proved hL22 hL23Jk hL24 r hr3 N hmm hmin d₀ hd₀ hapex
    rcases h41 with ⟨hN₀_ne, hΔ1, _, Bset, lam, hlam, hsum_lam, hdeg_W, hBexact, hBcard_ge,
      _, _, _, hU₁_ne, _, hB_U₁, _, hU₁_le, hsink_ge, hNG_le, _, _, _, _, hB_disj, hU₁_dich, _, _⟩
    have hU₁_def : N.commonApexU1 d₀ = U₁ := rfl
    have hΔ_def : N.nextEdgeSize - r = Δ := rfl
    rw [hU₁_def, hΔ_def] at hU₁_dich
    suffices hne6 : U₁.card ≠ 6 by
      refine ⟨hne6, ?_⟩
      rcases hU₁_dich with h | h
      · omega
      · have h6 : 6 ≤ (Δ + 1) * (Δ + 2) := by nlinarith [hΔ1]
        omega
    intro hU₁_6
    have hΔ_eq1 : Δ = 1 := by
      rcases hU₁_dich with h | h
      · omega
      · nlinarith [hΔ1]
    have hU₁_subW : U₁ ⊆ W := Finset.filter_subset _ _
    have hgr_eq : (N.contract {d₀}).ground = W := by ext x; simp [Clutter.contract, W, and_comm]
    -- Every B ∈ Bset has |B| = 3!
    have hB_card3 : ∀ B ∈ Bset, B.card = 3 := by
      intro B hB
      have hge := (hBcard_ge B hB).2
      have hcap := (hB_disj B hB).2.2.1
      have hBU : (B ∩ U₁).card ≤ 1 := hB_U₁ B hB
      rw [hU₁_def, hΔ_def, hΔ_eq1] at hcap
      omega
    have hW_card : W.card = 3 * (r - 1) := by
      have hrm1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
        have hr8r : (8 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr8
        linarith
      have hdc : (W.card : ℝ) / ((r : ℝ) - 1) = ∑ B ∈ Bset, lam B * (B.card : ℝ) := by
        calc (W.card : ℝ) / ((r : ℝ) - 1) = ∑ _w ∈ W, (1 / ((r : ℝ) - 1)) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ = ∑ w ∈ W, ∑ B ∈ Bset, if w ∈ B then lam B else 0 :=
              Finset.sum_congr rfl fun w hw => (hdeg_W w hw).symm
          _ = ∑ B ∈ Bset, ∑ w ∈ W, if w ∈ B then lam B else 0 := Finset.sum_comm
          _ = ∑ B ∈ Bset, lam B * (B.card : ℝ) := by
              refine Finset.sum_congr rfl fun B hB => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
              congr 2; congr 1; ext w; simp only [Finset.mem_filter]
              exact ⟨fun h => h.2, fun hw => ⟨hgr_eq ▸ (hlam B hB).1.1.1 hw, hw⟩⟩
      have hsum3 : ∑ B ∈ Bset, lam B * (B.card : ℝ) = 3 := by
        calc _ = ∑ B ∈ Bset, lam B * 3 := Finset.sum_congr rfl fun B hB => by rw [hB_card3 B hB]; norm_num
          _ = 3 := by rw [← Finset.sum_mul, hsum_lam]; ring
      rw [hsum3] at hdc
      have hWr : (W.card : ℝ) = 3 * ((r - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp; linarith [(div_eq_iff (ne_of_gt hrm1_pos)).mp hdc]
      exact_mod_cast hWr
    have hX_card : X.card = 3 * r - 9 := by
      have hadd : X.card + U₁.card = W.card := Finset.card_sdiff_add_card_eq_card hU₁_subW
      omega
    -- Every x ∈ X has |Σ(x)| ∈ {2, 3}
    have hsig_bounds : ∀ x ∈ X, 2 ≤ (N.sinkSet d₀ x).card ∧ (N.sinkSet d₀ x).card ≤ 3 := by
      intro x hxX
      have hlo : 2 ≤ (N.sinkSet d₀ x).card := by have := hsink_ge x hxX; omega
      refine ⟨hlo, ?_⟩
      -- Pick B ∈ Bset containing x
      have hex_B : ∃ B ∈ Bset, x ∈ B := by
        by_contra h; push Not at h
        have h0 : (∑ B ∈ Bset, if x ∈ B then lam B else 0) = 0 :=
          Finset.sum_eq_zero fun B hB => if_neg (h B hB)
        rw [hdeg_W x (Finset.mem_sdiff.mp hxX).1] at h0
        have hrm1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
          have hr8r : (8 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr8
          linarith
        have : (0 : ℝ) < 1 / ((r : ℝ) - 1) := by positivity
        linarith
      rcases hex_B with ⟨B, hB, hxB⟩
      have hsub := (hB_disj B hB).1
      have hdisj := (hB_disj B hB).2.1
      have hxBU : x ∈ B \ U₁ := Finset.mem_sdiff.mpr ⟨hxB, (Finset.mem_sdiff.mp hxX).2⟩
      have hsum_le : ∑ y ∈ B \ U₁, (N.sinkSet d₀ y).card ≤ (U₁ \ B).card := by
        have hbi : ((B \ U₁).biUnion (fun y => N.sinkSet d₀ y)).card =
            ∑ y ∈ B \ U₁, (N.sinkSet d₀ y).card :=
          Finset.card_biUnion fun y₁ hy₁ y₂ hy₂ hne =>
            hdisj ((Finset.coe_sdiff B U₁).symm ▸ Finset.mem_coe.mpr hy₁)
              ((Finset.coe_sdiff B U₁).symm ▸ Finset.mem_coe.mpr hy₂) hne
        rw [← hbi]
        exact Finset.card_le_card fun u hu => by
          rcases Finset.mem_biUnion.mp hu with ⟨y, hy, huy⟩; exact hsub y hy huy
      have haddB := Finset.card_sdiff_add_card_inter B U₁
      have haddU := Finset.card_sdiff_add_card_inter U₁ B
      rw [Finset.inter_comm] at haddU
      have hB3 := hB_card3 B hB
      have hBU : (B ∩ U₁).card ≤ 1 := hB_U₁ B hB
      have hsp := Finset.add_sum_erase (B \ U₁) (fun y => (N.sinkSet d₀ y).card) hxBU
      have hrest_ge : 2 * ((B \ U₁).erase x).card ≤ ∑ y ∈ (B \ U₁).erase x, (N.sinkSet d₀ y).card := by
        calc 2 * ((B \ U₁).erase x).card = ∑ _y ∈ (B \ U₁).erase x, 2 := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ _ := Finset.sum_le_sum fun y hy => by
              have hyX : y ∈ X := Finset.mem_sdiff.mpr
                ⟨hgr_eq ▸ (hlam B hB).1.1.1 (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hy)).1,
                 (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hy)).2⟩
              have := hsink_ge y hyX; omega
      rw [Finset.card_erase_of_mem hxBU] at hrest_ge
      omega
    -- Bipartite count: n₃ + ∑ def(u) = 6
    let V₂ := X.filter (fun x => (N.sinkSet d₀ x).card = 2)
    let V₃ := X.filter (fun x => (N.sinkSet d₀ x).card = 3)
    have hbip : ∑ x ∈ X, (N.sinkSet d₀ x).card = ∑ u ∈ U₁, (N.sinkNeighbors d₀ u).card := by
      calc ∑ x ∈ X, (N.sinkSet d₀ x).card
          = ∑ x ∈ X, ∑ u ∈ U₁, if u ∈ N.sinkSet d₀ x then 1 else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1; ext u; simp only [Finset.mem_filter]
            exact ⟨fun h => ⟨(Finset.mem_filter.mp h).1, h⟩, fun h => h.2⟩
        _ = ∑ u ∈ U₁, ∑ x ∈ X, if u ∈ N.sinkSet d₀ x then 1 else 0 := Finset.sum_comm
        _ = ∑ u ∈ U₁, (N.sinkNeighbors d₀ u).card := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; rfl
    have hn3_eq : V₃.card + ∑ u ∈ U₁, ((r - 2) - (N.sinkNeighbors d₀ u).card) = 6 := by
      have hX_sum : ∑ x ∈ X, (N.sinkSet d₀ x).card = 2 * X.card + V₃.card := by
        have h1 : ∀ x ∈ X, (N.sinkSet d₀ x).card = 2 + if (N.sinkSet d₀ x).card = 3 then 1 else 0 := by
          intro x hx; have := hsig_bounds x hx; by_cases h3 : (N.sinkSet d₀ x).card = 3 <;> simp [h3] <;> omega
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm,
          ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have hU_sum : (∑ u ∈ U₁, (N.sinkNeighbors d₀ u).card) +
          ∑ u ∈ U₁, ((r - 2) - (N.sinkNeighbors d₀ u).card) = 6 * (r - 2) := by
        rw [← Finset.sum_add_distrib]
        calc ∑ u ∈ U₁, ((N.sinkNeighbors d₀ u).card + ((r - 2) - (N.sinkNeighbors d₀ u).card))
            = ∑ _u ∈ U₁, (r - 2) := Finset.sum_congr rfl fun u hu => Nat.add_sub_of_le (hNG_le u hu)
          _ = 6 * (r - 2) := by rw [Finset.sum_const, smul_eq_mul, hU₁_6]
      omega
    have h44 := lemma_4_4_proved hL22 hL23Jk hL24 r hr4 N hmm hmin d₀ hd₀ hapex
    -- Pairwise star-disjointness for ALL distinct u, w ∈ U₁!
    have hstars_disj : ∀ u ∈ U₁, ∀ w ∈ U₁, u ≠ w → Disjoint (N.minEdgeStar u) (N.minEdgeStar w) := by
      intro u hu w hw huw
      rw [Finset.disjoint_left]
      intro fStar hf1 hf2
      have hmin_f := (Finset.mem_filter.mp hf1).1
      have huf := (Finset.mem_filter.mp hf1).2
      have hwf := (Finset.mem_filter.mp hf2).2
      have hd₀f := hapex fStar hmin_f
      have hcard_f : fStar.card = r := by rw [← hmin]; exact (Finset.mem_filter.mp hmin_f).2
      -- N_G(u) ∪ N_G(w) ⊆ fStar \ {d₀, u, w} (size r - 3)
      have hsub_u : N.sinkNeighbors d₀ u ⊆ fStar \ ({d₀, u, w} : Finset α) := by
        intro x hx
        have hxX := (Finset.mem_filter.mp hx).1
        have hu_sink := (Finset.mem_filter.mp hx).2
        have hud₀ : u ≠ d₀ := (Finset.mem_erase.mp (hU₁_subW hu)).1
        have hfg : fStar.erase d₀ ∈ N.linkStar d₀ u :=
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨fStar, Finset.mem_filter.mpr ⟨hmin_f, hd₀f⟩, rfl⟩,
            Finset.mem_erase.mpr ⟨hud₀, huf⟩⟩
        have hxf : x ∈ fStar := Finset.mem_of_mem_erase (Finset.mem_filter.mp ((Finset.mem_filter.mp hu_sink).2 hfg)).2
        refine Finset.mem_sdiff.mpr ⟨hxf, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
        exact ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hxX).1).1,
          fun h => (Finset.mem_sdiff.mp hxX).2 (h ▸ hu),
          fun h => (Finset.mem_sdiff.mp hxX).2 (h ▸ hw)⟩
      have hsub_w : N.sinkNeighbors d₀ w ⊆ fStar \ ({d₀, u, w} : Finset α) := by
        intro x hx
        have hxX := (Finset.mem_filter.mp hx).1
        have hw_sink := (Finset.mem_filter.mp hx).2
        have hwd₀ : w ≠ d₀ := (Finset.mem_erase.mp (hU₁_subW hw)).1
        have hfg : fStar.erase d₀ ∈ N.linkStar d₀ w :=
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨fStar, Finset.mem_filter.mpr ⟨hmin_f, hd₀f⟩, rfl⟩,
            Finset.mem_erase.mpr ⟨hwd₀, hwf⟩⟩
        have hxf : x ∈ fStar := Finset.mem_of_mem_erase (Finset.mem_filter.mp ((Finset.mem_filter.mp hw_sink).2 hfg)).2
        refine Finset.mem_sdiff.mpr ⟨hxf, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
        exact ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hxX).1).1,
          fun h => (Finset.mem_sdiff.mp hxX).2 (h ▸ hu),
          fun h => (Finset.mem_sdiff.mp hxX).2 (h ▸ hw)⟩
      have hcard_un : (N.sinkNeighbors d₀ u ∪ N.sinkNeighbors d₀ w).card ≤ r - 3 := by
        have hle := Finset.card_le_card (Finset.union_subset hsub_u hsub_w)
        have hsub3 : ({d₀, u, w} : Finset α) ⊆ fStar := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl; exact hd₀f; exact huf; exact hwf
        have hud₀ : u ≠ d₀ := (Finset.mem_erase.mp (hU₁_subW hu)).1
        have hwd₀ : w ≠ d₀ := (Finset.mem_erase.mp (hU₁_subW hw)).1
        have hcard3 : ({d₀, u, w} : Finset α).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hud₀.symm, hwd₀.symm]), Finset.card_pair huw]
        have hadd := Finset.card_sdiff_add_card_eq_card hsub3
        omega
      have hinter_ge : r - 1 - ((r - 2) - (N.sinkNeighbors d₀ u).card) -
          ((r - 2) - (N.sinkNeighbors d₀ w).card) ≤
          (N.sinkNeighbors d₀ u ∩ N.sinkNeighbors d₀ w).card := by
        have h := Finset.card_union_add_card_inter (N.sinkNeighbors d₀ u) (N.sinkNeighbors d₀ w)
        have hlu := hNG_le u hu; have hlw := hNG_le w hw
        omega
      have hdef_sum : ((r - 2) - (N.sinkNeighbors d₀ u).card) + ((r - 2) - (N.sinkNeighbors d₀ w).card) ≤
          ∑ z ∈ U₁, ((r - 2) - (N.sinkNeighbors d₀ z).card) := by
        have hsub2 : ({u, w} : Finset α) ⊆ U₁ := by
          intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact hu
          · rw [Finset.mem_singleton.mp hy']; exact hw
        calc _ = ∑ z ∈ ({u, w} : Finset α), ((r - 2) - (N.sinkNeighbors d₀ z).card) :=
              (Finset.sum_pair huw).symm
          _ ≤ _ := Finset.sum_le_sum_of_subset hsub2
      -- Therefore (N_G(u) ∩ N_G(w)) \ V₃ is nonempty!
      have hne_v2 : ((N.sinkNeighbors d₀ u ∩ N.sinkNeighbors d₀ w) \ V₃).Nonempty := by
        refine Finset.card_pos.mp ?_
        have hsdiff := Finset.le_card_sdiff V₃ (N.sinkNeighbors d₀ u ∩ N.sinkNeighbors d₀ w)
        omega
      rcases hne_v2 with ⟨v0, hv0⟩
      rcases Finset.mem_sdiff.mp hv0 with ⟨hv0_int, hv0_nV3⟩
      rcases Finset.mem_inter.mp hv0_int with ⟨hv0_u, hv0_w⟩
      have hv0X : v0 ∈ X := (Finset.mem_filter.mp hv0_u).1
      have hv0_card2 : (N.sinkSet d₀ v0).card = 2 := by
        have hb := hsig_bounds v0 hv0X
        have hne3 : (N.sinkSet d₀ v0).card ≠ 3 := fun h3 => hv0_nV3 (Finset.mem_filter.mpr ⟨hv0X, h3⟩)
        omega
      have hv0_sink : N.sinkSet d₀ v0 = {u, w} := by
        have hsub2 : ({u, w} : Finset α) ⊆ N.sinkSet d₀ v0 := by
          intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact (Finset.mem_filter.mp hv0_u).2
          · rw [Finset.mem_singleton.mp hy']; exact (Finset.mem_filter.mp hv0_w).2
        exact (Finset.eq_of_subset_of_card_le hsub2 (by rw [hv0_card2, Finset.card_pair huw])).symm
      have hv0_V2 : v0 ∈ V₂ := Finset.mem_filter.mpr ⟨hv0X, hv0_card2⟩
      exact Finset.disjoint_left.mp (h44.1 v0 hv0_V2 u w huw hv0_sink).1 hf1 hf2
    -- Pick v ∈ V₂ (|V₂| = |X| - |V₃| ≥ 3r - 15 ≥ 9 > 0) and indexed F_ℓ (ℓ ∈ U₁)
    have hV₂_ne : V₂.Nonempty := by
      have hsub : V₃ ⊆ X := Finset.filter_subset _ _
      have hne : (X \ V₃).Nonempty := Finset.card_pos.mp (by
        have := Finset.le_card_sdiff V₃ X; omega)
      rcases hne with ⟨v, hv⟩
      rcases Finset.mem_sdiff.mp hv with ⟨hvX, hvn3⟩
      have hb := hsig_bounds v hvX
      have h2 : (N.sinkSet d₀ v).card = 2 := by
        have : (N.sinkSet d₀ v).card ≠ 3 := fun h3 => hvn3 (Finset.mem_filter.mpr ⟨hvX, h3⟩)
        omega
      exact ⟨v, Finset.mem_filter.mpr ⟨hvX, h2⟩⟩
    rcases hV₂_ne with ⟨v, hvV₂⟩
    rcases Finset.card_eq_two.mp (Finset.mem_filter.mp hvV₂).2 with ⟨u₁, u₂, hu₁₂, hsink_eq⟩
    have hvX : v ∈ X := (Finset.mem_filter.mp hvV₂).1
    have hvd₀ : v ≠ d₀ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hvX).1).1
    rcases exists_optimal_mm_witness hL22 hL24 hr3 hmm hmin with ⟨_, _, _, _, hcovmin, _, _, _⟩
    have hex_F : ∀ ℓ ∈ U₁, ∃ e ∈ N.minEdgeStar ℓ, (ℓ ∈ U₁ \ ({u₁, u₂} : Finset α) → v ∉ e) := by
      intro ℓ hℓ
      by_cases hrem : ℓ ∈ U₁ \ ({u₁, u₂} : Finset α)
      · have hnsink : ℓ ∉ N.sinkSet d₀ v := by rw [hsink_eq]; exact (Finset.mem_sdiff.mp hrem).2
        have hnsub : ¬ (N.linkStar d₀ ℓ ⊆ N.linkStar d₀ v) := fun h =>
          hnsink (Finset.mem_filter.mpr ⟨hℓ, h⟩)
        rcases Finset.not_subset.mp hnsub with ⟨f, hfl, hfv⟩
        rcases Finset.mem_filter.mp hfl with ⟨hfH, hℓf⟩
        have hvnf : v ∉ f := fun h => hfv (Finset.mem_filter.mpr ⟨hfH, h⟩)
        have ⟨_, _, hmin_ins, _⟩ := linkClutter_mem_contract (by omega) hmin hfH
        exact ⟨insert d₀ f, Finset.mem_filter.mpr ⟨hmin_ins, Finset.mem_insert_of_mem hℓf⟩,
          fun _ => by simp [Finset.mem_insert, hvd₀, hvnf]⟩
      · rcases hcovmin ℓ (Finset.mem_of_mem_erase (hU₁_subW hℓ)) with ⟨e, hemin, hℓe⟩
        exact ⟨e, Finset.mem_filter.mpr ⟨hemin, hℓe⟩, fun h => False.elim (hrem h)⟩
    let F : α → Finset α := fun ℓ => if hℓ : ℓ ∈ U₁ then Classical.choose (hex_F ℓ hℓ) else ∅
    have hF : ∀ ℓ ∈ U₁, F ℓ ∈ N.minEdgeStar ℓ := fun ℓ hℓ => by
      simp only [F, hℓ, ↓reduceDIte]; exact (Classical.choose_spec (hex_F ℓ hℓ)).1
    have hF_av : ∀ ℓ ∈ U₁ \ ({u₁, u₂} : Finset α), v ∉ F ℓ := fun ℓ hℓ => by
      have hℓU := (Finset.mem_sdiff.mp hℓ).1
      simp only [F, hℓU, ↓reduceDIte]; exact (Classical.choose_spec (hex_F ℓ hℓU)).2 hℓ
    let k : α → ℕ := fun x => (U₁.filter (fun ℓ => x ∈ F ℓ)).card
    -- By pairwise star-disjointness, k u = 1 for all u ∈ U₁!
    have hku : ∀ u ∈ U₁, k u = 1 := by
      intro u hu
      have hfilt : U₁.filter (fun ℓ => u ∈ F ℓ) = {u} := by
        ext ℓ; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hℓU, huF⟩
          by_contra hne
          exact Finset.disjoint_left.mp (hstars_disj ℓ hℓU u hu hne) (hF ℓ hℓU)
            (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hF ℓ hℓU)).1, huF⟩)
        · intro h; rw [h]; exact ⟨hu, (Finset.mem_filter.mp (hF u hu)).2⟩
      simp [k, hfilt]
    -- Every x ∈ X has k x ≥ |Σ(x)| ≥ 2
    have hkx_ge2 : ∀ x ∈ X, 2 ≤ k x := by
      intro x hxX
      have hsub : N.sinkSet d₀ x ⊆ U₁.filter (fun ℓ => x ∈ F ℓ) := by
        intro ℓ hℓ
        have hℓU := (Finset.mem_filter.mp hℓ).1
        have hℓd₀ : ℓ ≠ d₀ := (Finset.mem_erase.mp (hU₁_subW hℓU)).1
        have hFℓ := hF ℓ hℓU
        have hf : (F ℓ).erase d₀ ∈ N.linkStar d₀ ℓ :=
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨F ℓ,
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hFℓ).1, hapex _ (Finset.mem_filter.mp hFℓ).1⟩, rfl⟩,
            Finset.mem_erase.mpr ⟨hℓd₀, (Finset.mem_filter.mp hFℓ).2⟩⟩
        exact Finset.mem_filter.mpr ⟨hℓU, Finset.mem_of_mem_erase
          (Finset.mem_filter.mp ((Finset.mem_filter.mp hℓ).2 hf)).2⟩
      exact le_trans (hsig_bounds x hxX).1 (Finset.card_le_card hsub)
    -- Every B ∈ Bset has ∑ x ∈ B, k x = 6 (exact transversality on F_ℓ \ {d₀})!
    have hB_ksum : ∀ B ∈ Bset, ∑ x ∈ B, k x = 6 := by
      intro B hB
      have hd₀_nB : d₀ ∉ B := fun h => (Finset.mem_erase.mp (hgr_eq ▸ (hlam B hB).1.1.1 h)).1 rfl
      calc ∑ x ∈ B, k x
          = ∑ x ∈ B, ∑ ℓ ∈ U₁, if x ∈ F ℓ then 1 else 0 :=
            Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        _ = ∑ ℓ ∈ U₁, ∑ x ∈ B, if x ∈ F ℓ then 1 else 0 := Finset.sum_comm
        _ = ∑ ℓ ∈ U₁, (B ∩ (F ℓ).erase d₀).card := by
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_erase]
            exact ⟨fun ⟨hxB, hxF⟩ => ⟨hxB, fun h => hd₀_nB (h ▸ hxB), hxF⟩,
              fun ⟨hxB, _, hxF⟩ => ⟨hxB, hxF⟩⟩
        _ = ∑ _ℓ ∈ U₁, 1 := Finset.sum_congr rfl fun ℓ hℓ =>
            hBexact B hB ((F ℓ).erase d₀) (Finset.mem_image.mpr ⟨F ℓ,
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hF ℓ hℓ)).1, hapex _ (Finset.mem_filter.mp (hF ℓ hℓ)).1⟩, rfl⟩)
        _ = 6 := by simp [hU₁_6]
    -- Hence k x ∈ {2, 3} for all x ∈ X, and every B ∈ B₀ has k ≡ 2 on B!
    let B₀ := Bset.filter (fun B => Disjoint B U₁)
    let K3 := X.filter (fun x => k x = 3)
    let K2 := X.filter (fun x => k x = 2)
    have hkx_23 : ∀ x ∈ X, k x = 2 ∨ k x = 3 := by
      intro x hxX
      have hex_B : ∃ B ∈ Bset, x ∈ B := by
        by_contra h; push Not at h
        have h0 : (∑ B ∈ Bset, if x ∈ B then lam B else 0) = 0 :=
          Finset.sum_eq_zero fun B hB => if_neg (h B hB)
        rw [hdeg_W x (Finset.mem_sdiff.mp hxX).1] at h0
        have hrm1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
          have hr8r : (8 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr8
          linarith
        have : (0 : ℝ) < 1 / ((r : ℝ) - 1) := by positivity
        linarith
      rcases hex_B with ⟨B, hB, hxB⟩
      have hB3 := hB_card3 B hB
      have hks := hB_ksum B hB
      have hBU : (B ∩ U₁).card ≤ 1 := hB_U₁ B hB
      have hge := hkx_ge2 x hxX
      by_cases hBU0 : (B ∩ U₁).card = 0
      · -- All 3 vertices of B lie in X (each k ≥ 2, sum = 6 ⇒ all k = 2)
        have hBX : B ⊆ X := fun y hy => Finset.mem_sdiff.mpr ⟨hgr_eq ▸ (hlam B hB).1.1.1 hy,
          fun hyU => by have : 0 < (B ∩ U₁).card := Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨hy, hyU⟩⟩; omega⟩
        have hsp := Finset.add_sum_erase B k hxB
        have hrest : 2 * (B.erase x).card ≤ ∑ y ∈ B.erase x, k y := by
          calc 2 * (B.erase x).card = ∑ _y ∈ B.erase x, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ _ := Finset.sum_le_sum fun y hy => hkx_ge2 y (hBX (Finset.mem_of_mem_erase hy))
        rw [Finset.card_erase_of_mem hxB, hB3] at hrest
        omega
      · -- (B ∩ U₁).card = 1: one u ∈ U₁ (k u = 1), two vertices in X (each k ≥ 2, sum = 5 ⇒ {2, 3})
        have hBU1 : (B ∩ U₁).card = 1 := by omega
        rcases Finset.card_eq_one.mp hBU1 with ⟨u, hu⟩
        have huB : u ∈ B := (Finset.mem_inter.mp (hu ▸ Finset.mem_singleton_self u)).1
        have huU : u ∈ U₁ := (Finset.mem_inter.mp (hu ▸ Finset.mem_singleton_self u)).2
        have hux : x ≠ u := fun h => (Finset.mem_sdiff.mp hxX).2 (h ▸ huU)
        have h3card : ((B.erase u).erase x).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hux, hxB⟩), Finset.card_erase_of_mem huB, hB3]
        rcases Finset.card_eq_one.mp h3card with ⟨y, hy⟩
        have hy_er : y ∈ (B.erase u).erase x := hy ▸ Finset.mem_singleton_self y
        have hyB : y ∈ B := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy_er)
        have hy_neu : y ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hy_er)).1
        have hyX : y ∈ X := Finset.mem_sdiff.mpr ⟨hgr_eq ▸ (hlam B hB).1.1.1 hyB, fun hyU =>
          hy_neu (Finset.mem_singleton.mp (hu ▸ Finset.mem_inter.mpr ⟨hyB, hyU⟩))⟩
        have hsp1 := Finset.add_sum_erase B k huB
        have hsp2 := Finset.add_sum_erase (B.erase u) k (Finset.mem_erase.mpr ⟨hux, hxB⟩)
        rw [hy, Finset.sum_singleton] at hsp2
        have hky := hkx_ge2 y hyX
        have hku1 := hku u huU
        omega
    have hB₀_in_K2 : ∀ B ∈ B₀, ∀ x ∈ B, x ∈ K2 := by
      intro B hB x hxB
      have hBt := (Finset.mem_filter.mp hB).1
      have hdisj := (Finset.mem_filter.mp hB).2
      have hBX : B ⊆ X := fun y hy => Finset.mem_sdiff.mpr ⟨hgr_eq ▸ (hlam B hBt).1.1.1 hy,
        Finset.disjoint_left.mp hdisj hy⟩
      have hsp := Finset.add_sum_erase B k hxB
      have hrest : 2 * (B.erase x).card ≤ ∑ y ∈ B.erase x, k y := by
        calc 2 * (B.erase x).card = ∑ _y ∈ B.erase x, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ _ := Finset.sum_le_sum fun y hy => hkx_ge2 y (hBX (Finset.mem_of_mem_erase hy))
      rw [Finset.card_erase_of_mem hxB, hB_card3 B hBt] at hrest
      have hks := hB_ksum B hBt
      have hge := hkx_ge2 x (hBX hxB)
      exact Finset.mem_filter.mpr ⟨hBX hxB, by omega⟩
    have hv_K2 : v ∈ K2 := by
      have hkv : k v = 2 := by
        have hfilt : U₁.filter (fun ℓ => v ∈ F ℓ) = {u₁, u₂} := by
          ext ℓ; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hℓU, hvF⟩
            by_contra hnot
            exact hF_av ℓ (Finset.mem_sdiff.mpr ⟨hℓU, by simpa using hnot⟩) hvF
          · rintro (h | h)
            · rw [h]
              have hu₁_sink : u₁ ∈ N.sinkSet d₀ v := by rw [hsink_eq]; simp
              have hu₁U := (Finset.mem_filter.mp hu₁_sink).1
              have hu₁d₀ : u₁ ≠ d₀ := (Finset.mem_erase.mp (hU₁_subW hu₁U)).1
              have hF1 := hF u₁ hu₁U
              have hf : (F u₁).erase d₀ ∈ N.linkStar d₀ u₁ :=
                Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨F u₁,
                  Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hF1).1, hapex _ (Finset.mem_filter.mp hF1).1⟩, rfl⟩,
                  Finset.mem_erase.mpr ⟨hu₁d₀, (Finset.mem_filter.mp hF1).2⟩⟩
              exact ⟨hu₁U, Finset.mem_of_mem_erase (Finset.mem_filter.mp ((Finset.mem_filter.mp hu₁_sink).2 hf)).2⟩
            · rw [h]
              have hu₂_sink : u₂ ∈ N.sinkSet d₀ v := by rw [hsink_eq]; simp
              have hu₂U := (Finset.mem_filter.mp hu₂_sink).1
              have hu₂d₀ : u₂ ≠ d₀ := (Finset.mem_erase.mp (hU₁_subW hu₂U)).1
              have hF2 := hF u₂ hu₂U
              have hf : (F u₂).erase d₀ ∈ N.linkStar d₀ u₂ :=
                Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨F u₂,
                  Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hF2).1, hapex _ (Finset.mem_filter.mp hF2).1⟩, rfl⟩,
                  Finset.mem_erase.mpr ⟨hu₂d₀, (Finset.mem_filter.mp hF2).2⟩⟩
              exact ⟨hu₂U, Finset.mem_of_mem_erase (Finset.mem_filter.mp ((Finset.mem_filter.mp hu₂_sink).2 hf)).2⟩
        simp [k, hfilt, Finset.card_pair hu₁₂]
      exact Finset.mem_filter.mpr ⟨hvX, hkv⟩
    -- Count ∑_{x ∈ X} k x = 6 * (r - 2) = 2 * |X| + |K3|, pinning |K3| = 6 and |K2| = 3r - 15!
    have hK3_card : K3.card = 6 ∧ K2.card = 3 * r - 15 := by
      have hX_ksum : ∑ x ∈ X, k x = 6 * (r - 2) := by
        calc ∑ x ∈ X, k x
            = ∑ x ∈ X, ∑ ℓ ∈ U₁, if x ∈ F ℓ then 1 else 0 :=
              Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          _ = ∑ ℓ ∈ U₁, ∑ x ∈ X, if x ∈ F ℓ then 1 else 0 := Finset.sum_comm
          _ = ∑ ℓ ∈ U₁, (F ℓ ∩ X).card := Finset.sum_congr rfl fun ℓ _ => by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
              congr 1; ext x; simp [Finset.mem_inter, and_comm]
          _ = ∑ _ℓ ∈ U₁, (r - 2) := by
              refine Finset.sum_congr rfl fun ℓ hℓ => ?_
              have hFℓ := hF ℓ hℓ
              have hFmin := (Finset.mem_filter.mp hFℓ).1
              have hFcard : (F ℓ).card = r := by rw [← hmin]; exact (Finset.mem_filter.mp hFmin).2
              have hℓF := (Finset.mem_filter.mp hFℓ).2
              have hd₀F := hapex _ hFmin
              have hℓd₀ : ℓ ≠ d₀ := (Finset.mem_erase.mp (hU₁_subW hℓ)).1
              have hFX : F ℓ ∩ X = F ℓ \ ({d₀, ℓ} : Finset α) := by
                ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert,
                  Finset.mem_singleton, X, W, Finset.mem_erase]
                constructor
                · rintro ⟨hxF, ⟨hxd, _⟩, hxU⟩
                  exact ⟨hxF, fun h => by rcases h with rfl | rfl; exact hxd rfl; exact hxU hℓ⟩
                · rintro ⟨hxF, hnot⟩
                  push Not at hnot
                  refine ⟨hxF, ⟨hnot.1, N.subset_ground _ (Finset.mem_filter.mp hFmin).1 hxF⟩, fun hxU => ?_⟩
                  exact Finset.disjoint_left.mp (hstars_disj ℓ hℓ x hxU (Ne.symm hnot.2)) hFℓ
                    (Finset.mem_filter.mpr ⟨hFmin, hxF⟩)
              have hsub2 : ({d₀, ℓ} : Finset α) ⊆ F ℓ := by
                intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy'; exact hd₀F
                rw [Finset.mem_singleton.mp hy']; exact hℓF
              have hadd := Finset.card_sdiff_add_card_eq_card hsub2
              rw [Finset.card_pair hℓd₀.symm] at hadd; rw [hFX]; omega
          _ = 6 * (r - 2) := by rw [Finset.sum_const, smul_eq_mul, hU₁_6]
      have hX_ksum2 : ∑ x ∈ X, k x = 2 * X.card + K3.card := by
        have h1 : ∀ x ∈ X, k x = 2 + if k x = 3 then 1 else 0 := fun x hx => by
          rcases hkx_23 x hx with h2 | h3
          · simp [h2]
          · simp [h3]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm,
          ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have hdisj23 : Disjoint K2 K3 := by
        rw [Finset.disjoint_left]; intro x h2 h3
        have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h3).2; omega
      have hun23 : K2 ∪ K3 = X := by
        ext x; simp only [Finset.mem_union, K2, K3, Finset.mem_filter]
        exact ⟨fun h => by rcases h with h2 | h3; exact h2.1; exact h3.1,
          fun hx => by rcases hkx_23 x hx with h2 | h3; exact Or.inl ⟨hx, h2⟩; exact Or.inr ⟨hx, h3⟩⟩
      have hcard23 : K2.card + K3.card = X.card := by
        rw [← Finset.card_union_of_disjoint hdisj23, hun23]
      omega
    -- Apply Lemma 4.4(2) at s = 6 and hit exact zero slack!
    have ⟨hy_cov, hcert⟩ := h44.2.1 v hvV₂ u₁ u₂ hu₁₂ hsink_eq F hF hF_av
    have hu₁U₁ : u₁ ∈ U₁ := (Finset.mem_filter.mp (by rw [hsink_eq]; simp : u₁ ∈ N.sinkSet d₀ v)).1
    have hu₂U₁ : u₂ ∈ U₁ := (Finset.mem_filter.mp (by rw [hsink_eq]; simp : u₂ ∈ N.sinkSet d₀ v)).1
    have hu₁G : u₁ ∈ N.ground := Finset.mem_of_mem_erase (hU₁_subW hu₁U₁)
    let H := N.contract {u₁}
    let y : α → ℕ := fun x => (if x ∈ H.ground then 1 else 0) + (if x = v then 1 else 0)
    have hH_ideal : H.IsRIdeal r := by
      have h := hmm.2 ∅ {u₁} (Finset.empty_subset _) (Finset.singleton_subset_iff.mpr hu₁G)
        (Finset.disjoint_empty_left _) (by simp)
      rwa [Clutter.minor_empty_left] at h
    have hH_ne : H.edges.Nonempty := by
      rcases hN₀_ne with ⟨e₀, he₀⟩
      rcases Clutter.exists_minimalize_subset (S := N.edges.image (fun f => f \ {u₁}))
        (Finset.mem_image.mpr ⟨e₀, (Finset.mem_filter.mp he₀).1, rfl⟩) with ⟨e', he', _⟩
      exact ⟨e', he'⟩
    have hH_nempty : ∅ ∉ H.edges := fun hem => by have := hy_cov ∅ hem; simp at this; omega
    rcases (hL22 H hH_ne hH_nempty r (by omega)).1.mp hH_ideal y hy_cov with ⟨_, t, μ, hμ, hsum1, hdom⟩
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hdom_r : ∀ x ∈ H.ground, (r : ℝ) * (∑ T ∈ t, if x ∈ T then μ T else 0) ≤ (y x : ℝ) := by
      intro x hx; have hd := hdom x hx; simp only [hx, ↓reduceIte] at hd
      have := (le_div_iff₀ hrpos).mp hd; linarith
    rcases hcert t μ hμ hsum1 hdom_r with ⟨hT₀_mem, hTd₀_eq, hT₀_wt, _, hqs_ge, hT_props⟩
    -- Set t' := t.erase {d₀, u₂}; every T ∈ t' avoids d₀ and u₂!
    let t' := t.erase {d₀, u₂}
    have ht'_wt : ∑ T ∈ t', (r : ℝ) * μ T = (r : ℝ) - 1 := by
      have htot : ∑ T ∈ t, (r : ℝ) * μ T = (r : ℝ) := by rw [← Finset.mul_sum, hsum1, mul_one]
      have hsp := Finset.add_sum_erase t (fun T => (r : ℝ) * μ T) hT₀_mem
      linarith
    have hu₂_H : u₂ ∈ H.ground := Finset.mem_sdiff.mpr
      ⟨Finset.mem_of_mem_erase (hU₁_subW hu₂U₁), Finset.notMem_singleton.mpr hu₁₂.symm⟩
    have ht'_av_u₂ : ∀ T ∈ t', u₂ ∉ T := by
      intro T hT hu₂T
      have hdom_u₂ := hdom_r u₂ hu₂_H
      have hu₂_nev : u₂ ≠ v := fun h => (Finset.mem_sdiff.mp hvX).2 (h ▸ hu₂U₁)
      have hy_u₂ : (y u₂ : ℝ) = 1 := by simp [y, hu₂_H, hu₂_nev]
      rw [hy_u₂, Finset.mul_sum, ← Finset.add_sum_erase t _ hT₀_mem] at hdom_u₂
      simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte, hT₀_wt] at hdom_u₂
      have hpos_T : 0 < (r : ℝ) * μ T := mul_pos hrpos (hμ T (Finset.mem_of_mem_erase hT)).2
      have hsum_pos : 0 < ∑ T' ∈ t', if u₂ ∈ T' then (r : ℝ) * μ T' else 0 :=
        lt_of_lt_of_le (by simp [hu₂T, hpos_T])
          (Finset.single_le_sum (fun T' hT' => by
            by_cases h : u₂ ∈ T'
            · simp [h, le_of_lt (mul_pos hrpos (hμ T' (Finset.mem_of_mem_erase hT')).2)]
            · simp [h]) hT)
      have heq_sum : ∑ T' ∈ t', (r : ℝ) * (if u₂ ∈ T' then μ T' else 0) =
          ∑ T' ∈ t', if u₂ ∈ T' then (r : ℝ) * μ T' else 0 :=
        Finset.sum_congr rfl fun T' _ => by split_ifs <;> ring
      linarith
    -- Every T ∈ t' lies in Urem ∪ K3 ∪ K2, with k(T) ≥ 6; summing hits exact zero slack 6*(r-1)!
    let Urem := U₁ \ ({u₁, u₂} : Finset α)
    have hUrem_card : Urem.card = 4 := by
      have hsub2 : ({u₁, u₂} : Finset α) ⊆ U₁ := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'; exact hu₁U₁
        rw [Finset.mem_singleton.mp hx']; exact hu₂U₁
      have hadd : Urem.card + ({u₁, u₂} : Finset α).card = U₁.card := Finset.card_sdiff_add_card_eq_card hsub2
      rw [Finset.card_pair hu₁₂, hU₁_6] at hadd; omega
    have hT'_sub : ∀ T ∈ t', T ⊆ Urem ∪ X := by
      intro T hT x hxT
      have hTt := Finset.mem_of_mem_erase hT
      have hTne := (Finset.mem_erase.mp hT).1
      have hd₀_nT : d₀ ∉ T := fun h => hTne (hTd₀_eq T hTt h)
      have hxH := (hμ T hTt).1.1.1 hxT
      have hxd₀ : x ≠ d₀ := fun h => hd₀_nT (h ▸ hxT)
      have hxu₁ : x ≠ u₁ := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hxH).2
      have hxu₂ : x ≠ u₂ := fun h => ht'_av_u₂ T hT (h ▸ hxT)
      have hxW : x ∈ W := Finset.mem_erase.mpr ⟨hxd₀, (Finset.mem_sdiff.mp hxH).1⟩
      by_cases hxU : x ∈ U₁
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxU, by simp [hxu₁, hxu₂]⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxW, hxU⟩)
    have hT'_k_ge6 : ∀ T ∈ t', 6 ≤ ∑ x ∈ T, k x := by
      intro T hT
      have hTcovN : N.IsCover T := Clutter.isCover_of_contract (hμ T (Finset.mem_of_mem_erase hT)).1.1
      have hsum : ∑ x ∈ T, k x = ∑ ℓ ∈ U₁, (T ∩ F ℓ).card := by
        calc _ = ∑ x ∈ T, ∑ ℓ ∈ U₁, if x ∈ F ℓ then 1 else 0 :=
              Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          _ = ∑ ℓ ∈ U₁, ∑ x ∈ T, if x ∈ F ℓ then 1 else 0 := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun ℓ _ => by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
              have hfilt : T.filter (fun x => x ∈ F ℓ) = T ∩ F ℓ := by ext x; simp
              rw [hfilt]
      rw [hsum, ← hU₁_6]
      calc U₁.card = ∑ _ℓ ∈ U₁, 1 := by simp
        _ ≤ ∑ ℓ ∈ U₁, (T ∩ F ℓ).card := Finset.sum_le_sum fun ℓ hℓ =>
            Finset.one_le_card.mpr (hTcovN.2 (F ℓ) (Finset.mem_filter.mp (Finset.mem_filter.mp (hF ℓ hℓ)).1).1)
    -- Compute ∑_{x ∈ Urem ∪ X} k x * y x = 1*4 + 3*6 + 2*(3r - 14) = 6*(r - 1)!
    have hUX_disj : Disjoint Urem X := by
      rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
    have hUX_subH : Urem ∪ X ⊆ H.ground := by
      intro x hx
      rcases Finset.mem_union.mp hx with hU | hX
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase (hU₁_subW (Finset.mem_sdiff.mp hU).1),
          Finset.notMem_singleton.mpr (fun h => (Finset.mem_sdiff.mp hU).2 (by simp [h]))⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hX).1,
          Finset.notMem_singleton.mpr (fun h => (Finset.mem_sdiff.mp hX).2 (h ▸ hu₁U₁))⟩
    have hky_UX : ∑ x ∈ Urem ∪ X, k x * y x = 6 * (r - 1) := by
      rw [Finset.sum_union hUX_disj]
      have h1 : ∑ x ∈ Urem, k x * y x = 4 := by
        calc ∑ x ∈ Urem, k x * y x
            = ∑ _x ∈ Urem, 1 := Finset.sum_congr rfl fun x hx => by
                have hxv : x ≠ v := fun h => (Finset.mem_sdiff.mp hvX).2 (h ▸ (Finset.mem_sdiff.mp hx).1)
                have hxH := hUX_subH (Finset.mem_union_left _ hx)
                simp [y, hxH, hxv, hku x (Finset.mem_sdiff.mp hx).1]
          _ = 4 := by simp [hUrem_card]
      have h2 : ∑ x ∈ X, k x * y x = 6 * r - 10 := by
        have hdisj23 : Disjoint K2 K3 := by
          rw [Finset.disjoint_left]; intro x h2 h3
          have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h3).2; omega
        have hun23 : K2 ∪ K3 = X := by
          ext x; simp only [Finset.mem_union, K2, K3, Finset.mem_filter]
          exact ⟨fun h => by rcases h with h2 | h3; exact h2.1; exact h3.1,
            fun hx => by rcases hkx_23 x hx with h2 | h3; exact Or.inl ⟨hx, h2⟩; exact Or.inr ⟨hx, h3⟩⟩
        rw [← hun23, Finset.sum_union hdisj23]
        have hK3_sum : ∑ x ∈ K3, k x * y x = 18 := by
          calc _ = ∑ _x ∈ K3, 3 := Finset.sum_congr rfl fun x hx => by
                have hxv : x ≠ v := fun h => by
                  have h3 := (Finset.mem_filter.mp hx).2
                  have h2 := (Finset.mem_filter.mp hv_K2).2
                  rw [h] at h3; omega
                have hxH := hUX_subH (Finset.mem_union_right _ (Finset.mem_filter.mp hx).1)
                simp [y, hxH, hxv, (Finset.mem_filter.mp hx).2]
            _ = 18 := by rw [Finset.sum_const, smul_eq_mul, hK3_card.1]
        have hK2_sum : ∑ x ∈ K2, k x * y x = 2 * K2.card + 2 := by
          have h1' : ∀ x ∈ K2, k x * y x = 2 + if x = v then 2 else 0 := fun x hx => by
            have hxH := hUX_subH (Finset.mem_union_right _ (Finset.mem_filter.mp hx).1)
            have hkx : k x = 2 := (Finset.mem_filter.mp hx).2
            by_cases hxv : x = v
            · rw [hkx]; simp only [y, hxH, ↓reduceIte]; simp only [hxv, ↓reduceIte]
            · rw [hkx]; simp only [y, hxH, ↓reduceIte]; simp only [hxv, ↓reduceIte]
          rw [Finset.sum_congr rfl h1', Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
          simp [hv_K2]
        rw [hK2_sum, hK3_sum, hK3_card.2]; omega
      rw [h1, h2]; omega
    -- Zero slack: 6*(r-1) ≤ ∑_{T ∈ t'} r*μ T * k(T) ≤ ∑_{x ∈ Urem ∪ X} k x * (r * deg_{t'}(x)) ≤ ∑ k x * y x = 6*(r-1)!
    have hdeg_t'_le : ∀ x ∈ Urem ∪ X, (r : ℝ) * (∑ T ∈ t', if x ∈ T then μ T else 0) ≤ (y x : ℝ) := by
      intro x hx
      have hxH := hUX_subH hx
      have hd := hdom_r x hxH
      have hx_nT₀ : x ∉ ({d₀, u₂} : Finset α) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
        rcases Finset.mem_union.mp hx with hU | hX
        · exact ⟨(Finset.mem_erase.mp (hU₁_subW (Finset.mem_sdiff.mp hU).1)).1,
            fun h => (Finset.mem_sdiff.mp hU).2 (by simp [h])⟩
        · exact ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hX).1).1,
            fun h => (Finset.mem_sdiff.mp hX).2 (h ▸ hu₂U₁)⟩
      have heq : (∑ T ∈ t', if x ∈ T then μ T else 0) = ∑ T ∈ t, if x ∈ T then μ T else 0 := by
        rw [← Finset.add_sum_erase t _ hT₀_mem, if_neg hx_nT₀, zero_add]
      rwa [heq]
    have hzero_slack_T : ∀ T ∈ t', (∑ x ∈ T, k x) = 6 := by
      have hswap : ∑ T ∈ t', (r : ℝ) * μ T * ((∑ x ∈ T, k x : ℕ) : ℝ) =
          ∑ x ∈ Urem ∪ X, (k x : ℝ) * ((r : ℝ) * ∑ T ∈ t', if x ∈ T then μ T else 0) := by
        calc _ = ∑ T ∈ t', ∑ x ∈ Urem ∪ X, if x ∈ T then (k x : ℝ) * ((r : ℝ) * μ T) else 0 := by
              refine Finset.sum_congr rfl fun T hT => ?_
              push_cast [Finset.mul_sum]; rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ (fun x _ => by ring)
              ext x; simp only [Finset.mem_filter]
              exact ⟨fun hx => ⟨hT'_sub T hT hx, hx⟩, fun h => h.2⟩
          _ = ∑ x ∈ Urem ∪ X, ∑ T ∈ t', if x ∈ T then (k x : ℝ) * ((r : ℝ) * μ T) else 0 := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun x _ => by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
      have hupper : ∑ T ∈ t', (r : ℝ) * μ T * ((∑ x ∈ T, k x : ℕ) : ℝ) ≤ 6 * ((r : ℝ) - 1) := by
        rw [hswap]
        calc _ ≤ ∑ x ∈ Urem ∪ X, (k x : ℝ) * (y x : ℝ) :=
              Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hdeg_t'_le x hx) (Nat.cast_nonneg _)
          _ = 6 * ((r : ℝ) - 1) := by
              have h1 : (∑ x ∈ Urem ∪ X, (k x : ℝ) * (y x : ℝ)) = ((6 * (r - 1) : ℕ) : ℝ) := by
                exact_mod_cast hky_UX
              rw [h1, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r)]; simp
      have hlower : 6 * ((r : ℝ) - 1) ≤ ∑ T ∈ t', (r : ℝ) * μ T * ((∑ x ∈ T, k x : ℕ) : ℝ) := by
        calc 6 * ((r : ℝ) - 1) = ∑ T ∈ t', (r : ℝ) * μ T * 6 := by rw [← Finset.sum_mul, ht'_wt]; ring
          _ ≤ _ := Finset.sum_le_sum fun T hT => by
              have h6 : (6 : ℝ) ≤ ((∑ x ∈ T, k x : ℕ) : ℝ) := by exact_mod_cast hT'_k_ge6 T hT
              have hpos := mul_pos hrpos (hμ T (Finset.mem_of_mem_erase hT)).2
              nlinarith
      intro T hT
      have hdiff : ∑ T' ∈ t', ((r : ℝ) * μ T' * ((∑ x ∈ T', k x : ℕ) : ℝ) - (r : ℝ) * μ T' * 6) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ht'_wt]; linarith
      have hnn : ∀ T' ∈ t', 0 ≤ (r : ℝ) * μ T' * ((∑ x ∈ T', k x : ℕ) : ℝ) - (r : ℝ) * μ T' * 6 := by
        intro T' hT'
        have h6 : (6 : ℝ) ≤ ((∑ x ∈ T', k x : ℕ) : ℝ) := by exact_mod_cast hT'_k_ge6 T' hT'
        have hpos := mul_pos hrpos (hμ T' (Finset.mem_of_mem_erase hT')).2
        nlinarith
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff T hT
      have hpos := mul_pos hrpos (hμ T (Finset.mem_of_mem_erase hT)).2
      have hkr : ((∑ x ∈ T, k x : ℕ) : ℝ) = 6 := mul_left_cancel₀ (ne_of_gt hpos) (by linarith)
      exact_mod_cast hkr
    have hK3_sat : ∑ T ∈ t', (r : ℝ) * μ T * ((T ∩ K3).card : ℝ) = 6 := by
      -- Every x ∈ Urem ∪ X has k x > 0, so zero slack in ∑ k x * (y x - deg(x)) = 0 forces deg(x) = y x!
      have hdeg_eq : ∀ x ∈ K3, (r : ℝ) * (∑ T ∈ t', if x ∈ T then μ T else 0) = 1 := by
        have hswap : ∑ x ∈ Urem ∪ X, (k x : ℝ) * ((y x : ℝ) - (r : ℝ) * ∑ T ∈ t', if x ∈ T then μ T else 0) = 0 := by
          have h1 : ∑ x ∈ Urem ∪ X, (k x : ℝ) * ((r : ℝ) * ∑ T ∈ t', if x ∈ T then μ T else 0) = 6 * ((r : ℝ) - 1) := by
            calc _ = ∑ T ∈ t', (r : ℝ) * μ T * ((∑ x ∈ T, k x : ℕ) : ℝ) := by
                  symm
                  calc _ = ∑ T ∈ t', ∑ x ∈ Urem ∪ X, if x ∈ T then (k x : ℝ) * ((r : ℝ) * μ T) else 0 := by
                        refine Finset.sum_congr rfl fun T hT => ?_
                        push_cast [Finset.mul_sum]; rw [← Finset.sum_filter]
                        refine Finset.sum_congr ?_ (fun x _ => by ring)
                        ext x; simp only [Finset.mem_filter]
                        exact ⟨fun hx => ⟨hT'_sub T hT hx, hx⟩, fun h => h.2⟩
                    _ = ∑ x ∈ Urem ∪ X, ∑ T ∈ t', if x ∈ T then (k x : ℝ) * ((r : ℝ) * μ T) else 0 := Finset.sum_comm
                    _ = _ := Finset.sum_congr rfl fun x _ => by
                        rw [Finset.mul_sum, Finset.mul_sum]
                        refine Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
              _ = ∑ T ∈ t', (r : ℝ) * μ T * 6 := Finset.sum_congr rfl fun T hT => by rw [hzero_slack_T T hT]; norm_num
              _ = 6 * ((r : ℝ) - 1) := by rw [← Finset.sum_mul, ht'_wt]; ring
          have h2 : ∑ x ∈ Urem ∪ X, (k x : ℝ) * (y x : ℝ) = 6 * ((r : ℝ) - 1) := by
            have h' : (∑ x ∈ Urem ∪ X, (k x : ℝ) * (y x : ℝ)) = ((6 * (r - 1) : ℕ) : ℝ) := by exact_mod_cast hky_UX
            rw [h', Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r)]; simp
          calc _ = ∑ x ∈ Urem ∪ X, ((k x : ℝ) * (y x : ℝ) - (k x : ℝ) * ((r : ℝ) * ∑ T ∈ t', if x ∈ T then μ T else 0)) :=
                Finset.sum_congr rfl fun x _ => by ring
            _ = 0 := by rw [Finset.sum_sub_distrib, h1, h2, sub_self]
        have hnn : ∀ x ∈ Urem ∪ X, 0 ≤ (k x : ℝ) * ((y x : ℝ) - (r : ℝ) * ∑ T ∈ t', if x ∈ T then μ T else 0) :=
          fun x hx => mul_nonneg (Nat.cast_nonneg _) (by linarith [hdeg_t'_le x hx])
        intro x hxK3
        have hxUX : x ∈ Urem ∪ X := Finset.mem_union_right _ (Finset.mem_filter.mp hxK3).1
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hswap x hxUX
        have hkx3 : (k x : ℝ) = 3 := by exact_mod_cast (Finset.mem_filter.mp hxK3).2
        have hxv : x ≠ v := fun h => by
          have := (Finset.mem_filter.mp hxK3).2; have := (Finset.mem_filter.mp hv_K2).2; rw [h] at *; omega
        have hyx : (y x : ℝ) = 1 := by simp [y, hUX_subH hxUX, hxv]
        rw [hkx3, hyx] at h0; linarith
      calc ∑ T ∈ t', (r : ℝ) * μ T * ((T ∩ K3).card : ℝ)
          = ∑ T ∈ t', ∑ x ∈ K3, if x ∈ T then (r : ℝ) * μ T else 0 := by
            refine Finset.sum_congr rfl fun T _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            congr 2; congr 1; ext x; simp [Finset.mem_inter, and_comm]
        _ = ∑ x ∈ K3, ∑ T ∈ t', if x ∈ T then (r : ℝ) * μ T else 0 := Finset.sum_comm
        _ = ∑ x ∈ K3, (r : ℝ) * ∑ T ∈ t', if x ∈ T then μ T else 0 :=
            Finset.sum_congr rfl fun x _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
        _ = ∑ _x ∈ K3, (1 : ℝ) := Finset.sum_congr rfl hdeg_eq
        _ = 6 := by simp [hK3_card.1]
    -- Now bound (T ∩ K3).card on every T ∈ t':
    -- If T ∩ Urem = ∅ (mass q₆ ≥ r - 5), then (T ∩ K3).card = 0 (else = 2 ⇒ 2-element transversal in K3 disjoint from B₀, contradicting Lemma 4.4(4)!)
    -- If T ∩ Urem ≠ ∅ (mass (r-1) - q₆ ≤ 4), then (T ∩ K3).card ≤ 1!
    -- Summing gives 6 ≤ 4, contradiction!
    have hK3_T_bound : ∀ T ∈ t',
        ((T ∩ Urem).card = 0 → (T ∩ K3).card = 0) ∧
        (1 ≤ (T ∩ Urem).card → (T ∩ K3).card ≤ 1) := by
      intro T hT
      have hks6 := hzero_slack_T T hT
      -- Split ∑ x ∈ T, k x = (T ∩ Urem).card + 3 * (T ∩ K3).card + 2 * (T ∩ K2).card
      have hsplit_k : ∑ x ∈ T, k x = (T ∩ Urem).card + 3 * (T ∩ K3).card + 2 * (T ∩ K2).card := by
        have hpart : T = (T ∩ Urem) ∪ (T ∩ K3) ∪ (T ∩ K2) := by
          ext x; simp only [Finset.mem_union, Finset.mem_inter, K2, K3, Finset.mem_filter]
          constructor
          · intro hxT
            rcases Finset.mem_union.mp (hT'_sub T hT hxT) with hU | hX
            · left; left; exact ⟨hxT, hU⟩
            · rcases hkx_23 x hX with h2 | h3
              · right; exact ⟨hxT, hX, h2⟩
              · left; right; exact ⟨hxT, hX, h3⟩
          · rintro ((⟨hxT, _⟩ | ⟨hxT, _⟩) | ⟨hxT, _⟩) <;> exact hxT
        have d1 : Disjoint (T ∩ Urem) (T ∩ K3) :=
          hUX_disj.mono Finset.inter_subset_right (Finset.Subset.trans Finset.inter_subset_right (Finset.filter_subset _ _))
        have d2 : Disjoint ((T ∩ Urem) ∪ (T ∩ K3)) (T ∩ K2) := by
          rw [Finset.disjoint_union_left]
          refine ⟨hUX_disj.mono Finset.inter_subset_right (Finset.Subset.trans Finset.inter_subset_right (Finset.filter_subset _ _)), ?_⟩
          rw [Finset.disjoint_left]; intro x h1 h2
          have := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
          have := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2; omega
        conv_lhs => rw [hpart]
        rw [Finset.sum_union d2, Finset.sum_union d1]
        have s1 : ∑ x ∈ T ∩ Urem, k x = (T ∩ Urem).card := by
          calc _ = ∑ _x ∈ T ∩ Urem, 1 := Finset.sum_congr rfl fun x hx =>
                hku x (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).1
            _ = (T ∩ Urem).card := by simp
        have s2 : ∑ x ∈ T ∩ K3, k x = 3 * (T ∩ K3).card := by
          calc _ = ∑ _x ∈ T ∩ K3, 3 := Finset.sum_congr rfl fun x hx =>
                (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
            _ = 3 * (T ∩ K3).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        have s3 : ∑ x ∈ T ∩ K2, k x = 2 * (T ∩ K2).card := by
          calc _ = ∑ _x ∈ T ∩ K2, 2 := Finset.sum_congr rfl fun x hx =>
                (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
            _ = 2 * (T ∩ K2).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        rw [s1, s2, s3]
      refine ⟨fun ha0 => ?_, fun ha1 => by omega⟩
      by_contra hne0
      have hb3_2 : (T ∩ K3).card = 2 ∧ (T ∩ K2).card = 0 := by omega
      have hT_sub_K3 : T ⊆ K3 := by
        intro x hxT
        rcases Finset.mem_union.mp (hT'_sub T hT hxT) with hU | hX
        · exfalso; have : 0 < (T ∩ Urem).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxT, hU⟩⟩; omega
        · rcases hkx_23 x hX with h2 | h3
          · exfalso; have : 0 < (T ∩ K2).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxT, Finset.mem_filter.mpr ⟨hX, h2⟩⟩⟩; omega
          · exact Finset.mem_filter.mpr ⟨hX, h3⟩
      have hT_card2 : T.card = 2 := by
        have : T ∩ K3 = T := Finset.inter_eq_left.mpr hT_sub_K3
        rw [← this]; exact hb3_2.1
      have hT_disj_B₀ : ∀ B ∈ B₀, Disjoint T B := by
        intro B hB
        rw [Finset.disjoint_left]; intro x hxT hxB
        have h3 := (Finset.mem_filter.mp (hT_sub_K3 hxT)).2
        have h2 := (Finset.mem_filter.mp (hB₀_in_K2 B hB x hxB)).2
        omega
      -- T has c(T) = 6 (since T ⊆ K3 ⊆ X avoids U₁.erase u₁) so hT_props gives (N₀.contract U₁).IsCover T!
      have hcT6 : ∑ x ∈ T, (k x + if x ∈ U₁.erase u₁ then 1 else 0) = 6 := by
        calc _ = ∑ x ∈ T, k x := Finset.sum_congr rfl fun x hx => by
              have hxn : x ∉ U₁.erase u₁ := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hT_sub_K3 hx)).1).2
                (Finset.mem_of_mem_erase h)
              simp [hxn]
          _ = 6 := hks6
      have hTcov := (hT_props T (Finset.mem_of_mem_erase hT) (by rw [hU₁_6]; exact hcT6)).2.2.1
      have hU₁_6' : (N.commonApexU1 d₀).card = 6 := hU₁_6
      have hge3 := (h44.2.2.2.1 Bset lam hlam hsum_lam hdeg_W hB_U₁ T
        (Finset.Subset.trans hT_sub_K3 (Finset.filter_subset _ _)) hTcov (by omega) (by omega) hT_disj_B₀).2
      omega
    -- Final contradiction: 6 = ∑_{T ∈ t'} r*μ T * |T ∩ K3| ≤ ∑_{T ∈ t', T ∩ Urem ≠ ∅} r*μ T = (r-1) - q₆ ≤ 4!
    let t_a0 := t'.filter (fun T => (T ∩ Urem).card = 0)
    let t_a1 := t'.filter (fun T => 1 ≤ (T ∩ Urem).card)
    have hta0_eq : t_a0 = t.filter (fun T => (∑ x ∈ T, (k x + if x ∈ U₁.erase u₁ then 1 else 0)) = 6) := by
      ext T
      simp only [t_a0, Finset.mem_filter, t']
      rw [Finset.mem_erase]
      constructor
      · rintro ⟨⟨hTne, hTt⟩, ha0⟩
        refine ⟨hTt, ?_⟩
        have hTsubX : T ⊆ X := fun x hxT => by
          rcases Finset.mem_union.mp (hT'_sub T (Finset.mem_erase.mpr ⟨hTne, hTt⟩) hxT) with hU | hX
          · exfalso; have : 0 < (T ∩ Urem).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxT, hU⟩⟩; omega
          · exact hX
        calc _ = ∑ x ∈ T, k x := Finset.sum_congr rfl fun x hx => by
              have hxn : x ∉ U₁.erase u₁ := fun h => (Finset.mem_sdiff.mp (hTsubX hx)).2 (Finset.mem_of_mem_erase h)
              simp only [hxn, ↓reduceIte, add_zero]
          _ = 6 := hzero_slack_T T (Finset.mem_erase.mpr ⟨hTne, hTt⟩)
      · rintro ⟨hTt, hc6⟩
        have hTne : T ≠ {d₀, u₂} := fun h => by
          have hc0 := ((h44.2.1 v hvV₂ u₁ u₂ hu₁₂ hsink_eq F hF hF_av).2 t μ hμ hsum1 hdom_r).2.2.2.1
          rw [h] at hc6
          change ∑ x ∈ ({d₀, u₂} : Finset α), (k x + if x ∈ U₁.erase u₁ then 1 else 0) = U₁.card + 2 at hc0
          rw [hU₁_6] at hc0
          omega
        have hTX := (hT_props T hTt (by change ∑ x ∈ T, (k x + if x ∈ U₁.erase u₁ then 1 else 0) = U₁.card; rw [hU₁_6]; exact hc6)).1
        refine ⟨⟨hTne, hTt⟩, Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_)⟩
        exact (Finset.mem_sdiff.mp (hTX (Finset.mem_inter.mp hx).1)).2 (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).1
    have hta1_le4 : ∑ T ∈ t_a1, (r : ℝ) * μ T ≤ 4 := by
      have hpart : ∑ T ∈ t_a0, (r : ℝ) * μ T + ∑ T ∈ t_a1, (r : ℝ) * μ T = (r : ℝ) - 1 := by
        have hsp := Finset.sum_filter_add_sum_filter_not t' (fun T => (T ∩ Urem).card = 0)
          (fun T => (r : ℝ) * μ T)
        have heq_not : t'.filter (fun T => ¬ (T ∩ Urem).card = 0) = t_a1 := by
          ext T; simp only [Finset.mem_filter, t_a1]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
        rw [heq_not, ht'_wt] at hsp; exact hsp
      have hqs_ge' : (r : ℝ) - 5 ≤ ∑ T ∈ t_a0, (r : ℝ) * μ T := by
        rw [hta0_eq]
        have h1 : ((r - 6 + 1 : ℕ) : ℝ) = (r : ℝ) - 5 := by
          have : r - 6 + 1 = r - 5 := by omega
          rw [this, Nat.cast_sub (by omega : 5 ≤ r)]; simp
        rw [hU₁_6] at hqs_ge
        linarith
      linarith
    have h6_le : (6 : ℝ) ≤ ∑ T ∈ t_a1, (r : ℝ) * μ T := by
      rw [← hK3_sat]
      have hsp := Finset.sum_filter_add_sum_filter_not t' (fun T => (T ∩ Urem).card = 0)
        (fun T => (r : ℝ) * μ T * ((T ∩ K3).card : ℝ))
      have heq_not : t'.filter (fun T => ¬ (T ∩ Urem).card = 0) = t_a1 := by
        ext T; simp only [Finset.mem_filter, t_a1]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
      rw [heq_not] at hsp
      have h0 : ∑ T ∈ t_a0, (r : ℝ) * μ T * ((T ∩ K3).card : ℝ) = 0 :=
        Finset.sum_eq_zero fun T hT => by
          rw [(hK3_T_bound T (Finset.mem_filter.mp hT).1).1 (Finset.mem_filter.mp hT).2]; simp
      have h1 : ∑ T ∈ t_a1, (r : ℝ) * μ T * ((T ∩ K3).card : ℝ) ≤ ∑ T ∈ t_a1, (r : ℝ) * μ T := by
        calc _ ≤ ∑ T ∈ t_a1, (r : ℝ) * μ T * 1 := Finset.sum_le_sum fun T hT => by
              have hle1 : ((T ∩ K3).card : ℝ) ≤ 1 := by
                exact_mod_cast (hK3_T_bound T (Finset.mem_filter.mp hT).1).2 (Finset.mem_filter.mp hT).2
              exact mul_le_mul_of_nonneg_left hle1 (le_of_lt (mul_pos hrpos (hμ T (Finset.mem_of_mem_erase (Finset.mem_filter.mp hT).1)).2))
          _ = _ := by simp
      linarith
    linarith
  · -- Part (2): Exclusion of r = 8, |U₁| = 7!
    intro N d₀ hmm hmin hd₀ hapex hU₁_7
    set W := N.ground.erase d₀
    set N₀ := N.delete {d₀}
    set U₁ := N.commonApexU1 d₀
    set X := W \ U₁
    have h41 := theorem_4_1_proved hL22 hL23Jk hL24 8 (by omega) N hmm hmin d₀ hd₀ hapex
    rcases h41 with ⟨hN₀_ne, hΔ1, hnext_eq, Bset, lam, hlam, hsum_lam, hdeg_W, hBexact, hBcard_ge,
      _, _, hN_ge, hU₁_ne, _, hB_U₁, _, _, hsink_ge, hNG_le, _, hr_quad, _, _, _, _, _, hceil2⟩
    have hΔ_eq1 : N.nextEdgeSize - 8 = 1 := by nlinarith [hΔ1, hr_quad]
    have hnext_9 : N.nextEdgeSize = 9 := by omega
    -- Theorem 4.3 rules out n = 22, so n ≥ 23, |X| = n - 8 ≥ 15!
    have hn_ge23 : 23 ≤ N.ground.card := by
      have hge22 : 22 ≤ N.ground.card := by omega
      by_contra hlt
      have hn22 : N.ground.card = 22 := by omega
      exact (theorem_4_3_proved hL22 hL23Jk hL24).1 8 N d₀ (by simp) hmm hmin hd₀ hapex hnext_9 hn22 hU₁_7
    have hU₁_subW : U₁ ⊆ W := Finset.filter_subset _ _
    have hWcard : W.card + 1 = N.ground.card := Finset.card_erase_add_one hd₀
    have hU₁_7' : U₁.card = 7 := hU₁_7
    have hXcard : 15 ≤ X.card := by
      have hadd : X.card + U₁.card = W.card := Finset.card_sdiff_add_card_eq_card hU₁_subW
      omega
    -- |V₂| ≥ 3|X| - 42 ≥ 3 > 0!
    let V₂ := X.filter (fun x => (N.sinkSet d₀ x).card = 2)
    have hV₂_ne : V₂.Nonempty := by
      have hbip : ∑ x ∈ X, (N.sinkSet d₀ x).card = ∑ u ∈ U₁, (N.sinkNeighbors d₀ u).card := by
        calc _ = ∑ x ∈ X, ∑ u ∈ U₁, if u ∈ N.sinkSet d₀ x then 1 else 0 :=
              Finset.sum_congr rfl fun x _ => by
                rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
                congr 1; ext u; simp only [Finset.mem_filter]
                exact ⟨fun h => ⟨(Finset.mem_filter.mp h).1, h⟩, fun h => h.2⟩
          _ = ∑ u ∈ U₁, ∑ x ∈ X, if u ∈ N.sinkSet d₀ x then 1 else 0 := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun u _ => by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; rfl
      have hhi : ∑ u ∈ U₁, (N.sinkNeighbors d₀ u).card ≤ 42 := by
        calc _ ≤ ∑ _u ∈ U₁, 6 := Finset.sum_le_sum fun u hu => hNG_le u hu
          _ = 42 := by rw [Finset.sum_const, smul_eq_mul, hU₁_7]
      have hlo : 3 * X.card - V₂.card ≤ ∑ x ∈ X, (N.sinkSet d₀ x).card := by
        have h1 : ∑ x ∈ X, (N.sinkSet d₀ x).card + V₂.card ≥ 3 * X.card := by
          have h2 : ∑ x ∈ X, ((N.sinkSet d₀ x).card + if (N.sinkSet d₀ x).card = 2 then 1 else 0) ≥ 3 * X.card := by
            calc 3 * X.card = ∑ _x ∈ X, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
              _ ≤ _ := Finset.sum_le_sum fun x hx => by
                  have hge : 2 ≤ (N.sinkSet d₀ x).card := by have := hsink_ge x hx; omega
                  by_cases h2' : (N.sinkSet d₀ x).card = 2 <;> simp [h2'] <;> omega
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one] at h2
          exact h2
        omega
      exact Finset.card_pos.mp (by omega : 0 < V₂.card)
    -- Apply Lemma 4.4(2) at s = 7 to obtain a transversal T ⊆ X with |T ∩ F_ℓ| = 1 and ∑ k = 7!
    have h44 := lemma_4_4_proved hL22 hL23Jk hL24 8 (by omega) N hmm hmin d₀ hd₀ hapex
    rcases hV₂_ne with ⟨v, hvV₂⟩
    rcases Finset.card_eq_two.mp (Finset.mem_filter.mp hvV₂).2 with ⟨u₁, u₂, hu₁₂, hsink_eq⟩
    have hvX : v ∈ X := (Finset.mem_filter.mp hvV₂).1
    have hvd₀ : v ≠ d₀ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hvX).1).1
    rcases exists_optimal_mm_witness hL22 hL24 (by omega) hmm hmin with ⟨_, _, _, _, hcovmin, _, _, _⟩
    have hex_F : ∀ ℓ ∈ U₁, ∃ e ∈ N.minEdgeStar ℓ, (ℓ ∈ U₁ \ ({u₁, u₂} : Finset α) → v ∉ e) := by
      intro ℓ hℓ
      by_cases hrem : ℓ ∈ U₁ \ ({u₁, u₂} : Finset α)
      · have hnsink : ℓ ∉ N.sinkSet d₀ v := by rw [hsink_eq]; exact (Finset.mem_sdiff.mp hrem).2
        have hnsub : ¬ (N.linkStar d₀ ℓ ⊆ N.linkStar d₀ v) := fun h => hnsink (Finset.mem_filter.mpr ⟨hℓ, h⟩)
        rcases Finset.not_subset.mp hnsub with ⟨f, hfl, hfv⟩
        rcases Finset.mem_filter.mp hfl with ⟨hfH, hℓf⟩
        have hvnf : v ∉ f := fun h => hfv (Finset.mem_filter.mpr ⟨hfH, h⟩)
        have ⟨_, _, hmin_ins, _⟩ := linkClutter_mem_contract (by omega) hmin hfH
        exact ⟨insert d₀ f, Finset.mem_filter.mpr ⟨hmin_ins, Finset.mem_insert_of_mem hℓf⟩,
          fun _ => by simp [Finset.mem_insert, hvd₀, hvnf]⟩
      · rcases hcovmin ℓ (Finset.mem_of_mem_erase (hU₁_subW hℓ)) with ⟨e, hemin, hℓe⟩
        exact ⟨e, Finset.mem_filter.mpr ⟨hemin, hℓe⟩, fun h => False.elim (hrem h)⟩
    let F : α → Finset α := fun ℓ => if hℓ : ℓ ∈ U₁ then Classical.choose (hex_F ℓ hℓ) else ∅
    have hF : ∀ ℓ ∈ U₁, F ℓ ∈ N.minEdgeStar ℓ := fun ℓ hℓ => by
      simp only [F, hℓ, ↓reduceDIte]; exact (Classical.choose_spec (hex_F ℓ hℓ)).1
    have hF_av : ∀ ℓ ∈ U₁ \ ({u₁, u₂} : Finset α), v ∉ F ℓ := fun ℓ hℓ => by
      have hℓU := (Finset.mem_sdiff.mp hℓ).1
      simp only [F, hℓU, ↓reduceDIte]; exact (Classical.choose_spec (hex_F ℓ hℓU)).2 hℓ
    let k : α → ℕ := fun x => (U₁.filter (fun ℓ => x ∈ F ℓ)).card
    have ⟨hy_cov, hcert⟩ := h44.2.1 v hvV₂ u₁ u₂ hu₁₂ hsink_eq F hF hF_av
    have hu₁U₁ : u₁ ∈ U₁ := (Finset.mem_filter.mp (by rw [hsink_eq]; simp : u₁ ∈ N.sinkSet d₀ v)).1
    have hu₁G : u₁ ∈ N.ground := Finset.mem_of_mem_erase (hU₁_subW hu₁U₁)
    let H := N.contract {u₁}
    have hH_ideal : H.IsRIdeal 8 := by
      have h := hmm.2 ∅ {u₁} (Finset.empty_subset _) (Finset.singleton_subset_iff.mpr hu₁G)
        (Finset.disjoint_empty_left _) (by simp)
      rwa [Clutter.minor_empty_left] at h
    have hH_ne : H.edges.Nonempty := by
      rcases hN₀_ne with ⟨e₀, he₀⟩
      rcases Clutter.exists_minimalize_subset (S := N.edges.image (fun f => f \ {u₁}))
        (Finset.mem_image.mpr ⟨e₀, (Finset.mem_filter.mp he₀).1, rfl⟩) with ⟨e', he', _⟩
      exact ⟨e', he'⟩
    have hH_nempty : ∅ ∉ H.edges := fun hem => by have := hy_cov ∅ hem; simp at this
    rcases (hL22 H hH_ne hH_nempty 8 (by omega)).1.mp hH_ideal _ hy_cov with ⟨_, t, μ, hμ, hsum1, hdom⟩
    have hdom_r : ∀ x ∈ H.ground, (8 : ℝ) * (∑ T ∈ t, if x ∈ T then μ T else 0) ≤
        (((if x ∈ H.ground then 1 else 0) + (if x = v then 1 else 0) : ℕ) : ℝ) := by
      intro x hx; have hd := hdom x hx; simp only [hx, ↓reduceIte] at hd; linarith
    rcases hcert t μ hμ hsum1 hdom_r with ⟨_, _, _, _, hqs_ge, hT_props⟩
    have hfilt_ne : (t.filter (fun T =>
        (∑ x ∈ T, (k x + if x ∈ U₁.erase u₁ then 1 else 0)) = 7)).Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [hU₁_7] at hqs_ge
      rw [h, Finset.sum_empty] at hqs_ge
      norm_num at hqs_ge
    rcases hfilt_ne with ⟨T, hTf⟩
    rcases hT_props T (Finset.mem_filter.mp hTf).1 (by rw [hU₁_7]; exact (Finset.mem_filter.mp hTf).2) with
      ⟨hTX, _, hTcov, hTexact, hk_sum⟩
    rw [hU₁_7] at hk_sum
    -- Every x ∈ X has k x ≥ |Σ(x)| ≥ 2
    have hkx_ge : ∀ x ∈ X, (N.sinkSet d₀ x).card ≤ k x ∧ 2 ≤ k x := by
      intro x hxX
      have hsub : N.sinkSet d₀ x ⊆ U₁.filter (fun ℓ => x ∈ F ℓ) := by
        intro ℓ hℓ
        have hℓU := (Finset.mem_filter.mp hℓ).1
        have hℓd₀ : ℓ ≠ d₀ := (Finset.mem_erase.mp (hU₁_subW hℓU)).1
        have hFℓ := hF ℓ hℓU
        have hf : (F ℓ).erase d₀ ∈ N.linkStar d₀ ℓ :=
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨F ℓ,
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hFℓ).1, hapex _ (Finset.mem_filter.mp hFℓ).1⟩, rfl⟩,
            Finset.mem_erase.mpr ⟨hℓd₀, (Finset.mem_filter.mp hFℓ).2⟩⟩
        exact Finset.mem_filter.mpr ⟨hℓU, Finset.mem_of_mem_erase
          (Finset.mem_filter.mp ((Finset.mem_filter.mp hℓ).2 hf)).2⟩
      have hle : (N.sinkSet d₀ x).card ≤ k x := Finset.card_le_card hsub
      have h2 : 2 ≤ (N.sinkSet d₀ x).card := by have := hsink_ge x hxX; omega
      exact ⟨hle, by omega⟩
    -- Since s = 7 = r - 1, B₀ = ∅, so Lemma 4.4(4) gives |T| ≥ 3; and 2*|T| ≤ ∑ k = 7 forces |T| = 3!
    have hT_ge3 : 3 ≤ T.card := le_trans (h44.2.2.2.2 (by rw [hU₁_7]) (by rw [hU₁_7]; omega)) (tau_le_card_of_isCover hTcov)
    have h2T_le7 : 2 * T.card ≤ 7 := by
      calc 2 * T.card = ∑ _x ∈ T, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ T, k x := Finset.sum_le_sum fun x hx => (hkx_ge x (hTX hx)).2
        _ = 7 := hk_sum
    have hT_card3 : T.card = 3 := by omega
    -- Extract T = {t₁, t₂, t₃} with k(t₁) = 3, k(t₂) = k(t₃) = 2!
    have hex_3 : ∃ t₁ t₂ t₃ : α, t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃ ∧ T = {t₁, t₂, t₃} ∧
        k t₁ = 3 ∧ k t₂ = 2 ∧ k t₃ = 2 := by
      rcases Finset.card_eq_three.mp hT_card3 with ⟨a, b, c, hab, hac, hbc, rfl⟩
      have ha := (hkx_ge a (hTX (by simp))).2
      have hb := (hkx_ge b (hTX (by simp))).2
      have hc := (hkx_ge c (hTX (by simp))).2
      have hsum : k a + k b + k c = 7 := by
        rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at hk_sum
        change k a + (k b + k c) = 7 at hk_sum
        omega
      have hcases : (k a = 3 ∧ k b = 2 ∧ k c = 2) ∨ (k b = 3 ∧ k a = 2 ∧ k c = 2) ∨ (k c = 3 ∧ k a = 2 ∧ k b = 2) := by omega
      rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact ⟨a, b, c, hab, hac, hbc, rfl, h1, h2, h3⟩
      · exact ⟨b, a, c, hab.symm, hbc, hac, Finset.insert_comm a b {c}, h1, h2, h3⟩
      · exact ⟨c, a, b, hac.symm, hbc.symm, hab, by rw [Finset.pair_comm b c, Finset.insert_comm a c], h1, h2, h3⟩
    rcases hex_3 with ⟨t₁, t₂, t₃, ht₁₂, ht₁₃, ht₂₃, hTeq, hkt₁, hkt₂, hkt₃⟩
    let A : α → Finset α := fun x => U₁.filter (fun ℓ => x ∈ F ℓ)
    -- For i ∈ {2, 3}, 2 ≤ |Σ(t_i)| ≤ |A(t_i)| = 2 forces Σ(t_i) = A(t_i) and t_i ∈ V₂!
    have ht_V2 : ∀ ti ∈ ({t₂, t₃} : Finset α), ti ∈ V₂ ∧ N.sinkSet d₀ ti = A ti := by
      intro ti hti
      have htiT : ti ∈ T := by rw [hTeq]; exact Finset.mem_insert_of_mem hti
      have htiX := hTX htiT
      have hsub : N.sinkSet d₀ ti ⊆ A ti := by
        intro ℓ hℓ
        have hℓU := (Finset.mem_filter.mp hℓ).1
        have hℓd₀ : ℓ ≠ d₀ := (Finset.mem_erase.mp (hU₁_subW hℓU)).1
        have hFℓ := hF ℓ hℓU
        have hf : (F ℓ).erase d₀ ∈ N.linkStar d₀ ℓ :=
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨F ℓ,
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hFℓ).1, hapex _ (Finset.mem_filter.mp hFℓ).1⟩, rfl⟩,
            Finset.mem_erase.mpr ⟨hℓd₀, (Finset.mem_filter.mp hFℓ).2⟩⟩
        exact Finset.mem_filter.mpr ⟨hℓU, Finset.mem_of_mem_erase
          (Finset.mem_filter.mp ((Finset.mem_filter.mp hℓ).2 hf)).2⟩
      have hAc : (A ti).card = 2 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hti
        rcases hti with rfl | rfl; exact hkt₂; exact hkt₃
      have hge2 : 2 ≤ (N.sinkSet d₀ ti).card := by have := hsink_ge ti htiX; omega
      have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
      exact ⟨Finset.mem_filter.mpr ⟨htiX, by rw [heq, hAc]⟩, heq⟩
    -- Exactness partitions U₁ = A(t₁) ⊔ A(t₂) ⊔ A(t₃)!
    have hA_disj : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Disjoint (A x) (A y) := by
      intro x hx y hy hxy
      rw [Finset.disjoint_left]; intro ℓ hℓx hℓy
      have hℓU := (Finset.mem_filter.mp hℓx).1
      have h2 : ({x, y} : Finset α) ⊆ T ∩ F ℓ := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_inter.mpr ⟨hx, (Finset.mem_filter.mp hℓx).2⟩
        · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_inter.mpr ⟨hy, (Finset.mem_filter.mp hℓy).2⟩
      have hle := Finset.card_le_card h2
      rw [Finset.card_pair hxy, hTexact ℓ hℓU] at hle; omega
    have hA_union : A t₁ ∪ A t₂ ∪ A t₃ = U₁ := by
      ext ℓ; simp only [Finset.mem_union, A, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hℓU
        rcases Finset.card_pos.mp (by rw [hTexact ℓ hℓU]; omega : 0 < (T ∩ F ℓ).card) with ⟨x, hx⟩
        rw [Finset.mem_inter, hTeq] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx.1 with rfl | rfl | rfl
        · left; left; exact ⟨hℓU, hx.2⟩
        · left; right; exact ⟨hℓU, hx.2⟩
        · right; exact ⟨hℓU, hx.2⟩
    -- Key claim: No block B ∈ Bset can contain {t₁, t_a} (where {t_a, t_b} = {t₂, t₃})!
    have hno_pair : ∀ (ta tb : α), ({ta, tb} : Finset α) = {t₂, t₃} →
        ∀ B ∈ Bset, ¬ (t₁ ∈ B ∧ ta ∈ B) := by
      intro ta tb hpair B hB ⟨ht₁B, htaB⟩
      have hgr_eq : (N.contract {d₀}).ground = W := by ext x; simp [Clutter.contract, W, and_comm]
      have hd₀_nB : d₀ ∉ B := fun h => (Finset.mem_erase.mp (hgr_eq ▸ (hlam B hB).1.1.1 h)).1 rfl
      -- Since s = 7 = r - 1, |B ∩ U₁| = 1 for every B ∈ Bset!
      have hBU1 : (B ∩ U₁).card = 1 := by
        have hrm1_pos : (0 : ℝ) < (7 : ℝ) := by norm_num
        have hdc : ∑ B' ∈ Bset, lam B' * ((B' ∩ U₁).card : ℝ) = 1 := by
          have h1 : (7 : ℝ) / 7 = ∑ B' ∈ Bset, lam B' * ((B' ∩ U₁).card : ℝ) := by
            calc (7 : ℝ) / 7 = ∑ _u ∈ U₁, (1 / ((8 : ℝ) - 1)) := by
                  rw [Finset.sum_const, nsmul_eq_mul, hU₁_7]; ring
              _ = ∑ u ∈ U₁, ∑ B' ∈ Bset, if u ∈ B' then lam B' else 0 :=
                  Finset.sum_congr rfl fun u hu => (hdeg_W u (hU₁_subW hu)).symm
              _ = ∑ B' ∈ Bset, ∑ u ∈ U₁, if u ∈ B' then lam B' else 0 := Finset.sum_comm
              _ = ∑ B' ∈ Bset, lam B' * ((B' ∩ U₁).card : ℝ) := by
                  refine Finset.sum_congr rfl fun B' _ => ?_
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
                  congr 2; congr 1; ext u; simp [Finset.mem_inter, and_comm]
          linarith
        have hle1 : (B ∩ U₁).card ≤ 1 := hB_U₁ B hB
        by_contra hne1
        have h0 : (B ∩ U₁).card = 0 := by omega
        have hstrict : ∑ B' ∈ Bset, lam B' * ((B' ∩ U₁).card : ℝ) < ∑ B' ∈ Bset, lam B' * 1 := by
          refine Finset.sum_lt_sum (fun B' hB' => by
            have h1 : ((B' ∩ U₁).card : ℝ) ≤ 1 := by exact_mod_cast hB_U₁ B' hB'
            exact mul_le_mul_of_nonneg_left h1 (le_of_lt (hlam B' hB').2)) ⟨B, hB, by rw [h0]; simp [(hlam B hB).2]⟩
        have hsum1 : ∑ B' ∈ Bset, lam B' * 1 = 1 := by simpa using hsum_lam
        linarith
      rcases Finset.card_eq_one.mp hBU1 with ⟨u, hu⟩
      have huB : u ∈ B := (Finset.mem_inter.mp (hu ▸ Finset.mem_singleton_self u)).1
      have huU₁ : u ∈ U₁ := (Finset.mem_inter.mp (hu ▸ Finset.mem_singleton_self u)).2
      -- Exact transversality gives ∑ x ∈ B, k x = 7, and A u ⊆ A tb (since t₁, ta ∈ B already cover A t₁ ∪ A ta)!
      have hB_ksum : ∑ x ∈ B, k x = 7 := by
        calc _ = ∑ x ∈ B, ∑ ℓ ∈ U₁, if x ∈ F ℓ then 1 else 0 :=
              Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          _ = ∑ ℓ ∈ U₁, ∑ x ∈ B, if x ∈ F ℓ then 1 else 0 := Finset.sum_comm
          _ = ∑ ℓ ∈ U₁, (B ∩ (F ℓ).erase d₀).card := Finset.sum_congr rfl fun ℓ _ => by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
              congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_erase]
              exact ⟨fun ⟨hxB, hxF⟩ => ⟨hxB, fun h => hd₀_nB (h ▸ hxB), hxF⟩, fun ⟨hxB, _, hxF⟩ => ⟨hxB, hxF⟩⟩
          _ = ∑ _ℓ ∈ U₁, 1 := Finset.sum_congr rfl fun ℓ hℓ =>
              hBexact B hB ((F ℓ).erase d₀) (Finset.mem_image.mpr ⟨F ℓ,
                Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hF ℓ hℓ)).1, hapex _ (Finset.mem_filter.mp (hF ℓ hℓ)).1⟩, rfl⟩)
          _ = 7 := by simp [hU₁_7]
      have hta_in23 : ta ∈ ({t₂, t₃} : Finset α) := by rw [← hpair]; simp
      have htb_in23 : tb ∈ ({t₂, t₃} : Finset α) := by rw [← hpair]; simp
      have htab_ne : ta ≠ tb := by
        intro h; rw [h, Finset.pair_eq_singleton] at hpair
        have := congrArg Finset.card hpair; rw [Finset.card_singleton, Finset.card_pair ht₂₃] at this; omega
      have ht₁_neta : t₁ ≠ ta := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hta_in23
        rcases hta_in23 with rfl | rfl; exact ht₁₂; exact ht₁₃
      have hu_sub_Atb : A u ⊆ A tb := by
        intro ℓ hℓu
        have hℓU := (Finset.mem_filter.mp hℓu).1
        have huF := (Finset.mem_filter.mp hℓu).2
        have hnot1 : ℓ ∉ A t₁ := fun hℓ1 => by
          have ht₁F := (Finset.mem_filter.mp hℓ1).2
          have hu_net₁ : u ≠ t₁ := fun h => (Finset.mem_sdiff.mp (hTX (by rw [hTeq]; simp))).2 (h ▸ huU₁)
          have h2 : ({u, t₁} : Finset α) ⊆ B ∩ (F ℓ).erase d₀ := by
            intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact Finset.mem_inter.mpr ⟨huB, Finset.mem_erase.mpr ⟨fun h => hd₀_nB (h ▸ huB), huF⟩⟩
            · rw [Finset.mem_singleton.mp hy']
              exact Finset.mem_inter.mpr ⟨ht₁B, Finset.mem_erase.mpr ⟨fun h => hd₀_nB (h ▸ ht₁B), ht₁F⟩⟩
          have hle := Finset.card_le_card h2
          rw [Finset.card_pair hu_net₁, hBexact B hB _ (Finset.mem_image.mpr ⟨F ℓ,
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hF ℓ hℓU)).1, hapex _ (Finset.mem_filter.mp (hF ℓ hℓU)).1⟩, rfl⟩)] at hle
          omega
        have hnota : ℓ ∉ A ta := fun hℓa => by
          have htaF := (Finset.mem_filter.mp hℓa).2
          have htaT : ta ∈ T := by rw [hTeq]; exact Finset.mem_insert_of_mem hta_in23
          have hu_neta : u ≠ ta := fun h => (Finset.mem_sdiff.mp (hTX htaT)).2 (h ▸ huU₁)
          have h2 : ({u, ta} : Finset α) ⊆ B ∩ (F ℓ).erase d₀ := by
            intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact Finset.mem_inter.mpr ⟨huB, Finset.mem_erase.mpr ⟨fun h => hd₀_nB (h ▸ huB), huF⟩⟩
            · rw [Finset.mem_singleton.mp hy']
              exact Finset.mem_inter.mpr ⟨htaB, Finset.mem_erase.mpr ⟨fun h => hd₀_nB (h ▸ htaB), htaF⟩⟩
          have hle := Finset.card_le_card h2
          rw [Finset.card_pair hu_neta, hBexact B hB _ (Finset.mem_image.mpr ⟨F ℓ,
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hF ℓ hℓU)).1, hapex _ (Finset.mem_filter.mp (hF ℓ hℓU)).1⟩, rfl⟩)] at hle
          omega
        have hℓ_in : ℓ ∈ A t₁ ∪ A t₂ ∪ A t₃ := hA_union.symm ▸ hℓU
        have hpair_un : A t₂ ∪ A t₃ = A ta ∪ A tb := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hta_in23 htb_in23
          rcases hta_in23 with rfl | rfl <;> rcases htb_in23 with rfl | rfl
          · exact False.elim (htab_ne rfl)
          · rfl
          · exact Finset.union_comm _ _
          · exact False.elim (htab_ne rfl)
        simp only [Finset.mem_union] at hℓ_in
        rcases hℓ_in with (h1 | h2) | h3
        · exact False.elim (hnot1 h1)
        · have : ℓ ∈ A ta ∪ A tb := by rw [← hpair_un]; exact Finset.mem_union_left _ h2
          rcases Finset.mem_union.mp this with ha | hb
          · exact False.elim (hnota ha)
          · exact hb
        · have : ℓ ∈ A ta ∪ A tb := by rw [← hpair_un]; exact Finset.mem_union_right _ h3
          rcases Finset.mem_union.mp this with ha | hb
          · exact False.elim (hnota ha)
          · exact hb
      have hu_in_Au : u ∈ A u := Finset.mem_filter.mpr ⟨huU₁, (Finset.mem_filter.mp (hF u huU₁)).2⟩
      have hku_ge1 : 1 ≤ k u := Finset.one_le_card.mpr ⟨u, hu_in_Au⟩
      have hAtb_2 : (A tb).card = 2 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at htb_in23
        rcases htb_in23 with rfl | rfl; exact hkt₂; exact hkt₃
      have hku_le2 : k u ≤ 2 := le_trans (Finset.card_le_card hu_sub_Atb) (by omega)
      -- Split k u = 1 vs k u = 2!
      by_cases hku1 : k u = 1
      · -- Remainder B \ {u, t₁, ta} has k-sum 7 - 1 - 3 - 2 = 1, impossible since every x ∈ X has k x ≥ 2!
        have htaT : ta ∈ T := by rw [hTeq]; exact Finset.mem_insert_of_mem hta_in23
        have hu_net₁ : u ≠ t₁ := fun h => (Finset.mem_sdiff.mp (hTX (by rw [hTeq]; simp))).2 (h ▸ huU₁)
        have hu_neta : u ≠ ta := fun h => (Finset.mem_sdiff.mp (hTX htaT)).2 (h ▸ huU₁)
        have hsub3 : ({u, t₁, ta} : Finset α) ⊆ B := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl; exact huB; exact ht₁B; exact htaB
        have hkta : k ta = 2 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hta_in23
          rcases hta_in23 with rfl | rfl; exact hkt₂; exact hkt₃
        have hsum3 : ∑ x ∈ ({u, t₁, ta} : Finset α), k x = 6 := by
          rw [Finset.sum_insert (by simp [hu_net₁, hu_neta]), Finset.sum_pair ht₁_neta, hku1, hkt₁, hkta]
          rfl
        have hrem_sum : ∑ x ∈ B \ ({u, t₁, ta} : Finset α), k x = 1 := by
          have hadd := Finset.sum_sdiff hsub3 (f := k)
          omega
        have hrem_ne : (B \ ({u, t₁, ta} : Finset α)).Nonempty := by
          by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; rw [h, Finset.sum_empty] at hrem_sum; omega
        rcases hrem_ne with ⟨x, hx⟩
        have hxB := (Finset.mem_sdiff.mp hx).1
        have hx_neu : x ≠ u := fun h => (Finset.mem_sdiff.mp hx).2 (by simp [h])
        have hxX : x ∈ X := Finset.mem_sdiff.mpr ⟨hgr_eq ▸ (hlam B hB).1.1.1 hxB, fun hxU =>
          hx_neu (Finset.mem_singleton.mp (hu ▸ Finset.mem_inter.mpr ⟨hxB, hxU⟩))⟩
        have hkx2 := (hkx_ge x hxX).2
        have hle := Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) hx
        omega
      · -- k u = 2 ⇒ A u = A tb = Σ(tb) = {u, ℓ*} with ℓ* ≠ u, so F ℓ* ∈ minEdgeStar u ∩ minEdgeStar ℓ*,
        -- contradicting Lemma 4.4(1) at tb ∈ V₂!
        have hku2 : (A u).card = 2 := by change k u = 2; omega
        have hAu_eq : A u = A tb := Finset.eq_of_subset_of_card_le hu_sub_Atb (by omega)
        have htb_props := ht_V2 tb htb_in23
        have htb_sink : N.sinkSet d₀ tb = A u := htb_props.2.trans hAu_eq.symm
        have her_card : ((A u).erase u).card = 1 := by
          rw [Finset.card_erase_of_mem hu_in_Au, hku2]
        rcases Finset.card_eq_one.mp her_card with ⟨ℓstar, hℓstar⟩
        have hℓ_er : ℓstar ∈ (A u).erase u := hℓstar ▸ Finset.mem_singleton_self ℓstar
        have hℓ_neu : ℓstar ≠ u := (Finset.mem_erase.mp hℓ_er).1
        have hℓ_Au : ℓstar ∈ A u := Finset.mem_of_mem_erase hℓ_er
        have hAu_pair : A u = {u, ℓstar} := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx
            by_cases hxu : x = u
            · left; exact hxu
            · right; exact Finset.mem_singleton.mp (hℓstar ▸ Finset.mem_erase.mpr ⟨hxu, hx⟩)
          · rintro (h | h)
            · rw [h]; exact hu_in_Au
            · rw [h]; exact hℓ_Au
        have hdisj_uℓ := (h44.1 tb htb_props.1 u ℓstar hℓ_neu.symm (htb_sink.trans hAu_pair)).1
        have hℓU₁ : ℓstar ∈ U₁ := (Finset.mem_filter.mp hℓ_Au).1
        have hu_in_Fℓ : u ∈ F ℓstar := (Finset.mem_filter.mp hℓ_Au).2
        have hFℓ_in_u : F ℓstar ∈ N.minEdgeStar u :=
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hF ℓstar hℓU₁)).1, hu_in_Fℓ⟩
        exact Finset.disjoint_left.mp hdisj_uℓ hFℓ_in_u (hF ℓstar hℓU₁)
    -- Contradict Lemma 4.4(4): ∑_{|S| ≥ 2} p_S = p_{t₂, t₃} ≤ 1!
    let B₁ := Bset.filter (fun B => (B ∩ U₁).card = 1)
    let B₀ := Bset.filter (fun B => Disjoint B U₁)
    have hB₀_emp : ∀ B ∈ B₀, Disjoint T B := by
      intro B hB; exfalso
      have h0 : (B ∩ U₁).card = 0 := Finset.card_eq_zero.mpr
        (Finset.disjoint_iff_inter_eq_empty.mp (Finset.mem_filter.mp hB).2)
      have hBt := (Finset.mem_filter.mp hB).1
      have hdc : ∑ B' ∈ Bset, lam B' * ((B' ∩ U₁).card : ℝ) = 1 := by
        have h1 : (7 : ℝ) / 7 = ∑ B' ∈ Bset, lam B' * ((B' ∩ U₁).card : ℝ) := by
          calc (7 : ℝ) / 7 = ∑ _u ∈ U₁, (1 / ((8 : ℝ) - 1)) := by
                rw [Finset.sum_const, nsmul_eq_mul, hU₁_7]; ring
            _ = ∑ u ∈ U₁, ∑ B' ∈ Bset, if u ∈ B' then lam B' else 0 :=
                Finset.sum_congr rfl fun u hu => (hdeg_W u (hU₁_subW hu)).symm
            _ = ∑ B' ∈ Bset, ∑ u ∈ U₁, if u ∈ B' then lam B' else 0 := Finset.sum_comm
            _ = ∑ B' ∈ Bset, lam B' * ((B' ∩ U₁).card : ℝ) := by
                refine Finset.sum_congr rfl fun B' _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
                congr 2; congr 1; ext u; simp [Finset.mem_inter, and_comm]
        linarith
      have hstrict : ∑ B' ∈ Bset, lam B' * ((B' ∩ U₁).card : ℝ) < ∑ B' ∈ Bset, lam B' * 1 := by
        refine Finset.sum_lt_sum (fun B' hB' => by
          have h1 : ((B' ∩ U₁).card : ℝ) ≤ 1 := by exact_mod_cast hB_U₁ B' hB'
          exact mul_le_mul_of_nonneg_left h1 (le_of_lt (hlam B' hB').2)) ⟨B, hBt, by rw [h0]; simp [(hlam B hBt).2]⟩
      have hsum1 : ∑ B' ∈ Bset, lam B' * 1 = 1 := by simpa using hsum_lam
      linarith
    have hgt1 := (h44.2.2.2.1 Bset lam hlam hsum_lam hdeg_W hB_U₁ T hTX hTcov
      (by omega) (by rw [hU₁_7]; omega) hB₀_emp).1
    -- Every S ⊆ T with |S| ≥ 2 other than {t₂, t₃} contains {t₁, t₂} or {t₁, t₃}, so has 0 blocks!
    have hsum_le1 : ∑ S ∈ T.powerset.filter (fun S => 2 ≤ S.card),
        ∑ B ∈ B₁.filter (fun B => B ∩ T = S), ((8 : ℝ) - 1) * lam B ≤ 1 := by
      have hzero_other : ∀ S ∈ T.powerset.filter (fun S => 2 ≤ S.card), S ≠ {t₂, t₃} →
          ∑ B ∈ B₁.filter (fun B => B ∩ T = S), ((8 : ℝ) - 1) * lam B = 0 := by
        intro S hS hSne
        refine Finset.sum_eq_zero fun B hB => ?_
        exfalso
        have hBt := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1
        have hBT := (Finset.mem_filter.mp hB).2
        have hST : S ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
        have hS2 : 2 ≤ S.card := (Finset.mem_filter.mp hS).2
        have ht₁S : t₁ ∈ S := by
          by_contra ht₁n
          have hsub : S ⊆ {t₂, t₃} := by
            intro x hx; have hxT := hST hx; rw [hTeq] at hxT
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxT ⊢
            rcases hxT with rfl | h23
            · exact False.elim (ht₁n hx)
            · exact h23
          exact hSne (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair ht₂₃]; omega))
        have hex23 : t₂ ∈ S ∨ t₃ ∈ S := by
          by_contra h; push Not at h
          have hsub : S ⊆ {t₁} := by
            intro x hx; have hxT := hST hx; rw [hTeq] at hxT
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxT ⊢
            rcases hxT with rfl | rfl | rfl
            · rfl
            · exact False.elim (h.1 hx)
            · exact False.elim (h.2 hx)
          have hle := Finset.card_le_card hsub; simp at hle; omega
        have ht₁B : t₁ ∈ B := (Finset.mem_inter.mp (hBT.symm ▸ ht₁S)).1
        rcases hex23 with ht₂S | ht₃S
        · exact hno_pair t₂ t₃ rfl B hBt ⟨ht₁B, (Finset.mem_inter.mp (hBT.symm ▸ ht₂S)).1⟩
        · exact hno_pair t₃ t₂ (Finset.pair_comm t₃ t₂) B hBt ⟨ht₁B, (Finset.mem_inter.mp (hBT.symm ▸ ht₃S)).1⟩
      have hmem23 : ({t₂, t₃} : Finset α) ∈ T.powerset.filter (fun S => 2 ≤ S.card) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rw [hTeq]; intro x hx; exact Finset.mem_insert_of_mem hx),
          by rw [Finset.card_pair ht₂₃]⟩
      rw [Finset.sum_eq_single ({t₂, t₃} : Finset α) hzero_other (fun h => False.elim (h hmem23))]
      -- ∑_{B ∈ B₁, B ∩ T = {t₂, t₃}} 7 * lam B ≤ ∑_{B ∈ Bset, t₂ ∈ B} 7 * lam B = 1!
      have ht₂W : t₂ ∈ W := (Finset.mem_sdiff.mp (hTX (by rw [hTeq]; simp))).1
      have hdeg_t₂ : ∑ B ∈ Bset, (if t₂ ∈ B then ((8 : ℝ) - 1) * lam B else 0) = 1 := by
        have : ∑ B ∈ Bset, (if t₂ ∈ B then ((8 : ℝ) - 1) * lam B else 0) =
            ((8 : ℝ) - 1) * ∑ B ∈ Bset, if t₂ ∈ B then lam B else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B _ => by split_ifs <;> ring
        rw [this, hdeg_W t₂ ht₂W]; norm_num
      calc ∑ B ∈ B₁.filter (fun B => B ∩ T = {t₂, t₃}), ((8 : ℝ) - 1) * lam B
          ≤ ∑ B ∈ Bset.filter (fun B => t₂ ∈ B), ((8 : ℝ) - 1) * lam B := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun B hB _ =>
              mul_nonneg (by norm_num) (le_of_lt (hlam B (Finset.mem_filter.mp hB).1).2))
            intro B hB
            rcases Finset.mem_filter.mp hB with ⟨hB₁, hBT⟩
            refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hB₁).1, ?_⟩
            have : t₂ ∈ B ∩ T := by rw [hBT]; simp
            exact (Finset.mem_inter.mp this).1
        _ = 1 := by rw [Finset.sum_filter]; exact hdeg_t₂
    have hgt1' : (1 : ℝ) < ∑ S ∈ T.powerset.filter (fun S => 2 ≤ S.card),
        ∑ B ∈ B₁.filter (fun B => B ∩ T = S), ((8 : ℝ) - 1) * lam B := by
      simpa using hgt1
    linarith

/-- Corollary 4.6 (`cor:r3to8`): Complete common-apex exclusion `τ(N_r) ≥ 2` across all six
consecutive ranks `r = 3, 4, 5, 6, 7, 8`. -/
theorem corollary_4_6_proved (hL22 : Lemma22Poly α) (hL23Jk : Lemma23Jk)
    (hL24 : Lemma24BasicMM α)
    (r : ℕ) (hr : r ∈ ({3, 4, 5, 6, 7, 8} : Finset ℕ)) (N : Clutter α)
    (hmm : N.IsMinorMinimalNonRIdeal r) (hmin : N.minEdgeSize = r) :
    2 ≤ N.minEdgesClutter.tau := by
  by_cases hr8 : r = 8
  · subst hr8
    have hne : N.edges.Nonempty := Clutter.edges_nonempty_of_minEdgeSize_pos (by omega)
    have hmin_ne : N.minEdges.Nonempty := Clutter.minEdges_nonempty_of_edges_nonempty hne
    have hmin_nempty : ∅ ∉ N.minEdgesClutter.edges := fun hem => by
      have := (Finset.mem_filter.mp hem).2; simp at this; omega
    have hge1 : 1 ≤ N.minEdgesClutter.tau := one_le_tau_of_edges_nonempty hmin_ne hmin_nempty
    by_contra hlt2
    have htau1 : N.minEdgesClutter.tau = 1 := by omega
    rcases exists_isCover_card_eq_tau hmin_nempty with ⟨B, hBcov, hBcard⟩
    rw [htau1] at hBcard
    rcases Finset.card_eq_one.mp hBcard with ⟨d₀, rfl⟩
    have hd₀ : d₀ ∈ N.ground := hBcov.1 (Finset.mem_singleton_self d₀)
    have hapex : ∀ h ∈ N.minEdges, d₀ ∈ h := by
      intro h hh
      rcases hBcov.2 h hh with ⟨x, hx⟩
      rw [Finset.mem_inter, Finset.mem_singleton] at hx
      exact hx.1 ▸ hx.2
    have h41 := theorem_4_1_proved hL22 hL23Jk hL24 8 (by omega) N hmm hmin d₀ hd₀ hapex
    rcases h41 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hU₁_le, _, _, _, _, _, _, _, _, _, _⟩
    have h45 := theorem_4_5_proved hL22 hL23Jk hL24
    have hge7 := (h45.1 8 N d₀ (le_refl 8) hmm hmin hd₀ hapex).2
    have hU₁_7 : (N.commonApexU1 d₀).card = 7 := by omega
    exact h45.2 N d₀ hmm hmin hd₀ hapex hU₁_7
  · have hr37 : r ∈ ({3, 4, 5, 6, 7} : Finset ℕ) := by
      fin_cases hr <;> simp_all
    exact (theorem_4_3_proved hL22 hL23Jk hL24).2 r N hr37 hmm hmin

end Proofs

end DingClutter
