/-
Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import DingClutter.Defs.Core
public import DingClutter.Proofs.ClutterBasics
public import DingClutter.Proofs.CommonApexBase
public import DingClutter.Proofs.LehmanBasics
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 (Part 1): Sharp-Order Displacement Bound & Pure-Deletion Exclusions

Unconditional proofs (parametrized on Section 2 `Lemma 2.2` and `Lemma 2.4`) of:
- Lemma 5.1 (`lemma_5_1_sharp_displacement`), and
- Theorem 5.2 (`theorem_5_2_sharp_pure_deletion`).
-/

@[expose] public section

open scoped BigOperators

namespace DingClutter

namespace Proofs

variable {α : Type*} [DecidableEq α]

/-! ### Helper: `M.contract {j}` cover extraction from a cover of `N.minor D' (insert j C)` -/

private lemma minor_edge_contains_M_edge {N : Clutter α} {D C D' C' : Finset α}
    (hDsub : D' ⊆ D) (hCsub : C ⊆ C') {e : Finset α}
    (he : e ∈ (N.minor D C).edges) :
    ∃ e' ∈ (N.minor D' C').edges, e' ⊆ e \ C' := by
  rcases (Clutter.mem_minimalize.mp he).1 |> Finset.mem_image.mp with ⟨g, hgdel, rfl⟩
  rcases Finset.mem_filter.mp hgdel with ⟨hgE, hgD⟩
  have hgD' : Disjoint g D' := Disjoint.mono_right hDsub hgD
  have hgdel' : g ∈ (N.delete D').edges := Finset.mem_filter.mpr ⟨hgE, hgD'⟩
  rcases Clutter.exists_minimalize_subset (S := (N.delete D').edges.image (fun f => f \ C'))
    (Finset.mem_image.mpr ⟨g, hgdel', rfl⟩) with ⟨e', he'min, he'sub⟩
  have hsd_eq : (g \ C) \ C' = g \ C' := by
    ext x; simp only [Finset.mem_sdiff]; exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩,
      fun ⟨h1, h3⟩ => ⟨⟨h1, fun h2 => h3 (hCsub h2)⟩, h3⟩⟩
  exact ⟨e', he'min, hsd_eq ▸ he'sub⟩

private lemma cover_of_minor_gives_M_contract_cover {N : Clutter α} {D C D' : Finset α}
    (hDsub : D' ⊆ D) (hDC : Disjoint D C) {j : α} (hjW : j ∈ (N.minor D C).ground)
    {B : Finset α} (hB : (N.minor D' (insert j C)).IsCover B)
    (hBsub : B ⊆ (N.minor D C).ground ∪ (D \ D')) :
    ((N.minor D C).contract {j}).IsCover (B ∩ (N.minor D C).ground) := by
  set M := N.minor D C
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxB, hxM⟩
    have hx_nj : x ≠ j := by
      have hx_gr := hB.1 hxB
      simp only [Clutter.minor, Clutter.delete, Clutter.contract, Finset.mem_sdiff,
        Finset.mem_insert] at hx_gr
      exact fun h => hx_gr.2 (Or.inl h)
    exact Finset.mem_sdiff.mpr ⟨hxM, Finset.notMem_singleton.mpr hx_nj⟩
  · intro e' he'
    rcases (Clutter.mem_minimalize.mp he').1 |> Finset.mem_image.mp with ⟨e, heM, rfl⟩
    rcases minor_edge_contains_M_edge hDsub (Finset.subset_insert j C) heM with ⟨f, hf_min, hf_sub⟩
    rcases hB.2 f hf_min with ⟨x, hx⟩
    rw [Finset.mem_inter] at hx
    have hx_e : x ∈ e := (Finset.mem_sdiff.mp (hf_sub hx.2)).1
    have hx_nj : x ≠ j := fun h => (Finset.mem_sdiff.mp (hf_sub hx.2)).2 (h ▸ Finset.mem_insert_self _ _)
    have hxM : x ∈ M.ground := M.subset_ground e heM hx_e
    exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hx.1, hxM⟩,
      Finset.mem_sdiff.mpr ⟨hx_e, Finset.notMem_singleton.mpr hx_nj⟩⟩⟩

/-! ### Lemma 5.1 (`lem:sharp-displacement`) -/

set_option maxHeartbeats 800000 in
/-- Lemma 5.1 (`lem:sharp-displacement`): Sharp-order private-trace uniqueness and
displacement bound for arbitrary `(|D|, |C|)`. -/
theorem lemma_5_1_proved (hL22 : Lemma22Poly α)
    (r : ℕ) (hr : 3 ≤ r) (N : Clutter α)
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
    (∃! P : Finset α, P ∈ N.privateOrdinaryTraces D C u ∧ P.card = h) ∧
    (∀ P : Finset α, P ∈ N.privateOrdinaryTraces D C u → P.card = h →
      (∀ B ∈ M.minSizeCovers, (B ∩ P).card ≤ 1) ∧
      (∀ B ∈ M.minSizeCovers, (B ∩ P).Nonempty → N.IsGoodCoverAt D C u B) ∧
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
      (∀ S ∈ N.privateOrdinaryTraces D C u, S.card < h + d → P ⊆ S) ∧
      (C.card < d → ∀ e ∈ N.privateMinEdges D u, P ⊆ e) ∧
      (C.card ≤ r - 2 → s ≤ C.card + 3)) := by
  classical
  dsimp only
  set M := N.minor D C
  set W := M.ground
  set m := W.card
  set s := M.tau
  set d := M.minEdgeSize * s - m
  set h := N.minPrivateTraceSize D C u
  have ⟨hq_eq, hd_eq, hBsubA_all⟩ := sharp_order_identities hMleh hMq hsharp
  have ⟨hd1, _, _, hmat⟩ := lehman_core_bounds hMleh
  have hs2 : 2 ≤ s := hMleh.2.2.1
  have huD : u ∈ D := hu.1
  have huG : u ∈ N.ground := hD huD
  have hW_eq : W = N.ground \ (D ∪ C) := by
    ext x; simp [W, M, Clutter.minor, Clutter.delete, Clutter.contract, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hu_nW : u ∉ W := by rw [hW_eq]; simp [huD]
  have hu_nC : u ∉ C := Finset.disjoint_left.mp hDC huD
  -- Private traces nonempty and h ≤ r - 1
  have hTne : (N.privateOrdinaryTraces D C u).Nonempty := by
    rcases hu.2 with ⟨e0, he0⟩
    rcases Finset.mem_filter.mp he0 with ⟨he0min, he0D⟩
    exact ⟨e0 ∩ (N.ground \ (D ∪ C)), Finset.mem_image.mpr
      ⟨e0, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he0min).1, he0D⟩, rfl⟩⟩
  have h_le_card : ∀ S ∈ N.privateOrdinaryTraces D C u, h ≤ S.card := by
    intro S hS
    simp only [h, Clutter.minPrivateTraceSize, hTne, ↓reduceDIte]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem Finset.card hS)
  have hex_short : ∃ P₀ ∈ N.privateOrdinaryTraces D C u, P₀.card = h := by
    have hmem := Finset.min'_mem ((N.privateOrdinaryTraces D C u).image Finset.card) (hTne.image Finset.card)
    rcases Finset.mem_image.mp hmem with ⟨P₀, hP₀, hcard⟩
    exact ⟨P₀, hP₀, by simp only [h, Clutter.minPrivateTraceSize, hTne, ↓reduceDIte, hcard]⟩
  have hh_le_rm1 : h ≤ r - 1 := by
    rcases hu.2 with ⟨e0, he0⟩
    rcases Finset.mem_filter.mp he0 with ⟨he0min, he0D⟩
    have he0E := (Finset.mem_filter.mp he0min).1
    have he0_card : e0.card = r := by rw [← hmin]; exact (Finset.mem_filter.mp he0min).2
    have hu_in_e0 : u ∈ e0 := (Finset.mem_inter.mp (he0D.symm ▸ Finset.mem_singleton_self u)).1
    have htr_mem : e0 ∩ (N.ground \ (D ∪ C)) ∈ N.privateOrdinaryTraces D C u :=
      Finset.mem_image.mpr ⟨e0, Finset.mem_filter.mpr ⟨he0E, he0D⟩, rfl⟩
    have hsub : e0 ∩ (N.ground \ (D ∪ C)) ⊆ e0.erase u := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).2
        (h ▸ Finset.mem_union_left C huD), (Finset.mem_inter.mp hx).1⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hu_in_e0, he0_card] at hle
    exact le_trans (h_le_card _ htr_mem) hle
  -- Also every u-private edge e has r - 1 - C.card ≤ (e ∩ W).card
  have htr_ge_C : ∀ S ∈ N.privateOrdinaryTraces D C u, r - 1 ≤ S.card + C.card := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨e, he, rfl⟩
    rcases Finset.mem_filter.mp he with ⟨heE, heD⟩
    have he_ge : r ≤ e.card := hmin ▸ Clutter.minEdgeSize_le_card heE
    have hsub : e ⊆ insert u (C ∪ (e ∩ (N.ground \ (D ∪ C)))) := by
      intro x hxe
      by_cases hxD : x ∈ D
      · have : x ∈ e ∩ D := Finset.mem_inter.mpr ⟨hxe, hxD⟩
        rw [heD] at this; exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp this))
      · by_cases hxC : x ∈ C
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hxC)
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_inter.mpr
            ⟨hxe, Finset.mem_sdiff.mpr ⟨N.subset_ground e heE hxe, by simp [hxD, hxC]⟩⟩))
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le u (C ∪ (e ∩ (N.ground \ (D ∪ C))))
    have h3 := Finset.card_union_le C (e ∩ (N.ground \ (D ∪ C)))
    omega
  -- Every edge of N avoiding D.erase u is either disjoint from D (giving an M-edge of size ≥ r+1)
  -- or u-private (giving insert u (e ∩ W) with |e ∩ W| ≥ h)!
  let Nu := N.minor (D.erase u) C
  have hNu_ground : Nu.ground = insert u W := by
    ext x
    simp only [Nu, Clutter.minor, Clutter.delete, Clutter.contract, Finset.mem_sdiff,
      Finset.mem_erase, Finset.mem_insert, hW_eq, Finset.mem_union]
    constructor
    · rintro ⟨⟨hxG, hnot⟩, hxC⟩
      by_cases hxu : x = u
      · left; exact hxu
      · right; refine ⟨hxG, ?_⟩
        rintro (hxD | hxC')
        · exact hnot ⟨hxu, hxD⟩
        · exact hxC hxC'
    · rintro (rfl | ⟨hxG, hnot⟩)
      · exact ⟨⟨huG, fun h => h.1 rfl⟩, hu_nC⟩
      · refine ⟨⟨hxG, fun h => hnot (Or.inl h.2)⟩, fun h => hnot (Or.inr h)⟩
  have hNu_ideal : Nu.IsRIdeal r := by
    refine hmm.2 (D.erase u) C (Finset.Subset.trans (Finset.erase_subset _ _) hD) hC
      (Disjoint.mono_left (Finset.erase_subset _ _) hDC) ?_
    have hne : (D.erase u).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem huD]; omega)
    exact hne.mono Finset.subset_union_left
  have hproj_u : ∀ g ∈ (N.delete (D.erase u)).edges,
      (Disjoint g D ∧ r + 1 ≤ (g \ C).card ∧ g \ C ⊆ W) ∨
      (g ∈ N.privateEdges D u ∧ g \ C = insert u (g ∩ (N.ground \ (D ∪ C)))) := by
    intro g hg
    rcases Finset.mem_filter.mp hg with ⟨hgE, hgDer⟩
    by_cases hug : u ∈ g
    · right
      have hgD : g ∩ D = {u} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨hxg, hxD⟩
          by_contra hxu
          exact Finset.disjoint_left.mp hgDer hxg (Finset.mem_erase.mpr ⟨hxu, hxD⟩)
        · rintro rfl; exact ⟨hug, huD⟩
      refine ⟨Finset.mem_filter.mpr ⟨hgE, hgD⟩, ?_⟩
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hxg, hxC⟩
        by_cases hxu : x = u
        · left; exact hxu
        · right; refine ⟨hxg, N.subset_ground g hgE hxg, ?_⟩
          rintro (hxD | hxC')
          · exact Finset.disjoint_left.mp hgDer hxg (Finset.mem_erase.mpr ⟨hxu, hxD⟩)
          · exact hxC hxC'
      · rintro (rfl | ⟨hxg, _, hnot⟩)
        · exact ⟨hug, hu_nC⟩
        · exact ⟨hxg, fun h => hnot (Or.inr h)⟩
    · left
      have hgD : Disjoint g D := by
        rw [Finset.disjoint_left]; intro x hxg hxD
        have hxu : x ≠ u := fun h => hug (h ▸ hxg)
        exact Finset.disjoint_left.mp hgDer hxg (Finset.mem_erase.mpr ⟨hxu, hxD⟩)
      have hg_delD : g ∈ (N.delete D).edges := Finset.mem_filter.mpr ⟨hgE, hgD⟩
      rcases Clutter.exists_minimalize_subset (S := (N.delete D).edges.image (fun f => f \ C))
        (Finset.mem_image.mpr ⟨g, hg_delD, rfl⟩) with ⟨e', he'M, he'sub⟩
      have hge : r + 1 ≤ (g \ C).card :=
        le_trans (hq_eq ▸ Clutter.minEdgeSize_le_card he'M) (Finset.card_le_card he'sub)
      have hsubW : g \ C ⊆ W := by
        intro x hx; rw [hW_eq]; rcases Finset.mem_sdiff.mp hx with ⟨hxg, hxC⟩
        exact Finset.mem_sdiff.mpr ⟨N.subset_ground g hgE hxg,
          by simp [Finset.disjoint_left.mp hgD hxg, hxC]⟩
      exact ⟨hgD, hge, hsubW⟩
  -- Define U := union of all shortest u-private traces, W₀ := W \ U
  let ShortTraces := (N.privateOrdinaryTraces D C u).filter (fun S => S.card = h)
  let U := ShortTraces.biUnion id
  let W₀ := W \ U
  -- Step 1: On Nu with y u = r - h, y = 1 on W, show W₀ contains a cover of M!
  have hW₀_cov_M : ∃ B_cov : Finset α, B_cov ⊆ W₀ ∧ M.IsCover B_cov := by
    let y : α → ℕ := fun x => if x = u then r - h else if x ∈ W then 1 else 0
    have hy_Nu : Nu.IsRCover r y := by
      intro e he
      rcases (Clutter.mem_minimalize.mp he).1 |> Finset.mem_image.mp with ⟨g, hgdel, rfl⟩
      rcases hproj_u g hgdel with ⟨_, hge, hsubW⟩ | ⟨hgpriv, hgeq⟩
      · have hsum : ∑ x ∈ g \ C, y x = (g \ C).card := by
          calc _ = ∑ _x ∈ g \ C, 1 := Finset.sum_congr rfl fun x hx => by
                have hxu : x ≠ u := fun h => hu_nW (h ▸ hsubW hx)
                simp [y, hxu, hsubW hx]
            _ = _ := by simp
        omega
      · rw [hgeq]
        set S := g ∩ (N.ground \ (D ∪ C))
        have hSmem : S ∈ N.privateOrdinaryTraces D C u := Finset.mem_image.mpr ⟨g, hgpriv, rfl⟩
        have hSsubW : S ⊆ W := by rw [hW_eq]; exact Finset.inter_subset_right
        have hu_nS : u ∉ S := fun h => hu_nW (hSsubW h)
        rw [Finset.sum_insert hu_nS]
        have hyu : y u = r - h := by simp [y]
        have hsumS : ∑ x ∈ S, y x = S.card := by
          calc _ = ∑ _x ∈ S, 1 := Finset.sum_congr rfl fun x hx => by
                have hxu : x ≠ u := fun h => hu_nW (h ▸ hSsubW hx)
                simp [y, hxu, hSsubW hx]
            _ = _ := by simp
        have hSge := h_le_card S hSmem
        omega
    -- Every shortest trace P' gives a tight edge insert u P' ∈ Nu.edges!
    have hshort_in_Nu : ∀ P' ∈ ShortTraces, insert u P' ∈ Nu.edges ∧ ∑ x ∈ insert u P', y x = r := by
      intro P' hP'
      rcases Finset.mem_filter.mp hP' with ⟨hP'tr, hP'card⟩
      rcases Finset.mem_image.mp hP'tr with ⟨g, hgpriv, rfl⟩
      have hgdel : g ∈ (N.delete (D.erase u)).edges := by
        rcases Finset.mem_filter.mp hgpriv with ⟨hgE, hgD⟩
        refine Finset.mem_filter.mpr ⟨hgE, ?_⟩
        rw [Finset.disjoint_left]; intro x hxg hxer
        have hxu : x ≠ u := (Finset.mem_erase.mp hxer).1
        have hxD : x ∈ D := Finset.mem_of_mem_erase hxer
        have : x ∈ g ∩ D := Finset.mem_inter.mpr ⟨hxg, hxD⟩
        rw [hgD] at this; exact hxu (Finset.mem_singleton.mp this)
      have hgeq : g \ C = insert u (g ∩ (N.ground \ (D ∪ C))) := by
        rcases hproj_u g hgdel with ⟨hgD, _, _⟩ | ⟨_, heq⟩
        · exfalso
          have hu_in : u ∈ g ∩ D := (Finset.mem_filter.mp hgpriv).2.symm ▸ Finset.mem_singleton_self u
          exact Finset.disjoint_left.mp hgD (Finset.mem_inter.mp hu_in).1 huD
        · exact heq
      set S := g ∩ (N.ground \ (D ∪ C))
      have hSsubW : S ⊆ W := by rw [hW_eq]; exact Finset.inter_subset_right
      have hu_nS : u ∉ S := fun h => hu_nW (hSsubW h)
      have hy_sum : ∑ x ∈ insert u S, y x = r := by
        rw [Finset.sum_insert hu_nS]
        have hyu : y u = r - h := by simp [y]
        have hsumS : ∑ x ∈ S, y x = S.card := by
          calc _ = ∑ _x ∈ S, 1 := Finset.sum_congr rfl fun x hx => by
                have hxu : x ≠ u := fun h => hu_nW (h ▸ hSsubW hx)
                simp [y, hxu, hSsubW hx]
            _ = _ := by simp
        rw [hyu, hsumS, hP'card]; omega
      -- Since every x ∈ insert u S has y x ≥ 1, any minimal subset e' ⊆ insert u S with y(e') ≥ r must equal insert u S!
      rcases Clutter.exists_minimalize_subset (S := (N.delete (D.erase u)).edges.image (fun f => f \ C))
        (Finset.mem_image.mpr ⟨g, hgdel, hgeq⟩) with ⟨e', he'Nu, he'sub⟩
      have he'_eq : e' = insert u S := by
        by_contra hne
        have hss : e' ⊂ insert u S := Finset.ssubset_iff_subset_ne.mpr ⟨he'sub, hne⟩
        rcases Finset.exists_of_ssubset hss with ⟨z, hzins, hzne'⟩
        have hyz : 1 ≤ y z := by
          rcases Finset.mem_insert.mp hzins with rfl | hzS
          · simp [y]; omega
          · have hzu : z ≠ u := fun h => hu_nS (h ▸ hzS)
            simp [y, hzu, hSsubW hzS]
        have hadd := Finset.add_sum_erase (insert u S) y hzins
        have hsub2 : e' ⊆ (insert u S).erase z := fun w hw =>
          Finset.mem_erase.mpr ⟨fun h => hzne' (h ▸ hw), he'sub hw⟩
        have hle2 := Finset.sum_le_sum_of_subset hsub2 (f := y)
        have hge_r := hy_Nu e' he'Nu
        omega
      exact ⟨he'_eq ▸ he'Nu, hy_sum⟩
    rcases hex_short with ⟨P₀, hP₀tr, hP₀card⟩
    have hP₀short : P₀ ∈ ShortTraces := Finset.mem_filter.mpr ⟨hP₀tr, hP₀card⟩
    have hNu_ne : Nu.edges.Nonempty := ⟨insert u P₀, (hshort_in_Nu P₀ hP₀short).1⟩
    have hNu_nempty : ∅ ∉ Nu.edges := fun hem => by have := hy_Nu ∅ hem; simp at this; omega
    rcases (hL22 Nu hNu_ne hNu_nempty r (by omega)).1.mp hNu_ideal y hy_Nu with ⟨_, t, μ, hμ, hsum1, hdom⟩
    have hdom' : ∀ x ∈ Nu.ground, (∑ B ∈ t, if x ∈ B then μ B else 0) ≤ (y x : ℝ) / (r : ℝ) := by
      intro x hx; simpa [hx] using hdom x hx
    have hsat_u := (Clutter.packing_tight_edge (by omega : 1 ≤ r) hμ hsum1 hdom'
      (hshort_in_Nu P₀ hP₀short).1 (hshort_in_Nu P₀ hP₀short).2).2 u (Finset.mem_insert_self _ _)
    have hex_Cu : ∃ C₀ ∈ t, u ∈ C₀ := by
      by_contra hnone; push Not at hnone
      have h0 : (∑ B ∈ t, if u ∈ B then μ B else 0) = 0 :=
        Finset.sum_eq_zero fun B hB => ite_eq_right_iff.mpr (fun huB => False.elim (hnone B hB huB))
      rw [h0] at hsat_u
      have hyu_pos : (0 : ℝ) < (y u : ℝ) / (r : ℝ) := by
        simp only [y, ↓reduceIte]
        have h1 : (0 : ℝ) < ((r - h : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - h)
        have h2 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
        positivity
      linarith
    rcases hex_Cu with ⟨C₀, hC₀, huC₀⟩
    refine ⟨C₀ ∩ W, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxC₀, hxW⟩
      refine Finset.mem_sdiff.mpr ⟨hxW, fun hxU => ?_⟩
      rcases Finset.mem_biUnion.mp hxU with ⟨P', hP'short, hxP'⟩
      have hcard1 := (Clutter.packing_tight_edge (by omega : 1 ≤ r) hμ hsum1 hdom'
        (hshort_in_Nu P' hP'short).1 (hshort_in_Nu P' hP'short).2).1 C₀ hC₀
      have hxu : x ≠ u := fun h => hu_nW (h ▸ hxW)
      have h2 : ({u, x} : Finset α) ⊆ C₀ ∩ insert u P' := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_inter.mpr ⟨huC₀, Finset.mem_insert_self _ _⟩
        · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_inter.mpr ⟨hxC₀, Finset.mem_insert_of_mem hxP'⟩
      have hle := Finset.card_le_card h2
      rw [Finset.card_pair hxu.symm, hcard1] at hle; omega
    · refine ⟨Finset.inter_subset_right, ?_⟩
      intro e heM
      rcases minor_edge_contains_M_edge (Finset.erase_subset u D) (Finset.Subset.refl C) heM with
        ⟨f, hfNu, hfsub⟩
      rcases (hμ C₀ hC₀).1.1.2 f hfNu with ⟨x, hx⟩
      rw [Finset.mem_inter] at hx
      have hxe : x ∈ e := (Finset.mem_sdiff.mp (hfsub hx.2)).1
      exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hx.1, M.subset_ground e heM hxe⟩, hxe⟩⟩
  -- Step 2: Hole-j packing on Nu_j := N.minor (D.erase u) (insert j C) for any j ∈ W₀!
  obtain ⟨_, _, _, _, _, _, A0, B0, hA0, hA0inj, hB0, hB0inj, hAB0⟩ := id hMleh
  have hole_j_packing : ∀ j ∈ W₀,
      ∃ (t : Finset (Finset α)) (μ : Finset α → ℝ),
        (∀ B ∈ t, 0 < μ B) ∧
        (∑ B ∈ t, μ B = 1) ∧
        (∀ B ∈ t, ∃ i : Fin m, B ∩ W = B0 i) ∧
        (∀ i : Fin m, (r : ℝ) * (∑ B ∈ t.filter (fun B => B ∩ W = B0 i), μ B) =
          (1 - if j ∈ A0 i then (1 : ℝ) else 0) / ((s - 1 : ℕ) : ℝ)) ∧
        (∀ P' ∈ ShortTraces, ∀ B ∈ t, (B ∩ insert u P').card = 1) ∧
        (∃ B ∈ t, u ∈ B) ∧
        (∀ B ∈ t, u ∉ B → N.IsGoodCoverAt D C u (B ∩ W)) ∧
        (∀ B ∈ t, u ∈ B → B ∩ W ⊆ W₀.erase j) := by
    intro j hjW₀
    have hjW : j ∈ W := (Finset.mem_sdiff.mp hjW₀).1
    have hj_nU : j ∉ U := (Finset.mem_sdiff.mp hjW₀).2
    have hjG : j ∈ N.ground := (Finset.mem_sdiff.mp (hW_eq ▸ hjW)).1
    have hj_nD : j ∉ D := fun h => (Finset.mem_sdiff.mp (hW_eq ▸ hjW)).2 (Finset.mem_union_left C h)
    have hju : j ≠ u := fun h => hj_nD (h ▸ huD)
    let Nuj := N.minor (D.erase u) (insert j C)
    have hNuj_ideal : Nuj.IsRIdeal r := by
      refine hmm.2 (D.erase u) (insert j C) (Finset.Subset.trans (Finset.erase_subset _ _) hD)
        (Finset.insert_subset_iff.mpr ⟨hjG, hC⟩) ?_ ?_
      · rw [Finset.disjoint_insert_right]
        exact ⟨fun h => hj_nD (Finset.mem_of_mem_erase h), Disjoint.mono_left (Finset.erase_subset _ _) hDC⟩
      · exact (Finset.insert_nonempty j C).mono Finset.subset_union_right
    have hNuj_ground : Nuj.ground = insert u (W.erase j) := by
      have heq : Nuj = Nu.contract {j} := by
        simp only [Nuj, Nu, Clutter.minor_contract]
        congr 1; ext x; simp [Finset.mem_insert]
      rw [heq]
      change Nu.ground \ {j} = insert u (W.erase j)
      rw [hNu_ground]
      ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨(rfl | hxW), hxj⟩
        · left; rfl
        · right; exact ⟨hxj, hxW⟩
      · rintro (rfl | ⟨hxj, hxW⟩)
        · exact ⟨Or.inl rfl, hju.symm⟩
        · exact ⟨Or.inr hxW, hxj⟩
    let y : α → ℕ := fun x => if x = u then r - h else if x ∈ W.erase j then 1 else 0
    have hy_Nuj : Nuj.IsRCover r y := by
      intro e he
      rcases (Clutter.mem_minimalize.mp he).1 |> Finset.mem_image.mp with ⟨g, hgdel, rfl⟩
      have hsd : g \ insert j C = (g \ C).erase j := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
      rw [hsd]
      rcases hproj_u g hgdel with ⟨_, hge, hsubW⟩ | ⟨hgpriv, hgeq⟩
      · have hsub_er : (g \ C).erase j ⊆ W.erase j := Finset.erase_subset_erase j hsubW
        have hsum : ∑ x ∈ (g \ C).erase j, y x = ((g \ C).erase j).card := by
          calc _ = ∑ _x ∈ (g \ C).erase j, 1 := Finset.sum_congr rfl fun x hx => by
                have hxu : x ≠ u := fun h => hu_nW (h ▸ Finset.mem_of_mem_erase (hsub_er hx))
                have hmem : x ∈ W.erase j := hsub_er hx
                simp only [y, hxu, hmem, ↓reduceIte]
            _ = _ := by simp
        have hcard_ge : r ≤ ((g \ C).erase j).card := by
          have := Finset.card_erase_le (s := g \ C) (a := j)
          by_cases hjg : j ∈ g \ C
          · rw [Finset.card_erase_of_mem hjg]; omega
          · rw [Finset.erase_eq_of_notMem hjg]; omega
        omega
      · rw [hgeq]
        set S := g ∩ (N.ground \ (D ∪ C))
        have hSmem : S ∈ N.privateOrdinaryTraces D C u := Finset.mem_image.mpr ⟨g, hgpriv, rfl⟩
        have hSsubW : S ⊆ W := by rw [hW_eq]; exact Finset.inter_subset_right
        have hu_nS : u ∉ S := fun h => hu_nW (hSsubW h)
        have her_ins : (insert u S).erase j = insert u (S.erase j) := by
          ext x; simp only [Finset.mem_erase, Finset.mem_insert]
          exact ⟨fun ⟨hxj, hx⟩ => by rcases hx with rfl | hxS; exact Or.inl rfl; exact Or.inr ⟨hxj, hxS⟩,
            fun hx => by rcases hx with rfl | ⟨hxj, hxS⟩; exact ⟨hju.symm, Or.inl rfl⟩; exact ⟨hxj, Or.inr hxS⟩⟩
        rw [her_ins, Finset.sum_insert (fun h => hu_nS (Finset.mem_of_mem_erase h))]
        have hyu : y u = r - h := by simp [y]
        have hsumS : ∑ x ∈ S.erase j, y x = (S.erase j).card := by
          calc _ = ∑ _x ∈ S.erase j, 1 := Finset.sum_congr rfl fun x hx => by
                have hxu : x ≠ u := fun h => hu_nS (h ▸ Finset.mem_of_mem_erase hx)
                have hmem : x ∈ W.erase j := Finset.erase_subset_erase j hSsubW hx
                simp only [y, hxu, hmem, ↓reduceIte]
            _ = _ := by simp
        have hSge := h_le_card S hSmem
        have hcard_er : h ≤ (S.erase j).card := by
          by_cases hcard_eq : S.card = h
          · have hj_nS : j ∉ S := fun h => hj_nU (Finset.mem_biUnion.mpr
              ⟨S, Finset.mem_filter.mpr ⟨hSmem, hcard_eq⟩, h⟩)
            rw [Finset.erase_eq_of_notMem hj_nS]; omega
          · by_cases hjS : j ∈ S
            · rw [Finset.card_erase_of_mem hjS]; omega
            · rw [Finset.erase_eq_of_notMem hjS]; omega
        omega
    -- Every shortest trace P' ∈ ShortTraces avoids j and gives tight edge insert u P' ∈ Nuj.edges!
    have hshort_in_Nuj : ∀ P' ∈ ShortTraces, insert u P' ∈ Nuj.edges ∧ ∑ x ∈ insert u P', y x = r := by
      intro P' hP'
      rcases Finset.mem_filter.mp hP' with ⟨hP'tr, hP'card⟩
      rcases Finset.mem_image.mp hP'tr with ⟨g, hgpriv, rfl⟩
      set S := g ∩ (N.ground \ (D ∪ C))
      have hj_nS : j ∉ S := fun h => hj_nU (Finset.mem_biUnion.mpr ⟨S, hP', h⟩)
      have hSsubW : S ⊆ W := by rw [hW_eq]; exact Finset.inter_subset_right
      have hSsub_er : S ⊆ W.erase j := fun x hx => Finset.mem_erase.mpr ⟨fun h => hj_nS (h ▸ hx), hSsubW hx⟩
      have hu_nS : u ∉ S := fun h => hu_nW (hSsubW h)
      have hgdel : g ∈ (N.delete (D.erase u)).edges := by
        rcases Finset.mem_filter.mp hgpriv with ⟨hgE, hgD⟩
        refine Finset.mem_filter.mpr ⟨hgE, ?_⟩
        rw [Finset.disjoint_left]; intro x hxg hxer
        have : x ∈ g ∩ D := Finset.mem_inter.mpr ⟨hxg, Finset.mem_of_mem_erase hxer⟩
        rw [hgD] at this; exact (Finset.mem_erase.mp hxer).1 (Finset.mem_singleton.mp this)
      have hgeq : g \ insert j C = insert u S := by
        have hsd : g \ insert j C = (g \ C).erase j := by ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        rw [hsd]
        rcases hproj_u g hgdel with ⟨hgD, _, _⟩ | ⟨_, heq⟩
        · exfalso; exact Finset.disjoint_left.mp hgD
            (Finset.mem_inter.mp ((Finset.mem_filter.mp hgpriv).2.symm ▸ Finset.mem_singleton_self u)).1 huD
        · rw [heq, Finset.erase_eq_of_notMem (by
            intro hj_in; rcases Finset.mem_insert.mp hj_in with h1 | h2
            · exact hju h1
            · exact hj_nS h2)]
      have hy_sum : ∑ x ∈ insert u S, y x = r := by
        rw [Finset.sum_insert hu_nS]
        have hyu : y u = r - h := by simp [y]
        have hsumS : ∑ x ∈ S, y x = S.card := by
          calc _ = ∑ _x ∈ S, 1 := Finset.sum_congr rfl fun x hx => by
                have hxu : x ≠ u := fun h => hu_nS (h ▸ hx)
                have hmem : x ∈ W.erase j := hSsub_er hx
                simp only [y, hxu, hmem, ↓reduceIte]
            _ = _ := by simp
        rw [hyu, hsumS, hP'card]; omega
      rcases Clutter.exists_minimalize_subset (S := (N.delete (D.erase u)).edges.image (fun f => f \ insert j C))
        (Finset.mem_image.mpr ⟨g, hgdel, hgeq⟩) with ⟨e', he'Nuj, he'sub⟩
      have he'_eq : e' = insert u S := by
        by_contra hne
        have hss : e' ⊂ insert u S := Finset.ssubset_iff_subset_ne.mpr ⟨he'sub, hne⟩
        rcases Finset.exists_of_ssubset hss with ⟨z, hzins, hzne'⟩
        have hyz : 1 ≤ y z := by
          rcases Finset.mem_insert.mp hzins with rfl | hzS
          · simp [y]; omega
          · have hzu : z ≠ u := fun h => hu_nS (h ▸ hzS)
            have hmem : z ∈ W.erase j := hSsub_er hzS
            simp only [y, hzu, hmem, ↓reduceIte]; omega
        have hadd := Finset.add_sum_erase (insert u S) y hzins
        have hsub2 : e' ⊆ (insert u S).erase z := fun w hw =>
          Finset.mem_erase.mpr ⟨fun h => hzne' (h ▸ hw), he'sub hw⟩
        have hle2 := Finset.sum_le_sum_of_subset hsub2 (f := y)
        have hge_r := hy_Nuj e' he'Nuj
        omega
      exact ⟨he'_eq ▸ he'Nuj, hy_sum⟩
    rcases hex_short with ⟨P₀, hP₀tr, hP₀card⟩
    have hP₀short : P₀ ∈ ShortTraces := Finset.mem_filter.mpr ⟨hP₀tr, hP₀card⟩
    have hNuj_ne : Nuj.edges.Nonempty := ⟨insert u P₀, (hshort_in_Nuj P₀ hP₀short).1⟩
    have hNuj_nempty : ∅ ∉ Nuj.edges := fun hem => by have := hy_Nuj ∅ hem; simp at this; omega
    rcases (hL22 Nuj hNuj_ne hNuj_nempty r (by omega)).1.mp hNuj_ideal y hy_Nuj with ⟨_, t, μ, hμ, hsum1, hdom⟩
    have hdom' : ∀ x ∈ Nuj.ground, (∑ B ∈ t, if x ∈ B then μ B else 0) ≤ (y x : ℝ) / (r : ℝ) := by
      intro x hx; simpa [hx] using hdom x hx
    -- Apply sharp_one_hole_law!
    have hC_cov_Mj : ∀ B ∈ t, (M.contract {j}).IsCover (B ∩ W) := fun B hB =>
      cover_of_minor_gives_M_contract_cover (Finset.erase_subset u D) hDC hjW (hμ B hB).1.1
        (by
          intro x hxB; have hxgr := (hμ B hB).1.1.1 hxB; rw [hNuj_ground] at hxgr
          rcases Finset.mem_insert.mp hxgr with hxu | hxW
          · rw [hxu]; exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨huD, Finset.notMem_erase u D⟩)
          · exact Finset.mem_union_left _ (Finset.mem_of_mem_erase hxW))
    have hdom_W : ∀ x ∈ W.erase j, (r : ℝ) * (∑ B ∈ t, if x ∈ B then μ B else 0) ≤ 1 := by
      intro x hx
      have hxgr : x ∈ Nuj.ground := by rw [hNuj_ground]; exact Finset.mem_insert_of_mem hx
      have hxu : x ≠ u := fun h => hu_nW (h ▸ Finset.mem_of_mem_erase hx)
      have hd := hdom' x hxgr
      have hyx : y x = 1 := by simp only [y, hxu, hx, ↓reduceIte]
      rw [hyx, Nat.cast_one] at hd
      have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have := (le_div_iff₀ hrpos).mp hd; linarith
    have hno_j : ∀ B ∈ t, j ∉ B := fun B hB hjB => by
      have hjgr := (hμ B hB).1.1.1 hjB; rw [hNuj_ground] at hjgr
      rcases Finset.mem_insert.mp hjgr with rfl | hjer
      · exact hju rfl
      · exact (Finset.mem_erase.mp hjer).1 rfl
    have ⟨hB_in_B0, hlam_eq⟩ := sharp_one_hole_law (by omega : 1 ≤ r) hMleh hMq hsharp
      hA0 hA0inj hB0 hB0inj hAB0 hjW (fun B hB => (hμ B hB).2) hsum1 hC_cov_Mj hdom_W hno_j
    have htight_all : ∀ P' ∈ ShortTraces, ∀ B ∈ t, (B ∩ insert u P').card = 1 := fun P' hP' B hB =>
      (Clutter.packing_tight_edge (by omega : 1 ≤ r) hμ hsum1 hdom'
        (hshort_in_Nuj P' hP').1 (hshort_in_Nuj P' hP').2).1 B hB
    have hsat_u := (Clutter.packing_tight_edge (by omega : 1 ≤ r) hμ hsum1 hdom'
      (hshort_in_Nuj P₀ hP₀short).1 (hshort_in_Nuj P₀ hP₀short).2).2 u (Finset.mem_insert_self _ _)
    have hex_Bu : ∃ B ∈ t, u ∈ B := by
      by_contra hnone; push Not at hnone
      have h0 : (∑ B ∈ t, if u ∈ B then μ B else 0) = 0 :=
        Finset.sum_eq_zero fun B hB => ite_eq_right_iff.mpr (fun huB => False.elim (hnone B hB huB))
      rw [h0] at hsat_u
      have hyu_pos : (0 : ℝ) < (y u : ℝ) / (r : ℝ) := by
        simp only [y, ↓reduceIte]
        have h1 : (0 : ℝ) < ((r - h : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - h)
        have h2 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
        positivity
      linarith
    refine ⟨t, μ, fun B hB => (hμ B hB).2, hsum1, hB_in_B0, hlam_eq, htight_all, hex_Bu, ?_, ?_⟩
    · -- u ∉ B ⇒ B ∩ W is a good cover at u!
      intro B hB hu_nB S hS
      rcases Finset.mem_image.mp hS with ⟨g, hgpriv, rfl⟩
      have hgdel : g ∈ (N.delete (D.erase u)).edges := by
        rcases Finset.mem_filter.mp hgpriv with ⟨hgE, hgD⟩
        refine Finset.mem_filter.mpr ⟨hgE, ?_⟩
        rw [Finset.disjoint_left]; intro x hxg hxer
        have : x ∈ g ∩ D := Finset.mem_inter.mpr ⟨hxg, Finset.mem_of_mem_erase hxer⟩
        rw [hgD] at this; exact (Finset.mem_erase.mp hxer).1 (Finset.mem_singleton.mp this)
      rcases Clutter.exists_minimalize_subset (S := (N.delete (D.erase u)).edges.image (fun f => f \ insert j C))
        (Finset.mem_image.mpr ⟨g, hgdel, rfl⟩) with ⟨e', he'Nuj, he'sub⟩
      rcases (hμ B hB).1.1.2 e' he'Nuj with ⟨x, hx⟩
      rw [Finset.mem_inter] at hx
      have hxu : x ≠ u := fun h => hu_nB (h ▸ hx.1)
      have hxgr := (hμ B hB).1.1.1 hx.1; rw [hNuj_ground] at hxgr
      have hxW : x ∈ W := by
        rcases Finset.mem_insert.mp hxgr with rfl | hxer
        · exact False.elim (hxu rfl)
        · exact Finset.mem_of_mem_erase hxer
      have hxg : x ∈ g := (Finset.mem_sdiff.mp (he'sub hx.2)).1
      exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hx.1, hxW⟩,
        Finset.mem_inter.mpr ⟨hxg, hW_eq ▸ hxW⟩⟩⟩
    · -- u ∈ B ⇒ B ∩ W ⊆ W₀.erase j!
      intro B hB huB x hx
      rcases Finset.mem_inter.mp hx with ⟨hxB, hxW⟩
      have hxj : x ≠ j := fun h => hno_j B hB (h ▸ hxB)
      refine Finset.mem_erase.mpr ⟨hxj, Finset.mem_sdiff.mpr ⟨hxW, fun hxU => ?_⟩⟩
      rcases Finset.mem_biUnion.mp hxU with ⟨P', hP'short, hxP'⟩
      have hcard1 := htight_all P' hP'short B hB
      have hxu : x ≠ u := fun h => hu_nW (h ▸ hxW)
      have h2 : ({u, x} : Finset α) ⊆ B ∩ insert u P' := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_inter.mpr ⟨huB, Finset.mem_insert_self _ _⟩
        · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_inter.mpr ⟨hxB, Finset.mem_insert_of_mem hxP'⟩
      have hle := Finset.card_le_card h2
      rw [Finset.card_pair hxu.symm, hcard1] at hle; omega
  -- Step 3: Two distinct covers B0 i₁, B0 i₂ ⊆ W₀ expose EVERY B0 i via some hole j ∈ W₀ \ A0 i!
  have hex_hole_for : ∀ i : Fin m, ∃ j ∈ W₀, j ∉ A0 i := by
    rcases hW₀_cov_M with ⟨B_cov, hB_cov_sub, hB_cov_M⟩
    have hW₀_ne : W₀.Nonempty := by
      rcases hMleh.1 with ⟨e, he⟩
      rcases hB_cov_M.2 e he with ⟨x, hx⟩
      exact ⟨x, hB_cov_sub (Finset.mem_inter.mp hx).1⟩
    rcases hW₀_ne with ⟨j₁, hj₁⟩
    rcases hole_j_packing j₁ hj₁ with ⟨t₁, μ₁, _, _, hB₁, _, _, ⟨C₁, hC₁, huC₁⟩, _, hsub₁⟩
    rcases hB₁ C₁ hC₁ with ⟨i₁, hi₁⟩
    have hBi₁_sub : B0 i₁ ⊆ W₀ := hi₁ ▸ Finset.Subset.trans (hsub₁ C₁ hC₁ huC₁) (Finset.erase_subset _ _)
    have hBi₁_ne : (B0 i₁).Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_filter.mp (hB0 i₁)).2]; omega)
    rcases hBi₁_ne with ⟨j₂, hj₂⟩
    rcases hole_j_packing j₂ (hBi₁_sub hj₂) with ⟨t₂, μ₂, _, _, hB₂, _, _, ⟨C₂, hC₂, huC₂⟩, _, hsub₂⟩
    rcases hB₂ C₂ hC₂ with ⟨i₂, hi₂⟩
    have hBi₂_sub : B0 i₂ ⊆ W₀.erase j₂ := hi₂ ▸ hsub₂ C₂ hC₂ huC₂
    have hi₁₂ : i₁ ≠ i₂ := fun heq => (Finset.mem_erase.mp (hBi₂_sub (heq ▸ hj₂))).1 rfl
    intro i
    have hex_ne : ∃ ia ∈ ({i₁, i₂} : Finset (Fin m)), ia ≠ i := by
      by_cases h1 : i₁ = i
      · exact ⟨i₂, by simp, fun h => hi₁₂ (h1.trans h.symm)⟩
      · exact ⟨i₁, by simp, h1⟩
    rcases hex_ne with ⟨ia, hia, hia_ne⟩
    have hBia_sub : B0 ia ⊆ W₀ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hia
      rcases hia with rfl | rfl
      · exact hBi₁_sub
      · exact Finset.Subset.trans hBi₂_sub (Finset.erase_subset _ _)
    have hinter1 : (A0 i ∩ B0 ia).card = 1 := by simpa [Ne.symm hia_ne] using hAB0 i ia
    have hBia_card : (B0 ia).card = s := (Finset.mem_filter.mp (hB0 ia)).2
    have hdiff_ne : (B0 ia \ A0 i).Nonempty := Finset.card_pos.mp (by
      have := Finset.card_sdiff_add_card_inter (B0 ia) (A0 i)
      rw [Finset.inter_comm, hinter1, hBia_card] at this; omega)
    rcases hdiff_ne with ⟨j, hj⟩
    exact ⟨j, hBia_sub (Finset.mem_sdiff.mp hj).1, (Finset.mem_sdiff.mp hj).2⟩
  -- For EVERY i : Fin m, B0 i satisfies: ∀ P' ∈ ShortTraces, (B0 i ∩ P').card ≤ 1,
  -- ∀ P₁ P₂ ∈ ShortTraces, (B0 i ∩ P₁).card = (B0 i ∩ P₂).card,
  -- and if (B0 i ∩ P').Nonempty then N.IsGoodCoverAt D C u (B0 i)!
  have hB0_trace_props : ∀ i : Fin m,
      (∀ P' ∈ ShortTraces, (B0 i ∩ P').card ≤ 1) ∧
      (∀ P₁ ∈ ShortTraces, ∀ P₂ ∈ ShortTraces, (B0 i ∩ P₁).card = (B0 i ∩ P₂).card) ∧
      (∀ P' ∈ ShortTraces, (B0 i ∩ P').Nonempty → N.IsGoodCoverAt D C u (B0 i)) := by
    intro i
    rcases hex_hole_for i with ⟨j, hjW₀, hj_nA⟩
    rcases hole_j_packing j hjW₀ with ⟨t, μ, _, _, _, hlam_eq, htight, _, hgood, _⟩
    have hwt_pos : (0 : ℝ) < (r : ℝ) * (∑ B ∈ t.filter (fun B => B ∩ W = B0 i), μ B) := by
      rw [hlam_eq i, if_neg hj_nA, sub_zero]
      have : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s - 1)
      positivity
    have hfilt_ne : (t.filter (fun B => B ∩ W = B0 i)).Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty, mul_zero] at hwt_pos; linarith
    rcases hfilt_ne with ⟨B, hBf⟩
    rcases Finset.mem_filter.mp hBf with ⟨hBt, hBW⟩
    have hcard_eq : ∀ P' ∈ ShortTraces, (B0 i ∩ P').card = if u ∈ B then 0 else 1 := by
      intro P' hP'
      have hP'subW : P' ⊆ W := by
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hP').1 with ⟨g, _, rfl⟩
        rw [hW_eq]; exact Finset.inter_subset_right
      have hu_nP' : u ∉ P' := fun h => hu_nW (hP'subW h)
      have h1 := htight P' hP' B hBt
      have hinter_eq : B ∩ insert u P' = if u ∈ B then insert u (B0 i ∩ P') else B0 i ∩ P' := by
        ext x; by_cases huB : u ∈ B
        · simp only [huB, ↓reduceIte, Finset.mem_inter, Finset.mem_insert, ← hBW]
          constructor
          · rintro ⟨hxB, rfl | hxP'⟩; left; rfl; right; exact ⟨⟨hxB, hP'subW hxP'⟩, hxP'⟩
          · rintro (rfl | ⟨⟨hxB, _⟩, hxP'⟩); exact ⟨huB, Or.inl rfl⟩; exact ⟨hxB, Or.inr hxP'⟩
        · simp only [huB, ↓reduceIte, Finset.mem_inter, Finset.mem_insert, ← hBW]
          constructor
          · rintro ⟨hxB, rfl | hxP'⟩; exact False.elim (huB hxB); exact ⟨⟨hxB, hP'subW hxP'⟩, hxP'⟩
          · rintro ⟨⟨hxB, _⟩, hxP'⟩; exact ⟨hxB, Or.inr hxP'⟩
      rw [hinter_eq] at h1
      by_cases huB : u ∈ B
      · simp only [huB, ↓reduceIte] at h1 ⊢
        rw [Finset.card_insert_of_notMem (fun h => hu_nP' (Finset.mem_inter.mp h).2)] at h1
        omega
      · simp only [huB, ↓reduceIte] at h1 ⊢
        exact h1
    refine ⟨fun P' hP' => by rw [hcard_eq P' hP']; split_ifs <;> omega,
      fun P₁ hP₁ P₂ hP₂ => by rw [hcard_eq P₁ hP₁, hcard_eq P₂ hP₂],
      fun P' hP' hne => ?_⟩
    have hu_nB : u ∉ B := by
      intro huB
      have h0 := hcard_eq P' hP'; rw [if_pos huB] at h0
      have := Finset.one_le_card.mpr hne; omega
    exact hBW ▸ hgood B hBt hu_nB
  -- Step 4: Uniqueness of shortest trace P₀ via injectivity of B0!
  rcases hex_short with ⟨P₀, hP₀tr, hP₀card⟩
  have hP₀short : P₀ ∈ ShortTraces := Finset.mem_filter.mpr ⟨hP₀tr, hP₀card⟩
  have huniq_short : ∀ P' : Finset α, P' ∈ N.privateOrdinaryTraces D C u ∧ P'.card = h → P' = P₀ := by
    rintro P' ⟨hP'tr, hP'card⟩
    have hP'short : P' ∈ ShortTraces := Finset.mem_filter.mpr ⟨hP'tr, hP'card⟩
    have hP'subW : P' ⊆ W := by
      rcases Finset.mem_image.mp hP'tr with ⟨g, _, rfl⟩; rw [hW_eq]; exact Finset.inter_subset_right
    have hP₀subW : P₀ ⊆ W := by
      rcases Finset.mem_image.mp hP₀tr with ⟨g, _, rfl⟩; rw [hW_eq]; exact Finset.inter_subset_right
    have ⟨_, _, _, _, hB_inj_vec, _⟩ := hmat A0 B0 hA0 hA0inj hB0 hB0inj hAB0
    have hind_eq := hB_inj_vec (fun x => if x ∈ P' then (1 : ℝ) else 0)
      (fun x => if x ∈ P₀ then (1 : ℝ) else 0)
      (fun x hx => if_neg (fun h => hx (hP'subW h)))
      (fun x hx => if_neg (fun h => hx (hP₀subW h)))
      (fun i => by
        have h1 : ∑ x ∈ B0 i, (if x ∈ P' then (1 : ℝ) else 0) = ((B0 i ∩ P').card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
        have h2 : ∑ x ∈ B0 i, (if x ∈ P₀ then (1 : ℝ) else 0) = ((B0 i ∩ P₀).card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
        rw [h1, h2, (hB0_trace_props i).2.1 P' hP'short P₀ hP₀short])
    ext x
    by_cases hxW : x ∈ W
    · have hpt := hind_eq x hxW
      by_cases h1 : x ∈ P' <;> by_cases h2 : x ∈ P₀ <;> simp [h1, h2] at hpt ⊢
    · exact ⟨fun h => False.elim (hxW (hP'subW h)), fun h => False.elim (hxW (hP₀subW h))⟩
  -- Assemble all conclusions cleanly!
  have hB0_surj : Finset.univ.image B0 = M.minSizeCovers := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro S hS; rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩; exact hB0 i
    · rw [Finset.card_image_of_injective _ hB0inj, Finset.card_fin, hMleh.2.2.2.2.2.1]
  refine ⟨hq_eq, hd_eq, ⟨P₀, ⟨hP₀tr, hP₀card⟩, huniq_short⟩, ?_⟩
  intro P hPtr hPcard
  have hPshort : P ∈ ShortTraces := Finset.mem_filter.mpr ⟨hPtr, hPcard⟩
  have hPsubW : P ⊆ W := by
    rcases Finset.mem_image.mp hPtr with ⟨g, _, rfl⟩; rw [hW_eq]; exact Finset.inter_subset_right
  have hB_le1 : ∀ B ∈ M.minSizeCovers, (B ∩ P).card ≤ 1 := by
    intro B hB; rw [← hB0_surj] at hB; rcases Finset.mem_image.mp hB with ⟨i, _, rfl⟩
    exact (hB0_trace_props i).1 P hPshort
  have hB_good : ∀ B ∈ M.minSizeCovers, (B ∩ P).Nonempty → N.IsGoodCoverAt D C u B := by
    intro B hB hne; rw [← hB0_surj] at hB; rcases Finset.mem_image.mp hB with ⟨i, _, rfl⟩
    exact (hB0_trace_props i).2.2 P hPshort hne
  have hmat_id : ∀ (A B : Fin m → Finset α),
      (∀ i, A i ∈ M.minEdges) → Function.Injective A →
      (∀ j, B j ∈ M.minSizeCovers) → Function.Injective B →
      (∀ i j, (A i ∩ B j).card = 1 + if i = j then d else 0) →
      let Iu := Finset.univ.filter (fun i : Fin m => Disjoint (B i) P)
      (∀ i : Fin m, (B i ∩ P).card = if i ∈ Iu then 0 else 1) ∧
      (∀ x ∈ M.ground,
        ((Iu.filter (fun i => x ∈ A i)).card : ℤ) =
          ((r + 1 - h : ℕ) : ℤ) - if x ∈ P then (d : ℤ) else 0) := by
    intro A B hA hAinj hB hBinj hAB
    dsimp only
    let Iu := Finset.univ.filter (fun i : Fin m => Disjoint (B i) P)
    have hBiP : ∀ i : Fin m, (B i ∩ P).card = if i ∈ Iu then 0 else 1 := by
      intro i
      have hle := hB_le1 (B i) (hB i)
      by_cases hdisj : Disjoint (B i) P
      · simp [Iu, hdisj, Finset.disjoint_iff_inter_eq_empty.mp hdisj]
      · have hne : (B i ∩ P).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hdisj
        have hge := Finset.one_le_card.mpr hne
        simp only [Iu, Finset.mem_filter, Finset.mem_univ, true_and, hdisj, ↓reduceIte]; omega
    refine ⟨hBiP, ?_⟩
    have ⟨hAcol, _, hAtBu, _, _, _⟩ := hmat A B hA hAinj hB hBinj hAB
    intro x hx
    have h1 := hAtBu (fun y => if y ∈ P then (1 : ℝ) else 0)
      (fun y hy => if_neg (fun h => hy (hPsubW h))) x hx
    have hsumP : ∑ y ∈ M.ground, (if y ∈ P then (1 : ℝ) else 0) = (h : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have heq : M.ground.filter (fun y => y ∈ P) = P := by
        ext y; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun hy => ⟨hPsubW hy, hy⟩⟩
      rw [heq, hPcard]
    have hlhs : (∑ i : Fin m, if x ∈ A i then (∑ y ∈ B i, if y ∈ P then (1 : ℝ) else 0) else 0) =
        ((r + 1 : ℕ) : ℝ) - ((Iu.filter (fun i => x ∈ A i)).card : ℝ) := by
      have hterm : ∀ i : Fin m, (∑ y ∈ B i, if y ∈ P then (1 : ℝ) else 0) =
          if i ∈ Iu then (0 : ℝ) else 1 := by
        intro i
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have heq : (B i).filter (fun y => y ∈ P) = B i ∩ P := by ext y; simp [Finset.mem_inter]
        rw [heq, hBiP i]; split_ifs <;> simp
      simp_rw [hterm]
      have hcol : ∑ i : Fin m, (if x ∈ A i then (1 : ℝ) else 0) = ((r + 1 : ℕ) : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hAcol x hx, hq_eq]
      have hiu : ∑ i : Fin m, (if x ∈ A i then (if i ∈ Iu then (1 : ℝ) else 0) else 0) =
          ((Iu.filter (fun i => x ∈ A i)).card : ℝ) := by
        have : ∀ i : Fin m, (if x ∈ A i then (if i ∈ Iu then (1 : ℝ) else 0) else 0) =
            if i ∈ Iu.filter (fun i => x ∈ A i) then (1 : ℝ) else 0 := by
          intro i; by_cases h1 : x ∈ A i <;> by_cases h2 : i ∈ Iu <;> simp [h1, h2]
        simp_rw [this]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1; congr 1; ext i; simp
      have hdiff : ∑ i : Fin m, (if x ∈ A i then (if i ∈ Iu then (0 : ℝ) else 1) else 0) =
          (∑ i : Fin m, if x ∈ A i then (1 : ℝ) else 0) -
          ∑ i : Fin m, (if x ∈ A i then (if i ∈ Iu then (1 : ℝ) else 0) else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      rw [hdiff, hcol, hiu]
    rw [hlhs, hsumP] at h1
    have hreal : ((Iu.filter (fun i => x ∈ A i)).card : ℝ) =
        (((r + 1 - h : ℕ) : ℤ) - if x ∈ P then (d : ℤ) else 0 : ℤ) := by
      have hsub_cast : ((r + 1 - h : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) - (h : ℝ) :=
        Nat.cast_sub (by omega)
      push_cast
      rw [hsub_cast]
      split_ifs at h1 ⊢ <;> linarith
    exact_mod_cast hreal
  have hhd_le : 0 < h → h + d ≤ r + 1 := by
    intro hhpos
    rcases Finset.card_pos.mp (hPcard.symm ▸ hhpos) with ⟨x, hxP⟩
    have hid := (hmat_id A0 B0 hA0 hA0inj hB0 hB0inj hAB0).2 x (hPsubW hxP)
    rw [if_pos hxP] at hid
    have hnn : (0 : ℤ) ≤ (((Finset.univ.filter (fun i : Fin m => Disjoint (B0 i) P)).filter
        (fun i => x ∈ A0 i)).card : ℤ) := Int.natCast_nonneg _
    omega
  have hdisp : ∀ S ∈ N.privateOrdinaryTraces D C u, S.card < h + d → P ⊆ S := by
    intro S hStr hSlt x hxP
    by_contra hxS
    have hSsubW : S ⊆ W := by
      rcases Finset.mem_image.mp hStr with ⟨g, _, rfl⟩; rw [hW_eq]; exact Finset.inter_subset_right
    have ⟨_, _, hAtBu, _, _, _⟩ := hmat A0 B0 hA0 hA0inj hB0 hB0inj hAB0
    let uvec : α → ℝ := fun y => (if y ∈ S then (1 : ℝ) else 0) - (if y ∈ P then 1 else 0)
    have hu_out : ∀ y, y ∉ W → uvec y = 0 := fun y hy => by
      have h1 : y ∉ S := fun h => hy (hSsubW h)
      have h2 : y ∉ P := fun h => hy (hPsubW h)
      simp only [uvec, h1, h2, ↓reduceIte, sub_self]
    have h1 := hAtBu uvec hu_out x (hPsubW hxP)
    -- Every i has ∑ y ∈ B0 i, uvec y = |B0 i ∩ S| - |B0 i ∩ P| ≥ 0!
    have hlhs_nn : 0 ≤ ∑ i : Fin m, if x ∈ A0 i then (∑ y ∈ B0 i, uvec y) else 0 := by
      refine Finset.sum_nonneg fun i _ => ?_
      split_ifs
      · have hBS : ∑ y ∈ B0 i, uvec y = ((B0 i ∩ S).card : ℝ) - ((B0 i ∩ P).card : ℝ) := by
          simp only [uvec, Finset.sum_sub_distrib]
          have hA : ∑ y ∈ B0 i, (if y ∈ S then (1 : ℝ) else 0) = ((B0 i ∩ S).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
          have hB : ∑ y ∈ B0 i, (if y ∈ P then (1 : ℝ) else 0) = ((B0 i ∩ P).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
          rw [hA, hB]
        rw [hBS]
        by_cases hne : (B0 i ∩ P).Nonempty
        · have hgood := hB_good (B0 i) (hB0 i) hne S hStr
          have hge1 : 1 ≤ (B0 i ∩ S).card := Finset.one_le_card.mpr hgood
          have hle1 : (B0 i ∩ P).card ≤ 1 := hB_le1 (B0 i) (hB0 i)
          have hnat : (B0 i ∩ P).card ≤ (B0 i ∩ S).card := by omega
          have hreal : ((B0 i ∩ P).card : ℝ) ≤ ((B0 i ∩ S).card : ℝ) := by exact_mod_cast hnat
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
      · exact le_refl 0
    have hsum_u : ∑ y ∈ W, uvec y = (S.card : ℝ) - (h : ℝ) := by
      simp only [uvec, Finset.sum_sub_distrib]
      have hA : ∑ y ∈ W, (if y ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have heq : W.filter (fun y => y ∈ S) = S := by
          ext y; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun hy => ⟨hSsubW hy, hy⟩⟩
        rw [heq]
      have hB : ∑ y ∈ W, (if y ∈ P then (1 : ℝ) else 0) = (h : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have heq : W.filter (fun y => y ∈ P) = P := by
          ext y; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun hy => ⟨hPsubW hy, hy⟩⟩
        rw [heq, hPcard]
      rw [hA, hB]
    have hux : uvec x = -1 := by simp [uvec, hxS, hxP]
    rw [hsum_u, hux] at h1
    have hlt_r : (S.card : ℝ) < (h : ℝ) + (d : ℝ) := by exact_mod_cast hSlt
    linarith
  refine ⟨hB_le1, hB_good, hmat_id, hhd_le, hdisp, ?_, ?_⟩
  · intro hCd e he
    rcases Finset.mem_filter.mp he with ⟨hemin, heD⟩
    have heE := (Finset.mem_filter.mp hemin).1
    have he_card : e.card = r := by rw [← hmin]; exact (Finset.mem_filter.mp hemin).2
    have hu_in_e : u ∈ e := (Finset.mem_inter.mp (heD.symm ▸ Finset.mem_singleton_self u)).1
    have hStr : e ∩ (N.ground \ (D ∪ C)) ∈ N.privateOrdinaryTraces D C u :=
      Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heE, heD⟩, rfl⟩
    have hsub_er : e ∩ (N.ground \ (D ∪ C)) ⊆ e.erase u := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).2
        (h ▸ Finset.mem_union_left C huD), (Finset.mem_inter.mp hx).1⟩
    have hScard_le : (e ∩ (N.ground \ (D ∪ C))).card ≤ r - 1 := by
      have := Finset.card_le_card hsub_er; rw [Finset.card_erase_of_mem hu_in_e, he_card] at this; exact this
    have hge_C := htr_ge_C P hPtr
    have hPsub := hdisp (e ∩ (N.ground \ (D ∪ C))) hStr (by omega)
    exact Finset.Subset.trans hPsub Finset.inter_subset_left
  · intro hCle
    have hge_C := htr_ge_C P hPtr
    have hhpos : 0 < h := by omega
    have hhd := hhd_le hhpos
    have hd_s : d = s - 1 := hd_eq
    omega

/-! ### Theorem 5.2 (`thm:sharp-pure`) -/

set_option maxHeartbeats 2400000 in
/-- Theorem 5.2 (`thm:sharp-pure`): All-`r ≥ 3` sharp-order pure-deletion exclusions
(`s ≤ 3`, `|D| ≥ 3`, and at `s = 3`: containment, `|S| ≠ 2`, `|D|(r - 1) ≥ 3r + 1`,
and `|D| ≥ 7` at `r = 3`). -/
theorem theorem_5_2_proved (hL22 : Lemma22Poly α) (hL24 : Lemma24BasicMM α)
    (r : ℕ) (hr : 3 ≤ r) (N : Clutter α)
    (hmm : N.IsMinorMinimalNonRIdeal r) (hmin : N.minEdgeSize = r)
    (D : Finset α) (hDmin : N.minEdgesClutter.IsMinCover D) (hD2 : 2 ≤ D.card)
    (hMleh : (N.delete D).HasLehmanCore)
    (hMq : r + 1 ≤ (N.delete D).minEdgeSize)
    (hsharp : (N.delete D).ground.card = r * (N.delete D).tau + 1) :
    let M := N.delete D
    let s := M.tau
    let W := M.ground
    s ≤ 3 ∧
    3 ≤ D.card ∧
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
      (r = 3 → 7 ≤ D.card)) := by
  classical
  dsimp only
  set M := N.delete D
  set W := M.ground
  set m := W.card
  set s := M.tau
  have hDsub : D ⊆ N.ground := hDmin.1.1
  have hMeq : N.minor D ∅ = M := Clutter.minor_empty_right N D
  have hMleh' : (N.minor D ∅).HasLehmanCore := hMeq.symm ▸ hMleh
  have hMq' : r + 1 ≤ (N.minor D ∅).minEdgeSize := hMeq.symm ▸ hMq
  have hsharp' : (N.minor D ∅).ground.card = r * (N.minor D ∅).tau + 1 := hMeq.symm ▸ hsharp
  have hW_eq : W = N.ground \ D := rfl
  -- Every u ∈ D is active (since D is an inclusion-minimal cover of N_r)!
  have hactive : ∀ u ∈ D, N.IsActiveRoot D u := by
    intro u huD
    refine ⟨huD, ?_⟩
    by_contra hnone
    rw [Finset.not_nonempty_iff_eq_empty] at hnone
    have hcov_er : N.minEdgesClutter.IsCover (D.erase u) := by
      refine ⟨Finset.Subset.trans (Finset.erase_subset u D) hDsub, ?_⟩
      intro e he
      rcases hDmin.1.2 e he with ⟨x, hx⟩
      rw [Finset.mem_inter] at hx
      by_cases hxu : x = u
      · -- Check if e hits D.erase u; if not, e ∈ privateMinEdges D u, contradiction!
        by_contra hdisj
        rw [Finset.not_nonempty_iff_eq_empty] at hdisj
        have heD : e ∩ D = {u} := by
          ext y; simp only [Finset.mem_inter, Finset.mem_singleton]
          constructor
          · rintro ⟨hye, hyD⟩
            by_contra hyu
            have : y ∈ D.erase u ∩ e := Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hyu, hyD⟩, hye⟩
            rw [hdisj] at this; exact Finset.notMem_empty y this
          · rintro rfl; exact ⟨hxu ▸ hx.2, huD⟩
        have hmem : e ∈ N.privateMinEdges D u := Finset.mem_filter.mpr ⟨he, heD⟩
        rw [hnone] at hmem; exact Finset.notMem_empty e hmem
      · exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hxu, hx.1⟩, hx.2⟩⟩
    have heq := hDmin.2 (D.erase u) (Finset.mem_powerset.mpr hcov_er.1) hcov_er (Finset.erase_subset u D)
    have : u ∈ D.erase u := heq.symm ▸ huD
    exact Finset.notMem_erase u D this
  -- Every u ∈ D has h_u = r - 1 and a UNIQUE private minimum residual Pu of size r - 1!
  have hres_u : ∀ u ∈ D,
      N.minPrivateTraceSize D ∅ u = r - 1 ∧
      (∃! Pu : Finset α, Pu ∈ N.privateOrdinaryTraces D ∅ u ∧ Pu.card = r - 1) ∧
      ∀ Pu : Finset α, Pu ∈ N.privateOrdinaryTraces D ∅ u → Pu.card = r - 1 →
        (∀ e ∈ N.privateMinEdges D u, e ∩ W = Pu) := by
    intro u huD
    have h51 := lemma_5_1_proved hL22 r hr N hmm hmin D ∅ hDsub (Finset.empty_subset _)
      (Finset.disjoint_empty_right _) hD2 hMleh' hMq' hsharp' u (hactive u huD)
    rcases h51 with ⟨_, hd_eq, huniq, hprops⟩
    -- Since C = ∅, every u-private trace e ∩ W has card ≥ r - 1, and every u-private r-edge has card = r - 1!
    have hge : ∀ S ∈ N.privateOrdinaryTraces D ∅ u, r - 1 ≤ S.card := by
      intro S hS; rcases Finset.mem_image.mp hS with ⟨e, he, rfl⟩
      rcases Finset.mem_filter.mp he with ⟨heE, heD⟩
      have he_ge : r ≤ e.card := hmin ▸ Clutter.minEdgeSize_le_card heE
      have hsub : e ⊆ insert u (e ∩ (N.ground \ (D ∪ ∅))) := by
        intro x hxe
        by_cases hxD : x ∈ D
        · have : x ∈ e ∩ D := Finset.mem_inter.mpr ⟨hxe, hxD⟩
          rw [heD] at this; exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp this))
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr
            ⟨hxe, Finset.mem_sdiff.mpr ⟨N.subset_ground e heE hxe, by simp [hxD]⟩⟩)
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_insert_le u (e ∩ (N.ground \ (D ∪ ∅)))
      omega
    have hhu : N.minPrivateTraceSize D ∅ u = r - 1 := by
      rcases (hactive u huD).2 with ⟨e0, he0⟩
      rcases Finset.mem_filter.mp he0 with ⟨he0min, he0D⟩
      have he0E := (Finset.mem_filter.mp he0min).1
      have he0c : e0.card = r := by rw [← hmin]; exact (Finset.mem_filter.mp he0min).2
      have hu_in : u ∈ e0 := (Finset.mem_inter.mp (he0D.symm ▸ Finset.mem_singleton_self u)).1
      have htr : e0 ∩ (N.ground \ (D ∪ ∅)) ∈ N.privateOrdinaryTraces D ∅ u :=
        Finset.mem_image.mpr ⟨e0, Finset.mem_filter.mpr ⟨he0E, he0D⟩, rfl⟩
      have hle_rm1 : (e0 ∩ (N.ground \ (D ∪ ∅))).card ≤ r - 1 := by
        have hsub : e0 ∩ (N.ground \ (D ∪ ∅)) ⊆ e0.erase u := fun x hx =>
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).2
            (by simp [h, huD]), (Finset.mem_inter.mp hx).1⟩
        have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hu_in, he0c] at this; exact this
      have hTne : (N.privateOrdinaryTraces D ∅ u).Nonempty := ⟨_, htr⟩
      have hle_min : N.minPrivateTraceSize D ∅ u ≤ (e0 ∩ (N.ground \ (D ∪ ∅))).card := by
        simp only [Clutter.minPrivateTraceSize, hTne, ↓reduceDIte]
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem Finset.card htr)
      have hge_min : r - 1 ≤ N.minPrivateTraceSize D ∅ u := by
        simp only [Clutter.minPrivateTraceSize, hTne, ↓reduceDIte]
        have hm := Finset.min'_mem _ (hTne.image Finset.card)
        rcases Finset.mem_image.mp hm with ⟨S, hS, hSc⟩
        rw [← hSc]; exact hge S hS
      omega
    rw [hhu] at huniq
    refine ⟨hhu, huniq, fun Pu hPutr hPucard e he => ?_⟩
    rcases Finset.mem_filter.mp he with ⟨hemin, heD⟩
    have heE := (Finset.mem_filter.mp hemin).1
    have hec : e.card = r := by rw [← hmin]; exact (Finset.mem_filter.mp hemin).2
    have hu_in : u ∈ e := (Finset.mem_inter.mp (heD.symm ▸ Finset.mem_singleton_self u)).1
    have htr : e ∩ W ∈ N.privateOrdinaryTraces D ∅ u := by
      have : e ∩ W = e ∩ (N.ground \ (D ∪ ∅)) := by simp [hW_eq]
      rw [this]; exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heE, heD⟩, rfl⟩
    have hcard_ew : (e ∩ W).card = r - 1 := by
      have hle : (e ∩ W).card ≤ r - 1 := by
        have hsub : e ∩ W ⊆ e.erase u := fun x hx =>
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).2 (h ▸ huD),
            (Finset.mem_inter.mp hx).1⟩
        have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hu_in, hec] at this; exact this
      have hge' := hge (e ∩ W) htr
      omega
    rcases huniq with ⟨Pstar, hPstar, hPuniq⟩
    rw [hPuniq (e ∩ W) ⟨htr, hcard_ew⟩, hPuniq Pu ⟨hPutr, hPucard⟩]
  -- (1) s ≤ 3 immediately from Lemma 5.1(3) at C = ∅!
  have hs_le3 : s ≤ 3 := by
    rcases Finset.card_pos.mp (by omega : 0 < D.card) with ⟨u, huD⟩
    have h51 := lemma_5_1_proved hL22 r hr N hmm hmin D ∅ hDsub (Finset.empty_subset _)
      (Finset.disjoint_empty_right _) hD2 hMleh' hMq' hsharp' u (hactive u huD)
    rcases h51 with ⟨_, _, ⟨P, hP, _⟩, hprops⟩
    have hle := (hprops P hP.1 hP.2).2.2.2.2.2.2 (by simp)
    simpa [hMeq] using hle
  -- Extract optimal witness properties (Lemma 2.4): every v ∈ N.ground lies in an r-edge, and no twins!
  rcases exists_optimal_mm_witness hL22 hL24 hr hmm hmin with ⟨_, _, _, _, hcovmin, _, hnotwins, _⟩
  -- Extract matched A, B on M
  obtain ⟨hMne, _, hs2, _, _, hBmin_card, A, B, hA, hAinj, hB, hBinj, hAB⟩ := id hMleh
  have ⟨hq_eq, hd_eq, hBsubA_all⟩ := sharp_order_identities hMleh hMq hsharp
  have hBsubA : ∀ i : Fin m, B i ⊆ A i := hBsubA_all A B hA hAinj hB hBinj hAB
  have ⟨hd1, _, _, hmat⟩ := lehman_core_bounds hMleh
  -- (2) |D| ≥ 3 (rule out |D| = 2)
  have hD_ge3 : 3 ≤ D.card := by
    by_contra hlt3
    have hD_eq2 : D.card = 2 := by omega
    rcases Finset.card_eq_two.mp hD_eq2 with ⟨a, b, hab, hDeq⟩
    have haD : a ∈ D := by rw [hDeq]; simp
    have hbD : b ∈ D := by rw [hDeq]; simp
    rcases (hres_u a haD).2.1 with ⟨P, ⟨hPtr, hPcard⟩, hPuniq⟩
    rcases (hres_u b hbD).2.1 with ⟨Q, ⟨hQtr, hQcard⟩, hQuniq⟩
    have hP_res : ∀ e ∈ N.privateMinEdges D a, e ∩ W = P := (hres_u a haD).2.2 P hPtr hPcard
    have hQ_res : ∀ e ∈ N.privateMinEdges D b, e ∩ W = Q := (hres_u b hbD).2.2 Q hQtr hQcard
    have hPsubW : P ⊆ W := by rcases Finset.mem_image.mp hPtr with ⟨g, _, rfl⟩; simp [hW_eq]
    have hQsubW : Q ⊆ W := by rcases Finset.mem_image.mp hQtr with ⟨g, _, rfl⟩; simp [hW_eq]
    -- Private minimum r-edge at a is insert a P, at b is insert b Q!
    have haP_edge : insert a P ∈ N.minEdges := by
      rcases (hactive a haD).2 with ⟨e, he⟩
      have he_eq : e = insert a P := by
        have heW := hP_res e he
        rcases Finset.mem_filter.mp he with ⟨hemin, heD⟩
        ext x; simp only [Finset.mem_insert]
        constructor
        · intro hxe
          by_cases hxD : x ∈ D
          · left; exact Finset.mem_singleton.mp (heD ▸ Finset.mem_inter.mpr ⟨hxe, hxD⟩)
          · right; rw [← heW]; exact Finset.mem_inter.mpr ⟨hxe, Finset.mem_sdiff.mpr ⟨N.subset_ground _ (Finset.mem_filter.mp hemin).1 hxe, hxD⟩⟩
        · rintro (hxa | hxP)
          · rw [hxa]; exact (Finset.mem_inter.mp (heD.symm ▸ Finset.mem_singleton_self a)).1
          · rw [← heW] at hxP; exact (Finset.mem_inter.mp hxP).1
      exact he_eq ▸ (Finset.mem_filter.mp he).1
    have hbQ_edge : insert b Q ∈ N.minEdges := by
      rcases (hactive b hbD).2 with ⟨e, he⟩
      have he_eq : e = insert b Q := by
        have heW := hQ_res e he
        rcases Finset.mem_filter.mp he with ⟨hemin, heD⟩
        ext x; simp only [Finset.mem_insert]
        constructor
        · intro hxe
          by_cases hxD : x ∈ D
          · left; exact Finset.mem_singleton.mp (heD ▸ Finset.mem_inter.mpr ⟨hxe, hxD⟩)
          · right; rw [← heW]; exact Finset.mem_inter.mpr ⟨hxe, Finset.mem_sdiff.mpr ⟨N.subset_ground _ (Finset.mem_filter.mp hemin).1 hxe, hxD⟩⟩
        · rintro (hxb | hxQ)
          · rw [hxb]; exact (Finset.mem_inter.mp (heD.symm ▸ Finset.mem_singleton_self b)).1
          · rw [← heW] at hxQ; exact (Finset.mem_inter.mp hxQ).1
      exact he_eq ▸ (Finset.mem_filter.mp he).1
    -- For each x ∈ W, let J(x) := joint min r-edges containing x; put L := W \ (P ∩ Q)
    let J : α → Finset (Finset α) := fun x => N.minEdges.filter (fun e => a ∈ e ∧ b ∈ e ∧ x ∈ e)
    let L := W \ (P ∩ Q)
    -- Every min r-edge e ∈ N.minEdges is either insert a P, insert b Q, or joint (contains both a and b)!
    have hmin_class : ∀ e ∈ N.minEdges, e = insert a P ∨ e = insert b Q ∨ (a ∈ e ∧ b ∈ e) := by
      intro e he
      rcases hDmin.1.2 e he with ⟨x, hx⟩
      rw [Finset.mem_inter, hDeq] at hx
      by_cases hae : a ∈ e <;> by_cases hbe : b ∈ e
      · exact Or.inr (Or.inr ⟨hae, hbe⟩)
      · left
        have heD : e ∩ D = {a} := by
          ext y; rw [hDeq]; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hye, hy⟩ => by rcases hy with rfl | rfl; rfl; exact False.elim (hbe hye),
            fun h => ⟨h ▸ hae, Or.inl h⟩⟩
        have heW := hP_res e (Finset.mem_filter.mpr ⟨he, heD⟩)
        ext y; simp only [Finset.mem_insert]
        constructor
        · intro hye
          by_cases hyD : y ∈ D
          · left; exact Finset.mem_singleton.mp (heD ▸ Finset.mem_inter.mpr ⟨hye, hyD⟩)
          · right; rw [← heW]; exact Finset.mem_inter.mpr ⟨hye, Finset.mem_sdiff.mpr ⟨N.subset_ground _ (Finset.mem_filter.mp he).1 hye, hyD⟩⟩
        · rintro (rfl | hyP)
          · exact hae
          · rw [← heW] at hyP; exact (Finset.mem_inter.mp hyP).1
      · right; left
        have heD : e ∩ D = {b} := by
          ext y; rw [hDeq]; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hye, hy⟩ => by rcases hy with rfl | rfl; exact False.elim (hae hye); rfl,
            fun h => ⟨h ▸ hbe, Or.inr h⟩⟩
        have heW := hQ_res e (Finset.mem_filter.mpr ⟨he, heD⟩)
        ext y; simp only [Finset.mem_insert]
        constructor
        · intro hye
          by_cases hyD : y ∈ D
          · left; exact Finset.mem_singleton.mp (heD ▸ Finset.mem_inter.mpr ⟨hye, hyD⟩)
          · right; rw [← heW]; exact Finset.mem_inter.mpr ⟨hye, Finset.mem_sdiff.mpr ⟨N.subset_ground _ (Finset.mem_filter.mp he).1 hye, hyD⟩⟩
        · rintro (rfl | hyQ)
          · exact hbe
          · rw [← heW] at hyQ; exact (Finset.mem_inter.mp hyQ).1
      · exfalso; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx.1 with rfl | rfl; exact hae hx.2; exact hbe hx.2
    -- No-twins inside each of the 3 types of L: P \ Q, Q \ P, W \ (P ∪ Q)!
    have hnotwin_type : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → (x ∈ P ↔ y ∈ P) → (x ∈ Q ↔ y ∈ Q) → J x ≠ J y := by
      intro x hxL y hyL hxy hPiff hQiff hJeq
      apply hnotwins x (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxL).1).1
        y (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hyL).1).1 hxy
      ext e; simp only [Clutter.minEdgeStar, Finset.mem_filter]
      have hxa : x ≠ a := fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxL).1).2 (h ▸ haD)
      have hxb : x ≠ b := fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxL).1).2 (h ▸ hbD)
      have hya : y ≠ a := fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hyL).1).2 (h ▸ haD)
      have hyb : y ≠ b := fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hyL).1).2 (h ▸ hbD)
      constructor
      · rintro ⟨he, hxe⟩; refine ⟨he, ?_⟩
        rcases hmin_class e he with rfl | rfl | ⟨hae, hbe⟩
        · simp [hxa, hya] at hxe ⊢; exact hPiff.mp hxe
        · simp [hxb, hyb] at hxe ⊢; exact hQiff.mp hxe
        · have : e ∈ J x := Finset.mem_filter.mpr ⟨he, hae, hbe, hxe⟩
          rw [hJeq] at this; exact (Finset.mem_filter.mp this).2.2.2
      · rintro ⟨he, hye⟩; refine ⟨he, ?_⟩
        rcases hmin_class e he with rfl | rfl | ⟨hae, hbe⟩
        · simp [hxa, hya] at hye ⊢; exact hPiff.mpr hye
        · simp [hxb, hyb] at hye ⊢; exact hQiff.mpr hye
        · have : e ∈ J y := Finset.mem_filter.mpr ⟨he, hae, hbe, hye⟩
          rw [← hJeq] at this; exact (Finset.mem_filter.mp this).2.2.2
    -- Every x ∈ W \ (P ∪ Q) has J x nonempty!
    have hJne_out : ∀ x ∈ W \ (P ∪ Q), (J x).Nonempty := by
      intro x hx
      have hxW := (Finset.mem_sdiff.mp hx).1
      have hxG := (Finset.mem_sdiff.mp hxW).1
      rcases hcovmin x hxG with ⟨e, hemin, hxe⟩
      rcases hmin_class e hemin with rfl | rfl | ⟨hae, hbe⟩
      · exfalso; rcases Finset.mem_insert.mp hxe with rfl | hxP
        · exact (Finset.mem_sdiff.mp hxW).2 haD
        · exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ hxP)
      · exfalso; rcases Finset.mem_insert.mp hxe with rfl | hxQ
        · exact (Finset.mem_sdiff.mp hxW).2 hbD
        · exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _ hxQ)
      · exact ⟨e, Finset.mem_filter.mpr ⟨hemin, hae, hbe, hxe⟩⟩
    -- W \ (P ∪ Q) is nonempty (since |W| ≥ 2r + 1 > 2r - 2 ≥ |P ∪ Q|)
    have hout_ne : (W \ (P ∪ Q)).Nonempty := Finset.card_pos.mp (by
      have h1 := Finset.le_card_sdiff (P ∪ Q) W
      have h2 := Finset.card_union_le P Q
      have hm_ge : 2 * r + 1 ≤ m := by nlinarith
      omega)
    have hL_ne : L.Nonempty := hout_ne.mono fun x hx =>
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, fun h =>
        (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ (Finset.mem_inter.mp h).1)⟩
    -- Deletion helper: for any k ∈ L minimizing |J k| on L, and any root u₀ ∈ {a, b} whose private residual R₀ avoids k,
    -- deleting k produces a cover of M inside K \ R₀ where K := L.filter (J · = J k)!
    rcases Finset.exists_min_image L (fun x => (J x).card) hL_ne with ⟨k₀, hk₀L, hk₀Min⟩
    let K := L.filter (fun x => J x = J k₀)
    have hdel_cover : ∀ (k : α) (hkL : k ∈ L), (∀ x ∈ L, (J k).card ≤ (J x).card) →
        ∀ (u₀ : α) (R₀ : Finset α),
          ((u₀ = a ∧ R₀ = P) ∨ (u₀ = b ∧ R₀ = Q)) → k ∉ R₀ →
          ∃ S : Finset α, S ⊆ L.filter (fun x => J x = J k) \ R₀ ∧ k ∈ S ∧ M.IsCover S := by
      intro k hkL hkMin u₀ R₀ huR hk_nR₀
      have hkW := (Finset.mem_sdiff.mp hkL).1
      have hkG := (Finset.mem_sdiff.mp hkW).1
      have hNk_ideal : (N.delete {k}).IsRIdeal r := by
        have h := hmm.2 {k} ∅ (Finset.singleton_subset_iff.mpr hkG) (Finset.empty_subset _)
          (Finset.disjoint_empty_right _) (by simp)
        rwa [Clutter.minor_empty_right] at h
      have huR_edge : insert u₀ R₀ ∈ (N.delete {k}).edges := by
        have hmin_e : insert u₀ R₀ ∈ N.minEdges := by
          rcases huR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact haP_edge; exact hbQ_edge
        refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmin_e).1, ?_⟩
        rw [Finset.disjoint_singleton_right]
        have hku₀ : k ≠ u₀ := fun h => (Finset.mem_sdiff.mp hkW).2 (by
          rcases huR with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [h, haD, hbD])
        simp [Finset.mem_insert, hku₀, hk_nR₀]
      have hNk_ne : (N.delete {k}).edges.Nonempty := ⟨insert u₀ R₀, huR_edge⟩
      have hNk_nempty : ∅ ∉ (N.delete {k}).edges := fun hem => by
        have := hmin ▸ Clutter.minEdgeSize_le_card (Finset.mem_filter.mp hem).1; simp at this; omega
      have hone : (N.delete {k}).IsRCover r (fun _ => 1) :=
        Clutter.isRCover_const_one fun e he => hmin ▸ Clutter.minEdgeSize_le_card (Finset.mem_filter.mp he).1
      rcases (hL22 (N.delete {k}) hNk_ne hNk_nempty r (by omega)).1.mp hNk_ideal (fun _ => 1) hone with
        ⟨_, t, μ, hμ, hsum1, hdom⟩
      have hdom' : ∀ v ∈ (N.delete {k}).ground, (∑ B ∈ t, if v ∈ B then μ B else 0) ≤ ((1 : ℕ) : ℝ) / (r : ℝ) :=
        fun v hv => by simpa [hv] using hdom v hv
      have huR_tight : ∑ _v ∈ insert u₀ R₀, (1 : ℕ) = r := by
        have hmin_e : insert u₀ R₀ ∈ N.minEdges := by
          rcases huR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact haP_edge; exact hbQ_edge
        have hc : (insert u₀ R₀).card = r := by rw [← hmin]; exact (Finset.mem_filter.mp hmin_e).2
        simpa using hc
      have hsat_u₀ := (Clutter.packing_tight_edge (by omega : 1 ≤ r) hμ hsum1 hdom' huR_edge huR_tight).2
        u₀ (Finset.mem_insert_self _ _)
      have hex_C : ∃ C_d ∈ t, u₀ ∈ C_d := by
        by_contra h; push Not at h
        have h0 : (∑ B ∈ t, if u₀ ∈ B then μ B else 0) = 0 := Finset.sum_eq_zero fun B hB => if_neg (h B hB)
        rw [h0] at hsat_u₀
        have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
        have : (0 : ℝ) < (1 : ℝ) / (r : ℝ) := one_div_pos.mpr hrpos
        linarith
      rcases hex_C with ⟨Cd, hCd, hu₀Cd⟩
      refine ⟨insert k (Cd ∩ W), ?_, Finset.mem_insert_self _ _, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxCW
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hkL, rfl⟩, hk_nR₀⟩
        · rcases Finset.mem_inter.mp hxCW with ⟨hxCd, hxW⟩
          -- Tightness on insert u₀ R₀ bars R₀ (hence also bars P ∩ Q, so x ∈ L!)
          have hx_nR₀ : x ∉ R₀ := by
            intro hxR₀
            have hcard1 := (Clutter.packing_tight_edge (by omega : 1 ≤ r) hμ hsum1 hdom' huR_edge huR_tight).1 Cd hCd
            have hxu₀ : x ≠ u₀ := fun h => (Finset.mem_sdiff.mp hxW).2 (by
              rcases huR with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [h, haD, hbD])
            have h2 : ({u₀, x} : Finset α) ⊆ Cd ∩ insert u₀ R₀ := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact Finset.mem_inter.mpr ⟨hu₀Cd, Finset.mem_insert_self _ _⟩
              · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_inter.mpr ⟨hxCd, Finset.mem_insert_of_mem hxR₀⟩
            have hle := Finset.card_le_card h2; rw [Finset.card_pair hxu₀.symm, hcard1] at hle; omega
          have hxL : x ∈ L := Finset.mem_sdiff.mpr ⟨hxW, fun hPQ => hx_nR₀ (by
            rcases huR with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact (Finset.mem_inter.mp hPQ).1
            · exact (Finset.mem_inter.mp hPQ).2)⟩
          -- Every joint edge e ∈ J x must contain k (else e survives tightly in N \ {k} and contains {u₀, x} ⊆ Cd!)
          have hJsub : J x ⊆ J k := by
            intro e he
            rcases Finset.mem_filter.mp he with ⟨hemin, hae, hbe, hxe⟩
            refine Finset.mem_filter.mpr ⟨hemin, hae, hbe, ?_⟩
            by_contra hkne
            have he_del : e ∈ (N.delete {k}).edges :=
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hemin).1, Finset.disjoint_singleton_right.mpr hkne⟩
            have he_tight : ∑ _v ∈ e, (1 : ℕ) = r := by
              have : e.card = r := by rw [← hmin]; exact (Finset.mem_filter.mp hemin).2
              simpa using this
            have hcard1 := (Clutter.packing_tight_edge (by omega : 1 ≤ r) hμ hsum1 hdom' he_del he_tight).1 Cd hCd
            have hu₀e : u₀ ∈ e := by rcases huR with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hae; exact hbe
            have hxu₀ : x ≠ u₀ := fun h => (Finset.mem_sdiff.mp hxW).2 (by
              rcases huR with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [h, haD, hbD])
            have h2 : ({u₀, x} : Finset α) ⊆ Cd ∩ e := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact Finset.mem_inter.mpr ⟨hu₀Cd, hu₀e⟩
              · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_inter.mpr ⟨hxCd, hxe⟩
            have hle := Finset.card_le_card h2; rw [Finset.card_pair hxu₀.symm, hcard1] at hle; omega
          have hJeq : J x = J k := Finset.eq_of_subset_of_card_le hJsub (hkMin x hxL)
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hxL, hJeq⟩, hx_nR₀⟩
      · refine ⟨Finset.insert_subset_iff.mpr ⟨hkW, Finset.inter_subset_right⟩, ?_⟩
        intro e heM
        by_cases hke : k ∈ e
        · exact ⟨k, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hke⟩⟩
        · have he_del : e ∈ (N.delete {k}).edges :=
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heM).1, Finset.disjoint_singleton_right.mpr hke⟩
          rcases (hμ Cd hCd).1.1.2 e he_del with ⟨x, hx⟩
          rw [Finset.mem_inter] at hx
          exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hx.1, M.subset_ground e heM hx.2⟩), hx.2⟩⟩
    -- Note: K has at most 1 vertex in P \ Q, at most 1 in Q \ P, and at most 1 in W \ (P ∪ Q)!
    have hK_type_le1 : ∀ (S : Finset α), S ⊆ K →
        (∀ x ∈ S, ∀ y ∈ S, (x ∈ P ↔ y ∈ P) ∧ (x ∈ Q ↔ y ∈ Q)) → S.card ≤ 1 := by
      intro S hSK hsame
      refine Finset.card_le_one.mpr fun x hx y hy => ?_
      by_contra hne
      have hxK := hSK hx; have hyK := hSK hy
      have hJeq : J x = J y := (Finset.mem_filter.mp hxK).2.trans (Finset.mem_filter.mp hyK).2.symm
      exact hnotwin_type x (Finset.mem_filter.mp hxK).1 y (Finset.mem_filter.mp hyK).1 hne
        (hsame x hx y hy).1 (hsame x hx y hy).2 hJeq
    -- Pick root whose residual avoids k₀ (exists since k₀ ∈ L = W \ (P ∩ Q)):
    have hex_j_out : ∃ j ∈ K, j ∉ P ∧ j ∉ Q ∧ s = 2 := by
      have hside : ∀ (u₀ : α) (R₀ R₁ : Finset α),
          ((u₀ = a ∧ R₀ = P ∧ R₁ = Q) ∨ (u₀ = b ∧ R₀ = Q ∧ R₁ = P)) → k₀ ∉ R₀ →
          ∃ j ∈ K, j ∉ P ∧ j ∉ Q ∧ s = 2 := by
        intro u₀ R₀ R₁ hspec hk₀_nR₀
        have huR : (u₀ = a ∧ R₀ = P) ∨ (u₀ = b ∧ R₀ = Q) := by
          rcases hspec with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
        rcases hdel_cover k₀ hk₀L hk₀Min u₀ R₀ huR hk₀_nR₀ with ⟨S, hSsub, _, hScov⟩
        -- S ⊆ K \ R₀ = (K ∩ (R₁ \ R₀)) ∪ (K \ (P ∪ Q)), each of card ≤ 1, so S.card ≤ 2!
        have hS_split : S ⊆ (K.filter (fun x => x ∈ R₁ ∧ x ∉ R₀)) ∪ (K.filter (fun x => x ∉ P ∧ x ∉ Q)) := by
          intro x hxS
          have hxKR := hSsub hxS
          have hxK := (Finset.mem_sdiff.mp hxKR).1
          have hx_nR₀ := (Finset.mem_sdiff.mp hxKR).2
          by_cases hxR₁ : x ∈ R₁
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxK, hxR₁, hx_nR₀⟩)
          · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxK, ?_⟩)
            rcases hspec with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
            · exact ⟨hx_nR₀, hxR₁⟩
            · exact ⟨hxR₁, hx_nR₀⟩
        have hc1 : (K.filter (fun x => x ∈ R₁ ∧ x ∉ R₀)).card ≤ 1 :=
          hK_type_le1 _ (Finset.filter_subset _ _) fun x hx y hy => by
            rcases Finset.mem_filter.mp hx with ⟨_, hx1, hx0⟩
            rcases Finset.mem_filter.mp hy with ⟨_, hy1, hy0⟩
            rcases hspec with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> simp [hx0, hx1, hy0, hy1]
        have hc2 : (K.filter (fun x => x ∉ P ∧ x ∉ Q)).card ≤ 1 :=
          hK_type_le1 _ (Finset.filter_subset _ _) fun x hx y hy => by
            rcases Finset.mem_filter.mp hx with ⟨_, hxP, hxQ⟩
            rcases Finset.mem_filter.mp hy with ⟨_, hyP, hyQ⟩
            simp [hxP, hxQ, hyP, hyQ]
        have hSge : s ≤ S.card := tau_le_card_of_isCover hScov
        have hSle : S.card ≤ (K.filter (fun x => x ∈ R₁ ∧ x ∉ R₀)).card + (K.filter (fun x => x ∉ P ∧ x ∉ Q)).card :=
          le_trans (Finset.card_le_card hS_split) (Finset.card_union_le _ _)
        have hs_eq2 : s = 2 := by omega
        have hc2_pos : 0 < (K.filter (fun x => x ∉ P ∧ x ∉ Q)).card := by omega
        rcases Finset.card_pos.mp hc2_pos with ⟨j, hj⟩
        rcases Finset.mem_filter.mp hj with ⟨hjK, hjP, hjQ⟩
        exact ⟨j, hjK, hjP, hjQ, hs_eq2⟩
      by_cases hk₀P : k₀ ∈ P
      · have hk₀_nQ : k₀ ∉ Q := fun h => (Finset.mem_sdiff.mp hk₀L).2 (Finset.mem_inter.mpr ⟨hk₀P, h⟩)
        exact hside b Q P (Or.inr ⟨rfl, rfl, rfl⟩) hk₀_nQ
      · exact hside a P Q (Or.inl ⟨rfl, rfl, rfl⟩) hk₀P
    rcases hex_j_out with ⟨j, hjK, hjP, hjQ, hs_eq2⟩
    have hjL : j ∈ L := (Finset.mem_filter.mp hjK).1
    have hJj_eq : J j = J k₀ := (Finset.mem_filter.mp hjK).2
    have hjMin : ∀ x ∈ L, (J j).card ≤ (J x).card := fun x hx => by rw [hJj_eq]; exact hk₀Min x hx
    have hKj_eq : L.filter (fun x => J x = J j) = K := by
      ext x; simp [K, hJj_eq]
    -- Apply hdel_cover at j for BOTH a (avoiding P) and b (avoiding Q)!
    rcases hdel_cover j hjL hjMin a P (Or.inl ⟨rfl, rfl⟩) hjP with ⟨Sa, hSa_sub, hjSa, hSa_cov⟩
    rcases hdel_cover j hjL hjMin b Q (Or.inr ⟨rfl, rfl⟩) hjQ with ⟨Sb, hSb_sub, hjSb, hSb_cov⟩
    rw [hKj_eq] at hSa_sub hSb_sub
    -- Both Sa and Sb have card = 2 (= s), so Sa = B i_a = {j, qK} (qK ∈ Q \ P) and Sb = B i_b = {j, pK} (pK ∈ P \ Q)!
    have hcard_S : ∀ (S : Finset α) (R₀ R₁ : Finset α),
        ((R₀ = P ∧ R₁ = Q) ∨ (R₀ = Q ∧ R₁ = P)) → S ⊆ K \ R₀ → j ∈ S → M.IsCover S →
        ∃ qK ∈ K, qK ∈ R₁ ∧ qK ∉ R₀ ∧ S = {j, qK} := by
      intro S R₀ R₁ hspec hSsub hjS hScov
      have hge2 : 2 ≤ S.card := by rw [← hs_eq2]; exact tau_le_card_of_isCover hScov
      have hne_er : (S.erase j).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hjS]; omega)
      rcases hne_er with ⟨qK, hqK⟩
      have hqKj : qK ≠ j := (Finset.mem_erase.mp hqK).1
      have hqKS : qK ∈ S := Finset.mem_of_mem_erase hqK
      have hqKK : qK ∈ K := (Finset.mem_sdiff.mp (hSsub hqKS)).1
      have hqK_nR₀ : qK ∉ R₀ := (Finset.mem_sdiff.mp (hSsub hqKS)).2
      have hqK_R₁ : qK ∈ R₁ := by
        by_contra hqK_nR₁
        have hqK_P : qK ∉ P := by rcases hspec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hqK_nR₀; exact hqK_nR₁
        have hqK_Q : qK ∉ Q := by rcases hspec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hqK_nR₁; exact hqK_nR₀
        have hJeq : J qK = J j := (Finset.mem_filter.mp hqKK).2.trans hJj_eq.symm
        exact hnotwin_type qK (Finset.mem_filter.mp hqKK).1 j hjL hqKj (by simp [hqK_P, hjP]) (by simp [hqK_Q, hjQ]) hJeq
      have hSeq : S = {j, qK} := by
        refine (Finset.eq_of_subset_of_card_le (by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'; exact hjS
          rw [Finset.mem_singleton.mp hx']; exact hqKS) ?_).symm
        -- S.card ≤ 2 since every x ∈ S \ {j} is in K ∩ (R₁ \ R₀) which has card ≤ 1!
        have hsub : S.erase j ⊆ K.filter (fun x => x ∈ R₁ ∧ x ∉ R₀) := by
          intro x hx
          have hxS := Finset.mem_of_mem_erase hx
          have hxj := (Finset.mem_erase.mp hx).1
          have hxK := (Finset.mem_sdiff.mp (hSsub hxS)).1
          have hx_nR₀ := (Finset.mem_sdiff.mp (hSsub hxS)).2
          have hxR₁ : x ∈ R₁ := by
            by_contra hx_nR₁
            have hxP : x ∉ P := by rcases hspec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hx_nR₀; exact hx_nR₁
            have hxQ : x ∉ Q := by rcases hspec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hx_nR₁; exact hx_nR₀
            exact hnotwin_type x (Finset.mem_filter.mp hxK).1 j hjL hxj (by simp [hxP, hjP]) (by simp [hxQ, hjQ])
              ((Finset.mem_filter.mp hxK).2.trans hJj_eq.symm)
          exact Finset.mem_filter.mpr ⟨hxK, hxR₁, hx_nR₀⟩
        have hc1 : (K.filter (fun x => x ∈ R₁ ∧ x ∉ R₀)).card ≤ 1 :=
          hK_type_le1 _ (Finset.filter_subset _ _) fun x hx y hy => by
            rcases Finset.mem_filter.mp hx with ⟨_, hx1, hx0⟩
            rcases Finset.mem_filter.mp hy with ⟨_, hy1, hy0⟩
            rcases hspec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hx0, hx1, hy0, hy1]
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hjS] at hle
        rw [Finset.card_pair hqKj.symm]; omega
      exact ⟨qK, hqKK, hqK_R₁, hqK_nR₀, hSeq⟩
    rcases hcard_S Sa P Q (Or.inl ⟨rfl, rfl⟩) hSa_sub hjSa hSa_cov with ⟨qK, hqKK, hqKQ, hqK_nP, hSa_eq⟩
    rcases hcard_S Sb Q P (Or.inr ⟨rfl, rfl⟩) hSb_sub hjSb hSb_cov with ⟨pK, hpKK, hpKP, hpK_nQ, hSb_eq⟩
    have hB_surj : Finset.univ.image B = M.minSizeCovers := by
      refine Finset.eq_of_subset_of_card_le (fun S hS => by rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩; exact hB i)
        (by rw [Finset.card_image_of_injective _ hBinj, Finset.card_fin, hBmin_card])
    have to_B_idx : ∀ S : Finset α, M.IsCover S → S.card = 2 → ∃ i : Fin m, B i = S := by
      intro S hScov hScard
      have hminS : M.IsMinCover S := ⟨hScov, fun B' _ hB'c hB's =>
        Finset.eq_of_subset_of_card_le hB's (by have := tau_le_card_of_isCover hB'c; omega)⟩
      have hmem : S ∈ M.minSizeCovers :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hScov.1, hminS⟩, by omega⟩
      rw [← hB_surj] at hmem; rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩; exact ⟨i, hi⟩
    have hj_neqK : j ≠ qK := fun h => hjQ (h ▸ hqKQ)
    have hj_nepK : j ≠ pK := fun h => hjP (h ▸ hpKP)
    have hpK_neqK : pK ≠ qK := fun h => hpK_nQ (h ▸ hqKQ)
    rcases to_B_idx Sa hSa_cov (by rw [hSa_eq, Finset.card_pair hj_neqK]) with ⟨i_a, hBia⟩
    rcases to_B_idx Sb hSb_cov (by rw [hSb_eq, Finset.card_pair hj_nepK]) with ⟨i_b, hBib⟩
    have hia_ne_ib : i_a ≠ i_b := fun h => by
      have : Sa = Sb := hBia.symm.trans (h ▸ hBib)
      have : pK ∈ Sa := this.symm ▸ (hSb_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rw [hSa_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h1 | h2; exact hj_nepK h1.symm; exact hpK_neqK h2
    -- Since j ∈ B i_a ⊆ A i_a and |A i_a ∩ B i_b| = 1, we have pK ∉ A i_a!
    have hpK_nAia : pK ∉ A i_a := by
      intro hpK_in
      have hj_in_A : j ∈ A i_a := hBsubA i_a (hBia.symm ▸ hSa_eq.symm ▸ Finset.mem_insert_self _ _)
      have h2 : ({j, pK} : Finset α) ⊆ A i_a ∩ B i_b := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_inter.mpr ⟨hj_in_A, hBib.symm ▸ hSb_eq.symm ▸ Finset.mem_insert_self _ _⟩
        · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_inter.mpr ⟨hpK_in, hBib.symm ▸ hSb_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      have hle := Finset.card_le_card h2
      have h1 : (A i_a ∩ B i_b).card = 1 := by simpa [hia_ne_ib] using hAB i_a i_b
      rw [Finset.card_pair hj_nepK, h1] at hle; omega
    -- Form proper contraction N / {pK} with y(a) = 2, y(b) = 1, y = 1 on W \ {pK}!
    have hpKW : pK ∈ W := hPsubW hpKP
    have hpKG : pK ∈ N.ground := (Finset.mem_sdiff.mp hpKW).1
    have hpK_na : pK ≠ a := fun h => (Finset.mem_sdiff.mp hpKW).2 (h ▸ haD)
    have hpK_nb : pK ≠ b := fun h => (Finset.mem_sdiff.mp hpKW).2 (h ▸ hbD)
    let Np := N.contract {pK}
    have hNp_ideal : Np.IsRIdeal r := by
      have h := hmm.2 ∅ {pK} (Finset.empty_subset _) (Finset.singleton_subset_iff.mpr hpKG)
        (Finset.disjoint_empty_left _) (by simp)
      rwa [Clutter.minor_empty_left] at h
    let y : α → ℕ := fun x => if x = a then 2 else if x ∈ Np.ground then 1 else 0
    have hy_Np : Np.IsRCover r y := by
      intro e he
      rcases (Clutter.mem_minimalize.mp he).1 |> Finset.mem_image.mp with ⟨g, hgE, rfl⟩
      have hsub_gr : g \ {pK} ⊆ Np.ground :=
        Finset.sdiff_subset_sdiff (N.subset_ground g hgE) (Finset.Subset.refl _)
      have hge_card : ∀ x ∈ g \ {pK}, (if x = a then 2 else 1) = y x := fun x hx => by
        by_cases hxa : x = a <;> simp [y, hxa, hsub_gr hx]
      have hsum_eq : ∑ x ∈ g \ {pK}, y x = (g \ {pK}).card + if a ∈ g \ {pK} then 1 else 0 := by
        calc ∑ x ∈ g \ {pK}, y x = ∑ x ∈ g \ {pK}, (1 + if x = a then 1 else 0) :=
              Finset.sum_congr rfl fun x hx => by rw [← hge_card x hx]; split_ifs <;> omega
          _ = (g \ {pK}).card + if a ∈ g \ {pK} then 1 else 0 := by rw [Finset.sum_add_distrib]; simp
      rw [hsum_eq]
      by_cases hpKg : pK ∈ g
      · by_cases hgr : g.card = r
        · have hgmin : g ∈ N.minEdges := Finset.mem_filter.mpr ⟨hgE, by rw [hmin, hgr]⟩
          have hag : a ∈ g := by
            rcases hmin_class g hgmin with rfl | rfl | ⟨hae, _⟩
            · exact Finset.mem_insert_self _ _
            · exfalso; rcases Finset.mem_insert.mp hpKg with h1 | h2
              · exact hpK_nb h1
              · exact hpK_nQ h2
            · exact hae
          have ha_in : a ∈ g \ {pK} := Finset.mem_sdiff.mpr ⟨hag, Finset.notMem_singleton.mpr hpK_na.symm⟩
          have hcard_sd : (g \ {pK}).card = r - 1 := by
            rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hpKg, hgr]
          rw [if_pos ha_in, hcard_sd]; omega
        · have hge := hmin ▸ Clutter.minEdgeSize_le_card hgE
          have hle := Finset.le_card_sdiff {pK} g; simp at hle; omega
      · have hge := hmin ▸ Clutter.minEdgeSize_le_card hgE
        rw [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_right.mpr hpKg)]; omega
    -- Pick any joint edge f₀ ∈ J j (nonempty since j ∈ W \ (P ∪ Q)); f₀ contains K (hence {j, qK, pK})!
    have hj_out : j ∈ W \ (P ∪ Q) := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hjL).1, by simp [hjP, hjQ]⟩
    rcases hJne_out j hj_out with ⟨f₀, hf₀⟩
    rcases Finset.mem_filter.mp hf₀ with ⟨hf₀min, haf₀, hbf₀, hjf₀⟩
    have hpK_in_f₀ : pK ∈ f₀ := by
      have : f₀ ∈ J pK := by rw [(Finset.mem_filter.mp hpKK).2, ← hJj_eq]; exact hf₀
      exact (Finset.mem_filter.mp this).2.2.2
    have hqK_in_f₀ : qK ∈ f₀ := by
      have : f₀ ∈ J qK := by rw [(Finset.mem_filter.mp hqKK).2, ← hJj_eq]; exact hf₀
      exact (Finset.mem_filter.mp this).2.2.2
    -- f₀ \ {pK} has y-sum = (r - 1) + 1 = r, so f₀ \ {pK} ∈ Np.edges and is tight!
    have hf₀_tight : f₀ \ {pK} ∈ Np.edges ∧ ∑ x ∈ f₀ \ {pK}, y x = r := by
      have hsub_gr : f₀ \ {pK} ⊆ Np.ground :=
        Finset.sdiff_subset_sdiff (N.subset_ground _ (Finset.mem_filter.mp hf₀min).1) (Finset.Subset.refl _)
      have ha_in : a ∈ f₀ \ {pK} := Finset.mem_sdiff.mpr ⟨haf₀, Finset.notMem_singleton.mpr hpK_na.symm⟩
      have hcard_sd : (f₀ \ {pK}).card = r - 1 := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hpK_in_f₀,
          (by rw [← hmin]; exact (Finset.mem_filter.mp hf₀min).2 : f₀.card = r)]
      have hsum : ∑ x ∈ f₀ \ {pK}, y x = r := by
        calc ∑ x ∈ f₀ \ {pK}, y x = ∑ x ∈ f₀ \ {pK}, (1 + if x = a then 1 else 0) :=
              Finset.sum_congr rfl fun x hx => by by_cases hxa : x = a <;> simp [y, hxa, hsub_gr hx]
          _ = (f₀ \ {pK}).card + if a ∈ f₀ \ {pK} then 1 else 0 := by rw [Finset.sum_add_distrib]; simp
          _ = r := by rw [hcard_sd, if_pos ha_in]; omega
      rcases Clutter.exists_minimalize_subset (S := N.edges.image (fun f => f \ {pK}))
        (Finset.mem_image.mpr ⟨f₀, (Finset.mem_filter.mp hf₀min).1, rfl⟩) with ⟨e', he'Np, he'sub⟩
      have he'_eq : e' = f₀ \ {pK} := by
        by_contra hne
        rcases Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨he'sub, hne⟩) with ⟨z, hz, hzn⟩
        have hyz : 1 ≤ y z := by by_cases hza : z = a <;> simp [y, hza, hsub_gr hz]
        have hadd := Finset.add_sum_erase (f₀ \ {pK}) y hz
        have hle := Finset.sum_le_sum_of_subset (fun w hw => Finset.mem_erase.mpr ⟨fun (h : w = z) => hzn (h ▸ hw), he'sub hw⟩) (f := y)
        have hge := hy_Np e' he'Np; omega
      exact ⟨he'_eq ▸ he'Np, hsum⟩
    have hNp_ne : Np.edges.Nonempty := ⟨f₀ \ {pK}, hf₀_tight.1⟩
    have hNp_nempty : ∅ ∉ Np.edges := fun hem => by have := hy_Np ∅ hem; simp at this; omega
    rcases (hL22 Np hNp_ne hNp_nempty r (by omega)).1.mp hNp_ideal y hy_Np with ⟨_, t, μ, hμ, hsum1, hdom⟩
    have hdom' : ∀ x ∈ Np.ground, (∑ B ∈ t, if x ∈ B then μ B else 0) ≤ (y x : ℝ) / (r : ℝ) :=
      fun x hx => by simpa [hx] using hdom x hx
    -- Apply sharp_one_hole_law on Np to expose B i_a = {j, qK} with positive weight (since pK ∉ A i_a)!
    have hC_cov_Mp : ∀ C ∈ t, (M.contract {pK}).IsCover (C ∩ W) := fun C hC => by
      have hcov := cover_of_minor_gives_M_contract_cover (N := N) (D := D) (C := ∅) (D' := ∅)
        (Finset.empty_subset D) (Finset.disjoint_empty_right D) (by rw [hMeq]; exact hpKW)
        (by rw [Clutter.minor_empty_left]; exact (hμ C hC).1.1)
        (by rw [hMeq]; intro x hx; have hxG := (Finset.mem_sdiff.mp ((hμ C hC).1.1.1 hx)).1
            by_cases hxD : x ∈ D
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxD, Finset.notMem_empty _⟩)
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxG, hxD⟩))
      rwa [hMeq] at hcov
    have hdom_W : ∀ x ∈ W.erase pK, (r : ℝ) * (∑ C ∈ t, if x ∈ C then μ C else 0) ≤ 1 := by
      intro x hx
      have hxNp : x ∈ Np.ground := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hx)).1,
        Finset.notMem_singleton.mpr (Finset.mem_erase.mp hx).1⟩
      have hxa : x ≠ a := fun h => (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hx)).2 (h ▸ haD)
      have hd := hdom' x hxNp; simp only [y, hxa, hxNp, ↓reduceIte, Nat.cast_one] at hd
      have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have := (le_div_iff₀ hrpos).mp hd; linarith
    have hno_pK : ∀ C ∈ t, pK ∉ C := fun C hC hp =>
      (Finset.mem_sdiff.mp ((hμ C hC).1.1.1 hp)).2 (Finset.mem_singleton_self _)
    have ⟨_, hlam_eq⟩ := sharp_one_hole_law (by omega : 1 ≤ r) hMleh hMq hsharp
      hA hAinj hB hBinj hAB hpKW (fun C hC => (hμ C hC).2) hsum1 hC_cov_Mp hdom_W hno_pK
    have hwt_pos : (0 : ℝ) < (r : ℝ) * (∑ C ∈ t.filter (fun C => C ∩ W = B i_a), μ C) := by
      rw [hlam_eq i_a, if_neg hpK_nAia, sub_zero, show M.tau = s from rfl, hs_eq2]; norm_num
    have hfilt_ne : (t.filter (fun C => C ∩ W = B i_a)).Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty, mul_zero] at hwt_pos; linarith
    rcases hfilt_ne with ⟨C_ia, hCia⟩
    rcases Finset.mem_filter.mp hCia with ⟨hCia_t, hCia_W⟩
    -- Tightness on f₀ \ {pK} gives |(C_ia ∩ (f₀ \ {pK}))| = 1, yet {j, qK} = B i_a ⊆ C_ia ∩ (f₀ \ {pK})!
    have hcard1 := (Clutter.packing_tight_edge (by omega : 1 ≤ r) hμ hsum1 hdom' hf₀_tight.1 hf₀_tight.2).1 C_ia hCia_t
    have hsub2 : ({j, qK} : Finset α) ⊆ C_ia ∩ (f₀ \ {pK}) := by
      intro x hx; rcases Finset.mem_insert.mp hx with hxj | hx'
      · rw [hxj]
        have hjC : j ∈ C_ia := (Finset.mem_inter.mp (hCia_W.symm ▸ hBia.symm ▸ hSa_eq.symm ▸ Finset.mem_insert_self _ _)).1
        exact Finset.mem_inter.mpr ⟨hjC, Finset.mem_sdiff.mpr ⟨hjf₀, Finset.notMem_singleton.mpr hj_nepK⟩⟩
      · rw [Finset.mem_singleton.mp hx']
        have hqC : qK ∈ C_ia := (Finset.mem_inter.mp (hCia_W.symm ▸ hBia.symm ▸ hSa_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
        exact Finset.mem_inter.mpr ⟨hqC, Finset.mem_sdiff.mpr ⟨hqK_in_f₀, Finset.notMem_singleton.mpr hpK_neqK.symm⟩⟩
    have hle := Finset.card_le_card hsub2
    rw [Finset.card_pair hj_neqK, hcard1] at hle; omega
  -- (3) s = 3 containment law, |S| ≠ 2, |D|(r - 1) ≥ 3r + 1, |D| ≠ 3, |D| ≠ 4 (r ∈ {3,4}), |D| ≥ 7 (r = 3)!
  refine ⟨hs_le3, hD_ge3, ?_⟩
  intro hs3
  have hm_eq : m = 3 * r + 1 := by rw [hsharp]; change r * s + 1 = 3 * r + 1; rw [hs3]; ring
  have hd_eq2 : M.minEdgeSize * s - m = 2 := by rw [hd_eq]; omega
  -- Unique residual Pu for each u ∈ D
  have hPu_uniq : ∀ u ∈ D, ∃! Pu : Finset α, Pu.card = r - 1 ∧
      (∀ e ∈ N.privateMinEdges D u, e ∩ W = Pu) ∧ (N.privateMinEdges D u).Nonempty := by
    intro u huD
    rcases (hres_u u huD).2.1 with ⟨Pu, ⟨hPutr, hPucard⟩, _⟩
    refine ⟨Pu, ⟨hPucard, (hres_u u huD).2.2 Pu hPutr hPucard, (hactive u huD).2⟩, ?_⟩
    rintro Pu' ⟨_, hPu'eq, hne⟩
    rcases hne with ⟨e, he⟩
    rw [← hPu'eq e he, (hres_u u huD).2.2 Pu hPutr hPucard e he]
  let Pu : α → Finset α := fun u =>
    if hu : u ∈ D then Classical.choose (hPu_uniq u hu) else ∅
  have hPu_spec : ∀ u ∈ D, (Pu u).card = r - 1 ∧
      (∀ e ∈ N.privateMinEdges D u, e ∩ W = Pu u) ∧
      (N.privateMinEdges D u).Nonempty ∧
      Pu u ∈ N.privateOrdinaryTraces D ∅ u ∧
      Pu u ⊆ W ∧
      insert u (Pu u) ∈ N.minEdges := by
    intro u huD
    have hsp := (Classical.choose_spec (hPu_uniq u huD)).1
    have hPeq : Pu u = Classical.choose (hPu_uniq u huD) := by simp [Pu, huD]
    rw [← hPeq] at hsp
    rcases hsp.2.2 with ⟨e0, he0⟩
    have he0W := hsp.2.1 e0 he0
    have htr : Pu u ∈ N.privateOrdinaryTraces D ∅ u := by
      have : Pu u = e0 ∩ (N.ground \ (D ∪ ∅)) := by rw [← he0W]; simp [hW_eq]
      rw [this]; exact Finset.mem_image.mpr ⟨e0, Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he0).1).1, (Finset.mem_filter.mp he0).2⟩, rfl⟩
    have hsubW : Pu u ⊆ W := he0W ▸ Finset.inter_subset_right
    have hins : insert u (Pu u) ∈ N.minEdges := by
      have he0_eq : e0 = insert u (Pu u) := by
        rcases Finset.mem_filter.mp he0 with ⟨he0min, he0D⟩
        ext x; simp only [Finset.mem_insert]
        constructor
        · intro hxe
          by_cases hxD : x ∈ D
          · left; exact Finset.mem_singleton.mp (he0D ▸ Finset.mem_inter.mpr ⟨hxe, hxD⟩)
          · right; rw [← he0W]; exact Finset.mem_inter.mpr ⟨hxe, Finset.mem_sdiff.mpr ⟨N.subset_ground _ (Finset.mem_filter.mp he0min).1 hxe, hxD⟩⟩
        · rintro (hxu | hxP)
          · rw [hxu]; exact (Finset.mem_inter.mp (he0D.symm ▸ Finset.mem_singleton_self u)).1
          · rw [← he0W] at hxP; exact (Finset.mem_inter.mp hxP).1
      exact he0_eq ▸ (Finset.mem_filter.mp he0).1
    exact ⟨hsp.1, hsp.2.1, hsp.2.2, htr, hsubW, hins⟩
  have hbi_eq_Pu : ∀ u ∈ D, (N.privateMinEdges D u).biUnion (fun e => e ∩ W) = Pu u := by
    intro u huD
    ext x; simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨e, he, hxe⟩; rw [(hPu_spec u huD).2.1 e he] at hxe; exact hxe
    · intro hx; rcases (hPu_spec u huD).2.2.1 with ⟨e, he⟩
      exact ⟨e, he, ((hPu_spec u huD).2.1 e he).symm ▸ hx⟩
  -- For each u ∈ D, bad labels Iu u := {i : Disjoint (B i) (Pu u)} have |(B i ∩ Pu u)| = 0 or 1, and |Iu u| = 4!
  let Iu : α → Finset (Fin m) := fun u => Finset.univ.filter (fun i : Fin m => Disjoint (B i) (Pu u))
  have hIu_props : ∀ u ∈ D,
      (∀ i : Fin m, (B i ∩ Pu u).card = if i ∈ Iu u then 0 else 1) ∧
      (Iu u).card = 4 := by
    intro u huD
    have h51 := lemma_5_1_proved hL22 r hr N hmm hmin D ∅ hDsub (Finset.empty_subset _)
      (Finset.disjoint_empty_right _) hD2 hMleh' hMq' hsharp' u (hactive u huD)
    rcases h51 with ⟨_, _, _, hprops⟩
    have hhu := (hres_u u huD).1
    have hpropsP := hprops (Pu u) (hPu_spec u huD).2.2.2.1 (by rw [hhu, (hPu_spec u huD).1])
    have hB_mat_gen := hpropsP.2.2.1
    rw [hMeq] at hB_mat_gen
    have hB_mat := hB_mat_gen A B hA hAinj hB hBinj hAB
    have hBi : ∀ i : Fin m, (B i ∩ Pu u).card = if i ∈ Iu u then 0 else 1 := hB_mat.1
    refine ⟨hBi, ?_⟩
    -- Count ∑ i : Fin m, (B i ∩ Pu u).card = 3 * |Pu u| = 3(r - 1) = m - |Iu u| = (3r + 1) - |Iu u| ⇒ |Iu u| = 4!
    have ⟨_, hBcol, _, _, _, _⟩ := hmat A B hA hAinj hB hBinj hAB
    have hsum1 : ∑ i : Fin m, (B i ∩ Pu u).card = 3 * (r - 1) := by
      calc ∑ i : Fin m, (B i ∩ Pu u).card
          = ∑ i : Fin m, ∑ x ∈ Pu u, if x ∈ B i then 1 else 0 := Finset.sum_congr rfl fun i _ => by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
              congr 1; ext x; simp [Finset.mem_inter, and_comm]
        _ = ∑ x ∈ Pu u, ∑ i : Fin m, if x ∈ B i then 1 else 0 := Finset.sum_comm
        _ = ∑ x ∈ Pu u, (Finset.univ.filter (fun i : Fin m => x ∈ B i)).card :=
            Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        _ = ∑ _x ∈ Pu u, 3 := Finset.sum_congr rfl fun x hx => by
              rw [hBcol x ((hPu_spec u huD).2.2.2.2.1 hx), show M.tau = s from rfl, hs3]
        _ = 3 * (r - 1) := by rw [Finset.sum_const, smul_eq_mul, (hPu_spec u huD).1, mul_comm]
    have hsum2 : ∑ i : Fin m, (B i ∩ Pu u).card + (Iu u).card = m := by
      calc ∑ i : Fin m, (B i ∩ Pu u).card + (Iu u).card
          = ∑ i : Fin m, ((if i ∈ Iu u then 0 else 1) + if i ∈ Iu u then 1 else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => hBi i]
            congr 1; rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1; ext i; simp
        _ = ∑ _i : Fin m, 1 := Finset.sum_congr rfl fun i _ => by split_ifs <;> omega
        _ = m := by simp
    omega
  -- Prove by strong induction on h_f := (f ∩ D).card that R ⊆ U := ⋃_{u ∈ S} Pu u AND (f ∩ D).card ≠ 2!
  have hcontain : ∀ (hf_card : ℕ), ∀ f ∈ N.minEdges, (f ∩ D).card = hf_card →
      (f ∩ W ⊆ (f ∩ D).biUnion Pu) ∧ (f ∩ D).card ≠ 2 := by
    intro hf_card
    induction hf_card using Nat.strong_induction_on with
    | h hf_c ih =>
      intro f hfmin hfc_eq
      set S := f ∩ D
      set R := f ∩ W
      set U := S.biUnion Pu
      have hSsubD : S ⊆ D := Finset.inter_subset_right
      have hSne : S.Nonempty := by
        rcases hDmin.1.2 f hfmin with ⟨x, hx⟩
        rw [Finset.mem_inter] at hx
        exact ⟨x, Finset.mem_inter.mpr ⟨hx.2, hx.1⟩⟩
      have hfc_ge1 : 1 ≤ hf_c := hfc_eq ▸ Finset.one_le_card.mpr hSne
      by_cases hfc1 : hf_c = 1
      · -- Base case |f ∩ D| = 1: f is private at u, so R = Pu u ⊆ U!
        rcases Finset.card_eq_one.mp (hfc_eq.trans hfc1) with ⟨u, huS⟩
        have huD : u ∈ D := hSsubD (huS.symm ▸ Finset.mem_singleton_self u)
        have hfpriv : f ∈ N.privateMinEdges D u := Finset.mem_filter.mpr ⟨hfmin, huS⟩
        have hReq : R = Pu u := (hPu_spec u huD).2.1 f hfpriv
        refine ⟨?_, by omega⟩
        change R ⊆ S.biUnion Pu
        simp [hReq, huS]
      · -- Inductive step: hf_c ≥ 2!
        have hfc_ge2 : 2 ≤ hf_c := by omega
        -- Define t i := |(B i ∩ R)| + #{u ∈ S : i ∈ Iu u} - 1; show t i ≥ 0 (i.e. 1 ≤ sum)!
        have ht_ge1 : ∀ i : Fin m, 1 ≤ (B i ∩ R).card + (S.filter (fun u => i ∈ Iu u)).card := by
          intro i
          by_contra hlt1
          have hBiR0 : Disjoint (B i) R := Finset.disjoint_iff_inter_eq_empty.mpr
            (Finset.card_eq_zero.mp (by omega))
          have hIu0 : ∀ u ∈ S, i ∉ Iu u := fun u huS hi => by
            have : 0 < (S.filter (fun u => i ∈ Iu u)).card :=
              Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huS, hi⟩⟩
            omega
          -- Step (i): U ⊆ A i!
          have hU_sub_Ai : U ⊆ A i := by
            intro j hjU
            by_contra hj_nAi
            rcases Finset.mem_biUnion.mp hjU with ⟨u₀, hu₀S, hju₀⟩
            have hjW : j ∈ W := (hPu_spec u₀ (hSsubD hu₀S)).2.2.2.2.1 hju₀
            have hjG : j ∈ N.ground := (Finset.mem_sdiff.mp hjW).1
            have hj_nD : j ∉ D := (Finset.mem_sdiff.mp hjW).2
            -- Form proper r-ideal minor NSj := N.minor (D \ S) {j} with y(u) = 1 + 1_{j ∈ Pu u} on S, 1 on W \ {j}!
            let NSj := N.minor (D \ S) {j}
            have hNSj_ideal : NSj.IsRIdeal r :=
              hmm.2 (D \ S) {j} (Finset.Subset.trans Finset.sdiff_subset hDsub)
                (Finset.singleton_subset_iff.mpr hjG)
                (Finset.disjoint_singleton_right.mpr (fun h => hj_nD (Finset.mem_sdiff.mp h).1))
                (by simp)
            have hNSj_ground : NSj.ground = S ∪ W.erase j := by
              ext x; simp only [NSj, Clutter.minor, Clutter.delete, Clutter.contract,
                Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_union, Finset.mem_erase, hW_eq]
              constructor
              · rintro ⟨⟨hxG, hnot⟩, hxj⟩
                by_cases hxD : x ∈ D
                · left; by_contra hxS; exact hnot ⟨hxD, hxS⟩
                · right; exact ⟨hxj, hxG, hxD⟩
              · rintro (hxS | ⟨hxj, hxG, hxD⟩)
                · exact ⟨⟨hDsub (hSsubD hxS), fun h => h.2 hxS⟩, fun h => hj_nD (h ▸ hSsubD hxS)⟩
                · exact ⟨⟨hxG, fun h => hxD h.1⟩, hxj⟩
            let y : α → ℕ := fun x =>
              if x ∈ S then (1 + if j ∈ Pu x then 1 else 0)
              else if x ∈ W.erase j then 1 else 0
            have hy_NSj : NSj.IsRCover r y := by
              intro e he
              rcases (Clutter.mem_minimalize.mp he).1 |> Finset.mem_image.mp with ⟨g, hgdel, rfl⟩
              rcases Finset.mem_filter.mp hgdel with ⟨hgE, hgDS⟩
              have hg_sub : g \ {j} ⊆ NSj.ground := by
                intro x hx; rw [hNSj_ground]; simp only [Finset.mem_union]
                rcases Finset.mem_sdiff.mp hx with ⟨hxg, hxj⟩
                by_cases hxD : x ∈ D
                · left; by_contra hxS; exact Finset.disjoint_left.mp hgDS hxg (Finset.mem_sdiff.mpr ⟨hxD, hxS⟩)
                · right; exact Finset.mem_erase.mpr ⟨Finset.notMem_singleton.mp hxj,
                    Finset.mem_sdiff.mpr ⟨N.subset_ground g hgE hxg, hxD⟩⟩
              have hsum_y : ∑ x ∈ g \ {j}, y x = (g \ {j}).card + (g ∩ S.filter (fun u => j ∈ Pu u)).card := by
                have h1 : ∀ x ∈ g \ {j}, y x = 1 + if x ∈ S.filter (fun u => j ∈ Pu u) then 1 else 0 := by
                  intro x hx
                  have hxg := hg_sub hx; rw [hNSj_ground] at hxg
                  by_cases hxS : x ∈ S
                  · by_cases hjp : j ∈ Pu x <;> simp [y, hxS, hjp]
                  · rcases Finset.mem_union.mp hxg with h | hxW
                    · exact False.elim (hxS h)
                    · simp only [y, hxS, hxW, Finset.mem_filter, false_and, ↓reduceIte, add_zero]
                rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
                simp only [Finset.sum_const, smul_eq_mul, mul_one, ← Finset.sum_filter]
                congr 1; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_inter]
                exact ⟨fun ⟨⟨hxg, _⟩, hxS, hjp⟩ => ⟨hxg, hxS, hjp⟩,
                  fun ⟨hxg, hxS, hjp⟩ => ⟨⟨hxg, fun h => hj_nD (h ▸ hSsubD hxS)⟩, hxS, hjp⟩⟩
              rw [hsum_y]
              by_cases hjg : j ∈ g
              · by_cases hgr : g.card = r
                · have hgmin : g ∈ N.minEdges := Finset.mem_filter.mpr ⟨hgE, by rw [hmin, hgr]⟩
                  have hgS_sub : g ∩ D ⊆ S := fun x hx => by
                    by_contra hxS
                    exact Finset.disjoint_left.mp hgDS (Finset.mem_inter.mp hx).1
                      (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).2, hxS⟩)
                  have hcard_sd : (g \ {j}).card = r - 1 := by
                    rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hjg, hgr]
                  -- Either g ∩ D = S (so u₀ ∈ g ∩ S with j ∈ Pu u₀), or |g ∩ D| < hf_c (inductive containment!)
                  have hex_u : ∃ u ∈ g ∩ S.filter (fun u => j ∈ Pu u), True := by
                    by_cases heqS : g ∩ D = S
                    · have hu₀g : u₀ ∈ g := (Finset.mem_inter.mp (heqS.symm ▸ hu₀S)).1
                      exact ⟨u₀, Finset.mem_inter.mpr ⟨hu₀g, Finset.mem_filter.mpr ⟨hu₀S, hju₀⟩⟩, trivial⟩
                    · have hlt_c : (g ∩ D).card < hf_c := by
                        rw [← hfc_eq]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hgS_sub, heqS⟩)
                      have hsub_ih := (ih (g ∩ D).card hlt_c g hgmin rfl).1
                      have hj_in_bi := hsub_ih (Finset.mem_inter.mpr ⟨hjg, hjW⟩)
                      rcases Finset.mem_biUnion.mp hj_in_bi with ⟨u, hu_gD, hju⟩
                      exact ⟨u, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu_gD).1,
                        Finset.mem_filter.mpr ⟨hgS_sub hu_gD, hju⟩⟩, trivial⟩
                  rcases hex_u with ⟨u, hu_mem, _⟩
                  have hpos := Finset.one_le_card.mpr ⟨u, hu_mem⟩
                  omega
                · have hge := hmin ▸ Clutter.minEdgeSize_le_card hgE
                  have hle := Finset.le_card_sdiff {j} g; simp at hle; omega
              · have hge := hmin ▸ Clutter.minEdgeSize_le_card hgE
                rw [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_right.mpr hjg)]; omega
            -- Every private edge insert u (Pu u) (u ∈ S) gives tight edge (insert u (Pu u)) \ {j} ∈ NSj.edges!
            have hpriv_tight : ∀ u ∈ S, (insert u (Pu u)) \ {j} ∈ NSj.edges ∧
                ∑ x ∈ (insert u (Pu u)) \ {j}, y x = r := by
              intro u huS
              have hmin_u := (hPu_spec u (hSsubD huS)).2.2.2.2.2
              have hcard_u : (insert u (Pu u)).card = r := by rw [← hmin]; exact (Finset.mem_filter.mp hmin_u).2
              have hdisj_DS : Disjoint (insert u (Pu u)) (D \ S) := by
                rw [Finset.disjoint_left]; intro x hx hxDS
                rcases Finset.mem_insert.mp hx with rfl | hxP
                · exact (Finset.mem_sdiff.mp hxDS).2 huS
                · exact (Finset.mem_sdiff.mp ((hPu_spec u (hSsubD huS)).2.2.2.2.1 hxP)).2 (Finset.mem_sdiff.mp hxDS).1
              have hsub_gr : (insert u (Pu u)) \ {j} ⊆ NSj.ground := by
                intro x hx; rw [hNSj_ground]; rcases Finset.mem_sdiff.mp hx with ⟨hx1, hxj⟩
                rcases Finset.mem_insert.mp hx1 with rfl | hxP
                · exact Finset.mem_union_left _ huS
                · exact Finset.mem_union_right _ (Finset.mem_erase.mpr
                    ⟨Finset.notMem_singleton.mp hxj, (hPu_spec u (hSsubD huS)).2.2.2.2.1 hxP⟩)
              have hsum : ∑ x ∈ (insert u (Pu u)) \ {j}, y x = r := by
                have hu_in : u ∈ (insert u (Pu u)) \ {j} :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, Finset.notMem_singleton.mpr (fun h => hj_nD (h ▸ hSsubD huS))⟩
                have h1 : ∀ x ∈ (insert u (Pu u)) \ {j}, y x = 1 + if x = u ∧ j ∈ Pu u then 1 else 0 := by
                  intro x hx
                  by_cases hxu : x = u
                  · rw [hxu]; by_cases hjp : j ∈ Pu u <;> simp [y, huS, hjp]
                  · have hxP : x ∈ Pu u := by
                      rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hx).1 with rfl | h; exact False.elim (hxu rfl); exact h
                    have hx_nS : x ∉ S := fun h => (Finset.mem_sdiff.mp ((hPu_spec u (hSsubD huS)).2.2.2.2.1 hxP)).2 (hSsubD h)
                    have hxW : x ∈ W.erase j := Finset.mem_erase.mpr
                      ⟨Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hx).2, (hPu_spec u (hSsubD huS)).2.2.2.2.1 hxP⟩
                    simp only [y, hxu, hx_nS, hxW, false_and, ↓reduceIte, add_zero]
                rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
                by_cases hjp : j ∈ Pu u
                · have hj_in : j ∈ insert u (Pu u) := Finset.mem_insert_of_mem hjp
                  have hcard_sd : ((insert u (Pu u)) \ {j}).card = r - 1 := by
                    rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hj_in, hcard_u]
                  simp [hjp, hu_in, hcard_sd]; omega
                · have hj_nin : j ∉ insert u (Pu u) := by
                    simp only [Finset.mem_insert]; push Not; exact ⟨fun h => hj_nD (h ▸ hSsubD huS), hjp⟩
                  rw [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_right.mpr hj_nin)]
                  simp [hjp, hcard_u]
              rcases Clutter.exists_minimalize_subset (S := (N.delete (D \ S)).edges.image (fun t => t \ {j}))
                (Finset.mem_image.mpr ⟨insert u (Pu u), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmin_u).1, hdisj_DS⟩, rfl⟩) with
                ⟨e', he'NSj, he'sub⟩
              have he'_eq : e' = (insert u (Pu u)) \ {j} := by
                by_contra hne
                rcases Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨he'sub, hne⟩) with ⟨z, hz, hzn⟩
                have hyz : 1 ≤ y z := by
                  have hzgr := hsub_gr hz; rw [hNSj_ground] at hzgr
                  by_cases hzS : z ∈ S
                  · simp [y, hzS]
                  · rcases Finset.mem_union.mp hzgr with h | hzW
                    · exact False.elim (hzS h)
                    · simp only [y, hzS, hzW, ↓reduceIte, le_refl]
                have hadd := Finset.add_sum_erase ((insert u (Pu u)) \ {j}) y hz
                have hle := Finset.sum_le_sum_of_subset (fun w hw => Finset.mem_erase.mpr ⟨fun (h : w = z) => hzn (h ▸ hw), he'sub hw⟩) (f := y)
                have hge := hy_NSj e' he'NSj; omega
              exact ⟨he'_eq ▸ he'NSj, hsum⟩
            have hNSj_ne : NSj.edges.Nonempty := ⟨_, (hpriv_tight u₀ hu₀S).1⟩
            have hNSj_nempty : ∅ ∉ NSj.edges := fun hem => by have := hy_NSj ∅ hem; simp at this; omega
            rcases (hL22 NSj hNSj_ne hNSj_nempty r (by omega)).1.mp hNSj_ideal y hy_NSj with ⟨_, t, μ, hμ, hsum1, hdom⟩
            have hdom' : ∀ x ∈ NSj.ground, (∑ B ∈ t, if x ∈ B then μ B else 0) ≤ (y x : ℝ) / (r : ℝ) :=
              fun x hx => by simpa [hx] using hdom x hx
            -- Apply sharp_one_hole_law to expose B i!
            have hC_cov_Mj : ∀ C ∈ t, (M.contract {j}).IsCover (C ∩ W) := fun C hC => by
              have hcov := cover_of_minor_gives_M_contract_cover (N := N) (D := D) (C := ∅) (D' := D \ S)
                Finset.sdiff_subset (Finset.disjoint_empty_right D) (by rw [hMeq]; exact hjW)
                (by simpa using (hμ C hC).1.1)
                (by rw [hMeq]; intro x hx; have hxgr := (hμ C hC).1.1.1 hx; rw [hNSj_ground] at hxgr
                    rcases Finset.mem_union.mp hxgr with hxS | hxW
                    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hSsubD hxS, fun h => (Finset.mem_sdiff.mp h).2 hxS⟩)
                    · exact Finset.mem_union_left _ (Finset.mem_of_mem_erase hxW))
              rwa [hMeq] at hcov
            have hdom_W : ∀ x ∈ W.erase j, (r : ℝ) * (∑ C ∈ t, if x ∈ C then μ C else 0) ≤ 1 := by
              intro x hx
              have hxgr : x ∈ NSj.ground := by rw [hNSj_ground]; exact Finset.mem_union_right _ hx
              have hx_nS : x ∉ S := fun h => (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hx)).2 (hSsubD h)
              have hd := hdom' x hxgr; simp only [y, hx_nS, hx, ↓reduceIte, Nat.cast_one] at hd
              have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
              have := (le_div_iff₀ hrpos).mp hd; linarith
            have hno_j : ∀ C ∈ t, j ∉ C := fun C hC hjC => by
              have hjgr := (hμ C hC).1.1.1 hjC; rw [hNSj_ground] at hjgr
              rcases Finset.mem_union.mp hjgr with hjS | hjer
              · exact hj_nD (hSsubD hjS)
              · exact (Finset.mem_erase.mp hjer).1 rfl
            have ⟨_, hlam_eq⟩ := sharp_one_hole_law (by omega : 1 ≤ r) hMleh hMq hsharp
              hA hAinj hB hBinj hAB hjW (fun C hC => (hμ C hC).2) hsum1 hC_cov_Mj hdom_W hno_j
            have hwt_pos : (0 : ℝ) < (r : ℝ) * (∑ C ∈ t.filter (fun C => C ∩ W = B i), μ C) := by
              rw [hlam_eq i, if_neg hj_nAi, sub_zero, show M.tau = s from rfl, hs3]; norm_num
            have hfilt_ne : (t.filter (fun C => C ∩ W = B i)).Nonempty := by
              by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
              rw [h, Finset.sum_empty, mul_zero] at hwt_pos; linarith
            rcases hfilt_ne with ⟨Ci, hCi⟩
            rcases Finset.mem_filter.mp hCi with ⟨hCit, hCiW⟩
            -- Tightness on every private edge excludes EVERY u ∈ S from Ci (since B i ⊆ A i avoids j and hits Pu u)!
            have hCi_noS : ∀ u ∈ S, u ∉ Ci := by
              intro u huS huCi
              have hcard1 := (Clutter.packing_tight_edge (by omega : 1 ≤ r) hμ hsum1 hdom'
                (hpriv_tight u huS).1 (hpriv_tight u huS).2).1 Ci hCit
              have hBi_hit : (B i ∩ Pu u).Nonempty := by
                have := (hIu_props u (hSsubD huS)).1 i
                rw [if_neg (hIu0 u huS)] at this
                exact Finset.card_pos.mp (by omega)
              rcases hBi_hit with ⟨w, hw⟩
              rcases Finset.mem_inter.mp hw with ⟨hwBi, hwPu⟩
              have hw_nej : w ≠ j := fun h => hj_nAi (h ▸ hBsubA i hwBi)
              have hwCi : w ∈ Ci := (Finset.mem_inter.mp (hCiW.symm ▸ hwBi)).1
              have hwu : w ≠ u := fun h => (Finset.mem_sdiff.mp ((hPu_spec u (hSsubD huS)).2.2.2.2.1 hwPu)).2 (h ▸ hSsubD huS)
              have h2 : ({u, w} : Finset α) ⊆ Ci ∩ ((insert u (Pu u)) \ {j}) := by
                intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact Finset.mem_inter.mpr ⟨huCi, Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,
                    Finset.notMem_singleton.mpr (fun h => hj_nD (h ▸ hSsubD huS))⟩⟩
                · rw [Finset.mem_singleton.mp hz']
                  exact Finset.mem_inter.mpr ⟨hwCi, Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hwPu,
                    Finset.notMem_singleton.mpr hw_nej⟩⟩
              have hle := Finset.card_le_card h2; rw [Finset.card_pair hwu.symm, hcard1] at hle; omega
            -- Hence Ci = B i, leaving f \ {j} uncovered (since B i is disjoint from R = f ∩ W)!
            have hf_del : f ∈ (N.delete (D \ S)).edges := by
              refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hfmin).1, ?_⟩
              rw [Finset.disjoint_left]; intro x hxf hxDS
              exact (Finset.mem_sdiff.mp hxDS).2 (Finset.mem_inter.mpr ⟨hxf, (Finset.mem_sdiff.mp hxDS).1⟩)
            rcases Clutter.exists_minimalize_subset (S := (N.delete (D \ S)).edges.image (fun t => t \ {j}))
              (Finset.mem_image.mpr ⟨f, hf_del, rfl⟩) with ⟨ef, hefNSj, hef_sub⟩
            rcases (hμ Ci hCit).1.1.2 ef hefNSj with ⟨x, hx⟩
            rw [Finset.mem_inter] at hx
            have hxf : x ∈ f := (Finset.mem_sdiff.mp (hef_sub hx.2)).1
            have hxgr := (hμ Ci hCit).1.1.1 hx.1; rw [hNSj_ground] at hxgr
            rcases Finset.mem_union.mp hxgr with hxS | hxW
            · exact hCi_noS x hxS hx.1
            · exact Finset.disjoint_left.mp hBiR0
                (hCiW ▸ Finset.mem_inter.mpr ⟨hx.1, Finset.mem_of_mem_erase hxW⟩)
                (Finset.mem_inter.mpr ⟨hxf, Finset.mem_of_mem_erase hxW⟩)
          -- Step (ii): Two distinct roots u, v ∈ S share a bad label ℓ ∈ Iu u ∩ Iu v!
          rcases Finset.one_lt_card.mp (by omega : 1 < S.card) with ⟨u, huS, v, hvS, huv⟩
          have hshared : (Iu u ∩ Iu v).Nonempty := by
            -- Each Pu w (w ∈ {u, v}) is (A i \ B i) ∪ {b_w} for some b_w ∈ B i!
            have hform : ∀ w ∈ S, ∃ bw ∈ B i, Pu w = insert bw (A i \ B i) := by
              intro w hwS
              have hPw_sub : Pu w ⊆ A i := Finset.Subset.trans (Finset.subset_biUnion_of_mem Pu hwS) hU_sub_Ai
              have hBi_hit : (B i ∩ Pu w).card = 1 := by
                have := (hIu_props w (hSsubD hwS)).1 i; rwa [if_neg (hIu0 w hwS)] at this
              rcases Finset.card_eq_one.mp hBi_hit with ⟨bw, hbw⟩
              have hbwBi : bw ∈ B i := (Finset.mem_inter.mp (hbw ▸ Finset.mem_singleton_self bw)).1
              have hbwPw : bw ∈ Pu w := (Finset.mem_inter.mp (hbw ▸ Finset.mem_singleton_self bw)).2
              have hsub : Pu w ⊆ insert bw (A i \ B i) := by
                intro x hx
                by_cases hxBi : x ∈ B i
                · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp (hbw ▸ Finset.mem_inter.mpr ⟨hxBi, hx⟩)))
                · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hPw_sub hx, hxBi⟩)
              have hAi_c : (A i).card = r + 1 := by rw [← hq_eq]; exact (Finset.mem_filter.mp (hA i)).2
              have hBi_c : (B i).card = 3 := by rw [← hs3]; exact (Finset.mem_filter.mp (hB i)).2
              have hsd_c : (A i \ B i).card = r - 2 := by
                have := Finset.card_sdiff_add_card_eq_card (hBsubA i); omega
              have hcard_ins : (insert bw (A i \ B i)).card = r - 1 := by
                rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_sdiff.mp h).2 hbwBi), hsd_c]; omega
              exact ⟨bw, hbwBi, Finset.eq_of_subset_of_card_le hsub (by rw [(hPu_spec w (hSsubD hwS)).1, hcard_ins])⟩
            rcases hform u huS with ⟨bu, hbuBi, hPu_eq⟩
            rcases hform v hvS with ⟨bv, hbvBi, hPv_eq⟩
            by_cases hbubv : bu = bv
            · have hIeq : Iu u = Iu v := by simp only [Iu, hPu_eq, hPv_eq, hbubv]
              rw [hIeq, Finset.inter_self]
              exact Finset.card_pos.mp (by rw [(hIu_props v (hSsubD hvS)).2]; omega)
            · -- Every ℓ ∈ Iu u \ Iu v must contain bv (to hit Pv), and every ℓ ∈ Iu v \ Iu u must contain bu!
              -- Wait: even simpler! Every ℓ ∈ Iu u avoids Pu u = insert bu (A i \ B i); if ℓ ∉ Iu v, then B ℓ hits Pv = insert bv (A i \ B i), so bv ∈ B ℓ!
              -- Thus Iu u \ Iu v ⊆ {ℓ : bv ∈ B ℓ} (card 3!), so |Iu u ∩ Iu v| ≥ |Iu u| - 3 = 4 - 3 = 1!!
              have ⟨_, hBcol, _, _, _, _⟩ := hmat A B hA hAinj hB hBinj hAB
              have hsub : Iu u \ Iu v ⊆ Finset.univ.filter (fun ℓ : Fin m => bv ∈ B ℓ) := by
                intro ℓ hℓ
                rcases Finset.mem_sdiff.mp hℓ with ⟨hℓu, hℓnv⟩
                have hdisj_u : Disjoint (B ℓ) (Pu u) := (Finset.mem_filter.mp hℓu).2
                have hhit_v : (B ℓ ∩ Pu v).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp
                  (fun h => hℓnv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
                rcases hhit_v with ⟨x, hx⟩
                rcases Finset.mem_inter.mp hx with ⟨hxBℓ, hxPv⟩
                rw [hPv_eq] at hxPv
                rcases Finset.mem_insert.mp hxPv with rfl | hxsd
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxBℓ⟩
                · exfalso; exact Finset.disjoint_left.mp hdisj_u hxBℓ (hPu_eq.symm ▸ Finset.mem_insert_of_mem hxsd)
              have hle3 : (Iu u \ Iu v).card ≤ 3 := by
                have hbvW : bv ∈ W := (Finset.mem_filter.mp (Finset.mem_filter.mp (hB i)).1).1 |> Finset.mem_powerset.mp |> (· hbvBi)
                exact le_trans (Finset.card_le_card hsub) (by rw [hBcol bv hbvW, show M.tau = s from rfl, hs3])
              have hadd := Finset.card_sdiff_add_card_inter (Iu u) (Iu v)
              have h4 := (hIu_props u (hSsubD huS)).2
              exact Finset.card_pos.mp (by omega)
          -- Step (iii): Contradiction at shared bad label ℓ ∈ Iu u ∩ Iu v!
          rcases hshared with ⟨ℓ, hℓ⟩
          rcases Finset.mem_inter.mp hℓ with ⟨hℓu, hℓv⟩
          have hdisj_ℓu : Disjoint (B ℓ) (Pu u) := (Finset.mem_filter.mp hℓu).2
          have hdisj_ℓv : Disjoint (B ℓ) (Pu v) := (Finset.mem_filter.mp hℓv).2
          -- |W \ (U ∪ A ℓ)| ≥ (3r + 1) - (r + 1) - (r + 1) = r - 1 ≥ 2 > 0!
          have hAℓ_c : (A ℓ).card = r + 1 := by rw [← hq_eq]; exact (Finset.mem_filter.mp (hA ℓ)).2
          have hAi_c : (A i).card = r + 1 := by rw [← hq_eq]; exact (Finset.mem_filter.mp (hA i)).2
          have hU_le : U.card ≤ r + 1 := le_trans (Finset.card_le_card hU_sub_Ai) (by omega)
          have hWrem_ne : (W \ (U ∪ A ℓ)).Nonempty := Finset.card_pos.mp (by
            have h1 := Finset.le_card_sdiff (U ∪ A ℓ) W
            have h2 := Finset.card_union_le U (A ℓ)
            omega)
          rcases hWrem_ne with ⟨j, hj⟩
          rcases Finset.mem_sdiff.mp hj with ⟨hjW, hj_nUA⟩
          have hj_nU : j ∉ U := fun h => hj_nUA (Finset.mem_union_left _ h)
          have hj_nAℓ : j ∉ A ℓ := fun h => hj_nUA (Finset.mem_union_right _ h)
          have hjG : j ∈ N.ground := (Finset.mem_sdiff.mp hjW).1
          have hj_nD : j ∉ D := (Finset.mem_sdiff.mp hjW).2
          -- Form proper r-ideal minor NSj := N.minor (D \ S) {j}
          let NSj := N.minor (D \ S) {j}
          have hNSj_ideal : NSj.IsRIdeal r :=
            hmm.2 (D \ S) {j} (Finset.Subset.trans Finset.sdiff_subset hDsub)
              (Finset.singleton_subset_iff.mpr hjG)
              (Finset.disjoint_singleton_right.mpr (fun h => hj_nD (Finset.mem_sdiff.mp h).1))
              (by simp)
          have hNSj_ground : NSj.ground = S ∪ W.erase j := by
            ext x; simp only [NSj, Clutter.minor, Clutter.delete, Clutter.contract,
              Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_union, Finset.mem_erase, hW_eq]
            constructor
            · rintro ⟨⟨hxG, hnot⟩, hxj⟩
              by_cases hxD : x ∈ D
              · left; by_contra hxS; exact hnot ⟨hxD, hxS⟩
              · right; exact ⟨hxj, hxG, hxD⟩
            · rintro (hxS | ⟨hxj, hxG, hxD⟩)
              · exact ⟨⟨hDsub (hSsubD hxS), fun h => h.2 hxS⟩, fun h => hj_nD (h ▸ hSsubD hxS)⟩
              · exact ⟨⟨hxG, fun h => hxD h.1⟩, hxj⟩
          -- Either some min r-edge g with g ∩ D = S contains j (give u capacity 2, tight on g \ {j}),
          -- or none does (give all S capacity 1, tight on f)!
          by_cases hex_gj : ∃ g ∈ N.minEdges, g ∩ D = S ∧ j ∈ g
          · rcases hex_gj with ⟨g₀, hg₀min, hg₀S, hjg₀⟩
            let y : α → ℕ := fun x => if x = u then 2 else if x ∈ NSj.ground then 1 else 0
            have hy_NSj : NSj.IsRCover r y := by
              intro e he
              rcases (Clutter.mem_minimalize.mp he).1 |> Finset.mem_image.mp with ⟨g, hgdel, rfl⟩
              rcases Finset.mem_filter.mp hgdel with ⟨hgE, hgDS⟩
              have hg_sub : g \ {j} ⊆ NSj.ground := by
                intro x hx; rw [hNSj_ground]; simp only [Finset.mem_union]
                rcases Finset.mem_sdiff.mp hx with ⟨hxg, hxj⟩
                by_cases hxD : x ∈ D
                · left; by_contra hxS; exact Finset.disjoint_left.mp hgDS hxg (Finset.mem_sdiff.mpr ⟨hxD, hxS⟩)
                · right; exact Finset.mem_erase.mpr ⟨Finset.notMem_singleton.mp hxj,
                    Finset.mem_sdiff.mpr ⟨N.subset_ground g hgE hxg, hxD⟩⟩
              have hsum_y : ∑ x ∈ g \ {j}, y x = (g \ {j}).card + if u ∈ g \ {j} then 1 else 0 := by
                calc ∑ x ∈ g \ {j}, y x = ∑ x ∈ g \ {j}, (1 + if x = u then 1 else 0) :=
                      Finset.sum_congr rfl fun x hx => by by_cases hxu : x = u <;> simp [y, hxu, hg_sub hx]
                  _ = _ := by rw [Finset.sum_add_distrib]; simp
              rw [hsum_y]
              by_cases hjg : j ∈ g
              · by_cases hgr : g.card = r
                · have hgmin : g ∈ N.minEdges := Finset.mem_filter.mpr ⟨hgE, by rw [hmin, hgr]⟩
                  have hgS_sub : g ∩ D ⊆ S := fun x hx => by
                    by_contra hxS; exact Finset.disjoint_left.mp hgDS (Finset.mem_inter.mp hx).1
                      (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).2, hxS⟩)
                  by_cases heqS : g ∩ D = S
                  · have hug : u ∈ g := (Finset.mem_inter.mp (heqS.symm ▸ huS)).1
                    have hu_in : u ∈ g \ {j} := Finset.mem_sdiff.mpr ⟨hug, Finset.notMem_singleton.mpr (fun h => hj_nD (h ▸ hSsubD huS))⟩
                    have hsd : (g \ {j}).card = r - 1 := by rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hjg, hgr]
                    rw [if_pos hu_in, hsd]; omega
                  · exfalso
                    have hlt_c : (g ∩ D).card < hf_c := by
                      rw [← hfc_eq]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hgS_sub, heqS⟩)
                    have hsub_ih := (ih (g ∩ D).card hlt_c g hgmin rfl).1
                    have hj_bi := hsub_ih (Finset.mem_inter.mpr ⟨hjg, hjW⟩)
                    rcases Finset.mem_biUnion.mp hj_bi with ⟨w, hw, hjw⟩
                    exact hj_nU (Finset.mem_biUnion.mpr ⟨w, hgS_sub hw, hjw⟩)
                · have hge := hmin ▸ Clutter.minEdgeSize_le_card hgE
                  have hle := Finset.le_card_sdiff {j} g; simp at hle; omega
              · have hge := hmin ▸ Clutter.minEdgeSize_le_card hgE
                rw [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_right.mpr hjg)]; omega
            -- g₀ \ {j} is a tight edge of NSj containing BOTH u and v!
            have hg₀_tight : g₀ \ {j} ∈ NSj.edges ∧ ∑ x ∈ g₀ \ {j}, y x = r := by
              have hg₀_del : g₀ ∈ (N.delete (D \ S)).edges := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hg₀min).1,
                Finset.disjoint_left.mpr fun x hxg hxDS => (Finset.mem_sdiff.mp hxDS).2 (hg₀S ▸ Finset.mem_inter.mpr ⟨hxg, (Finset.mem_sdiff.mp hxDS).1⟩)⟩
              have hsub_gr : g₀ \ {j} ⊆ NSj.ground := by
                intro x hx; rw [hNSj_ground]; simp only [Finset.mem_union]
                rcases Finset.mem_sdiff.mp hx with ⟨hxg, hxj⟩
                by_cases hxD : x ∈ D
                · left; exact hg₀S ▸ Finset.mem_inter.mpr ⟨hxg, hxD⟩
                · right; exact Finset.mem_erase.mpr ⟨Finset.notMem_singleton.mp hxj,
                    Finset.mem_sdiff.mpr ⟨N.subset_ground _ (Finset.mem_filter.mp hg₀min).1 hxg, hxD⟩⟩
              have hu_in : u ∈ g₀ \ {j} := Finset.mem_sdiff.mpr
                ⟨(Finset.mem_inter.mp (hg₀S.symm ▸ huS)).1, Finset.notMem_singleton.mpr (fun h => hj_nD (h ▸ hSsubD huS))⟩
              have hcard_sd : (g₀ \ {j}).card = r - 1 := by
                rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hjg₀,
                  (by rw [← hmin]; exact (Finset.mem_filter.mp hg₀min).2 : g₀.card = r)]
              have hsum : ∑ x ∈ g₀ \ {j}, y x = r := by
                calc _ = ∑ x ∈ g₀ \ {j}, (1 + if x = u then 1 else 0) :=
                      Finset.sum_congr rfl fun x hx => by by_cases hxu : x = u <;> simp [y, hxu, hsub_gr hx]
                  _ = (g₀ \ {j}).card + if u ∈ g₀ \ {j} then 1 else 0 := by rw [Finset.sum_add_distrib]; simp
                  _ = r := by rw [hcard_sd, if_pos hu_in]; omega
              rcases Clutter.exists_minimalize_subset (S := (N.delete (D \ S)).edges.image (fun t => t \ {j}))
                (Finset.mem_image.mpr ⟨g₀, hg₀_del, rfl⟩) with ⟨e', he'NSj, he'sub⟩
              have he'_eq : e' = g₀ \ {j} := by
                by_contra hne
                rcases Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨he'sub, hne⟩) with ⟨z, hz, hzn⟩
                have hyz : 1 ≤ y z := by by_cases hzu : z = u <;> simp [y, hzu, hsub_gr hz]
                have hadd := Finset.add_sum_erase (g₀ \ {j}) y hz
                have hle := Finset.sum_le_sum_of_subset (fun w hw => Finset.mem_erase.mpr ⟨fun (h : w = z) => hzn (h ▸ hw), he'sub hw⟩) (f := y)
                have hge := hy_NSj e' he'NSj; omega
              exact ⟨he'_eq ▸ he'NSj, hsum⟩
            have hNSj_ne : NSj.edges.Nonempty := ⟨_, hg₀_tight.1⟩
            have hNSj_nempty : ∅ ∉ NSj.edges := fun hem => by have := hy_NSj ∅ hem; simp at this; omega
            rcases (hL22 NSj hNSj_ne hNSj_nempty r (by omega)).1.mp hNSj_ideal y hy_NSj with ⟨_, t, μ, hμ, hsum1, hdom⟩
            have hdom' : ∀ x ∈ NSj.ground, (∑ C ∈ t, if x ∈ C then μ C else 0) ≤ (y x : ℝ) / (r : ℝ) :=
              fun x hx => by simpa [hx] using hdom x hx
            have hC_cov_Mj : ∀ C ∈ t, (M.contract {j}).IsCover (C ∩ W) := fun C hC => by
              have hcov := cover_of_minor_gives_M_contract_cover (N := N) (D := D) (C := ∅) (D' := D \ S)
                Finset.sdiff_subset (Finset.disjoint_empty_right D) (by rw [hMeq]; exact hjW)
                (by simpa using (hμ C hC).1.1)
                (by rw [hMeq]; intro x hx; have hxgr := (hμ C hC).1.1.1 hx; rw [hNSj_ground] at hxgr
                    rcases Finset.mem_union.mp hxgr with hxS | hxW
                    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hSsubD hxS, fun h => (Finset.mem_sdiff.mp h).2 hxS⟩)
                    · exact Finset.mem_union_left _ (Finset.mem_of_mem_erase hxW))
              rwa [hMeq] at hcov
            have hdom_W : ∀ x ∈ W.erase j, (r : ℝ) * (∑ C ∈ t, if x ∈ C then μ C else 0) ≤ 1 := by
              intro x hx
              have hxgr : x ∈ NSj.ground := by rw [hNSj_ground]; exact Finset.mem_union_right _ hx
              have hxu : x ≠ u := fun h => (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hx)).2 (h ▸ hSsubD huS)
              have hd := hdom' x hxgr; simp only [y, hxu, hxgr, ↓reduceIte, Nat.cast_one] at hd
              have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
              have := (le_div_iff₀ hrpos).mp hd; linarith
            have hno_j : ∀ C ∈ t, j ∉ C := fun C hC hjC => by
              have hjgr := (hμ C hC).1.1.1 hjC; rw [hNSj_ground] at hjgr
              rcases Finset.mem_union.mp hjgr with hjS | hjer; exact hj_nD (hSsubD hjS); exact (Finset.mem_erase.mp hjer).1 rfl
            have ⟨_, hlam_eq⟩ := sharp_one_hole_law (by omega : 1 ≤ r) hMleh hMq hsharp
              hA hAinj hB hBinj hAB hjW (fun C hC => (hμ C hC).2) hsum1 hC_cov_Mj hdom_W hno_j
            have hwt_pos : (0 : ℝ) < (r : ℝ) * (∑ C ∈ t.filter (fun C => C ∩ W = B ℓ), μ C) := by
              rw [hlam_eq ℓ, if_neg hj_nAℓ, sub_zero, show M.tau = s from rfl, hs3]; norm_num
            have hfilt_ne : (t.filter (fun C => C ∩ W = B ℓ)).Nonempty := by
              by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
              rw [h, Finset.sum_empty, mul_zero] at hwt_pos; linarith
            rcases hfilt_ne with ⟨Cℓ, hCℓ⟩
            rcases Finset.mem_filter.mp hCℓ with ⟨hCℓt, hCℓW⟩
            -- Since ℓ ∈ Iu u ∩ Iu v, B ℓ avoids Pu u and Pu v, so Cℓ MUST contain BOTH u and v!
            have hCℓ_has : ∀ w ∈ S, Disjoint (B ℓ) (Pu w) → w ∈ Cℓ := by
              intro w hwS hdisj_w
              have hmin_w := (hPu_spec w (hSsubD hwS)).2.2.2.2.2
              have hdisj_DS : Disjoint (insert w (Pu w)) (D \ S) := by
                rw [Finset.disjoint_left]; intro x hx hxDS
                rcases Finset.mem_insert.mp hx with rfl | hxP
                · exact (Finset.mem_sdiff.mp hxDS).2 hwS
                · exact (Finset.mem_sdiff.mp ((hPu_spec w (hSsubD hwS)).2.2.2.2.1 hxP)).2 (Finset.mem_sdiff.mp hxDS).1
              rcases Clutter.exists_minimalize_subset (S := (N.delete (D \ S)).edges.image (fun t => t \ {j}))
                (Finset.mem_image.mpr ⟨insert w (Pu w), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmin_w).1, hdisj_DS⟩, rfl⟩) with
                ⟨ew, hewNSj, hew_sub⟩
              rcases (hμ Cℓ hCℓt).1.1.2 ew hewNSj with ⟨x, hx⟩
              rw [Finset.mem_inter] at hx
              rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp (hew_sub hx.2)).1 with rfl | hxP
              · exact hx.1
              · exfalso; exact Finset.disjoint_left.mp hdisj_w
                  (hCℓW ▸ Finset.mem_inter.mpr ⟨hx.1, (hPu_spec w (hSsubD hwS)).2.2.2.2.1 hxP⟩) hxP
            have huCℓ := hCℓ_has u huS hdisj_ℓu
            have hvCℓ := hCℓ_has v hvS hdisj_ℓv
            have hcard1 := (Clutter.packing_tight_edge (by omega : 1 ≤ r) hμ hsum1 hdom' hg₀_tight.1 hg₀_tight.2).1 Cℓ hCℓt
            have h2 : ({u, v} : Finset α) ⊆ Cℓ ∩ (g₀ \ {j}) := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact Finset.mem_inter.mpr ⟨huCℓ, Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (hg₀S.symm ▸ huS)).1,
                  Finset.notMem_singleton.mpr (fun h => hj_nD (h ▸ hSsubD huS))⟩⟩
              · rw [Finset.mem_singleton.mp hz']
                exact Finset.mem_inter.mpr ⟨hvCℓ, Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (hg₀S.symm ▸ hvS)).1,
                  Finset.notMem_singleton.mpr (fun h => hj_nD (h ▸ hSsubD hvS))⟩⟩
            have hle := Finset.card_le_card h2; rw [Finset.card_pair huv, hcard1] at hle; omega
          · -- No min r-edge on S contains j: unit capacities y = 1 on NSj, tight on f!
            push Not at hex_gj
            let y : α → ℕ := fun _ => 1
            have hy_NSj : NSj.IsRCover r y := by
              intro e he
              rcases (Clutter.mem_minimalize.mp he).1 |> Finset.mem_image.mp with ⟨g, hgdel, rfl⟩
              rcases Finset.mem_filter.mp hgdel with ⟨hgE, hgDS⟩
              simp only [y, Finset.sum_const, smul_eq_mul, mul_one]
              by_cases hjg : j ∈ g
              · by_cases hgr : g.card = r
                · exfalso
                  have hgmin : g ∈ N.minEdges := Finset.mem_filter.mpr ⟨hgE, by rw [hmin, hgr]⟩
                  have hgS_sub : g ∩ D ⊆ S := fun x hx => by
                    by_contra hxS; exact Finset.disjoint_left.mp hgDS (Finset.mem_inter.mp hx).1
                      (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).2, hxS⟩)
                  by_cases heqS : g ∩ D = S
                  · exact hex_gj g hgmin heqS hjg
                  · have hlt_c : (g ∩ D).card < hf_c := by
                      rw [← hfc_eq]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hgS_sub, heqS⟩)
                    have hsub_ih := (ih (g ∩ D).card hlt_c g hgmin rfl).1
                    have hj_bi := hsub_ih (Finset.mem_inter.mpr ⟨hjg, hjW⟩)
                    rcases Finset.mem_biUnion.mp hj_bi with ⟨w, hw, hjw⟩
                    exact hj_nU (Finset.mem_biUnion.mpr ⟨w, hgS_sub hw, hjw⟩)
                · have hge := hmin ▸ Clutter.minEdgeSize_le_card hgE
                  have hle := Finset.le_card_sdiff {j} g; simp at hle; omega
              · have hge := hmin ▸ Clutter.minEdgeSize_le_card hgE
                rw [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_right.mpr hjg)]; omega
            have hj_nf : j ∉ f := hex_gj f hfmin rfl
            have hf_tight : f ∈ NSj.edges ∧ ∑ _x ∈ f, y _x = r := by
              have hf_del : f ∈ (N.delete (D \ S)).edges := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hfmin).1,
                Finset.disjoint_left.mpr fun x hxf hxDS => (Finset.mem_sdiff.mp hxDS).2 (Finset.mem_inter.mpr ⟨hxf, (Finset.mem_sdiff.mp hxDS).1⟩)⟩
              have hf_sd : f \ {j} = f := Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_right.mpr hj_nf)
              have hfc : f.card = r := by rw [← hmin]; exact (Finset.mem_filter.mp hfmin).2
              rcases Clutter.exists_minimalize_subset (S := (N.delete (D \ S)).edges.image (fun t => t \ {j}))
                (Finset.mem_image.mpr ⟨f, hf_del, hf_sd⟩) with ⟨e', he'NSj, he'sub⟩
              have he'_eq : e' = f := Finset.eq_of_subset_of_card_le he'sub
                (by have := hy_NSj e' he'NSj; simp only [y, Finset.sum_const, smul_eq_mul, mul_one] at this; omega)
              exact ⟨he'_eq ▸ he'NSj, by simp [y, hfc]⟩
            have hNSj_ne : NSj.edges.Nonempty := ⟨f, hf_tight.1⟩
            have hNSj_nempty : ∅ ∉ NSj.edges := fun hem => by have := hy_NSj ∅ hem; simp at this; omega
            rcases (hL22 NSj hNSj_ne hNSj_nempty r (by omega)).1.mp hNSj_ideal y hy_NSj with ⟨_, t, μ, hμ, hsum1, hdom⟩
            have hdom' : ∀ x ∈ NSj.ground, (∑ C ∈ t, if x ∈ C then μ C else 0) ≤ (y x : ℝ) / (r : ℝ) :=
              fun x hx => by simpa [hx] using hdom x hx
            have hC_cov_Mj : ∀ C ∈ t, (M.contract {j}).IsCover (C ∩ W) := fun C hC => by
              have hcov := cover_of_minor_gives_M_contract_cover (N := N) (D := D) (C := ∅) (D' := D \ S)
                Finset.sdiff_subset (Finset.disjoint_empty_right D) (by rw [hMeq]; exact hjW)
                (by simpa using (hμ C hC).1.1)
                (by rw [hMeq]; intro x hx; have hxgr := (hμ C hC).1.1.1 hx; rw [hNSj_ground] at hxgr
                    rcases Finset.mem_union.mp hxgr with hxS | hxW
                    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hSsubD hxS, fun h => (Finset.mem_sdiff.mp h).2 hxS⟩)
                    · exact Finset.mem_union_left _ (Finset.mem_of_mem_erase hxW))
              rwa [hMeq] at hcov
            have hdom_W : ∀ x ∈ W.erase j, (r : ℝ) * (∑ C ∈ t, if x ∈ C then μ C else 0) ≤ 1 := by
              intro x hx
              have hxgr : x ∈ NSj.ground := by rw [hNSj_ground]; exact Finset.mem_union_right _ hx
              have hd := hdom' x hxgr; simp only [y, Nat.cast_one] at hd
              have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
              have := (le_div_iff₀ hrpos).mp hd; linarith
            have hno_j : ∀ C ∈ t, j ∉ C := fun C hC hjC => by
              have hjgr := (hμ C hC).1.1.1 hjC; rw [hNSj_ground] at hjgr
              rcases Finset.mem_union.mp hjgr with hjS | hjer; exact hj_nD (hSsubD hjS); exact (Finset.mem_erase.mp hjer).1 rfl
            have ⟨_, hlam_eq⟩ := sharp_one_hole_law (by omega : 1 ≤ r) hMleh hMq hsharp
              hA hAinj hB hBinj hAB hjW (fun C hC => (hμ C hC).2) hsum1 hC_cov_Mj hdom_W hno_j
            have hwt_pos : (0 : ℝ) < (r : ℝ) * (∑ C ∈ t.filter (fun C => C ∩ W = B ℓ), μ C) := by
              rw [hlam_eq ℓ, if_neg hj_nAℓ, sub_zero, show M.tau = s from rfl, hs3]; norm_num
            have hfilt_ne : (t.filter (fun C => C ∩ W = B ℓ)).Nonempty := by
              by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
              rw [h, Finset.sum_empty, mul_zero] at hwt_pos; linarith
            rcases hfilt_ne with ⟨Cℓ, hCℓ⟩
            rcases Finset.mem_filter.mp hCℓ with ⟨hCℓt, hCℓW⟩
            have hCℓ_has : ∀ w ∈ S, Disjoint (B ℓ) (Pu w) → w ∈ Cℓ := by
              intro w hwS hdisj_w
              have hmin_w := (hPu_spec w (hSsubD hwS)).2.2.2.2.2
              have hdisj_DS : Disjoint (insert w (Pu w)) (D \ S) := by
                rw [Finset.disjoint_left]; intro x hx hxDS
                rcases Finset.mem_insert.mp hx with rfl | hxP
                · exact (Finset.mem_sdiff.mp hxDS).2 hwS
                · exact (Finset.mem_sdiff.mp ((hPu_spec w (hSsubD hwS)).2.2.2.2.1 hxP)).2 (Finset.mem_sdiff.mp hxDS).1
              rcases Clutter.exists_minimalize_subset (S := (N.delete (D \ S)).edges.image (fun t => t \ {j}))
                (Finset.mem_image.mpr ⟨insert w (Pu w), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmin_w).1, hdisj_DS⟩, rfl⟩) with
                ⟨ew, hewNSj, hew_sub⟩
              rcases (hμ Cℓ hCℓt).1.1.2 ew hewNSj with ⟨x, hx⟩
              rw [Finset.mem_inter] at hx
              rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp (hew_sub hx.2)).1 with rfl | hxP
              · exact hx.1
              · exfalso; exact Finset.disjoint_left.mp hdisj_w
                  (hCℓW ▸ Finset.mem_inter.mpr ⟨hx.1, (hPu_spec w (hSsubD hwS)).2.2.2.2.1 hxP⟩) hxP
            have huCℓ := hCℓ_has u huS hdisj_ℓu
            have hvCℓ := hCℓ_has v hvS hdisj_ℓv
            have hcard1 := (Clutter.packing_tight_edge (by omega : 1 ≤ r) hμ hsum1 hdom' hf_tight.1 hf_tight.2).1 Cℓ hCℓt
            have h2 : ({u, v} : Finset α) ⊆ Cℓ ∩ f := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact Finset.mem_inter.mpr ⟨huCℓ, (Finset.mem_inter.mp huS).1⟩
              · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_inter.mpr ⟨hvCℓ, (Finset.mem_inter.mp hvS).1⟩
            have hle := Finset.card_le_card h2; rw [Finset.card_pair huv, hcard1] at hle; omega
        -- Now t i := |(B i ∩ R)| + #{u ∈ S : i ∈ Iu u} - 1 ≥ 0!
        -- Define v x := (∑_{u ∈ S} 1_{x ∈ Pu u}) - 1_{x ∈ R}.
        -- Check B v = (hf_c - 1) 1 - t and ∑ v = (hf_c - 1) * r, so Aᵀ B v = (hf_c - 1) r 1 + 2 v!
        -- Also Aᵀ t has entries ≤ ∑ t = hf_c - 1, giving 2 v x = (hf_c - 1) - (Aᵀ t)_x ≥ 0!
        let tv : Fin m → ℕ := fun i => (B i ∩ R).card + (S.filter (fun u => i ∈ Iu u)).card - 1
        let vv : α → ℝ := fun x => (∑ u ∈ S, if x ∈ Pu u then (1 : ℝ) else 0) - if x ∈ R then 1 else 0
        have hvv_out : ∀ x, x ∉ W → vv x = 0 := fun x hx => by
          have h1 : ∑ u ∈ S, (if x ∈ Pu u then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun u hu => ite_eq_right_iff.mpr fun h => False.elim (hx ((hPu_spec u (hSsubD hu)).2.2.2.2.1 h))
          have h2 : x ∉ R := fun h => hx (Finset.mem_inter.mp h).2
          simp only [vv, h1, h2, ↓reduceIte, sub_self]
        have hBvv : ∀ i : Fin m, ∑ y ∈ B i, vv y = ((hf_c - 1 : ℕ) : ℝ) - (tv i : ℝ) := by
          intro i
          have hsum_P : ∑ y ∈ B i, ∑ u ∈ S, (if y ∈ Pu u then (1 : ℝ) else 0) =
              ((hf_c : ℝ) - ((S.filter (fun u => i ∈ Iu u)).card : ℝ)) := by
            rw [Finset.sum_comm]
            have h1 : ∀ u ∈ S, (∑ y ∈ B i, if y ∈ Pu u then (1 : ℝ) else 0) =
                (1 : ℝ) - if i ∈ Iu u then 1 else 0 := by
              intro u hu
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              have heq : (B i).filter (fun y => y ∈ Pu u) = B i ∩ Pu u := by ext y; simp [Finset.mem_inter]
              rw [heq, (hIu_props u (hSsubD hu)).1 i]; split_ifs <;> norm_num
            rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
              ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hfc_eq]
          have hsum_R : ∑ y ∈ B i, (if y ∈ R then (1 : ℝ) else 0) = ((B i ∩ R).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
          have htv_cast : (tv i : ℝ) = ((B i ∩ R).card : ℝ) + ((S.filter (fun u => i ∈ Iu u)).card : ℝ) - 1 := by
            have hge := ht_ge1 i
            have : tv i + 1 = (B i ∩ R).card + (S.filter (fun u => i ∈ Iu u)).card := Nat.sub_add_cancel hge
            have hR : (tv i : ℝ) + 1 = ((B i ∩ R).card : ℝ) + ((S.filter (fun u => i ∈ Iu u)).card : ℝ) := by
              exact_mod_cast this
            linarith
          have hfc_cast : ((hf_c - 1 : ℕ) : ℝ) = (hf_c : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ hf_c)]; simp
          simp only [vv, Finset.sum_sub_distrib, hsum_P, hsum_R]
          linarith
        have hvv_sum : ∑ y ∈ W, vv y = ((hf_c - 1 : ℕ) : ℝ) * (r : ℝ) := by
          have hRcard : R.card = r - hf_c := by
            have hfcard : f.card = r := by rw [← hmin]; exact (Finset.mem_filter.mp hfmin).2
            have hpart : S.card + R.card = f.card := by
              have hdisj : Disjoint S R := Finset.disjoint_left.mpr fun x h1 h2 =>
                (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
              rw [← Finset.card_union_of_disjoint hdisj]
              congr 1; ext x; simp only [S, R, Finset.mem_union, Finset.mem_inter, hW_eq, Finset.mem_sdiff]
              exact ⟨fun h => by rcases h with h1 | h2; exact h1.1; exact h2.1,
                fun hxf => by by_cases hxD : x ∈ D; exact Or.inl ⟨hxf, hxD⟩; exact Or.inr ⟨hxf, N.subset_ground _ (Finset.mem_filter.mp hfmin).1 hxf, hxD⟩⟩
            omega
          simp only [vv, Finset.sum_sub_distrib]
          have h1 : ∑ y ∈ W, ∑ u ∈ S, (if y ∈ Pu u then (1 : ℝ) else 0) = (hf_c : ℝ) * ((r : ℝ) - 1) := by
            rw [Finset.sum_comm]
            calc ∑ u ∈ S, ∑ y ∈ W, (if y ∈ Pu u then (1 : ℝ) else 0)
                = ∑ u ∈ S, ((r - 1 : ℕ) : ℝ) := Finset.sum_congr rfl fun u hu => by
                    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                    have heq : W.filter (fun y => y ∈ Pu u) = Pu u := by
                      ext y; simp only [Finset.mem_filter]
                      exact ⟨fun h => h.2, fun hy => ⟨(hPu_spec u (hSsubD hu)).2.2.2.2.1 hy, hy⟩⟩
                    rw [heq, (hPu_spec u (hSsubD hu)).1]
              _ = (hf_c : ℝ) * ((r : ℝ) - 1) := by
                    rw [Finset.sum_const, nsmul_eq_mul, hfc_eq, Nat.cast_sub (by omega : 1 ≤ r)]; simp
          have h2 : ∑ y ∈ W, (if y ∈ R then (1 : ℝ) else 0) = (r : ℝ) - (hf_c : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            have heq : W.filter (fun y => y ∈ R) = R := by
              ext y; simp only [Finset.mem_filter]
              exact ⟨fun h => h.2, fun hy => ⟨(Finset.mem_inter.mp hy).2, hy⟩⟩
            have hle : hf_c ≤ r := by
              have hfcard : f.card = r := by rw [← hmin]; exact (Finset.mem_filter.mp hfmin).2
              have h1 : S.card ≤ f.card := Finset.card_le_card Finset.inter_subset_left
              have h2 : S.card = hf_c := hfc_eq
              omega
            rw [heq, hRcard, Nat.cast_sub hle]
          have hfc_cast : ((hf_c - 1 : ℕ) : ℝ) = (hf_c : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ hf_c)]; simp
          rw [h1, h2, hfc_cast]; ring
        have htv_sum : ∑ i : Fin m, tv i = hf_c - 1 := by
          have ⟨_, hBcol, _, _, _, _⟩ := hmat A B hA hAinj hB hBinj hAB
          have hRcard : R.card = r - hf_c := by
            have hfcard : f.card = r := by rw [← hmin]; exact (Finset.mem_filter.mp hfmin).2
            have hdisj : Disjoint S R := Finset.disjoint_left.mpr fun x h1 h2 =>
              (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
            have hun : S ∪ R = f := by
              ext x; simp only [S, R, Finset.mem_union, Finset.mem_inter, hW_eq, Finset.mem_sdiff]
              exact ⟨fun h => by rcases h with h1 | h2; exact h1.1; exact h2.1,
                fun hxf => by by_cases hxD : x ∈ D; exact Or.inl ⟨hxf, hxD⟩; exact Or.inr ⟨hxf, N.subset_ground _ (Finset.mem_filter.mp hfmin).1 hxf, hxD⟩⟩
            have := Finset.card_union_of_disjoint hdisj; rw [hun, hfcard, hfc_eq] at this; omega
          have hsum_BR : ∑ i : Fin m, (B i ∩ R).card = 3 * (r - hf_c) := by
            calc _ = ∑ i : Fin m, ∑ x ∈ R, if x ∈ B i then 1 else 0 := Finset.sum_congr rfl fun i _ => by
                  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext x; simp [Finset.mem_inter, and_comm]
              _ = ∑ x ∈ R, ∑ i : Fin m, if x ∈ B i then 1 else 0 := Finset.sum_comm
              _ = ∑ _x ∈ R, 3 := Finset.sum_congr rfl fun x hx => by
                  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, hBcol x (Finset.mem_inter.mp hx).2, show M.tau = s from rfl, hs3]
              _ = 3 * (r - hf_c) := by rw [Finset.sum_const, smul_eq_mul, hRcard, mul_comm]
          have hsum_Iu : ∑ i : Fin m, (S.filter (fun u => i ∈ Iu u)).card = 4 * hf_c := by
            calc _ = ∑ i : Fin m, ∑ u ∈ S, if i ∈ Iu u then 1 else 0 := Finset.sum_congr rfl fun i _ => by
                  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
              _ = ∑ u ∈ S, ∑ i : Fin m, if i ∈ Iu u then 1 else 0 := Finset.sum_comm
              _ = ∑ _u ∈ S, 4 := Finset.sum_congr rfl fun u hu => by
                  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
                  have heq : Finset.univ.filter (fun i : Fin m => i ∈ Iu u) = Iu u := by ext i; simp
                  rw [heq, (hIu_props u (hSsubD hu)).2]
              _ = 4 * hf_c := by rw [Finset.sum_const, smul_eq_mul, hfc_eq, mul_comm]
          have hadd : ∑ i : Fin m, (tv i + 1) = 3 * (r - hf_c) + 4 * hf_c := by
            rw [Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (ht_ge1 i), Finset.sum_add_distrib, hsum_BR, hsum_Iu]
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hadd
          have hle : hf_c ≤ r := by
            have hfcard : f.card = r := by rw [← hmin]; exact (Finset.mem_filter.mp hfmin).2
            have hle_card : S.card ≤ f.card := Finset.card_le_card Finset.inter_subset_left
            omega
          omega
        -- Apply Aᵀ B vv = (∑ vv) 1 + 2 vv: yields 2 * vv x = (hf_c - 1) - ∑_{i : x ∈ A i} tv i!
        have h2vv : ∀ x ∈ W, 2 * vv x = ((hf_c - 1 : ℕ) : ℝ) - ∑ i : Fin m, if x ∈ A i then (tv i : ℝ) else 0 := by
          intro x hx
          have ⟨hAcol, _, hAtBu, _, _, _⟩ := hmat A B hA hAinj hB hBinj hAB
          have h1 := hAtBu vv hvv_out x hx
          rw [hvv_sum, hd_eq2] at h1
          have hlhs : ∑ i : Fin m, (if x ∈ A i then ∑ y ∈ B i, vv y else 0) =
              ((r + 1 : ℕ) : ℝ) * ((hf_c - 1 : ℕ) : ℝ) - ∑ i : Fin m, if x ∈ A i then (tv i : ℝ) else 0 := by
            simp_rw [hBvv]
            have hcol : ∑ i : Fin m, (if x ∈ A i then ((hf_c - 1 : ℕ) : ℝ) else 0) =
                ((r + 1 : ℕ) : ℝ) * ((hf_c - 1 : ℕ) : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hAcol x hx, hq_eq]
            have hsp : ∑ i : Fin m, (if x ∈ A i then ((hf_c - 1 : ℕ) : ℝ) - (tv i : ℝ) else 0) =
                (∑ i : Fin m, if x ∈ A i then ((hf_c - 1 : ℕ) : ℝ) else 0) -
                ∑ i : Fin m, if x ∈ A i then (tv i : ℝ) else 0 := by
              rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
            rw [hsp, hcol]
          rw [hlhs] at h1
          push_cast at h1 ⊢
          linarith
        -- Hence vv x ≥ 0 for all x ∈ W (proving R ⊆ U!), AND hf_c ≠ 2 (else 2 * vv x = 1 outside A i₀, impossible since vv x ∈ ℤ!)
        have hR_sub_U : R ⊆ U := by
          intro x hxR
          have hxW := (Finset.mem_inter.mp hxR).2
          have h1 := h2vv x hxW
          have hle_sum : ∑ i : Fin m, (if x ∈ A i then (tv i : ℝ) else 0) ≤ ((hf_c - 1 : ℕ) : ℝ) := by
            calc _ ≤ ∑ i : Fin m, (tv i : ℝ) := Finset.sum_le_sum fun i _ => by split_ifs; exact le_refl _; exact Nat.cast_nonneg _
              _ = ((hf_c - 1 : ℕ) : ℝ) := by exact_mod_cast htv_sum
          have hvv_nn : 0 ≤ vv x := by linarith
          simp only [vv, hxR, ↓reduceIte] at hvv_nn
          by_contra hx_nU
          have h0 : ∑ u ∈ S, (if x ∈ Pu u then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun u hu => if_neg fun h => hx_nU (Finset.mem_biUnion.mpr ⟨u, hu, h⟩)
          linarith
        refine ⟨hR_sub_U, ?_⟩
        intro hfc2
        have hfc_2 : hf_c = 2 := hfc_eq.symm.trans hfc2
        rw [hfc_2] at htv_sum
        have hsum1 : ∑ i : Fin m, tv i = 1 := by omega
        -- So tv = e_{i₀} for a unique index i₀!
        have hex_i₀ : ∃ i₀ : Fin m, tv i₀ = 1 ∧ ∀ i : Fin m, i ≠ i₀ → tv i = 0 := by
          have hne : (Finset.univ.filter (fun i : Fin m => 1 ≤ tv i)).Nonempty := by
            by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
            have h0 : ∑ i : Fin m, tv i = 0 := Finset.sum_eq_zero fun i _ => by
              by_contra hne0; have : i ∈ Finset.univ.filter (fun i : Fin m => 1 ≤ tv i) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne0⟩
              rw [h] at this; exact Finset.notMem_empty i this
            omega
          rcases hne with ⟨i₀, hi₀⟩
          have hge1 : 1 ≤ tv i₀ := (Finset.mem_filter.mp hi₀).2
          have hsp := Finset.add_sum_erase Finset.univ tv (Finset.mem_univ i₀)
          have ht1 : tv i₀ = 1 := by omega
          have hrest0 : ∑ i ∈ Finset.univ.erase i₀, tv i = 0 := by omega
          exact ⟨i₀, ht1, fun i hne => Finset.sum_eq_zero_iff.mp hrest0 i (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)⟩
        rcases hex_i₀ with ⟨i₀, htv1, htv0⟩
        -- Pick x ∈ W \ A i₀ (|W| = 3r + 1 > r + 1 = |A i₀|)!
        have hAi₀_c : (A i₀).card = r + 1 := by rw [← hq_eq]; exact (Finset.mem_filter.mp (hA i₀)).2
        have hne_out : (W \ A i₀).Nonempty := Finset.card_pos.mp (by
          have := Finset.le_card_sdiff (A i₀) W; omega)
        rcases hne_out with ⟨x, hx⟩
        rcases Finset.mem_sdiff.mp hx with ⟨hxW, hx_nA⟩
        have h2v := h2vv x hxW
        have hsum_0 : ∑ i : Fin m, (if x ∈ A i then (tv i : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hi : i = i₀
          · subst hi; simp [hx_nA]
          · simp [htv0 i hi]
        rw [hsum_0, hfc_2] at h2v
        -- 2 * vv x = 1, impossible since vv x is an integer!
        let k_int : ℤ := ((S.filter (fun u => x ∈ Pu u)).card : ℤ) - if x ∈ R then 1 else 0
        have hvv_int : vv x = (k_int : ℝ) := by
          simp only [vv, k_int]
          have h1 : ∑ u ∈ S, (if x ∈ Pu u then (1 : ℝ) else 0) = ((S.filter (fun u => x ∈ Pu u)).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [h1]; split_ifs <;> push_cast <;> ring
        rw [hvv_int] at h2v
        norm_num at h2v
        have h2k : (2 : ℤ) * k_int = 1 := by
          have : ((2 * k_int : ℤ) : ℝ) = (1 : ℤ) := by push_cast; linarith
          exact_mod_cast this
        omega
  -- Deduce |D| * (r - 1) ≥ 3 * r + 1, |D| ≠ 3, |D| ≠ 4 (r ∈ {3, 4}), and r = 3 ⇒ |D| ≥ 7!
  have hW_cov_Pu : W ⊆ D.biUnion Pu := by
    intro w hwW
    rcases hcovmin w (Finset.mem_sdiff.mp hwW).1 with ⟨f, hfmin, hwf⟩
    have hsub := (hcontain (f ∩ D).card f hfmin rfl).1
    have hw_bi := hsub (Finset.mem_inter.mpr ⟨hwf, hwW⟩)
    rcases Finset.mem_biUnion.mp hw_bi with ⟨u, hu, hwu⟩
    exact Finset.mem_biUnion.mpr ⟨u, (Finset.mem_inter.mp hu).2, hwu⟩
  have hD_bound : 3 * r + 1 ≤ D.card * (r - 1) := by
    calc 3 * r + 1 = W.card := hm_eq.symm
      _ ≤ (D.biUnion Pu).card := Finset.card_le_card hW_cov_Pu
      _ ≤ ∑ u ∈ D, (Pu u).card := Finset.card_biUnion_le
      _ = ∑ _u ∈ D, (r - 1) := Finset.sum_congr rfl fun u hu => (hPu_spec u hu).1
      _ = D.card * (r - 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hD_ne3 : D.card ≠ 3 := by intro h3; rw [h3] at hD_bound; omega
  have hD_ne4 : r ∈ ({3, 4} : Finset ℕ) → D.card ≠ 4 := by
    intro hr34 h4; rw [h4] at hD_bound; fin_cases hr34 <;> omega
  have hr3_D7 : r = 3 → 7 ≤ D.card := by
    intro hr3
    -- At r = 3: |W| = 10, |Pu u| = 2 for all u ∈ D; every min 3-edge meeting W is a private edge insert u (Pu u)
    -- (since |f ∩ D| ≠ 2, and |f ∩ D| = 3 avoids W!).
    -- Graph (W, {Pu u : u ∈ D}) has no isolated vertices (hW_cov_Pu) and no 2-vertex components (no twins!).
    -- Simple count: pick for each w ∈ W the connected component (or just count: at most how many vertices can k edges cover without any 2-vertex component?
    -- Every connected component of size c ≥ 3 has ≥ c - 1 edges, so 3 * (#edges) ≥ 2 * (∑ c) = 2 * 10 = 20 ⇒ #edges ≥ 7!).
    -- Even cleaner: prove by induction on Finset of vertices V' ⊆ W using a graph-component induction:
    -- For ANY finite set of edges E' (of size 2) on V' with no isolated vertex and no 2-vertex component,
    -- 2 * V'.card ≤ 3 * E'.card!
    have hW10 : W.card = 10 := by omega
    have hPu2 : ∀ u ∈ D, (Pu u).card = 2 := fun u hu => by rw [(hPu_spec u hu).1, hr3]
    -- Every edge Pu u meets at least one OTHER Pu v (else its two vertices have identical minEdgeStar, contradicting hnotwins!)
    have hno_iso_pair : ∀ u ∈ D, ∃ v ∈ D, Pu v ≠ Pu u ∧ ¬ Disjoint (Pu u) (Pu v) := by
      intro u huD
      by_contra h
      push Not at h
      rcases Finset.card_eq_two.mp (hPu2 u huD) with ⟨x, y, hxy, hPueq⟩
      have hxW : x ∈ W := (hPu_spec u huD).2.2.2.2.1 (hPueq.symm ▸ Finset.mem_insert_self _ _)
      have hyW : y ∈ W := (hPu_spec u huD).2.2.2.2.1 (hPueq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      apply hnotwins x (Finset.mem_sdiff.mp hxW).1 y (Finset.mem_sdiff.mp hyW).1 hxy
      -- Every f ∈ N.minEdges containing x has |f ∩ D| = 1 (since ≠ 2 and if ≥ 3 then avoids W), so f ∩ W = Pu v for some v ∈ D;
      -- since x ∈ Pu u ∩ Pu v, h forces Pu v = Pu u, so y ∈ f too!
      have hiff : ∀ z₁ z₂ : α, ({z₁, z₂} : Finset α) = {x, y} →
          ∀ f ∈ N.minEdges, z₁ ∈ f → z₂ ∈ f := by
        intro z₁ z₂ hp f hf hz₁f
        have hz₁P : z₁ ∈ Pu u := by rw [hPueq, ← hp]; simp
        have hz₂P : z₂ ∈ Pu u := by rw [hPueq, ← hp]; simp
        have hz₁W : z₁ ∈ W := (hPu_spec u huD).2.2.2.2.1 hz₁P
        have hfc_le : (f ∩ D).card ≤ 2 := by
          have h1 : f.card = 3 := by rw [← hr3, ← hmin]; exact (Finset.mem_filter.mp hf).2
          have hsub : f ∩ D ⊆ f.erase z₁ := fun t ht =>
            Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_sdiff.mp hz₁W).2 (heq ▸ (Finset.mem_inter.mp ht).2),
              (Finset.mem_inter.mp ht).1⟩
          have hle := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hz₁f, h1] at hle; exact hle
        have hfc_ne2 := (hcontain (f ∩ D).card f hf rfl).2
        have hfc_ge1 : 1 ≤ (f ∩ D).card := by
          rcases hDmin.1.2 f hf with ⟨t, ht⟩; rw [Finset.mem_inter] at ht
          exact Finset.one_le_card.mpr ⟨t, Finset.mem_inter.mpr ⟨ht.2, ht.1⟩⟩
        have hfc1 : (f ∩ D).card = 1 := by omega
        rcases Finset.card_eq_one.mp hfc1 with ⟨v, hv⟩
        have hvD : v ∈ D := (Finset.mem_inter.mp (hv.symm ▸ Finset.mem_singleton_self v)).2
        have hfW : f ∩ W = Pu v := (hPu_spec v hvD).2.1 f (Finset.mem_filter.mpr ⟨hf, hv⟩)
        have hz₁Pv : z₁ ∈ Pu v := hfW ▸ Finset.mem_inter.mpr ⟨hz₁f, hz₁W⟩
        have hPeq : Pu v = Pu u := by
          by_contra hne
          exact Finset.disjoint_left.mp (h v hvD hne) hz₁P hz₁Pv
        rw [hPeq] at hfW
        exact (Finset.mem_inter.mp (hfW.symm ▸ hz₂P)).1
      ext f; simp only [Clutter.minEdgeStar, Finset.mem_filter]
      exact ⟨fun ⟨hf, hxf⟩ => ⟨hf, hiff x y rfl f hf hxf⟩,
        fun ⟨hf, hyf⟩ => ⟨hf, hiff y x (Finset.pair_comm y x) f hf hyf⟩⟩
    -- Pure combinatorial lemma: if E_set ⊆ W.powerset of 2-subsets covers W and every e ∈ E_set meets some e' ≠ e in E_set,
    -- then 2 * W.card ≤ 3 * E_set.card!
    let Eset := D.image Pu
    have hE_le_D : Eset.card ≤ D.card := Finset.card_image_le
    -- Prove generally for any finite set of pairs E' with union V' such that every e ∈ E' meets some e' ∈ E' \ {e}:
    -- 2 * (E'.biUnion id).card ≤ 3 * E'.card!
    have hpair_bound : ∀ (E' : Finset (Finset α)),
        (∀ e ∈ E', e.card = 2) →
        (∀ e ∈ E', ∃ e' ∈ E', e' ≠ e ∧ ¬ Disjoint e e') →
        2 * (E'.biUnion id).card ≤ 3 * E'.card := by
      intro E'
      induction hn : E'.card using Nat.strong_induction_on generalizing E' with
      | h n ih =>
        intro hcard2 hnoiso
        by_cases hem : E' = ∅
        · subst hem; simp
        · -- Pick any e₀ ∈ E', and build its maximal connected cluster in E'!
          -- Simpler: if there exists e ∈ E' whose removal leaves NO isolated edge in E'.erase e,
          -- or even simpler: pick a maximal tree / peel!
          -- Wait: if SOME e ∈ E' has (E'.erase e).biUnion id = E'.biUnion id (redundant edge!), removing e keeps all vertices,
          -- wait: removing e might isolate another edge!
          -- Even cleaner: build a maximal cluster C ⊆ E' starting from e₀ by repeatedly adding edges meeting C!
          -- Every time we add an edge e meeting C (card 2, meets C in ≥ 1 vertex), |(C ∪ {e}).biUnion id| increases by ≤ 1!
          -- Start with {e₀, e₁} (2 edges, union has card 3: 2*3 = 6 = 3*2!).
          -- Each subsequent edge added to C adds ≤ 1 vertex and +1 edge (LHS += ≤ 2, RHS += 3)!
          -- When C is maximal (no edge in E' \ C meets C), E' \ C is completely disjoint from C and inherits hnoiso!
          rcases Finset.nonempty_iff_ne_empty.mpr hem with ⟨e₀, he₀⟩
          rcases hnoiso e₀ he₀ with ⟨e₁, he₁, he₁ne, hnd01⟩
          -- Define the connected component C of e₀ by iterating `step S := S ∪ E'.filter (fun e => ¬ Disjoint e (S.biUnion id))` n times!
          let step : Finset (Finset α) → Finset (Finset α) :=
            fun S => S ∪ E'.filter (fun e => ¬ Disjoint e (S.biUnion id))
          let C := step^[n] {e₀, e₁}
          have hstep_sub : ∀ S, S ⊆ E' → step S ⊆ E' := fun S hS =>
            Finset.union_subset hS (Finset.filter_subset _ _)
          have hC_sub : C ⊆ E' := by
            have h0 : ({e₀, e₁} : Finset (Finset α)) ⊆ E' := by
              intro e he; rcases Finset.mem_insert.mp he with rfl | he'; exact he₀
              rw [Finset.mem_singleton.mp he']; exact he₁
            clear hnoiso ih
            suffices ∀ k, step^[k] {e₀, e₁} ⊆ E' from this n
            intro k; induction k with
            | zero => exact h0
            | succ k ihk => rw [Function.iterate_succ_apply']; exact hstep_sub _ ihk
          -- Prove by induction on k that for S_k := step^[k] {e₀, e₁}, (S_k.biUnion id).card ≤ S_k.card + 1!
          have hiter_bound : ∀ k, ((step^[k] {e₀, e₁}).biUnion id).card ≤ (step^[k] {e₀, e₁}).card + 1 := by
            intro k
            induction k with
            | zero =>
              simp only [Function.iterate_zero_apply]
              have hbi : (({e₀, e₁} : Finset (Finset α)).biUnion id) = e₀ ∪ e₁ := by simp
              rw [hbi, Finset.card_pair he₁ne.symm]
              have hinter_ge1 : 1 ≤ (e₀ ∩ e₁).card :=
                Finset.one_le_card.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hnd01)
              have hu := Finset.card_union_add_card_inter e₀ e₁
              have hc0 := hcard2 e₀ he₀; have hc1 := hcard2 e₁ he₁
              omega
            | succ k ihk =>
              rw [Function.iterate_succ_apply']
              set Sk := step^[k] {e₀, e₁}
              -- Adding a Finset T of edges each meeting Sk.biUnion id adds at most T.card vertices!
              have hadd_set : ∀ (T : Finset (Finset α)),
                  (∀ e ∈ T, e.card = 2 ∧ ¬ Disjoint e (Sk.biUnion id)) →
                  Disjoint Sk T →
                  ((Sk ∪ T).biUnion id).card ≤ (Sk.biUnion id).card + T.card := by
                intro T
                induction T using Finset.induction_on with
                | empty => intro _ _; simp
                | insert a rest ha ihT =>
                  intro hT hdisj
                  have ha2 := (hT a (Finset.mem_insert_self _ _)).1
                  have hand := (hT a (Finset.mem_insert_self _ _)).2
                  have hih := ihT (fun e he => hT e (Finset.mem_insert_of_mem he))
                    (Disjoint.mono_right (Finset.subset_insert a rest) hdisj)
                  have hun_eq : ((Sk ∪ insert a rest).biUnion id) = a ∪ ((Sk ∪ rest).biUnion id) := by
                    ext x; simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_insert, id_eq]
                    constructor
                    · rintro ⟨e, (he1 | rfl | he2), hxe⟩
                      · exact Or.inr ⟨e, Or.inl he1, hxe⟩
                      · exact Or.inl hxe
                      · exact Or.inr ⟨e, Or.inr he2, hxe⟩
                    · rintro (hxa | ⟨e, he1 | he2, hxe⟩)
                      · exact ⟨a, Or.inr (Or.inl rfl), hxa⟩
                      · exact ⟨e, Or.inl he1, hxe⟩
                      · exact ⟨e, Or.inr (Or.inr he2), hxe⟩
                  rw [hun_eq, Finset.card_insert_of_notMem ha]
                  have hinter_ge1 : 1 ≤ (a ∩ (Sk ∪ rest).biUnion id).card := by
                    rcases Finset.not_disjoint_iff_nonempty_inter.mp hand with ⟨x, hx⟩
                    rw [Finset.mem_inter] at hx
                    refine Finset.one_le_card.mpr ⟨x, Finset.mem_inter.mpr ⟨hx.1, ?_⟩⟩
                    rcases Finset.mem_biUnion.mp hx.2 with ⟨e, heSk, hxe⟩
                    exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_union_left _ heSk, hxe⟩
                  have hu := Finset.card_union_add_card_inter a ((Sk ∪ rest).biUnion id)
                  omega
              let T := (E'.filter (fun e => ¬ Disjoint e (Sk.biUnion id))) \ Sk
              have hstep_eq : step Sk = Sk ∪ T := by
                ext e; simp only [step, T, Finset.mem_union, Finset.mem_sdiff]
                exact ⟨fun h => h.elim Or.inl (fun h2 => by by_cases h1 : e ∈ Sk; exact Or.inl h1; exact Or.inr ⟨h2, h1⟩),
                  fun h => h.elim Or.inl (fun h2 => Or.inr h2.1)⟩
              have hdisj_T : Disjoint Sk T := Finset.disjoint_sdiff
              have hT_props : ∀ e ∈ T, e.card = 2 ∧ ¬ Disjoint e (Sk.biUnion id) := by
                intro e he; rcases Finset.mem_sdiff.mp he with ⟨hf, _⟩
                rcases Finset.mem_filter.mp hf with ⟨heE', hnd⟩
                exact ⟨hcard2 e heE', hnd⟩
              rw [hstep_eq, Finset.card_union_of_disjoint hdisj_T]
              have := hadd_set T hT_props hdisj_T
              omega
          have hC_ge2 : 2 ≤ C.card := by
            have h0 : ({e₀, e₁} : Finset (Finset α)) ⊆ C := by
              suffices ∀ k, ({e₀, e₁} : Finset (Finset α)) ⊆ step^[k] {e₀, e₁} from this n
              intro k; induction k with
              | zero => exact Finset.Subset.refl _
              | succ k ihk => rw [Function.iterate_succ_apply']; exact Finset.Subset.trans ihk Finset.subset_union_left
            have := Finset.card_le_card h0; rw [Finset.card_pair he₁ne.symm] at this; exact this
          -- Fixed point: step C = C (since step^[k] {e₀, e₁} grows strictly until fixed, max n steps)!
          have hC_fix : step C = C := by
            by_contra hne
            -- If step^[n+1] ≠ step^[n], then strictly increasing for all k ≤ n, giving |step^[n]| ≥ 2 + n > n = E'.card!
            have hstrict : ∀ k ≤ n, (step^[k] {e₀, e₁}).card + 1 ≤ (step^[k + 1] {e₀, e₁}).card := by
              intro k hk
              by_contra hnot
              have hsub : step^[k] {e₀, e₁} ⊆ step^[k + 1] {e₀, e₁} := by
                rw [Function.iterate_succ_apply']; exact Finset.subset_union_left
              have heq_k : step^[k + 1] {e₀, e₁} = step^[k] {e₀, e₁} :=
                (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
              -- Fixed point at k implies fixed point at all m ≥ k!
              have hfix_ge : ∀ d, step^[k + d] {e₀, e₁} = step^[k] {e₀, e₁} := by
                intro d; induction d with
                | zero => simp
                | succ d ihd =>
                  rw [← Nat.add_assoc, Function.iterate_succ_apply', ihd]
                  simpa [Function.iterate_succ_apply'] using heq_k
              have hn_eq : C = step^[k] {e₀, e₁} := by
                have := hfix_ge (n - k); rw [Nat.add_sub_cancel' hk] at this; exact this
              have hn1_eq : step C = step^[k] {e₀, e₁} := by
                rw [hn_eq]; simpa [Function.iterate_succ_apply'] using heq_k
              exact hne (hn1_eq.trans hn_eq.symm)
            have hgrow : ∀ k ≤ n, 2 + k ≤ (step^[k] {e₀, e₁}).card := by
              intro k; induction k with
              | zero => intro _; simp [Finset.card_pair he₁ne.symm]
              | succ k ihk =>
                intro hle
                have h1 := ihk (by omega)
                have h2 := hstrict k (by omega)
                omega
            have hbig : 2 + n ≤ C.card := hgrow n (le_refl n)
            have hle := Finset.card_le_card hC_sub
            omega
          -- Therefore every edge e ∈ E' \ C is DISJOINT from C.biUnion id!
          have hrem_disj : ∀ e ∈ E' \ C, Disjoint e (C.biUnion id) := by
            intro e he
            rcases Finset.mem_sdiff.mp he with ⟨heE', he_nC⟩
            by_contra hnd
            have : e ∈ step C := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heE', hnd⟩)
            rw [hC_fix] at this; exact he_nC this
          -- Apply ih to E' \ C!
          have hrem_lt : (E' \ C).card < n := by
            rw [← hn]; have := Finset.card_sdiff_add_card_eq_card hC_sub; omega
          have hrem_noiso : ∀ e ∈ E' \ C, ∃ e' ∈ E' \ C, e' ≠ e ∧ ¬ Disjoint e e' := by
            intro e he
            rcases hnoiso e (Finset.mem_sdiff.mp he).1 with ⟨e', he'E', he'ne, hnd⟩
            have he'_nC : e' ∉ C := fun he'C => by
              rcases Finset.not_disjoint_iff_nonempty_inter.mp hnd with ⟨x, hx⟩
              rw [Finset.mem_inter] at hx
              exact Finset.disjoint_left.mp (hrem_disj e he) hx.1 (Finset.mem_biUnion.mpr ⟨e', he'C, hx.2⟩)
            exact ⟨e', Finset.mem_sdiff.mpr ⟨he'E', he'_nC⟩, he'ne, hnd⟩
          have hrem_bound := ih (E' \ C).card hrem_lt (E' \ C) rfl
            (fun e he => hcard2 e (Finset.mem_sdiff.mp he).1) hrem_noiso
          have hC_bound : 2 * (C.biUnion id).card ≤ 3 * C.card := by
            have hCb : (C.biUnion id).card ≤ C.card + 1 := hiter_bound n
            omega
          have hun_E : E'.biUnion id = C.biUnion id ∪ (E' \ C).biUnion id := by
            ext x; simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_sdiff, id_eq]
            constructor
            · rintro ⟨e, he, hx⟩
              by_cases heC : e ∈ C
              · exact Or.inl ⟨e, heC, hx⟩
              · exact Or.inr ⟨e, ⟨he, heC⟩, hx⟩
            · rintro (⟨e, heC, hx⟩ | ⟨e, ⟨he, _⟩, hx⟩)
              · exact ⟨e, hC_sub heC, hx⟩
              · exact ⟨e, he, hx⟩
          have hcard_un : (E'.biUnion id).card ≤ (C.biUnion id).card + ((E' \ C).biUnion id).card := by
            rw [hun_E]; exact Finset.card_union_le _ _
          have hcard_E : (E' \ C).card + C.card = E'.card := Finset.card_sdiff_add_card_eq_card hC_sub
          omega
    have hE_card2 : ∀ e ∈ Eset, e.card = 2 := by
      intro e he; rcases Finset.mem_image.mp he with ⟨u, huD, rfl⟩; exact hPu2 u huD
    have hE_noiso : ∀ e ∈ Eset, ∃ e' ∈ Eset, e' ≠ e ∧ ¬ Disjoint e e' := by
      intro e he; rcases Finset.mem_image.mp he with ⟨u, huD, rfl⟩
      rcases hno_iso_pair u huD with ⟨v, hvD, hne, hnd⟩
      exact ⟨Pu v, Finset.mem_image_of_mem Pu hvD, hne, hnd⟩
    have hW_sub_Ebi : W ⊆ Eset.biUnion id := by
      intro w hw; rcases Finset.mem_biUnion.mp (hW_cov_Pu hw) with ⟨u, huD, hwu⟩
      exact Finset.mem_biUnion.mpr ⟨Pu u, Finset.mem_image_of_mem Pu huD, hwu⟩
    have hle1 := Finset.card_le_card hW_sub_Ebi
    have hle2 := hpair_bound Eset hE_card2 hE_noiso
    omega
  refine ⟨hPu_uniq, ?_, hD_bound, hD_ne3, hD_ne4, hr3_D7⟩
  intro f hfmin
  have ⟨hsub, hne2⟩ := hcontain (f ∩ D).card f hfmin rfl
  refine ⟨?_, hne2⟩
  intro x hx
  rcases Finset.mem_biUnion.mp (hsub hx) with ⟨u, hu, hxu⟩
  refine Finset.mem_biUnion.mpr ⟨u, hu, ?_⟩
  rw [hbi_eq_Pu u (Finset.mem_inter.mp hu).2]
  exact hxu

end Proofs

end DingClutter
