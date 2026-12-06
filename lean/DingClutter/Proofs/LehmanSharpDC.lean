/-
Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import DingClutter.Defs.Core
public import DingClutter.Proofs.ClutterBasics
public import DingClutter.Proofs.CommonApexBase
public import DingClutter.Proofs.LehmanBasics
public import DingClutter.Proofs.LehmanSharpPure
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 (Part 2): Protected Deletion & Sharp-Order `(2, 1)` / `(2, 2)` Exclusions

Unconditional proofs (parametrized on Section 2 `Lemma 2.2` and `Lemma 2.4`) of:
- Lemma 5.3 (`lemma_5_3_protected_deletion`), and
- Theorem 5.4 (`theorem_5_4_sharp_dc_exclusions`).
-/

@[expose] public section

open scoped BigOperators

namespace DingClutter

namespace Proofs

variable {α : Type*} [DecidableEq α]

/-! ### Helper: Unit-Capacity `1/r`-Packing on an `r`-Ideal Clutter -/

private lemma unit_rIdeal_packing (hL22 : Lemma22Poly α) {r : ℕ} (hr : 1 ≤ r)
    {H : Clutter α} (hHne : H.edges.Nonempty) (hHge : ∀ e ∈ H.edges, r ≤ e.card)
    (hHri : H.IsRIdeal r) :
    ∃ (t : Finset (Finset α)) (μ : Finset α → ℝ),
      (∀ B ∈ t, H.IsMinCover B ∧ 0 < μ B) ∧
      (∑ B ∈ t, μ B = 1) ∧
      (∀ v ∈ H.ground, (∑ B ∈ t, if v ∈ B then μ B else 0) ≤ 1 / (r : ℝ)) := by
  have hHnempty : ∅ ∉ H.edges := fun h0 => by have := hHge ∅ h0; simp at this; omega
  have hy : H.IsRCover r (fun _ => 1) := Clutter.isRCover_const_one hHge
  have h22 := (hL22 H hHne hHnempty r hr).1.mp hHri
  rcases h22 (fun _ => 1) hy with ⟨_, t, μ, hμ, hsum1, hdom⟩
  refine ⟨t, μ, hμ, hsum1, fun v hv => ?_⟩
  simpa [hv] using hdom v hv

private lemma packing_tight_unit {H : Clutter α} {r : ℕ} (hr : 1 ≤ r)
    {t : Finset (Finset α)} {μ : Finset α → ℝ}
    (hμ : ∀ B ∈ t, H.IsMinCover B ∧ 0 < μ B)
    (hsum1 : ∑ B ∈ t, μ B = 1)
    (hdom : ∀ v ∈ H.ground, (∑ B ∈ t, if v ∈ B then μ B else 0) ≤ 1 / (r : ℝ))
    {e : Finset α} (he : e ∈ H.edges) (hcard : e.card = r) :
    (∀ B ∈ t, (B ∩ e).card = 1) ∧
    (∀ v ∈ e, (∑ B ∈ t, if v ∈ B then μ B else 0) = 1 / (r : ℝ)) := by
  have hdom' : ∀ v ∈ H.ground, (∑ B ∈ t, if v ∈ B then μ B else 0) ≤ ((1 : ℕ) : ℝ) / (r : ℝ) := by
    intro v hv; simpa using hdom v hv
  have htight : ∑ _v ∈ e, (1 : ℕ) = r := by simpa using hcard
  have h := Clutter.packing_tight_edge hr hμ hsum1 hdom' he htight
  exact ⟨h.1, fun v hv => by simpa using h.2 v hv⟩

private lemma exists_cover_mem_of_tight_unit {H : Clutter α} {r : ℕ} (hr : 1 ≤ r)
    {t : Finset (Finset α)} {μ : Finset α → ℝ}
    (hμ : ∀ B ∈ t, H.IsMinCover B ∧ 0 < μ B)
    (hsum1 : ∑ B ∈ t, μ B = 1)
    (hdom : ∀ v ∈ H.ground, (∑ B ∈ t, if v ∈ B then μ B else 0) ≤ 1 / (r : ℝ))
    {e : Finset α} (he : e ∈ H.edges) (hcard : e.card = r) {v : α} (hv : v ∈ e) :
    ∃ B ∈ t, v ∈ B := by
  have hsat := (packing_tight_unit hr hμ hsum1 hdom he hcard).2 v hv
  by_contra hnone
  push Not at hnone
  have hzero : (∑ B ∈ t, if v ∈ B then μ B else 0) = 0 :=
    Finset.sum_eq_zero fun B hB => ite_eq_right_iff.mpr (fun hvB => False.elim (hnone B hB hvB))
  rw [hzero] at hsat
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have : (0 : ℝ) < 1 / (r : ℝ) := by positivity
  linarith

private lemma delete_singleton_isRIdeal {N : Clutter α} {r : ℕ}
    (hmm : N.IsMinorMinimalNonRIdeal r) {j : α} (hj : j ∈ N.ground) :
    (N.delete {j}).IsRIdeal r := by
  have hminor : N.delete {j} = N.minor {j} ∅ := (Clutter.minor_empty_right N {j}).symm
  rw [hminor]
  exact hmm.2 {j} ∅ (Finset.singleton_subset_iff.mpr hj) (Finset.empty_subset _)
    (Finset.disjoint_empty_right _) (by simp)

private lemma cover_M_of_delete_cover {N : Clutter α} {D C : Finset α}
    (hDC : Disjoint D C) {j : α} (hjW : j ∈ N.ground \ (D ∪ C))
    {B : Finset α} (hBcov : (N.delete {j}).IsCover B) (hBdisjC : Disjoint B C) :
    (N.minor D C).IsCover (insert j (B ∩ (N.ground \ (D ∪ C)))) := by
  set W := N.ground \ (D ∪ C)
  have hMground : (N.minor D C).ground = W := by
    ext x; simp only [Clutter.minor, Clutter.delete, Clutter.contract, W,
      Finset.mem_sdiff, Finset.mem_union]; tauto
  refine ⟨?_, ?_⟩
  · rw [hMground]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxBW
    · exact hjW
    · exact (Finset.mem_inter.mp hxBW).2
  · intro e' he'
    rcases (Clutter.mem_minimalize.mp he').1 |> Finset.mem_image.mp with ⟨g, hgdel, rfl⟩
    rcases Finset.mem_filter.mp hgdel with ⟨hgE, hgD⟩
    by_cases hjg : j ∈ g
    · have hjC : j ∉ C := fun h => (Finset.mem_sdiff.mp hjW).2 (Finset.mem_union_right D h)
      exact ⟨j, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _,
        Finset.mem_sdiff.mpr ⟨hjg, hjC⟩⟩⟩
    · have hg_delj : g ∈ (N.delete {j}).edges :=
        Finset.mem_filter.mpr ⟨hgE, Finset.disjoint_singleton_right.mpr hjg⟩
      rcases hBcov.2 g hg_delj with ⟨x, hx⟩
      rcases Finset.mem_inter.mp hx with ⟨hxB, hxg⟩
      have hxC : x ∉ C := Finset.disjoint_left.mp hBdisjC hxB
      have hxD : x ∉ D := Finset.disjoint_left.mp hgD hxg
      have hxW : x ∈ W := Finset.mem_sdiff.mpr
        ⟨N.subset_ground g hgE hxg, by simp [hxD, hxC]⟩
      exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hxB, hxW⟩),
        Finset.mem_sdiff.mpr ⟨hxg, hxC⟩⟩⟩

/-! ### Lemma 5.3 (`lem:protected-del`) -/

/-- Lemma 5.3 (`lem:protected-del`): Two roots and a protected deletion. -/
theorem lemma_5_3_proved (hL22 : Lemma22Poly α) (hL24 : Lemma24BasicMM α)
    (r : ℕ) (hr : 3 ≤ r) (N : Clutter α)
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
    False := by
  classical
  set D : Finset α := {a, b}
  set W : Finset α := N.ground \ (D ∪ C)
  obtain ⟨_, _, _, _, _, _, hnotwins, _⟩ := exists_optimal_mm_witness hL22 hL24 hr hmm hmin
  -- Choose j ∈ W \ (K ∪ H) with minimal minEdgeStar cardinality
  rcases Finset.exists_min_image (W \ (K ∪ H)) (fun w => (N.minEdgeStar w).card) hsite with
    ⟨j, hj_mem, hj_min⟩
  have hjW : j ∈ W := (Finset.mem_sdiff.mp hj_mem).1
  have hjG : j ∈ N.ground := (Finset.mem_sdiff.mp hjW).1
  have hj_nKH : j ∉ K ∪ H := (Finset.mem_sdiff.mp hj_mem).2
  have hj_nK : j ∉ K := fun h => hj_nKH (Finset.mem_union_left H h)
  have hj_nH : j ∉ H := fun h => hj_nKH (Finset.mem_union_right K h)
  -- Since j ∈ W and j ∉ H, some b-private min r-edge eb0 avoids j
  have heb0_ex : ∃ eb0 ∈ N.privateMinEdges D b, j ∉ eb0 := by
    by_contra h
    push Not at h
    apply hj_nH
    rw [hHdef]
    exact Finset.mem_filter.mpr ⟨hjW, h⟩
  rcases heb0_ex with ⟨eb0, heb0_priv, hj_neb0⟩
  have heb0_min : eb0 ∈ N.minEdges := (Finset.mem_filter.mp heb0_priv).1
  have heb0_E : eb0 ∈ N.edges := (Finset.mem_filter.mp heb0_min).1
  have heb0_card : eb0.card = r := hmin ▸ (Finset.mem_filter.mp heb0_min).2
  have heb0_D : eb0 ∩ D = {b} := (Finset.mem_filter.mp heb0_priv).2
  have hb_in_eb0 : b ∈ eb0 := (Finset.mem_inter.mp (heb0_D.symm ▸ Finset.mem_singleton_self b)).1
  have ha_nin_eb0 : a ∉ eb0 := fun ha =>
    hab (Finset.mem_singleton.mp (heb0_D ▸ Finset.mem_inter.mpr ⟨ha, Finset.mem_insert_self a {b}⟩))
  -- Every witness c avoids j
  have hj_nwit : ∀ c ∈ C, j ∉ witness c := fun c hc hjw =>
    hj_nK (hKdef ▸ Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_inter.mpr ⟨hjw, hjW⟩⟩)
  -- eb avoids j
  have hj_neb : j ∉ eb := fun hje => hj_nH (hP0 (Finset.mem_inter.mpr ⟨hje, hjW⟩))
  -- Form r-ideal deletion Nj := N.delete {j} and extract unit 1/r-packing
  set Nj := N.delete {j}
  have hNj_ri : Nj.IsRIdeal r := delete_singleton_isRIdeal hmm hjG
  have hNj_ge : ∀ e ∈ Nj.edges, r ≤ e.card := fun e he =>
    hmin ▸ Clutter.minEdgeSize_le_card (Finset.mem_filter.mp he).1
  have heb0_Nj : eb0 ∈ Nj.edges :=
    Finset.mem_filter.mpr ⟨heb0_E, Finset.disjoint_singleton_right.mpr hj_neb0⟩
  rcases unit_rIdeal_packing hL22 (by omega) ⟨eb0, heb0_Nj⟩ hNj_ge hNj_ri with
    ⟨t, μ, hμ, hsum1, hdom⟩
  -- Pick c₀ ∈ C; its witness survives tightly in Nj, so some B ∈ t contains a
  rcases hCne with ⟨c₀, hc₀⟩
  have hwit_Nj : ∀ c ∈ C, witness c ∈ Nj.edges ∧ (witness c).card = r := by
    intro c hc
    have h1 := hwit c hc
    exact ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1.1).1,
      Finset.disjoint_singleton_right.mpr (hj_nwit c hc)⟩,
      hmin ▸ (Finset.mem_filter.mp h1.1).2⟩
  rcases exists_cover_mem_of_tight_unit (by omega) hμ hsum1 hdom
    (hwit_Nj c₀ hc₀).1 (hwit_Nj c₀ hc₀).2 (hwit c₀ hc₀).2.1 with ⟨B, hBt, haB⟩
  have hBcov : Nj.IsCover B := (hμ B hBt).1.1
  -- (1) B is disjoint from C and from K
  have hBdisjC : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro c hcB hcC
    have htight := (packing_tight_unit (by omega) hμ hsum1 hdom
      (hwit_Nj c hcC).1 (hwit_Nj c hcC).2).1 B hBt
    have ha_in : a ∈ B ∩ witness c := Finset.mem_inter.mpr ⟨haB, (hwit c hcC).2.1⟩
    have hc_in : c ∈ B ∩ witness c := Finset.mem_inter.mpr ⟨hcB, (hwit c hcC).2.2⟩
    have hac : a ≠ c := fun h =>
      Finset.disjoint_left.mp hDC (Finset.mem_insert_self a {b}) (h ▸ hcC)
    have h2 : 2 ≤ (B ∩ witness c).card := by
      have hsub : ({a, c} : Finset α) ⊆ B ∩ witness c := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ha_in
        · exact (Finset.mem_singleton.mp hx') ▸ hc_in
      simpa [Finset.card_pair hac] using Finset.card_le_card hsub
    omega
  have hBdisjK : Disjoint B K := by
    rw [Finset.disjoint_left]
    intro x hxB hxK
    rw [hKdef] at hxK
    rcases Finset.mem_biUnion.mp hxK with ⟨c, hcC, hxwc⟩
    rcases Finset.mem_inter.mp hxwc with ⟨hxw, hxW⟩
    have htight := (packing_tight_unit (by omega) hμ hsum1 hdom
      (hwit_Nj c hcC).1 (hwit_Nj c hcC).2).1 B hBt
    have ha_in : a ∈ B ∩ witness c := Finset.mem_inter.mpr ⟨haB, (hwit c hcC).2.1⟩
    have hx_in : x ∈ B ∩ witness c := Finset.mem_inter.mpr ⟨hxB, hxw⟩
    have hax : a ≠ x := fun h =>
      (Finset.mem_sdiff.mp hxW).2 (Finset.mem_union_left C (h ▸ Finset.mem_insert_self a {b}))
    have h2 : 2 ≤ (B ∩ witness c).card := by
      have hsub : ({a, x} : Finset α) ⊆ B ∩ witness c := by
        intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact ha_in
        · exact (Finset.mem_singleton.mp hy') ▸ hx_in
      simpa [Finset.card_pair hax] using Finset.card_le_card hsub
    omega
  -- (2) B hits eb at some x₀ ∈ insert b H, and (B ∩ insert b H).card ≤ 1
  have heb_Nj : eb ∈ Nj.edges :=
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heb).1, Finset.disjoint_singleton_right.mpr hj_neb⟩
  rcases hBcov.2 eb heb_Nj with ⟨x₀, hx₀⟩
  rcases Finset.mem_inter.mp hx₀ with ⟨hx₀B, hx₀eb⟩
  have hx₀_in_bH : x₀ ∈ insert b H := by
    by_cases hx₀D : x₀ ∈ D
    · have : x₀ ∈ eb ∩ D := Finset.mem_inter.mpr ⟨hx₀eb, hx₀D⟩
      rw [(Finset.mem_filter.mp heb).2] at this
      exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp this))
    · have hx₀C : x₀ ∉ C := Finset.disjoint_left.mp hBdisjC hx₀B
      have hx₀W : x₀ ∈ W := Finset.mem_sdiff.mpr
        ⟨N.subset_ground eb (Finset.mem_filter.mp heb).1 hx₀eb, by simp [hx₀D, hx₀C]⟩
      exact Finset.mem_insert_of_mem (hP0 (Finset.mem_inter.mpr ⟨hx₀eb, hx₀W⟩))
  have hbH_sub_priv : ∀ e ∈ N.privateMinEdges D b, insert b H ⊆ e := by
    intro e he x hx
    rcases Finset.mem_insert.mp hx with hxb | hxH
    · rw [hxb]
      exact (Finset.mem_inter.mp ((Finset.mem_filter.mp he).2.symm ▸ Finset.mem_singleton_self b)).1
    · rw [hHdef] at hxH
      exact (Finset.mem_filter.mp hxH).2 e he
  have hB_bH_le1 : (B ∩ insert b H).card ≤ 1 := by
    have htight := (packing_tight_unit (by omega) hμ hsum1 hdom heb0_Nj heb0_card).1 B hBt
    have hsub : B ∩ insert b H ⊆ B ∩ eb0 :=
      Finset.inter_subset_inter_left (hbH_sub_priv eb0 heb0_priv)
    exact le_trans (Finset.card_le_card hsub) (le_of_eq htight)
  -- (3) B contains NO vertex w ∈ W \ (K ∪ H)
  have hB_disj_rem : Disjoint B (W \ (K ∪ H)) := by
    rw [Finset.disjoint_left]
    intro w hwB hwRem
    have hwW : w ∈ W := (Finset.mem_sdiff.mp hwRem).1
    have hwG : w ∈ N.ground := (Finset.mem_sdiff.mp hwW).1
    have hw_nH : w ∉ H := fun h => (Finset.mem_sdiff.mp hwRem).2 (Finset.mem_union_right K h)
    have hw_nj : w ≠ j := fun h => by
      have hwNj := hBcov.1 hwB
      simp only [Nj, Clutter.delete, Finset.mem_sdiff, Finset.mem_singleton] at hwNj
      exact hwNj.2 h
    have hstar_sub : N.minEdgeStar w ⊆ N.minEdgeStar j := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨hemin, hwe⟩
      refine Finset.mem_filter.mpr ⟨hemin, ?_⟩
      by_contra hjne
      have heNj : e ∈ Nj.edges :=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hemin).1,
          Finset.disjoint_singleton_right.mpr hjne⟩
      have hecard : e.card = r := hmin ▸ (Finset.mem_filter.mp hemin).2
      have htight := (packing_tight_unit (by omega) hμ hsum1 hdom heNj hecard).1 B hBt
      have hw_in : w ∈ B ∩ e := Finset.mem_inter.mpr ⟨hwB, hwe⟩
      rcases hDcov.2 e hemin with ⟨u, hu⟩
      rcases Finset.mem_inter.mp hu with ⟨huD, hue⟩
      rcases Finset.mem_insert.mp huD with hua | hub
      · -- a ∈ e: then both a and w are in B ∩ e
        rw [hua] at hue
        have ha_in : a ∈ B ∩ e := Finset.mem_inter.mpr ⟨haB, hue⟩
        have haw : a ≠ w := fun h =>
          (Finset.mem_sdiff.mp hwW).2 (Finset.mem_union_left C (h ▸ Finset.mem_insert_self a {b}))
        have h2 : 2 ≤ (B ∩ e).card := by
          have hsub : ({a, w} : Finset α) ⊆ B ∩ e := by
            intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact ha_in
            · exact (Finset.mem_singleton.mp hy') ▸ hw_in
          simpa [Finset.card_pair haw] using Finset.card_le_card hsub
        omega
      · have hbe : b ∈ e := (Finset.mem_singleton.mp hub) ▸ hue
        by_cases hae : a ∈ e
        · have ha_in : a ∈ B ∩ e := Finset.mem_inter.mpr ⟨haB, hae⟩
          have haw : a ≠ w := fun h =>
            (Finset.mem_sdiff.mp hwW).2 (Finset.mem_union_left C (h ▸ Finset.mem_insert_self a {b}))
          have h2 : 2 ≤ (B ∩ e).card := by
            have hsub : ({a, w} : Finset α) ⊆ B ∩ e := by
              intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy'
              · exact ha_in
              · exact (Finset.mem_singleton.mp hy') ▸ hw_in
            simpa [Finset.card_pair haw] using Finset.card_le_card hsub
          omega
        · -- e is b-private min r-edge, so x₀ ∈ insert b H ⊆ e
          have hepriv : e ∈ N.privateMinEdges D b := by
            refine Finset.mem_filter.mpr ⟨hemin, ?_⟩
            ext y; simp only [Finset.mem_inter, D, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hye, rfl | rfl⟩
              · exact False.elim (hae hye)
              · rfl
            · rintro rfl; exact ⟨hbe, Or.inr rfl⟩
          have hx₀_in : x₀ ∈ B ∩ e :=
            Finset.mem_inter.mpr ⟨hx₀B, hbH_sub_priv e hepriv hx₀_in_bH⟩
          have hx₀w : x₀ ≠ w := fun h => by
            rw [h] at hx₀_in_bH
            rcases Finset.mem_insert.mp hx₀_in_bH with rfl | hwH
            · exact (Finset.mem_sdiff.mp hwW).2
                (Finset.mem_union_left C (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            · exact hw_nH hwH
          have h2 : 2 ≤ (B ∩ e).card := by
            have hsub : ({x₀, w} : Finset α) ⊆ B ∩ e := by
              intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy'
              · exact hx₀_in
              · exact (Finset.mem_singleton.mp hy') ▸ hw_in
            simpa [Finset.card_pair hx₀w] using Finset.card_le_card hsub
          omega
    have hcard_le := hj_min w hwRem
    have heq := Finset.eq_of_subset_of_card_le hstar_sub hcard_le
    exact hnotwins w hwG j hjG hw_nj heq
  -- (4) Hence B ∩ W ⊆ B ∩ insert b H has card ≤ 1, giving a cover of M of size ≤ 2 < 3 ≤ tau(M)
  have hBW_sub : B ∩ W ⊆ B ∩ insert b H := by
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxB, hxW⟩
    refine Finset.mem_inter.mpr ⟨hxB, Finset.mem_insert_of_mem ?_⟩
    by_contra hx_nH
    have hx_nK : x ∉ K := Finset.disjoint_left.mp hBdisjK hxB
    exact Finset.disjoint_left.mp hB_disj_rem hxB
      (Finset.mem_sdiff.mpr ⟨hxW, fun h => (Finset.mem_union.mp h).elim hx_nK hx_nH⟩)
  have hBW_le1 : (B ∩ W).card ≤ 1 := le_trans (Finset.card_le_card hBW_sub) hB_bH_le1
  have hMcov := cover_M_of_delete_cover hDC hjW hBcov hBdisjC
  have htau_le : (N.minor D C).tau ≤ (insert j (B ∩ W)).card := tau_le_card_of_isCover hMcov
  have hcard_ins : (insert j (B ∩ W)).card ≤ 2 :=
    le_trans (Finset.card_insert_le _ _) (by omega)
  omega

/-! ### Theorem 5.4 (`thm:sharp-dc`) -/

/-! ### Modular Helpers for Theorem 5.4 (`thm:sharp-dc`) -/

private lemma sharp_dc_trace_len {r : ℕ} (hr : 4 ≤ r) {N : Clutter α}
    (hmin : N.minEdgeSize = r)
    {D C : Finset α} (hC : C ⊆ N.ground) (hDC : Disjoint D C) (hCeq2 : C.card = 2)
    (hDcov : N.minEdgesClutter.IsCover D)
    (hcovmin : ∀ v ∈ N.ground, ∃ e ∈ N.minEdges, v ∈ e)
    (d : ℕ) (hd3 : d = 3)
    (u v c_own c_miss : α) (huD : u ∈ D) (hvD : v ∈ D)
    (hDuv : D = {u, v}) (hCcm : C = {c_own, c_miss}) (hcm : c_own ≠ c_miss)
    (hmiss_u : ∀ e ∈ N.minEdges, u ∈ e → c_miss ∉ e)
    (hmiss_v : ∀ e ∈ N.minEdges, v ∈ e → c_own ∉ e)
    (R : Finset α) (hRtr : R ∈ N.privateOrdinaryTraces D C u)
    (hRcard : R.card = N.minPrivateTraceSize D C u)
    (hRhd : 0 < R.card → R.card + d ≤ r + 1)
    (hRpriv : ∀ e ∈ N.privateMinEdges D u, R ⊆ e) :
    let W := (N.minor D C).ground
    R.card = r - 2 ∧ R ⊆ W ∧
    insert u (insert c_own R) ∈ N.privateMinEdges D u ∧
    (∀ e ∈ N.privateMinEdges D u, ∃ w ∈ insert c_own (W \ R), e = insert u (insert w R)) := by
  classical
  dsimp only
  set M := N.minor D C
  set W := M.ground
  have hW_eq : W = N.ground \ (D ∪ C) := by
    ext z; simp only [W, M, Clutter.minor, Clutter.delete, Clutter.contract,
      Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun h => h.elim h2 h3⟩,
      fun ⟨h1, h2⟩ => ⟨⟨h1, fun h => h2 (Or.inl h)⟩, fun h => h2 (Or.inr h)⟩⟩
  -- Body from original htrace_len (skipping intro line)

  rcases Finset.mem_image.mp hRtr with ⟨eu, heu_priv, hReq⟩
  have hRsubW : R ⊆ W := by rw [← hReq, hW_eq]; exact Finset.inter_subset_right
  have heuE : eu ∈ N.edges := (Finset.mem_filter.mp heu_priv).1
  have heuD : eu ∩ D = {u} := (Finset.mem_filter.mp heu_priv).2
  have hu_eu : u ∈ eu := (Finset.mem_inter.mp (heuD.symm ▸ Finset.mem_singleton_self u)).1
  have heu_sub : eu ⊆ insert u (C ∪ R) := by
    intro z hz
    by_cases hzD : z ∈ D
    · have : z ∈ eu ∩ D := Finset.mem_inter.mpr ⟨hz, hzD⟩
      rw [heuD] at this; exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp this))
    · by_cases hzC : z ∈ C
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left R hzC)
      · refine Finset.mem_insert_of_mem (Finset.mem_union_right C ?_)
        rw [← hReq]; exact Finset.mem_inter.mpr ⟨hz, Finset.mem_sdiff.mpr
          ⟨N.subset_ground eu heuE hz, by simp [hzD, hzC]⟩⟩
  have heu_ge : r ≤ eu.card := hmin ▸ Clutter.minEdgeSize_le_card heuE
  have hR_ge : r - 2 ≤ R.card := by
    have h1 := Finset.card_le_card heu_sub
    have h2 := Finset.card_insert_le u (C ∪ R)
    have h3 := Finset.card_union_le C R
    by_contra hlt
    have hR_eq : R.card = r - 3 := by omega
    have heu_c : eu.card = r := by omega
    have heu_min : eu ∈ N.minEdges := Finset.mem_filter.mpr ⟨heuE, by rw [hmin, heu_c]⟩
    have hcm_nin : c_miss ∉ eu := hmiss_u eu heu_min hu_eu
    have heu_sub2 : eu ⊆ insert u (insert c_own R) := by
      intro z hz
      have h := heu_sub hz
      rcases Finset.mem_insert.mp h with rfl | hCR
      · exact Finset.mem_insert_self _ _
      · rcases Finset.mem_union.mp hCR with hzC | hzR
        · rw [hCcm] at hzC
          rcases Finset.mem_insert.mp hzC with rfl | hzm
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact False.elim (hcm_nin ((Finset.mem_singleton.mp hzm) ▸ hz))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzR)
    have h1' := Finset.card_le_card heu_sub2
    have h2' := Finset.card_insert_le u (insert c_own R)
    have h3' := Finset.card_insert_le c_own R
    omega
  have hR_eq : R.card = r - 2 := by
    have hle := hRhd (by omega)
    omega
  -- Every private min r-edge e at u has form insert u (insert w R)
  have hform : ∀ e ∈ N.privateMinEdges D u,
      ∃ w ∈ insert c_own (W \ R), e = insert u (insert w R) := by
    intro e he
    have hemin : e ∈ N.minEdges := (Finset.mem_filter.mp he).1
    have heE : e ∈ N.edges := (Finset.mem_filter.mp hemin).1
    have heD : e ∩ D = {u} := (Finset.mem_filter.mp he).2
    have hu_e : u ∈ e := (Finset.mem_inter.mp (heD.symm ▸ Finset.mem_singleton_self u)).1
    have hR_e : R ⊆ e := hRpriv e he
    have hu_nR : u ∉ R := fun h =>
      (Finset.mem_sdiff.mp (hW_eq ▸ hRsubW h)).2 (Finset.mem_union_left C huD)
    have hsub : insert u R ⊆ e := Finset.insert_subset_iff.mpr ⟨hu_e, hR_e⟩
    have hins_card : (insert u R).card = r - 1 := by
      rw [Finset.card_insert_of_notMem hu_nR, hR_eq]; omega
    have he_card : e.card = r := hmin ▸ (Finset.mem_filter.mp hemin).2
    have hsdiff_card : (e \ insert u R).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, he_card, hins_card]; omega
    rcases Finset.card_eq_one.mp hsdiff_card with ⟨w, hweq⟩
    have hw_mem : w ∈ e \ insert u R := hweq ▸ Finset.mem_singleton_self w
    rcases Finset.mem_sdiff.mp hw_mem with ⟨hwe, hwnuR⟩
    have hwnu : w ≠ u := fun h => hwnuR (h ▸ Finset.mem_insert_self u R)
    have hwnR : w ∉ R := fun h => hwnuR (Finset.mem_insert_of_mem h)
    have he_eq : e = insert u (insert w R) := by
      ext z; simp only [Finset.mem_insert]
      constructor
      · intro hze
        by_cases hzu : z = u
        · left; exact hzu
        · by_cases hzR : z ∈ R
          · right; right; exact hzR
          · right; left
            have : z ∈ e \ insert u R :=
              Finset.mem_sdiff.mpr ⟨hze, fun h => (Finset.mem_insert.mp h).elim hzu hzR⟩
            rw [hweq] at this; exact Finset.mem_singleton.mp this
      · rintro (rfl | rfl | hzR)
        · exact hu_e
        · exact hwe
        · exact hR_e hzR
    have hw_in : w ∈ insert c_own (W \ R) := by
      by_cases hwC : w ∈ C
      · rw [hCcm] at hwC
        rcases Finset.mem_insert.mp hwC with rfl | hwm
        · exact Finset.mem_insert_self _ _
        · exact False.elim (hmiss_u e hemin hu_e ((Finset.mem_singleton.mp hwm) ▸ hwe))
      · have hw_nD : w ∉ D := fun hwD =>
          hwnu (Finset.mem_singleton.mp (heD ▸ Finset.mem_inter.mpr ⟨hwe, hwD⟩))
        exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
          ⟨hW_eq ▸ Finset.mem_sdiff.mpr ⟨N.subset_ground e heE hwe, by simp [hw_nD, hwC]⟩, hwnR⟩)
    exact ⟨w, hw_in, he_eq⟩
  -- Special c_own has a u-private min r-edge, which must equal insert u (insert c_own R)
  have hown_priv : insert u (insert c_own R) ∈ N.privateMinEdges D u := by
    have hcownC : c_own ∈ C := hCcm ▸ Finset.mem_insert_self _ _
    rcases hcovmin c_own (hC hcownC) with ⟨e, hemin, hce⟩
    rcases hDcov.2 e hemin with ⟨w, hw⟩
    rcases Finset.mem_inter.mp hw with ⟨hwD, hwe⟩
    have hvn : v ∉ e := fun hve => hmiss_v e hemin hve hce
    have hwu : w = u := by
      rw [hDuv] at hwD
      rcases Finset.mem_insert.mp hwD with rfl | hwv
      · rfl
      · exact False.elim (hvn ((Finset.mem_singleton.mp hwv) ▸ hwe))
    have hepriv : e ∈ N.privateMinEdges D u := by
      refine Finset.mem_filter.mpr ⟨hemin, ?_⟩
      ext z; simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hze, hzD⟩
        rw [hDuv] at hzD
        rcases Finset.mem_insert.mp hzD with rfl | hzv
        · rfl
        · exact False.elim (hvn ((Finset.mem_singleton.mp hzv) ▸ hze))
      · rintro rfl; exact ⟨hwu ▸ hwe, huD⟩
    rcases hform e hepriv with ⟨w', hw'in, he_eq⟩
    have hw'_eq : w' = c_own := by
      rw [he_eq] at hce
      rcases Finset.mem_insert.mp hce with hc_u | hc'
      · exact False.elim (Finset.disjoint_left.mp hDC huD (hc_u ▸ hcownC))
      · rcases Finset.mem_insert.mp hc' with hc_w | hc_R
        · exact hc_w.symm
        · exact False.elim ((Finset.mem_sdiff.mp (hW_eq ▸ hRsubW hc_R)).2
            (Finset.mem_union_right D hcownC))
    rwa [he_eq, hw'_eq] at hepriv
  exact ⟨hR_eq, hRsubW, hown_priv, hform⟩

set_option maxHeartbeats 800000 in
private lemma sharp_dc_step1 (hL22 : Lemma22Poly α) {r : ℕ} (hr : 4 ≤ r) {N : Clutter α}
    (hmm : N.IsMinorMinimalNonRIdeal r) (hmin : N.minEdgeSize = r)
    {D C : Finset α} (hD : D ⊆ N.ground) (hC : C ⊆ N.ground) (hDC : Disjoint D C)
    (hMleh : (N.minor D C).HasLehmanCore)
    (hq_eq : (N.minor D C).minEdgeSize = r + 1)
    (hm4 : (N.minor D C).ground.card = 4 * r + 1)
    (u v c_own c_miss : α) (huD : u ∈ D) (hvD : v ∈ D) (huv : u ≠ v)
    (hDuv : D = {u, v}) (hCcm : C = {c_own, c_miss}) (hcm : c_own ≠ c_miss)
    (hmiss_u : ∀ e ∈ N.minEdges, u ∈ e → c_miss ∉ e)
    (R : Finset α) (hRcard : R.card = r - 2) (hRsubW : R ⊆ (N.minor D C).ground)
    (hRdisp : ∀ S ∈ N.privateOrdinaryTraces D C u, S.card < r + 1 → R ⊆ S)
    (he_own : insert u (insert c_own R) ∈ N.privateMinEdges D u)
    (hform_u : ∀ e ∈ N.privateMinEdges D u,
      ∃ w ∈ insert c_own ((N.minor D C).ground \ R), e = insert u (insert w R)) :
    (((N.minor D C).ground \ R).filter (fun w => insert u (insert w R) ∈ N.privateMinEdges D u)).card ≤ 3 := by
  classical
  set M := N.minor D C
  set W := M.ground
  set m := W.card
  have hW_eq : W = N.ground \ (D ∪ C) := by
    ext z; simp only [W, M, Clutter.minor, Clutter.delete, Clutter.contract,
      Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun h => h.elim h2 h3⟩,
      fun ⟨h1, h2⟩ => ⟨⟨h1, fun h => h2 (Or.inl h)⟩, fun h => h2 (Or.inr h)⟩⟩
  have ⟨_, _, _, hmat⟩ := lehman_core_bounds hMleh

  set Uu := (W \ R).filter (fun w => insert u (insert w R) ∈ N.privateMinEdges D u)
  set N1 := N.minor {v} {c_miss}
  have hvG : v ∈ N.ground := hD hvD
  have hcmG : c_miss ∈ N.ground := hC (hCcm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hv_ncm : v ≠ c_miss := fun h =>
    Finset.disjoint_left.mp hDC hvD (h ▸ hCcm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hN1_ri : N1.IsRIdeal r := hmm.2 {v} {c_miss}
    (Finset.singleton_subset_iff.mpr hvG) (Finset.singleton_subset_iff.mpr hcmG)
    (Finset.disjoint_singleton.mpr hv_ncm) (by simp)
  have hu_nR : u ∉ R := fun h =>
    (Finset.mem_sdiff.mp (hW_eq ▸ hRsubW h)).2 (Finset.mem_union_left C huD)
  have hcown_nR : c_own ∉ R := fun h =>
    (Finset.mem_sdiff.mp (hW_eq ▸ hRsubW h)).2
      (Finset.mem_union_right D (hCcm ▸ Finset.mem_insert_self _ _))
  have hu_ncown : u ≠ c_own := fun h =>
    Finset.disjoint_left.mp hDC huD (h ▸ hCcm ▸ Finset.mem_insert_self _ _)
  have hcm_nin_own : c_miss ∉ insert u (insert c_own R) := by
    intro h
    rcases Finset.mem_insert.mp h with h1 | h2
    · exact Finset.disjoint_left.mp hDC huD
        (h1.symm ▸ hCcm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · rcases Finset.mem_insert.mp h2 with h3 | h4
      · exact hcm h3.symm
      · exact (Finset.mem_sdiff.mp (hW_eq ▸ hRsubW h4)).2
          (Finset.mem_union_right D (hCcm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  -- Every edge of N1 has size ≥ r, and every size-r edge has form insert u (insert w R)
  set U'u := (W \ R).filter (fun w => insert u (insert w R) ∈ N1.edges)
  have hN1_edges : ∀ e ∈ N1.edges, r ≤ e.card ∧
      (e.card = r → ∃ w ∈ insert c_own U'u, e = insert u (insert w R)) := by
    intro e he
    rcases (Clutter.mem_minimalize.mp he).1 |> Finset.mem_image.mp with ⟨g, hgdel, rfl⟩
    rcases Finset.mem_filter.mp hgdel with ⟨hgE, hgv⟩
    have hv_ng : v ∉ g := Finset.disjoint_singleton_right.mp hgv
    by_cases hug : u ∈ g
    · -- g is u-private!
      have hgpriv : g ∈ N.privateEdges D u := by
        refine Finset.mem_filter.mpr ⟨hgE, ?_⟩
        ext z; simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨hzg, hzD⟩
          rw [hDuv] at hzD
          rcases Finset.mem_insert.mp hzD with rfl | hzv
          · rfl
          · exact False.elim (hv_ng ((Finset.mem_singleton.mp hzv) ▸ hzg))
        · rintro rfl; exact ⟨hug, huD⟩
      by_cases hcmg : c_miss ∈ g
      · -- Since u ∈ g and c_miss ∈ g, g is NOT a min r-edge, so g.card ≥ r + 1
        have hg_ge : r + 1 ≤ g.card := by
          have hge0 : r ≤ g.card := hmin ▸ Clutter.minEdgeSize_le_card hgE
          by_contra hlt
          have hgc : g.card = r := by omega
          exact hmiss_u g (Finset.mem_filter.mpr ⟨hgE, by rw [hmin, hgc]⟩) hug hcmg
        have hge_sdiff : r ≤ (g \ {c_miss}).card := by
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hcmg),
            Finset.card_singleton]; omega
        refine ⟨hge_sdiff, fun hcard_eq => ?_⟩
        have hg_card : g.card = r + 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hcmg),
            Finset.card_singleton] at hcard_eq; omega
        set Sg := g ∩ (N.ground \ (D ∪ C))
        have hSg_tr : Sg ∈ N.privateOrdinaryTraces D C u :=
          Finset.mem_image.mpr ⟨g, hgpriv, rfl⟩
        have hSg_sub : Sg ⊆ (g.erase u).erase c_miss := fun z hz => by
          rcases Finset.mem_inter.mp hz with ⟨hzg, hzW⟩
          have hnot := (Finset.mem_sdiff.mp hzW).2
          exact Finset.mem_erase.mpr ⟨fun h => hnot (Finset.mem_union_right D
            (h ▸ hCcm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))),
            Finset.mem_erase.mpr ⟨fun h => hnot (Finset.mem_union_left C (h ▸ huD)), hzg⟩⟩
        have hcm_ne_u : c_miss ≠ u := fun h =>
          Finset.disjoint_left.mp hDC huD
            (h ▸ hCcm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hSg_lt : Sg.card < r + 1 := by
          have h1 := Finset.card_le_card hSg_sub
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hcm_ne_u, hcmg⟩),
            Finset.card_erase_of_mem hug, hg_card] at h1
          omega
        have hR_sub_Sg : R ⊆ Sg := hRdisp Sg hSg_tr hSg_lt
        have hR_sub_g : R ⊆ g := Finset.Subset.trans hR_sub_Sg Finset.inter_subset_left
        -- c_own ∉ g (else g strictly contains insert u (insert c_own R), violating N.antichain)
        have hcown_ng : c_own ∉ g := by
          intro hcog
          have hsub_e : insert u (insert c_own R) ⊆ g :=
            Finset.insert_subset_iff.mpr ⟨hug, Finset.insert_subset_iff.mpr ⟨hcog, hR_sub_g⟩⟩
          have heq := N.antichain _ (Finset.mem_filter.mp (Finset.mem_filter.mp he_own).1).1 g hgE hsub_e
          exact hcm_nin_own (heq.symm ▸ hcmg)
        -- Hence g \ {c_miss} = insert u Sg and Sg = insert w R for some w ∈ W \ R
        have hg_eq : g \ {c_miss} = insert u Sg := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert,
            Sg, Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hzg, hznm⟩
            by_cases hzu : z = u
            · left; exact hzu
            · right; refine ⟨hzg, N.subset_ground g hgE hzg, ?_⟩
              rintro (hzD | hzC)
              · rw [hDuv] at hzD
                rcases Finset.mem_insert.mp hzD with rfl | hzv
                · exact hzu rfl
                · exact hv_ng ((Finset.mem_singleton.mp hzv) ▸ hzg)
              · rw [hCcm] at hzC
                rcases Finset.mem_insert.mp hzC with rfl | hzm
                · exact hcown_ng hzg
                · exact hznm (Finset.mem_singleton.mp hzm)
          · rintro (rfl | ⟨hzg, _, hnot⟩)
            · exact ⟨hug, hcm_ne_u.symm⟩
            · exact ⟨hzg, fun h => hnot (Or.inr
                (h ▸ hCcm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
        have hu_nSg : u ∉ Sg := fun h =>
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2 (Finset.mem_union_left C huD)
        have hSg_card : Sg.card = r - 1 := by
          rw [hg_eq, Finset.card_insert_of_notMem hu_nSg] at hcard_eq; omega
        have hsdiff1 : (Sg \ R).card = 1 := by
          rw [Finset.card_sdiff_of_subset hR_sub_Sg, hSg_card, hRcard]; omega
        rcases Finset.card_eq_one.mp hsdiff1 with ⟨w, hweq⟩
        have hw_mem := hweq ▸ Finset.mem_singleton_self w
        rcases Finset.mem_sdiff.mp hw_mem with ⟨hwSg, hwnR⟩
        have hSg_eq : Sg = insert w R := by
          ext z; simp only [Finset.mem_insert]
          constructor
          · intro hzSg
            by_cases hzR : z ∈ R
            · right; exact hzR
            · left; have : z ∈ Sg \ R := Finset.mem_sdiff.mpr ⟨hzSg, hzR⟩
              rw [hweq] at this; exact Finset.mem_singleton.mp this
          · rintro (rfl | hzR); exacts [hwSg, hR_sub_Sg hzR]
        have he_eq : g \ {c_miss} = insert u (insert w R) := by rw [hg_eq, hSg_eq]
        have hwW : w ∈ W := hW_eq ▸ (Finset.mem_inter.mp hwSg).2
        have hwU' : w ∈ U'u := Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hwW, hwnR⟩, he_eq ▸ he⟩
        exact ⟨w, Finset.mem_insert_of_mem hwU', he_eq⟩
      · -- c_miss ∉ g: g \ {c_miss} = g
        have hgeq : g \ {c_miss} = g := by
          rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hcmg]
        have hge : r ≤ (g \ {c_miss}).card := by
          rw [hgeq]; exact hmin ▸ Clutter.minEdgeSize_le_card hgE
        refine ⟨hge, fun hcard_eq => ?_⟩
        rw [hgeq] at hcard_eq
        have hgpriv_min : g ∈ N.privateMinEdges D u :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hgE, by rw [hmin, hcard_eq]⟩,
            (Finset.mem_filter.mp hgpriv).2⟩
        rcases hform_u g hgpriv_min with ⟨w, hwin, hge_eq⟩
        refine ⟨w, ?_, by rw [hgeq, hge_eq]⟩
        rcases Finset.mem_insert.mp hwin with rfl | hwWR
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hwWR, by rwa [hgeq, hge_eq] at he⟩)
    · -- u ∉ g and v ∉ g, so g avoids D, giving an M-edge ⊆ g \ C of size ≥ r + 1
      have hgD : Disjoint g D := by
        rw [Finset.disjoint_left]; intro z hzg hzD
        rw [hDuv] at hzD
        rcases Finset.mem_insert.mp hzD with rfl | hzv
        · exact hug hzg
        · exact hv_ng ((Finset.mem_singleton.mp hzv) ▸ hzg)
      have hgdelD : g ∈ (N.delete D).edges := Finset.mem_filter.mpr ⟨hgE, hgD⟩
      rcases Clutter.exists_minimalize_subset (S := (N.delete D).edges.image (fun f => f \ C))
        (Finset.mem_image.mpr ⟨g, hgdelD, rfl⟩) with ⟨e', he'M, he'sub⟩
      have hge1 : r + 1 ≤ e'.card := hq_eq ▸ Clutter.minEdgeSize_le_card he'M
      have hsub2 : g \ C ⊆ g \ {c_miss} := Finset.sdiff_subset_sdiff (Finset.Subset.refl g)
        (Finset.singleton_subset_iff.mpr (hCcm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have hge2 : r + 1 ≤ (g \ {c_miss}).card :=
        le_trans hge1 (le_trans (Finset.card_le_card he'sub) (Finset.card_le_card hsub2))
      exact ⟨by omega, fun hc => by omega⟩
  -- Every edge of form insert u (insert w R) (w ∈ insert c_own Uu) is in N1.edges!
  have he_own_N1 : insert u (insert c_own R) ∈ N1.edges := by
    have heE := (Finset.mem_filter.mp (Finset.mem_filter.mp he_own).1).1
    have hv_ne : v ∉ insert u (insert c_own R) := fun hv => by
      have : v ∈ insert u (insert c_own R) ∩ D := Finset.mem_inter.mpr ⟨hv, hvD⟩
      rw [(Finset.mem_filter.mp he_own).2] at this
      exact huv (Finset.mem_singleton.mp this).symm
    have hdel : insert u (insert c_own R) ∈ (N.delete {v}).edges :=
      Finset.mem_filter.mpr ⟨heE, Finset.disjoint_singleton_right.mpr hv_ne⟩
    have hsd : insert u (insert c_own R) \ {c_miss} = insert u (insert c_own R) := by
      rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hcm_nin_own]
    rcases Clutter.exists_minimalize_subset (S := (N.delete {v}).edges.image (fun f => f \ {c_miss}))
      (Finset.mem_image.mpr ⟨insert u (insert c_own R), hdel, hsd⟩) with ⟨e', he'N1, he'sub⟩
    have hge := (hN1_edges e' he'N1).1
    have hcard : (insert u (insert c_own R)).card = r :=
      hmin ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp he_own).1).2
    have heq := Finset.eq_of_subset_of_card_le he'sub (by omega)
    rwa [heq] at he'N1
  have hUu_sub : Uu ⊆ U'u := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwWR, hpriv⟩
    refine Finset.mem_filter.mpr ⟨hwWR, ?_⟩
    have heE := (Finset.mem_filter.mp (Finset.mem_filter.mp hpriv).1).1
    have hv_ne : v ∉ insert u (insert w R) := fun hv => by
      have : v ∈ insert u (insert w R) ∩ D := Finset.mem_inter.mpr ⟨hv, hvD⟩
      rw [(Finset.mem_filter.mp hpriv).2] at this
      exact huv (Finset.mem_singleton.mp this).symm
    have hcm_ne : c_miss ∉ insert u (insert w R) :=
      hmiss_u _ (Finset.mem_filter.mp hpriv).1 (Finset.mem_insert_self _ _)
    have hdel : insert u (insert w R) ∈ (N.delete {v}).edges :=
      Finset.mem_filter.mpr ⟨heE, Finset.disjoint_singleton_right.mpr hv_ne⟩
    have hsd : insert u (insert w R) \ {c_miss} = insert u (insert w R) := by
      rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hcm_ne]
    rcases Clutter.exists_minimalize_subset (S := (N.delete {v}).edges.image (fun f => f \ {c_miss}))
      (Finset.mem_image.mpr ⟨insert u (insert w R), hdel, hsd⟩) with ⟨e', he'N1, he'sub⟩
    have hge := (hN1_edges e' he'N1).1
    have hcard : (insert u (insert w R)).card = r :=
      hmin ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hpriv).1).2
    have heq := Finset.eq_of_subset_of_card_le he'sub (by omega)
    rwa [heq] at he'N1
  -- Helper: for any edge e ∈ M.minEdges, show (e ∩ U'u).card ≤ 1!
  have hU'u_inter_le1 : ∀ A ∈ M.minEdges, (A ∩ U'u).card ≤ 1 := by
    intro A hAmin
    have hAM : A ∈ M.edges := (Finset.mem_filter.mp hAmin).1
    have hAcard : A.card = r + 1 := hq_eq ▸ (Finset.mem_filter.mp hAmin).2
    have hAsubW : A ⊆ W := M.subset_ground A hAM
    -- Lift A to g ∈ N.edges disjoint from D with g \ C = A
    rcases (Clutter.mem_minimalize.mp hAM).1 |> Finset.mem_image.mp with ⟨g, hgdel, hAg⟩
    rcases Finset.mem_filter.mp hgdel with ⟨hgE, hgD⟩
    have hv_ng : v ∉ g := Finset.disjoint_right.mp hgD hvD
    have hg_delv : g ∈ (N.delete {v}).edges :=
      Finset.mem_filter.mpr ⟨hgE, Finset.disjoint_singleton_right.mpr hv_ng⟩
    rcases Clutter.exists_minimalize_subset (S := (N.delete {v}).edges.image (fun f => f \ {c_miss}))
      (Finset.mem_image.mpr ⟨g, hg_delv, rfl⟩) with ⟨e1, he1N1, he1sub⟩
    have he1_sub_cA : e1 ⊆ insert c_own A := by
      intro z hz
      have hzg := he1sub hz
      rcases Finset.mem_sdiff.mp hzg with ⟨hzg', hznm⟩
      by_cases hzc : z = c_own
      · exact hzc ▸ Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem ?_
        rw [← hAg]; refine Finset.mem_sdiff.mpr ⟨hzg', ?_⟩
        rw [hCcm]; intro h
        rcases Finset.mem_insert.mp h with rfl | hzm
        · exact hzc rfl
        · exact hznm hzm
    -- Helper: given a clutter H where e_own and all insert u (insert w R) (w ∈ U'u) are tight r-edges,
    -- and an edge eH ⊆ insert c_own S (S ⊆ W), then r - 1 ≤ (S \ U'u).card!
    have hpack_bound : ∀ (H : Clutter α) (S : Finset α),
        H.IsRIdeal r → (∀ e ∈ H.edges, r ≤ e.card) →
        insert u (insert c_own R) ∈ H.edges →
        (∀ w ∈ U'u, insert u (insert w R) ∈ H.edges) →
        (∃ eH ∈ H.edges, eH ⊆ insert c_own S) →
        r - 1 ≤ (S \ U'u).card := by
      intro H S hHri hHge hownH hU'H ⟨eH, heH, heHsub⟩
      have hown_card : (insert u (insert c_own R)).card = r := by
        rw [Finset.card_insert_of_notMem (by simp [hu_ncown, hu_nR]),
          Finset.card_insert_of_notMem hcown_nR, hRcard]; omega
      rcases unit_rIdeal_packing hL22 (by omega) ⟨_, hownH⟩ hHge hHri with
        ⟨t, μ, hμ, hsum1, hdom⟩
      have hown_t := packing_tight_unit (by omega) hμ hsum1 hdom hownH hown_card
      -- On every B ∈ t, w ∈ B ↔ c_own ∈ B for all w ∈ U'u
      have hcoinc : ∀ B ∈ t, ∀ w ∈ U'u, w ∈ B ↔ c_own ∈ B := by
        intro B hBt w hw
        have hwWR := (Finset.mem_filter.mp hw).1
        have hwW : w ∈ W := (Finset.mem_sdiff.mp hwWR).1
        have hwnR : w ∉ R := (Finset.mem_sdiff.mp hwWR).2
        have hu_nw : u ≠ w := fun h =>
          (Finset.mem_sdiff.mp (hW_eq ▸ hwW)).2 (Finset.mem_union_left C (h ▸ huD))
        have hwcard : (insert u (insert w R)).card = r := by
          rw [Finset.card_insert_of_notMem (by simp [hu_nw, hu_nR]),
            Finset.card_insert_of_notMem hwnR, hRcard]; omega
        have hwt := (packing_tight_unit (by omega) hμ hsum1 hdom (hU'H w hw) hwcard).1 B hBt
        have hot := hown_t.1 B hBt
        have hspl : ∀ z : α, z ∉ insert u R →
            (B ∩ insert z (insert u R)).card =
              (B ∩ insert u R).card + if z ∈ B then 1 else 0 := by
          intro z hzn
          by_cases hzB : z ∈ B
          · rw [if_pos hzB]
            have : B ∩ insert z (insert u R) = insert z (B ∩ insert u R) := by
              ext q; simp only [Finset.mem_inter, Finset.mem_insert]
              exact ⟨fun ⟨hqB, h⟩ => h.elim Or.inl (fun h' => Or.inr ⟨hqB, h'⟩),
                fun h => h.elim (fun hq => ⟨hq ▸ hzB, Or.inl hq⟩) (fun ⟨hqB, h'⟩ => ⟨hqB, Or.inr h'⟩)⟩
            rw [this, Finset.card_insert_of_notMem (fun h => hzn (Finset.mem_inter.mp h).2)]
          · rw [if_neg hzB, add_zero]
            congr 1; ext q; simp only [Finset.mem_inter, Finset.mem_insert]
            exact ⟨fun ⟨hqB, h⟩ => ⟨hqB, h.elim (fun hq => False.elim (hzB (hq ▸ hqB))) id⟩,
              fun ⟨hqB, h⟩ => ⟨hqB, Or.inr h⟩⟩
        have hcomm1 : insert u (insert w R) = insert w (insert u R) := Finset.insert_comm u w R
        have hcomm2 : insert u (insert c_own R) = insert c_own (insert u R) := Finset.insert_comm u c_own R
        rw [hcomm1, hspl w (by simp [hu_nw.symm, hwnR])] at hwt
        rw [hcomm2, hspl c_own (by simp [hu_ncown.symm, hcown_nR])] at hot
        by_cases hwB : w ∈ B <;> by_cases hcB : c_own ∈ B
        · simp [hwB, hcB]
        · simp only [hwB, hcB, ↓reduceIte, add_zero] at hwt hot; omega
        · simp only [hwB, hcB, ↓reduceIte, add_zero] at hwt hot; omega
        · simp [hwB, hcB]
      -- Sum over t_off := t.filter (c_own ∉ ·)
      set t_off := t.filter (fun B => c_own ∉ B)
      have hoff_mass : ∑ B ∈ t_off, μ B = 1 - 1 / (r : ℝ) := by
        have hsat := hown_t.2 c_own (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        have hpart : ∑ B ∈ t, μ B =
            (∑ B ∈ t, if c_own ∈ B then μ B else 0) + ∑ B ∈ t_off, μ B := by
          rw [Finset.sum_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun B _ => by split_ifs <;> ring
        linarith
      have hoff_le : ∑ B ∈ t_off, μ B ≤ ((S \ U'u).card : ℝ) / (r : ℝ) := by
        have h1 : ∑ B ∈ t_off, μ B ≤ ∑ B ∈ t_off, ∑ z ∈ S \ U'u, if z ∈ B then μ B else 0 := by
          refine Finset.sum_le_sum fun B hB => ?_
          have hBt := (Finset.mem_filter.mp hB).1
          have hnc := (Finset.mem_filter.mp hB).2
          rcases (hμ B hBt).1.1.2 eH heH with ⟨z, hz⟩
          rcases Finset.mem_inter.mp hz with ⟨hzB, hzeH⟩
          have hzSU : z ∈ S \ U'u := by
            have hz_cS := heHsub hzeH
            rcases Finset.mem_insert.mp hz_cS with rfl | hzS
            · exact False.elim (hnc hzB)
            · exact Finset.mem_sdiff.mpr ⟨hzS, fun hzU => hnc ((hcoinc B hBt z hzU).mp hzB)⟩
          have hterm : (if z ∈ B then μ B else 0) = μ B := if_pos hzB
          calc μ B = (if z ∈ B then μ B else 0) := hterm.symm
            _ ≤ ∑ q ∈ S \ U'u, if q ∈ B then μ B else 0 :=
                Finset.single_le_sum (f := fun q => if q ∈ B then μ B else 0)
                  (fun q _ => by split_ifs; exact le_of_lt (hμ B hBt).2; exact le_refl 0) hzSU
        have h2 : (∑ B ∈ t_off, ∑ z ∈ S \ U'u, if z ∈ B then μ B else 0) ≤
            ∑ z ∈ S \ U'u, (1 / (r : ℝ)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun z _ => ?_
          by_cases hzH : z ∈ H.ground
          · calc (∑ B ∈ t_off, if z ∈ B then μ B else 0)
                ≤ ∑ B ∈ t, if z ∈ B then μ B else 0 :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    (fun B hBt _ => by split_ifs; exact le_of_lt (hμ B hBt).2; exact le_refl 0)
              _ ≤ 1 / (r : ℝ) := hdom z hzH
          · have hzero : (∑ B ∈ t_off, if z ∈ B then μ B else 0) = 0 :=
              Finset.sum_eq_zero fun B hB => ite_eq_right_iff.mpr fun hzB =>
                False.elim (hzH ((hμ B (Finset.mem_filter.mp hB).1).1.1.1 hzB))
            rw [hzero]; positivity
        have h3 : (∑ _z ∈ S \ U'u, (1 / (r : ℝ))) = ((S \ U'u).card : ℝ) / (r : ℝ) := by
          simp [div_eq_mul_inv]
        linarith
      have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have hmul : (r : ℝ) * (1 - 1 / (r : ℝ)) ≤ (r : ℝ) * (((S \ U'u).card : ℝ) / (r : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hrpos)
      have hrne : (r : ℝ) ≠ 0 := ne_of_gt hrpos
      have hlhs : (r : ℝ) * (1 - 1 / (r : ℝ)) = (r : ℝ) - 1 := by
        rw [mul_sub, mul_one, mul_one_div_cancel hrne]
      have hrhs : (r : ℝ) * (((S \ U'u).card : ℝ) / (r : ℝ)) = ((S \ U'u).card : ℝ) :=
        mul_div_cancel₀ _ hrne
      have hreal : (r : ℝ) - 1 ≤ ((S \ U'u).card : ℝ) := by linarith
      have hreal' : ((r - 1 : ℕ) : ℝ) ≤ ((S \ U'u).card : ℝ) := by
        rw [Nat.cast_sub (by omega)]; simpa using hreal
      exact_mod_cast hreal'
    -- First apply hpack_bound on N1 with S = A → (A ∩ U'u).card ≤ 2
    have hstep1a : r - 1 ≤ (A \ U'u).card :=
      hpack_bound N1 A hN1_ri (fun e he => (hN1_edges e he).1) he_own_N1
        (fun w hw => (Finset.mem_filter.mp hw).2) ⟨e1, he1N1, he1_sub_cA⟩
    have hAU_le2 : (A ∩ U'u).card ≤ 2 := by
      have := Finset.card_sdiff_add_card_inter A U'u
      omega
    -- Pick j ∈ A \ (R ∪ U'u)
    have hj_ex : (A \ (R ∪ U'u)).Nonempty := by
      have hsub : A ∩ (R ∪ U'u) ⊆ R ∪ (A ∩ U'u) := by
        intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzA, hzRU⟩
        rcases Finset.mem_union.mp hzRU with hzR | hzU
        · exact Finset.mem_union_left _ hzR
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hzA, hzU⟩)
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le R (A ∩ U'u)
      have h3 := Finset.card_sdiff_add_card_inter A (R ∪ U'u)
      exact Finset.card_pos.mp (by omega)
    rcases hj_ex with ⟨j, hj_mem⟩
    rcases Finset.mem_sdiff.mp hj_mem with ⟨hjA, hjnRU⟩
    have hjW : j ∈ W := hAsubW hjA
    have hj_nR : j ∉ R := fun h => hjnRU (Finset.mem_union_left _ h)
    have hj_nU' : j ∉ U'u := fun h => hjnRU (Finset.mem_union_right _ h)
    have hj_nu : j ≠ u := fun h =>
      (Finset.mem_sdiff.mp (hW_eq ▸ hjW)).2 (Finset.mem_union_left C (h ▸ huD))
    have hj_ncown : j ≠ c_own := fun h =>
      (Finset.mem_sdiff.mp (hW_eq ▸ hjW)).2
        (Finset.mem_union_right D (h ▸ hCcm ▸ Finset.mem_insert_self _ _))
    have hj_nv : j ≠ v := fun h =>
      (Finset.mem_sdiff.mp (hW_eq ▸ hjW)).2 (Finset.mem_union_left C (h ▸ hvD))
    have hj_ncm : j ≠ c_miss := fun h =>
      (Finset.mem_sdiff.mp (hW_eq ▸ hjW)).2
        (Finset.mem_union_right D (h ▸ hCcm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    -- Form N2 := N1.contract {j} = N.minor {v} {c_miss, j}, which is r-ideal!
    set N2 := N1.contract {j}
    have hN2_ri : N2.IsRIdeal r := by
      have heq : N2 = N.minor {v} ({c_miss} ∪ {j}) := by
        simp only [N2, N1, Clutter.minor, Clutter.contract_contract]
      rw [heq]
      exact hmm.2 {v} ({c_miss} ∪ {j})
        (Finset.singleton_subset_iff.mpr hvG)
        (Finset.union_subset (Finset.singleton_subset_iff.mpr hcmG)
          (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp (hW_eq ▸ hjW)).1))
        (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton.mpr hv_ncm,
          Finset.disjoint_singleton.mpr hj_nv.symm⟩)
        (by simp)
    -- Every edge of N2 has size ≥ r (because j lies in NO size-r edge of N1)
    have hj_no_r : ∀ e ∈ N1.edges, e.card = r → j ∉ e := by
      intro e he hcard hje
      rcases (hN1_edges e he).2 hcard with ⟨w, hwin, rfl⟩
      rcases Finset.mem_insert.mp hje with rfl | hj2
      · exact hj_nu rfl
      · rcases Finset.mem_insert.mp hj2 with rfl | hjR
        · rcases Finset.mem_insert.mp hwin with h | h
          · exact hj_ncown h
          · exact hj_nU' h
        · exact hj_nR hjR
    have hN2_ge : ∀ e ∈ N2.edges, r ≤ e.card := by
      intro e he
      rcases (Clutter.mem_minimalize.mp he).1 |> Finset.mem_image.mp with ⟨f, hfN1, rfl⟩
      have hge := (hN1_edges f hfN1).1
      by_cases hjf : j ∈ f
      · have hgt : r + 1 ≤ f.card := by
          by_contra hle
          exact hj_no_r f hfN1 (by omega) hjf
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hjf),
          Finset.card_singleton]; omega
      · rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hjf]; exact hge
    -- Every size-r edge of N1 survives in N2
    have hN1_to_N2 : ∀ f ∈ N1.edges, f.card = r → f ∈ N2.edges := by
      intro f hf hcard
      have hjn : j ∉ f := hj_no_r f hf hcard
      have hsd : f \ {j} = f := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hjn]
      rcases Clutter.exists_minimalize_subset (S := N1.edges.image (fun e => e \ {j}))
        (Finset.mem_image.mpr ⟨f, hf, hsd⟩) with ⟨e', he'N2, he'sub⟩
      have heq := Finset.eq_of_subset_of_card_le he'sub (by have := hN2_ge e' he'N2; omega)
      rwa [heq] at he'N2
    have he_own_N2 : insert u (insert c_own R) ∈ N2.edges :=
      hN1_to_N2 _ he_own_N1 (by
        rw [Finset.card_insert_of_notMem (by simp [hu_ncown, hu_nR]),
          Finset.card_insert_of_notMem hcown_nR, hRcard]; omega)
    have hU'u_N2 : ∀ w ∈ U'u, insert u (insert w R) ∈ N2.edges := by
      intro w hw
      have hwWR := (Finset.mem_filter.mp hw).1
      have hwW : w ∈ W := (Finset.mem_sdiff.mp hwWR).1
      have hwnR : w ∉ R := (Finset.mem_sdiff.mp hwWR).2
      have hu_nw : u ≠ w := fun h =>
        (Finset.mem_sdiff.mp (hW_eq ▸ hwW)).2 (Finset.mem_union_left C (h ▸ huD))
      exact hN1_to_N2 _ (Finset.mem_filter.mp hw).2 (by
        rw [Finset.card_insert_of_notMem (by simp [hu_nw, hu_nR]),
          Finset.card_insert_of_notMem hwnR, hRcard]; omega)
    rcases Clutter.exists_minimalize_subset (S := N1.edges.image (fun e => e \ {j}))
      (Finset.mem_image.mpr ⟨e1, he1N1, rfl⟩) with ⟨e2, he2N2, he2sub⟩
    have he2_sub : e2 ⊆ insert c_own (A.erase j) := by
      intro z hz
      rcases Finset.mem_sdiff.mp (he2sub hz) with ⟨hze1, hznj⟩
      rcases Finset.mem_insert.mp (he1_sub_cA hze1) with rfl | hzA
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Finset.notMem_singleton.mp hznj, hzA⟩)
    have hstep1b : r - 1 ≤ (A.erase j \ U'u).card :=
      hpack_bound N2 (A.erase j) hN2_ri hN2_ge he_own_N2 hU'u_N2 ⟨e2, he2N2, he2_sub⟩
    have hsd_eq : A.erase j \ U'u = (A \ U'u).erase j := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    have hj_in_sd : j ∈ A \ U'u := Finset.mem_sdiff.mpr ⟨hjA, hj_nU'⟩
    rw [hsd_eq, Finset.card_erase_of_mem hj_in_sd] at hstep1b
    have hsplit := Finset.card_sdiff_add_card_inter A U'u
    omega
  -- Double-count pairs (i, w) with i : Fin m, w ∈ A i ∩ U'u
  rcases hMleh with ⟨_, _, _, _, _, _, A0, B0, hA0, hA0inj, hB0, hB0inj, hAB0⟩
  have hdeg := (hmat A0 B0 hA0 hA0inj hB0 hB0inj hAB0).1
  have hdouble : (r + 1) * U'u.card = ∑ i : Fin m, (A0 i ∩ U'u).card := by
    calc (r + 1) * U'u.card
        = ∑ w ∈ U'u, (Finset.univ.filter (fun i : Fin m => w ∈ A0 i)).card := by
          rw [Finset.sum_congr rfl fun w hw => by
            rw [hdeg w (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).1, hq_eq]]
          simp [mul_comm]
      _ = ∑ w ∈ U'u, ∑ i : Fin m, if w ∈ A0 i then 1 else 0 := by
          refine Finset.sum_congr rfl fun w _ => by rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ i : Fin m, ∑ w ∈ U'u, if w ∈ A0 i then 1 else 0 := Finset.sum_comm
      _ = ∑ i : Fin m, (A0 i ∩ U'u).card := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext w
          simp [Finset.mem_inter, and_comm]
  have hsum_le : ∑ i : Fin m, (A0 i ∩ U'u).card ≤ m := by
    calc ∑ i : Fin m, (A0 i ∩ U'u).card
        ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ => hU'u_inter_le1 (A0 i) (hA0 i)
      _ = m := by simp
  have hU'u_le3 : U'u.card ≤ 3 := by
    have hmul_le : (r + 1) * U'u.card ≤ 4 * r + 1 := by omega
    by_contra hgt
    have h4 : 4 ≤ U'u.card := by omega
    have : (r + 1) * 4 ≤ (r + 1) * U'u.card := Nat.mul_le_mul_left (r + 1) h4
    omega
  exact le_trans (Finset.card_le_card hUu_sub) hU'u_le3

set_option maxHeartbeats 800000 in
private lemma sharp_dc_delZ_props {r : ℕ} (hr : 4 ≤ r) {N : Clutter α}
    (hmin : N.minEdgeSize = r)
    {D C : Finset α} (hDC : Disjoint D C)
    {a b x y : α} (hab : a ≠ b) (haD : a ∈ D) (hbD : b ∈ D)
    (hCeq : C = {x, y}) (hxC : x ∈ C) (hyC : y ∈ C) (ha_nx : a ≠ x) (hb_ny : b ≠ y)
    (hs4 : (N.minor D C).tau = 4)
    {P Q : Finset α} (hP_subW : P ⊆ (N.minor D C).ground) (hQ_subW : Q ⊆ (N.minor D C).ground)
    (he_ax_priv : insert a (insert x P) ∈ N.privateMinEdges D a)
    (he_by_priv : insert b (insert y Q) ∈ N.privateMinEdges D b)
    (hZ_joint : ∀ z ∈ (N.minor D C).ground \
        (P ∪ Q ∪ (((N.minor D C).ground \ P).filter (fun w => insert a (insert w P) ∈ N.privateMinEdges D a)) ∪
          (((N.minor D C).ground \ Q).filter (fun w => insert b (insert w Q) ∈ N.privateMinEdges D b))),
      ∀ e ∈ N.minEdgeStar z, a ∈ e ∧ b ∈ e)
    (j : α)
    (hjZ : j ∈ (N.minor D C).ground \
        (P ∪ Q ∪ (((N.minor D C).ground \ P).filter (fun w => insert a (insert w P) ∈ N.privateMinEdges D a)) ∪
          (((N.minor D C).ground \ Q).filter (fun w => insert b (insert w Q) ∈ N.privateMinEdges D b))))
    (t : Finset (Finset α)) (μ : Finset α → ℝ)
    (hμ : ∀ B ∈ t, (N.delete {j}).IsMinCover B ∧ 0 < μ B)
    (hsum1 : ∑ B ∈ t, μ B = 1)
    (hdom : ∀ v ∈ (N.delete {j}).ground, (∑ B ∈ t, if v ∈ B then μ B else 0) ≤ 1 / (r : ℝ)) :
    let W := (N.minor D C).ground
    let Ua := (W \ P).filter (fun w => insert a (insert w P) ∈ N.privateMinEdges D a)
    let Ub := (W \ Q).filter (fun w => insert b (insert w Q) ∈ N.privateMinEdges D b)
    let Z := W \ (P ∪ Q ∪ Ua ∪ Ub)
    (∀ B ∈ t, ∀ w ∈ Ua, w ∈ B ↔ x ∈ B) ∧
    (∀ B ∈ t, ∀ w ∈ Ub, w ∈ B ↔ y ∈ B) ∧
    (∀ B ∈ t, b ∈ B → x ∉ B →
      y ∉ B ∧ Disjoint B Q ∧ Disjoint B Ub ∧ Disjoint B Ua ∧
      (B ∩ P).card ≤ 1 ∧
      (∀ w ∈ B ∩ Z, w ≠ j ∧ N.minEdgeStar w ⊆ N.minEdgeStar j) ∧
      2 ≤ (B ∩ Z).card) ∧
    (∀ B ∈ t, a ∈ B → y ∉ B →
      x ∉ B ∧ Disjoint B P ∧ Disjoint B Ua ∧ Disjoint B Ub ∧
      (B ∩ Q).card ≤ 1 ∧
      (∀ w ∈ B ∩ Z, w ≠ j ∧ N.minEdgeStar w ⊆ N.minEdgeStar j) ∧
      2 ≤ (B ∩ Z).card) := by
  classical
  dsimp only
  set M := N.minor D C
  set W := M.ground
  set s := M.tau
  set Ua : Finset α := (W \ P).filter (fun w => insert a (insert w P) ∈ N.privateMinEdges D a)
  set Ub : Finset α := (W \ Q).filter (fun w => insert b (insert w Q) ∈ N.privateMinEdges D b)
  set Z : Finset α := W \ (P ∪ Q ∪ Ua ∪ Ub)
  have hW_eq : W = N.ground \ (D ∪ C) := by
    ext z; simp only [W, M, Clutter.minor, Clutter.delete, Clutter.contract,
      Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun h => h.elim h2 h3⟩,
      fun ⟨h1, h2⟩ => ⟨⟨h1, fun h => h2 (Or.inl h)⟩, fun h => h2 (Or.inr h)⟩⟩

  have hjW : j ∈ W := (Finset.mem_sdiff.mp hjZ).1
  have hjn : j ∉ P ∪ Q ∪ Ua ∪ Ub := (Finset.mem_sdiff.mp hjZ).2
  have hjnP : j ∉ P := fun h => hjn (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
  have hjnQ : j ∉ Q := fun h => hjn (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  have hjnUa : j ∉ Ua := fun h => hjn (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hjnUb : j ∉ Ub := fun h => hjn (Finset.mem_union_right _ h)
  have hjnD : j ∉ D := fun h => (Finset.mem_sdiff.mp (hW_eq ▸ hjW)).2 (Finset.mem_union_left C h)
  have hjnC : j ∉ C := fun h => (Finset.mem_sdiff.mp (hW_eq ▸ hjW)).2 (Finset.mem_union_right D h)
  -- All private min r-edges survive in N.delete {j}
  have hpriv_surv : ∀ e ∈ N.minEdges, (e ∈ N.privateMinEdges D a ∨ e ∈ N.privateMinEdges D b) →
      e ∈ (N.delete {j}).edges ∧ e.card = r := by
    intro e hemin hor
    have heE := (Finset.mem_filter.mp hemin).1
    have hecard : e.card = r := hmin ▸ (Finset.mem_filter.mp hemin).2
    have hjne : j ∉ e := fun hje => by
      have ⟨ha_e, hb_e⟩ := hZ_joint j hjZ e (Finset.mem_filter.mpr ⟨hemin, hje⟩)
      rcases hor with hpa | hpb
      · have : b ∈ e ∩ D := Finset.mem_inter.mpr ⟨hb_e, hbD⟩
        rw [(Finset.mem_filter.mp hpa).2] at this
        exact hab (Finset.mem_singleton.mp this).symm
      · have : a ∈ e ∩ D := Finset.mem_inter.mpr ⟨ha_e, haD⟩
        rw [(Finset.mem_filter.mp hpb).2] at this
        exact hab (Finset.mem_singleton.mp this)
    exact ⟨Finset.mem_filter.mpr ⟨heE, Finset.disjoint_singleton_right.mpr hjne⟩, hecard⟩
  have he_ax_del := hpriv_surv _ (Finset.mem_filter.mp he_ax_priv).1 (Or.inl he_ax_priv)
  have he_by_del := hpriv_surv _ (Finset.mem_filter.mp he_by_priv).1 (Or.inr he_by_priv)
  have hcoinc_side : ∀ (u c_own : α) (R Uu : Finset α)
      (_ : u ∉ R) (_ : c_own ∉ R) (_ : u ≠ c_own)
      (_ : insert u (insert c_own R) ∈ (N.delete {j}).edges ∧ (insert u (insert c_own R)).card = r)
      (_ : ∀ w ∈ Uu, w ∉ R ∧ u ≠ w ∧
        insert u (insert w R) ∈ (N.delete {j}).edges ∧ (insert u (insert w R)).card = r),
      ∀ B ∈ t, ∀ w ∈ Uu, w ∈ B ↔ c_own ∈ B := by
    intro u c_own R Uu hunR hcnR huc hown_del hUu_del B hBt w hw
    rcases hUu_del w hw with ⟨hwnR, huw, hw_del, hw_card⟩
    have hwt := (packing_tight_unit (by omega) hμ hsum1 hdom hw_del hw_card).1 B hBt
    have hot := (packing_tight_unit (by omega) hμ hsum1 hdom hown_del.1 hown_del.2).1 B hBt
    have hspl : ∀ z : α, z ∉ insert u R →
        (B ∩ insert z (insert u R)).card = (B ∩ insert u R).card + if z ∈ B then 1 else 0 := by
      intro z hzn
      by_cases hzB : z ∈ B
      · rw [if_pos hzB]
        have : B ∩ insert z (insert u R) = insert z (B ∩ insert u R) := by
          ext q; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨hqB, h⟩ => h.elim Or.inl (fun h' => Or.inr ⟨hqB, h'⟩),
            fun h => h.elim (fun hq => ⟨hq ▸ hzB, Or.inl hq⟩) (fun ⟨hqB, h'⟩ => ⟨hqB, Or.inr h'⟩)⟩
        rw [this, Finset.card_insert_of_notMem (fun h => hzn (Finset.mem_inter.mp h).2)]
      · rw [if_neg hzB, add_zero]
        congr 1; ext q; simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨hqB, h⟩ => ⟨hqB, h.elim (fun hq => False.elim (hzB (hq ▸ hqB))) id⟩,
          fun ⟨hqB, h⟩ => ⟨hqB, Or.inr h⟩⟩
    rw [Finset.insert_comm u w R, hspl w (by simp [huw.symm, hwnR])] at hwt
    rw [Finset.insert_comm u c_own R, hspl c_own (by simp [huc.symm, hcnR])] at hot
    by_cases hwB : w ∈ B <;> by_cases hcB : c_own ∈ B
    · simp [hwB, hcB]
    · simp only [hwB, hcB, ↓reduceIte, add_zero] at hwt hot; omega
    · simp only [hwB, hcB, ↓reduceIte, add_zero] at hwt hot; omega
    · simp [hwB, hcB]
  have ha_nP : a ∉ P := fun h => (Finset.mem_sdiff.mp (hW_eq ▸ hP_subW h)).2 (Finset.mem_union_left C haD)
  have hx_nP : x ∉ P := fun h => (Finset.mem_sdiff.mp (hW_eq ▸ hP_subW h)).2 (Finset.mem_union_right D hxC)
  have hb_nQ : b ∉ Q := fun h => (Finset.mem_sdiff.mp (hW_eq ▸ hQ_subW h)).2 (Finset.mem_union_left C hbD)
  have hy_nQ : y ∉ Q := fun h => (Finset.mem_sdiff.mp (hW_eq ▸ hQ_subW h)).2 (Finset.mem_union_right D hyC)
  have hcoinc_a : ∀ B ∈ t, ∀ w ∈ Ua, w ∈ B ↔ x ∈ B :=
    hcoinc_side a x P Ua ha_nP hx_nP ha_nx he_ax_del fun w hw => by
      rcases Finset.mem_filter.mp hw with ⟨hwWP, hpriv⟩
      have hwW := (Finset.mem_sdiff.mp hwWP).1
      have hsurv := hpriv_surv _ (Finset.mem_filter.mp hpriv).1 (Or.inl hpriv)
      exact ⟨(Finset.mem_sdiff.mp hwWP).2,
        fun h => (Finset.mem_sdiff.mp (hW_eq ▸ hwW)).2 (Finset.mem_union_left C (h ▸ haD)),
        hsurv.1, hsurv.2⟩
  have hcoinc_b : ∀ B ∈ t, ∀ w ∈ Ub, w ∈ B ↔ y ∈ B :=
    hcoinc_side b y Q Ub hb_nQ hy_nQ hb_ny he_by_del fun w hw => by
      rcases Finset.mem_filter.mp hw with ⟨hwWQ, hpriv⟩
      have hwW := (Finset.mem_sdiff.mp hwWQ).1
      have hsurv := hpriv_surv _ (Finset.mem_filter.mp hpriv).1 (Or.inr hpriv)
      exact ⟨(Finset.mem_sdiff.mp hwWQ).2,
        fun h => (Finset.mem_sdiff.mp (hW_eq ▸ hwW)).2 (Finset.mem_union_left C (h ▸ hbD)),
        hsurv.1, hsurv.2⟩
  have hbranch : ∀ (u v c_own c_miss : α) (R_u R_v U_u U_v : Finset α)
      (_ : u ∈ D) (_ : v ∈ D) (_ : u ≠ v) (_ : C = {c_own, c_miss})
      (_ : v ∉ R_v) (_ : c_miss ∉ R_v) (_ : v ≠ c_miss)
      (_ : insert u (insert c_own R_u) ∈ (N.delete {j}).edges ∧ (insert u (insert c_own R_u)).card = r)
      (_ : insert v (insert c_miss R_v) ∈ (N.delete {j}).edges ∧ (insert v (insert c_miss R_v)).card = r)
      (_ : ∀ B ∈ t, ∀ w ∈ U_u, w ∈ B ↔ c_own ∈ B)
      (_ : ∀ B ∈ t, ∀ w ∈ U_v, w ∈ B ↔ c_miss ∈ B)
      (_ : W ⊆ R_u ∪ R_v ∪ U_u ∪ U_v ∪ Z)
      (_ : ∀ z ∈ Z, ∀ e ∈ N.minEdgeStar z, v ∈ e),
      ∀ B ∈ t, v ∈ B → c_own ∉ B →
        c_miss ∉ B ∧ Disjoint B R_v ∧ Disjoint B U_v ∧ Disjoint B U_u ∧
        (B ∩ R_u).card ≤ 1 ∧
        (∀ w ∈ B ∩ Z, w ≠ j ∧ N.minEdgeStar w ⊆ N.minEdgeStar j) ∧
        2 ≤ (B ∩ Z).card := by
    intro u v c_own c_miss R_u R_v U_u U_v _ _ _ hCcm hvnRv hcmnRv hvcm
      he_u he_v hcu hcv hWcov hZv B hBt hvB hncown
    have hvt := (packing_tight_unit (by omega) hμ hsum1 hdom he_v.1 he_v.2).1 B hBt
    have hut := (packing_tight_unit (by omega) hμ hsum1 hdom he_u.1 he_u.2).1 B hBt
    have hcm_nB : c_miss ∉ B := fun hcmB => by
      have hsub : ({v, c_miss} : Finset α) ⊆ B ∩ insert v (insert c_miss R_v) := by
        intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact Finset.mem_inter.mpr ⟨hvB, Finset.mem_insert_self _ _⟩
        · rw [Finset.mem_singleton.mp hq']
          exact Finset.mem_inter.mpr ⟨hcmB, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hvcm, hvt] at this; omega
    have hBdisjRv : Disjoint B R_v := by
      rw [Finset.disjoint_left]; intro q hqB hqRv
      have hvq : v ≠ q := fun h => hvnRv (h ▸ hqRv)
      have hsub : ({v, q} : Finset α) ⊆ B ∩ insert v (insert c_miss R_v) := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_inter.mpr ⟨hvB, Finset.mem_insert_self _ _⟩
        · exact (Finset.mem_singleton.mp hz') ▸
            Finset.mem_inter.mpr ⟨hqB, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hqRv)⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hvq, hvt] at this; omega
    have hBdisjUv : Disjoint B U_v := by
      rw [Finset.disjoint_left]; intro w hwB hwUv
      exact hcm_nB ((hcv B hBt w hwUv).mp hwB)
    have hBdisjUu : Disjoint B U_u := by
      rw [Finset.disjoint_left]; intro w hwB hwUu
      exact hncown ((hcu B hBt w hwUu).mp hwB)
    have hBRu_le1 : (B ∩ R_u).card ≤ 1 := by
      have hsub : B ∩ R_u ⊆ B ∩ insert u (insert c_own R_u) :=
        Finset.inter_subset_inter_left (fun q hq => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq))
      exact le_trans (Finset.card_le_card hsub) (le_of_eq hut)
    have hBZ_sub : ∀ w ∈ B ∩ Z, w ≠ j ∧ N.minEdgeStar w ⊆ N.minEdgeStar j := by
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hwB, hwZ⟩
      have hwnj : w ≠ j := fun h => by
        have := (hμ B hBt).1.1.1 hwB
        simp only [Clutter.delete, Finset.mem_sdiff, Finset.mem_singleton] at this
        exact this.2 h
      refine ⟨hwnj, fun e he => ?_⟩
      rcases Finset.mem_filter.mp he with ⟨hemin, hwe⟩
      refine Finset.mem_filter.mpr ⟨hemin, ?_⟩
      by_contra hjne
      have hedel : e ∈ (N.delete {j}).edges :=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hemin).1,
          Finset.disjoint_singleton_right.mpr hjne⟩
      have hecard : e.card = r := hmin ▸ (Finset.mem_filter.mp hemin).2
      have het := (packing_tight_unit (by omega) hμ hsum1 hdom hedel hecard).1 B hBt
      have hve : v ∈ e := hZv w hwZ e he
      have hvw : v ≠ w := fun h =>
        (Finset.mem_sdiff.mp (hW_eq ▸ (Finset.mem_sdiff.mp hwZ).1)).2
          (Finset.mem_union_left C (h ▸ (by assumption)))
      have hsub : ({v, w} : Finset α) ⊆ B ∩ e := by
        intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact Finset.mem_inter.mpr ⟨hvB, hve⟩
        · exact (Finset.mem_singleton.mp hq') ▸ Finset.mem_inter.mpr ⟨hwB, hwe⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hvw, het] at this; omega
    -- Finally, 2 ≤ (B ∩ Z).card since insert j (B ∩ W) covers M (tau(M) = 4)!
    have hBdisjC : Disjoint B C := by
      rw [Finset.disjoint_left]; intro c hcB hcC
      rw [hCcm] at hcC
      rcases Finset.mem_insert.mp hcC with rfl | hcm'
      · exact hncown hcB
      · exact hcm_nB ((Finset.mem_singleton.mp hcm') ▸ hcB)
    have hMcov := cover_M_of_delete_cover hDC (hW_eq ▸ hjW) (hμ B hBt).1.1 hBdisjC
    have htau_le : s ≤ (insert j (B ∩ (N.ground \ (D ∪ C)))).card := tau_le_card_of_isCover hMcov
    rw [← hW_eq] at htau_le
    have hBW_sub : B ∩ W ⊆ (B ∩ R_u) ∪ (B ∩ Z) := by
      intro q hq
      rcases Finset.mem_inter.mp hq with ⟨hqB, hqW⟩
      have h := hWcov hqW
      simp only [Finset.mem_union] at h
      rcases h with (((hqRu | hqRv) | hqUu) | hqUv) | hqZ
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hqB, hqRu⟩)
      · exact False.elim (Finset.disjoint_left.mp hBdisjRv hqB hqRv)
      · exact False.elim (Finset.disjoint_left.mp hBdisjUu hqB hqUu)
      · exact False.elim (Finset.disjoint_left.mp hBdisjUv hqB hqUv)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hqB, hqZ⟩)
    have h1 := Finset.card_le_card hBW_sub
    have h2 := Finset.card_union_le (B ∩ R_u) (B ∩ Z)
    have h3 := Finset.card_insert_le j (B ∩ (N.ground \ (D ∪ C)))
    rw [← hW_eq] at h3
    have hBZ2 : 2 ≤ (B ∩ Z).card := by omega
    exact ⟨hcm_nB, hBdisjRv, hBdisjUv, hBdisjUu, hBRu_le1, hBZ_sub, hBZ2⟩
  have hWcov1 : W ⊆ P ∪ Q ∪ Ua ∪ Ub ∪ Z := fun q hq => by
    by_cases h : q ∈ P ∪ Q ∪ Ua ∪ Ub
    · exact Finset.mem_union_left Z h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hq, h⟩)
  have hWcov2 : W ⊆ Q ∪ P ∪ Ub ∪ Ua ∪ Z := fun q hq => by
    have h := hWcov1 hq
    simp only [Finset.mem_union] at h ⊢
    rcases h with (((hP | hQ) | hUa) | hUb) | hZ
    · exact Or.inl (Or.inl (Or.inl (Or.inr hP)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl hQ)))
    · exact Or.inl (Or.inr hUa)
    · exact Or.inl (Or.inl (Or.inr hUb))
    · exact Or.inr hZ
  exact ⟨hcoinc_a, hcoinc_b,
    hbranch a b x y P Q Ua Ub haD hbD hab hCeq hb_nQ hy_nQ hb_ny
      he_ax_del he_by_del hcoinc_a hcoinc_b hWcov1 (fun z hz e he => (hZ_joint z hz e he).2),
    hbranch b a y x Q P Ub Ua hbD haD hab.symm (by rw [hCeq, Finset.pair_comm]) ha_nP hx_nP ha_nx
      he_by_del he_ax_del hcoinc_b hcoinc_a hWcov2 (fun z hz e he => (hZ_joint z hz e he).1)⟩

set_option maxHeartbeats 800000 in
private lemma sharp_dc_T_isCover (hL22 : Lemma22Poly α) {r : ℕ} (hr : 4 ≤ r) {N : Clutter α}
    (hmm : N.IsMinorMinimalNonRIdeal r) (hmin : N.minEdgeSize = r)
    (hcovmin : ∀ v ∈ N.ground, ∃ e ∈ N.minEdges, v ∈ e)
    (hnotwins : ∀ u ∈ N.ground, ∀ v ∈ N.ground, u ≠ v → N.minEdgeStar u ≠ N.minEdgeStar v)
    {D C : Finset α} (hD : D ⊆ N.ground) (hC : C ⊆ N.ground) (hDC : Disjoint D C)
    (hDcov : N.minEdgesClutter.IsCover D)
    {a b x y : α} (hab : a ≠ b) (hDeq : D = {a, b}) (haD : a ∈ D) (hbD : b ∈ D)
    (hCeq : C = {x, y}) (hxC : x ∈ C) (hyC : y ∈ C) (ha_nx : a ≠ x) (hb_ny : b ≠ y)
    (hmiss_bx : ∀ e ∈ N.minEdges, b ∈ e → x ∉ e)
    (hs4 : (N.minor D C).tau = 4)
    {P Q : Finset α} (hP_subW : P ⊆ (N.minor D C).ground) (hQ_subW : Q ⊆ (N.minor D C).ground)
    (he_ax_priv : insert a (insert x P) ∈ N.privateMinEdges D a)
    (he_by_priv : insert b (insert y Q) ∈ N.privateMinEdges D b)
    (hform_a : ∀ e ∈ N.privateMinEdges D a,
      ∃ w ∈ insert x ((N.minor D C).ground \ P), e = insert a (insert w P))
    (hform_b : ∀ e ∈ N.privateMinEdges D b,
      ∃ w ∈ insert y ((N.minor D C).ground \ Q), e = insert b (insert w Q))
    (hZ_ne : ((N.minor D C).ground \
        (P ∪ Q ∪ (((N.minor D C).ground \ P).filter (fun w => insert a (insert w P) ∈ N.privateMinEdges D a)) ∪
          (((N.minor D C).ground \ Q).filter (fun w => insert b (insert w Q) ∈ N.privateMinEdges D b)))).Nonempty)
    (hZ_joint : ∀ z ∈ (N.minor D C).ground \
        (P ∪ Q ∪ (((N.minor D C).ground \ P).filter (fun w => insert a (insert w P) ∈ N.privateMinEdges D a)) ∪
          (((N.minor D C).ground \ Q).filter (fun w => insert b (insert w Q) ∈ N.privateMinEdges D b))),
      ∀ e ∈ N.minEdgeStar z, a ∈ e ∧ b ∈ e)
    (hUa_disj_QUb : Disjoint
      (((N.minor D C).ground \ P).filter (fun w => insert a (insert w P) ∈ N.privateMinEdges D a))
      (Q ∪ (((N.minor D C).ground \ Q).filter (fun w => insert b (insert w Q) ∈ N.privateMinEdges D b))))
    (hUa_disj_joint : ∀ F₀ ∈ N.minEdges, a ∈ F₀ → b ∈ F₀ →
      Disjoint (((N.minor D C).ground \ P).filter (fun w => insert a (insert w P) ∈ N.privateMinEdges D a)) F₀) :
    N.IsCover (insert b (insert x
      (((N.minor D C).ground \ P).filter (fun w => insert a (insert w P) ∈ N.privateMinEdges D a)))) := by
  classical
  set M := N.minor D C
  set W := M.ground
  set s := M.tau
  set Ua : Finset α := (W \ P).filter (fun w => insert a (insert w P) ∈ N.privateMinEdges D a)
  set Ub : Finset α := (W \ Q).filter (fun w => insert b (insert w Q) ∈ N.privateMinEdges D b)
  set Z : Finset α := W \ (P ∪ Q ∪ Ua ∪ Ub)
  set T : Finset α := insert b (insert x Ua)
  have hW_eq : W = N.ground \ (D ∪ C) := by
    ext z; simp only [W, M, Clutter.minor, Clutter.delete, Clutter.contract,
      Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun h => h.elim h2 h3⟩,
      fun ⟨h1, h2⟩ => ⟨⟨h1, fun h => h2 (Or.inl h)⟩, fun h => h2 (Or.inr h)⟩⟩
  have hbG : b ∈ N.ground := hD hbD
  have hxG : x ∈ N.ground := hC hxC

  have hT_sub : T ⊆ N.ground := by
    intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq2
    · exact hbG
    · rcases Finset.mem_insert.mp hq2 with rfl | hqUa
      · exact hxG
      · exact (Finset.mem_sdiff.mp (hW_eq ▸ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hqUa).1).1)).1
  by_cases hUa_ne : Ua.Nonempty
  · rcases hUa_ne with ⟨u, huUa⟩
    have huWP := (Finset.mem_filter.mp huUa).1
    have huW : u ∈ W := (Finset.mem_sdiff.mp huWP).1
    have hunP : u ∉ P := (Finset.mem_sdiff.mp huWP).2
    have huG : u ∈ N.ground := (Finset.mem_sdiff.mp (hW_eq ▸ huW)).1
    -- Every joint min r-edge and every private min r-edge other than {a, u} ∪ P avoids u!
    have hu_only : ∀ e ∈ N.minEdges, u ∈ e → e = insert a (insert u P) := by
      intro e hemin hue
      by_cases hae : a ∈ e
      · by_cases hbe : b ∈ e
        · exact False.elim (Finset.disjoint_left.mp (hUa_disj_joint e hemin hae hbe) huUa hue)
        · have hepriv : e ∈ N.privateMinEdges D a := by
            refine Finset.mem_filter.mpr ⟨hemin, ?_⟩
            ext q; simp only [Finset.mem_inter, hDeq, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨hqe, hq⟩ => hq.elim id (fun h => False.elim (hbe (h ▸ hqe))),
              fun h => ⟨h ▸ hae, Or.inl h⟩⟩
          rcases hform_a e hepriv with ⟨w, _, rfl⟩
          rcases Finset.mem_insert.mp hue with rfl | hu2
          · exact False.elim ((Finset.mem_sdiff.mp (hW_eq ▸ huW)).2 (Finset.mem_union_left C haD))
          · rcases Finset.mem_insert.mp hu2 with rfl | huP
            · rfl
            · exact False.elim (hunP huP)
      · have hbe : b ∈ e := by
          rcases hDcov.2 e hemin with ⟨w, hw⟩
          rcases Finset.mem_inter.mp hw with ⟨hwD, hwe⟩
          rw [hDeq] at hwD
          rcases Finset.mem_insert.mp hwD with rfl | hwb
          · exact False.elim (hae hwe)
          · exact (Finset.mem_singleton.mp hwb) ▸ hwe
        have hepriv : e ∈ N.privateMinEdges D b := by
          refine Finset.mem_filter.mpr ⟨hemin, ?_⟩
          ext q; simp only [Finset.mem_inter, hDeq, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hqe, hq⟩ => hq.elim (fun h => False.elim (hae (h ▸ hqe))) id,
            fun h => ⟨h ▸ hbe, Or.inr h⟩⟩
        rcases hform_b e hepriv with ⟨w, hwin, rfl⟩
        rcases Finset.mem_insert.mp hue with rfl | hu2
        · exact False.elim ((Finset.mem_sdiff.mp (hW_eq ▸ huW)).2 (Finset.mem_union_left C hbD))
        · rcases Finset.mem_insert.mp hu2 with rfl | huQ
          · rcases Finset.mem_insert.mp hwin with rfl | hwWQ
            · exact False.elim ((Finset.mem_sdiff.mp (hW_eq ▸ huW)).2 (Finset.mem_union_right D hyC))
            · exact False.elim (Finset.disjoint_left.mp hUa_disj_QUb huUa
                (Finset.mem_union_right Q (Finset.mem_filter.mpr ⟨hwWQ, hepriv⟩)))
          · exact False.elim (Finset.disjoint_left.mp hUa_disj_QUb huUa
              (Finset.mem_union_left Ub huQ))
    -- Form Nu := N.delete {u} and take a unit 1/r-packing
    set Nu := N.delete {u}
    have hsurv_u : ∀ e ∈ N.minEdges, e ≠ insert a (insert u P) → e ∈ Nu.edges ∧ e.card = r :=
      fun e hemin hne => ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hemin).1,
        Finset.disjoint_singleton_right.mpr fun hu => hne (hu_only e hemin hu)⟩,
        hmin ▸ (Finset.mem_filter.mp hemin).2⟩
    have he_ax_Nu := hsurv_u _ (Finset.mem_filter.mp he_ax_priv).1 (fun h => by
      have : x ∈ insert a (insert u P) := h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      rcases Finset.mem_insert.mp this with h1 | h2
      · exact ha_nx h1.symm
      · rcases Finset.mem_insert.mp h2 with rfl | hxP
        · exact (Finset.mem_sdiff.mp (hW_eq ▸ huW)).2 (Finset.mem_union_right D hxC)
        · exact (Finset.mem_sdiff.mp (hW_eq ▸ hP_subW hxP)).2 (Finset.mem_union_right D hxC))
    have he_by_Nu := hsurv_u _ (Finset.mem_filter.mp he_by_priv).1 (fun h => by
      have : b ∈ insert a (insert u P) := h ▸ Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp this with h1 | h2
      · exact hab h1.symm
      · rcases Finset.mem_insert.mp h2 with rfl | hbP
        · exact (Finset.mem_sdiff.mp (hW_eq ▸ huW)).2 (Finset.mem_union_left C hbD)
        · exact (Finset.mem_sdiff.mp (hW_eq ▸ hP_subW hbP)).2 (Finset.mem_union_left C hbD))
    rcases unit_rIdeal_packing hL22 (by omega) ⟨_, he_by_Nu.1⟩
      (fun e he => hmin ▸ Clutter.minEdgeSize_le_card (Finset.mem_filter.mp he).1)
      (delete_singleton_isRIdeal hmm huG) with ⟨t, μ, hμ, hsum1, hdom⟩
    rcases exists_cover_mem_of_tight_unit (by omega) hμ hsum1 hdom he_by_Nu.1 he_by_Nu.2
      (Finset.mem_insert_self _ _) with ⟨B, hBt, hbB⟩
    have hbt := (packing_tight_unit (by omega) hμ hsum1 hdom he_by_Nu.1 he_by_Nu.2).1 B hBt
    have hat := (packing_tight_unit (by omega) hμ hsum1 hdom he_ax_Nu.1 he_ax_Nu.2).1 B hBt
    have hy_nB : y ∉ B := fun hyB => by
      have hsub : ({b, y} : Finset α) ⊆ B ∩ insert b (insert y Q) := by
        intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact Finset.mem_inter.mpr ⟨hbB, Finset.mem_insert_self _ _⟩
        · rw [Finset.mem_singleton.mp hq']
          exact Finset.mem_inter.mpr ⟨hyB, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      have := Finset.card_le_card hsub; rw [Finset.card_pair hb_ny, hbt] at this; omega
    have hBdisjQ : Disjoint B Q := by
      rw [Finset.disjoint_left]; intro q hqB hqQ
      have hbq : b ≠ q := fun h =>
        (Finset.mem_sdiff.mp (hW_eq ▸ hQ_subW hqQ)).2 (Finset.mem_union_left C (h ▸ hbD))
      have hsub : ({b, q} : Finset α) ⊆ B ∩ insert b (insert y Q) := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_inter.mpr ⟨hbB, Finset.mem_insert_self _ _⟩
        · exact (Finset.mem_singleton.mp hz') ▸
            Finset.mem_inter.mpr ⟨hqB, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hqQ)⟩
      have := Finset.card_le_card hsub; rw [Finset.card_pair hbq, hbt] at this; omega
    have hBdisjUb : Disjoint B Ub := by
      rw [Finset.disjoint_left]; intro w hwB hwUb
      have hpriv := (Finset.mem_filter.mp hwUb).2
      have hne : insert b (insert w Q) ≠ insert a (insert u P) := fun h => by
        have : b ∈ insert a (insert u P) := h ▸ Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp this with h1 | h2
        · exact hab h1.symm
        · rcases Finset.mem_insert.mp h2 with rfl | hbP
          · exact (Finset.mem_sdiff.mp (hW_eq ▸ huW)).2 (Finset.mem_union_left C hbD)
          · exact (Finset.mem_sdiff.mp (hW_eq ▸ hP_subW hbP)).2 (Finset.mem_union_left C hbD)
      have hwNu := hsurv_u _ (Finset.mem_filter.mp hpriv).1 hne
      have hwt := (packing_tight_unit (by omega) hμ hsum1 hdom hwNu.1 hwNu.2).1 B hBt
      have hbw : b ≠ w := fun h =>
        (Finset.mem_sdiff.mp (hW_eq ▸ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwUb).1).1)).2
          (Finset.mem_union_left C (h ▸ hbD))
      have hsub : ({b, w} : Finset α) ⊆ B ∩ insert b (insert w Q) := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_inter.mpr ⟨hbB, Finset.mem_insert_self _ _⟩
        · rw [Finset.mem_singleton.mp hz']
          exact Finset.mem_inter.mpr ⟨hwB, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      have := Finset.card_le_card hsub; rw [Finset.card_pair hbw, hwt] at this; omega
    have hBdisjZ : Disjoint B Z := by
      rw [Finset.disjoint_left]; intro z hzB hzZ
      rcases hcovmin z (Finset.mem_sdiff.mp (hW_eq ▸ (Finset.mem_sdiff.mp hzZ).1)).1 with ⟨e, hemin, hze⟩
      have ⟨ha_e, hb_e⟩ := hZ_joint z hzZ e (Finset.mem_filter.mpr ⟨hemin, hze⟩)
      have hne : e ≠ insert a (insert u P) := fun h => by
        have : b ∈ insert a (insert u P) := h ▸ hb_e
        rcases Finset.mem_insert.mp this with h1 | h2
        · exact hab h1.symm
        · rcases Finset.mem_insert.mp h2 with rfl | hbP
          · exact (Finset.mem_sdiff.mp (hW_eq ▸ huW)).2 (Finset.mem_union_left C hbD)
          · exact (Finset.mem_sdiff.mp (hW_eq ▸ hP_subW hbP)).2 (Finset.mem_union_left C hbD)
      have heNu := hsurv_u e hemin hne
      have het := (packing_tight_unit (by omega) hμ hsum1 hdom heNu.1 heNu.2).1 B hBt
      have hbz : b ≠ z := fun h =>
        (Finset.mem_sdiff.mp (hW_eq ▸ (Finset.mem_sdiff.mp hzZ).1)).2 (Finset.mem_union_left C (h ▸ hbD))
      have hsub : ({b, z} : Finset α) ⊆ B ∩ e := by
        intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact Finset.mem_inter.mpr ⟨hbB, hb_e⟩
        · exact (Finset.mem_singleton.mp hq') ▸ Finset.mem_inter.mpr ⟨hzB, hze⟩
      have := Finset.card_le_card hsub; rw [Finset.card_pair hbz, het] at this; omega
    -- Check x ∈ B (else B avoids Ua.erase u and hits P in ≤ 1, giving M-cover of size ≤ 2)
    have hxB : x ∈ B := by
      by_contra hnx
      have hBdisjC : Disjoint B C := by
        rw [Finset.disjoint_left]; intro c hcB hcC
        rw [hCeq] at hcC
        rcases Finset.mem_insert.mp hcC with rfl | hcy
        · exact hnx hcB
        · exact hy_nB ((Finset.mem_singleton.mp hcy) ▸ hcB)
      have hBdisjUa : Disjoint B Ua := by
        rw [Finset.disjoint_left]; intro w hwB hwUa
        have hwu : w ≠ u := fun h => by
          have := (hμ B hBt).1.1.1 hwB
          simp only [Nu, Clutter.delete, Finset.mem_sdiff, Finset.mem_singleton] at this
          exact this.2 h
        have hpriv := (Finset.mem_filter.mp hwUa).2
        have hwWP := (Finset.mem_filter.mp hwUa).1
        have hwnP := (Finset.mem_sdiff.mp hwWP).2
        have hne : insert a (insert w P) ≠ insert a (insert u P) := fun h => by
          have : w ∈ insert a (insert u P) := h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          rcases Finset.mem_insert.mp this with h1 | h2
          · exact (Finset.mem_sdiff.mp (hW_eq ▸ (Finset.mem_sdiff.mp hwWP).1)).2
              (Finset.mem_union_left C (h1 ▸ haD))
          · rcases Finset.mem_insert.mp h2 with rfl | hwP
            · exact hwu rfl
            · exact hwnP hwP
        have hwNu := hsurv_u _ (Finset.mem_filter.mp hpriv).1 hne
        have hwt := (packing_tight_unit (by omega) hμ hsum1 hdom hwNu.1 hwNu.2).1 B hBt
        have ha_nP : a ∉ P := fun h => (Finset.mem_sdiff.mp (hW_eq ▸ hP_subW h)).2 (Finset.mem_union_left C haD)
        have hawn : a ≠ w := fun h =>
          (Finset.mem_sdiff.mp (hW_eq ▸ (Finset.mem_sdiff.mp hwWP).1)).2 (Finset.mem_union_left C (h ▸ haD))
        have hsub1 : B ∩ insert a P ⊆ B ∩ insert a (insert w P) :=
          Finset.inter_subset_inter_left (fun q hq => by
            rcases Finset.mem_insert.mp hq with rfl | hqP
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hqP))
        have hw_nin : w ∉ insert a P := by simp [hawn.symm, hwnP]
        have hcard1 : (B ∩ insert a (insert w P)).card = (B ∩ insert a P).card + 1 := by
          have : B ∩ insert a (insert w P) = insert w (B ∩ insert a P) := by
            ext q; simp only [Finset.mem_inter, Finset.mem_insert]
            exact ⟨fun ⟨hqB, h⟩ => by
                rcases h with rfl | rfl | hqP
                · exact Or.inr ⟨hqB, Or.inl rfl⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hqB, Or.inr hqP⟩,
              fun h => by
                rcases h with rfl | ⟨hqB, rfl | hqP⟩
                · exact ⟨hwB, Or.inr (Or.inl rfl)⟩
                · exact ⟨hqB, Or.inl rfl⟩
                · exact ⟨hqB, Or.inr (Or.inr hqP)⟩⟩
          rw [this, Finset.card_insert_of_notMem (fun h => hw_nin (Finset.mem_inter.mp h).2)]
        have hcard2 : (B ∩ insert a (insert x P)).card = (B ∩ insert a P).card := by
          congr 1; ext q; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨hqB, h⟩ => ⟨hqB, by rcases h with rfl | rfl | hqP; left; rfl; exact False.elim (hnx hqB); right; exact hqP⟩,
            fun ⟨hqB, h⟩ => ⟨hqB, by rcases h with rfl | hqP; left; rfl; right; right; exact hqP⟩⟩
        omega
      have hBW_sub : B ∩ W ⊆ B ∩ P := by
        intro q hq; rcases Finset.mem_inter.mp hq with ⟨hqB, hqW⟩
        by_contra hq_nP
        have hq_nP' : q ∉ P := fun h => hq_nP (Finset.mem_inter.mpr ⟨hqB, h⟩)
        have hqZ : q ∈ Z := Finset.mem_sdiff.mpr ⟨hqW, by
          simp only [Finset.mem_union]
          rintro (((h | h) | h) | h)
          · exact hq_nP' h
          · exact Finset.disjoint_left.mp hBdisjQ hqB h
          · exact Finset.disjoint_left.mp hBdisjUa hqB h
          · exact Finset.disjoint_left.mp hBdisjUb hqB h⟩
        exact Finset.disjoint_left.mp hBdisjZ hqB hqZ
      have hBP_le1 : (B ∩ P).card ≤ 1 := le_trans (Finset.card_le_card
        (Finset.inter_subset_inter_left fun q hq => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq)))
        (le_of_eq hat)
      have hMcov := cover_M_of_delete_cover hDC (hW_eq ▸ huW) (hμ B hBt).1.1 hBdisjC
      have htau_le : s ≤ (insert u (B ∩ (N.ground \ (D ∪ C)))).card := tau_le_card_of_isCover hMcov
      rw [← hW_eq] at htau_le
      have h1 := Finset.card_insert_le u (B ∩ W)
      have h2 := Finset.card_le_card hBW_sub
      omega
    -- Since x ∈ B and e_ax is tight, a ∉ B and Disjoint B P!
    have ha_nB : a ∉ B := fun haB => by
      have hsub : ({a, x} : Finset α) ⊆ B ∩ insert a (insert x P) := by
        intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact Finset.mem_inter.mpr ⟨haB, Finset.mem_insert_self _ _⟩
        · rw [Finset.mem_singleton.mp hq']
          exact Finset.mem_inter.mpr ⟨hxB, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      have := Finset.card_le_card hsub; rw [Finset.card_pair ha_nx, hat] at this; omega
    have hBdisjP : Disjoint B P := by
      rw [Finset.disjoint_left]; intro q hqB hqP
      have hxq : x ≠ q := fun h =>
        (Finset.mem_sdiff.mp (hW_eq ▸ hP_subW hqP)).2 (Finset.mem_union_right D (h ▸ hxC))
      have hsub : ({x, q} : Finset α) ⊆ B ∩ insert a (insert x P) := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_inter.mpr ⟨hxB, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
        · exact (Finset.mem_singleton.mp hz') ▸
            Finset.mem_inter.mpr ⟨hqB, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hqP)⟩
      have := Finset.card_le_card hsub; rw [Finset.card_pair hxq, hat] at this; omega
    -- Hence insert u B ⊆ T and covers N!
    have hB_sub_T : B ⊆ T := by
      intro q hqB
      have hqG : q ∈ N.ground := (Finset.mem_sdiff.mp ((hμ B hBt).1.1.1 hqB)).1
      by_cases hqD : q ∈ D
      · rw [hDeq] at hqD
        rcases Finset.mem_insert.mp hqD with rfl | hqb
        · exact False.elim (ha_nB hqB)
        · exact (Finset.mem_singleton.mp hqb) ▸ Finset.mem_insert_self _ _
      · by_cases hqC : q ∈ C
        · rw [hCeq] at hqC
          rcases Finset.mem_insert.mp hqC with rfl | hqy
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact False.elim (hy_nB ((Finset.mem_singleton.mp hqy) ▸ hqB))
        · have hqW : q ∈ W := hW_eq ▸ Finset.mem_sdiff.mpr ⟨hqG, by simp [hqD, hqC]⟩
          by_cases hqUa : q ∈ Ua
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hqUa)
          · exfalso
            have hqZ : q ∈ Z := Finset.mem_sdiff.mpr ⟨hqW, by
              simp only [Finset.mem_union]
              rintro (((h | h) | h) | h)
              · exact Finset.disjoint_left.mp hBdisjP hqB h
              · exact Finset.disjoint_left.mp hBdisjQ hqB h
              · exact hqUa h
              · exact Finset.disjoint_left.mp hBdisjUb hqB h⟩
            exact Finset.disjoint_left.mp hBdisjZ hqB hqZ
    refine ⟨hT_sub, fun e heE => ?_⟩
    by_cases hue : u ∈ e
    · exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huUa), hue⟩⟩
    · rcases (hμ B hBt).1.1.2 e (Finset.mem_filter.mpr ⟨heE, Finset.disjoint_singleton_right.mpr hue⟩) with
        ⟨q, hq⟩
      rcases Finset.mem_inter.mp hq with ⟨hqB, hqe⟩
      exact ⟨q, Finset.mem_inter.mpr ⟨hB_sub_T hqB, hqe⟩⟩
  · -- Case Ua = ∅: T = {b, x}; delete x!
    have hUa_emp : Ua = ∅ := Finset.not_nonempty_iff_eq_empty.mp hUa_ne
    set Nx := N.delete {x}
    have he_by_Nx : insert b (insert y Q) ∈ Nx.edges := by
      have hminb := (Finset.mem_filter.mp he_by_priv).1
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hminb).1,
        Finset.disjoint_singleton_right.mpr (hmiss_bx _ hminb (Finset.mem_insert_self _ _))⟩
    rcases unit_rIdeal_packing hL22 (by omega) ⟨_, he_by_Nx⟩
      (fun e he => hmin ▸ Clutter.minEdgeSize_le_card (Finset.mem_filter.mp he).1)
      (delete_singleton_isRIdeal hmm hxG) with ⟨t, μ, hμ, hsum1, hdom⟩
    rcases exists_cover_mem_of_tight_unit (by omega) hμ hsum1 hdom he_by_Nx
      (hmin ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp he_by_priv).1).2)
      (Finset.mem_insert_self _ _) with ⟨B, hBt, hbB⟩
    -- Show B = {b}, hence {b, x} = T covers N!
    have hB_sub_b : B ⊆ {b} := by
      intro q hqB
      by_contra hqb
      have hqb' : b ≠ q := fun h => hqb (h ▸ Finset.mem_singleton_self b)
      have hqG : q ∈ N.ground := (Finset.mem_sdiff.mp ((hμ B hBt).1.1.1 hqB)).1
      have hqx : q ≠ x := fun h =>
        (Finset.mem_sdiff.mp ((hμ B hBt).1.1.1 hqB)).2 (h ▸ Finset.mem_singleton_self x)
      -- Find a min r-edge e containing BOTH b and q (and avoiding x since b ∈ e)!
      have hex_ebq : ∃ e ∈ N.minEdges, b ∈ e ∧ q ∈ e := by
        by_cases hqa : q = a
        · rcases hZ_ne with ⟨z0, hz0⟩
          rcases hcovmin z0 (Finset.mem_sdiff.mp (hW_eq ▸ (Finset.mem_sdiff.mp hz0).1)).1 with ⟨e, hemin, hz0e⟩
          have ⟨ha_e, hb_e⟩ := hZ_joint z0 hz0 e (Finset.mem_filter.mpr ⟨hemin, hz0e⟩)
          exact ⟨e, hemin, hb_e, hqa ▸ ha_e⟩
        · -- q ≠ a, q ≠ b, q ≠ x. Since Ua = ∅, the ONLY a-private min r-edge is e_ax!
          -- If every min r-edge through q were e_ax, then minEdgeStar q = {e_ax} = minEdgeStar x (impossible!)
          have hstar_x : N.minEdgeStar x = {insert a (insert x P)} := by
            ext e; simp only [Clutter.minEdgeStar, Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hemin, hxe⟩
              have hbne : b ∉ e := fun hbe => hmiss_bx e hemin hbe hxe
              have hae : a ∈ e := by
                rcases hDcov.2 e hemin with ⟨w, hw⟩
                rcases Finset.mem_inter.mp hw with ⟨hwD, hwe⟩
                rw [hDeq] at hwD
                rcases Finset.mem_insert.mp hwD with rfl | hwb
                · exact hwe
                · exact False.elim (hbne ((Finset.mem_singleton.mp hwb) ▸ hwe))
              have hepriv : e ∈ N.privateMinEdges D a := by
                refine Finset.mem_filter.mpr ⟨hemin, ?_⟩
                ext z; simp only [Finset.mem_inter, hDeq, Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun ⟨hze, hz⟩ => hz.elim id (fun h => False.elim (hbne (h ▸ hze))),
                  fun h => ⟨h ▸ hae, Or.inl h⟩⟩
              rcases hform_a e hepriv with ⟨w, hwin, rfl⟩
              rcases Finset.mem_insert.mp hwin with rfl | hwWP
              · rfl
              · have : w ∈ Ua := Finset.mem_filter.mpr ⟨hwWP, hepriv⟩
                rw [hUa_emp] at this; simp at this
            · rintro rfl
              exact ⟨(Finset.mem_filter.mp he_ax_priv).1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
          have hex_other : ∃ e ∈ N.minEdges, q ∈ e ∧ e ≠ insert a (insert x P) := by
            by_contra hall; push Not at hall
            have hstar_q : N.minEdgeStar q = {insert a (insert x P)} := by
              ext e; simp only [Clutter.minEdgeStar, Finset.mem_filter, Finset.mem_singleton]
              constructor
              · rintro ⟨hemin, hqe⟩; exact hall e hemin hqe
              · rintro rfl
                rcases hcovmin q hqG with ⟨e0, he0min, hqe0⟩
                have heq0 := hall e0 he0min hqe0
                rw [heq0] at hqe0 he0min
                exact ⟨he0min, hqe0⟩
            exact hnotwins q hqG x hxG hqx (hstar_q.trans hstar_x.symm)
          rcases hex_other with ⟨e, hemin, hqe, hne⟩
          have hbe : b ∈ e := by
            by_contra hbne
            have hae : a ∈ e := by
              rcases hDcov.2 e hemin with ⟨w, hw⟩
              rcases Finset.mem_inter.mp hw with ⟨hwD, hwe⟩
              rw [hDeq] at hwD
              rcases Finset.mem_insert.mp hwD with rfl | hwb
              · exact hwe
              · exact False.elim (hbne ((Finset.mem_singleton.mp hwb) ▸ hwe))
            have hepriv : e ∈ N.privateMinEdges D a := by
              refine Finset.mem_filter.mpr ⟨hemin, ?_⟩
              ext z; simp only [Finset.mem_inter, hDeq, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun ⟨hze, hz⟩ => hz.elim id (fun h => False.elim (hbne (h ▸ hze))),
                fun h => ⟨h ▸ hae, Or.inl h⟩⟩
            rcases hform_a e hepriv with ⟨w, hwin, rfl⟩
            rcases Finset.mem_insert.mp hwin with rfl | hwWP
            · exact hne rfl
            · have : w ∈ Ua := Finset.mem_filter.mpr ⟨hwWP, hepriv⟩
              rw [hUa_emp] at this; simp at this
          exact ⟨e, hemin, hbe, hqe⟩
      rcases hex_ebq with ⟨e, hemin, hbe, hqe⟩
      have heNx : e ∈ Nx.edges := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hemin).1,
        Finset.disjoint_singleton_right.mpr (hmiss_bx e hemin hbe)⟩
      have het := (packing_tight_unit (by omega) hμ hsum1 hdom heNx
        (hmin ▸ (Finset.mem_filter.mp hemin).2)).1 B hBt
      have hsub : ({b, q} : Finset α) ⊆ B ∩ e := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_inter.mpr ⟨hbB, hbe⟩
        · exact (Finset.mem_singleton.mp hz') ▸ Finset.mem_inter.mpr ⟨hqB, hqe⟩
      have := Finset.card_le_card hsub; rw [Finset.card_pair hqb', het] at this; omega
    refine ⟨hT_sub, fun e heE => ?_⟩
    by_cases hxe : x ∈ e
    · exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hxe⟩⟩
    · rcases (hμ B hBt).1.1.2 e (Finset.mem_filter.mpr ⟨heE, Finset.disjoint_singleton_right.mpr hxe⟩) with
        ⟨q, hq⟩
      rcases Finset.mem_inter.mp hq with ⟨hqB, hqe⟩
      have hqb := Finset.mem_singleton.mp (hB_sub_b hqB)
      exact ⟨b, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hqb ▸ hqe⟩⟩

set_option maxHeartbeats 800000 in
private lemma sharp_dc_part3_C2 (hL22 : Lemma22Poly α) (hL24 : Lemma24BasicMM α)
    {r : ℕ} (hr : 4 ≤ r) {N : Clutter α}
    (hmm : N.IsMinorMinimalNonRIdeal r) (hmin : N.minEdgeSize = r)
    {D C : Finset α} (hD : D ⊆ N.ground) (hC : C ⊆ N.ground) (hDC : Disjoint D C)
    (hD2 : D.card = 2)
    (hMleh : (N.minor D C).HasLehmanCore)
    (hMq : r + 1 ≤ (N.minor D C).minEdgeSize)
    (hsharp : (N.minor D C).ground.card = r * (N.minor D C).tau + 1)
    {a b : α} (hab : a ≠ b) (hDeq : D = {a, b}) (haD : a ∈ D) (hbD : b ∈ D)
    (hDcov : N.minEdgesClutter.IsCover D)
    (hactive : ∀ u ∈ D, N.IsActiveRoot D u)
    (hs_le : (N.minor D C).tau ≤ C.card + 2)
    (hmiss_of_ge : C.card + 2 ≤ (N.minor D C).tau → ∀ u ∈ D, ∃ c ∈ C, ∀ e ∈ N.minEdges, u ∈ e → c ∉ e)
    (hCeq2 : C.card = 2) :
    (N.minor D C).tau ≤ 3 := by
  classical
  set M := N.minor D C
  set W := M.ground
  set m := W.card
  set s := M.tau
  set d := M.minEdgeSize * s - m
  have hW_eq : W = N.ground \ (D ∪ C) := by
    ext z; simp only [W, M, Clutter.minor, Clutter.delete, Clutter.contract,
      Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun h => h.elim h2 h3⟩,
      fun ⟨h1, h2⟩ => ⟨⟨h1, fun h => h2 (Or.inl h)⟩, fun h => h2 (Or.inr h)⟩⟩
  obtain ⟨_, _, _, _, hcovmin, _, hnotwins, hcov_wit⟩ :=
    exists_optimal_mm_witness hL22 hL24 (by omega) hmm hmin
  have ⟨hq_eq, hd_eq, _⟩ := sharp_order_identities hMleh hMq hsharp
  have hd_eq' : d = s - 1 := hd_eq
  have hm_eq_rs : m = r * s + 1 := hsharp

  by_contra hs_gt3
  have hs4 : s = 4 := by omega
  have hm4 : m = 4 * r + 1 := by rw [hm_eq_rs, hs4]; ring
  have hd3 : d = 3 := by omega
  have hd3_M : (N.minor D C).minEdgeSize * (N.minor D C).tau - (N.minor D C).ground.card = 3 := hd3
  rcases Finset.card_eq_two.mp hCeq2 with ⟨x₀, y₀, hxy₀, hCeq0⟩
  have hmiss_a0 := hmiss_of_ge (by omega) a haD
  have hmiss_b0 := hmiss_of_ge (by omega) b hbD
  rcases hmiss_a0 with ⟨ca, hcaC, hmiss_ca⟩
  rcases hmiss_b0 with ⟨cb, hcbC, hmiss_cb⟩
  -- ca ≠ cb (else that special lies in no min r-edge at all)
  have hcacb : ca ≠ cb := by
    intro heq; subst heq
    rcases hcovmin ca (hC hcaC) with ⟨e, hemin, hcae⟩
    rcases hDcov.2 e hemin with ⟨u, hu⟩
    rcases Finset.mem_inter.mp hu with ⟨huD, hue⟩
    rw [hDeq] at huD
    rcases Finset.mem_insert.mp huD with rfl | hub
    · exact hmiss_ca e hemin hue hcae
    · exact hmiss_cb e hemin ((Finset.mem_singleton.mp hub) ▸ hue) hcae
  -- Rename x := cb (missed by b), y := ca (missed by a), so C = {x, y}
  set x := cb
  set y := ca
  have hxy : x ≠ y := hcacb.symm
  have hCeq : C = {x, y} := by
    have hsub : ({x, y} : Finset α) ⊆ C := by
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hcbC
      · exact (Finset.mem_singleton.mp hz') ▸ hcaC
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hxy, hCeq2])).symm
  have hxC : x ∈ C := hcbC
  have hyC : y ∈ C := hcaC
  have hxG : x ∈ N.ground := hC hxC
  have hyG : y ∈ N.ground := hC hyC
  have hmiss_ay : ∀ e ∈ N.minEdges, a ∈ e → y ∉ e := hmiss_ca
  have hmiss_bx : ∀ e ∈ N.minEdges, b ∈ e → x ∉ e := hmiss_cb
  have ha_nx : a ≠ x := fun h => Finset.disjoint_left.mp hDC haD (h ▸ hxC)
  have ha_ny : a ≠ y := fun h => Finset.disjoint_left.mp hDC haD (h ▸ hyC)
  have hb_nx : b ≠ x := fun h => Finset.disjoint_left.mp hDC hbD (h ▸ hxC)
  have hb_ny : b ≠ y := fun h => Finset.disjoint_left.mp hDC hbD (h ▸ hyC)
  -- Extract Lemma 5.1 at a and at b
  have hL51a := lemma_5_1_proved hL22 r (by omega) N hmm hmin D C hD hC hDC (by omega)
    hMleh hMq hsharp a (hactive a haD)
  have hL51b := lemma_5_1_proved hL22 r (by omega) N hmm hmin D C hD hC hDC (by omega)
    hMleh hMq hsharp b (hactive b hbD)
  rcases hL51a.2.2.1 with ⟨P, ⟨hPtr, hPcard⟩, _⟩
  rcases hL51b.2.2.1 with ⟨Q, ⟨hQtr, hQcard⟩, _⟩
  have hPprops := hL51a.2.2.2 P hPtr hPcard
  have hQprops := hL51b.2.2.2 Q hQtr hQcard
  have htrace_len := sharp_dc_trace_len hr hmin hC hDC hCeq2 hDcov hcovmin d hd3
  have ⟨hP_card, hP_subW, he_ax_priv, hform_a⟩ :=
    htrace_len a b x y haD hbD hDeq hCeq hxy hmiss_ay hmiss_bx P hPtr hPcard
      (fun hp => by have := hPprops.2.2.2.1 (by omega); omega)
      (hPprops.2.2.2.2.2.1 (by omega))
  have ⟨hQ_card, hQ_subW, he_by_priv, hform_b⟩ :=
    htrace_len b a y x hbD haD (by rw [hDeq, Finset.pair_comm]) (by rw [hCeq, Finset.pair_comm])
      hxy.symm hmiss_bx hmiss_ay Q hQtr hQcard
      (fun hp => by have := hQprops.2.2.2.1 (by omega); omega)
      (hQprops.2.2.2.2.2.1 (by omega))
  set Ua : Finset α := (W \ P).filter (fun w => insert a (insert w P) ∈ N.privateMinEdges D a)
  set Ub : Finset α := (W \ Q).filter (fun w => insert b (insert w Q) ∈ N.privateMinEdges D b)
  have hstep1 := sharp_dc_step1 hL22 hr hmm hmin hD hC hDC hMleh hq_eq hm4
  have hUa_le3 : Ua.card ≤ 3 :=
    hstep1 a b x y haD hbD hab hDeq hCeq hxy hmiss_ay P hP_card hP_subW
      (fun S hS hlt => hPprops.2.2.2.2.1 S hS (by omega)) he_ax_priv hform_a
  have hUb_le3 : Ub.card ≤ 3 :=
    hstep1 b a y x hbD haD hab.symm (by rw [hDeq, Finset.pair_comm]) (by rw [hCeq, Finset.pair_comm])
      hxy.symm hmiss_bx Q hQ_card hQ_subW
      (fun S hS hlt => hQprops.2.2.2.2.1 S hS (by omega)) he_by_priv hform_b
  -- Step 2: Set Z := W \ (P ∪ Q ∪ Ua ∪ Ub); |Z| ≥ 2r - 1 > r - 2
  set Z : Finset α := W \ (P ∪ Q ∪ Ua ∪ Ub)
  have hZ_ge : 2 * r - 1 ≤ Z.card := by
    have h1 : (P ∪ Q ∪ Ua ∪ Ub).card ≤ P.card + Q.card + Ua.card + Ub.card := by
      have := Finset.card_union_le (P ∪ Q ∪ Ua) Ub
      have := Finset.card_union_le (P ∪ Q) Ua
      have := Finset.card_union_le P Q
      omega
    have h2 : W.card - (P ∪ Q ∪ Ua ∪ Ub).card ≤ Z.card := Finset.le_card_sdiff (P ∪ Q ∪ Ua ∪ Ub) W
    have hW4 : W.card = 4 * r + 1 := hm4
    omega
  -- Every min r-edge through z ∈ Z is joint (contains both a and b)!
  have hZ_joint : ∀ z ∈ Z, ∀ e ∈ N.minEdgeStar z, a ∈ e ∧ b ∈ e := by
    intro z hz e he
    rcases Finset.mem_filter.mp he with ⟨hemin, hze⟩
    have hzW : z ∈ W := (Finset.mem_sdiff.mp hz).1
    have hzn : z ∉ P ∪ Q ∪ Ua ∪ Ub := (Finset.mem_sdiff.mp hz).2
    have hznP : z ∉ P := fun h => hzn (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
    have hznQ : z ∉ Q := fun h => hzn (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
    have hznUa : z ∉ Ua := fun h => hzn (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hznUb : z ∉ Ub := fun h => hzn (Finset.mem_union_right _ h)
    rcases hDcov.2 e hemin with ⟨u, hu⟩
    rcases Finset.mem_inter.mp hu with ⟨huD, hue⟩
    have ha_e : a ∈ e := by
      by_contra hna
      have hbe : b ∈ e := by
        rw [hDeq] at huD
        rcases Finset.mem_insert.mp huD with rfl | hub
        · exact False.elim (hna hue)
        · exact (Finset.mem_singleton.mp hub) ▸ hue
      have hepriv : e ∈ N.privateMinEdges D b := by
        refine Finset.mem_filter.mpr ⟨hemin, ?_⟩
        ext q; simp only [Finset.mem_inter, hDeq, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hqe, hq⟩ => hq.elim (fun h => False.elim (hna (h ▸ hqe))) id,
          fun h => ⟨h ▸ hbe, Or.inr h⟩⟩
      rcases hform_b e hepriv with ⟨w, hwin, rfl⟩
      rcases Finset.mem_insert.mp hze with rfl | hz2
      · exact (Finset.mem_sdiff.mp (hW_eq ▸ hzW)).2 (Finset.mem_union_left C hbD)
      · rcases Finset.mem_insert.mp hz2 with rfl | hzQ
        · rcases Finset.mem_insert.mp hwin with rfl | hwWQ
          · exact (Finset.mem_sdiff.mp (hW_eq ▸ hzW)).2 (Finset.mem_union_right D hyC)
          · exact hznUb (Finset.mem_filter.mpr ⟨hwWQ, hepriv⟩)
        · exact hznQ hzQ
    have hb_e : b ∈ e := by
      by_contra hnb
      have hepriv : e ∈ N.privateMinEdges D a := by
        refine Finset.mem_filter.mpr ⟨hemin, ?_⟩
        ext q; simp only [Finset.mem_inter, hDeq, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hqe, hq⟩ => hq.elim id (fun h => False.elim (hnb (h ▸ hqe))),
          fun h => ⟨h ▸ ha_e, Or.inl h⟩⟩
      rcases hform_a e hepriv with ⟨w, hwin, rfl⟩
      rcases Finset.mem_insert.mp hze with rfl | hz2
      · exact (Finset.mem_sdiff.mp (hW_eq ▸ hzW)).2 (Finset.mem_union_left C haD)
      · rcases Finset.mem_insert.mp hz2 with rfl | hzP
        · rcases Finset.mem_insert.mp hwin with rfl | hwWP
          · exact (Finset.mem_sdiff.mp (hW_eq ▸ hzW)).2 (Finset.mem_union_right D hxC)
          · exact hznUa (Finset.mem_filter.mpr ⟨hwWP, hepriv⟩)
        · exact hznP hzP
    exact ⟨ha_e, hb_e⟩
  have hdelZ_props := sharp_dc_delZ_props hr hmin hDC hab haD hbD hCeq hxC hyC ha_nx hb_ny hs4 hP_subW hQ_subW he_ax_priv he_by_priv hZ_joint
  -- Helper: if j ∈ Z has NO strict subset star in Z, then in any unit packing of N.delete {j},
  -- b ∈ B ↔ x ∈ B and a ∈ B ↔ y ∈ B!
  have hdelZ_min_coinc : ∀ (j : α) (hjZ : j ∈ Z)
      (_ : ∀ w ∈ Z, N.minEdgeStar w ⊆ N.minEdgeStar j → w = j)
      (t : Finset (Finset α)) (μ : Finset α → ℝ)
      (_ : ∀ B ∈ t, (N.delete {j}).IsMinCover B ∧ 0 < μ B)
      (_ : ∑ B ∈ t, μ B = 1)
      (_ : ∀ v ∈ (N.delete {j}).ground, (∑ B ∈ t, if v ∈ B then μ B else 0) ≤ 1 / (r : ℝ)),
      (∀ B ∈ t, b ∈ B → x ∈ B ∧ ∀ w ∈ Ua, w ∈ B) ∧
      (∀ B ∈ t, a ∈ B → y ∈ B ∧ ∀ w ∈ Ub, w ∈ B) := by
    intro j hjZ hjmin t μ hμ hsum1 hdom
    have ⟨hca, hcb, hbr_b, hbr_a⟩ := hdelZ_props j hjZ t μ hμ hsum1 hdom
    refine ⟨fun B hBt hbB => ?_, fun B hBt haB => ?_⟩
    · have hxB : x ∈ B := by
        by_contra hnx
        have ⟨_, _, _, _, _, hsub, h2⟩ := hbr_b B hBt hbB hnx
        change 2 ≤ (B ∩ Z).card at h2
        rcases Finset.card_pos.mp (by omega : 0 < (B ∩ Z).card) with ⟨w, hw⟩
        have ⟨hwnj, hst⟩ := hsub w hw
        exact hwnj (hjmin w (Finset.mem_inter.mp hw).2 hst)
      exact ⟨hxB, fun w hw => (hca B hBt w hw).mpr hxB⟩
    · have hyB : y ∈ B := by
        by_contra hny
        have ⟨_, _, _, _, _, hsub, h2⟩ := hbr_a B hBt haB hny
        change 2 ≤ (B ∩ Z).card at h2
        rcases Finset.card_pos.mp (by omega : 0 < (B ∩ Z).card) with ⟨w, hw⟩
        have ⟨hwnj, hst⟩ := hsub w hw
        exact hwnj (hjmin w (Finset.mem_inter.mp hw).2 hst)
      exact ⟨hyB, fun w hw => (hcb B hBt w hw).mpr hyB⟩
  -- Step 2 conclusions: Ua disjoint from Q ∪ Ub, Ub disjoint from P, and Ua ∪ Ub disjoint from all joint min r-edges
  have hZ_ne : Z.Nonempty := Finset.card_pos.mp (by omega)
  rcases Finset.exists_min_image Z (fun z => (N.minEdgeStar z).card) hZ_ne with ⟨j₀, hj₀Z, hj₀min⟩
  have hj₀_min_sub : ∀ w ∈ Z, N.minEdgeStar w ⊆ N.minEdgeStar j₀ → w = j₀ := by
    intro w hwZ hsub
    by_contra hne
    have heq := Finset.eq_of_subset_of_card_le hsub (hj₀min w hwZ)
    exact hnotwins w (Finset.mem_sdiff.mp (hW_eq ▸ (Finset.mem_sdiff.mp hwZ).1)).1
      j₀ (Finset.mem_sdiff.mp (hW_eq ▸ (Finset.mem_sdiff.mp hj₀Z).1)).1 hne heq
  have hj₀G : j₀ ∈ N.ground := (Finset.mem_sdiff.mp (hW_eq ▸ (Finset.mem_sdiff.mp hj₀Z).1)).1
  have hNj₀_ri := delete_singleton_isRIdeal hmm hj₀G
  have he_by_j₀ : insert b (insert y Q) ∈ (N.delete {j₀}).edges := by
    have hemin := (Finset.mem_filter.mp he_by_priv).1
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hemin).1,
      Finset.disjoint_singleton_right.mpr fun hj => ?_⟩
    have ha_in := (hZ_joint j₀ hj₀Z _ (Finset.mem_filter.mpr ⟨hemin, hj⟩)).1
    have : a ∈ insert b (insert y Q) ∩ D := Finset.mem_inter.mpr ⟨ha_in, haD⟩
    rw [(Finset.mem_filter.mp he_by_priv).2] at this
    exact hab (Finset.mem_singleton.mp this)
  have he_ax_j₀ : insert a (insert x P) ∈ (N.delete {j₀}).edges := by
    have hemin := (Finset.mem_filter.mp he_ax_priv).1
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hemin).1,
      Finset.disjoint_singleton_right.mpr fun hj => ?_⟩
    have hb_in := (hZ_joint j₀ hj₀Z _ (Finset.mem_filter.mpr ⟨hemin, hj⟩)).2
    have : b ∈ insert a (insert x P) ∩ D := Finset.mem_inter.mpr ⟨hb_in, hbD⟩
    rw [(Finset.mem_filter.mp he_ax_priv).2] at this
    exact hab (Finset.mem_singleton.mp this).symm
  rcases unit_rIdeal_packing hL22 (by omega) ⟨_, he_by_j₀⟩
    (fun e he => hmin ▸ Clutter.minEdgeSize_le_card (Finset.mem_filter.mp he).1) hNj₀_ri with
    ⟨t₀, μ₀, hμ₀, hsum₀, hdom₀⟩
  have hUa_disj_QUb : Disjoint Ua (Q ∪ Ub) := by
    have ⟨hmb, _⟩ := hdelZ_min_coinc j₀ hj₀Z hj₀_min_sub t₀ μ₀ hμ₀ hsum₀ hdom₀
    have he_by_c : (insert b (insert y Q)).card = r :=
      hmin ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp he_by_priv).1).2
    rcases exists_cover_mem_of_tight_unit (by omega) hμ₀ hsum₀ hdom₀ he_by_j₀ he_by_c
      (Finset.mem_insert_self _ _) with ⟨B, hBt, hbB⟩
    have ⟨_, hUaB⟩ := hmb B hBt hbB
    have hbt := (packing_tight_unit (by omega) hμ₀ hsum₀ hdom₀ he_by_j₀ he_by_c).1 B hBt
    rw [Finset.disjoint_left]; intro w hwUa hwQUb
    have hwB := hUaB w hwUa
    rcases Finset.mem_union.mp hwQUb with hwQ | hwUb
    · have hbw : b ≠ w := fun h =>
        (Finset.mem_sdiff.mp (hW_eq ▸ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwUa).1).1)).2
          (Finset.mem_union_left C (h ▸ hbD))
      have hsub : ({b, w} : Finset α) ⊆ B ∩ insert b (insert y Q) := by
        intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact Finset.mem_inter.mpr ⟨hbB, Finset.mem_insert_self _ _⟩
        · exact (Finset.mem_singleton.mp hq') ▸
            Finset.mem_inter.mpr ⟨hwB, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwQ)⟩
      have := Finset.card_le_card hsub; rw [Finset.card_pair hbw, hbt] at this; omega
    · have hpriv := (Finset.mem_filter.mp hwUb).2
      have hminw := (Finset.mem_filter.mp hpriv).1
      have hdelw : insert b (insert w Q) ∈ (N.delete {j₀}).edges := by
        refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hminw).1,
          Finset.disjoint_singleton_right.mpr fun hj => ?_⟩
        have ha_in := (hZ_joint j₀ hj₀Z _ (Finset.mem_filter.mpr ⟨hminw, hj⟩)).1
        have : a ∈ insert b (insert w Q) ∩ D := Finset.mem_inter.mpr ⟨ha_in, haD⟩
        rw [(Finset.mem_filter.mp hpriv).2] at this; exact hab (Finset.mem_singleton.mp this)
      have hwt := (packing_tight_unit (by omega) hμ₀ hsum₀ hdom₀ hdelw
        (hmin ▸ (Finset.mem_filter.mp hminw).2)).1 B hBt
      have hbw : b ≠ w := fun h =>
        (Finset.mem_sdiff.mp (hW_eq ▸ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwUa).1).1)).2
          (Finset.mem_union_left C (h ▸ hbD))
      have hsub : ({b, w} : Finset α) ⊆ B ∩ insert b (insert w Q) := by
        intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact Finset.mem_inter.mpr ⟨hbB, Finset.mem_insert_self _ _⟩
        · rw [Finset.mem_singleton.mp hq']
          exact Finset.mem_inter.mpr ⟨hwB, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      have := Finset.card_le_card hsub; rw [Finset.card_pair hbw, hwt] at this; omega
  -- No vertex of Ua lies in any joint min r-edge!
  have hUa_disj_joint : ∀ F₀ ∈ N.minEdges, a ∈ F₀ → b ∈ F₀ → Disjoint Ua F₀ := by
    intro F₀ hF₀min haF₀ hbF₀
    have hF₀E := (Finset.mem_filter.mp hF₀min).1
    have hF₀c : F₀.card = r := hmin ▸ (Finset.mem_filter.mp hF₀min).2
    have hF₀W_le : (F₀ ∩ W).card ≤ r - 2 := by
      have hsub : F₀ ∩ W ⊆ (F₀.erase a).erase b := fun q hq => by
        rcases Finset.mem_inter.mp hq with ⟨hqF, hqW⟩
        have hnot := (Finset.mem_sdiff.mp (hW_eq ▸ hqW)).2
        exact Finset.mem_erase.mpr ⟨fun h => hnot (Finset.mem_union_left C (h ▸ hbD)),
          Finset.mem_erase.mpr ⟨fun h => hnot (Finset.mem_union_left C (h ▸ haD)), hqF⟩⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hbF₀⟩),
        Finset.card_erase_of_mem haF₀, hF₀c] at h1
      exact h1
    have hZF₀_ne : (Z \ F₀).Nonempty := by
      have hsub : Z ∩ F₀ ⊆ F₀ ∩ W := fun q hq =>
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hq).2, (Finset.mem_sdiff.mp (Finset.mem_inter.mp hq).1).1⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_sdiff_add_card_inter Z F₀
      exact Finset.card_pos.mp (by omega)
    rcases Finset.exists_min_image (Z \ F₀) (fun z => (N.minEdgeStar z).card) hZF₀_ne with
      ⟨j, hj_mem, hj_min⟩
    rcases Finset.mem_sdiff.mp hj_mem with ⟨hjZ, hjnF₀⟩
    have hj_min_all : ∀ w ∈ Z, N.minEdgeStar w ⊆ N.minEdgeStar j → w = j := by
      intro w hwZ hsub
      have hwnF₀ : w ∉ F₀ := fun hwF₀ =>
        hjnF₀ (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hF₀min, hwF₀⟩))).2
      by_contra hne
      have heq := Finset.eq_of_subset_of_card_le hsub (hj_min w (Finset.mem_sdiff.mpr ⟨hwZ, hwnF₀⟩))
      exact hnotwins w (Finset.mem_sdiff.mp (hW_eq ▸ (Finset.mem_sdiff.mp hwZ).1)).1
        j (Finset.mem_sdiff.mp (hW_eq ▸ (Finset.mem_sdiff.mp hjZ).1)).1 hne heq
    have hjG : j ∈ N.ground := (Finset.mem_sdiff.mp (hW_eq ▸ (Finset.mem_sdiff.mp hjZ).1)).1
    have hF₀_del : F₀ ∈ (N.delete {j}).edges :=
      Finset.mem_filter.mpr ⟨hF₀E, Finset.disjoint_singleton_right.mpr hjnF₀⟩
    rcases unit_rIdeal_packing hL22 (by omega) ⟨F₀, hF₀_del⟩
      (fun e he => hmin ▸ Clutter.minEdgeSize_le_card (Finset.mem_filter.mp he).1)
      (delete_singleton_isRIdeal hmm hjG) with ⟨t, μ, hμ, hsum1, hdom⟩
    have ⟨hmb, _⟩ := hdelZ_min_coinc j hjZ hj_min_all t μ hμ hsum1 hdom
    rcases exists_cover_mem_of_tight_unit (by omega) hμ hsum1 hdom hF₀_del hF₀c hbF₀ with
      ⟨B, hBt, hbB⟩
    have ⟨_, hUaB⟩ := hmb B hBt hbB
    have hFt := (packing_tight_unit (by omega) hμ hsum1 hdom hF₀_del hF₀c).1 B hBt
    rw [Finset.disjoint_left]; intro w hwUa hwF₀
    have hbw : b ≠ w := fun h =>
      (Finset.mem_sdiff.mp (hW_eq ▸ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwUa).1).1)).2
        (Finset.mem_union_left C (h ▸ hbD))
    have hsub : ({b, w} : Finset α) ⊆ B ∩ F₀ := by
      intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact Finset.mem_inter.mpr ⟨hbB, hbF₀⟩
      · exact (Finset.mem_singleton.mp hq') ▸ Finset.mem_inter.mpr ⟨hUaB w hwUa, hwF₀⟩
    have := Finset.card_le_card hsub; rw [Finset.card_pair hbw, hFt] at this; omega
  -- Step 3: T := insert b (insert x Ua) is a cover of N!
  set T : Finset α := insert b (insert x Ua)
  have hT_cov : N.IsCover T := sharp_dc_T_isCover hL22 hr hmm hmin hcovmin hnotwins hD hC hDC hDcov hab hDeq haD hbD hCeq hxC hyC ha_nx hb_ny hmiss_bx hs4 hP_subW hQ_subW he_ax_priv he_by_priv hform_a hform_b hZ_ne hZ_joint hUa_disj_QUb hUa_disj_joint
  -- Apply Lemma 2.4(4) to nonempty cover T to get F ∈ N.edges with (F \ T).card ≤ r - 2
  rcases hcov_wit T ⟨b, Finset.mem_insert_self _ _⟩ hT_cov with ⟨F, hFE, hFT_le⟩
  have hZ_disj_T : Disjoint Z T := by
    rw [Finset.disjoint_left]; intro z hzZ hzT
    have hzW := (Finset.mem_sdiff.mp hzZ).1
    have hzn := (Finset.mem_sdiff.mp hzZ).2
    rcases Finset.mem_insert.mp hzT with rfl | hz2
    · exact (Finset.mem_sdiff.mp (hW_eq ▸ hzW)).2 (Finset.mem_union_left C hbD)
    · rcases Finset.mem_insert.mp hz2 with rfl | hzUa
      · exact (Finset.mem_sdiff.mp (hW_eq ▸ hzW)).2 (Finset.mem_union_right D hxC)
      · exact hzn (Finset.mem_union_left _ (Finset.mem_union_right _ hzUa))
  have hZF_ne : (Z \ F).Nonempty := by
    have hsub : Z ∩ F ⊆ F \ T := fun q hq =>
      Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hq).2,
        Finset.disjoint_left.mp hZ_disj_T (Finset.mem_inter.mp hq).1⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_sdiff_add_card_inter Z F
    exact Finset.card_pos.mp (by omega)
  rcases Finset.exists_min_image (Z \ F) (fun z => (N.minEdgeStar z).card) hZF_ne with
    ⟨j, hj_mem, hj_min⟩
  rcases Finset.mem_sdiff.mp hj_mem with ⟨hjZ, hjnF⟩
  have hj_smaller_in_FT : ∀ w ∈ Z, w ≠ j → N.minEdgeStar w ⊆ N.minEdgeStar j → w ∈ F \ T := by
    intro w hwZ hwnj hsub
    have hwF : w ∈ F := by
      by_contra hwnF
      have heq := Finset.eq_of_subset_of_card_le hsub (hj_min w (Finset.mem_sdiff.mpr ⟨hwZ, hwnF⟩))
      exact hnotwins w (Finset.mem_sdiff.mp (hW_eq ▸ (Finset.mem_sdiff.mp hwZ).1)).1
        j (Finset.mem_sdiff.mp (hW_eq ▸ (Finset.mem_sdiff.mp hjZ).1)).1 hwnj heq
    exact Finset.mem_sdiff.mpr ⟨hwF, Finset.disjoint_left.mp hZ_disj_T hwZ⟩
  -- Take unit 1/r-packing on N.delete {j} and count expected hits in F \ T!
  have hjG : j ∈ N.ground := (Finset.mem_sdiff.mp (hW_eq ▸ (Finset.mem_sdiff.mp hjZ).1)).1
  have hF_del : F ∈ (N.delete {j}).edges :=
    Finset.mem_filter.mpr ⟨hFE, Finset.disjoint_singleton_right.mpr hjnF⟩
  rcases unit_rIdeal_packing hL22 (by omega) ⟨F, hF_del⟩
    (fun e he => hmin ▸ Clutter.minEdgeSize_le_card (Finset.mem_filter.mp he).1)
    (delete_singleton_isRIdeal hmm hjG) with ⟨t, μ, hμ, hsum1, hdom⟩
  have ⟨hca, _, hbr_b, _⟩ := hdelZ_props j hjZ t μ hμ hsum1 hdom
  have he_ax_del : insert a (insert x P) ∈ (N.delete {j}).edges := by
    have hmina := (Finset.mem_filter.mp he_ax_priv).1
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmina).1,
      Finset.disjoint_singleton_right.mpr fun hj => ?_⟩
    have hb_in := (hZ_joint j hjZ _ (Finset.mem_filter.mpr ⟨hmina, hj⟩)).2
    have : b ∈ insert a (insert x P) ∩ D := Finset.mem_inter.mpr ⟨hb_in, hbD⟩
    rw [(Finset.mem_filter.mp he_ax_priv).2] at this; exact hab (Finset.mem_singleton.mp this).symm
  have hx_sat : (∑ B ∈ t, if x ∈ B then μ B else 0) = 1 / (r : ℝ) :=
    (packing_tight_unit (by omega) hμ hsum1 hdom he_ax_del
      (hmin ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp he_ax_priv).1).2)).2
      x (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  set t_b0 := t.filter (fun B => b ∈ B ∧ x ∉ B)
  set t_disj := t.filter (fun B => b ∉ B ∧ x ∉ B)
  set δ₀ : ℝ := ∑ B ∈ t_b0, μ B
  have hδ₀_nn : 0 ≤ δ₀ := Finset.sum_nonneg fun B hB => le_of_lt (hμ B (Finset.mem_filter.mp hB).1).2
  have hdisj_mass : ∑ B ∈ t_disj, μ B = 1 - 1 / (r : ℝ) - δ₀ := by
    have hpart : ∑ B ∈ t, μ B =
        (∑ B ∈ t, if x ∈ B then μ B else 0) + (∑ B ∈ t_b0, μ B) + (∑ B ∈ t_disj, μ B) := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun B _ => by
        by_cases hxB : x ∈ B <;> by_cases hbB : b ∈ B <;> simp [hxB, hbB]
    linarith
  -- Upper bound: ∑_{B ∈ t} μ B * |B ∩ (F \ T)| ≤ |F \ T| / r ≤ (r - 2) / r
  have hupper : ∑ B ∈ t, μ B * ((B ∩ (F \ T)).card : ℝ) ≤ ((r - 2 : ℕ) : ℝ) / (r : ℝ) := by
    have hswap : ∑ B ∈ t, μ B * ((B ∩ (F \ T)).card : ℝ) =
        ∑ v ∈ F \ T, ∑ B ∈ t, if v ∈ B then μ B else 0 := by
      calc ∑ B ∈ t, μ B * ((B ∩ (F \ T)).card : ℝ)
          = ∑ B ∈ t, ∑ v ∈ F \ T, if v ∈ B then μ B else 0 := by
            refine Finset.sum_congr rfl fun B _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            congr 2; congr 1; ext v; simp [Finset.mem_inter, and_comm]
        _ = ∑ v ∈ F \ T, ∑ B ∈ t, if v ∈ B then μ B else 0 := Finset.sum_comm
    rw [hswap]
    have hle1 : ∑ v ∈ F \ T, (∑ B ∈ t, if v ∈ B then μ B else 0) ≤
        ∑ _v ∈ F \ T, (1 / (r : ℝ)) := by
      refine Finset.sum_le_sum fun v hv => ?_
      have hvG : v ∈ N.ground := N.subset_ground F hFE (Finset.mem_sdiff.mp hv).1
      have hvnj : v ≠ j := fun h => hjnF (h ▸ (Finset.mem_sdiff.mp hv).1)
      exact hdom v (Finset.mem_sdiff.mpr ⟨hvG, Finset.notMem_singleton.mpr hvnj⟩)
    have hsum_c : (∑ _v ∈ F \ T, (1 / (r : ℝ))) = ((F \ T).card : ℝ) / (r : ℝ) := by
      simp [div_eq_mul_inv]
    have hcast : ((F \ T).card : ℝ) ≤ ((r - 2 : ℕ) : ℝ) := by exact_mod_cast hFT_le
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hdiv_le : ((F \ T).card : ℝ) / (r : ℝ) ≤ ((r - 2 : ℕ) : ℝ) / (r : ℝ) :=
      div_le_div_of_nonneg_right hcast (le_of_lt hrpos)
    linarith
  -- Lower bound: ∑_{B ∈ t} μ B * |B ∩ (F \ T)| ≥ (1 - 1/r - δ₀) + 2 δ₀ = 1 - 1/r + δ₀
  have hlower : 1 - 1 / (r : ℝ) + δ₀ ≤ ∑ B ∈ t, μ B * ((B ∩ (F \ T)).card : ℝ) := by
    have hdisj_sets : Disjoint t_disj t_b0 := by
      rw [Finset.disjoint_left]; intro B h1 h2
      exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    have hsub_t : t_disj ∪ t_b0 ⊆ t :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hge1 : (∑ B ∈ t_disj, μ B * ((B ∩ (F \ T)).card : ℝ)) +
        (∑ B ∈ t_b0, μ B * ((B ∩ (F \ T)).card : ℝ)) ≤
        ∑ B ∈ t, μ B * ((B ∩ (F \ T)).card : ℝ) := by
      rw [← Finset.sum_union hdisj_sets]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_t
        (fun B hBt _ => mul_nonneg (le_of_lt (hμ B hBt).2) (Nat.cast_nonneg _))
    have hdisj_ge : ∑ B ∈ t_disj, μ B ≤ ∑ B ∈ t_disj, μ B * ((B ∩ (F \ T)).card : ℝ) := by
      refine Finset.sum_le_sum fun B hB => ?_
      rcases Finset.mem_filter.mp hB with ⟨hBt, hnb, hnx⟩
      rcases (hμ B hBt).1.1.2 F hF_del with ⟨v, hv⟩
      rcases Finset.mem_inter.mp hv with ⟨hvB, hvF⟩
      have hvnT : v ∉ T := fun hvT => by
        rcases Finset.mem_insert.mp hvT with rfl | hv2
        · exact hnb hvB
        · rcases Finset.mem_insert.mp hv2 with rfl | hvUa
          · exact hnx hvB
          · exact hnx ((hca B hBt v hvUa).mp hvB)
      have h1 : (1 : ℝ) ≤ ((B ∩ (F \ T)).card : ℝ) := by
        exact_mod_cast Finset.one_le_card.mpr
          ⟨v, Finset.mem_inter.mpr ⟨hvB, Finset.mem_sdiff.mpr ⟨hvF, hvnT⟩⟩⟩
      nlinarith [(hμ B hBt).2]
    have hb0_ge : 2 * δ₀ ≤ ∑ B ∈ t_b0, μ B * ((B ∩ (F \ T)).card : ℝ) := by
      have h2mul : 2 * δ₀ = ∑ B ∈ t_b0, μ B * 2 := by
        rw [← Finset.sum_mul, mul_comm]
      rw [h2mul]
      refine Finset.sum_le_sum fun B hB => ?_
      rcases Finset.mem_filter.mp hB with ⟨hBt, hbB, hnx⟩
      have ⟨_, _, _, _, _, hsub, hBZ2⟩ := hbr_b B hBt hbB hnx
      have hBZ_sub_FT : B ∩ Z ⊆ B ∩ (F \ T) := fun w hw =>
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
          hj_smaller_in_FT w (Finset.mem_inter.mp hw).2 (hsub w hw).1 (hsub w hw).2⟩
      have h2 : (2 : ℝ) ≤ ((B ∩ (F \ T)).card : ℝ) := by
        exact_mod_cast le_trans hBZ2 (Finset.card_le_card hBZ_sub_FT)
      nlinarith [(hμ B hBt).2]
    linarith
  -- Contradiction: 1 - 1/r ≤ (r - 2)/r!
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hmul : (r : ℝ) * (1 - 1 / (r : ℝ)) ≤ (r : ℝ) * (((r - 2 : ℕ) : ℝ) / (r : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hrpos)
  have hrne : (r : ℝ) ≠ 0 := ne_of_gt hrpos
  have hlhs : (r : ℝ) * (1 - 1 / (r : ℝ)) = (r : ℝ) - 1 := by
    rw [mul_sub, mul_one, mul_one_div_cancel hrne]
  have hrhs : (r : ℝ) * (((r - 2 : ℕ) : ℝ) / (r : ℝ)) = ((r - 2 : ℕ) : ℝ) :=
    mul_div_cancel₀ _ hrne
  have hcast2 : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  linarith

set_option maxHeartbeats 800000 in
/-- Theorem 5.4 (`thm:sharp-dc`): All-rank sharp-order `(2, 1)` noncycle and `(2, 2)`
exclusions for all `r ≥ 4`. -/
theorem theorem_5_4_proved (hL22 : Lemma22Poly α) (hL24 : Lemma24BasicMM α)
    (r : ℕ) (hr : 4 ≤ r) (N : Clutter α)
    (hmm : N.IsMinorMinimalNonRIdeal r) (hmin : N.minEdgeSize = r)
    (htau2 : 2 ≤ N.minEdgesClutter.tau)
    (D C : Finset α) (hD : D ⊆ N.ground) (hC : C ⊆ N.ground) (hDC : Disjoint D C)
    (hD2 : D.card = 2) (hC1 : 1 ≤ C.card) (hC2 : C.card ≤ r - 2)
    (hMleh : (N.minor D C).HasLehmanCore)
    (hMq : r + 1 ≤ (N.minor D C).minEdgeSize)
    (hsharp : (N.minor D C).ground.card = r * (N.minor D C).tau + 1) :
    let s := (N.minor D C).tau
    s ≤ C.card + 2 ∧
    (s = C.card + 2 →
      ∀ u ∈ D, ∃ c ∈ C, ∀ e ∈ N.minEdges, u ∈ e → c ∉ e) ∧
    (C.card = 1 → s = 2) ∧
    (C.card = 2 → s ≤ 3) := by
  classical
  dsimp only
  set M := N.minor D C
  set W := M.ground
  set m := W.card
  set s := M.tau
  set d := M.minEdgeSize * s - m
  have hW_eq : W = N.ground \ (D ∪ C) := by
    ext x; simp only [W, M, Clutter.minor, Clutter.delete, Clutter.contract,
      Finset.mem_sdiff, Finset.mem_union]; tauto
  obtain ⟨_, _, _, _, hcovmin, _, hnotwins, hcov_wit⟩ :=
    exists_optimal_mm_witness hL22 hL24 (by omega) hmm hmin
  have ⟨hq_eq, hd_eq, _⟩ := sharp_order_identities hMleh hMq hsharp
  have hq_eq' : M.minEdgeSize = r + 1 := hq_eq
  have hd_eq' : d = s - 1 := hd_eq
  have hm_eq_rs : m = r * s + 1 := hsharp
  have ⟨_, _, _, hmat⟩ := lehman_core_bounds hMleh
  have hs2 : 2 ≤ s := hMleh.2.2.1
  rcases Finset.card_eq_two.mp hD2 with ⟨a, b, hab, hDeq⟩
  have haD : a ∈ D := hDeq ▸ Finset.mem_insert_self a {b}
  have hbD : b ∈ D := hDeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have haG : a ∈ N.ground := hD haD
  have hbG : b ∈ N.ground := hD hbD
  -- D covers N.minEdgesClutter (since every M-edge has size ≥ r + 1)
  have hDcov : N.minEdgesClutter.IsCover D := by
    refine ⟨hD, fun e he => ?_⟩
    by_contra hdisj
    have hdisj' : Disjoint e D := by
      rw [Finset.disjoint_left]; intro x hxe hxD
      exact hdisj ⟨x, Finset.mem_inter.mpr ⟨hxD, hxe⟩⟩
    have heE : e ∈ N.edges := (Finset.mem_filter.mp he).1
    have he_del : e ∈ (N.delete D).edges := Finset.mem_filter.mpr ⟨heE, hdisj'⟩
    rcases Clutter.exists_minimalize_subset (S := (N.delete D).edges.image (fun f => f \ C))
      (Finset.mem_image.mpr ⟨e, he_del, rfl⟩) with ⟨e', he'M, he'sub⟩
    have hge : r + 1 ≤ e'.card := hq_eq ▸ Clutter.minEdgeSize_le_card he'M
    have hle : e'.card ≤ r := by
      calc e'.card ≤ (e \ C).card := Finset.card_le_card he'sub
        _ ≤ e.card := Finset.card_le_card Finset.sdiff_subset
        _ = r := hmin ▸ (Finset.mem_filter.mp he).2
    omega
  -- Both a and b are active roots (since tau(N_r) ≥ 2)
  have hactive : ∀ u ∈ D, N.IsActiveRoot D u := by
    intro u huD
    refine ⟨huD, ?_⟩
    -- Let v be the other vertex of D; {v} cannot cover N_r
    have hv_ex : ∃ v ∈ D, v ≠ u ∧ D = {u, v} := by
      rw [hDeq] at huD
      rcases Finset.mem_insert.mp huD with rfl | hub
      · exact ⟨b, hbD, hab.symm, hDeq⟩
      · rcases Finset.mem_singleton.mp hub with rfl
        exact ⟨a, haD, hab, by rw [hDeq, Finset.pair_comm]⟩
    rcases hv_ex with ⟨v, hvD, hvu, hDuv⟩
    have hnot_v : ¬ N.minEdgesClutter.IsCover {v} := fun hcov => by
      have hle := tau_le_card_of_isCover hcov
      simp at hle; omega
    have hex : ∃ e ∈ N.minEdges, v ∉ e := by
      by_contra hall; push Not at hall
      exact hnot_v ⟨Finset.singleton_subset_iff.mpr (hD hvD),
        fun e he => ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self v, hall e he⟩⟩⟩
    rcases hex with ⟨e, hemin, hvne⟩
    rcases hDcov.2 e hemin with ⟨w, hw⟩
    rcases Finset.mem_inter.mp hw with ⟨hwD, hwe⟩
    have hwu : w = u := by
      rw [hDuv] at hwD
      rcases Finset.mem_insert.mp hwD with rfl | hwb
      · rfl
      · exact False.elim (hvne ((Finset.mem_singleton.mp hwb) ▸ hwe))
    refine ⟨e, Finset.mem_filter.mpr ⟨hemin, ?_⟩⟩
    ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hxe, hxD⟩
      rw [hDuv] at hxD
      rcases Finset.mem_insert.mp hxD with rfl | hxv
      · rfl
      · exact False.elim (hvne ((Finset.mem_singleton.mp hxv) ▸ hxe))
    · rintro rfl; exact ⟨hwu ▸ hwe, huD⟩
  -- Key helper from Lemma 5.3: if s ≥ |C| + 2, then every root u ∈ D misses some c ∈ C in all min r-edges
  have hmiss_of_ge : C.card + 2 ≤ s → ∀ u ∈ D, ∃ c ∈ C, ∀ e ∈ N.minEdges, u ∈ e → c ∉ e := by
    intro hs_ge u huD
    by_contra hcovC
    push Not at hcovC
    have hother : ∃ v ∈ D, u ≠ v ∧ D = {u, v} := by
      rw [hDeq] at huD
      rcases Finset.mem_insert.mp huD with rfl | hub
      · exact ⟨b, hbD, hab, hDeq⟩
      · rcases Finset.mem_singleton.mp hub with rfl
        exact ⟨a, haD, hab.symm, by rw [hDeq, Finset.pair_comm]⟩
    rcases hother with ⟨v, hvD, huv, hDuv⟩
    have hv_act : N.IsActiveRoot D v := hactive v hvD
    have hL51v := lemma_5_1_proved hL22 r (by omega) N hmm hmin D C hD hC hDC (by omega)
      hMleh hMq hsharp v hv_act
    rcases hL51v.2.2.1 with ⟨Q, ⟨hQtr, hQcard⟩, _⟩
    have hQprops := hL51v.2.2.2 Q hQtr hQcard
    rcases Finset.mem_image.mp hQtr with ⟨ev, hev_priv, hQeq⟩
    have hCd : C.card < d := by omega
    have hQsub : ∀ e ∈ N.privateMinEdges D v, Q ⊆ e := hQprops.2.2.2.2.2.1 hCd
    let Hv := (N.ground \ ({u, v} ∪ C)).filter (fun w => ∀ e ∈ N.privateMinEdges {u, v} v, w ∈ e)
    have hP0 : ev ∩ (N.ground \ ({u, v} ∪ C)) ⊆ Hv := by
      intro w hw
      refine Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hw).2, fun e he => ?_⟩
      rw [← hDuv] at he hw
      have hwQ : w ∈ Q := hQeq ▸ hw
      exact hQsub e he hwQ
    -- Pick a witness for each c ∈ C
    let wit : α → Finset α := fun c =>
      if hc : c ∈ C then Classical.choose (hcovC c hc) else ∅
    have hwit : ∀ c ∈ C, wit c ∈ N.minEdges ∧ u ∈ wit c ∧ c ∈ wit c := by
      intro c hc
      simp only [wit, hc, ↓reduceDIte]
      rcases Classical.choose_spec (hcovC c hc) with ⟨h1, h2, h3⟩
      exact ⟨h1, h2, h3⟩
    let K := C.biUnion (fun c => wit c ∩ (N.ground \ ({u, v} ∪ C)))
    -- Cardinality bound: |K| ≤ |C|*(r-2) and |Hv| ≤ r-1
    have hK_le : K.card ≤ C.card * (r - 2) := by
      calc K.card ≤ ∑ c ∈ C, (wit c ∩ (N.ground \ ({u, v} ∪ C))).card := Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ C, (r - 2) := by
            refine Finset.sum_le_sum fun c hc => ?_
            have h1 := hwit c hc
            have huc : u ≠ c := fun h =>
              Finset.disjoint_left.mp hDC huD (h ▸ hc)
            have hsub : wit c ∩ (N.ground \ ({u, v} ∪ C)) ⊆ ((wit c).erase u).erase c := by
              intro x hx
              rcases Finset.mem_inter.mp hx with ⟨hxw, hxs⟩
              have hnot := (Finset.mem_sdiff.mp hxs).2
              refine Finset.mem_erase.mpr ⟨fun h => hnot (Finset.mem_union_right _ (h ▸ hc)),
                Finset.mem_erase.mpr ⟨fun h => hnot (Finset.mem_union_left _
                  (h ▸ Finset.mem_insert_self u {v})), hxw⟩⟩
            have hle := Finset.card_le_card hsub
            have hce : c ∈ (wit c).erase u := Finset.mem_erase.mpr ⟨huc.symm, h1.2.2⟩
            have hwcard : (wit c).card = r := hmin ▸ (Finset.mem_filter.mp h1.1).2
            rw [Finset.card_erase_of_mem hce, Finset.card_erase_of_mem h1.2.1, hwcard] at hle
            exact hle
        _ = C.card * (r - 2) := by simp
    have hHv_le : Hv.card ≤ r - 1 := by
      rcases hv_act.2 with ⟨e0, he0⟩
      have he0' : e0 ∈ N.privateMinEdges {u, v} v := hDuv ▸ he0
      have hv_e0 : v ∈ e0 := (Finset.mem_inter.mp
        ((Finset.mem_filter.mp he0).2.symm ▸ Finset.mem_singleton_self v)).1
      have hsub : Hv ⊆ e0.erase v := fun w hw => by
        rcases Finset.mem_filter.mp hw with ⟨hwS, hall⟩
        exact Finset.mem_erase.mpr ⟨fun h =>
          (Finset.mem_sdiff.mp hwS).2 (Finset.mem_union_left C
            (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v))), hall e0 he0'⟩
      have hle := Finset.card_le_card hsub
      have he0card : e0.card = r := hmin ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp he0).1).2
      rw [Finset.card_erase_of_mem hv_e0, he0card] at hle
      exact hle
    have hWcard_eq : (N.ground \ ({u, v} ∪ C)).card = r * s + 1 := by
      rw [← hDuv, ← hW_eq]; exact hsharp
    have hKH_lt : (K ∪ Hv).card < (N.ground \ ({u, v} ∪ C)).card := by
      have h1 : (K ∪ Hv).card ≤ K.card + Hv.card := Finset.card_union_le K Hv
      have h2 : C.card * (r - 2) + (r - 1) < r * (C.card + 2) + 1 := by
        have hcr : C.card * (r - 2) + C.card * 2 = C.card * r := by
          rw [← Nat.mul_add]; congr 1; omega
        have hr_exp : r * (C.card + 2) = C.card * r + 2 * r := by ring
        omega
      have h3 : r * (C.card + 2) + 1 ≤ r * s + 1 := by nlinarith
      omega
    have hsite : ((N.ground \ ({u, v} ∪ C)) \ (K ∪ Hv)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : N.ground \ ({u, v} ∪ C) ⊆ K ∪ Hv := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.card_le_card hsub
      omega
    exact lemma_5_3_proved hL22 hL24 r (by omega) N hmm hmin u v huv C
      (hDuv ▸ hD) hC (hDuv ▸ hDC) (Finset.card_pos.mp (by omega))
      (hDuv ▸ hDcov) (by rw [← hDuv]; change 3 ≤ s; omega)
      ev (hDuv ▸ hev_priv) Hv rfl hP0 wit hwit K rfl hsite
  -- Part (1): s ≤ |C| + 2
  have hs_le : s ≤ C.card + 2 := by
    have hL51a := lemma_5_1_proved hL22 r (by omega) N hmm hmin D C hD hC hDC (by omega)
      hMleh hMq hsharp a (hactive a haD)
    rcases hL51a.2.2.1 with ⟨P, ⟨hPtr, hPcard⟩, _⟩
    have hPprops := hL51a.2.2.2 P hPtr hPcard
    have hs_le3 : s ≤ C.card + 3 := hPprops.2.2.2.2.2.2 hC2
    by_contra hgt
    have hs_eq : s = C.card + 3 := by omega
    have hd_eq3 : d = C.card + 2 := by omega
    -- P comes from some a-private edge ea; check 0 < P.card
    rcases Finset.mem_image.mp hPtr with ⟨ea, hea_priv, hPeq⟩
    have heaE : ea ∈ N.edges := (Finset.mem_filter.mp hea_priv).1
    have heaD : ea ∩ D = {a} := (Finset.mem_filter.mp hea_priv).2
    have ha_ea : a ∈ ea := (Finset.mem_inter.mp (heaD.symm ▸ Finset.mem_singleton_self a)).1
    have hea_sub : ea ⊆ insert a (C ∪ P) := by
      intro x hx
      by_cases hxD : x ∈ D
      · have : x ∈ ea ∩ D := Finset.mem_inter.mpr ⟨hx, hxD⟩
        rw [heaD] at this; exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp this))
      · by_cases hxC : x ∈ C
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left P hxC)
        · refine Finset.mem_insert_of_mem (Finset.mem_union_right C ?_)
          rw [← hPeq]
          exact Finset.mem_inter.mpr ⟨hx, Finset.mem_sdiff.mpr
            ⟨N.subset_ground ea heaE hx, by simp [hxD, hxC]⟩⟩
    have hea_ge : r ≤ ea.card := hmin ▸ Clutter.minEdgeSize_le_card heaE
    have hP_pos : 0 < P.card := by
      have h1 := Finset.card_le_card hea_sub
      have h2 := Finset.card_insert_le a (C ∪ P)
      have h3 := Finset.card_union_le C P
      omega
    have hhd : P.card + d ≤ r + 1 := by
      have h51 := hPprops.2.2.2.1 (by omega)
      rw [← hPcard] at h51
      change P.card + d ≤ r + 1 at h51
      exact h51
    -- Thus ea.card = r AND C ⊆ ea!
    have h1 := Finset.card_le_card hea_sub
    have h2 := Finset.card_insert_le a (C ∪ P)
    have h3 := Finset.card_union_le C P
    have hea_card : ea.card = r := by omega
    have hea_min : ea ∈ N.minEdges := Finset.mem_filter.mpr ⟨heaE, by rw [hmin, hea_card]⟩
    have hC_sub_ea : C ⊆ ea := by
      intro c hc
      by_contra hnc
      have hea_sub' : ea ⊆ insert a (C.erase c ∪ P) := by
        intro x hx
        have h := hea_sub hx
        rcases Finset.mem_insert.mp h with rfl | hCP
        · exact Finset.mem_insert_self _ _
        · rcases Finset.mem_union.mp hCP with hxC | hxP
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left P
              (Finset.mem_erase.mpr ⟨fun h => hnc (h ▸ hx), hxC⟩))
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hxP)
      have h1' := Finset.card_le_card hea_sub'
      have h2' := Finset.card_insert_le a (C.erase c ∪ P)
      have h3' := Finset.card_union_le (C.erase c) P
      rw [Finset.card_erase_of_mem hc] at h3'
      omega
    rcases hmiss_of_ge (by omega) a haD with ⟨c, hcC, hmiss⟩
    exact hmiss ea hea_min ha_ea (hC_sub_ea hcC)
  -- Part (2): |C| = 1 → s = 2
  have hpart2 : C.card = 1 → s = 2 := by
    intro hCeq1
    rcases Finset.card_eq_one.mp hCeq1 with ⟨c, rfl⟩
    by_contra hsne2
    have hs3 : s = 3 := by omega
    have hma := hmiss_of_ge (by simp [hs3]) a haD
    have hmb := hmiss_of_ge (by simp [hs3]) b hbD
    rcases hma with ⟨c1, hc1, hmiss_a⟩
    rcases hmb with ⟨c2, hc2, hmiss_b⟩
    rw [Finset.mem_singleton.mp hc1] at hmiss_a
    rw [Finset.mem_singleton.mp hc2] at hmiss_b
    rcases hcovmin c (hC (Finset.mem_singleton_self c)) with ⟨e, hemin, hce⟩
    rcases hDcov.2 e hemin with ⟨u, hu⟩
    rcases Finset.mem_inter.mp hu with ⟨huD, hue⟩
    rw [hDeq] at huD
    rcases Finset.mem_insert.mp huD with rfl | hub
    · exact hmiss_a e hemin hue hce
    · exact hmiss_b e hemin ((Finset.mem_singleton.mp hub) ▸ hue) hce
  -- Part (3): |C| = 2 → s ≤ 3
  have hpart3 : C.card = 2 → s ≤ 3 := fun hCeq2 =>
    sharp_dc_part3_C2 hL22 hL24 hr hmm hmin hD hC hDC hD2 hMleh hMq hsharp hab hDeq haD hbD hDcov hactive hs_le hmiss_of_ge hCeq2
  exact ⟨hs_le, fun h => hmiss_of_ge (by omega), hpart2, hpart3⟩

end Proofs

end DingClutter
