/-
Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import DingClutter.Defs.Core
public import DingClutter.Defs.Constructions
public import DingClutter.Proofs.ClutterBasics
public import DingClutter.Proofs.CommonApexBase
public import DingClutter.Proofs.Balinski
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 (Part 2): Boundary Exclusion for `r ∈ {6, 7, 8, 9}` and Closure of `r = 6, 7`

Unconditional proof (parametrized on Section 2) of Theorem 4.3 (`thm:boundary-r67`),
using `Balinski.balinski_decomposition`, `theorem_4_1_proved`, and `lemma_4_2_proved`.
-/

@[expose] public section

open scoped BigOperators

namespace DingClutter

namespace Proofs

variable {α : Type*} [DecidableEq α]

/-! ### Odd-Cycle Alternating Split Helper -/

/-- Split an odd cycle `C` of length `2ℓ + 1` into two edge lists `(light, heavy)` of lengths
`ℓ` and `ℓ + 1` respectively, such that:
- `light` avoids vertex `C.vtx p` and hits every other vertex of `C` once,
- `heavy` hits `C.vtx p` twice and every other vertex of `C` once,
- every cycle edge appears once in `light ++ heavy`. -/
private lemma oddCycle_split {G : Balinski.Multigraph α (Finset α)} (C : Balinski.OddCycle G)
    (p : Fin C.len) :
    ∃ (light heavy : List (Finset α)),
      light.length = C.len / 2 ∧
      heavy.length = C.len / 2 + 1 ∧
      (∀ B ∈ light, B ∈ C.edgeSet) ∧
      (∀ B ∈ heavy, B ∈ C.edgeSet) ∧
      (∀ B : Finset α, light.count B + heavy.count B = if B ∈ C.edgeSet then 1 else 0) ∧
      (∀ v ∈ C.vertSet,
        (light.filter (fun B => v ∈ G.ends B)).length = (if v = C.vtx p then 0 else 1) ∧
        (heavy.filter (fun B => v ∈ G.ends B)).length = (if v = C.vtx p then 2 else 1)) ∧
      (∀ v, v ∉ C.vertSet →
        (light.filter (fun B => v ∈ G.ends B)).length = 0 ∧
        (heavy.filter (fun B => v ∈ G.ends B)).length = 0) := by
  rcases C.odd_len with ⟨ℓ, hlen⟩
  have hL : C.len = 2 * ℓ + 1 := hlen
  have hLpos : 0 < C.len := by omega
  let rotEdge : ℕ → Finset α := fun t => C.edge ⟨(p.val + t) % C.len, Nat.mod_lt _ hLpos⟩
  let light : List (Finset α) := (List.range ℓ).map (fun j => rotEdge (2 * j + 1))
  let heavy : List (Finset α) := (List.range (ℓ + 1)).map (fun j => rotEdge (2 * j))
  have hrot_inj : ∀ t₁ < C.len, ∀ t₂ < C.len, rotEdge t₁ = rotEdge t₂ → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 := congrArg Fin.val (C.edge_inj heq)
    simp only at h1
    have hp := p.isLt
    by_cases a1 : p.val + t₁ < C.len <;> by_cases a2 : p.val + t₂ < C.len
    · rw [Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt a2] at h1; omega
    · rw [Nat.mod_eq_of_lt a1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt a2] at h1; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
  have hrot_vtx : ∀ t : ℕ,
      G.ends (rotEdge t) =
        {C.vtx ⟨(p.val + t) % C.len, Nat.mod_lt _ hLpos⟩,
         C.vtx ⟨(p.val + t + 1) % C.len, Nat.mod_lt _ hLpos⟩} := by
    intro t
    simp only [rotEdge]
    rw [C.edge_ends]
    congr 1; congr 1; congr 1; ext; dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have hnodup_l : light.Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range
    intro a ha b hb heq
    rw [List.mem_range] at ha hb
    have := hrot_inj (2 * a + 1) (by omega) (2 * b + 1) (by omega) heq
    omega
  have hnodup_h : heavy.Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range
    intro a ha b hb heq
    rw [List.mem_range] at ha hb
    have := hrot_inj (2 * a) (by omega) (2 * b) (by omega) heq
    omega
  have hdisj_lh : ∀ B, ¬ (B ∈ light ∧ B ∈ heavy) := by
    rintro B ⟨hl, hh⟩
    rcases List.mem_map.mp hl with ⟨a, ha, rfl⟩
    rcases List.mem_map.mp hh with ⟨b, hb, heq⟩
    rw [List.mem_range] at ha hb
    have := hrot_inj (2 * b) (by omega) (2 * a + 1) (by omega) heq
    omega
  have hrot_surj : ∀ B ∈ C.edgeSet, ∃ t < C.len, rotEdge t = B := by
    intro B hB
    rcases Finset.mem_image.mp hB with ⟨i, _, rfl⟩
    set t := (i.val + C.len - p.val) % C.len
    refine ⟨t, Nat.mod_lt _ hLpos, ?_⟩
    simp only [rotEdge]; congr 1; ext; simp only [Fin.val_mk]
    have hi := i.isLt; have hp := p.isLt
    by_cases hlt : p.val ≤ i.val
    · have ht : t = i.val - p.val := by
        simp only [t]
        have : i.val + C.len - p.val = (i.val - p.val) + C.len := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [ht, Nat.add_sub_of_le hlt, Nat.mod_eq_of_lt hi]
    · have ht : t = i.val + C.len - p.val := Nat.mod_eq_of_lt (by omega)
      rw [ht]
      have : p.val + (i.val + C.len - p.val) = i.val + C.len := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  refine ⟨light, heavy, by simp [light, hL]; omega, by simp [heavy, hL]; omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro B hB
    rcases List.mem_map.mp hB with ⟨j, _, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro B hB
    rcases List.mem_map.mp hB with ⟨j, _, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro B
    by_cases hB : B ∈ C.edgeSet
    · rw [if_pos hB]
      rcases hrot_surj B hB with ⟨t, ht, rfl⟩
      rcases Nat.even_or_odd t with ⟨j, hj⟩ | ⟨j, hj⟩
      · have hmem_h : rotEdge t ∈ heavy := List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), by
          congr 1; omega⟩
        have hnmem_l : rotEdge t ∉ light := fun hl => hdisj_lh _ ⟨hl, hmem_h⟩
        rw [List.count_eq_zero.mpr hnmem_l, List.Nodup.count hnodup_h, if_pos hmem_h]
      · have hmem_l : rotEdge t ∈ light := List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), by
          congr 1; omega⟩
        have hnmem_h : rotEdge t ∉ heavy := fun hh => hdisj_lh _ ⟨hmem_l, hh⟩
        rw [List.Nodup.count hnodup_l, if_pos hmem_l, List.count_eq_zero.mpr hnmem_h]
    · rw [if_neg hB]
      have hnl : B ∉ light := fun hl => hB (by
        rcases List.mem_map.mp hl with ⟨j, _, rfl⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hnh : B ∉ heavy := fun hh => hB (by
        rcases List.mem_map.mp hh with ⟨j, _, rfl⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
      rw [List.count_eq_zero.mpr hnl, List.count_eq_zero.mpr hnh]
  · intro v hvC
    rcases Finset.mem_image.mp hvC with ⟨i, _, rfl⟩
    -- Express i = (p + s) % C.len for unique s < C.len
    set s := (i.val + C.len - p.val) % C.len
    have hs_lt : s < C.len := Nat.mod_lt _ hLpos
    have hi_eq : C.vtx i = C.vtx ⟨(p.val + s) % C.len, Nat.mod_lt _ hLpos⟩ := by
      congr 1; ext; simp only [Fin.val_mk]
      have hi := i.isLt; have hp := p.isLt
      by_cases hlt : p.val ≤ i.val
      · have hs : s = i.val - p.val := by
          simp only [s]
          have : i.val + C.len - p.val = (i.val - p.val) + C.len := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hs, Nat.add_sub_of_le hlt, Nat.mod_eq_of_lt hi]
      · have hs : s = i.val + C.len - p.val := Nat.mod_eq_of_lt (by omega)
        rw [hs]
        have : p.val + (i.val + C.len - p.val) = i.val + C.len := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    have hmem_ends : ∀ t < C.len, C.vtx i ∈ G.ends (rotEdge t) ↔
        t = s ∨ (t + 1) % C.len = s := by
      intro t ht
      rw [hrot_vtx t, hi_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have h1 : C.vtx ⟨(p.val + s) % C.len, Nat.mod_lt _ hLpos⟩ =
          C.vtx ⟨(p.val + t) % C.len, Nat.mod_lt _ hLpos⟩ ↔ t = s := by
        constructor
        · intro heq
          have hv := congrArg Fin.val (C.vtx_inj heq)
          simp only at hv
          have hp := p.isLt
          by_cases a1 : p.val + s < C.len <;> by_cases a2 : p.val + t < C.len
          · rw [Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt a2] at hv; omega
          · rw [Nat.mod_eq_of_lt a1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt a2] at hv; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rintro rfl; rfl
      have h2 : C.vtx ⟨(p.val + s) % C.len, Nat.mod_lt _ hLpos⟩ =
          C.vtx ⟨(p.val + t + 1) % C.len, Nat.mod_lt _ hLpos⟩ ↔ (t + 1) % C.len = s := by
        constructor
        · intro heq
          have hv := congrArg Fin.val (C.vtx_inj heq)
          simp only at hv
          have hm : (p.val + t + 1) % C.len = (p.val + (t + 1) % C.len) % C.len := by
            rw [Nat.add_assoc, Nat.add_mod p.val (t + 1), Nat.add_mod p.val ((t + 1) % C.len), Nat.mod_mod]
          rw [hm] at hv
          have ht1 := Nat.mod_lt (t + 1) hLpos
          have hp := p.isLt
          by_cases a1 : p.val + s < C.len <;> by_cases a2 : p.val + (t + 1) % C.len < C.len
          · rw [Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt a2] at hv; omega
          · rw [Nat.mod_eq_of_lt a1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt a2] at hv; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
        · intro heq
          congr 1; ext; simp only [Fin.val_mk]
          have hm : (p.val + t + 1) % C.len = (p.val + (t + 1) % C.len) % C.len := by
            rw [Nat.add_assoc, Nat.add_mod p.val (t + 1), Nat.add_mod p.val ((t + 1) % C.len), Nat.mod_mod]
          rw [hm, heq]
      rw [h1, h2]
    have hfilt_l : (light.filter (fun B => C.vtx i ∈ G.ends B)).length =
        ((List.range ℓ).filter (fun j => decide (2 * j + 1 = s ∨ (2 * j + 2) % C.len = s))).length := by
      simp only [light, List.filter_map, List.length_map]
      congr 1
      refine List.filter_congr fun j hj => ?_
      rw [List.mem_range] at hj
      simp only [Function.comp_apply, decide_eq_decide]
      exact hmem_ends (2 * j + 1) (by omega)
    have hfilt_h : (heavy.filter (fun B => C.vtx i ∈ G.ends B)).length =
        ((List.range (ℓ + 1)).filter (fun j => decide (2 * j = s ∨ (2 * j + 1) % C.len = s))).length := by
      simp only [heavy, List.filter_map, List.length_map]
      congr 1
      refine List.filter_congr fun j hj => ?_
      rw [List.mem_range] at hj
      simp only [Function.comp_apply, decide_eq_decide]
      exact hmem_ends (2 * j) (by omega)
    rw [hfilt_l, hfilt_h]
    by_cases hs0 : s = 0
    · have hv_eq : C.vtx i = C.vtx p := by
        rw [hi_eq, hs0]; simp [Nat.mod_eq_of_lt p.isLt]
      rw [if_pos hv_eq, if_pos hv_eq]
      constructor
      · refine List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun j hj => ?_)
        rw [List.mem_range] at hj
        simp only [decide_eq_true_eq, not_or]
        refine ⟨by omega, ?_⟩
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · -- For heavy at s = 0: j = 0 (2*0 = 0) and j = ℓ (2*ℓ + 1 = C.len ≡ 0)
        have hfl : (List.range (ℓ + 1)).filter (fun j => decide (2 * j = s ∨ (2 * j + 1) % C.len = s)) =
            (List.range (ℓ + 1)).filter (fun j => decide (j = 0 ∨ j = ℓ)) := by
          refine List.filter_congr fun j hj => ?_
          rw [List.mem_range] at hj
          simp only [decide_eq_decide, hs0]
          constructor
          · rintro (h1 | h2)
            · left; omega
            · right
              by_cases hjℓ : j < ℓ
              · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
              · omega
          · rintro (rfl | rfl)
            · left; rfl
            · right; rw [← hL, Nat.mod_self]
        rw [hfl]
        have hnod : ((List.range (ℓ + 1)).filter (fun j => decide (j = 0 ∨ j = ℓ))).Nodup :=
          List.Nodup.filter _ List.nodup_range
        have hfin : ((List.range (ℓ + 1)).filter (fun j => decide (j = 0 ∨ j = ℓ))).toFinset = {0, ℓ} := by
          ext j; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨_, h⟩; exact h
          · rintro (rfl | rfl)
            · exact ⟨by omega, Or.inl rfl⟩
            · exact ⟨by omega, Or.inr rfl⟩
        have hℓ_ne0 : (0 : ℕ) ≠ ℓ := by have := C.len_ge3; omega
        rw [← List.toFinset_card_of_nodup hnod, hfin, Finset.card_pair hℓ_ne0]
    · have hv_ne : C.vtx i ≠ C.vtx p := by
        intro heq
        have hv := congrArg Fin.val (C.vtx_inj (hi_eq.symm.trans heq))
        simp only at hv
        have hp := p.isLt
        by_cases a1 : p.val + s < C.len
        · rw [Nat.mod_eq_of_lt a1] at hv; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      rw [if_neg hv_ne, if_neg hv_ne]
      rcases Nat.even_or_odd s with ⟨m, hm⟩ | ⟨m, hm⟩
      · -- s = 2m (1 ≤ m ≤ ℓ): light hits uniquely j = m - 1 (2j + 2 = 2m), heavy hits uniquely j = m (2j = 2m)
        have hfl : (List.range ℓ).filter (fun j => decide (2 * j + 1 = s ∨ (2 * j + 2) % C.len = s)) =
            (List.range ℓ).filter (fun j => decide (j = m - 1)) := by
          refine List.filter_congr fun j hj => ?_
          rw [List.mem_range] at hj
          simp only [decide_eq_decide]
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        have hfh : (List.range (ℓ + 1)).filter (fun j => decide (2 * j = s ∨ (2 * j + 1) % C.len = s)) =
            (List.range (ℓ + 1)).filter (fun j => decide (j = m)) := by
          refine List.filter_congr fun j hj => ?_
          rw [List.mem_range] at hj
          simp only [decide_eq_decide]
          by_cases hjℓ : j < ℓ
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
          · have hj_eq : j = ℓ := by omega
            subst hj_eq
            rw [← hL, Nat.mod_self]; omega
        rw [hfl, hfh]
        have hl1 : ((List.range ℓ).filter (fun j => decide (j = m - 1))).toFinset = {m - 1} := by
          ext j; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
            Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
        have hh1 : ((List.range (ℓ + 1)).filter (fun j => decide (j = m))).toFinset = {m} := by
          ext j; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
            Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
        rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range), hl1,
            ← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range), hh1]
        simp
      · -- s = 2m + 1 (0 ≤ m < ℓ): light hits uniquely j = m (2j+1 = s), heavy hits uniquely j = m (2j+1 = s)
        have hfl : (List.range ℓ).filter (fun j => decide (2 * j + 1 = s ∨ (2 * j + 2) % C.len = s)) =
            (List.range ℓ).filter (fun j => decide (j = m)) := by
          refine List.filter_congr fun j hj => ?_
          rw [List.mem_range] at hj
          simp only [decide_eq_decide]
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        have hfh : (List.range (ℓ + 1)).filter (fun j => decide (2 * j = s ∨ (2 * j + 1) % C.len = s)) =
            (List.range (ℓ + 1)).filter (fun j => decide (j = m)) := by
          refine List.filter_congr fun j hj => ?_
          rw [List.mem_range] at hj
          simp only [decide_eq_decide]
          by_cases hjℓ : j < ℓ
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
          · have hj_eq : j = ℓ := by omega
            subst hj_eq
            rw [← hL, Nat.mod_self]; omega
        rw [hfl, hfh]
        have hl1 : ((List.range ℓ).filter (fun j => decide (j = m))).toFinset = {m} := by
          ext j; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
            Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
        have hh1 : ((List.range (ℓ + 1)).filter (fun j => decide (j = m))).toFinset = {m} := by
          ext j; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
            Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
        rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range), hl1,
            ← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range), hh1]
        simp
  · intro v hv_nC
    have hnone : ∀ B ∈ C.edgeSet, v ∉ G.ends B := by
      intro B hB hvB
      rcases Finset.mem_image.mp hB with ⟨i, _, rfl⟩
      rw [C.edge_ends i] at hvB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvB
      rcases hvB with rfl | rfl
      · exact hv_nC (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · exact hv_nC (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    constructor
    · refine List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun B hB => ?_)
      simp only [decide_eq_true_eq]
      rcases List.mem_map.mp hB with ⟨j, _, rfl⟩
      exact hnone _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · refine List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun B hB => ?_)
      simp only [decide_eq_true_eq]
      rcases List.mem_map.mp hB with ⟨j, _, rfl⟩
      exact hnone _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

/-! ### Theorem 4.3 (`thm:boundary-r67`) -/

set_option maxHeartbeats 1600000 in
/-- Part 1 of Theorem 4.3: Boundary exclusion (`Δ = 1, n = 3r - 2, |U₁| = r - 1`) for
`r ∈ {6, 7, 8, 9}`. -/
theorem boundary_exclusion_r6789_core (hL22 : Lemma22Poly α) (hL23Jk : Lemma23Jk)
    (hL24 : Lemma24BasicMM α)
    (r : ℕ) (hr_mem : r ∈ ({6, 7, 8, 9} : Finset ℕ)) (N : Clutter α)
    (hmm : N.IsMinorMinimalNonRIdeal r) (hmin : N.minEdgeSize = r)
    (d₀ : α) (hd₀ : d₀ ∈ N.ground) (hapex : ∀ h ∈ N.minEdges, d₀ ∈ h)
    (hnext : N.nextEdgeSize = r + 1)
    (hn : N.ground.card = 3 * r - 2)
    (hU₁_eq : (N.commonApexU1 d₀).card = r - 1) :
    False := by
  have hr6 : 6 ≤ r := by fin_cases hr_mem <;> omega
  have hr9 : r ≤ 9 := by fin_cases hr_mem <;> omega
  have hr3 : 3 ≤ r := by omega
  set W := N.ground.erase d₀
  set Hlink := N.linkClutter d₀
  set N₀ := N.delete {d₀}
  set U₁ := N.commonApexU1 d₀
  set X := W \ U₁
  have hΔ : N.nextEdgeSize - r = 1 := by omega
  have hWcard : W.card = 3 * (r - 1) := by
    have h1 := Finset.card_erase_add_one hd₀; change W.card + 1 = N.ground.card at h1; omega
  have hU₁_subW : U₁ ⊆ W := Finset.filter_subset _ _
  have hXcard : X.card = 2 * (r - 1) := by
    have h1 := Finset.card_sdiff_add_card_eq_card hU₁_subW; change X.card + U₁.card = W.card at h1; omega
  have h41 := theorem_4_1_proved hL22 hL23Jk hL24 r hr3 N hmm hmin d₀ hd₀ hapex
  rcases h41 with ⟨hN₀_ne, _, _, Bset, lam, hlam, hsum_lam, hdeg_W, hBexact, hBcard_ge,
    _, _, _, hU₁_ne, _, hB_U₁, _, _, hsink_ge, hNG_le, _, _, _, _, _, _, _, _⟩
  rcases exists_optimal_mm_witness hL22 hL24 hr3 hmm hmin with
    ⟨z, hz, hδpos, hzpos, hcovmin, _, _, _⟩
  set δ : ℝ := (r : ℝ) - ∑ v ∈ N.ground, z v
  have hgap : (∑ v ∈ N.ground, z v) < (r : ℝ) := by linarith
  have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
  rcases Finset.exists_min_image X z hXne with ⟨vStar, hvStar, hvMin⟩
  have h42 := lemma_4_2_proved hL22 hL23Jk hL24 r hr6 N hmm hmin d₀ hd₀ hapex z hz hgap
    vStar hvStar hvMin
  rcases h42 with ⟨_, _, _, h42_spec⟩
  rcases h42_spec hΔ hn with ⟨_, hN₀U₁_tau, hno_part⟩
  have hno_part' := hno_part hU₁_eq
  -- Every B ∈ Bset has |B| = 3 and |B ∩ U₁| = 1, so |B \ U₁| = 2 and B \ U₁ ⊆ X
  have hrm1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (6 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr6
    linarith
  have hgr_eq : (N.contract {d₀}).ground = W := by
    ext x; simp [Clutter.contract, W, and_comm]
  have hB_card3 : ∀ B ∈ Bset, B.card = 3 := by
    have hsum3 : ∑ B ∈ Bset, lam B * (B.card : ℝ) = 3 := by
      have hdc : (W.card : ℝ) / ((r : ℝ) - 1) = ∑ B ∈ Bset, lam B * (B.card : ℝ) := by
        calc (W.card : ℝ) / ((r : ℝ) - 1)
            = ∑ _w ∈ W, (1 / ((r : ℝ) - 1)) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ = ∑ w ∈ W, (∑ B ∈ Bset, if w ∈ B then lam B else 0) :=
              Finset.sum_congr rfl fun w hw => (hdeg_W w hw).symm
          _ = ∑ B ∈ Bset, ∑ w ∈ W, if w ∈ B then lam B else 0 := Finset.sum_comm
          _ = ∑ B ∈ Bset, lam B * (B.card : ℝ) := by
              refine Finset.sum_congr rfl fun B hB => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
              congr 2; congr 1; ext w
              simp only [Finset.mem_filter]
              exact ⟨fun h => h.2, fun hw => ⟨hgr_eq ▸ (hlam B hB).1.1.1 hw, hw⟩⟩
      rw [← hdc]
      have hWc : (W.card : ℝ) = 3 * ((r : ℝ) - 1) := by
        have : (W.card : ℝ) = 3 * ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hWcard
        rw [this, Nat.cast_sub (by omega : 1 ≤ r)]; simp
      rw [hWc]; field_simp
    intro B hB
    have hdiff : ∑ B' ∈ Bset, (lam B' * (B'.card : ℝ) - lam B' * 3) = 0 := by
      rw [Finset.sum_sub_distrib, hsum3, ← Finset.sum_mul, hsum_lam]; ring
    have hnn : ∀ B' ∈ Bset, 0 ≤ lam B' * (B'.card : ℝ) - lam B' * 3 := by
      intro B' hB'
      have h3 : (3 : ℝ) ≤ (B'.card : ℝ) := by exact_mod_cast (hBcard_ge B' hB').2
      nlinarith [(hlam B' hB').2]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff B hB
    have hcard_r : (B.card : ℝ) = 3 := mul_left_cancel₀ (ne_of_gt (hlam B hB).2) (by linarith)
    exact_mod_cast hcard_r
  have hB_U₁_eq1 : ∀ B ∈ Bset, (B ∩ U₁).card = 1 := by
    have hsum1 : ∑ B ∈ Bset, lam B * ((B ∩ U₁).card : ℝ) = 1 := by
      have hdc : (U₁.card : ℝ) / ((r : ℝ) - 1) = ∑ B ∈ Bset, lam B * ((B ∩ U₁).card : ℝ) := by
        calc (U₁.card : ℝ) / ((r : ℝ) - 1)
            = ∑ _u ∈ U₁, (1 / ((r : ℝ) - 1)) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ = ∑ u ∈ U₁, (∑ B ∈ Bset, if u ∈ B then lam B else 0) :=
              Finset.sum_congr rfl fun u hu => (hdeg_W u (hU₁_subW hu)).symm
          _ = ∑ B ∈ Bset, ∑ u ∈ U₁, if u ∈ B then lam B else 0 := Finset.sum_comm
          _ = ∑ B ∈ Bset, lam B * ((B ∩ U₁).card : ℝ) := by
              refine Finset.sum_congr rfl fun B _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
              congr 2; congr 1; ext u; simp [Finset.mem_inter, and_comm]
      rw [← hdc]
      have hUc : (U₁.card : ℝ) = (r : ℝ) - 1 := by
        rw [hU₁_eq, Nat.cast_sub (by omega : 1 ≤ r)]; simp
      rw [hUc, div_self (ne_of_gt hrm1_pos)]
    intro B hB
    have hdiff : ∑ B' ∈ Bset, (lam B' * 1 - lam B' * ((B' ∩ U₁).card : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum1, ← Finset.sum_mul, hsum_lam]; ring
    have hnn : ∀ B' ∈ Bset, 0 ≤ lam B' * 1 - lam B' * ((B' ∩ U₁).card : ℝ) := by
      intro B' hB'
      have h1 : ((B' ∩ U₁).card : ℝ) ≤ 1 := by exact_mod_cast hB_U₁ B' hB'
      nlinarith [(hlam B' hB').2]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff B hB
    have hcard_r : ((B ∩ U₁).card : ℝ) = 1 := mul_left_cancel₀ (ne_of_gt (hlam B hB).2) (by linarith)
    exact_mod_cast hcard_r
  -- Build loopless multigraph G on X with edge labels B ∈ Bset and ends B \ U₁
  let G : Balinski.Multigraph α (Finset α) := {
    verts := X
    edges := Bset
    ends := fun B => B \ U₁
    ends_sub := fun B hB =>
      Finset.sdiff_subset_sdiff (hgr_eq ▸ (hlam B hB).1.1.1) (Finset.Subset.refl _)
    ends_card := fun B hB => by
      have hadd := Finset.card_sdiff_add_card_inter B U₁
      rw [hB_card3 B hB, hB_U₁_eq1 B hB] at hadd; omega
  }
  let x : Finset α → ℝ := fun B => if B ∈ Bset then ((r : ℝ) - 1) * lam B else 0
  have hx_pm : Balinski.IsFracPM G x := by
    refine ⟨fun B hB => by
        have hB' : B ∈ Bset := hB
        simp only [x, hB', ↓reduceIte]
        exact mul_nonneg (le_of_lt hrm1_pos) (le_of_lt (hlam B hB').2),
      fun B hB => by
        have hB' : B ∉ Bset := hB
        simp only [x, hB', ↓reduceIte], ?_⟩
    intro v hvX
    have hvW : v ∈ W := (Finset.mem_sdiff.mp hvX).1
    have hv_nU₁ : v ∉ U₁ := (Finset.mem_sdiff.mp hvX).2
    have hsum : ∑ B ∈ Bset, (if v ∈ B \ U₁ then x B else 0) =
        ((r : ℝ) - 1) * ∑ B ∈ Bset, (if v ∈ B then lam B else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B hB => ?_
      have hiff : v ∈ B \ U₁ ↔ v ∈ B := by simp [Finset.mem_sdiff, hv_nU₁]
      simp only [hiff, x, hB, ↓reduceIte]
      split_ifs <;> ring
    change ∑ B ∈ Bset, (if v ∈ B \ U₁ then x B else 0) = 1
    rw [hsum, hdeg_W v hvW]
    field_simp
  rcases Balinski.balinski_decomposition G x hx_pm with ⟨m, αw, xs, hαpos, hαsum, hext, hrep⟩
  -- Define "valid partition" for an extreme point xs i: two lists RED, BLUE of length r - 1 in Bset
  -- with RED.count B + BLUE.count B = 2 * xs i B, nonempty zero sets, and y_a(h) ≥ r for h ∈ N₀
  let HasValidPart (i : Fin m) : Prop :=
    ∃ (RED BLUE : List (Finset α)),
      RED.length = r - 1 ∧ BLUE.length = r - 1 ∧
      (∀ B ∈ RED, B ∈ Bset) ∧ (∀ B ∈ BLUE, B ∈ Bset) ∧
      (∀ B ∈ Bset, ((RED.count B + BLUE.count B : ℕ) : ℝ) = 2 * xs i B) ∧
      let y1 : α → ℕ := fun v => (if v = d₀ then 1 else 0) + (RED.filter (fun B => v ∈ B)).length
      let y2 : α → ℕ := fun v => (if v = d₀ then 1 else 0) + (BLUE.filter (fun B => v ∈ B)).length
      (∃ v ∈ N.ground, y1 v = 0) ∧ (∃ v ∈ N.ground, y2 v = 0) ∧
      (∀ h ∈ N₀.edges, r ≤ ∑ v ∈ h, y1 v) ∧ (∀ h ∈ N₀.edges, r ≤ ∑ v ∈ h, y2 v)
  -- Show that NOT every i : Fin m has HasValidPart i (else 2r ≤ 2 z(V) = 2r - 2δ)
  have hex_bad_i : ∃ i : Fin m, ¬ HasValidPart i := by
    by_contra hall
    push Not at hall
    have hpair_ge : ∀ i : Fin m,
        (2 * (r : ℝ)) ≤ ∑ v ∈ N.ground, z v *
          (2 * (if v = d₀ then (1 : ℝ) else 0) +
           2 * ∑ B ∈ Bset, if v ∈ B then xs i B else 0) := by
      intro i
      rcases hall i with ⟨RED, BLUE, hRl, hBl, hRmem, hBmem, hcnt, hZ1, hZ2, hN₀1, hN₀2⟩
      let y1 : α → ℕ := fun v => (if v = d₀ then 1 else 0) + (RED.filter (fun B => v ∈ B)).length
      let y2 : α → ℕ := fun v => (if v = d₀ then 1 else 0) + (BLUE.filter (fun B => v ∈ B)).length
      have hge_r : ∀ (L : List (Finset α)), L.length = r - 1 → (∀ B ∈ L, B ∈ Bset) →
          let y : α → ℕ := fun v => (if v = d₀ then 1 else 0) + (L.filter (fun B => v ∈ B)).length
          (∃ v ∈ N.ground, y v = 0) → (∀ h ∈ N₀.edges, r ≤ ∑ v ∈ h, y v) →
          (r : ℝ) ≤ ∑ v ∈ N.ground, z v * (y v : ℝ) := by
        intro L hLlen hLmem y hZ hLN₀
        let Z := N.ground.filter (fun v => y v = 0)
        have hZne : Z.Nonempty := by
          rcases hZ with ⟨v, hvG, hyv⟩; exact ⟨v, Finset.mem_filter.mpr ⟨hvG, hyv⟩⟩
        have hNZ_ideal : (N.contract Z).IsRIdeal r := by
          have h := hmm.2 ∅ Z (Finset.empty_subset _) (Finset.filter_subset _ _)
            (Finset.disjoint_empty_left _) (by simpa using hZne)
          rwa [Clutter.minor_empty_left] at h
        have hy_cov : ∀ e ∈ N.edges, r ≤ ∑ v ∈ e, y v := by
          intro e he
          by_cases hd₀e : d₀ ∈ e
          · -- e contains d₀: y d₀ = 1 and every B ∈ L covers N / {d₀} hence hits e \ {d₀}
            have hsum_L : ∑ v ∈ e, (L.filter (fun B => v ∈ B)).length ≥ L.length := by
              -- Each B ∈ L meets e at some vertex v ∈ e (since B covers N)
              have hlist : ∀ (L' : List (Finset α)), (∀ B ∈ L', B ∈ Bset) →
                  L'.length ≤ ∑ v ∈ e, (L'.filter (fun B => v ∈ B)).length := by
                intro L'
                induction L' with
                | nil => intro _; simp
                | cons B rest ih =>
                  intro hmem
                  have hB := hmem B (List.mem_cons_self)
                  have hcovB : N.IsCover B := Clutter.isCover_of_contract (hlam B hB).1.1
                  rcases hcovB.2 e he with ⟨x, hx⟩
                  rw [Finset.mem_inter] at hx
                  have hih := ih (fun B' hB' => hmem B' (List.mem_cons_of_mem _ hB'))
                  have hstep : ∑ v ∈ e, ((B :: rest).filter (fun B' => v ∈ B')).length =
                      ∑ v ∈ e, ((if v ∈ B then 1 else 0) + (rest.filter (fun B' => v ∈ B')).length) := by
                    refine Finset.sum_congr rfl fun v _ => ?_
                    by_cases hvb : v ∈ B <;> simp [hvb, Nat.add_comm]
                  rw [hstep, Finset.sum_add_distrib]
                  have hpos1 : 1 ≤ ∑ v ∈ e, (if v ∈ B then 1 else 0) := by
                    have h1 : (if x ∈ B then 1 else 0) = 1 := if_pos hx.1
                    calc 1 = (if x ∈ B then 1 else 0) := h1.symm
                      _ ≤ ∑ v ∈ e, (if v ∈ B then 1 else 0) :=
                        Finset.single_le_sum (f := fun v => if v ∈ B then 1 else 0) (fun _ _ => Nat.zero_le _) hx.2
                  simp only [List.length_cons]
                  omega
              exact hlist L hLmem
            have hsum_e : ∑ v ∈ e, y v = (∑ v ∈ e, if v = d₀ then 1 else 0) +
                ∑ v ∈ e, (L.filter (fun B => v ∈ B)).length := by
              simp only [y, Finset.sum_add_distrib]
            have hd₀_one : ∑ v ∈ e, (if v = d₀ then 1 else 0) = 1 := by simp [hd₀e]
            rw [hsum_e, hd₀_one]
            omega
          · exact hLN₀ e (Finset.mem_filter.mpr ⟨he, Finset.disjoint_singleton_right.mpr hd₀e⟩)
        have hy_con : (N.contract Z).IsRCover r y := by
          intro e' he'
          rcases (Clutter.mem_minimalize.mp he').1 |> Finset.mem_image.mp with ⟨e, he, rfl⟩
          have hcov := hy_cov e he
          have heq : ∑ v ∈ e \ Z, y v = ∑ v ∈ e, y v := by
            refine Finset.sum_subset Finset.sdiff_subset fun v hve hv_nsd => ?_
            have hvZ : v ∈ Z := by
              by_contra h; exact hv_nsd (Finset.mem_sdiff.mpr ⟨hve, h⟩)
            exact (Finset.mem_filter.mp hvZ).2
          rw [heq]; exact hcov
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
            ∑ v ∈ N.ground, z v * (y v : ℝ) := by
          refine Finset.sum_subset Finset.sdiff_subset fun v hvG hv_nsd => ?_
          have hvZ : v ∈ Z := by
            by_contra h; exact hv_nsd (Finset.mem_sdiff.mpr ⟨hvG, h⟩)
          rw [(Finset.mem_filter.mp hvZ).2]; simp
        linarith
      have h1 := hge_r RED hRl hRmem hZ1 hN₀1
      have h2 := hge_r BLUE hBl hBmem hZ2 hN₀2
      -- Relate y1 v + y2 v to 2*(v=d₀) + 2*∑_{B ∈ Bset, v ∈ B} xs i B
      have hadd_v : ∀ v ∈ N.ground, (y1 v : ℝ) + (y2 v : ℝ) =
          2 * (if v = d₀ then (1 : ℝ) else 0) +
          2 * ∑ B ∈ Bset, if v ∈ B then xs i B else 0 := by
        intro v _
        have hfilt_count : ∀ (L : List (Finset α)), (∀ B ∈ L, B ∈ Bset) →
            (L.filter (fun B => v ∈ B)).length = ∑ B ∈ Bset, if v ∈ B then L.count B else 0 := by
          intro L
          induction L with
          | nil => intro _; simp
          | cons B₀ rest ih =>
            intro hmem
            have hB₀ := hmem B₀ (List.mem_cons_self)
            have hih := ih (fun B hB => hmem B (List.mem_cons_of_mem _ hB))
            by_cases hvB₀ : v ∈ B₀
            · simp only [List.filter_cons, hvB₀, decide_true, ↓reduceIte, List.length_cons, hih]
              rw [← Finset.add_sum_erase Bset (fun B => if v ∈ B then (B₀ :: rest).count B else 0) hB₀,
                ← Finset.add_sum_erase Bset (fun B => if v ∈ B then rest.count B else 0) hB₀]
              simp only [hvB₀, ↓reduceIte, List.count_cons_self]
              have hrest : ∑ B ∈ Bset.erase B₀, (if v ∈ B then (B₀ :: rest).count B else 0) =
                  ∑ B ∈ Bset.erase B₀, (if v ∈ B then rest.count B else 0) := by
                refine Finset.sum_congr rfl fun B hB => ?_
                have hne : B ≠ B₀ := (Finset.mem_erase.mp hB).1
                simp [List.count_cons, beq_false_of_ne hne.symm]
              rw [hrest]; omega
            · simp only [List.filter_cons, hvB₀, decide_false, Bool.false_eq_true, ↓reduceIte, hih]
              refine Finset.sum_congr rfl fun B _ => ?_
              by_cases hBB₀ : B = B₀
              · subst hBB₀; simp only [hvB₀, ↓reduceIte]
              · simp [List.count_cons, beq_false_of_ne (Ne.symm hBB₀)]
        have hR := hfilt_count RED hRmem
        have hB := hfilt_count BLUE hBmem
        simp only [y1, y2, hR, hB]
        push_cast
        have hsum_comb :
            (∑ B ∈ Bset, if v ∈ B then (RED.count B : ℝ) else 0) +
            (∑ B ∈ Bset, if v ∈ B then (BLUE.count B : ℝ) else 0) =
            2 * ∑ B ∈ Bset, if v ∈ B then xs i B else 0 := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun B hB => ?_
          split_ifs
          · have hc := hcnt B hB; push_cast at hc; linarith
          · ring
        linarith
      have hsum_comb : ∑ v ∈ N.ground, z v * (y1 v : ℝ) + ∑ v ∈ N.ground, z v * (y2 v : ℝ) =
          ∑ v ∈ N.ground, z v * (2 * (if v = d₀ then (1 : ℝ) else 0) +
            2 * ∑ B ∈ Bset, if v ∈ B then xs i B else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [← mul_add, hadd_v v hv]
      linarith
    -- Average hpair_ge over αw i
    have havg : (2 * (r : ℝ)) ≤ ∑ i : Fin m, αw i *
        ∑ v ∈ N.ground, z v * (2 * (if v = d₀ then (1 : ℝ) else 0) +
          2 * ∑ B ∈ Bset, if v ∈ B then xs i B else 0) := by
      calc (2 * (r : ℝ)) = ∑ i : Fin m, αw i * (2 * (r : ℝ)) := by
            rw [← Finset.sum_mul, hαsum, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hpair_ge i) (le_of_lt (hαpos i))
    have havg_eq : ∑ i : Fin m, αw i *
        ∑ v ∈ N.ground, z v * (2 * (if v = d₀ then (1 : ℝ) else 0) +
          2 * ∑ B ∈ Bset, if v ∈ B then xs i B else 0) = 2 * ∑ v ∈ N.ground, z v := by
      calc _ = ∑ i : Fin m, ∑ v ∈ N.ground, αw i * (z v * (2 * (if v = d₀ then (1 : ℝ) else 0) +
              2 * ∑ B ∈ Bset, if v ∈ B then xs i B else 0)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        _ = ∑ v ∈ N.ground, ∑ i : Fin m, αw i * (z v * (2 * (if v = d₀ then (1 : ℝ) else 0) +
              2 * ∑ B ∈ Bset, if v ∈ B then xs i B else 0)) := Finset.sum_comm
        _ = ∑ v ∈ N.ground, z v * (2 * (if v = d₀ then (1 : ℝ) else 0) +
              2 * ∑ B ∈ Bset, if v ∈ B then x B else 0) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            have h1 : ∑ i : Fin m, αw i * (z v * (2 * (if v = d₀ then (1 : ℝ) else 0) +
                2 * ∑ B ∈ Bset, if v ∈ B then xs i B else 0)) =
                z v * (2 * (if v = d₀ then (1 : ℝ) else 0) * (∑ i : Fin m, αw i) +
                2 * ∑ B ∈ Bset, if v ∈ B then (∑ i : Fin m, αw i * xs i B) else 0) := by
              have hswap : ∑ i : Fin m, αw i * (∑ B ∈ Bset, if v ∈ B then xs i B else 0) =
                  ∑ B ∈ Bset, if v ∈ B then (∑ i : Fin m, αw i * xs i B) else 0 := by
                calc ∑ i : Fin m, αw i * (∑ B ∈ Bset, if v ∈ B then xs i B else 0)
                    = ∑ i : Fin m, ∑ B ∈ Bset, if v ∈ B then αw i * xs i B else 0 := by
                      refine Finset.sum_congr rfl fun i _ => ?_
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B _ => by split_ifs <;> ring
                  _ = ∑ B ∈ Bset, ∑ i : Fin m, if v ∈ B then αw i * xs i B else 0 := Finset.sum_comm
                  _ = ∑ B ∈ Bset, if v ∈ B then (∑ i : Fin m, αw i * xs i B) else 0 := by
                      refine Finset.sum_congr rfl fun B _ => by split_ifs <;> simp
              rw [← hswap]
              rw [Finset.mul_sum (s := Finset.univ) (a := 2 * (if v = d₀ then (1 : ℝ) else 0)),
                Finset.mul_sum (s := Finset.univ) (a := (2 : ℝ)),
                mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
            rw [h1, hαsum, mul_one]
            congr 2; congr 1; refine Finset.sum_congr rfl fun B _ => ?_
            split_ifs
            · exact (hrep B).symm
            · rfl
        _ = 2 * ∑ v ∈ N.ground, z v := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v hv => ?_
            by_cases hvd : v = d₀
            · rw [hvd]
              have h0 : ∑ B ∈ Bset, (if d₀ ∈ B then x B else 0) = 0 :=
                Finset.sum_eq_zero fun B hB => ite_eq_right_iff.mpr (fun h =>
                  False.elim ((Finset.mem_erase.mp (hgr_eq ▸ (hlam B hB).1.1.1 h)).1 rfl))
              rw [h0]; simp; ring
            · have hvW : v ∈ W := Finset.mem_erase.mpr ⟨hvd, hv⟩
              have hsum1 : ∑ B ∈ Bset, (if v ∈ B then x B else 0) = 1 := by
                have : ∑ B ∈ Bset, (if v ∈ B then x B else 0) =
                    ((r : ℝ) - 1) * ∑ B ∈ Bset, (if v ∈ B then lam B else 0) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun B hB => by
                    simp only [x, hB, ↓reduceIte]; split_ifs <;> ring
                rw [this, hdeg_W v hvW]; field_simp
              rw [hsum1, if_neg hvd]; ring
    linarith
  -- Fix the extreme point xs i₀ admitting NO valid partition!
  rcases hex_bad_i with ⟨i₀, hbad⟩
  rcases hext i₀ with ⟨hpm_i, hvals_i, k2, cycles, hk2_sub, hk2_1, h1_k2, hk2_disj,
    hcyc_half, hhalf_cyc, hcyc_disj, hk2_cyc_disj, hverts_cov⟩
  -- Count vertices in X covered by k2 and cycles: X.card = 2 * k2.card + ∑ C ∈ cycles, C.len
  have hX_count : 2 * k2.card + (cycles.map Balinski.OddCycle.len).sum = 2 * (r - 1) := by
    have hdisj_list : ∀ (cs : List (Balinski.OddCycle G)),
        cs.Pairwise (fun C₁ C₂ => Disjoint C₁.vertSet C₂.vertSet) →
        (cs.foldr (fun (C : Balinski.OddCycle G) acc => C.vertSet ∪ acc) ∅).card = (cs.map Balinski.OddCycle.len).sum := by
      intro cs
      induction cs with
      | nil => intro _; simp
      | cons C rest ih =>
        intro hpw
        rcases List.pairwise_cons.mp hpw with ⟨hhead, htail⟩
        simp only [List.foldr_cons, List.map_cons, List.sum_cons]
        have hdisj_u : Disjoint C.vertSet (rest.foldr (fun (C' : Balinski.OddCycle G) acc => C'.vertSet ∪ acc) ∅) := by
          rw [Finset.disjoint_left]
          intro v hvC hvU
          have hex : ∀ (l : List (Balinski.OddCycle G)),
              v ∈ l.foldr (fun (C' : Balinski.OddCycle G) acc => C'.vertSet ∪ acc) ∅ →
              ∃ C' ∈ l, v ∈ C'.vertSet := by
            intro l; induction l with
            | nil => intro h; simp at h
            | cons C₁ r₁ ihr =>
              intro h; simp only [List.foldr_cons, Finset.mem_union] at h
              rcases h with h1 | h2
              · exact ⟨C₁, List.mem_cons_self, h1⟩
              · rcases ihr h2 with ⟨C', hC', hvC'⟩
                exact ⟨C', List.mem_cons_of_mem _ hC', hvC'⟩
          rcases hex rest hvU with ⟨C', hC', hvC'⟩
          exact Finset.disjoint_left.mp (hhead C' hC') hvC hvC'
        rw [Finset.card_union_of_disjoint hdisj_u, C.vertSet_card, ih htail]
    let cycVerts := cycles.foldr (fun (C : Balinski.OddCycle G) acc => C.vertSet ∪ acc) ∅
    have hmem_cycVerts : ∀ v, v ∈ cycVerts ↔ ∃ C ∈ cycles, v ∈ C.vertSet := by
      have hgen : ∀ (cs : List (Balinski.OddCycle G)) (v : α),
          v ∈ cs.foldr (fun (C : Balinski.OddCycle G) acc => C.vertSet ∪ acc) ∅ ↔ ∃ C ∈ cs, v ∈ C.vertSet := by
        intro cs v
        induction cs with
        | nil => simp
        | cons C rest ih => simp [ih]
      exact hgen cycles
    have hX_eq : X = k2.biUnion (fun B => B \ U₁) ∪ cycVerts := by
      ext v
      simp only [Finset.mem_union, Finset.mem_biUnion, hmem_cycVerts]
      constructor
      · exact hverts_cov v
      · rintro (⟨B, hB, hvB⟩ | ⟨C, hC, hvC⟩)
        · exact G.ends_sub B (hk2_sub hB) hvB
        · rcases Finset.mem_image.mp hvC with ⟨j, _, rfl⟩; exact C.vtx_mem j
    have hdisj_k2_cyc : Disjoint (k2.biUnion (fun B => B \ U₁)) cycVerts := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_biUnion.mp hv1 with ⟨B, hB, hvB⟩
      rcases (hmem_cycVerts v).mp hv2 with ⟨C, hC, hvC⟩
      exact Finset.disjoint_left.mp (hk2_cyc_disj B hB C hC) hvB hvC
    have hk2_bi : (k2.biUnion (fun B => B \ U₁)).card = 2 * k2.card := by
      rw [Finset.card_biUnion (fun B₁ hB₁ B₂ hB₂ hne => hk2_disj B₁ hB₁ B₂ hB₂ hne)]
      calc ∑ B ∈ k2, (B \ U₁).card = ∑ _B ∈ k2, 2 :=
            Finset.sum_congr rfl fun B hB => G.ends_card B (hk2_sub hB)
        _ = 2 * k2.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hXcard, hX_eq, Finset.card_union_of_disjoint hdisj_k2_cyc, hk2_bi,
      hdisj_list cycles hcyc_disj]
  -- Each cycle has odd length ≥ 3, so cycles.length is even and 3 * cycles.length ≤ 2*(r - 1) ≤ 16
  have hcyc_even : Even cycles.length := by
    have hsum_par : ∀ (cs : List (Balinski.OddCycle G)),
        (Even (cs.map Balinski.OddCycle.len).sum ↔ Even cs.length) := by
      intro cs
      induction cs with
      | nil => simp
      | cons C rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rcases C.odd_len with ⟨a, ha⟩
        constructor
        · intro ⟨b, hb⟩
          have : Even (rest.map Balinski.OddCycle.len).sum ↔ False := by
            simp only [iff_false]; intro ⟨c, hc⟩; omega
          have hro : Odd rest.length := by
            rcases Nat.even_or_odd rest.length with he | ho
            · exact False.elim (this.mp (ih.mpr he))
            · exact ho
          rcases hro with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
        · intro ⟨k, hk⟩
          have hro : ¬ Even rest.length := fun ⟨j, hj⟩ => by omega
          have hso : Odd (rest.map Balinski.OddCycle.len).sum := by
            rcases Nat.even_or_odd (rest.map Balinski.OddCycle.len).sum with he | ho
            · exact False.elim (hro (ih.mp he))
            · exact ho
          rcases hso with ⟨c, hc⟩; exact ⟨a + c + 1, by omega⟩
    have hsum_even : Even (cycles.map Balinski.OddCycle.len).sum :=
      ⟨r - 1 - k2.card, by omega⟩
    exact (hsum_par cycles).mp hsum_even
  have hcyc_len_le : 3 * cycles.length ≤ (cycles.map Balinski.OddCycle.len).sum := by
    have hgen : ∀ (cs : List (Balinski.OddCycle G)),
        3 * cs.length ≤ (cs.map Balinski.OddCycle.len).sum := by
      intro cs
      induction cs with
      | nil => simp
      | cons C rest ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have h3 := C.len_ge3
        omega
    exact hgen cycles
  letI : DecidableEq (Balinski.OddCycle G) := Classical.decEq _
  letI : BEq (Balinski.OddCycle G) := instBEqOfDecidableEq
  -- Helper: given a choice of balanced heavy/light cycles and distinguished vertices,
  -- construct RED, BLUE and check that if every h ∈ N₀.edges avoids having all X-elements in the
  -- RED/BLUE zero sets, we get HasValidPart i₀!
  have build_part : ∀ (blueHeavy redHeavy : List (Balinski.OddCycle G)),
      blueHeavy.length = redHeavy.length →
      (∀ C, cycles.count C = blueHeavy.count C + redHeavy.count C) →
      ∀ (pBlue : ∀ C ∈ blueHeavy, Fin C.len) (pRed : ∀ C ∈ redHeavy, Fin C.len),
      let zerosR : Finset α := blueHeavy.attach.toFinset.image (fun p => p.1.vtx (pBlue p.1 p.2))
      let zerosB : Finset α := redHeavy.attach.toFinset.image (fun p => p.1.vtx (pRed p.1 p.2))
      (zerosR.Nonempty ∨ k2.card = r - 1) →
      (∀ h ∈ N₀.edges, ¬ (h \ U₁ ⊆ zerosR)) →
      (∀ h ∈ N₀.edges, ¬ (h \ U₁ ⊆ zerosB)) →
      HasValidPart i₀ := by
    intro blueHeavy redHeavy hlen_eq hperm pBlue pRed zerosR zerosB hZne hN₀R hN₀B
    -- Helper: split each cycle in blueHeavy (light → RED, heavy → BLUE) and in redHeavy (heavy → RED, light → BLUE)
    have hex_b : ∀ (L : List (Balinski.OddCycle G)) (p : ∀ C ∈ L, Fin C.len),
        (∀ C ∈ L, C ∈ cycles) →
        ∃ (eLight eHeavy : List (Finset α)),
          eLight.length = (L.map (fun C => C.len / 2)).sum ∧
          eHeavy.length = (L.map (fun C => C.len / 2 + 1)).sum ∧
          (∀ B ∈ eLight, B ∈ Bset) ∧ (∀ B ∈ eHeavy, B ∈ Bset) ∧
          (∀ B, eLight.count B + eHeavy.count B = (L.map (fun C => if B ∈ C.edgeSet then 1 else 0)).sum) ∧
          (∀ v, (eLight.filter (fun B => v ∈ B \ U₁)).length =
            (L.attach.map (fun q =>
              if v ∈ q.1.vertSet then (if v = q.1.vtx (p q.1 q.2) then 0 else 1) else 0)).sum) ∧
          (∀ v, (eHeavy.filter (fun B => v ∈ B \ U₁)).length =
            (L.attach.map (fun q =>
              if v ∈ q.1.vertSet then (if v = q.1.vtx (p q.1 q.2) then 2 else 1) else 0)).sum) := by
      intro L
      induction L with
      | nil =>
        intro _ _; exact ⟨[], [], by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
      | cons C rest ih =>
        intro p hLmem
        rcases oddCycle_split C (p C (List.mem_cons_self)) with
          ⟨l1, h1, hl1, hh1, hl1m, hh1m, hcnt1, hdeg_in, hdeg_out⟩
        rcases ih (fun C' hC' => p C' (List.mem_cons_of_mem _ hC'))
          (fun C' hC' => hLmem C' (List.mem_cons_of_mem _ hC')) with
          ⟨l2, h2, hl2, hh2, hl2m, hh2m, hcnt2, hdl2, hdh2⟩
        refine ⟨l1 ++ l2, h1 ++ h2, by simp [hl1, hl2], by simp [hh1, hh2], ?_, ?_, ?_, ?_, ?_⟩
        · intro B hB; rcases List.mem_append.mp hB with h | h
          · rcases Finset.mem_image.mp (hl1m B h) with ⟨j, _, rfl⟩; exact C.edge_mem j
          · exact hl2m B h
        · intro B hB; rcases List.mem_append.mp hB with h | h
          · rcases Finset.mem_image.mp (hh1m B h) with ⟨j, _, rfl⟩; exact C.edge_mem j
          · exact hh2m B h
        · intro B
          simp only [List.count_append, List.map_cons, List.sum_cons]
          have := hcnt1 B; have := hcnt2 B; omega
        · intro v
          simp only [List.filter_append, List.length_append, hdl2 v, List.attach_cons,
            List.map_cons, List.map_map, List.sum_cons]
          congr 1
          by_cases hvC : v ∈ C.vertSet
          · rw [if_pos hvC]; exact (hdeg_in v hvC).1
          · rw [if_neg hvC]; exact (hdeg_out v hvC).1
        · intro v
          simp only [List.filter_append, List.length_append, hdh2 v, List.attach_cons,
            List.map_cons, List.map_map, List.sum_cons]
          congr 1
          by_cases hvC : v ∈ C.vertSet
          · rw [if_pos hvC]; exact (hdeg_in v hvC).2
          · rw [if_neg hvC]; exact (hdeg_out v hvC).2
    have hbh_sub : ∀ C ∈ blueHeavy, C ∈ cycles := fun C hC =>
      List.count_pos_iff.mp (by have := hperm C; have := List.count_pos_iff.mpr hC; omega)
    have hrh_sub : ∀ C ∈ redHeavy, C ∈ cycles := fun C hC =>
      List.count_pos_iff.mp (by have := hperm C; have := List.count_pos_iff.mpr hC; omega)
    rcases hex_b blueHeavy pBlue hbh_sub with ⟨bL, bH, hbLl, hbHl, hbLm, hbHm, hbCnt, hbDL, hbDH⟩
    rcases hex_b redHeavy pRed hrh_sub with ⟨rL, rH, hrLl, hrHl, hrLm, hrHm, hrCnt, hrDL, hrDH⟩
    let RED := k2.toList ++ bL ++ rH
    let BLUE := k2.toList ++ bH ++ rL
    -- Check lengths = r - 1
    have hsum_half : ∀ (L : List (Balinski.OddCycle G)),
        2 * (L.map (fun C => C.len / 2)).sum + L.length = (L.map Balinski.OddCycle.len).sum := by
      intro L; induction L with
      | nil => simp
      | cons C rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rcases C.odd_len with ⟨a, ha⟩; omega
    have hsum_half1 : ∀ (L : List (Balinski.OddCycle G)),
        (L.map (fun C => C.len / 2 + 1)).sum = (L.map (fun C => C.len / 2)).sum + L.length := by
      intro L; induction L with
      | nil => simp
      | cons C rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    have hperm_len_sum : (cycles.map Balinski.OddCycle.len).sum =
        (blueHeavy.map Balinski.OddCycle.len).sum + (redHeavy.map Balinski.OddCycle.len).sum := by
      have h1 : ∀ (f : Balinski.OddCycle G → ℕ),
          (cycles.map f).sum = (blueHeavy.map f).sum + (redHeavy.map f).sum := by
        intro f
        have hperm' : cycles.Perm (blueHeavy ++ redHeavy) :=
          List.perm_iff_count.mpr fun C => by rw [List.count_append]; exact hperm C
        rw [(hperm'.map f).sum_eq, List.map_append, List.sum_append]
      exact h1 Balinski.OddCycle.len
    have hRED_len : RED.length = r - 1 := by
      simp only [RED, List.length_append, Finset.length_toList, hbLl, hrHl, hsum_half1]
      have h1 := hsum_half blueHeavy
      have h2 := hsum_half redHeavy
      omega
    have hBLUE_len : BLUE.length = r - 1 := by
      simp only [BLUE, List.length_append, Finset.length_toList, hbHl, hrLl, hsum_half1]
      have h1 := hsum_half blueHeavy
      have h2 := hsum_half redHeavy
      omega
    have hRED_mem : ∀ B ∈ RED, B ∈ Bset := by
      intro B hB
      simp only [RED, List.mem_append, Finset.mem_toList] at hB
      rcases hB with (h | h) | h
      · exact hk2_sub h
      · exact hbLm B h
      · exact hrHm B h
    have hBLUE_mem : ∀ B ∈ BLUE, B ∈ Bset := by
      intro B hB
      simp only [BLUE, List.mem_append, Finset.mem_toList] at hB
      rcases hB with (h | h) | h
      · exact hk2_sub h
      · exact hbHm B h
      · exact hrLm B h
    have hcount_eq : ∀ B ∈ Bset, ((RED.count B + BLUE.count B : ℕ) : ℝ) = 2 * xs i₀ B := by
      intro B hB
      have hsum_cnt : RED.count B + BLUE.count B =
          2 * (if B ∈ k2 then 1 else 0) +
          (cycles.map (fun C => if B ∈ C.edgeSet then 1 else 0)).sum := by
        have hperm' : cycles.Perm (blueHeavy ++ redHeavy) :=
          List.perm_iff_count.mpr fun C => by rw [List.count_append]; exact hperm C
        have hcyc_sum : (cycles.map (fun C => if B ∈ C.edgeSet then 1 else 0)).sum =
            (blueHeavy.map (fun C => if B ∈ C.edgeSet then 1 else 0)).sum +
            (redHeavy.map (fun C => if B ∈ C.edgeSet then 1 else 0)).sum := by
          rw [(hperm'.map _).sum_eq, List.map_append, List.sum_append]
        have hk2_cnt : k2.toList.count B = if B ∈ k2 then 1 else 0 := by
          rw [List.Nodup.count (Finset.nodup_toList k2)]
          simp [Finset.mem_toList]
        simp only [RED, BLUE, List.count_append, hk2_cnt, hcyc_sum]
        have := hbCnt B; have := hrCnt B; omega
      rw [hsum_cnt]
      rcases hvals_i B hB with h0 | hhalf | h1
      · rw [h0]
        have hnk2 : B ∉ k2 := fun h => by have := hk2_1 B h; linarith
        have hncyc : (cycles.map (fun C => if B ∈ C.edgeSet then 1 else 0)).sum = 0 := by
          refine List.sum_eq_zero fun n hn => ?_
          rcases List.mem_map.mp hn with ⟨C, hC, rfl⟩
          exact if_neg fun hBC => by have := hcyc_half C hC B hBC; linarith
        simp [hnk2, hncyc]
      · rw [hhalf]
        have hnk2 : B ∉ k2 := fun h => by have := hk2_1 B h; linarith
        rcases hhalf_cyc B hB hhalf with ⟨C₀, hC₀, hBC₀⟩
        -- Since cycles are pairwise vertex-disjoint, C₀ is the unique cycle containing B!
        have huniq : (cycles.map (fun C => if B ∈ C.edgeSet then 1 else 0)).sum = 1 := by
          have hgen : ∀ (cs : List (Balinski.OddCycle G)),
              cs.Pairwise (fun C₁ C₂ => Disjoint C₁.vertSet C₂.vertSet) → C₀ ∈ cs →
              (cs.map (fun C => if B ∈ C.edgeSet then 1 else 0)).sum = 1 := by
            intro cs
            induction cs with
            | nil => intro _ h; simp at h
            | cons C rest ih =>
              intro hpw hmem
              rcases List.pairwise_cons.mp hpw with ⟨hhead, htail⟩
              simp only [List.map_cons, List.sum_cons]
              have hdisj_edge : ∀ C₁ C₂ : Balinski.OddCycle G, Disjoint C₁.vertSet C₂.vertSet →
                  B ∈ C₁.edgeSet → B ∉ C₂.edgeSet := by
                intro C₁ C₂ hd h1 h2
                rcases Finset.mem_image.mp h1 with ⟨j, _, hB1⟩
                rcases Finset.mem_image.mp h2 with ⟨j', _, hB2⟩
                have hv_in : C₁.vtx j ∈ G.ends (C₁.edge j) := by
                  rw [C₁.edge_ends j]; exact Finset.mem_insert_self _ _
                rw [hB1, ← hB2, C₂.edge_ends j'] at hv_in
                have hv1 : C₁.vtx j ∈ C₁.vertSet := Finset.mem_image_of_mem _ (Finset.mem_univ _)
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
                rcases hv_in with h | h
                · exact Finset.disjoint_left.mp hd hv1 (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
                · exact Finset.disjoint_left.mp hd hv1 (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
              rcases List.mem_cons.mp hmem with hCeq | hC₀rest
              · subst hCeq
                rw [if_pos hBC₀]
                have hrest0 : (rest.map (fun C' => if B ∈ C'.edgeSet then 1 else 0)).sum = 0 := by
                  refine List.sum_eq_zero fun n hn => ?_
                  rcases List.mem_map.mp hn with ⟨C', hC', rfl⟩
                  exact ite_eq_right_iff.mpr fun hBC' =>
                    False.elim (hdisj_edge C₀ C' (hhead C' hC') hBC₀ hBC')
                omega
              · have hB_nC : B ∉ C.edgeSet := fun hBC =>
                  hdisj_edge C C₀ (hhead C₀ hC₀rest) hBC hBC₀
                rw [ite_eq_right_iff.mpr (fun h => False.elim (hB_nC h)), zero_add]
                exact ih htail hC₀rest
          exact hgen cycles hcyc_disj hC₀
        simp [hnk2, huniq]
      · rw [h1]
        have hk2m : B ∈ k2 := h1_k2 B hB h1
        have hncyc : (cycles.map (fun C => if B ∈ C.edgeSet then 1 else 0)).sum = 0 := by
          refine List.sum_eq_zero fun n hn => ?_
          rcases List.mem_map.mp hn with ⟨C, hC, rfl⟩
          exact if_neg fun hBC => by have := hcyc_half C hC B hBC; linarith
        simp [hk2m, hncyc]
    -- Compute y1 and y2 on U₁ (sum = r - 1) and on X (zero ONLY on zerosR / zerosB)
    let y1 : α → ℕ := fun v => (if v = d₀ then 1 else 0) + (RED.filter (fun B => v ∈ B)).length
    let y2 : α → ℕ := fun v => (if v = d₀ then 1 else 0) + (BLUE.filter (fun B => v ∈ B)).length
    have hU₁_sum : ∀ (L : List (Finset α)), L.length = r - 1 → (∀ B ∈ L, B ∈ Bset) →
        ∑ u ∈ U₁, (L.filter (fun B => u ∈ B)).length = r - 1 := by
      intro L hLlen hLmem
      have hgen : ∀ (L' : List (Finset α)), (∀ B ∈ L', B ∈ Bset) →
          ∑ u ∈ U₁, (L'.filter (fun B => u ∈ B)).length = L'.length := by
        intro L'; induction L' with
        | nil => intro _; simp
        | cons B rest ih =>
          intro hm
          have hB := hm B (List.mem_cons_self)
          have hstep : ∑ u ∈ U₁, ((B :: rest).filter (fun B' => u ∈ B')).length =
              ∑ u ∈ U₁, ((if u ∈ B then 1 else 0) + (rest.filter (fun B' => u ∈ B')).length) := by
            refine Finset.sum_congr rfl fun u _ => by by_cases hu : u ∈ B <;> simp [hu, Nat.add_comm]
          rw [hstep, Finset.sum_add_distrib, ih (fun B' hB' => hm B' (List.mem_cons_of_mem _ hB'))]
          have h1 : ∑ u ∈ U₁, (if u ∈ B then 1 else 0) = (B ∩ U₁).card := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1; ext u; simp [Finset.mem_inter, and_comm]
          rw [h1, hB_U₁_eq1 B hB, List.length_cons]; omega
      rw [hgen L hLmem, hLlen]
    -- For every x ∈ X, compute (RED.filter (x ∈ ·)).length and (BLUE.filter (x ∈ ·)).length
    have hX_y : ∀ x ∈ X,
        (x ∉ zerosR → 1 ≤ y1 x) ∧ (x ∉ zerosB → 1 ≤ y2 x) ∧
        (x ∈ zerosR → y1 x = 0) ∧ (x ∈ zerosB → y2 x = 0) := by
      intro x hxX
      have hxd₀ : x ≠ d₀ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hxX).1).1
      have hx_nU₁ : x ∉ U₁ := (Finset.mem_sdiff.mp hxX).2
      have hiff_B : ∀ B : Finset α, x ∈ B ↔ x ∈ B \ U₁ := fun B => by simp [Finset.mem_sdiff, hx_nU₁]
      have hfilt_eq : ∀ L : List (Finset α),
          (L.filter (fun B => x ∈ B)).length = (L.filter (fun B => x ∈ B \ U₁)).length := fun L =>
        congrArg List.length (List.filter_congr fun B _ => decide_eq_decide.mpr (hiff_B B))
      have hy1_eq : y1 x = (k2.toList.filter (fun B => x ∈ B \ U₁)).length +
          (bL.filter (fun B => x ∈ B \ U₁)).length + (rH.filter (fun B => x ∈ B \ U₁)).length := by
        simp only [y1, hxd₀, ↓reduceIte, zero_add, RED, List.filter_append, List.length_append, hfilt_eq]
      have hy2_eq : y2 x = (k2.toList.filter (fun B => x ∈ B \ U₁)).length +
          (bH.filter (fun B => x ∈ B \ U₁)).length + (rL.filter (fun B => x ∈ B \ U₁)).length := by
        simp only [y2, hxd₀, ↓reduceIte, zero_add, BLUE, List.filter_append, List.length_append, hfilt_eq]
      -- Case on whether x is in k2 or in some cycle C₀ ∈ cycles!
      rcases hverts_cov x hxX with ⟨B₀, hB₀k2, hxB₀⟩ | ⟨C₀, hC₀cyc, hxC₀⟩
      · -- x is in a k2-edge B₀: avoids all cycles, so x ∉ zerosR, x ∉ zerosB, and y1 x ≥ 1, y2 x ≥ 1!
        have hx_nZR : x ∉ zerosR := by
          intro h; rcases Finset.mem_image.mp h with ⟨⟨C, hC⟩, _, rfl⟩
          exact Finset.disjoint_left.mp (hk2_cyc_disj B₀ hB₀k2 C (hbh_sub C hC)) hxB₀
            (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have hx_nZB : x ∉ zerosB := by
          intro h; rcases Finset.mem_image.mp h with ⟨⟨C, hC⟩, _, rfl⟩
          exact Finset.disjoint_left.mp (hk2_cyc_disj B₀ hB₀k2 C (hrh_sub C hC)) hxB₀
            (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have hxB₀' : x ∈ B₀ \ U₁ := hxB₀
        have hk2_pos : 1 ≤ (k2.toList.filter (fun B => x ∈ B \ U₁)).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨Finset.mem_toList.mpr hB₀k2, decide_eq_true hxB₀'⟩)
        exact ⟨fun _ => by omega, fun _ => by omega, fun h => False.elim (hx_nZR h),
          fun h => False.elim (hx_nZB h)⟩
      · -- x is in cycle C₀ ∈ cycles: avoids k2 and all other cycles!
        have hk2_zero : (k2.toList.filter (fun B => x ∈ B \ U₁)).length = 0 := by
          refine List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun B hB => ?_)
          simp only [decide_eq_true_eq]
          intro hxB
          exact Finset.disjoint_left.mp (hk2_cyc_disj B (Finset.mem_toList.mp hB) C₀ hC₀cyc) hxB hxC₀
        -- C₀ appears with count 1 in cycles (since cycles are pairwise disjoint and C₀.vertSet is nonempty!)
        have hC₀_nodup : cycles.count C₀ = 1 := by
          have hpos : 0 < cycles.count C₀ := List.count_pos_iff.mpr hC₀cyc
          have hle1 : cycles.count C₀ ≤ 1 := by
            have hnod : cycles.Nodup := by
              refine hcyc_disj.imp ?_
              intro C₁ C₂ hdisj heq
              subst heq
              have hv : C₁.vtx ⟨0, by have := C₁.len_ge3; omega⟩ ∈ C₁.vertSet :=
                Finset.mem_image_of_mem _ (Finset.mem_univ _)
              exact Finset.disjoint_left.mp hdisj hv hv
            rw [List.Nodup.count hnod, if_pos hC₀cyc]
          omega
        -- Helper: any other cycle C' ∈ cycles with x ∈ C'.vertSet must equal C₀
        have hC₀_uniq : ∀ C' ∈ cycles, x ∈ C'.vertSet → C' = C₀ := by
          intro C' hC' hxC'
          by_contra hne
          have hgen : ∀ (cs : List (Balinski.OddCycle G)),
              cs.Pairwise (fun C₁ C₂ => Disjoint C₁.vertSet C₂.vertSet) →
              C' ∈ cs → C₀ ∈ cs →
              Disjoint C'.vertSet C₀.vertSet ∨ Disjoint C₀.vertSet C'.vertSet := by
            intro cs
            induction cs with
            | nil => intro _ h; simp at h
            | cons C rest ih =>
              intro hpw h1' h2'
              rcases List.pairwise_cons.mp hpw with ⟨hh, ht⟩
              rcases List.mem_cons.mp h1' with rfl | h1 <;> rcases List.mem_cons.mp h2' with rfl | h2
              · exact False.elim (hne rfl)
              · exact Or.inl (hh C₀ h2)
              · exact Or.inr (hh C' h1)
              · exact ih ht h1 h2
          rcases hgen cycles hcyc_disj hC' hC₀cyc with hd | hd
          · exact Finset.disjoint_left.mp hd hxC' hxC₀
          · exact Finset.disjoint_left.mp hd hxC₀ hxC'
        -- Either C₀ ∈ blueHeavy (count 1, count 0 in redHeavy) or C₀ ∈ redHeavy (count 1, count 0 in blueHeavy)
        have hsum_cnt := hperm C₀
        rw [hC₀_nodup] at hsum_cnt
        have hcnod : cycles.Nodup := by
          refine hcyc_disj.imp ?_
          intro C₁ C₂ hdisj heq
          subst heq
          exact Finset.disjoint_left.mp hdisj
            (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨0, by have := C₁.len_ge3; omega⟩ : Fin C₁.len)))
            (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have hperm' : cycles.Perm (blueHeavy ++ redHeavy) :=
          List.perm_iff_count.mpr fun C => by rw [List.count_append]; exact hperm C
        have hnod_app : (blueHeavy ++ redHeavy).Nodup := hperm'.nodup_iff.mp hcnod
        have hbh_nod : blueHeavy.Nodup := (List.nodup_append.mp hnod_app).1
        have hrh_nod : redHeavy.Nodup := (List.nodup_append.mp hnod_app).2.1
        have hsum_single : ∀ (L : List (Balinski.OddCycle G)) (f : ∀ C ∈ L, ℕ),
            L.Nodup → (∀ C ∈ L, x ∈ C.vertSet → C = C₀) →
            (L.attach.map (fun q => if x ∈ q.1.vertSet then f q.1 q.2 else 0)).sum =
              (if h : C₀ ∈ L then f C₀ h else 0) := by
          intro L
          induction L with
          | nil => intro _ _ _; simp
          | cons C rest ih =>
            intro f hnod hLu
            rcases List.nodup_cons.mp hnod with ⟨hCnr, hrnod⟩
            simp only [List.attach_cons, List.map_cons, List.map_map, List.sum_cons,
              Function.comp_def]
            have hih := ih (fun C' hC' => f C' (List.mem_cons_of_mem _ hC')) hrnod
              (fun C' hC' hxC' => hLu C' (List.mem_cons_of_mem _ hC') hxC')
            rw [hih]
            by_cases hxC : x ∈ C.vertSet
            · have hCeq : C = C₀ := hLu C (List.mem_cons_self) hxC
              subst hCeq
              have hC0_nrest : C ∉ rest := hCnr
              simp only [hxC, ↓reduceIte, hC0_nrest, ↓reduceDIte, List.mem_cons_self, add_zero]
            · have hCne : C ≠ C₀ := fun heq => hxC (heq ▸ hxC₀)
              simp only [hxC, ↓reduceIte, zero_add]
              by_cases hC0r : C₀ ∈ rest
              · have hC0m : C₀ ∈ C :: rest := List.mem_cons_of_mem _ hC0r
                simp only [hC0r, hC0m, ↓reduceDIte]
              · have hC0nm : C₀ ∉ C :: rest := by simp [Ne.symm hCne, hC0r]
                simp only [hC0r, hC0nm, ↓reduceDIte]
        rw [hy1_eq, hy2_eq, hk2_zero, zero_add, zero_add, hbDL x, hrDH x, hbDH x, hrDL x]
        rw [hsum_single blueHeavy (fun C hC => if x = C.vtx (pBlue C hC) then 0 else 1) hbh_nod
              (fun C hC hxC => hC₀_uniq C (hbh_sub C hC) hxC),
            hsum_single redHeavy (fun C hC => if x = C.vtx (pRed C hC) then 2 else 1) hrh_nod
              (fun C hC hxC => hC₀_uniq C (hrh_sub C hC) hxC),
            hsum_single blueHeavy (fun C hC => if x = C.vtx (pBlue C hC) then 2 else 1) hbh_nod
              (fun C hC hxC => hC₀_uniq C (hbh_sub C hC) hxC),
            hsum_single redHeavy (fun C hC => if x = C.vtx (pRed C hC) then 0 else 1) hrh_nod
              (fun C hC hxC => hC₀_uniq C (hrh_sub C hC) hxC)]
        by_cases hC0b : C₀ ∈ blueHeavy
        · have hC0nr : C₀ ∉ redHeavy := fun h => by
            have := List.count_pos_iff.mpr hC0b
            have := List.count_pos_iff.mpr h
            omega
          simp only [hC0b, hC0nr, ↓reduceDIte, add_zero]
          have hx_in_zR : x ∈ zerosR ↔ x = C₀.vtx (pBlue C₀ hC0b) := by
            simp only [zerosR, Finset.mem_image, List.mem_toFinset, List.mem_attach, true_and,
              Subtype.exists]
            constructor
            · rintro ⟨C', hC', rfl⟩
              have hC'eq : C' = C₀ := hC₀_uniq C' (hbh_sub C' hC')
                (Finset.mem_image_of_mem _ (Finset.mem_univ _))
              subst hC'eq; rfl
            · intro h; exact ⟨C₀, hC0b, h.symm⟩
          have hx_nzB : x ∉ zerosB := by
            intro h; rcases Finset.mem_image.mp h with ⟨⟨C', hC'⟩, _, rfl⟩
            have hC'eq : C' = C₀ := hC₀_uniq C' (hrh_sub C' hC')
              (Finset.mem_image_of_mem _ (Finset.mem_univ _))
            exact hC0nr (hC'eq ▸ hC')
          by_cases hxp : x = C₀.vtx (pBlue C₀ hC0b)
          · have hzR : x ∈ zerosR := hx_in_zR.mpr hxp
            subst hxp
            simp [hzR, hx_nzB]
          · simp [hx_in_zR, hxp, hx_nzB]
        · have hC0r : C₀ ∈ redHeavy := by
            have h0 : blueHeavy.count C₀ = 0 := List.count_eq_zero.mpr hC0b
            exact List.count_pos_iff.mp (by omega)
          simp only [hC0b, hC0r, ↓reduceDIte, zero_add]
          have hx_in_zB : x ∈ zerosB ↔ x = C₀.vtx (pRed C₀ hC0r) := by
            simp only [zerosB, Finset.mem_image, List.mem_toFinset, List.mem_attach, true_and,
              Subtype.exists]
            constructor
            · rintro ⟨C', hC', rfl⟩
              have hC'eq : C' = C₀ := hC₀_uniq C' (hrh_sub C' hC')
                (Finset.mem_image_of_mem _ (Finset.mem_univ _))
              subst hC'eq; rfl
            · intro h; exact ⟨C₀, hC0r, h.symm⟩
          have hx_nzR : x ∉ zerosR := by
            intro h; rcases Finset.mem_image.mp h with ⟨⟨C', hC'⟩, _, rfl⟩
            have hC'eq : C' = C₀ := hC₀_uniq C' (hbh_sub C' hC')
              (Finset.mem_image_of_mem _ (Finset.mem_univ _))
            exact hC0b (hC'eq ▸ hC')
          by_cases hxp : x = C₀.vtx (pRed C₀ hC0r)
          · have hzB : x ∈ zerosB := hx_in_zB.mpr hxp
            subst hxp
            simp [hzB, hx_nzR]
          · simp [hx_in_zB, hxp, hx_nzR]
    -- Show both zero sets are nonempty!
    have hZ1_ne : ∃ v ∈ N.ground, y1 v = 0 := by
      rcases hZne with ⟨x, hxZ⟩ | hk2_full
      · have hxX : x ∈ X := by
          rcases Finset.mem_image.mp hxZ with ⟨⟨C, _⟩, _, rfl⟩; exact C.vtx_mem _
        exact ⟨x, Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hxX).1, (hX_y x hxX).2.2.1 hxZ⟩
      · -- k2.card = r - 1 ⇒ cycles = [] and RED = BLUE = k2.toList.
        -- Since no (r-1)-partition of W exists, some u₀ ∈ U₁ avoids all B ∈ k2!
        have hbL_nil : bL = [] := List.length_eq_zero_iff.mp (by
          have := hsum_half blueHeavy; have := hsum_half redHeavy; omega)
        have hrH_nil : rH = [] := List.length_eq_zero_iff.mp (by
          have := hsum_half blueHeavy; have := hsum_half redHeavy; have := hsum_half1 redHeavy; omega)
        have hRED_eq : RED = k2.toList := by simp [RED, hbL_nil, hrH_nil]
        by_contra hno0
        push Not at hno0
        -- Every u ∈ U₁ belongs to some B ∈ k2; since |k2| = r - 1 = |U₁| and each |B ∩ U₁| = 1,
        -- k2 gives an (r - 1)-partition of W, contradicting hno_part'!
        have hk2_cov_U₁ : ∀ u ∈ U₁, ∃ B ∈ k2, u ∈ B := by
          intro u hu
          have huG : u ∈ N.ground := Finset.mem_of_mem_erase (hU₁_subW hu)
          have hud₀ : u ≠ d₀ := (Finset.mem_erase.mp (hU₁_subW hu)).1
          have hpos : 0 < y1 u := Nat.pos_of_ne_zero (hno0 u huG)
          simp only [y1, hud₀, ↓reduceIte, zero_add, hRED_eq] at hpos
          rcases List.exists_mem_of_length_pos hpos with ⟨B, hB⟩
          rcases List.mem_filter.mp hB with ⟨hBk2, huB⟩
          exact ⟨B, Finset.mem_toList.mp hBk2, of_decide_eq_true huB⟩
        -- Since k2.card = r - 1 = U₁.card and each B ∈ k2 has (B ∩ U₁).card = 1, the sets B ∩ U₁ are pairwise disjoint!
        have hk2_disj_U₁ : ∀ B₁ ∈ k2, ∀ B₂ ∈ k2, B₁ ≠ B₂ → Disjoint (B₁ ∩ U₁) (B₂ ∩ U₁) := by
          -- Count: |⋃_{B ∈ k2} (B ∩ U₁)| = |U₁| = r - 1 = ∑_{B ∈ k2} |B ∩ U₁|
          have hunion : k2.biUnion (fun B => B ∩ U₁) = U₁ := by
            ext u
            simp only [Finset.mem_biUnion, Finset.mem_inter]
            exact ⟨fun ⟨_, _, _, hu⟩ => hu, fun hu => by
              rcases hk2_cov_U₁ u hu with ⟨B, hB, huB⟩; exact ⟨B, hB, huB, hu⟩⟩
          intro B₁ hB₁ B₂ hB₂ hne
          by_contra hnd
          rcases Finset.not_disjoint_iff.mp hnd with ⟨u₀, hu₁, hu₂⟩
          have heq12 : B₁ ∩ U₁ = B₂ ∩ U₁ := by
            have hc1 := hB_U₁_eq1 B₁ (hk2_sub hB₁)
            have hc2 := hB_U₁_eq1 B₂ (hk2_sub hB₂)
            rcases Finset.card_eq_one.mp hc1 with ⟨a, ha⟩
            rcases Finset.card_eq_one.mp hc2 with ⟨b, hb⟩
            rw [ha] at hu₁ ⊢; rw [hb] at hu₂ ⊢
            rw [← Finset.mem_singleton.mp hu₁, ← Finset.mem_singleton.mp hu₂]
          have hsub_er : k2.biUnion (fun B => B ∩ U₁) ⊆ (k2.erase B₁).biUnion (fun B => B ∩ U₁) := by
            intro u hu
            rcases Finset.mem_biUnion.mp hu with ⟨B, hB, huB⟩
            by_cases hBB1 : B = B₁
            · subst hBB1
              exact Finset.mem_biUnion.mpr ⟨B₂, Finset.mem_erase.mpr ⟨hne.symm, hB₂⟩, heq12 ▸ huB⟩
            · exact Finset.mem_biUnion.mpr ⟨B, Finset.mem_erase.mpr ⟨hBB1, hB⟩, huB⟩
          have hcard_le : U₁.card ≤ ((k2.erase B₁).biUnion (fun B => B ∩ U₁)).card := by
            calc U₁.card = (k2.biUnion (fun B => B ∩ U₁)).card := congrArg Finset.card hunion.symm
              _ ≤ ((k2.erase B₁).biUnion (fun B => B ∩ U₁)).card := Finset.card_le_card hsub_er
          have hcard_bi : ((k2.erase B₁).biUnion (fun B => B ∩ U₁)).card ≤
              ∑ B ∈ k2.erase B₁, (B ∩ U₁).card := Finset.card_biUnion_le
          have hsum_er : ∑ B ∈ k2.erase B₁, (B ∩ U₁).card = r - 2 := by
            calc ∑ B ∈ k2.erase B₁, (B ∩ U₁).card
                = ∑ _B ∈ k2.erase B₁, 1 := Finset.sum_congr rfl fun B hB =>
                    hB_U₁_eq1 B (hk2_sub (Finset.mem_of_mem_erase hB))
              _ = (k2.erase B₁).card := by simp
              _ = r - 2 := by rw [Finset.card_erase_of_mem hB₁, hk2_full]; omega
          omega
        -- Build P : Fin (r - 1) → Finset α enumerating k2
        let e_k2 : Fin (r - 1) ≃ {B // B ∈ k2} :=
          Fintype.equivOfCardEq (by simp [hk2_full])
        apply hno_part'
        refine ⟨fun i => (e_k2 i).1, fun i => (hlam _ (hk2_sub (e_k2 i).2)).1, ?_, ?_⟩
        · intro i j hij
          have hne : (e_k2 i).1 ≠ (e_k2 j).1 := fun h => hij (e_k2.injective (Subtype.ext h))
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          by_cases hvU : v ∈ U₁
          · exact Finset.disjoint_left.mp (hk2_disj_U₁ _ (e_k2 i).2 _ (e_k2 j).2 hne)
              (Finset.mem_inter.mpr ⟨hv1, hvU⟩) (Finset.mem_inter.mpr ⟨hv2, hvU⟩)
          · exact Finset.disjoint_left.mp (hk2_disj _ (e_k2 i).2 _ (e_k2 j).2 hne)
              (Finset.mem_sdiff.mpr ⟨hv1, hvU⟩) (Finset.mem_sdiff.mpr ⟨hv2, hvU⟩)
        · ext v
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hvi⟩; change v ∈ W; rw [← hgr_eq]; exact (hlam _ (hk2_sub (e_k2 i).2)).1.1.1 hvi
          · intro hvW
            by_cases hvU : v ∈ U₁
            · rcases hk2_cov_U₁ v hvU with ⟨B, hBk2, hvB⟩
              exact ⟨e_k2.symm ⟨B, hBk2⟩, by simpa using hvB⟩
            · have hvX : v ∈ X := Finset.mem_sdiff.mpr ⟨hvW, hvU⟩
              rcases hverts_cov v hvX with ⟨B, hBk2, hvB⟩ | ⟨C, hC, _⟩
              · exact ⟨e_k2.symm ⟨B, hBk2⟩, by simpa using (Finset.mem_sdiff.mp hvB).1⟩
              · exfalso
                have hlen0 : cycles.length = 0 := by omega
                rw [List.length_eq_zero_iff.mp hlen0] at hC; simp at hC
    have hZ2_ne : ∃ v ∈ N.ground, y2 v = 0 := by
      rcases hZne with ⟨x, hxZ⟩ | hk2_full
      · -- Since blueHeavy.length = redHeavy.length and zerosR is nonempty, redHeavy is nonempty!
        have hbh_ne : blueHeavy ≠ [] := by
          intro hnil; simp [zerosR, hnil] at hxZ
        have hrh_ne : redHeavy ≠ [] := by
          intro hnil; rw [hnil, List.length_nil] at hlen_eq
          exact hbh_ne (List.length_eq_zero_iff.mp hlen_eq)
        rcases List.exists_mem_of_ne_nil redHeavy hrh_ne with ⟨C, hC⟩
        let x' := C.vtx (pRed C hC)
        have hx'Z : x' ∈ zerosB := Finset.mem_image.mpr
          ⟨⟨C, hC⟩, List.mem_toFinset.mpr (List.mem_attach _ _), rfl⟩
        have hx'X : x' ∈ X := C.vtx_mem _
        exact ⟨x', Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hx'X).1, (hX_y x' hx'X).2.2.2 hx'Z⟩
      · -- k2.card = r - 1 ⇒ BLUE = RED, reuse hZ1_ne!
        have hbH_nil : bH = [] := List.length_eq_zero_iff.mp (by
          have := hsum_half blueHeavy; have := hsum_half redHeavy; have := hsum_half1 blueHeavy; omega)
        have hrL_nil : rL = [] := List.length_eq_zero_iff.mp (by
          have := hsum_half blueHeavy; have := hsum_half redHeavy; omega)
        have hbL_nil : bL = [] := List.length_eq_zero_iff.mp (by
          have := hsum_half blueHeavy; have := hsum_half redHeavy; omega)
        have hrH_nil : rH = [] := List.length_eq_zero_iff.mp (by
          have := hsum_half blueHeavy; have := hsum_half redHeavy; have := hsum_half1 redHeavy; omega)
        have hEq : BLUE = RED := by simp [BLUE, RED, hbH_nil, hrL_nil, hbL_nil, hrH_nil]
        rcases hZ1_ne with ⟨v, hvG, hv0⟩
        exact ⟨v, hvG, by simp only [y2, hEq]; exact hv0⟩
    -- Check y1(h) ≥ r and y2(h) ≥ r for all h ∈ N₀.edges
    have hN₀_ge : ∀ (L : List (Finset α)) (Zset : Finset α),
        L.length = r - 1 → (∀ B ∈ L, B ∈ Bset) →
        (∀ x ∈ X, x ∉ Zset → 1 ≤ (if x = d₀ then 1 else 0) + (L.filter (fun B => x ∈ B)).length) →
        (∀ h ∈ N₀.edges, ¬ (h \ U₁ ⊆ Zset)) →
        ∀ h ∈ N₀.edges, r ≤ ∑ v ∈ h, ((if v = d₀ then 1 else 0) + (L.filter (fun B => v ∈ B)).length) := by
      intro L Zset hLlen hLmem hposX havoid h hhN₀
      have hU₁_sub_h : U₁ ⊆ h := fun u hu => (Finset.mem_filter.mp hu).2 h hhN₀
      have hpart : ∑ v ∈ h, ((if v = d₀ then 1 else 0) + (L.filter (fun B => v ∈ B)).length) =
          ∑ u ∈ U₁, ((if u = d₀ then 1 else 0) + (L.filter (fun B => u ∈ B)).length) +
          ∑ x ∈ h \ U₁, ((if x = d₀ then 1 else 0) + (L.filter (fun B => x ∈ B)).length) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hU₁_sub_h]
      have hU₁_val : ∑ u ∈ U₁, ((if u = d₀ then 1 else 0) + (L.filter (fun B => u ∈ B)).length) = r - 1 := by
        have h0 : ∑ u ∈ U₁, (if u = d₀ then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun u hu => if_neg (Finset.mem_erase.mp (hU₁_subW hu)).1
        rw [Finset.sum_add_distrib, h0, zero_add]
        exact hU₁_sum L hLlen hLmem
      have hex_x : ∃ x ∈ h \ U₁, x ∉ Zset := by
        by_contra hall; push Not at hall
        exact havoid h hhN₀ hall
      rcases hex_x with ⟨x, hx, hx_nZ⟩
      have hxX : x ∈ X := by
        rcases Finset.mem_sdiff.mp hx with ⟨hxh, hxU⟩
        have hxd : x ≠ d₀ := fun h0 =>
          Finset.disjoint_singleton_right.mp (Finset.mem_filter.mp hhN₀).2 (h0 ▸ hxh)
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxd,
          N.subset_ground h (Finset.mem_filter.mp hhN₀).1 hxh⟩, hxU⟩
      have hge1 : 1 ≤ ∑ x' ∈ h \ U₁, ((if x' = d₀ then 1 else 0) + (L.filter (fun B => x' ∈ B)).length) :=
        le_trans (hposX x hxX hx_nZ)
          (Finset.single_le_sum (f := fun x' => (if x' = d₀ then 1 else 0) + (L.filter (fun B => x' ∈ B)).length)
            (fun _ _ => Nat.zero_le _) hx)
      rw [hpart, hU₁_val]
      omega
    exact ⟨RED, BLUE, hRED_len, hBLUE_len, hRED_mem, hBLUE_mem, hcount_eq, hZ1_ne, hZ2_ne,
      hN₀_ge RED zerosR hRED_len hRED_mem (fun x hx hxZ => (hX_y x hx).1 hxZ) hN₀R,
      hN₀_ge BLUE zerosB hBLUE_len hBLUE_mem (fun x hx hxZ => (hX_y x hx).2.1 hxZ) hN₀B⟩
  -- Every h ∈ N₀.edges has |h \ U₁| ≥ 2 (since |h| ≥ r + 1 and |U₁| = r - 1)
  have hN₀_sdiff_ge2 : ∀ h ∈ N₀.edges, 2 ≤ (h \ U₁).card := by
    intro h hhN₀
    have hhE := (Finset.mem_filter.mp hhN₀).1
    have hd₀_nh : d₀ ∉ h := Finset.disjoint_singleton_right.mp (Finset.mem_filter.mp hhN₀).2
    have hgt : N.minEdgeSize < h.card := by
      have hge := Clutter.minEdgeSize_le_card hhE
      have hne : h.card ≠ r := fun heq => hd₀_nh (hapex h (Finset.mem_filter.mpr ⟨hhE, by omega⟩))
      omega
    have hge_next : r + 1 ≤ h.card := by
      rw [← hnext]; unfold Clutter.nextEdgeSize
      have hne_l : (N.edges.filter (fun e => N.minEdgeSize < e.card)).Nonempty :=
        ⟨h, Finset.mem_filter.mpr ⟨hhE, hgt⟩⟩
      simp only [hne_l, ↓reduceDIte]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem Finset.card (Finset.mem_filter.mpr ⟨hhE, hgt⟩))
    have hU₁_sub : U₁ ⊆ h := fun u hu => (Finset.mem_filter.mp hu).2 h hhN₀
    have hadd := Finset.card_sdiff_add_card_eq_card hU₁_sub
    omega
  -- Now split on cycles.length ∈ {0, 2, 4}!
  have hcyc_le4 : cycles.length = 0 ∨ cycles.length = 2 ∨ cycles.length = 4 := by
    rcases hcyc_even with ⟨k, hk⟩
    omega
  rcases hcyc_le4 with hc0 | hc2 | hc4
  · -- k_i = 0: cycles = [], k2.card = r - 1
    have hnil : cycles = [] := List.length_eq_zero_iff.mp hc0
    have hk2_full : k2.card = r - 1 := by rw [hnil] at hX_count; simp at hX_count; omega
    apply hbad
    refine build_part [] [] rfl (fun C => by simp [hnil]) (fun _ h => by simp at h) (fun _ h => by simp at h)
      (Or.inr hk2_full) ?_ ?_
    · intro h hhN₀ hsub
      have hle := Finset.card_le_card hsub
      have h0 : (h \ U₁).card = 0 := by simpa using hle
      have := hN₀_sdiff_ge2 h hhN₀; omega
    · intro h hhN₀ hsub
      have hle := Finset.card_le_card hsub
      have h0 : (h \ U₁).card = 0 := by simpa using hle
      have := hN₀_sdiff_ge2 h hhN₀; omega
  · -- k_i = 1: cycles = [C₁, C₂]
    rcases List.length_eq_two.mp hc2 with ⟨C₁, C₂, hcycs⟩
    apply hbad
    refine build_part [C₁] [C₂] rfl
      (fun C => by rw [hcycs]; simp [List.count_cons]; omega)
      (fun C _ => ⟨0, by have := C.len_ge3; omega⟩)
      (fun C _ => ⟨0, by have := C.len_ge3; omega⟩)
      (Or.inl ⟨C₁.vtx ⟨0, by have := C₁.len_ge3; omega⟩, by simp⟩) ?_ ?_
    · intro h hhN₀ hsub
      have hle := Finset.card_le_card hsub
      have h1 : (([C₁].attach.toFinset.image (fun p => p.1.vtx ⟨0, by have := p.1.len_ge3; omega⟩)).card) ≤ 1 := by
        calc _ ≤ ([C₁].attach.toFinset).card := Finset.card_image_le
          _ ≤ [C₁].attach.length := List.toFinset_card_le _
          _ = 1 := by simp
      have := hN₀_sdiff_ge2 h hhN₀; omega
    · intro h hhN₀ hsub
      have hle := Finset.card_le_card hsub
      have h1 : (([C₂].attach.toFinset.image (fun p => p.1.vtx ⟨0, by have := p.1.len_ge3; omega⟩)).card) ≤ 1 := by
        calc _ ≤ ([C₂].attach.toFinset).card := Finset.card_image_le
          _ ≤ [C₂].attach.length := List.toFinset_card_le _
          _ = 1 := by simp
      have := hN₀_sdiff_ge2 h hhN₀; omega
  · -- k_i = 2: cycles = [C₁, C₂, C₃, C₄] (only possible for r ∈ {7, 8, 9})
    -- Extract minimum transversal T of N₀ / U₁ with |T| ≤ 5; put I := X \ T
    have hN₀U₁_nempty : ∅ ∉ (N₀.contract U₁).edges := by
      intro hem
      rcases (Clutter.mem_minimalize.mp hem).1 |> Finset.mem_image.mp with ⟨e, heN₀, he_eq⟩
      have hsub : e ⊆ U₁ := Finset.sdiff_eq_empty_iff_subset.mp he_eq
      have hge := hN₀_sdiff_ge2 e heN₀
      rw [he_eq] at hge; simp at hge
    rcases exists_isCover_card_eq_tau hN₀U₁_nempty with ⟨T, hTcov, hTcard⟩
    have hT_le5 : T.card ≤ 5 := by rw [hTcard]; exact le_trans hN₀U₁_tau (by omega)
    have hT_subX : T ⊆ X := by
      have hgr : (N₀.contract U₁).ground = X := by
        ext x; simp [N₀, Clutter.delete, Clutter.contract, X, W, Finset.mem_sdiff, Finset.mem_erase, and_comm]
      exact hgr ▸ hTcov.1
    let I := X \ T
    have hN₀_hits_T : ∀ h ∈ N₀.edges, (h \ U₁ ∩ T).Nonempty := by
      intro h hhN₀
      rcases Clutter.exists_minimalize_subset (S := N₀.edges.image (fun e => e \ U₁))
        (Finset.mem_image.mpr ⟨h, hhN₀, rfl⟩) with ⟨e', he', he'sub⟩
      rcases hTcov.2 e' he' with ⟨x, hx⟩
      rw [Finset.mem_inter] at hx
      exact ⟨x, Finset.mem_inter.mpr ⟨he'sub hx.2, hx.1⟩⟩
    -- Destructure cycles of length 4 into [A1, A2, A3, A4]
    rcases cycles with _ | ⟨A1, _ | ⟨A2, _ | ⟨A3, _ | ⟨A4, rest⟩⟩⟩⟩
    · simp at hc4
    · simp at hc4
    · simp at hc4
    · simp at hc4
    · have hrest_nil : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hc4; omega)
      subst hrest_nil
      -- At least one of A1, A2, A3, A4 must be contained in T (else I meets all 4 → valid partition!)
      have hex_subT : A1.vertSet ⊆ T ∨ A2.vertSet ⊆ T ∨ A3.vertSet ⊆ T ∨ A4.vertSet ⊆ T := by
        by_contra hnone
        push Not at hnone
        rcases hnone with ⟨h1, h2, h3, h4⟩
        have pickI : ∀ C : Balinski.OddCycle G, ¬ (C.vertSet ⊆ T) → ∃ p : Fin C.len, C.vtx p ∈ I := by
          intro C hnot
          rcases Finset.not_subset.mp hnot with ⟨v, hvC, hvT⟩
          rcases Finset.mem_image.mp hvC with ⟨p, _, rfl⟩
          exact ⟨p, Finset.mem_sdiff.mpr ⟨C.vtx_mem p, hvT⟩⟩
        rcases pickI A1 h1 with ⟨p1, hp1⟩
        rcases pickI A2 h2 with ⟨p2, hp2⟩
        rcases pickI A3 h3 with ⟨p3, hp3⟩
        rcases pickI A4 h4 with ⟨p4, hp4⟩
        apply hbad
        refine build_part [A1, A2] [A3, A4] rfl
          (fun C => by simp [List.count_cons]; omega)
          (fun C hC => if h : C = A1 then h ▸ p1 else
            have h2' : C = A2 := by simp at hC; exact hC.resolve_left h
            h2' ▸ p2)
          (fun C hC => if h : C = A3 then h ▸ p3 else
            have h4' : C = A4 := by simp at hC; exact hC.resolve_left h
            h4' ▸ p4)
          (Or.inl ⟨A1.vtx p1, by
            refine Finset.mem_image.mpr ⟨⟨A1, List.mem_cons_self⟩,
              List.mem_toFinset.mpr (List.mem_attach _ _), by simp⟩⟩) ?_ ?_
        · intro h hhN₀ hsub
          rcases hN₀_hits_T h hhN₀ with ⟨x, hx⟩
          rw [Finset.mem_inter] at hx
          have hxZ := hsub hx.1
          rcases Finset.mem_image.mp hxZ with ⟨⟨C, hC⟩, _, rfl⟩
          by_cases hC1 : C = A1
          · subst hC1; simp only [↓reduceDIte] at hx; exact (Finset.mem_sdiff.mp hp1).2 hx.2
          · have hC2 : C = A2 := by simp at hC; exact hC.resolve_left hC1
            subst hC2; simp only [hC1, ↓reduceDIte] at hx; exact (Finset.mem_sdiff.mp hp2).2 hx.2
        · intro h hhN₀ hsub
          rcases hN₀_hits_T h hhN₀ with ⟨x, hx⟩
          rw [Finset.mem_inter] at hx
          have hxZ := hsub hx.1
          rcases Finset.mem_image.mp hxZ with ⟨⟨C, hC⟩, _, rfl⟩
          by_cases hC3 : C = A3
          · subst hC3; simp only [↓reduceDIte] at hx; exact (Finset.mem_sdiff.mp hp3).2 hx.2
          · have hC4 : C = A4 := by simp at hC; exact hC.resolve_left hC3
            subst hC4; simp only [hC3, ↓reduceDIte] at hx; exact (Finset.mem_sdiff.mp hp4).2 hx.2
      -- Reorder so C₁ ⊆ T and C₂, C₃, C₄ are the other three (pairwise disjoint!)
      have hex_reord : ∃ (C₁ C₂ C₃ C₄ : Balinski.OddCycle G),
          (∀ C, [A1, A2, A3, A4].count C = [C₁, C₂, C₃, C₄].count C) ∧
          [C₁, C₂, C₃, C₄].Pairwise (fun X₁ X₂ => Disjoint X₁.vertSet X₂.vertSet) ∧
          C₁.vertSet ⊆ T := by
        have hpw_perm : ∀ (L : List (Balinski.OddCycle G)), [A1, A2, A3, A4].Perm L →
            L.Pairwise (fun X₁ X₂ => Disjoint X₁.vertSet X₂.vertSet) := by
          intro L hP
          exact hP.pairwise_iff (fun h => h.symm) |>.mp hcyc_disj
        rcases hex_subT with h1 | h2 | h3 | h4
        · exact ⟨A1, A2, A3, A4, fun _ => rfl, hcyc_disj, h1⟩
        · have hP : [A1, A2, A3, A4].Perm [A2, A1, A3, A4] := List.Perm.swap A2 A1 [A3, A4]
          exact ⟨A2, A1, A3, A4, fun C => (List.perm_iff_count.mp hP) C, hpw_perm _ hP, h2⟩
        · have hP : [A1, A2, A3, A4].Perm [A3, A1, A2, A4] := by
            trans [A1, A3, A2, A4]
            · exact List.Perm.cons A1 (List.Perm.swap A3 A2 [A4])
            · exact List.Perm.swap A3 A1 [A2, A4]
          exact ⟨A3, A1, A2, A4, fun C => (List.perm_iff_count.mp hP) C, hpw_perm _ hP, h3⟩
        · have hP : [A1, A2, A3, A4].Perm [A4, A1, A2, A3] := by
            trans [A1, A2, A4, A3]
            · exact List.Perm.cons A1 (List.Perm.cons A2 (List.Perm.swap A4 A3 []))
            · trans [A1, A4, A2, A3]
              · exact List.Perm.cons A1 (List.Perm.swap A4 A2 [A3])
              · exact List.Perm.swap A4 A1 [A2, A3]
          exact ⟨A4, A1, A2, A3, fun C => (List.perm_iff_count.mp hP) C, hpw_perm _ hP, h4⟩
      rcases hex_reord with ⟨C₁, C₂, C₃, C₄, hcnt_reord, hpw4, hC₁T⟩
      have hdisj12 : Disjoint C₁.vertSet C₂.vertSet := by simp at hpw4; exact hpw4.1.1
      have hdisj13 : Disjoint C₁.vertSet C₃.vertSet := by simp at hpw4; exact hpw4.1.2.1
      have hdisj14 : Disjoint C₁.vertSet C₄.vertSet := by simp at hpw4; exact hpw4.1.2.2
      have hdisj23 : Disjoint C₂.vertSet C₃.vertSet := by simp at hpw4; exact hpw4.2.1.1
      have hdisj24 : Disjoint C₂.vertSet C₄.vertSet := by simp at hpw4; exact hpw4.2.1.2
      have hdisj34 : Disjoint C₃.vertSet C₄.vertSet := by simp at hpw4; exact hpw4.2.2
      -- I meets each of C₂, C₃, C₄ (since |T \ C₁| ≤ 2 < 3 ≤ |C_j|)
      have hT_rem : (T \ C₁.vertSet).card ≤ 2 := by
        have hadd := Finset.card_sdiff_add_card_eq_card hC₁T
        have h3 := C₁.len_ge3; rw [C₁.vertSet_card] at hadd; omega
      have hmeets_I : ∀ (C : Balinski.OddCycle G), Disjoint C₁.vertSet C.vertSet →
          ∃ p : Fin C.len, C.vtx p ∈ I := by
        intro C hdisj
        have hnot : ¬ (C.vertSet ⊆ T) := by
          intro hsub
          have hsub' : C.vertSet ⊆ T \ C₁.vertSet := fun v hv =>
            Finset.mem_sdiff.mpr ⟨hsub hv, fun h1 => Finset.disjoint_left.mp hdisj h1 hv⟩
          have hle := Finset.card_le_card hsub'
          have h3 := C.len_ge3; rw [C.vertSet_card] at hle; omega
        rcases Finset.not_subset.mp hnot with ⟨v, hvC, hvT⟩
        rcases Finset.mem_image.mp hvC with ⟨p, _, rfl⟩
        exact ⟨p, Finset.mem_sdiff.mpr ⟨C.vtx_mem p, hvT⟩⟩
      rcases hmeets_I C₂ hdisj12 with ⟨q₂, hq₂⟩
      rcases hmeets_I C₃ hdisj13 with ⟨q₃, hq₃⟩
      rcases hmeets_I C₄ hdisj14 with ⟨q₄, hq₄⟩
      -- Let Vcyc = C₁ ∪ C₂ ∪ C₃ ∪ C₄ and I_C = Vcyc \ T; |I_C| ≥ 12 - 5 = 7
      let Vcyc := C₁.vertSet ∪ (C₂.vertSet ∪ (C₃.vertSet ∪ C₄.vertSet))
      let IC := Vcyc \ T
      have hIC_ge7 : 7 ≤ IC.card := by
        have hcardV : Vcyc.card = C₁.len + C₂.len + C₃.len + C₄.len := by
          have d1 : Disjoint C₃.vertSet C₄.vertSet := hdisj34
          have d2 : Disjoint C₂.vertSet (C₃.vertSet ∪ C₄.vertSet) :=
            Finset.disjoint_union_right.mpr ⟨hdisj23, hdisj24⟩
          have d3 : Disjoint C₁.vertSet (C₂.vertSet ∪ (C₃.vertSet ∪ C₄.vertSet)) :=
            Finset.disjoint_union_right.mpr ⟨hdisj12, Finset.disjoint_union_right.mpr ⟨hdisj13, hdisj14⟩⟩
          simp only [Vcyc, Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2,
            Finset.card_union_of_disjoint d1, Balinski.OddCycle.vertSet_card]
          omega
        have hge12 : 12 ≤ Vcyc.card := by
          have := C₁.len_ge3; have := C₂.len_ge3; have := C₃.len_ge3; have := C₄.len_ge3; omega
        have hsdiff := Finset.le_card_sdiff T Vcyc
        change Vcyc.card - T.card ≤ IC.card at hsdiff
        omega
      -- Every x ∈ C₁.vertSet and w ∈ IC satisfies U₁ ∪ {x, w} ∈ N₀.edges!
      have hedge_xw : ∀ x ∈ C₁.vertSet, ∀ w ∈ IC, U₁ ∪ ({x, w} : Finset α) ∈ N₀.edges := by
        intro x hxC₁ w hwIC
        rcases Finset.mem_image.mp hxC₁ with ⟨px, _, rfl⟩
        rcases Finset.mem_sdiff.mp hwIC with ⟨hwV, hwT⟩
        have hw_nC₁ : w ∉ C₁.vertSet := fun h => hwT (hC₁T h)
        -- Identify which of C₂, C₃, C₄ contains w, and build a valid partition if U₁ ∪ {x, w} ∉ N₀.edges!
        by_contra hnot_edge
        have hno_sub : ∀ h ∈ N₀.edges, ¬ (h \ U₁ ⊆ ({C₁.vtx px, w} : Finset α)) := by
          intro h hhN₀ hsub
          have hge2 := hN₀_sdiff_ge2 h hhN₀
          have hcard_pair : ({C₁.vtx px, w} : Finset α).card ≤ 2 := Finset.card_le_two
          have heq_sd : h \ U₁ = {C₁.vtx px, w} := Finset.eq_of_subset_of_card_le hsub (by omega)
          have hU₁_sub : U₁ ⊆ h := fun u hu => (Finset.mem_filter.mp hu).2 h hhN₀
          have hh_eq : U₁ ∪ {C₁.vtx px, w} = h := by
            rw [← heq_sd, Finset.union_sdiff_of_subset hU₁_sub]
          exact hnot_edge (hh_eq.symm ▸ hhN₀)
        have hpair_contra : ∀ (Cb Cc Cd : Balinski.OddCycle G)
            (pb : Fin Cb.len) (pc : Fin Cc.len) (pd : Fin Cd.len),
            Cb.vtx pb = w → Cc.vtx pc ∈ I → Cd.vtx pd ∈ I →
            (∀ C, [A1, A2, A3, A4].count C = [C₁, Cb].count C + [Cc, Cd].count C) →
            False := by
          intro Cb Cc Cd pb pc pd hpb hpc hpd hcnt'
          apply hbad
          refine build_part [C₁, Cb] [Cc, Cd] rfl hcnt'
            (fun C hC => if h : C = C₁ then h ▸ px else
              have hb : C = Cb := by simp at hC; exact hC.resolve_left h
              hb ▸ pb)
            (fun C hC => if h : C = Cc then h ▸ pc else
              have hd : C = Cd := by simp at hC; exact hC.resolve_left h
              hd ▸ pd)
            (Or.inl ⟨C₁.vtx px, Finset.mem_image.mpr ⟨⟨C₁, List.mem_cons_self⟩,
              List.mem_toFinset.mpr (List.mem_attach _ _), by simp⟩⟩) ?_ ?_
          · intro h hhN₀ hsub
            refine hno_sub h hhN₀ (Finset.Subset.trans hsub ?_)
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨⟨C, hC⟩, _, rfl⟩
            by_cases hC1 : C = C₁
            · subst hC1; simp
            · have hCb : C = Cb := by simp at hC; exact hC.resolve_left hC1
              subst hCb; simp [hC1, hpb]
          · intro h hhN₀ hsub
            rcases hN₀_hits_T h hhN₀ with ⟨y, hy⟩
            rw [Finset.mem_inter] at hy
            rcases Finset.mem_image.mp (hsub hy.1) with ⟨⟨C, hC⟩, _, rfl⟩
            by_cases hCc : C = Cc
            · subst hCc; simp only [↓reduceDIte] at hy; exact (Finset.mem_sdiff.mp hpc).2 hy.2
            · have hCd : C = Cd := by simp at hC; exact hC.resolve_left hCc
              subst hCd; simp only [hCc, ↓reduceDIte] at hy; exact (Finset.mem_sdiff.mp hpd).2 hy.2
        simp only [Vcyc, Finset.mem_union] at hwV
        rcases hwV with h1 | h2 | h3 | h4
        · exact hw_nC₁ h1
        · rcases Finset.mem_image.mp h2 with ⟨pb, _, hpb⟩
          exact hpair_contra C₂ C₃ C₄ pb q₃ q₄ hpb hq₃ hq₄
            (fun C => by rw [hcnt_reord C]; simp [List.count_cons]; omega)
        · rcases Finset.mem_image.mp h3 with ⟨pb, _, hpb⟩
          exact hpair_contra C₃ C₂ C₄ pb q₂ q₄ hpb hq₂ hq₄
            (fun C => by rw [hcnt_reord C]; simp [List.count_cons]; omega)
        · rcases Finset.mem_image.mp h4 with ⟨pb, _, hpb⟩
          exact hpair_contra C₄ C₂ C₃ pb q₂ q₃ hpb hq₂ hq₃
            (fun C => by rw [hcnt_reord C]; simp [List.count_cons]; omega)
      -- For every f ∈ Hlink.edges, |f ∩ IC| ≤ 1!
      have hf_inter_IC_le1 : ∀ f ∈ Hlink.edges, (f ∩ IC).card ≤ 1 := by
        intro f hf
        -- On C₁, f ∩ C₁.vertSet is an independent set (every cycle edge B hits f once!), leaving ≥ 2 outside f!
        have hC₁_indep : ∀ i : Fin C₁.len, ¬ (C₁.vtx i ∈ f ∧
            C₁.vtx ⟨(i.val + 1) % C₁.len, Nat.mod_lt _ (by have := C₁.len_ge3; omega)⟩ ∈ f) := by
          rintro i ⟨h1, h2⟩
          have hBmem : C₁.edge i ∈ Bset := C₁.edge_mem i
          have hBex : (C₁.edge i ∩ f).card = 1 := hBexact (C₁.edge i) hBmem f hf
          have hne_v : C₁.vtx i ≠ C₁.vtx ⟨(i.val + 1) % C₁.len, Nat.mod_lt _ (by have := C₁.len_ge3; omega)⟩ := by
            intro heq
            have hcard := G.ends_card (C₁.edge i) hBmem
            rw [C₁.edge_ends i, heq, Finset.pair_eq_singleton] at hcard; simp at hcard
          have hsub : ({C₁.vtx i, C₁.vtx ⟨(i.val + 1) % C₁.len, Nat.mod_lt _ (by have := C₁.len_ge3; omega)⟩} : Finset α) ⊆
              C₁.edge i ∩ f := by
            intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hy'
            · have hyB : C₁.vtx i ∈ G.ends (C₁.edge i) := by
                rw [C₁.edge_ends i]; exact Finset.mem_insert_self _ _
              exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hyB).1, h1⟩
            · rw [Finset.mem_singleton.mp hy']
              have hyB : C₁.vtx ⟨(i.val + 1) % C₁.len, Nat.mod_lt _ (by have := C₁.len_ge3; omega)⟩ ∈ G.ends (C₁.edge i) := by
                rw [C₁.edge_ends i]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hyB).1, h2⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_pair hne_v, hBex] at hle; omega
        -- Hence |(C₁.vertSet \ f)| ≥ 2 (if f hits ≥ (L+1)/2 vertices on an odd cycle, two must be adjacent!)
        have hC₁_miss2 : 2 ≤ (C₁.vertSet \ f).card := by
          -- Count pairs (i, i+1) with both vertices in f: 2 * |C₁ ∩ f| ≤ L - 1 since odd!
          have h2le : 2 * (C₁.vertSet ∩ f).card ≤ C₁.len - 1 := by
            -- Map each i with C₁.vtx i ∈ f to its two incident indices; simpler:
            -- ∑_{i : Fin L} ((if v_i ∈ f then 1 else 0) + (if v_{i+1} ∈ f then 1 else 0)) ≤ L,
            -- and since L is odd, 2 * |C₁ ∩ f| ≤ L forces 2 * |C₁ ∩ f| ≤ L - 1!
            have hLpos : 0 < C₁.len := by have := C₁.len_ge3; omega
            have hsum_le : ∑ i : Fin C₁.len,
                ((if C₁.vtx i ∈ f then 1 else 0) +
                 (if C₁.vtx ⟨(i.val + 1) % C₁.len, Nat.mod_lt _ hLpos⟩ ∈ f then 1 else 0)) ≤ C₁.len := by
              calc _ ≤ ∑ _i : Fin C₁.len, 1 := by
                    refine Finset.sum_le_sum fun i _ => ?_
                    by_cases h1 : C₁.vtx i ∈ f <;> by_cases h2 : C₁.vtx ⟨(i.val + 1) % C₁.len, Nat.mod_lt _ hLpos⟩ ∈ f
                    · exact False.elim (hC₁_indep i ⟨h1, h2⟩)
                    · simp [h1, h2]
                    · simp [h1, h2]
                    · simp [h1, h2]
                _ = C₁.len := by simp
            have hshift : ∑ i : Fin C₁.len, (if C₁.vtx ⟨(i.val + 1) % C₁.len, Nat.mod_lt _ hLpos⟩ ∈ f then 1 else 0) =
                ∑ i : Fin C₁.len, (if C₁.vtx i ∈ f then 1 else 0) := by
              let σ : Fin C₁.len ≃ Fin C₁.len := {
                toFun := fun i => ⟨(i.val + 1) % C₁.len, Nat.mod_lt _ hLpos⟩
                invFun := fun i => ⟨(i.val + C₁.len - 1) % C₁.len, Nat.mod_lt _ hLpos⟩
                left_inv := fun i => by
                  ext; simp only; have hi := i.isLt
                  by_cases h : i.val + 1 < C₁.len
                  · rw [Nat.mod_eq_of_lt h]
                    have : i.val + 1 + C₁.len - 1 = i.val + C₁.len := by omega
                    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
                  · have h1 : i.val + 1 = C₁.len := by omega
                    rw [h1, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
                right_inv := fun i => by
                  ext; simp only; have hi := i.isLt; have hL3 := C₁.len_ge3
                  by_cases h : i.val = 0
                  · rw [h, zero_add]
                    have h0 : (C₁.len - 1) % C₁.len = C₁.len - 1 := Nat.mod_eq_of_lt (by omega)
                    rw [h0]
                    have h1 : C₁.len - 1 + 1 = C₁.len := by omega
                    rw [h1, Nat.mod_self]
                  · have h1 : i.val + C₁.len - 1 = (i.val - 1) + C₁.len := by omega
                    rw [h1, Nat.add_mod_right]
                    have h0 : (i.val - 1) % C₁.len = i.val - 1 := Nat.mod_eq_of_lt (by omega)
                    rw [h0]
                    have h2 : i.val - 1 + 1 = i.val := by omega
                    rw [h2, Nat.mod_eq_of_lt hi]
              }
              exact Equiv.sum_comp σ (fun i => if C₁.vtx i ∈ f then 1 else 0)
            have hcnt : ∑ i : Fin C₁.len, (if C₁.vtx i ∈ f then 1 else 0) = (C₁.vertSet ∩ f).card := by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
              have himg : (Finset.univ.filter (fun i : Fin C₁.len => C₁.vtx i ∈ f)).image C₁.vtx =
                  C₁.vertSet ∩ f := by
                ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_inter, Balinski.OddCycle.vertSet]
                constructor
                · rintro ⟨i, hif, rfl⟩; exact ⟨⟨i, rfl⟩, hif⟩
                · rintro ⟨⟨i, rfl⟩, hif⟩; exact ⟨i, hif, rfl⟩
              rw [← himg, Finset.card_image_of_injective _ C₁.vtx_inj]
            rw [Finset.sum_add_distrib, hshift, hcnt] at hsum_le
            rcases C₁.odd_len with ⟨m, hm⟩
            omega
          have hadd := Finset.card_sdiff_add_card_inter C₁.vertSet f
          rw [C₁.vertSet_card] at hadd
          have h3 := C₁.len_ge3
          omega
        -- Pick distinct xa, xb ∈ C₁.vertSet \ f and u ∈ Σ(xb) ⊆ U₁
        rcases Finset.one_lt_card.mp (by omega : 1 < (C₁.vertSet \ f).card) with ⟨xa, hxa, xb, hxb, hxab⟩
        have hxaC₁ : xa ∈ C₁.vertSet := (Finset.mem_sdiff.mp hxa).1
        have hxbC₁ : xb ∈ C₁.vertSet := (Finset.mem_sdiff.mp hxb).1
        have hxb_nf : xb ∉ f := (Finset.mem_sdiff.mp hxb).2
        have hxbX : xb ∈ X := by
          rcases Finset.mem_image.mp hxbC₁ with ⟨p, _, rfl⟩; exact C₁.vtx_mem p
        have hxbG : xb ∈ N.ground := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hxbX).1
        have hxb_nU₁ : xb ∉ U₁ := (Finset.mem_sdiff.mp hxbX).2
        have hxb_ned₀ : xb ≠ d₀ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hxbX).1).1
        have hsink_xb : 2 ≤ (N.sinkSet d₀ xb).card := by
          have := hsink_ge xb hxbX; omega
        rcases Finset.card_pos.mp (by omega : 0 < (N.sinkSet d₀ xb).card) with ⟨u, hu_sink⟩
        have huU₁ : u ∈ U₁ := (Finset.mem_filter.mp hu_sink).1
        have huG : u ∈ N.ground := Finset.mem_of_mem_erase (hU₁_subW huU₁)
        have hu_ned₀ : u ≠ d₀ := (Finset.mem_erase.mp (hU₁_subW huU₁)).1
        have hxb_neu : xb ≠ u := fun h => hxb_nU₁ (h ▸ huU₁)
        have hu_nf : u ∉ f := fun huf =>
          hxb_nf (Finset.mem_filter.mp ((Finset.mem_filter.mp hu_sink).2
            (Finset.mem_filter.mpr ⟨hf, huf⟩))).2
        -- Form proper r-ideal minor R := N.minor {xb} {u}
        let R := N.minor {xb} {u}
        have hdisj_xbu : Disjoint ({xb} : Finset α) {u} := Finset.disjoint_singleton.mpr hxb_neu
        have hR_ideal : R.IsRIdeal r :=
          hmm.2 {xb} {u} (Finset.singleton_subset_iff.mpr hxbG)
            (Finset.singleton_subset_iff.mpr huG) hdisj_xbu (by simp)
        have hR_card_ge : ∀ e ∈ R.edges, r ≤ e.card := by
          intro e he
          rcases (Clutter.mem_minimalize.mp he).1 |> Finset.mem_image.mp with ⟨g, hgdel, rfl⟩
          rcases Finset.mem_filter.mp hgdel with ⟨hgE, hgxb⟩
          have hxb_ng : xb ∉ g := Finset.disjoint_singleton_right.mp hgxb
          by_cases hgr : g.card = r
          · have hgmin : g ∈ N.minEdges := Finset.mem_filter.mpr ⟨hgE, by rw [hmin, hgr]⟩
            have hu_ng : u ∉ g := by
              intro hug
              have hfg : g.erase d₀ ∈ N.linkStar d₀ u :=
                Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨hgmin, hapex g hgmin⟩, rfl⟩,
                  Finset.mem_erase.mpr ⟨hu_ned₀, hug⟩⟩
              exact hxb_ng (Finset.mem_of_mem_erase (Finset.mem_filter.mp ((Finset.mem_filter.mp hu_sink).2 hfg)).2)
            rw [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_right.mpr hu_ng), hgr]
          · have hge : r ≤ g.card := hmin ▸ Clutter.minEdgeSize_le_card hgE
            have hle := Finset.le_card_sdiff {u} g
            simp at hle; omega
        -- Both insert d₀ f and every g_w := (U₁.erase u) ∪ {xa, w} (w ∈ IC) survive as r-edges of R!
        have hf_R : insert d₀ f ∈ R.edges := by
          have ⟨_, hfcard, hmin_ins, hd₀_nf⟩ := linkClutter_mem_contract (by omega) hmin hf
          have hinsE : insert d₀ f ∈ N.edges := (Finset.mem_filter.mp hmin_ins).1
          have hdisj_xb : Disjoint (insert d₀ f) {xb} := by
            rw [Finset.disjoint_singleton_right]; simp [Finset.mem_insert, hxb_ned₀, hxb_nf]
          have hdisj_u : Disjoint (insert d₀ f) {u} := by
            rw [Finset.disjoint_singleton_right]; simp [Finset.mem_insert, hu_ned₀, hu_nf]
          simp only [R, Clutter.minor, Clutter.contract, Clutter.mem_minimalize]
          refine ⟨Finset.mem_image.mpr ⟨insert d₀ f, Finset.mem_filter.mpr ⟨hinsE, hdisj_xb⟩,
            Finset.sdiff_eq_self_of_disjoint hdisj_u⟩, ?_⟩
          rintro e' he' hsub
          rcases Finset.mem_image.mp he' with ⟨g, hgdel, rfl⟩
          have hge_r : r ≤ (g \ {u}).card := by
            rcases Clutter.exists_minimalize_subset (S := (N.delete {xb}).edges.image (fun t => t \ {u}))
              (Finset.mem_image.mpr ⟨g, hgdel, rfl⟩) with ⟨e'', he''m, he''s⟩
            exact le_trans (hR_card_ge e'' he''m) (Finset.card_le_card he''s)
          have hcard : (insert d₀ f).card = r := by
            rw [Finset.card_insert_of_notMem hd₀_nf, hfcard]; omega
          exact Finset.eq_of_subset_of_card_le hsub (by omega)
        let S₀ : Finset α := insert xa (U₁.erase u)
        have hgw_R : ∀ w ∈ IC, insert w S₀ ∈ R.edges ∧ (insert w S₀).card = r := by
          intro w hwIC
          have hxw_edge : U₁ ∪ ({xa, w} : Finset α) ∈ N₀.edges := hedge_xw xa hxaC₁ w hwIC
          have hw_nT : w ∉ T := (Finset.mem_sdiff.mp hwIC).2
          have hxbT : xb ∈ T := hC₁T hxbC₁
          have hxb_new : xb ≠ w := fun h => hw_nT (h ▸ hxbT)
          have hxb_nS : xb ∉ U₁ ∪ ({xa, w} : Finset α) := by
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            push Not; exact ⟨hxb_nU₁, hxab.symm, hxb_new⟩
          have hxaX : xa ∈ X := by
            rcases Finset.mem_image.mp hxaC₁ with ⟨p, _, rfl⟩; exact C₁.vtx_mem p
          have hwX : w ∈ X := by
            have hwV := (Finset.mem_sdiff.mp hwIC).1
            simp only [Vcyc, Finset.mem_union] at hwV
            rcases hwV with h | h | h | h
            · rcases Finset.mem_image.mp h with ⟨p, _, rfl⟩; exact C₁.vtx_mem p
            · rcases Finset.mem_image.mp h with ⟨p, _, rfl⟩; exact C₂.vtx_mem p
            · rcases Finset.mem_image.mp h with ⟨p, _, rfl⟩; exact C₃.vtx_mem p
            · rcases Finset.mem_image.mp h with ⟨p, _, rfl⟩; exact C₄.vtx_mem p
          have hxa_nU₁ : xa ∉ U₁ := (Finset.mem_sdiff.mp hxaX).2
          have hw_nU₁ : w ∉ U₁ := (Finset.mem_sdiff.mp hwX).2
          have hxa_new : xa ≠ w := fun h => hw_nT (h ▸ hC₁T hxaC₁)
          have hproj_eq : (U₁ ∪ ({xa, w} : Finset α)) \ {u} = insert w S₀ := by
            ext y
            simp only [S₀, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton, Finset.mem_erase]
            constructor
            · rintro ⟨(hyU | rfl | rfl), hyu⟩
              · right; right; exact ⟨hyu, hyU⟩
              · right; left; rfl
              · left; rfl
            · rintro (rfl | rfl | ⟨hyu, hyU⟩)
              · exact ⟨Or.inr (Or.inr rfl), fun h => hw_nU₁ (h ▸ huU₁)⟩
              · exact ⟨Or.inr (Or.inl rfl), fun h => hxa_nU₁ (h ▸ huU₁)⟩
              · exact ⟨Or.inl hyU, hyu⟩
          have hcard_gw : (insert w S₀).card = r := by
            have hw_nS₀ : w ∉ S₀ := by
              simp only [S₀, Finset.mem_insert, Finset.mem_erase]; push Not
              exact ⟨hxa_new.symm, fun _ => hw_nU₁⟩
            have hxa_ner : xa ∉ U₁.erase u := fun h => hxa_nU₁ (Finset.mem_of_mem_erase h)
            rw [Finset.card_insert_of_notMem hw_nS₀, Finset.card_insert_of_notMem hxa_ner,
              Finset.card_erase_of_mem huU₁, hU₁_eq]
            omega
          refine ⟨?_, hcard_gw⟩
          simp only [R, Clutter.minor, Clutter.contract, Clutter.mem_minimalize]
          refine ⟨Finset.mem_image.mpr ⟨U₁ ∪ {xa, w},
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxw_edge).1,
              Finset.disjoint_singleton_right.mpr hxb_nS⟩, hproj_eq⟩, ?_⟩
          rintro e' he' hsub
          rcases Finset.mem_image.mp he' with ⟨g, hgdel, rfl⟩
          have hge_r : r ≤ (g \ {u}).card := by
            rcases Clutter.exists_minimalize_subset (S := (N.delete {xb}).edges.image (fun t => t \ {u}))
              (Finset.mem_image.mpr ⟨g, hgdel, rfl⟩) with ⟨e'', he''m, he''s⟩
            exact le_trans (hR_card_ge e'' he''m) (Finset.card_le_card he''s)
          exact Finset.eq_of_subset_of_card_le hsub (by omega)
        -- Apply 1/r-packing on R
        have hR_ne : R.edges.Nonempty := ⟨insert d₀ f, hf_R⟩
        have hR_nempty : ∅ ∉ R.edges := fun hem => by have := hR_card_ge ∅ hem; simp at this; omega
        have hone_R : R.IsRCover r (fun _ => 1) := Clutter.isRCover_const_one hR_card_ge
        rcases (hL22 R hR_ne hR_nempty r (by omega)).1.mp hR_ideal (fun _ => 1) hone_R with
          ⟨_, Dset, μ, hμ, hsum_μ, hdom_μ⟩
        have hdom_R : ∀ v ∈ R.ground,
            (∑ D ∈ Dset, if v ∈ D then μ D else 0) ≤ ((1 : ℕ) : ℝ) / (r : ℝ) := by
          intro v hv; simpa [hv] using hdom_μ v hv
        rcases Finset.card_pos.mp (by omega : 0 < IC.card) with ⟨w₁, hw₁IC⟩
        have hgw₁_tight : ∑ _v ∈ insert w₁ S₀, (1 : ℕ) = r := by simpa using (hgw_R w₁ hw₁IC).2
        have hsat_w₁ := (Clutter.packing_tight_edge (by omega : 1 ≤ r) hμ hsum_μ hdom_R
          (hgw_R w₁ hw₁IC).1 hgw₁_tight).2 w₁ (Finset.mem_insert_self _ _)
        have hex_D : ∃ D ∈ Dset, w₁ ∈ D := by
          by_contra h; push Not at h
          have h0 : (∑ D ∈ Dset, if w₁ ∈ D then μ D else 0) = 0 :=
            Finset.sum_eq_zero fun D hD => if_neg (h D hD)
          rw [h0] at hsat_w₁
          have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
          have : (0 : ℝ) < 1 / (r : ℝ) := by positivity
          linarith
        rcases hex_D with ⟨D, hD, hw₁D⟩
        -- Exactness on g_{w₁} forces Disjoint D S₀!
        have hD_disj_S₀ : Disjoint D S₀ := by
          have hcard1 := (Clutter.packing_tight_edge (by omega : 1 ≤ r) hμ hsum_μ hdom_R
            (hgw_R w₁ hw₁IC).1 hgw₁_tight).1 D hD
          rw [Finset.disjoint_left]
          intro y hyD hyS₀
          have hy_new₁ : y ≠ w₁ := by
            intro hyw
            rw [hyw] at hyS₀
            have hw₁X : w₁ ∈ X := by
              have hwV := (Finset.mem_sdiff.mp hw₁IC).1
              simp only [Vcyc, Finset.mem_union] at hwV
              rcases hwV with h | h | h | h
              · rcases Finset.mem_image.mp h with ⟨p, _, rfl⟩; exact C₁.vtx_mem p
              · rcases Finset.mem_image.mp h with ⟨p, _, rfl⟩; exact C₂.vtx_mem p
              · rcases Finset.mem_image.mp h with ⟨p, _, rfl⟩; exact C₃.vtx_mem p
              · rcases Finset.mem_image.mp h with ⟨p, _, rfl⟩; exact C₄.vtx_mem p
            simp only [S₀, Finset.mem_insert, Finset.mem_erase] at hyS₀
            rcases hyS₀ with hxa_eq | ⟨_, hu⟩
            · exact (Finset.mem_sdiff.mp hw₁IC).2 (hxa_eq ▸ hC₁T hxaC₁)
            · exact (Finset.mem_sdiff.mp hw₁X).2 hu
          have h2 : ({w₁, y} : Finset α) ⊆ D ∩ insert w₁ S₀ := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_inter.mpr ⟨hw₁D, Finset.mem_insert_self _ _⟩
            · rw [Finset.mem_singleton.mp hz']
              exact Finset.mem_inter.mpr ⟨hyD, Finset.mem_insert_of_mem hyS₀⟩
          have hle := Finset.card_le_card h2
          rw [Finset.card_pair hy_new₁.symm, hcard1] at hle; omega
        -- Hence D must hit every g_w = insert w S₀ at w, so IC ⊆ D!
        have hIC_sub_D : IC ⊆ D := by
          intro w hwIC
          rcases (hμ D hD).1.1.2 (insert w S₀) (hgw_R w hwIC).1 with ⟨y, hy⟩
          rw [Finset.mem_inter] at hy
          rcases Finset.mem_insert.mp hy.2 with rfl | hyS₀
          · exact hy.1
          · exact False.elim (Finset.disjoint_left.mp hD_disj_S₀ hy.1 hyS₀)
        -- Tightness on insert d₀ f gives |f ∩ IC| ≤ |(insert d₀ f) ∩ D| = 1!
        have hf_tight : ∑ _v ∈ insert d₀ f, (1 : ℕ) = r := by
          have ⟨_, hfcard, _, hd₀_nf⟩ := linkClutter_mem_contract (by omega) hmin hf
          simp [Finset.card_insert_of_notMem hd₀_nf, hfcard]; omega
        have hcard1_f := (Clutter.packing_tight_edge (by omega : 1 ≤ r) hμ hsum_μ hdom_R
          hf_R hf_tight).1 D hD
        have hsub_f : f ∩ IC ⊆ D ∩ insert d₀ f := by
          intro y hy
          rcases Finset.mem_inter.mp hy with ⟨hyf, hyIC⟩
          exact Finset.mem_inter.mpr ⟨hIC_sub_D hyIC, Finset.mem_insert_of_mem hyf⟩
        have hle := Finset.card_le_card hsub_f
        omega
      -- Double-count incidences between U₁ and IC: 14 ≤ 2|IC| ≤ ∑_{w ∈ IC} |Σ(w)| = ∑_{u ∈ U₁} |N_G(u) ∩ IC| ≤ |U₁| ≤ 8!
      have hNG_IC_le1 : ∀ u ∈ U₁, (N.sinkNeighbors d₀ u ∩ IC).card ≤ 1 := by
        intro u huU₁
        have huW : u ∈ W := hU₁_subW huU₁
        have huG : u ∈ N.ground := Finset.mem_of_mem_erase huW
        have hud₀ : u ≠ d₀ := (Finset.mem_erase.mp huW).1
        rcases hcovmin u huG with ⟨h, hhmin, huh⟩
        have hf : h.erase d₀ ∈ Hlink.edges :=
          Finset.mem_image.mpr ⟨h, Finset.mem_filter.mpr ⟨hhmin, hapex h hhmin⟩, rfl⟩
        have hsub : N.sinkNeighbors d₀ u ∩ IC ⊆ (h.erase d₀) ∩ IC := by
          intro w hw
          rcases Finset.mem_inter.mp hw with ⟨hwN, hwIC⟩
          have hu_sink := (Finset.mem_filter.mp hwN).2
          have hfu : h.erase d₀ ∈ N.linkStar d₀ u :=
            Finset.mem_filter.mpr ⟨hf, Finset.mem_erase.mpr ⟨hud₀, huh⟩⟩
          exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ((Finset.mem_filter.mp hu_sink).2 hfu)).2, hwIC⟩
        exact le_trans (Finset.card_le_card hsub) (hf_inter_IC_le1 _ hf)
      have hIC_subX : IC ⊆ X := by
        intro w hwIC
        have hwV := (Finset.mem_sdiff.mp hwIC).1
        simp only [Vcyc, Finset.mem_union] at hwV
        rcases hwV with h | h | h | h
        · rcases Finset.mem_image.mp h with ⟨p, _, rfl⟩; exact C₁.vtx_mem p
        · rcases Finset.mem_image.mp h with ⟨p, _, rfl⟩; exact C₂.vtx_mem p
        · rcases Finset.mem_image.mp h with ⟨p, _, rfl⟩; exact C₃.vtx_mem p
        · rcases Finset.mem_image.mp h with ⟨p, _, rfl⟩; exact C₄.vtx_mem p
      have hbip : ∑ w ∈ IC, (N.sinkSet d₀ w).card = ∑ u ∈ U₁, (N.sinkNeighbors d₀ u ∩ IC).card := by
        calc ∑ w ∈ IC, (N.sinkSet d₀ w).card
            = ∑ w ∈ IC, ∑ u ∈ U₁, if u ∈ N.sinkSet d₀ w then 1 else 0 := by
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
              congr 1; ext u; simp only [Finset.mem_filter]
              exact ⟨fun h => ⟨(Finset.mem_filter.mp h).1, h⟩, fun h => h.2⟩
          _ = ∑ u ∈ U₁, ∑ w ∈ IC, if u ∈ N.sinkSet d₀ w then 1 else 0 := Finset.sum_comm
          _ = ∑ u ∈ U₁, (N.sinkNeighbors d₀ u ∩ IC).card := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
              congr 1; ext w
              simp only [Finset.mem_filter, Finset.mem_inter, Clutter.sinkNeighbors]
              constructor
              · rintro ⟨hwIC, huw⟩; exact ⟨⟨hIC_subX hwIC, huw⟩, hwIC⟩
              · rintro ⟨⟨_, huw⟩, hwIC⟩; exact ⟨hwIC, huw⟩
      have hlo : 2 * IC.card ≤ ∑ w ∈ IC, (N.sinkSet d₀ w).card := by
        calc 2 * IC.card = ∑ _w ∈ IC, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ w ∈ IC, (N.sinkSet d₀ w).card := by
              refine Finset.sum_le_sum fun w hw => ?_
              have := hsink_ge w (hIC_subX hw); omega
      have hhi : ∑ u ∈ U₁, (N.sinkNeighbors d₀ u ∩ IC).card ≤ U₁.card := by
        calc ∑ u ∈ U₁, (N.sinkNeighbors d₀ u ∩ IC).card
            ≤ ∑ _u ∈ U₁, 1 := Finset.sum_le_sum fun u hu => hNG_IC_le1 u hu
          _ = U₁.card := by simp
      omega

/-- Theorem 4.3 (`thm:boundary-r67`): Boundary exclusion for `r ∈ {6, 7, 8, 9}` and complete
common-apex closure `τ(N_r) ≥ 2` for `r ∈ {3, 4, 5, 6, 7}`. -/
theorem theorem_4_3_proved (hL22 : Lemma22Poly α) (hL23Jk : Lemma23Jk)
    (hL24 : Lemma24BasicMM α) :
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
      2 ≤ N.minEdgesClutter.tau) := by
  refine ⟨fun r N d₀ hr hmm hmin hd₀ hapex hnext hn hU₁ =>
    boundary_exclusion_r6789_core hL22 hL23Jk hL24 r hr N hmm hmin d₀ hd₀ hapex hnext hn hU₁, ?_⟩
  intro r N hr_mem hmm hmin
  have hr3 : 3 ≤ r := by fin_cases hr_mem <;> omega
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
  have h41 := theorem_4_1_proved hL22 hL23Jk hL24 r hr3 N hmm hmin d₀ hd₀ hapex
  rcases h41 with ⟨_, hΔ1, hnext_eq, _, _, _, _, _, _, _, _, _, hN_ge, _, _, _, _, hU₁_le, _, _, _,
    hr_quad, hr6, _, _, hU₁_dich, _, hceil2⟩
  fin_cases hr_mem
  · omega
  · omega
  · omega
  · -- r = 6: Δ = 1, |U₁| = 5, n = 16
    have hΔ : N.nextEdgeSize - 6 = 1 := by nlinarith
    have hnext : N.nextEdgeSize = 7 := by omega
    have hU₁ : (N.commonApexU1 d₀).card = 5 := by
      rcases hU₁_dich with h | h
      · exact h
      · rw [hΔ] at h; omega
    have hn : N.ground.card = 16 := by omega
    exact boundary_exclusion_r6789_core hL22 hL23Jk hL24 6 (by simp) N hmm hmin d₀ hd₀ hapex hnext hn hU₁
  · -- r = 7: Δ = 1, |U₁| = 6, n = 19
    have hΔ : N.nextEdgeSize - 7 = 1 := by nlinarith
    have hnext : N.nextEdgeSize = 8 := by omega
    have hU₁ : (N.commonApexU1 d₀).card = 6 := by
      rcases hU₁_dich with h | h
      · exact h
      · rw [hΔ] at h; omega
    have hn : N.ground.card = 19 := by omega
    exact boundary_exclusion_r6789_core hL22 hL23Jk hL24 7 (by simp) N hmm hmin d₀ hd₀ hapex hnext hn hU₁

end Proofs

end DingClutter
