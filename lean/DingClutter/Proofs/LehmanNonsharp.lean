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
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 (Part 3): Nonsharp Excess Bound & Repeated-Label Parity Laws

Unconditional proof (parametrized on Section 2 `Lemma 2.2`) of:
- Theorem 5.5 (`theorem_5_5_nonsharp_excess_and_parity`).
-/

@[expose] public section

open scoped BigOperators

namespace DingClutter

namespace Proofs

variable {α : Type*} [DecidableEq α]

/-! ### Helper 1: Periodicity + Injectivity on `Finset.range m` -/

private lemma periodic_val_mod {m : ℕ} (hm : 0 < m) (v : ℕ → α)
    (hper : ∀ i, v (i + m) = v i) (i : ℕ) : v i = v (i % m) := by
  have hmul : ∀ q r : ℕ, v (r + m * q) = v r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, hper, ih]
  have hdiv : i % m + m * (i / m) = i := by
    rw [Nat.add_comm]; exact Nat.div_add_mod i m
  conv_lhs => rw [← hdiv]
  exact hmul (i / m) (i % m)

private lemma periodic_inj_iff {m : ℕ} (hm : 0 < m) (v : ℕ → α)
    (hper : ∀ i, v (i + m) = v i) (hinj : Set.InjOn v (Finset.range m : Set ℕ))
    (i j : ℕ) : v i = v j ↔ i % m = j % m := by
  rw [periodic_val_mod hm v hper i, periodic_val_mod hm v hper j]
  constructor
  · intro heq
    exact hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt i hm)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt j hm))) heq
  · intro heq; rw [heq]

/-! ### Helper 2: Even-Length Maximal Runs Imply Even Total Count -/

private lemma even_card_of_even_runs :
    ∀ (n : ℕ) (P : ℕ → Prop) [DecidablePred P],
      ¬ P 0 → ¬ P n →
      (∀ a L : ℕ, 1 ≤ L → a + L ≤ n →
        (∀ t < L, P (a + t)) → (a = 0 ∨ ¬ P (a - 1)) → ¬ P (a + L) → Even L) →
      Even ((Finset.range n).filter P).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P _ hP0 hPn hruns
    by_cases hex : ∃ j < n, P j
    · let a := Nat.find hex
      have ha_spec := Nat.find_spec hex
      have ha_lt : a < n := ha_spec.1
      have ha_P : P a := ha_spec.2
      have ha_min : ∀ j < a, ¬ P j := fun j hj hPj =>
        Nat.find_min hex hj ⟨lt_trans hj ha_lt, hPj⟩
      have ha_pos : 1 ≤ a := by
        by_contra h0; have : a = 0 := by omega
        exact hP0 (this ▸ ha_P)
      have hex_end : ∃ L, 1 ≤ L ∧ ¬ P (a + L) :=
        ⟨n - a, by omega, by rw [Nat.add_sub_of_le (le_of_lt ha_lt)]; exact hPn⟩
      let L := Nat.find hex_end
      have hL_spec := Nat.find_spec hex_end
      have hL_ge1 : 1 ≤ L := hL_spec.1
      have hL_nP : ¬ P (a + L) := hL_spec.2
      have hL_le : a + L ≤ n := by
        have := Nat.find_min' hex_end (m := n - a) ⟨by omega, by rw [Nat.add_sub_of_le (le_of_lt ha_lt)]; exact hPn⟩
        omega
      have hL_all : ∀ t < L, P (a + t) := by
        intro t ht
        by_cases ht0 : t = 0
        · simpa [ht0] using ha_P
        · by_contra hnt; exact Nat.find_min hex_end ht ⟨by omega, hnt⟩
      have hL_even : Even L :=
        hruns a L hL_ge1 hL_le hL_all (Or.inr (ha_min (a - 1) (by omega))) hL_nP
      let n' := n - (a + L)
      let P' : ℕ → Prop := fun j => P (a + L + j)
      have hn'_lt : n' < n := by omega
      have hP'0 : ¬ P' 0 := by simpa [P'] using hL_nP
      have hP'n : ¬ P' n' := by simp only [P', n', Nat.add_sub_of_le hL_le]; exact hPn
      have hruns' : ∀ a' L' : ℕ, 1 ≤ L' → a' + L' ≤ n' →
          (∀ t < L', P' (a' + t)) → (a' = 0 ∨ ¬ P' (a' - 1)) → ¬ P' (a' + L') → Even L' := by
        intro a' L' hL'1 hle' hall' hleft' hright'
        refine hruns (a + L + a') L' hL'1 (by omega)
          (fun t ht => by have := hall' t ht; simpa [P', Nat.add_assoc] using this)
          ?_ (by simpa [P', Nat.add_assoc] using hright')
        right
        rcases hleft' with rfl | hprev
        · exact False.elim (hP'0 (by simpa using hall' 0 (by omega)))
        · have ha'_pos : 1 ≤ a' := by
            by_contra h0; have : a' = 0 := by omega
            exact hP'0 (this ▸ by simpa using hall' 0 (by omega))
          have : a + L + a' - 1 = a + L + (a' - 1) := by omega
          rw [this]; exact hprev
      have hrest_even : Even ((Finset.range n').filter P').card :=
        ih n' hn'_lt P' hP'0 hP'n hruns'
      have hcard_eq : ((Finset.range n).filter P).card =
          L + ((Finset.range n').filter P').card := by
        have hdisj : Disjoint ((Finset.range L).image (fun t => a + t))
            (((Finset.range n').filter P').image (fun j => a + L + j)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨t, ht, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨j, _, heq⟩
          rw [Finset.mem_range] at ht; omega
        have hunion : (Finset.range n).filter P =
            ((Finset.range L).image (fun t => a + t)) ∪
            (((Finset.range n').filter P').image (fun j => a + L + j)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ⟨hxn, hPx⟩
            have hxa : a ≤ x := by by_contra hlt; exact ha_min x (by omega) hPx
            by_cases hxL : x < a + L
            · left; exact ⟨x - a, by omega, by omega⟩
            · right; exact ⟨x - (a + L), ⟨by omega, by simpa [P', Nat.add_sub_of_le (by omega : a + L ≤ x)] using hPx⟩, by omega⟩
          · rintro (⟨t, ht, rfl⟩ | ⟨j, ⟨hjn', hPj⟩, rfl⟩)
            · exact ⟨by omega, hL_all t ht⟩
            · exact ⟨by omega, hPj⟩
        rw [hunion, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun _ _ h => by omega),
          Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
      rw [hcard_eq]
      exact hL_even.add hrest_even
    · push Not at hex
      have hemp : (Finset.range n).filter P = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
        rintro ⟨hjn, hPj⟩; exact hex j hjn hPj
      rw [hemp, Finset.card_empty]; exact Even.zero

/-! ### Helper 3: Alternating Bad/Good Run Decomposition on a Cycle Starting at a Bad Edge -/

open Classical in
private lemma cycle_run_decomp
    {m : ℕ} (hm : 3 ≤ m) (v : ℕ → α) (hper : ∀ i, v (i + m) = v i)
    (hinj : Set.InjOn v (Finset.range m : Set ℕ))
    (isGood : ℕ → Prop) [DecidablePred isGood]
    (hgood_per : ∀ i, isGood (i + m) ↔ isGood i)
    (heven_run : ∀ a L : ℕ, 1 ≤ L → L < m →
      ¬ isGood (a + m - 1) → (∀ t < L, isGood (a + t)) → ¬ isGood (a + L) → Even L)
    (a₀ : ℕ) (hbad0 : ¬ isGood a₀) (hgood_prev : isGood (a₀ + m - 1)) :
    ∀ k ≤ m, (k < m → ¬ isGood (a₀ + k) ∧ isGood (a₀ + k + m - 1)) →
      ∃ (badIdx goodIdx : List ℕ) (R : Finset α) (oddCnt : ℕ),
        (k < m → 1 ≤ badIdx.length) ∧
        (∀ i ∈ badIdx, ¬ isGood i) ∧
        (∀ i ∈ goodIdx, isGood i) ∧
        (∀ x ∈ R, ∃ t, k ≤ t ∧ t < m ∧ x = v (a₀ + t)) ∧
        2 * R.card = ((Finset.range m).filter (fun s => k ≤ s ∧ isGood (a₀ + s))).card ∧
        2 * (badIdx.length + goodIdx.length) + oddCnt = m - k ∧
        (((Finset.range m).filter (fun s => k ≤ s ∧
          ∃ b : ℕ, Odd b ∧ b < m ∧ isGood (a₀ + s + m - 1) ∧
            (∀ t < b, ¬ isGood (a₀ + s + t)) ∧ isGood (a₀ + s + b))).card ≤ oddCnt) ∧
        (∀ S : Finset α,
          (∀ i ∈ badIdx, v i ∉ S ∧ v (i + 1) ∉ S) →
          (∀ i ∈ goodIdx, ({v i, v (i + 1)} ∩ S).card = 1) →
          (∀ t, k ≤ t → t < m → isGood (a₀ + t) → v (a₀ + t) ∈ S ∨ v (a₀ + t + 1) ∈ S) →
          ∀ t, k ≤ t → t < m → (v (a₀ + t) ∈ S ↔ v (a₀ + t) ∈ R)) := by
  have hm_pos : 0 < m := by omega
  have hne_adj : ∀ i : ℕ, v i ≠ v (i + 1) := by
    intro i heq
    have hmod := (periodic_inj_iff hm_pos v hper hinj i (i + 1)).mp heq
    have h1 : (i + 1) % m = (i % m + 1) % m := by rw [Nat.add_mod i 1, Nat.add_mod (i % m) 1, Nat.mod_mod]
    have hlt := Nat.mod_lt i hm_pos
    by_cases hlt1 : i % m + 1 < m
    · rw [h1, Nat.mod_eq_of_lt hlt1] at hmod; omega
    · have : i % m + 1 = m := by omega
      rw [h1, this, Nat.mod_self] at hmod; omega
  have hv_same_range : ∀ t₁ t₂ : ℕ, t₁ < m → t₂ < m → v (a₀ + t₁) = v (a₀ + t₂) → t₁ = t₂ := by
    intro t₁ t₂ ht₁ ht₂ heq
    have hmod := (periodic_inj_iff hm_pos v hper hinj (a₀ + t₁) (a₀ + t₂)).mp heq
    have hsub : ∀ t < m, ((a₀ + t) + (m - a₀ % m)) % m = t := by
      intro t ht
      have h1 : a₀ + t + (m - a₀ % m) = (a₀ / m + 1) * m + t := by
        have hdm := Nat.div_add_mod a₀ m
        have hlt := Nat.mod_lt a₀ hm_pos
        have hmul : (a₀ / m + 1) * m = m * (a₀ / m) + m := by ring
        omega
      rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ht]
    have h2 : ((a₀ + t₁) + (m - a₀ % m)) % m = ((a₀ + t₂) + (m - a₀ % m)) % m := by
      rw [Nat.add_mod (a₀ + t₁), Nat.add_mod (a₀ + t₂), hmod]
    rw [hsub t₁ ht₁, hsub t₂ ht₂] at h2
    exact h2
  intro k
  induction hn : m - k using Nat.strong_induction_on generalizing k with
  | h d ih =>
    intro hkm hstart
    by_cases hkeq : k = m
    · refine ⟨[], [], ∅, 0, fun h => by omega, by simp, by simp, by simp, ?_, by simp; omega, ?_, fun _ _ _ _ t hkt htm => by omega⟩
      · have hemp : (Finset.range m).filter (fun s => k ≤ s ∧ isGood (a₀ + s)) = ∅ := by
          ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]; omega
        rw [hemp, Finset.card_empty, Finset.card_empty]
      · have hemp : (Finset.range m).filter (fun s => k ≤ s ∧
            ∃ b : ℕ, Odd b ∧ b < m ∧ isGood (a₀ + s + m - 1) ∧
              (∀ t < b, ¬ isGood (a₀ + s + t)) ∧ isGood (a₀ + s + b)) = ∅ := by
          ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]; omega
        rw [hemp, Finset.card_empty]
    · have hklt : k < m := by omega
      have ⟨hk_bad, _⟩ := hstart hklt
      have hex_b : ∃ b, 1 ≤ b ∧ isGood (a₀ + k + b) := by
        refine ⟨m - 1 - k, ?_, ?_⟩
        · by_contra hle
          have : a₀ + k = a₀ + m - 1 := by omega
          exact hk_bad (this ▸ hgood_prev)
        · have : a₀ + k + (m - 1 - k) = a₀ + m - 1 := by omega
          rw [this]; exact hgood_prev
      let b := Nat.find hex_b
      have hb_spec := Nat.find_spec hex_b
      have hb1 : 1 ≤ b := hb_spec.1
      have hb_good : isGood (a₀ + k + b) := hb_spec.2
      have hkb_lt : k + b < m := by
        have hle : b ≤ m - 1 - k := Nat.find_min' hex_b (show 1 ≤ m - 1 - k ∧ isGood (a₀ + k + (m - 1 - k)) from
          ⟨by
            by_contra h0
            have h1 : a₀ + k = a₀ + m - 1 := by omega
            exact hk_bad (h1 ▸ hgood_prev),
           by
            have h1 : a₀ + k + (m - 1 - k) = a₀ + m - 1 := by omega
            rw [h1]; exact hgood_prev⟩)
        omega
      have hb_all : ∀ t < b, ¬ isGood (a₀ + k + t) := by
        intro t ht
        by_cases ht0 : t = 0
        · simpa [ht0] using hk_bad
        · intro hg; exact Nat.find_min hex_b ht ⟨by omega, hg⟩
      have hex_g : ∃ g, 1 ≤ g ∧ ¬ isGood (a₀ + k + b + g) := by
        refine ⟨m - (k + b), by omega, ?_⟩
        have : a₀ + k + b + (m - (k + b)) = a₀ + m := by omega
        rw [this, hgood_per]; exact hbad0
      let g := Nat.find hex_g
      have hg_spec := Nat.find_spec hex_g
      have hg1 : 1 ≤ g := hg_spec.1
      have hg_bad : ¬ isGood (a₀ + k + b + g) := hg_spec.2
      have hkbg_le : k + b + g ≤ m := by
        have hle : g ≤ m - (k + b) := Nat.find_min' hex_g (show 1 ≤ m - (k + b) ∧ ¬ isGood (a₀ + k + b + (m - (k + b))) from
          ⟨by omega, by
            have h1 : a₀ + k + b + (m - (k + b)) = a₀ + m := by omega
            rw [h1, hgood_per]; exact hbad0⟩)
        omega
      have hg_all : ∀ t < g, isGood (a₀ + k + b + t) := by
        intro t ht
        by_cases ht0 : t = 0
        · simpa [ht0] using hb_good
        · by_contra hnb; exact Nat.find_min hex_g ht ⟨by omega, hnb⟩
      have hg_prev_bad : ¬ isGood (a₀ + k + b + m - 1) := by
        have h1 : a₀ + k + b + m - 1 = (a₀ + k + (b - 1)) + m := by omega
        rw [h1, hgood_per]; exact hb_all (b - 1) (by omega)
      have hg_even : Even g :=
        heven_run (a₀ + k + b) g hg1 (by omega) hg_prev_bad hg_all hg_bad
      rcases hg_even with ⟨t_g, htg_eq⟩
      have htg1 : 1 ≤ t_g := by omega
      set k' := k + b + g
      have hk'_start : k' < m → ¬ isGood (a₀ + k') ∧ isGood (a₀ + k' + m - 1) := by
        intro hk'lt
        refine ⟨by simpa [k', Nat.add_assoc] using hg_bad, ?_⟩
        have h1 : a₀ + k' + m - 1 = (a₀ + k + b + (g - 1)) + m := by omega
        rw [h1, hgood_per]; exact hg_all (g - 1) (by omega)
      rcases ih (m - k') (by omega) k' rfl hkbg_le hk'_start with
        ⟨badRest, goodRest, RRest, oddRest, _, hbr_bad, hgr_good, hRRest_idx, hRRest_card, hlen_rest, hodd_rest, hS_rest⟩
      let badLoc : List ℕ := ((List.range (b / 2)).map (fun j => a₀ + k + 2 * j)) ++ [a₀ + k + (b - 1)]
      let goodLoc : List ℕ := (List.range (t_g - 1)).map (fun j => a₀ + k + b + 2 * j + 1)
      let RLoc : Finset α := (Finset.range t_g).image (fun j => v (a₀ + k + b + 2 * j + 1))
      let oddLoc : ℕ := if Odd b then 1 else 0
      refine ⟨badLoc ++ badRest, goodLoc ++ goodRest, RLoc ∪ RRest, oddLoc + oddRest,
        fun _ => by simp [badLoc]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rcases List.mem_append.mp hi with hiL | hiR
        · rcases List.mem_append.mp hiL with hi1 | hi2
          · rcases List.mem_map.mp hi1 with ⟨j, hj, rfl⟩
            rw [List.mem_range] at hj; exact hb_all (2 * j) (by omega)
          · rcases List.mem_singleton.mp hi2 with rfl
            exact hb_all (b - 1) (by omega)
        · exact hbr_bad i hiR
      · intro i hi
        rcases List.mem_append.mp hi with hiL | hiR
        · rcases List.mem_map.mp hiL with ⟨j, hj, rfl⟩
          rw [List.mem_range] at hj
          have h1 : a₀ + k + b + 2 * j + 1 = a₀ + k + b + (2 * j + 1) := by omega
          rw [h1]; exact hg_all (2 * j + 1) (by omega)
        · exact hgr_good i hiR
      · intro x hx
        rcases Finset.mem_union.mp hx with hxL | hxR
        · rcases Finset.mem_image.mp hxL with ⟨j, hj, rfl⟩
          rw [Finset.mem_range] at hj
          exact ⟨k + b + 2 * j + 1, by omega, by omega, by congr 1; omega⟩
        · rcases hRRest_idx x hxR with ⟨t, htk', htm, rfl⟩
          exact ⟨t, by omega, htm, rfl⟩
      · -- 2 * (RLoc ∪ RRest).card = ((Finset.range m).filter (k ≤ s ∧ isGood (a₀ + s))).card
        have hRLoc_card : RLoc.card = t_g := by
          rw [Finset.card_image_of_injOn, Finset.card_range]
          intro j₁ hj₁ j₂ hj₂ heq
          dsimp only at heq
          rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
          have h1 : a₀ + k + b + 2 * j₁ + 1 = a₀ + (k + b + 2 * j₁ + 1) := by omega
          have h2 : a₀ + k + b + 2 * j₂ + 1 = a₀ + (k + b + 2 * j₂ + 1) := by omega
          rw [h1, h2] at heq
          have := hv_same_range (k + b + 2 * j₁ + 1) (k + b + 2 * j₂ + 1) (by omega) (by omega) heq
          omega
        have hdisj_R : Disjoint RLoc RRest := by
          rw [Finset.disjoint_left]; intro x hxL hxR
          rcases Finset.mem_image.mp hxL with ⟨j, hj, rfl⟩
          rw [Finset.mem_range] at hj
          rcases hRRest_idx _ hxR with ⟨t, htk', htm, heq⟩
          have h1 : a₀ + k + b + 2 * j + 1 = a₀ + (k + b + 2 * j + 1) := by omega
          rw [h1] at heq
          have := hv_same_range (k + b + 2 * j + 1) t (by omega) htm heq; omega
        have hfilt_split : (Finset.range m).filter (fun s => k ≤ s ∧ isGood (a₀ + s)) =
            ((Finset.range g).image (fun j => k + b + j)) ∪
            ((Finset.range m).filter (fun s => k' ≤ s ∧ isGood (a₀ + s))) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ⟨hsm, hks, hgs⟩
            by_cases hsk' : k' ≤ s
            · exact Or.inr ⟨hsm, hsk', hgs⟩
            · have hsb : k + b ≤ s := by
                by_contra hlt
                have : a₀ + s = a₀ + k + (s - k) := by omega
                exact hb_all (s - k) (by omega) (this ▸ hgs)
              exact Or.inl ⟨s - (k + b), by omega, by omega⟩
          · rintro (⟨j, hj, rfl⟩ | ⟨hsm, hsk', hgs⟩)
            · refine ⟨by omega, by omega, ?_⟩
              have : a₀ + (k + b + j) = a₀ + k + b + j := by omega
              rw [this]; exact hg_all j hj
            · exact ⟨hsm, by omega, hgs⟩
        have hdisj_f : Disjoint ((Finset.range g).image (fun j => k + b + j))
            ((Finset.range m).filter (fun s => k' ≤ s ∧ isGood (a₀ + s))) := by
          rw [Finset.disjoint_left]; intro s h1 h2
          rcases Finset.mem_image.mp h1 with ⟨j, hj, rfl⟩
          rw [Finset.mem_range] at hj
          have := (Finset.mem_filter.mp h2).2.1; omega
        rw [Finset.card_union_of_disjoint hdisj_R, hRLoc_card,
          hfilt_split, Finset.card_union_of_disjoint hdisj_f,
          Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
        omega
      · have hbl : badLoc.length = b / 2 + 1 := by simp [badLoc]
        have hgl : goodLoc.length = t_g - 1 := by simp [goodLoc]
        have hodd_id : 2 * (b / 2) + oddLoc = b := by
          simp only [oddLoc]
          rcases Nat.even_or_odd b with ⟨c, hc⟩ | ho
          · rw [if_neg (Nat.not_odd_iff_even.mpr ⟨c, hc⟩)]; omega
          · rw [if_pos ho]; rcases ho with ⟨c, hc⟩; omega
        simp only [List.length_append, hbl, hgl]; omega
      · set Sfull := (Finset.range m).filter (fun s => k ≤ s ∧
          ∃ b' : ℕ, Odd b' ∧ b' < m ∧ isGood (a₀ + s + m - 1) ∧
            (∀ t < b', ¬ isGood (a₀ + s + t)) ∧ isGood (a₀ + s + b'))
        set Srest := (Finset.range m).filter (fun s => k' ≤ s ∧
          ∃ b' : ℕ, Odd b' ∧ b' < m ∧ isGood (a₀ + s + m - 1) ∧
            (∀ t < b', ¬ isGood (a₀ + s + t)) ∧ isGood (a₀ + s + b'))
        have hsub : Sfull ⊆ (if Odd b then {k} else ∅) ∪ Srest := by
          intro s hs
          rcases Finset.mem_filter.mp hs with ⟨hsm, hks, b', hb'odd, hb'm, hgp, hba, hge⟩
          by_cases hsk' : k' ≤ s
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hsm, hsk', b', hb'odd, hb'm, hgp, hba, hge⟩)
          · have hsk : s = k := by
              by_contra hne
              by_cases hsb : s < k + b
              · have h1 : a₀ + s + m - 1 = (a₀ + k + (s - k - 1)) + m := by omega
                rw [h1, hgood_per] at hgp
                exact hb_all (s - k - 1) (by omega) hgp
              · have h1 : a₀ + s + 0 = a₀ + k + b + (s - (k + b)) := by omega
                have hb'pos : 0 < b' := by rcases hb'odd with ⟨c, hc⟩; omega
                exact hba 0 hb'pos (h1 ▸ hg_all (s - (k + b)) (by omega))
            subst hsk
            have hb'eq : b' = b := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact hb_all b' hlt (by simpa [Nat.add_assoc] using hge)
              · exact hba b hgt (by simpa [Nat.add_assoc] using hb_good)
            rw [hb'eq] at hb'odd
            exact Finset.mem_union_left _ (by simp [hb'odd])
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le (if Odd b then {k} else ∅) Srest
        have h3 : (if Odd b then ({k} : Finset ℕ) else ∅).card = oddLoc := by
          by_cases ho : Odd b <;> simp [oddLoc, ho]
        omega
      · intro S hSbad hSgood hSall t hkt htm
        have hSbadL : ∀ i ∈ badLoc, v i ∉ S ∧ v (i + 1) ∉ S :=
          fun i hi => hSbad i (List.mem_append_left _ hi)
        have hSgoodL : ∀ i ∈ goodLoc, ({v i, v (i + 1)} ∩ S).card = 1 :=
          fun i hi => hSgood i (List.mem_append_left _ hi)
        have hSrest_res := hS_rest S
          (fun i hi => hSbad i (List.mem_append_right _ hi))
          (fun i hi => hSgood i (List.mem_append_right _ hi))
          (fun s hsk' hsm hg => hSall s (by omega) hsm hg)
        have hbad_out : ∀ s, k ≤ s → s ≤ k + b → v (a₀ + s) ∉ S := by
          intro s hks hskb
          by_cases h1 : s - k < 2 * (b / 2)
          · have hmem : a₀ + k + 2 * ((s - k) / 2) ∈ badLoc :=
              List.mem_append_left _ (List.mem_map.mpr ⟨(s - k) / 2, List.mem_range.mpr (by omega), rfl⟩)
            have ⟨h0, h1'⟩ := hSbadL _ hmem
            by_cases hpar : (s - k) % 2 = 0
            · have : a₀ + s = a₀ + k + 2 * ((s - k) / 2) := by omega
              rw [this]; exact h0
            · have : a₀ + s = a₀ + k + 2 * ((s - k) / 2) + 1 := by omega
              rw [this]; exact h1'
          · have hmem : a₀ + k + (b - 1) ∈ badLoc :=
              List.mem_append_right _ (List.mem_singleton.mpr rfl)
            have ⟨h0, h1'⟩ := hSbadL _ hmem
            by_cases hlast : s = k + b
            · have : a₀ + s = a₀ + k + (b - 1) + 1 := by omega
              rw [this]; exact h1'
            · have : a₀ + s = a₀ + k + (b - 1) := by omega
              rw [this]; exact h0
        have hgood_alt : ∀ j < t_g,
            v (a₀ + k + b + 2 * j) ∉ S ∧ v (a₀ + k + b + 2 * j + 1) ∈ S := by
          intro j
          induction j with
          | zero =>
            intro _
            have h0 : v (a₀ + k + b) ∉ S := by
              simpa [Nat.add_assoc] using hbad_out (k + b) (by omega) (le_refl _)
            have hhit := hSall (k + b) (by omega) (by omega) (by simpa [Nat.add_assoc] using hb_good)
            have h1 : v (a₀ + k + b + 1) ∈ S := by
              rcases hhit with h | h
              · exact False.elim (h0 (by simpa [Nat.add_assoc] using h))
              · simpa [Nat.add_assoc] using h
            exact ⟨by simpa using h0, by simpa using h1⟩
          | succ j ihj =>
            intro hlt
            have ⟨_, hprev_in⟩ := ihj (by omega)
            have hmem : a₀ + k + b + 2 * j + 1 ∈ goodLoc :=
              List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩
            have hex1 := hSgoodL _ hmem
            have heven_out : v (a₀ + k + b + 2 * (j + 1)) ∉ S := by
              intro hin
              have hidx : a₀ + k + b + 2 * (j + 1) = (a₀ + k + b + 2 * j + 1) + 1 := by omega
              rw [hidx] at hin
              have hsub : ({v (a₀ + k + b + 2 * j + 1), v ((a₀ + k + b + 2 * j + 1) + 1)} : Finset α) ⊆
                  ({v (a₀ + k + b + 2 * j + 1), v ((a₀ + k + b + 2 * j + 1) + 1)} ∩ S) := by
                intro q hq; refine Finset.mem_inter.mpr ⟨hq, ?_⟩
                rcases Finset.mem_insert.mp hq with rfl | hq'
                · exact hprev_in
                · exact (Finset.mem_singleton.mp hq') ▸ hin
              have hle := Finset.card_le_card hsub
              rw [Finset.card_pair (hne_adj _), hex1] at hle; omega
            have hgood_next : isGood (a₀ + (k + b + 2 * (j + 1))) := by
              have : a₀ + (k + b + 2 * (j + 1)) = a₀ + k + b + 2 * (j + 1) := by omega
              rw [this]; exact hg_all (2 * (j + 1)) (by omega)
            have hhit := hSall (k + b + 2 * (j + 1)) (by omega) (by omega) hgood_next
            have hodd_in : v (a₀ + k + b + 2 * (j + 1) + 1) ∈ S := by
              rcases hhit with h | h
              · exact False.elim (heven_out (by simpa [Nat.add_assoc] using h))
              · simpa [Nat.add_assoc] using h
            exact ⟨heven_out, hodd_in⟩
        by_cases htk' : t < k'
        · have hnotRRest : v (a₀ + t) ∉ RRest := by
            intro hmem
            rcases hRRest_idx _ hmem with ⟨t', ht'k', ht'm, heq⟩
            have := hv_same_range t t' htm ht'm heq; omega
          simp only [Finset.mem_union, hnotRRest, or_false]
          by_cases htb : t < k + b
          · have h1 : v (a₀ + t) ∉ S := hbad_out t hkt (by omega)
            have h2 : v (a₀ + t) ∉ RLoc := by
              intro hmem
              rcases Finset.mem_image.mp hmem with ⟨j, hj, heq⟩
              rw [Finset.mem_range] at hj
              have : a₀ + k + b + 2 * j + 1 = a₀ + (k + b + 2 * j + 1) := by omega
              rw [this] at heq
              have := hv_same_range (k + b + 2 * j + 1) t (by omega) htm heq; omega
            simp [h1, h2]
          · set d_off := t - (k + b)
            have hd_lt : d_off < g := by omega
            by_cases hpar : d_off % 2 = 0
            · have h1 : v (a₀ + t) ∉ S := by
                have := (hgood_alt (d_off / 2) (by omega)).1
                have heq : a₀ + t = a₀ + k + b + 2 * (d_off / 2) := by omega
                rwa [heq]
              have h2 : v (a₀ + t) ∉ RLoc := by
                intro hmem
                rcases Finset.mem_image.mp hmem with ⟨j, hj, heq⟩
                rw [Finset.mem_range] at hj
                have : a₀ + k + b + 2 * j + 1 = a₀ + (k + b + 2 * j + 1) := by omega
                rw [this] at heq
                have := hv_same_range (k + b + 2 * j + 1) t (by omega) htm heq; omega
              simp [h1, h2]
            · have h1 : v (a₀ + t) ∈ S := by
                have := (hgood_alt (d_off / 2) (by omega)).2
                have heq : a₀ + t = a₀ + k + b + 2 * (d_off / 2) + 1 := by omega
                rwa [heq]
              have h2 : v (a₀ + t) ∈ RLoc := by
                refine Finset.mem_image.mpr ⟨d_off / 2, Finset.mem_range.mpr (by omega), ?_⟩
                congr 1; omega
              simp [h1, h2]
        · have hnotRLoc : v (a₀ + t) ∉ RLoc := by
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨j, hj, heq⟩
            rw [Finset.mem_range] at hj
            have : a₀ + k + b + 2 * j + 1 = a₀ + (k + b + 2 * j + 1) := by omega
            rw [this] at heq
            have := hv_same_range (k + b + 2 * j + 1) t (by omega) htm heq; omega
          simp only [Finset.mem_union, hnotRLoc, false_or]
          exact hSrest_res t (by omega) htm

/-! ### Modular Helpers for Theorem 5.5 (`thm:nonsharp`) -/

set_option maxHeartbeats 800000 in
private lemma nonsharp_pack_lam (hL22 : Lemma22Poly α)
    {r : ℕ} (hr : 3 ≤ r) {N : Clutter α}
    (hmm : N.IsMinorMinimalNonRIdeal r) (hmin : N.minEdgeSize = r)
    {D C : Finset α} (hD : D ⊆ N.ground) (hC : C ⊆ N.ground) (hDC : Disjoint D C)
    (hD2 : 2 ≤ D.card)
    (hMleh : (N.minor D C).HasLehmanCore)
    (hMq : r + 1 ≤ (N.minor D C).minEdgeSize)
    {u : α} (hu : N.IsActiveRoot D u)
    (hTne : (N.privateOrdinaryTraces D C u).Nonempty)
    (A B : Fin (N.minor D C).ground.card → Finset α)
    (hA : ∀ i, A i ∈ (N.minor D C).minEdges) (hAinj : Function.Injective A)
    (hB : ∀ j, B j ∈ (N.minor D C).minSizeCovers) (hBinj : Function.Injective B)
    (hAB : ∀ i j, (A i ∩ B j).card = 1 + if i = j then (N.minor D C).minEdgeSize * (N.minor D C).tau - (N.minor D C).ground.card else 0)
    (lam : Fin (N.minor D C).ground.card → ℝ) (y : α → ℕ)
    (hlam_nn : ∀ i, 0 ≤ lam i)
    (hlam_sum : ∑ i : Fin (N.minor D C).ground.card, lam i = (r : ℝ))
    (hy_eq : ∀ x ∈ (N.minor D C).ground, (y x : ℝ) = ∑ i : Fin (N.minor D C).ground.card, if x ∈ B i then lam i else 0) :
    let hy_min : ℕ := ((N.privateOrdinaryTraces D C u).image (fun S => ∑ x ∈ S, y x)).min' (hTne.image _)
    (∑ i : Fin (N.minor D C).ground.card, if N.IsGoodCoverAt D C u (B i) then 0 else lam i) ≤ ((r - hy_min : ℕ) : ℝ) ∧
    (∑ i : Fin (N.minor D C).ground.card, if N.IsGoodCoverAt D C u (B i) then lam i else 0) ≤ (hy_min : ℝ) ∧
    (∃ S ∈ N.privateOrdinaryTraces D C u, ∑ x ∈ S, y x = hy_min) := by
  classical
  dsimp only
  let M := N.minor D C
  let W := M.ground
  let m := W.card
  let q := M.minEdgeSize
  let s := M.tau
  let d := q * s - m
  have hMne := hMleh.1
  have hq2 := hMleh.2.1
  have hs2 := hMleh.2.2.1
  have hlt := hMleh.2.2.2.1
  have hAmin_card := hMleh.2.2.2.2.1
  have hBmin_card := hMleh.2.2.2.2.2.1
  have ⟨hd1, hd_le, hm_ge, hmat⟩ := lehman_core_bounds hMleh
  have ⟨hAdeg, hBdeg, hAtBu, hABt, hBinj_vec, hBt_inj⟩ := hmat A B hA hAinj hB hBinj hAB
  have hd1_d : 1 ≤ d := hd1
  have hd_le_d : d ≤ min q s - 1 := hd_le
  have hm_ge_d : (q - 1) * s + 1 ≤ m := hm_ge
  have hlt_d : m < q * s := hlt
  have hq2_q : 2 ≤ q := hq2
  have hs2_s : 2 ≤ s := hs2
  have hMq_q : r + 1 ≤ q := hMq
  have hW_eq : W = N.ground \ (D ∪ C) := by
    ext x; simp only [W, M, Clutter.minor, Clutter.delete, Clutter.contract,
      Finset.mem_sdiff, Finset.mem_union]; tauto
  have huD : u ∈ D := hu.1
  have huG : u ∈ N.ground := hD huD
  have hu_nW : u ∉ W := by rw [hW_eq]; simp [huD]
  have hu_nC : u ∉ C := Finset.disjoint_left.mp hDC huD
  have hBimg : M.minSizeCovers = Finset.univ.image B := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro S hS; rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩; exact hB i
    · rw [Finset.card_image_of_injective _ hBinj, Finset.card_fin, hBmin_card]
  have hBsurj : ∀ B₀ ∈ M.minSizeCovers, ∃ i : Fin m, B i = B₀ := by
    intro B₀ hB₀; rw [hBimg] at hB₀; rcases Finset.mem_image.mp hB₀ with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
  have hB_card : ∀ i : Fin m, (B i).card = s := fun i => (Finset.mem_filter.mp (hB i)).2
  have hA_card : ∀ i : Fin m, (A i).card = q := fun i => (Finset.mem_filter.mp (hA i)).2
  have hB_subW : ∀ i : Fin m, B i ⊆ W := fun i =>
    Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hB i)).1).1
  have hA_subW : ∀ i : Fin m, A i ⊆ W := fun i =>
    M.subset_ground (A i) (Finset.mem_filter.mp (hA i)).1
  have hB_cov : ∀ i : Fin m, M.IsCover (B i) := fun i =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp (hB i)).1).2.1
  have hm_pos : 0 < m := by
    rcases hMne with ⟨e, he⟩
    have hge : 2 ≤ e.card := le_trans hq2 (Clutter.minEdgeSize_le_card he)
    exact lt_of_lt_of_le (by omega) (Finset.card_le_card (M.subset_ground e he))
  set Nu := N.minor (D.erase u) C
  have hNu_ground : Nu.ground = insert u W := by
    ext x; simp only [Nu, Clutter.minor, Clutter.delete, Clutter.contract, Finset.mem_sdiff,
      Finset.mem_erase, Finset.mem_insert, hW_eq, Finset.mem_union]
    constructor
    · rintro ⟨⟨hxG, hnot⟩, hxC⟩
      by_cases hxu : x = u
      · exact Or.inl hxu
      · exact Or.inr ⟨hxG, fun h => h.elim (fun hxD => hnot ⟨hxu, hxD⟩) hxC⟩
    · rintro (rfl | ⟨hxG, hnot⟩)
      · exact ⟨⟨huG, fun h => h.1 rfl⟩, hu_nC⟩
      · exact ⟨⟨hxG, fun h => hnot (Or.inl h.2)⟩, fun h => hnot (Or.inr h)⟩
  have hNu_ri : Nu.IsRIdeal r := by
    refine hmm.2 (D.erase u) C (Finset.Subset.trans (Finset.erase_subset _ _) hD) hC
      (Disjoint.mono_left (Finset.erase_subset _ _) hDC) ?_
    have hne : (D.erase u).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem huD]; omega)
    exact hne.mono Finset.subset_union_left
  have hproj_u : ∀ g ∈ (N.delete (D.erase u)).edges,
      (Disjoint g D ∧ (∃ eM ∈ M.edges, eM ⊆ g \ C) ∧ g \ C ⊆ W) ∨
      (g ∈ N.privateEdges D u ∧ g \ C = insert u (g ∩ (N.ground \ (D ∪ C)))) := by
    intro g hg
    rcases Finset.mem_filter.mp hg with ⟨hgE, hgDer⟩
    by_cases hug : u ∈ g
    · right
      have hgD : g ∩ D = {u} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
        exact ⟨fun ⟨hxg, hxD⟩ => by
          by_contra hxu; exact Finset.disjoint_left.mp hgDer hxg (Finset.mem_erase.mpr ⟨hxu, hxD⟩),
          fun h => ⟨h ▸ hug, h ▸ huD⟩⟩
      refine ⟨Finset.mem_filter.mpr ⟨hgE, hgD⟩, ?_⟩
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hxg, hxC⟩
        by_cases hxu : x = u
        · exact Or.inl hxu
        · exact Or.inr ⟨hxg, N.subset_ground g hgE hxg, fun h =>
            h.elim (fun hxD => Finset.disjoint_left.mp hgDer hxg (Finset.mem_erase.mpr ⟨hxu, hxD⟩)) hxC⟩
      · rintro (rfl | ⟨hxg, _, hnot⟩)
        · exact ⟨hug, hu_nC⟩
        · exact ⟨hxg, fun h => hnot (Or.inr h)⟩
    · left
      have hgD : Disjoint g D := by
        rw [Finset.disjoint_left]; intro x hxg hxD
        exact Finset.disjoint_left.mp hgDer hxg (Finset.mem_erase.mpr ⟨fun h => hug (h ▸ hxg), hxD⟩)
      have hgdelD : g ∈ (N.delete D).edges := Finset.mem_filter.mpr ⟨hgE, hgD⟩
      rcases Clutter.exists_minimalize_subset (S := (N.delete D).edges.image (fun f => f \ C))
        (Finset.mem_image.mpr ⟨g, hgdelD, rfl⟩) with ⟨eM, heMM, heMsub⟩
      refine ⟨hgD, ⟨eM, heMM, heMsub⟩, fun x hx => ?_⟩
      rcases Finset.mem_sdiff.mp hx with ⟨hxg, hxC⟩
      rw [hW_eq]; exact Finset.mem_sdiff.mpr ⟨N.subset_ground g hgE hxg,
        by simp [Finset.disjoint_left.mp hgD hxg, hxC]⟩
  have hNu_ne : Nu.edges.Nonempty := by
    rcases hMne with ⟨eM, heM⟩
    rcases (Clutter.mem_minimalize.mp heM).1 |> Finset.mem_image.mp with ⟨g, hgdel, _⟩
    rcases Finset.mem_filter.mp hgdel with ⟨hgE, hgD⟩
    have hgDer : g ∈ (N.delete (D.erase u)).edges :=
      Finset.mem_filter.mpr ⟨hgE, Disjoint.mono_right (Finset.erase_subset _ _) hgD⟩
    rcases Clutter.exists_minimalize_subset (S := (N.delete (D.erase u)).edges.image (fun f => f \ C))
      (Finset.mem_image.mpr ⟨g, hgDer, rfl⟩) with ⟨e', he', _⟩
    exact ⟨e', he'⟩
  have hNu_nempty : ∅ ∉ Nu.edges := by
    intro h0
    rcases (Clutter.mem_minimalize.mp h0).1 |> Finset.mem_image.mp with ⟨g, hgdel, hgeq⟩
    rcases hproj_u g hgdel with ⟨_, ⟨eM, heMM, heMsub⟩, _⟩ | ⟨_, hgeq'⟩
    · rw [hgeq] at heMsub
      have hge := le_trans hq2 (Clutter.minEdgeSize_le_card heMM)
      have hcard0 := Finset.card_le_card heMsub; rw [Finset.card_empty] at hcard0; omega
    · rw [hgeq] at hgeq'; exact Finset.insert_ne_empty u _ hgeq'.symm
  set hy_min := ((N.privateOrdinaryTraces D C u).image (fun S => ∑ x ∈ S, y x)).min' (hTne.image _)
  have hex_min : ∃ S ∈ N.privateOrdinaryTraces D C u, ∑ x ∈ S, y x = hy_min := by
    have hmem := Finset.min'_mem ((N.privateOrdinaryTraces D C u).image (fun S => ∑ x ∈ S, y x))
      (hTne.image _)
    rcases Finset.mem_image.mp hmem with ⟨S, hS, hSeq⟩
    exact ⟨S, hS, hSeq⟩
  have hy_ge_min : ∀ S ∈ N.privateOrdinaryTraces D C u, hy_min ≤ ∑ x ∈ S, y x := fun S hS =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hS)
  -- Lower bound: for every S ∈ privateOrdinaryTraces, ∑_{good i} lam i ≤ y(S)
  have hgood_le_min : (∑ i : Fin m, if N.IsGoodCoverAt D C u (B i) then lam i else 0) ≤ (hy_min : ℝ) := by
    rcases hex_min with ⟨S, hS, hSeq⟩
    have hSsubW : S ⊆ W := by
      rcases Finset.mem_image.mp hS with ⟨g, _, rfl⟩; rw [hW_eq]; exact Finset.inter_subset_right
    have hyS : (∑ x ∈ S, (y x : ℝ)) = ∑ i : Fin m, lam i * ((B i ∩ S).card : ℝ) := by
      calc (∑ x ∈ S, (y x : ℝ))
          = ∑ x ∈ S, ∑ i : Fin m, if x ∈ B i then lam i else 0 :=
            Finset.sum_congr rfl fun x hx => hy_eq x (hSsubW hx)
        _ = ∑ i : Fin m, ∑ x ∈ S, if x ∈ B i then lam i else 0 := Finset.sum_comm
        _ = ∑ i : Fin m, lam i * ((B i ∩ S).card : ℝ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            congr 2; congr 1; ext x; simp [Finset.mem_inter, and_comm]
    have hcast : (∑ x ∈ S, (y x : ℝ)) = (hy_min : ℝ) := by rw [← Nat.cast_sum]; exact_mod_cast hSeq
    rw [← hcast, hyS]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hg : N.IsGoodCoverAt D C u (B i)
    · rw [if_pos hg]
      have h1 : (1 : ℝ) ≤ ((B i ∩ S).card : ℝ) := by exact_mod_cast Finset.one_le_card.mpr (hg S hS)
      nlinarith [hlam_nn i]
    · rw [if_neg hg]; exact mul_nonneg (hlam_nn i) (Nat.cast_nonneg _)
  -- Build r-cover yNu on Nu
  let yNu : α → ℕ := fun x => if x = u then r - hy_min else if x ∈ W then y x else 0
  have hyNu_rcov : Nu.IsRCover r yNu := by
    intro e he
    rcases (Clutter.mem_minimalize.mp he).1 |> Finset.mem_image.mp with ⟨g, hgdel, rfl⟩
    rcases hproj_u g hgdel with ⟨_, ⟨eM, heMM, heMsub⟩, hsubW⟩ | ⟨hgpriv, hgeq⟩
    · have hsum_ge : (r : ℝ) ≤ ∑ x ∈ g \ C, (yNu x : ℝ) := by
        have h1 : (∑ x ∈ eM, (y x : ℝ)) ≤ ∑ x ∈ g \ C, (yNu x : ℝ) := by
          have heq_eM : ∑ x ∈ eM, (y x : ℝ) = ∑ x ∈ eM, (yNu x : ℝ) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hxW : x ∈ W := hsubW (heMsub hx)
            have hxu : x ≠ u := fun h => hu_nW (h ▸ hxW)
            simp only [yNu, hxu, hxW, ↓reduceIte]
          rw [heq_eM]
          exact Finset.sum_le_sum_of_subset_of_nonneg heMsub (fun _ _ _ => Nat.cast_nonneg _)
        have h2 : ∑ x ∈ eM, (y x : ℝ) = ∑ i : Fin m, lam i * ((B i ∩ eM).card : ℝ) := by
          calc ∑ x ∈ eM, (y x : ℝ)
              = ∑ x ∈ eM, ∑ i : Fin m, if x ∈ B i then lam i else 0 :=
                Finset.sum_congr rfl fun x hx => hy_eq x (hsubW (heMsub hx))
            _ = ∑ i : Fin m, ∑ x ∈ eM, if x ∈ B i then lam i else 0 := Finset.sum_comm
            _ = ∑ i : Fin m, lam i * ((B i ∩ eM).card : ℝ) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
                congr 2; congr 1; ext x; simp [Finset.mem_inter, and_comm]
        have h3 : (r : ℝ) ≤ ∑ i : Fin m, lam i * ((B i ∩ eM).card : ℝ) := by
          calc (r : ℝ) = ∑ i : Fin m, lam i * 1 := by simp only [mul_one]; exact hlam_sum.symm
            _ ≤ ∑ i : Fin m, lam i * ((B i ∩ eM).card : ℝ) := by
                refine Finset.sum_le_sum fun i _ => ?_
                have h1' : (1 : ℝ) ≤ ((B i ∩ eM).card : ℝ) := by
                  exact_mod_cast Finset.one_le_card.mpr ((hB_cov i).2 eM heMM)
                nlinarith [hlam_nn i]
        linarith
      have hcast : ((r : ℕ) : ℝ) ≤ ((∑ x ∈ g \ C, yNu x : ℕ) : ℝ) := by
        rw [Nat.cast_sum]; exact hsum_ge
      exact_mod_cast hcast
    · rw [hgeq]
      set S := g ∩ (N.ground \ (D ∪ C))
      have hSmem : S ∈ N.privateOrdinaryTraces D C u := Finset.mem_image.mpr ⟨g, hgpriv, rfl⟩
      have hSsubW : S ⊆ W := by rw [hW_eq]; exact Finset.inter_subset_right
      have hu_nS : u ∉ S := fun h => hu_nW (hSsubW h)
      rw [Finset.sum_insert hu_nS]
      have hyu : yNu u = r - hy_min := by simp [yNu]
      have hsumS : ∑ x ∈ S, yNu x = ∑ x ∈ S, y x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxu : x ≠ u := fun h => hu_nW (h ▸ hSsubW hx)
        simp only [yNu, hxu, hSsubW hx, ↓reduceIte]
      have hge := hy_ge_min S hSmem
      omega
  -- Extract r-ideal packing (t, μ) of yNu on Nu
  rcases (hL22 Nu hNu_ne hNu_nempty r (by omega)).1.mp hNu_ri yNu hyNu_rcov with
    ⟨_, t, μ, hμ, hsum1, hdom⟩
  -- Every K ∈ t restricts to a cover K ∩ W of M!
  have hK_covM : ∀ K ∈ t, M.IsCover (K ∩ W) := by
    intro K hKt
    refine ⟨Finset.inter_subset_right, fun eM heM => ?_⟩
    rcases (Clutter.mem_minimalize.mp heM).1 |> Finset.mem_image.mp with ⟨g, hgdel, rfl⟩
    rcases Finset.mem_filter.mp hgdel with ⟨hgE, hgD⟩
    have hgDer : g ∈ (N.delete (D.erase u)).edges :=
      Finset.mem_filter.mpr ⟨hgE, Disjoint.mono_right (Finset.erase_subset _ _) hgD⟩
    rcases Clutter.exists_minimalize_subset (S := (N.delete (D.erase u)).edges.image (fun f => f \ C))
      (Finset.mem_image.mpr ⟨g, hgDer, rfl⟩) with ⟨e', he'Nu, he'sub⟩
    rcases (hμ K hKt).1.1.2 e' he'Nu with ⟨x, hx⟩
    rcases Finset.mem_inter.mp hx with ⟨hxK, hxe'⟩
    have hxeM : x ∈ g \ C := he'sub hxe'
    exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hxK, M.subset_ground _ heM hxeM⟩, hxeM⟩⟩
  -- Total ordinary capacity ∑_{x ∈ W} y x = r * s forces exact saturation on W and |K ∩ W| = s!
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hsum_yW : ∑ x ∈ W, (y x : ℝ) = (r : ℝ) * (s : ℝ) := by
    calc ∑ x ∈ W, (y x : ℝ)
        = ∑ x ∈ W, ∑ i : Fin m, if x ∈ B i then lam i else 0 := Finset.sum_congr rfl hy_eq
      _ = ∑ i : Fin m, ∑ x ∈ W, if x ∈ B i then lam i else 0 := Finset.sum_comm
      _ = ∑ i : Fin m, lam i * (s : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          have heq : W.filter (fun x => x ∈ B i) = B i := by
            ext x; simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun hx => ⟨hB_subW i hx, hx⟩⟩
          rw [heq, hB_card i]
      _ = (r : ℝ) * (s : ℝ) := by rw [← Finset.sum_mul, hlam_sum]
  have hswap : ∑ K ∈ t, μ K * ((K ∩ W).card : ℝ) =
      ∑ x ∈ W, ∑ K ∈ t, if x ∈ K then μ K else 0 := by
    calc ∑ K ∈ t, μ K * ((K ∩ W).card : ℝ)
        = ∑ K ∈ t, ∑ x ∈ W, if x ∈ K then μ K else 0 := by
          refine Finset.sum_congr rfl fun K _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          have hfilt : W.filter (fun x => x ∈ K) = K ∩ W := by ext x; simp [Finset.mem_inter, and_comm]
          rw [hfilt]
      _ = ∑ x ∈ W, ∑ K ∈ t, if x ∈ K then μ K else 0 := Finset.sum_comm
  have hdom_W : ∀ x ∈ W, (∑ K ∈ t, if x ∈ K then μ K else 0) ≤ (y x : ℝ) / (r : ℝ) := by
    intro x hxW
    have hxu : x ≠ u := fun h => hu_nW (h ▸ hxW)
    have hxNu : x ∈ Nu.ground := by rw [hNu_ground]; exact Finset.mem_insert_of_mem hxW
    have hd := hdom x hxNu
    simp only [hxNu, yNu, hxu, hxW, ↓reduceIte] at hd
    exact hd
  have hhi : ∑ x ∈ W, (∑ K ∈ t, if x ∈ K then μ K else 0) ≤ (s : ℝ) := by
    calc ∑ x ∈ W, (∑ K ∈ t, if x ∈ K then μ K else 0)
        ≤ ∑ x ∈ W, (y x : ℝ) / (r : ℝ) := Finset.sum_le_sum hdom_W
      _ = (∑ x ∈ W, (y x : ℝ)) / (r : ℝ) := (Finset.sum_div _ _ _).symm
      _ = (s : ℝ) := by rw [hsum_yW]; field_simp
  have hlo : (s : ℝ) ≤ ∑ K ∈ t, μ K * ((K ∩ W).card : ℝ) := by
    calc (s : ℝ) = ∑ K ∈ t, μ K * (s : ℝ) := by rw [← Finset.sum_mul, hsum1, one_mul]
      _ ≤ ∑ K ∈ t, μ K * ((K ∩ W).card : ℝ) := by
          refine Finset.sum_le_sum fun K hKt => ?_
          have hle : (s : ℝ) ≤ ((K ∩ W).card : ℝ) := by exact_mod_cast tau_le_card_of_isCover (hK_covM K hKt)
          nlinarith [(hμ K hKt).2]
  have hK_min : ∀ K ∈ t, ∃ i : Fin m, K ∩ W = B i := by
    intro K hKt
    have hdiff : ∑ K' ∈ t, (μ K' * ((K' ∩ W).card : ℝ) - μ K' * (s : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]; linarith
    have hnn : ∀ K' ∈ t, 0 ≤ μ K' * ((K' ∩ W).card : ℝ) - μ K' * (s : ℝ) := fun K' hK' => by
      have hle : (s : ℝ) ≤ ((K' ∩ W).card : ℝ) := by exact_mod_cast tau_le_card_of_isCover (hK_covM K' hK')
      nlinarith [(hμ K' hK').2]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff K hKt
    have hcard_r : ((K ∩ W).card : ℝ) = (s : ℝ) := mul_left_cancel₀ (ne_of_gt (hμ K hKt).2) (by linarith)
    have hcard_n : (K ∩ W).card = s := by exact_mod_cast hcard_r
    have hmincov : M.IsMinCover (K ∩ W) := by
      refine ⟨hK_covM K hKt, fun B' _ hB' hsub => ?_⟩
      have hge : s ≤ B'.card := tau_le_card_of_isCover hB'
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    have hmem : K ∩ W ∈ M.minSizeCovers :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hmincov⟩, hcard_n⟩
    rcases hBsurj (K ∩ W) hmem with ⟨i, hi⟩
    exact ⟨i, hi.symm⟩
  have hsat_W : ∀ x ∈ W, (∑ K ∈ t, if x ∈ K then μ K else 0) = (y x : ℝ) / (r : ℝ) := by
    intro x hxW
    have hdiff : ∑ x' ∈ W, ((y x' : ℝ) / (r : ℝ) - ∑ K ∈ t, if x' ∈ K then μ K else 0) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum_yW]
      have : (r : ℝ) * (s : ℝ) / (r : ℝ) = (s : ℝ) := by field_simp
      linarith
    have hnn : ∀ x' ∈ W, 0 ≤ (y x' : ℝ) / (r : ℝ) - ∑ K ∈ t, if x' ∈ K then μ K else 0 :=
      fun x' hx' => by linarith [hdom_W x' hx']
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff x hxW
    linarith
  -- Define w_cov i := r * ∑_{K ∈ t, K ∩ W = B i} μ K, show Bᵀ w_cov = y = Bᵀ lam, hence w_cov = lam!
  let w_cov : Fin m → ℝ := fun i => (r : ℝ) * ∑ K ∈ t, if K ∩ W = B i then μ K else 0
  have hw_eq_lam : ∀ i : Fin m, w_cov i = lam i := by
    refine hBt_inj w_cov lam fun x hxW => ?_
    rw [← hy_eq x hxW]
    have h1 : (∑ i : Fin m, if x ∈ B i then w_cov i else 0) =
        (r : ℝ) * ∑ K ∈ t, if x ∈ K then μ K else 0 := by
      have hstep : ∀ i : Fin m, (if x ∈ B i then w_cov i else 0) =
          (r : ℝ) * ∑ K ∈ t, if x ∈ B i ∧ K ∩ W = B i then μ K else 0 := by
        intro i; simp only [w_cov]; by_cases hxBi : x ∈ B i <;> simp [hxBi]
      simp_rw [hstep, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun K hKt => ?_
      rcases hK_min K hKt with ⟨i₀, hi₀⟩
      have huniq : ∀ i : Fin m, (if x ∈ B i ∧ K ∩ W = B i then μ K else 0) =
          if i = i₀ then (if x ∈ K then μ K else 0) else 0 := by
        intro i
        by_cases hii : i = i₀
        · rw [hii, if_pos rfl, hi₀]
          have hiff : x ∈ B i₀ ↔ x ∈ K := by
            rw [← hi₀]; exact ⟨fun h => (Finset.mem_inter.mp h).1, fun h => Finset.mem_inter.mpr ⟨h, hxW⟩⟩
          by_cases hxK : x ∈ K <;> simp [hxK, hiff]
        · rw [if_neg hii, if_neg (fun h => hii (hBinj (hi₀.symm.trans h.2)).symm)]
      simp only [huniq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [h1, hsat_W x hxW]; field_simp
  -- Every bad B i forces u ∈ K for every K ∈ t with K ∩ W = B i!
  have hbad_u : ∀ i : Fin m, ¬ N.IsGoodCoverAt D C u (B i) →
      ∀ K ∈ t, K ∩ W = B i → u ∈ K := by
    intro i hbad K hKt hKW
    simp only [Clutter.IsGoodCoverAt] at hbad; push Not at hbad
    rcases hbad with ⟨S, hS, hdisj⟩
    rcases Finset.mem_image.mp hS with ⟨g, hgpriv, rfl⟩
    have hgdel : g ∈ (N.delete (D.erase u)).edges := by
      rcases Finset.mem_filter.mp hgpriv with ⟨hgE, hgD⟩
      refine Finset.mem_filter.mpr ⟨hgE, ?_⟩
      rw [Finset.disjoint_left]; intro x hxg hxer
      have : x ∈ g ∩ D := Finset.mem_inter.mpr ⟨hxg, Finset.mem_of_mem_erase hxer⟩
      rw [hgD] at this; exact (Finset.mem_erase.mp hxer).1 (Finset.mem_singleton.mp this)
    have hgeq : g \ C = insert u (g ∩ (N.ground \ (D ∪ C))) := by
      rcases hproj_u g hgdel with ⟨hgD, _, _⟩ | ⟨_, heq⟩
      · exfalso
        have hu_g := (Finset.mem_inter.mp ((Finset.mem_filter.mp hgpriv).2.symm ▸ Finset.mem_singleton_self u)).1
        exact Finset.disjoint_left.mp hgD hu_g huD
      · exact heq
    rcases Clutter.exists_minimalize_subset (S := (N.delete (D.erase u)).edges.image (fun f => f \ C))
      (Finset.mem_image.mpr ⟨g, hgdel, hgeq⟩) with ⟨e', he'Nu, he'sub⟩
    rcases (hμ K hKt).1.1.2 e' he'Nu with ⟨x, hx⟩
    rcases Finset.mem_inter.mp hx with ⟨hxK, hxe'⟩
    rcases Finset.mem_insert.mp (he'sub hxe') with rfl | hxS
    · exact hxK
    · exfalso
      have hxW : x ∈ W := hW_eq ▸ (Finset.mem_inter.mp hxS).2
      have hxBi : x ∈ B i := hKW ▸ Finset.mem_inter.mpr ⟨hxK, hxW⟩
      exact Finset.not_nonempty_iff_eq_empty.mpr hdisj ⟨x, Finset.mem_inter.mpr ⟨hxBi, hxS⟩⟩
  -- Sum bad weights ≤ r * ∑_{u ∈ K} μ K ≤ yNu u = r - hy_min!
  have hbad_le : (∑ i : Fin m, if N.IsGoodCoverAt D C u (B i) then 0 else lam i) ≤ ((r - hy_min : ℕ) : ℝ) := by
    have h1 : (∑ i : Fin m, if N.IsGoodCoverAt D C u (B i) then 0 else lam i) =
        (r : ℝ) * ∑ K ∈ t, ∑ i : Fin m,
          if ¬ N.IsGoodCoverAt D C u (B i) ∧ K ∩ W = B i then μ K else 0 := by
      calc (∑ i : Fin m, if N.IsGoodCoverAt D C u (B i) then 0 else lam i)
          = ∑ i : Fin m, if ¬ N.IsGoodCoverAt D C u (B i) then w_cov i else 0 := by
            refine Finset.sum_congr rfl fun i _ => by
              rw [hw_eq_lam i]; by_cases hg : N.IsGoodCoverAt D C u (B i) <;> simp [hg]
        _ = ∑ i : Fin m, (r : ℝ) * ∑ K ∈ t, if ¬ N.IsGoodCoverAt D C u (B i) ∧ K ∩ W = B i then μ K else 0 := by
            refine Finset.sum_congr rfl fun i _ => by
              simp only [w_cov]; by_cases hg : N.IsGoodCoverAt D C u (B i) <;> simp [hg]
        _ = (r : ℝ) * ∑ i : Fin m, ∑ K ∈ t, if ¬ N.IsGoodCoverAt D C u (B i) ∧ K ∩ W = B i then μ K else 0 :=
            (Finset.mul_sum _ _ _).symm
        _ = (r : ℝ) * ∑ K ∈ t, ∑ i : Fin m, if ¬ N.IsGoodCoverAt D C u (B i) ∧ K ∩ W = B i then μ K else 0 := by
            rw [Finset.sum_comm]
    have h2 : (∑ K ∈ t, ∑ i : Fin m, if ¬ N.IsGoodCoverAt D C u (B i) ∧ K ∩ W = B i then μ K else 0) ≤
        ∑ K ∈ t, if u ∈ K then μ K else 0 := by
      refine Finset.sum_le_sum fun K hKt => ?_
      rcases hK_min K hKt with ⟨i₀, hi₀⟩
      have huniq : ∀ i : Fin m, (if ¬ N.IsGoodCoverAt D C u (B i) ∧ K ∩ W = B i then μ K else 0) =
          if i = i₀ then (if ¬ N.IsGoodCoverAt D C u (B i₀) then μ K else 0) else 0 := by
        intro i
        by_cases hii : i = i₀
        · subst hii; simp [hi₀]
        · rw [if_neg hii, if_neg (fun h => hii (hBinj (hi₀.symm.trans h.2)).symm)]
      simp only [huniq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hbad : ¬ N.IsGoodCoverAt D C u (B i₀)
      · rw [if_pos hbad, if_pos (hbad_u i₀ hbad K hKt hi₀)]
      · rw [if_neg hbad]; split_ifs; exact le_of_lt (hμ K hKt).2; exact le_refl 0
    have hdom_u : (∑ K ∈ t, if u ∈ K then μ K else 0) ≤ ((r - hy_min : ℕ) : ℝ) / (r : ℝ) := by
      have huNu : u ∈ Nu.ground := by rw [hNu_ground]; exact Finset.mem_insert_self _ _
      have hd := hdom u huNu
      simpa [huNu, yNu] using hd
    have hmul : (r : ℝ) * (∑ K ∈ t, if u ∈ K then μ K else 0) ≤ ((r - hy_min : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_left hdom_u (le_of_lt hrpos)
      have hsimp : (r : ℝ) * (((r - hy_min : ℕ) : ℝ) / (r : ℝ)) = ((r - hy_min : ℕ) : ℝ) := by field_simp
      linarith
    have hmul2 : (r : ℝ) * (∑ K ∈ t, ∑ i : Fin m,
        if ¬ N.IsGoodCoverAt D C u (B i) ∧ K ∩ W = B i then μ K else 0) ≤
        (r : ℝ) * (∑ K ∈ t, if u ∈ K then μ K else 0) :=
      mul_le_mul_of_nonneg_left h2 (le_of_lt hrpos)
    linarith
  exact ⟨hbad_le, hgood_le_min, hex_min⟩

set_option maxHeartbeats 800000 in
private lemma nonsharp_part2_rep_label (hL22 : Lemma22Poly α)
    {r : ℕ} (hr : 3 ≤ r) {N : Clutter α}
    (hmm : N.IsMinorMinimalNonRIdeal r) (hmin : N.minEdgeSize = r)
    {D C : Finset α} (hD : D ⊆ N.ground) (hC : C ⊆ N.ground) (hDC : Disjoint D C)
    (hD2 : 2 ≤ D.card)
    (hMleh : (N.minor D C).HasLehmanCore)
    (hMq : r + 1 ≤ (N.minor D C).minEdgeSize)
    {u : α} (hu : N.IsActiveRoot D u)
    (hTne : (N.privateOrdinaryTraces D C u).Nonempty)
    (L : List (Finset α))
    (hL_mem : ∀ B₀ ∈ L, B₀ ∈ (N.minor D C).minSizeCovers)
    (hL_len : L.length ≤ r)
    (hL_bad : ∃ B₀ ∈ L, ¬ N.IsGoodCoverAt D C u B₀) :
    ∃ S ∈ N.privateOrdinaryTraces D C u,
      (∀ B₀ ∈ L, ¬ N.IsGoodCoverAt D C u B₀ → Disjoint B₀ S) ∧
      (∀ B₀ ∈ L, N.IsGoodCoverAt D C u B₀ → (B₀ ∩ S).card = 1) := by
  classical
  rcases hL_bad with ⟨B_bad, hBbad_mem, hBbad_not⟩
  set M := N.minor D C
  set W := M.ground
  set m := W.card
  set q := M.minEdgeSize
  set s := M.tau
  set d := q * s - m
  obtain ⟨hMne, hq2, hs2, hlt, hAmin_card, hBmin_card, A, B, hA, hAinj, hB, hBinj, hAB⟩ := id hMleh
  have hBimg : M.minSizeCovers = Finset.univ.image B := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro S hS; rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩; exact hB i
    · rw [Finset.card_image_of_injective _ hBinj, Finset.card_fin, hBmin_card]
  have hBsurj : ∀ B₀ ∈ M.minSizeCovers, ∃ i : Fin m, B i = B₀ := by
    intro B₀ hB₀; rw [hBimg] at hB₀; rcases Finset.mem_image.mp hB₀ with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
  have hpack_lam := nonsharp_pack_lam hL22 hr hmm hmin hD hC hDC hD2 hMleh hMq hu hTne A B hA hAinj hB hBinj hAB
  -- Extend L to length r by appending (r - L.length) copies of B_bad
  let L' : List (Finset α) := L ++ List.replicate (r - L.length) B_bad
  have hL'_len : L'.length = r := by simp [L']; omega
  have hL'_mem : ∀ B₀ ∈ L', B₀ ∈ M.minSizeCovers := fun B₀ hB₀ => by
    rcases List.mem_append.mp hB₀ with h | h
    · exact hL_mem B₀ h
    · rw [List.mem_replicate.mp h |>.2]; exact hL_mem B_bad hBbad_mem
  let lam : Fin m → ℝ := fun i => (L'.count (B i) : ℝ)
  let y : α → ℕ := fun x => ∑ i : Fin m, if x ∈ B i then L'.count (B i) else 0
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i => Nat.cast_nonneg _
  have hlam_sum_nat : ∑ i : Fin m, L'.count (B i) = r := by
    have h1 : ∀ l : List (Finset α), (∀ B₀ ∈ l, B₀ ∈ M.minSizeCovers) →
        ∑ i : Fin m, l.count (B i) = l.length := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons hd tl ih =>
        intro hmem
        rcases hBsurj hd (hmem hd List.mem_cons_self) with ⟨i₀, hi₀⟩
        have hstep : ∀ i : Fin m, (hd :: tl).count (B i) =
            (if i = i₀ then 1 else 0) + tl.count (B i) := by
          intro i
          rw [List.count_cons, ← hi₀]
          by_cases hii : i = i₀
          · subst hii; simp [Nat.add_comm]
          · have hne : B i ≠ B i₀ := fun h => hii (hBinj h)
            simp [hii, beq_false_of_ne hne.symm]
        simp only [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [ih (fun B₀ hB₀ => hmem B₀ (List.mem_cons_of_mem hd hB₀))]
        simp [Nat.add_comm]
    rw [h1 L' hL'_mem, hL'_len]
  have hlam_sum : ∑ i : Fin m, lam i = (r : ℝ) := by
    simp only [lam]; exact_mod_cast hlam_sum_nat
  have hy_eq : ∀ x ∈ W, (y x : ℝ) = ∑ i : Fin m, if x ∈ B i then lam i else 0 := by
    intro x _; simp only [y, lam, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  rcases hpack_lam lam y hlam_nn hlam_sum hy_eq with ⟨hbad_le, hgood_le_min, ⟨S, hS, hSeq⟩⟩
  set hy_min := ((N.privateOrdinaryTraces D C u).image (fun S => ∑ x ∈ S, y x)).min' (hTne.image _)
  set g_cnt : ℕ := ∑ i : Fin m, if N.IsGoodCoverAt D C u (B i) then L'.count (B i) else 0
  set b_cnt : ℕ := ∑ i : Fin m, if N.IsGoodCoverAt D C u (B i) then 0 else L'.count (B i)
  have hgb_sum : g_cnt + b_cnt = r := by
    rw [← hlam_sum_nat, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> omega
  rcases hBsurj B_bad (hL_mem B_bad hBbad_mem) with ⟨i_bad, hibad⟩
  have hb_ge1 : 1 ≤ b_cnt := by
    have hcnt_pos : 1 ≤ L'.count (B i_bad) := by
      rw [hibad]; exact List.count_pos_iff.mpr (List.mem_append_left _ hBbad_mem)
    have hterm : (if N.IsGoodCoverAt D C u (B i_bad) then 0 else L'.count (B i_bad)) =
        L'.count (B i_bad) := if_neg (hibad.symm ▸ hBbad_not)
    calc 1 ≤ L'.count (B i_bad) := hcnt_pos
      _ = (if N.IsGoodCoverAt D C u (B i_bad) then 0 else L'.count (B i_bad)) := hterm.symm
      _ ≤ b_cnt := Finset.single_le_sum
          (f := fun i => if N.IsGoodCoverAt D C u (B i) then 0 else L'.count (B i))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i_bad)
  have hb_le_nat : b_cnt ≤ r - hy_min := by
    have hcast : (b_cnt : ℝ) ≤ ((r - hy_min : ℕ) : ℝ) := by
      have hb_eq : (b_cnt : ℝ) = ∑ i : Fin m, if N.IsGoodCoverAt D C u (B i) then 0 else lam i := by
        simp only [b_cnt, lam, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      rw [hb_eq]; exact hbad_le
    exact_mod_cast hcast
  have hg_le_nat : g_cnt ≤ hy_min := by
    have hcast : (g_cnt : ℝ) ≤ (hy_min : ℝ) := by
      have hg_eq : (g_cnt : ℝ) = ∑ i : Fin m, if N.IsGoodCoverAt D C u (B i) then lam i else 0 := by
        simp only [g_cnt, lam, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      rw [hg_eq]; exact hgood_le_min
    exact_mod_cast hcast
  -- Since 1 ≤ b_cnt ≤ r - hy_min, hy_min < r, so hy_min ≤ r - b_cnt = g_cnt, hence hy_min = g_cnt!
  have hmin_eq_g : hy_min = g_cnt := by omega
  have hS_sum_eq : ∑ i : Fin m, L'.count (B i) * (B i ∩ S).card = g_cnt := by
    have hswap_nat : ∑ x ∈ S, y x = ∑ i : Fin m, L'.count (B i) * (B i ∩ S).card := by
      simp only [y]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      congr 2; ext x; simp [Finset.mem_inter, and_comm]
    rw [← hswap_nat, hSeq, hmin_eq_g]
  -- Each term L'.count (B i) * |B i ∩ S| ≥ (if good then L'.count (B i) else 0), with equal sum!
  have hterm_eq : ∀ i : Fin m, L'.count (B i) * (B i ∩ S).card =
      if N.IsGoodCoverAt D C u (B i) then L'.count (B i) else 0 := by
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        (if N.IsGoodCoverAt D C u (B i) then L'.count (B i) else 0) ≤
          L'.count (B i) * (B i ∩ S).card := by
      intro i _
      by_cases hg : N.IsGoodCoverAt D C u (B i)
      · rw [if_pos hg]
        have h1 : 1 ≤ (B i ∩ S).card := Finset.one_le_card.mpr (hg S hS)
        calc L'.count (B i) = L'.count (B i) * 1 := (mul_one _).symm
          _ ≤ L'.count (B i) * (B i ∩ S).card := Nat.mul_le_mul_left _ h1
      · rw [if_neg hg]; exact Nat.zero_le _
    intro i
    by_contra hne
    have hlt_i : (if N.IsGoodCoverAt D C u (B i) then L'.count (B i) else 0) <
        L'.count (B i) * (B i ∩ S).card := lt_of_le_of_ne (hle i (Finset.mem_univ i)) (Ne.symm hne)
    have hsum_lt := Finset.sum_lt_sum hle ⟨i, Finset.mem_univ i, hlt_i⟩
    omega
  refine ⟨S, hS, ?_, ?_⟩
  · intro B₀ hB₀L hbad
    rcases hBsurj B₀ (hL_mem B₀ hB₀L) with ⟨i, rfl⟩
    have hcnt : 0 < L'.count (B i) := List.count_pos_iff.mpr (List.mem_append_left _ hB₀L)
    have h := hterm_eq i; rw [if_neg hbad] at h
    have h0 : (B i ∩ S).card = 0 := by
      rcases Nat.mul_eq_zero.mp h with hc0 | hcard0
      · omega
      · exact hcard0
    exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
  · intro B₀ hB₀L hgood
    rcases hBsurj B₀ (hL_mem B₀ hB₀L) with ⟨i, rfl⟩
    have hcnt : 0 < L'.count (B i) := List.count_pos_iff.mpr (List.mem_append_left _ hB₀L)
    have h := hterm_eq i; rw [if_pos hgood] at h
    have hmul : L'.count (B i) * (B i ∩ S).card = L'.count (B i) * 1 := by simpa using h
    exact Nat.eq_of_mul_eq_mul_left hcnt hmul

set_option maxHeartbeats 800000 in
private lemma nonsharp_part1_htest (hL22 : Lemma22Poly α)
    {r : ℕ} (hr : 3 ≤ r) {N : Clutter α}
    (hmm : N.IsMinorMinimalNonRIdeal r) (hmin : N.minEdgeSize = r)
    {D C : Finset α} (hD : D ⊆ N.ground) (hC : C ⊆ N.ground) (hDC : Disjoint D C)
    (hD2 : 2 ≤ D.card)
    (hMleh : (N.minor D C).HasLehmanCore)
    (hMq : r + 1 ≤ (N.minor D C).minEdgeSize)
    {u : α} (hu : N.IsActiveRoot D u)
    {P : Finset α} (hPmem : P ∈ N.privateOrdinaryTraces D C u)
    (hPmin : P.card = N.minPrivateTraceSize D C u) (hPh : P.card ≤ r - 1)
    (A B : Fin (N.minor D C).ground.card → Finset α)
    (hA : ∀ i, A i ∈ (N.minor D C).minEdges) (hAinj : Function.Injective A)
    (hB : ∀ j, B j ∈ (N.minor D C).minSizeCovers) (hBinj : Function.Injective B)
    (hAB : ∀ i j, (A i ∩ B j).card = 1 + if i = j then (N.minor D C).minEdgeSize * (N.minor D C).tau - (N.minor D C).ground.card else 0) :
    let M := N.minor D C
    let W := M.ground
    let m := W.card
    let d := M.minEdgeSize * M.tau - m
    let excess : Finset α → ℕ := fun B => (B ∩ P).card - if N.IsGoodCoverAt D C u B then 1 else 0
    (∀ z ∈ W, ∀ x ∈ W,
      (Finset.univ.filter (fun k : Fin m => z ∈ A k ∧ x ∈ B k)).card =
        1 + if z = x then d else 0) ∧
    (∀ (v : α → ℝ), (∀ x, x ∉ W → v x = 0) →
      (∀ i : Fin m, ∑ z ∈ A i, v z = 0) → ∀ x ∈ W, v x = 0) ∧
    (∀ (lam : Fin m → ℝ) (H' : Finset α),
      H' ⊆ W →
      (∀ i, 0 ≤ lam i) →
      (∑ i : Fin m, lam i = (r : ℝ)) →
      (∀ x ∈ W, (∑ i : Fin m, if x ∈ B i then lam i else 0) = if x ∈ H' then 0 else 1) →
      (∑ i : Fin m, lam i * (excess (B i) : ℝ)) ≤ ((H' \ P).card : ℝ)) := by
  classical
  dsimp only
  let M := N.minor D C
  let W := M.ground
  let m := W.card
  let q := M.minEdgeSize
  let s := M.tau
  let d := q * s - m
  have hMne := hMleh.1
  have hq2 := hMleh.2.1
  have hs2 := hMleh.2.2.1
  have hlt := hMleh.2.2.2.1
  have hAmin_card := hMleh.2.2.2.2.1
  have hBmin_card := hMleh.2.2.2.2.2.1
  have ⟨hd1, hd_le, hm_ge, hmat⟩ := lehman_core_bounds hMleh
  have ⟨hAdeg, hBdeg, hAtBu, hABt, hBinj_vec, hBt_inj⟩ := hmat A B hA hAinj hB hBinj hAB
  have hd1_d : 1 ≤ d := hd1
  have hd_le_d : d ≤ min q s - 1 := hd_le
  have hm_ge_d : (q - 1) * s + 1 ≤ m := hm_ge
  have hlt_d : m < q * s := hlt
  have hq2_q : 2 ≤ q := hq2
  have hs2_s : 2 ≤ s := hs2
  have hMq_q : r + 1 ≤ q := hMq
  have hW_eq : W = N.ground \ (D ∪ C) := by
    ext x; simp only [W, M, Clutter.minor, Clutter.delete, Clutter.contract,
      Finset.mem_sdiff, Finset.mem_union]; tauto
  have huD : u ∈ D := hu.1
  have huG : u ∈ N.ground := hD huD
  have hu_nW : u ∉ W := by rw [hW_eq]; simp [huD]
  have hu_nC : u ∉ C := Finset.disjoint_left.mp hDC huD
  have hBimg : M.minSizeCovers = Finset.univ.image B := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro S hS; rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩; exact hB i
    · rw [Finset.card_image_of_injective _ hBinj, Finset.card_fin, hBmin_card]
  have hBsurj : ∀ B₀ ∈ M.minSizeCovers, ∃ i : Fin m, B i = B₀ := by
    intro B₀ hB₀; rw [hBimg] at hB₀; rcases Finset.mem_image.mp hB₀ with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
  have hB_card : ∀ i : Fin m, (B i).card = s := fun i => (Finset.mem_filter.mp (hB i)).2
  have hA_card : ∀ i : Fin m, (A i).card = q := fun i => (Finset.mem_filter.mp (hA i)).2
  have hB_subW : ∀ i : Fin m, B i ⊆ W := fun i =>
    Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hB i)).1).1
  have hA_subW : ∀ i : Fin m, A i ⊆ W := fun i =>
    M.subset_ground (A i) (Finset.mem_filter.mp (hA i)).1
  have hB_cov : ∀ i : Fin m, M.IsCover (B i) := fun i =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp (hB i)).1).2.1
  have hm_pos : 0 < m := by
    rcases hMne with ⟨e, he⟩
    have hge : 2 ≤ e.card := le_trans hq2 (Clutter.minEdgeSize_le_card he)
    exact lt_of_lt_of_le (by omega) (Finset.card_le_card (M.subset_ground e he))
  set h := P.card
  set excess : Finset α → ℕ := fun B => (B ∩ P).card - if N.IsGoodCoverAt D C u B then 1 else 0
  set totalExcess : ℕ := ∑ B ∈ M.minSizeCovers, excess B
  have hTne : (N.privateOrdinaryTraces D C u).Nonempty := ⟨P, hPmem⟩
  have hPsubW : P ⊆ W := by
    rcases Finset.mem_image.mp hPmem with ⟨g, _, rfl⟩; rw [hW_eq]; exact Finset.inter_subset_right
  have h_le_card : ∀ S ∈ N.privateOrdinaryTraces D C u, h ≤ S.card := by
    intro S hS
    rw [show h = N.minPrivateTraceSize D C u from hPmin]
    simp only [Clutter.minPrivateTraceSize, hTne, ↓reduceDIte]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem Finset.card hS)
  have htot_eq : totalExcess = ∑ i : Fin m, excess (B i) := by
    simp only [totalExcess, hBimg]
    rw [Finset.sum_image (fun i _ j _ heq => hBinj heq)]
  have hgood_le : ∀ B₀ ∈ M.minSizeCovers, (if N.IsGoodCoverAt D C u B₀ then 1 else 0) ≤ (B₀ ∩ P).card := by
    intro B₀ _
    by_cases hg : N.IsGoodCoverAt D C u B₀
    · rw [if_pos hg]; exact Finset.one_le_card.mpr (hg P hPmem)
    · rw [if_neg hg]; exact Nat.zero_le _
  have hh_le_m : h ≤ m := Finset.card_le_card hPsubW
  have hpack_lam := nonsharp_pack_lam hL22 hr hmm hmin hD hC hDC hD2 hMleh hMq hu hTne A B hA hAinj hB hBinj hAB
  -- First derive the exact identity: for any x, z ∈ W, #{k | z ∈ A k ∧ x ∈ B k} = 1 + (if z = x then d else 0)
  have hAtB_entry : ∀ z ∈ W, ∀ x ∈ W,
      (Finset.univ.filter (fun k : Fin m => z ∈ A k ∧ x ∈ B k)).card =
        1 + if z = x then d else 0 := by
    intro z hzW x hxW
    have h1 := hAtBu (fun y => if y = x then (1 : ℝ) else 0)
      (fun y hy => ite_eq_right_iff.mpr (fun h => False.elim (hy (h ▸ hxW)))) z hzW
    have hlhs : (∑ k : Fin m, if z ∈ A k then (∑ y ∈ B k, if y = x then (1 : ℝ) else 0) else 0) =
        ((Finset.univ.filter (fun k : Fin m => z ∈ A k ∧ x ∈ B k)).card : ℝ) := by
      have hterm : ∀ k : Fin m, (if z ∈ A k then (∑ y ∈ B k, if y = x then (1 : ℝ) else 0) else 0) =
          if z ∈ A k ∧ x ∈ B k then (1 : ℝ) else 0 := by
        intro k
        rw [Finset.sum_ite_eq']
        by_cases h1 : z ∈ A k <;> by_cases h2 : x ∈ B k <;> simp [h1, h2]
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hrhs : (∑ y ∈ W, if y = x then (1 : ℝ) else 0) + (d : ℝ) * (if z = x then (1 : ℝ) else 0) =
        ((1 + if z = x then d else 0 : ℕ) : ℝ) := by
      rw [Finset.sum_ite_eq', if_pos hxW]
      by_cases hzx : z = x <;> simp [hzx]
    rw [hlhs, hrhs] at h1
    exact_mod_cast h1
  -- Injectivity of A on vertex vectors: if ∀ i, ∑_{z ∈ A i} v z = 0, then ∀ x ∈ W, v x = 0!
  have hA_inj_vec : ∀ (v : α → ℝ), (∀ x, x ∉ W → v x = 0) →
      (∀ i : Fin m, ∑ z ∈ A i, v z = 0) → ∀ x ∈ W, v x = 0 := by
    intro v hv_out hAv0
    have hBAv : ∀ x ∈ W, (∑ z ∈ W, v z) + (d : ℝ) * v x = 0 := by
      intro x hxW
      have hsum0 : (∑ i : Fin m, if x ∈ B i then ∑ z ∈ A i, v z else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hAv0 i]; split_ifs <;> rfl
      have hswap : (∑ i : Fin m, if x ∈ B i then ∑ z ∈ A i, v z else 0) =
          ∑ z ∈ W, v z * ((Finset.univ.filter (fun i : Fin m => z ∈ A i ∧ x ∈ B i)).card : ℝ) := by
        calc (∑ i : Fin m, if x ∈ B i then ∑ z ∈ A i, v z else 0)
            = ∑ i : Fin m, ∑ z ∈ W, if z ∈ A i ∧ x ∈ B i then v z else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hxB : x ∈ B i
              · rw [if_pos hxB, ← Finset.sum_filter]
                refine Finset.sum_congr ?_ (fun _ _ => rfl)
                ext z; simp only [Finset.mem_filter, hxB, and_true]
                exact ⟨fun h => ⟨hA_subW i h, h⟩, fun h => h.2⟩
              · rw [if_neg hxB]; symm
                exact Finset.sum_eq_zero fun z _ => if_neg (fun h => hxB h.2)
          _ = ∑ z ∈ W, ∑ i : Fin m, if z ∈ A i ∧ x ∈ B i then v z else 0 := Finset.sum_comm
          _ = ∑ z ∈ W, v z * ((Finset.univ.filter (fun i : Fin m => z ∈ A i ∧ x ∈ B i)).card : ℝ) := by
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hswap] at hsum0
      have hsimp : (∑ z ∈ W, v z * ((Finset.univ.filter (fun i : Fin m => z ∈ A i ∧ x ∈ B i)).card : ℝ)) =
          (∑ z ∈ W, v z) + (d : ℝ) * v x := by
        have h1 : ∀ z ∈ W, v z * ((Finset.univ.filter (fun i : Fin m => z ∈ A i ∧ x ∈ B i)).card : ℝ) =
            v z + if z = x then (d : ℝ) * v z else 0 := by
          intro z hzW
          rw [hAtB_entry z hzW x hxW]
          by_cases hzx : z = x <;> simp [hzx] <;> ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hxW]
      linarith
    have hsum_v : ∑ z ∈ W, v z = 0 := by
      have htot := Finset.sum_eq_zero hBAv
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at htot
      have hmd_pos : (0 : ℝ) < (m : ℝ) + (d : ℝ) := by
        have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
        have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        linarith
      have hfac : ((m : ℝ) + (d : ℝ)) * (∑ z ∈ W, v z) = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_left (ne_of_gt hmd_pos)
    intro x hxW
    have h := hBAv x hxW
    rw [hsum_v, zero_add] at h
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    exact (mul_eq_zero.mp h).resolve_left (ne_of_gt hd_pos)
  -- For any 0-1 test vector y = 1_{W \ H'} = Bᵀ lam (∑ lam = r), get ∑ lam_i e_i ≤ |H' \ P|!
  have htest_ineq : ∀ (lam : Fin m → ℝ) (H' : Finset α),
      H' ⊆ W →
      (∀ i, 0 ≤ lam i) →
      (∑ i : Fin m, lam i = (r : ℝ)) →
      (∀ x ∈ W, (∑ i : Fin m, if x ∈ B i then lam i else 0) = if x ∈ H' then 0 else 1) →
      (∑ i : Fin m, lam i * (excess (B i) : ℝ)) ≤ ((H' \ P).card : ℝ) := by
    intro lam H' hH'sub hlam_nn hlam_sum hBt_eq
    let y : α → ℕ := fun x => if x ∈ H' then 0 else 1
    have hy_eq : ∀ x ∈ W, (y x : ℝ) = ∑ i : Fin m, if x ∈ B i then lam i else 0 := by
      intro x hxW; rw [hBt_eq x hxW]; by_cases hxH : x ∈ H' <;> simp [y, hxH]
    rcases hpack_lam lam y hlam_nn hlam_sum hy_eq with ⟨hbad_le, hgood_le_min, ⟨S₀, hS₀, hS₀eq⟩⟩
    set hy_min := ((N.privateOrdinaryTraces D C u).image (fun S => ∑ x ∈ S, y x)).min' (hTne.image _)
    -- Check hy_min ≤ y(P) ≤ h ≤ r - 1 < r!
    have hyP_eq : ∑ x ∈ P, y x = P.card - (H' ∩ P).card := by
      have h1 : ∑ x ∈ P, y x = (P \ H').card := by
        have hf : ∀ x, y x = if x ∉ H' then 1 else 0 := fun x => by by_cases hx : x ∈ H' <;> simp [y, hx]
        simp_rw [hf, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1; ext x; simp [Finset.mem_sdiff]
      have h2 := Finset.card_sdiff_add_card_inter P H'
      rw [Finset.inter_comm] at h2
      omega
    have hy_min_lt_r : hy_min < r := by
      have hle : hy_min ≤ ∑ x ∈ P, y x :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ hPmem)
      omega
    -- Hence ∑_{good i} lam i = hy_min!
    have hgood_eq_min : (∑ i : Fin m, if N.IsGoodCoverAt D C u (B i) then lam i else 0) = (hy_min : ℝ) := by
      have hsplit : (∑ i : Fin m, if N.IsGoodCoverAt D C u (B i) then lam i else 0) +
          (∑ i : Fin m, if N.IsGoodCoverAt D C u (B i) then 0 else lam i) = (r : ℝ) := by
        rw [← Finset.sum_add_distrib, ← hlam_sum]
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      have hcast : ((r - hy_min : ℕ) : ℝ) = (r : ℝ) - (hy_min : ℝ) := Nat.cast_sub (by omega)
      linarith
    -- Also (h : ℝ) - (H'.card : ℝ) ≤ (hy_min : ℝ) since y(S₀) = |S₀ \ H'| ≥ |S₀| - |H'| ≥ h - |H'|
    have hmin_ge : (h : ℝ) - (H'.card : ℝ) ≤ (hy_min : ℝ) := by
      have h1 : ∑ x ∈ S₀, y x = (S₀ \ H').card := by
        have hf : ∀ x, y x = if x ∉ H' then 1 else 0 := fun x => by by_cases hx : x ∈ H' <;> simp [y, hx]
        simp_rw [hf, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1; ext x; simp [Finset.mem_sdiff]
      have h2 := Finset.le_card_sdiff H' S₀
      have h3 := h_le_card S₀ hS₀
      have hnat : h ≤ (S₀ \ H').card + H'.card := by omega
      have hreal : (h : ℝ) ≤ ((S₀ \ H').card : ℝ) + (H'.card : ℝ) := by exact_mod_cast hnat
      have hcast : ((S₀ \ H').card : ℝ) = (hy_min : ℝ) := by exact_mod_cast (h1.symm.trans hS₀eq)
      linarith
    -- Compute ∑ lam_i * excess(B i) = y(P) - ∑_{good i} lam i = y(P) - hy_min ≤ |H' \ P|!
    have hex_sum : ∑ i : Fin m, lam i * (excess (B i) : ℝ) =
        ((∑ x ∈ P, y x : ℕ) : ℝ) - (hy_min : ℝ) := by
      have h1 : ∀ i : Fin m, (excess (B i) : ℝ) =
          ((B i ∩ P).card : ℝ) - (if N.IsGoodCoverAt D C u (B i) then (1 : ℝ) else 0) := by
        intro i
        have hle := hgood_le (B i) (hB i)
        simp only [excess]
        rw [Nat.cast_sub hle]
        by_cases hg : N.IsGoodCoverAt D C u (B i) <;> simp [hg]
      simp_rw [h1, mul_sub]
      rw [Finset.sum_sub_distrib]
      have hA : (∑ i : Fin m, lam i * ((B i ∩ P).card : ℝ)) = ((∑ x ∈ P, y x : ℕ) : ℝ) := by
        calc (∑ i : Fin m, lam i * ((B i ∩ P).card : ℝ))
            = ∑ i : Fin m, ∑ x ∈ P, if x ∈ B i then lam i else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
              congr 2; congr 1; ext x; simp [Finset.mem_inter, and_comm]
          _ = ∑ x ∈ P, ∑ i : Fin m, if x ∈ B i then lam i else 0 := Finset.sum_comm
          _ = ∑ x ∈ P, (y x : ℝ) := Finset.sum_congr rfl fun x hx => (hy_eq x (hPsubW hx)).symm
          _ = ((∑ x ∈ P, y x : ℕ) : ℝ) := (Nat.cast_sum _ _).symm
      have hB' : (∑ i : Fin m, lam i * (if N.IsGoodCoverAt D C u (B i) then (1 : ℝ) else 0)) =
          (hy_min : ℝ) := by
        rw [← hgood_eq_min]
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      rw [hA, hB']
    have hH'split : ((H' \ P).card : ℝ) = (H'.card : ℝ) - ((H' ∩ P).card : ℝ) := by
      have := Finset.card_sdiff_add_card_inter H' P
      have hcast : ((H' \ P).card : ℝ) + ((H' ∩ P).card : ℝ) = (H'.card : ℝ) := by exact_mod_cast this
      linarith
    have hyP_r : ((∑ x ∈ P, y x : ℕ) : ℝ) = (h : ℝ) - ((H' ∩ P).card : ℝ) := by
      rw [hyP_eq, Nat.cast_sub (Finset.card_le_card Finset.inter_subset_right)]
    linarith
  exact ⟨hAtB_entry, hA_inj_vec, htest_ineq⟩

set_option maxHeartbeats 800000 in
private lemma nonsharp_part1_hkx
    {r : ℕ} (hr : 3 ≤ r) {N : Clutter α}
    {D C : Finset α}
    (hMleh : (N.minor D C).HasLehmanCore)
    (hMq : r + 1 ≤ (N.minor D C).minEdgeSize)
    {u : α} {P : Finset α} (hPmem : P ∈ N.privateOrdinaryTraces D C u)
    (A B : Fin (N.minor D C).ground.card → Finset α)
    (hA : ∀ i, A i ∈ (N.minor D C).minEdges) (hAinj : Function.Injective A)
    (hB : ∀ j, B j ∈ (N.minor D C).minSizeCovers) (hBinj : Function.Injective B)
    (hAB : ∀ i j, (A i ∩ B j).card = 1 + if i = j then (N.minor D C).minEdgeSize * (N.minor D C).tau - (N.minor D C).ground.card else 0)
    (hAtB_entry : ∀ z ∈ (N.minor D C).ground, ∀ x ∈ (N.minor D C).ground,
      (Finset.univ.filter (fun k : Fin (N.minor D C).ground.card => z ∈ A k ∧ x ∈ B k)).card =
        1 + if z = x then (N.minor D C).minEdgeSize * (N.minor D C).tau - (N.minor D C).ground.card else 0)
    (hA_inj_vec : ∀ (v : α → ℝ), (∀ x, x ∉ (N.minor D C).ground → v x = 0) →
      (∀ i : Fin (N.minor D C).ground.card, ∑ z ∈ A i, v z = 0) → ∀ x ∈ (N.minor D C).ground, v x = 0) :
    let M := N.minor D C
    let W := M.ground
    let m := W.card
    let q := M.minEdgeSize
    let s := M.tau
    let d := q * s - m
    let h := P.card
    let Pairs : Finset (Σ _ : Fin m, α) := Finset.univ.sigma (fun k : Fin m => A k ∩ B k)
    let Hkx : Fin m → α → Finset α := fun k x => insert x (B k \ A k)
    let αkx : Fin m → α → Fin m → ℝ := fun k x i => (1 - ((A i ∩ Hkx k x).card : ℝ)) / (d : ℝ)
    (∀ k : Fin m, ∀ x ∈ A k ∩ B k,
      Hkx k x ⊆ W ∧ (Hkx k x).card = s - d ∧
      (∀ i : Fin m, (A i ∩ Hkx k x).card ≤ 1) ∧
      (∀ i : Fin m, 0 ≤ αkx k x i) ∧
      (∑ i : Fin m, αkx k x i = ((q - 1 : ℕ) : ℝ)) ∧
      (∀ w ∈ W, (∑ i : Fin m, if w ∈ B i then αkx k x i else 0) = if w ∈ Hkx k x then 0 else 1)) ∧
    Pairs.card = m * (d + 1) ∧
    (∑ p ∈ Pairs, ((Hkx p.1 p.2 \ P).card : ℝ)) =
      ((m - h : ℕ) : ℝ) * ((s - d : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) ∧
    (∀ i : Fin m, (∑ p ∈ Pairs, αkx p.1 p.2 i) =
      ((d + 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ)) := by
  classical
  dsimp only
  let M := N.minor D C
  let W := M.ground
  let m := W.card
  let q := M.minEdgeSize
  let s := M.tau
  let d := q * s - m
  let h := P.card
  have hMne := hMleh.1; have hq2 := hMleh.2.1; have hs2 := hMleh.2.2.1; have hlt := hMleh.2.2.2.1
  have hAmin_card := hMleh.2.2.2.2.1; have hBmin_card := hMleh.2.2.2.2.2.1
  have ⟨hd1, hd_le, hm_ge, hmat⟩ := lehman_core_bounds hMleh
  have ⟨hAdeg, hBdeg, hAtBu, hABt, hBinj_vec, hBt_inj⟩ := hmat A B hA hAinj hB hBinj hAB
  have hd1_d : 1 ≤ d := hd1
  have hd_le_d : d ≤ min q s - 1 := hd_le
  have hm_ge_d : (q - 1) * s + 1 ≤ m := hm_ge
  have hlt_d : m < q * s := hlt
  have hq2_q : 2 ≤ q := hq2
  have hs2_s : 2 ≤ s := hs2
  have hMq_q : r + 1 ≤ q := hMq
  have hW_eq : W = N.ground \ (D ∪ C) := by
    ext x; simp only [W, M, Clutter.minor, Clutter.delete, Clutter.contract,
      Finset.mem_sdiff, Finset.mem_union]; tauto
  have hPsubW : P ⊆ W := by
    rcases Finset.mem_image.mp hPmem with ⟨g, _, rfl⟩; rw [hW_eq]; exact Finset.inter_subset_right
  have hBimg : M.minSizeCovers = Finset.univ.image B := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro S hS; rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩; exact hB i
    · rw [Finset.card_image_of_injective _ hBinj, Finset.card_fin, hBmin_card]
  have hBsurj : ∀ B₀ ∈ M.minSizeCovers, ∃ i : Fin m, B i = B₀ := by
    intro B₀ hB₀; rw [hBimg] at hB₀; rcases Finset.mem_image.mp hB₀ with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
  have hB_card : ∀ i : Fin m, (B i).card = s := fun i => (Finset.mem_filter.mp (hB i)).2
  have hA_card : ∀ i : Fin m, (A i).card = q := fun i => (Finset.mem_filter.mp (hA i)).2
  have hB_subW : ∀ i : Fin m, B i ⊆ W := fun i =>
    Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hB i)).1).1
  have hA_subW : ∀ i : Fin m, A i ⊆ W := fun i =>
    M.subset_ground (A i) (Finset.mem_filter.mp (hA i)).1
  have hB_cov : ∀ i : Fin m, M.IsCover (B i) := fun i =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp (hB i)).1).2.1
  have hm_pos : 0 < m := by
    rcases hMne with ⟨e, he⟩
    have hge : 2 ≤ e.card := le_trans hq2 (Clutter.minEdgeSize_le_card he)
    exact lt_of_lt_of_le (by omega) (Finset.card_le_card (M.subset_ground e he))
  have hh_le_m : h ≤ m := Finset.card_le_card hPsubW
  -- Construct the (k, x) pairs and hole sets H_{k, x} := insert x (B k \ A k)
  let Pairs : Finset (Σ _ : Fin m, α) := Finset.univ.sigma (fun k : Fin m => A k ∩ B k)
  let Hkx : Fin m → α → Finset α := fun k x => insert x (B k \ A k)
  let αkx : Fin m → α → Fin m → ℝ := fun k x i => (1 - ((A i ∩ Hkx k x).card : ℝ)) / (d : ℝ)
  have hHkx_props : ∀ k : Fin m, ∀ x ∈ A k ∩ B k,
      Hkx k x ⊆ W ∧ (Hkx k x).card = s - d ∧
      (∀ i : Fin m, (A i ∩ Hkx k x).card ≤ 1) ∧
      (∀ i : Fin m, 0 ≤ αkx k x i) ∧
      (∑ i : Fin m, αkx k x i = ((q - 1 : ℕ) : ℝ)) ∧
      (∀ w ∈ W, (∑ i : Fin m, if w ∈ B i then αkx k x i else 0) = if w ∈ Hkx k x then 0 else 1) := by
    intro k x hxAB
    have hxAk : x ∈ A k := (Finset.mem_inter.mp hxAB).1
    have hxBk : x ∈ B k := (Finset.mem_inter.mp hxAB).2
    have hsubBk : Hkx k x ⊆ B k :=
      Finset.insert_subset_iff.mpr ⟨hxBk, Finset.sdiff_subset⟩
    have hsubW : Hkx k x ⊆ W := Finset.Subset.trans hsubBk (hB_subW k)
    have hcard : (Hkx k x).card = s - d := by
      have hx_nsd : x ∉ B k \ A k := fun h => (Finset.mem_sdiff.mp h).2 hxAk
      have h1 := Finset.card_sdiff_add_card_inter (B k) (A k)
      have h2 : (B k ∩ A k).card = 1 + d := by
        rw [Finset.inter_comm]; simpa [d, q, s, m] using hAB k k
      have hBk_c := hB_card k
      rw [Finset.card_insert_of_notMem hx_nsd]; omega
    have hAi_le1 : ∀ i : Fin m, (A i ∩ Hkx k x).card ≤ 1 := by
      intro i
      by_cases hik : i = k
      · rw [hik]
        have heq : A k ∩ Hkx k x = {x} := by
          ext z; simp only [Hkx, Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · rintro ⟨hzA, hzx | ⟨_, hna⟩⟩
            · exact hzx
            · exact False.elim (hna hzA)
          · rintro rfl
            exact ⟨hxAk, Or.inl rfl⟩
        rw [heq, Finset.card_singleton]
      · have hsub : A i ∩ Hkx k x ⊆ A i ∩ B k := Finset.inter_subset_inter_left hsubBk
        have h1 := Finset.card_le_card hsub
        rw [hAB i k, if_neg hik, add_zero] at h1
        exact h1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hα_nn : ∀ i : Fin m, 0 ≤ αkx k x i := fun i => by
      have h1 : ((A i ∩ Hkx k x).card : ℝ) ≤ 1 := by exact_mod_cast hAi_le1 i
      exact div_nonneg (by linarith) (le_of_lt hd_pos)
    have hα_sum : ∑ i : Fin m, αkx k x i = ((q - 1 : ℕ) : ℝ) := by
      simp only [αkx, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hdouble : (∑ i : Fin m, ((A i ∩ Hkx k x).card : ℝ)) = (q : ℝ) * ((s - d : ℕ) : ℝ) := by
        calc (∑ i : Fin m, ((A i ∩ Hkx k x).card : ℝ))
            = ∑ i : Fin m, ∑ w ∈ Hkx k x, if w ∈ A i then (1 : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              have hfilt : (Hkx k x).filter (fun w => w ∈ A i) = A i ∩ Hkx k x := by
                ext w; simp [Finset.mem_inter, and_comm]
              rw [hfilt]
          _ = ∑ w ∈ Hkx k x, ∑ i : Fin m, if w ∈ A i then (1 : ℝ) else 0 := Finset.sum_comm
          _ = ∑ w ∈ Hkx k x, (q : ℝ) := by
              refine Finset.sum_congr rfl fun w hw => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hAdeg w (hsubW hw)]
          _ = (q : ℝ) * ((s - d : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]
      rw [hdouble]
      have hnat_id : m + q * d = q * s + d * (q - 1) := by
        have h1 : m + d = q * s := by omega
        have h2 : d * (q - 1) + d = d * q := by
          calc d * (q - 1) + d = d * (q - 1 + 1) := by ring
            _ = d * q := by congr 1; omega
        nlinarith
      have hreal_id : (m : ℝ) - (q : ℝ) * ((s - d : ℕ) : ℝ) = (d : ℝ) * ((q - 1 : ℕ) : ℝ) := by
        have hs_ge_d : d ≤ s := by omega
        rw [Nat.cast_sub hs_ge_d, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
        have hmd : (m : ℝ) + (d : ℝ) = (q : ℝ) * (s : ℝ) := by exact_mod_cast (by omega : m + d = q * s)
        have hm_r : (m : ℝ) = (q : ℝ) * (s : ℝ) - (d : ℝ) := by linarith
        rw [hm_r]; ring
      rw [hreal_id, mul_div_cancel_left₀ _ (ne_of_gt hd_pos)]
    -- Prove Bᵀ α = 1_W - 1_{Hkx} via injectivity of A!
    have hBt_α : ∀ w ∈ W, (∑ i : Fin m, if w ∈ B i then αkx k x i else 0) =
        if w ∈ Hkx k x then 0 else 1 := by
      let v : α → ℝ := fun w => if w ∈ W then
        (∑ i : Fin m, if w ∈ B i then αkx k x i else 0) - (if w ∈ Hkx k x then 0 else 1) else 0
      have hv0 := hA_inj_vec v (fun w hw => if_neg hw) (fun i => by
        have h1 : ∑ w ∈ A i, v w =
            (∑ w ∈ A i, ∑ j : Fin m, if w ∈ B j then αkx k x j else 0) -
            (∑ w ∈ A i, if w ∈ Hkx k x then (0 : ℝ) else 1) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun w hw => if_pos (hA_subW i hw)
        rw [h1, hABt (αkx k x) i, hα_sum]
        have h2 : (∑ w ∈ A i, if w ∈ Hkx k x then (0 : ℝ) else 1) =
            (q : ℝ) - ((A i ∩ Hkx k x).card : ℝ) := by
          have hsub : (∑ w ∈ A i, if w ∈ Hkx k x then (0 : ℝ) else 1) =
              (∑ w ∈ A i, (1 : ℝ)) - (∑ w ∈ A i, if w ∈ Hkx k x then (1 : ℝ) else 0) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
          rw [hsub, Finset.sum_const, nsmul_eq_mul, mul_one, hA_card i,
            ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hfilt : (A i).filter (fun w => w ∈ Hkx k x) = A i ∩ Hkx k x := by
            ext w; simp [Finset.mem_inter]
          rw [hfilt]
        rw [h2]
        have h3 : (d : ℝ) * αkx k x i = 1 - ((A i ∩ Hkx k x).card : ℝ) := by
          simp only [αkx]; field_simp
        rw [h3, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
        ring)
      intro w hwW
      have := hv0 w hwW; simp only [v, hwW, ↓reduceIte] at this; linarith
    exact ⟨hsubW, hcard, hAi_le1, hα_nn, hα_sum, hBt_α⟩
  -- Count how many pairs (k, x) ∈ Pairs have w ∈ Hkx k x: ALWAYS (s - d) * (d + 1)!
  have hpair_count_w : ∀ w ∈ W,
      (Pairs.filter (fun p => w ∈ Hkx p.1 p.2)).card = (s - d) * (d + 1) := by
    intro w hwW
    have hsplit : Pairs.filter (fun p => w ∈ Hkx p.1 p.2) =
        ((Finset.univ.filter (fun k : Fin m => w ∈ B k ∧ w ∉ A k)).sigma (fun k => A k ∩ B k)) ∪
        ((Finset.univ.filter (fun k : Fin m => w ∈ A k ∧ w ∈ B k)).image (fun k => ⟨k, w⟩)) := by
      ext ⟨k, x⟩
      simp only [Pairs, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_image, Hkx, Finset.mem_insert, Finset.mem_sdiff]
      constructor
      · rintro ⟨hxAB, rfl | ⟨hwB, hwnA⟩⟩
        · right; exact ⟨k, Finset.mem_inter.mp hxAB, rfl⟩
        · left; exact ⟨⟨hwB, hwnA⟩, hxAB⟩
      · rintro (⟨⟨hwB, hwnA⟩, hxAB⟩ | ⟨k', ⟨hwA, hwB⟩, heq⟩)
        · exact ⟨hxAB, Or.inr ⟨hwB, hwnA⟩⟩
        · cases heq; exact ⟨Finset.mem_inter.mpr ⟨hwA, hwB⟩, Or.inl rfl⟩
    have hdisj : Disjoint
        ((Finset.univ.filter (fun k : Fin m => w ∈ B k ∧ w ∉ A k)).sigma (fun k => A k ∩ B k))
        ((Finset.univ.filter (fun k : Fin m => w ∈ A k ∧ w ∈ B k)).image (fun k => ⟨k, w⟩)) := by
      rw [Finset.disjoint_left]; rintro ⟨k, x⟩ h1 h2
      rcases Finset.mem_sigma.mp h1 with ⟨hk1, _⟩
      rcases Finset.mem_image.mp h2 with ⟨k', hk2, heq⟩
      cases heq
      exact (Finset.mem_filter.mp hk1).2.2 (Finset.mem_filter.mp hk2).2.1
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_sigma,
      Finset.card_image_of_injective _ (fun k₁ k₂ h => by injection h)]
    have hmat_c : (Finset.univ.filter (fun k : Fin m => w ∈ A k ∧ w ∈ B k)).card = 1 + d := by
      simpa using hAtB_entry w hwW w hwW
    have hunm_c : (Finset.univ.filter (fun k : Fin m => w ∈ B k ∧ w ∉ A k)).card = s - 1 - d := by
      have htot := hBdeg w hwW
      have hunion : Finset.univ.filter (fun k : Fin m => w ∈ B k) =
          (Finset.univ.filter (fun k : Fin m => w ∈ B k ∧ w ∉ A k)) ∪
          (Finset.univ.filter (fun k : Fin m => w ∈ A k ∧ w ∈ B k)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; tauto
      have hdisj2 : Disjoint (Finset.univ.filter (fun k : Fin m => w ∈ B k ∧ w ∉ A k))
          (Finset.univ.filter (fun k : Fin m => w ∈ A k ∧ w ∈ B k)) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.1
      rw [hunion, Finset.card_union_of_disjoint hdisj2, hmat_c] at htot
      change (Finset.univ.filter (fun k : Fin m => w ∈ B k ∧ w ∉ A k)).card + (1 + d) = s at htot
      omega
    have hsig_c : ∑ k ∈ Finset.univ.filter (fun k : Fin m => w ∈ B k ∧ w ∉ A k), (A k ∩ B k).card =
        (s - 1 - d) * (d + 1) := by
      have h1 : ∀ k ∈ Finset.univ.filter (fun k : Fin m => w ∈ B k ∧ w ∉ A k),
          (A k ∩ B k).card = d + 1 := fun k _ => by simpa [d, q, s, m, Nat.add_comm] using hAB k k
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, hunm_c]
    rw [hsig_c, hmat_c]
    have hs_ge : d + 1 ≤ s := by omega
    have hident : (s - 1 - d) * (d + 1) + (1 + d) = (s - d) * (d + 1) := by
      calc (s - 1 - d) * (d + 1) + (1 + d) = (s - 1 - d + 1) * (d + 1) := by ring
        _ = (s - d) * (d + 1) := by congr 1; omega
    exact hident
  have hPairs_card : Pairs.card = m * (d + 1) := by
    simp only [Pairs, Finset.card_sigma]
    have h1 : ∀ k ∈ (Finset.univ : Finset (Fin m)), (A k ∩ B k).card = d + 1 :=
      fun k _ => by simpa [d, q, s, m, Nat.add_comm] using hAB k k
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum_Hkx_sdiffP : (∑ p ∈ Pairs, ((Hkx p.1 p.2 \ P).card : ℝ)) =
      ((m - h : ℕ) : ℝ) * ((s - d : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) := by
    have h1 : (∑ p ∈ Pairs, (Hkx p.1 p.2 \ P).card) = (m - h) * ((s - d) * (d + 1)) := by
      calc (∑ p ∈ Pairs, (Hkx p.1 p.2 \ P).card)
          = ∑ p ∈ Pairs, ∑ w ∈ W \ P, if w ∈ Hkx p.1 p.2 then 1 else 0 := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hsubW := (hHkx_props p.1 p.2 (Finset.mem_sigma.mp hp).2).1
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_sdiff]
            exact ⟨fun ⟨hwH, hwnP⟩ => ⟨⟨hsubW hwH, hwnP⟩, hwH⟩, fun ⟨⟨_, hwnP⟩, hwH⟩ => ⟨hwH, hwnP⟩⟩
        _ = ∑ w ∈ W \ P, ∑ p ∈ Pairs, if w ∈ Hkx p.1 p.2 then 1 else 0 := Finset.sum_comm
        _ = ∑ w ∈ W \ P, (s - d) * (d + 1) := by
            refine Finset.sum_congr rfl fun w hw => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
              hpair_count_w w (Finset.mem_sdiff.mp hw).1]
        _ = (m - h) * ((s - d) * (d + 1)) := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset hPsubW]
    have hcast : ((∑ p ∈ Pairs, (Hkx p.1 p.2 \ P).card : ℕ) : ℝ) =
        (((m - h) * ((s - d) * (d + 1)) : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_mul] at hcast; linarith
  have hsum_αkx_i : ∀ i : Fin m, (∑ p ∈ Pairs, αkx p.1 p.2 i) =
      ((d + 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) := by
    intro i
    simp only [αkx, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, hPairs_card,
      nsmul_eq_mul, mul_one]
    have h2 : (∑ p ∈ Pairs, ((A i ∩ Hkx p.1 p.2).card : ℝ)) =
        (q : ℝ) * ((s - d : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) := by
      have hnat : (∑ p ∈ Pairs, (A i ∩ Hkx p.1 p.2).card) = q * ((s - d) * (d + 1)) := by
        calc (∑ p ∈ Pairs, (A i ∩ Hkx p.1 p.2).card)
            = ∑ p ∈ Pairs, ∑ w ∈ A i, if w ∈ Hkx p.1 p.2 then 1 else 0 := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; rfl
          _ = ∑ w ∈ A i, ∑ p ∈ Pairs, if w ∈ Hkx p.1 p.2 then 1 else 0 := Finset.sum_comm
          _ = ∑ w ∈ A i, (s - d) * (d + 1) := by
              refine Finset.sum_congr rfl fun w hw => ?_
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
                hpair_count_w w (hA_subW i hw)]
          _ = q * ((s - d) * (d + 1)) := by rw [Finset.sum_const, smul_eq_mul, hA_card i]
      have hcast : ((∑ p ∈ Pairs, (A i ∩ Hkx p.1 p.2).card : ℕ) : ℝ) =
          ((q * ((s - d) * (d + 1)) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_mul] at hcast; linarith
    rw [h2]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hreal_id : ((m * (d + 1) : ℕ) : ℝ) - (q : ℝ) * ((s - d : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) =
        (d : ℝ) * (((d + 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ)) := by
      have hs_ge_d : d ≤ s := by omega
      rw [Nat.cast_mul, Nat.cast_sub hs_ge_d, Nat.cast_sub (by omega : 1 ≤ q)]
      have hmd : (m : ℝ) + (d : ℝ) = (q : ℝ) * (s : ℝ) := by exact_mod_cast (by omega : m + d = q * s)
      push_cast; nlinarith
    rw [hreal_id, mul_div_cancel_left₀ _ (ne_of_gt hd_pos)]
  exact ⟨hHkx_props, hPairs_card, hsum_Hkx_sdiffP, hsum_αkx_i⟩

set_option maxHeartbeats 800000 in
private lemma nonsharp_part1_excess (hL22 : Lemma22Poly α)
    {r : ℕ} (hr : 3 ≤ r) {N : Clutter α}
    (hmm : N.IsMinorMinimalNonRIdeal r) (hmin : N.minEdgeSize = r)
    {D C : Finset α} (hD : D ⊆ N.ground) (hC : C ⊆ N.ground) (hDC : Disjoint D C)
    (hD2 : 2 ≤ D.card)
    (hMleh : (N.minor D C).HasLehmanCore)
    (hMq : r + 1 ≤ (N.minor D C).minEdgeSize)
    {u : α} (hu : N.IsActiveRoot D u)
    {P : Finset α} (hPmem : P ∈ N.privateOrdinaryTraces D C u)
    (hPmin : P.card = N.minPrivateTraceSize D C u) (hPh : P.card ≤ r - 1) :
    let M := N.minor D C
    let m := M.ground.card
    let q := M.minEdgeSize
    let s := M.tau
    let d := q * s - m
    let h := P.card
    let excess : Finset α → ℕ := fun B => (B ∩ P).card - if N.IsGoodCoverAt D C u B then 1 else 0
    let totalExcess : ℕ := ∑ B ∈ M.minSizeCovers, excess B
    (∀ B ∈ M.minSizeCovers, (if N.IsGoodCoverAt D C u B then 1 else 0) ≤ (B ∩ P).card) ∧
    ((d = 1 ∨ q = r + 1) → r * totalExcess ≤ (m - r * s) * (m - h)) ∧
    (q = r + 1 → s = 3 → d = 1 → C.card = 1 → r * totalExcess ≤ 4 * r + 8 ∧
      (9 ≤ r → totalExcess ≤ 4)) ∧
    (q = r + 2 → s = 2 → d = 1 → C.card = 1 → r * totalExcess ≤ 3 * r + 15 ∧
      (16 ≤ r → totalExcess ≤ 3)) := by
  classical
  dsimp only
  set M := N.minor D C
  set W := M.ground
  set m := W.card
  set q := M.minEdgeSize
  set s := M.tau
  set d := q * s - m
  set h := P.card
  set excess : Finset α → ℕ := fun B => (B ∩ P).card - if N.IsGoodCoverAt D C u B then 1 else 0
  set totalExcess : ℕ := ∑ B ∈ M.minSizeCovers, excess B
  -- Basic structural facts
  obtain ⟨hMne, hq2, hs2, hlt, hAmin_card, hBmin_card, A, B, hA, hAinj, hB, hBinj, hAB⟩ := id hMleh
  have ⟨hd1, hd_le, hm_ge, hmat⟩ := lehman_core_bounds hMleh
  have ⟨hAdeg, hBdeg, hAtBu, hABt, hBinj_vec, hBt_inj⟩ := hmat A B hA hAinj hB hBinj hAB
  have hd1_d : 1 ≤ d := hd1
  have hd_le_d : d ≤ min q s - 1 := hd_le
  have hm_ge_d : (q - 1) * s + 1 ≤ m := hm_ge
  have hlt_d : m < q * s := hlt
  have hq2_q : 2 ≤ q := hq2
  have hs2_s : 2 ≤ s := hs2
  have hMq_q : r + 1 ≤ q := hMq
  have hW_eq : W = N.ground \ (D ∪ C) := by
    ext x; simp only [W, M, Clutter.minor, Clutter.delete, Clutter.contract,
      Finset.mem_sdiff, Finset.mem_union]; tauto
  have huD : u ∈ D := hu.1
  have huG : u ∈ N.ground := hD huD
  have hu_nW : u ∉ W := by rw [hW_eq]; simp [huD]
  have hu_nC : u ∉ C := Finset.disjoint_left.mp hDC huD
  have hTne : (N.privateOrdinaryTraces D C u).Nonempty := ⟨P, hPmem⟩
  have hPsubW : P ⊆ W := by
    rcases Finset.mem_image.mp hPmem with ⟨g, _, rfl⟩; rw [hW_eq]; exact Finset.inter_subset_right
  have h_le_card : ∀ S ∈ N.privateOrdinaryTraces D C u, h ≤ S.card := by
    intro S hS
    rw [show h = N.minPrivateTraceSize D C u from hPmin]
    simp only [Clutter.minPrivateTraceSize, hTne, ↓reduceDIte]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem Finset.card hS)
  have hBimg : M.minSizeCovers = Finset.univ.image B := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro S hS; rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩; exact hB i
    · rw [Finset.card_image_of_injective _ hBinj, Finset.card_fin, hBmin_card]
  have hBsurj : ∀ B₀ ∈ M.minSizeCovers, ∃ i : Fin m, B i = B₀ := by
    intro B₀ hB₀; rw [hBimg] at hB₀; rcases Finset.mem_image.mp hB₀ with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
  have hB_card : ∀ i : Fin m, (B i).card = s := fun i => (Finset.mem_filter.mp (hB i)).2
  have hA_card : ∀ i : Fin m, (A i).card = q := fun i => (Finset.mem_filter.mp (hA i)).2
  have hB_subW : ∀ i : Fin m, B i ⊆ W := fun i =>
    Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hB i)).1).1
  have hA_subW : ∀ i : Fin m, A i ⊆ W := fun i =>
    M.subset_ground (A i) (Finset.mem_filter.mp (hA i)).1
  have hB_cov : ∀ i : Fin m, M.IsCover (B i) := fun i =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp (hB i)).1).2.1
  have htot_eq : totalExcess = ∑ i : Fin m, excess (B i) := by
    simp only [totalExcess, hBimg]
    rw [Finset.sum_image (fun i _ j _ heq => hBinj heq)]
  have hgood_le : ∀ B₀ ∈ M.minSizeCovers, (if N.IsGoodCoverAt D C u B₀ then 1 else 0) ≤ (B₀ ∩ P).card := by
    intro B₀ _
    by_cases hg : N.IsGoodCoverAt D C u B₀
    · rw [if_pos hg]; exact Finset.one_le_card.mpr (hg P hPmem)
    · rw [if_neg hg]; exact Nat.zero_le _
  have hm_pos : 0 < m := by
    rcases hMne with ⟨e, he⟩
    have hge : 2 ≤ e.card := le_trans hq2 (Clutter.minEdgeSize_le_card he)
    exact lt_of_lt_of_le (by omega) (Finset.card_le_card (M.subset_ground e he))
  have hh_le_m : h ≤ m := Finset.card_le_card hPsubW
  have ⟨hAtB_entry, hA_inj_vec, htest_ineq⟩ := nonsharp_part1_htest hL22 hr hmm hmin hD hC hDC hD2 hMleh hMq hu hPmem hPmin hPh A B hA hAinj hB hBinj hAB
  let Pairs : Finset (Σ _ : Fin m, α) := Finset.univ.sigma (fun k : Fin m => A k ∩ B k)
  let Hkx : Fin m → α → Finset α := fun k x => insert x (B k \ A k)
  let αkx : Fin m → α → Fin m → ℝ := fun k x i => (1 - ((A i ∩ Hkx k x).card : ℝ)) / (d : ℝ)
  have hhkx :
      (∀ k : Fin m, ∀ x ∈ A k ∩ B k,
        Hkx k x ⊆ W ∧ (Hkx k x).card = s - d ∧
        (∀ i : Fin m, (A i ∩ Hkx k x).card ≤ 1) ∧
        (∀ i : Fin m, 0 ≤ αkx k x i) ∧
        (∑ i : Fin m, αkx k x i = ((q - 1 : ℕ) : ℝ)) ∧
        (∀ w ∈ W, (∑ i : Fin m, if w ∈ B i then αkx k x i else 0) = if w ∈ Hkx k x then 0 else 1)) ∧
      Pairs.card = m * (d + 1) ∧
      (∑ p ∈ Pairs, ((Hkx p.1 p.2 \ P).card : ℝ)) =
        ((m - h : ℕ) : ℝ) * ((s - d : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) ∧
      (∀ i : Fin m, (∑ p ∈ Pairs, αkx p.1 p.2 i) =
        ((d + 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ)) :=
    nonsharp_part1_hkx hr hMleh hMq hPmem A B hA hAinj hB hBinj hAB hAtB_entry hA_inj_vec
  rcases hhkx with ⟨hHkx_props, hPairs_card, hsum_Hkx_sdiffP, hsum_αkx_i⟩
  -- Prove the quantitative excess bound for (d = 1 ∨ q = r + 1)!
  have hexcess_bound : (d = 1 ∨ q = r + 1) → r * totalExcess ≤ (m - r * s) * (m - h) := by
    intro hcase
    rcases hcase with hd_eq1 | hq_eq
    · -- Case d = 1 (arbitrary q ≥ r + 1): trim uniformly over all r-subsets of S_{k, x}!
      have hpair_ineq : ∀ p ∈ Pairs,
          (r : ℝ) * (∑ i : Fin m, αkx p.1 p.2 i * (excess (B i) : ℝ)) ≤
            ((q - 1 - r : ℕ) : ℝ) * ((m - h : ℕ) : ℝ) + (r : ℝ) * ((Hkx p.1 p.2 \ P).card : ℝ) := by
        intro p hp
        have ⟨hHsub, _, hAi_le1, _, hαsum, hBt_α⟩ := hHkx_props p.1 p.2 (Finset.mem_sigma.mp hp).2
        let Skx : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => Disjoint (A i) (Hkx p.1 p.2))
        have hα_ind : ∀ i : Fin m, αkx p.1 p.2 i = if i ∈ Skx then (1 : ℝ) else 0 := by
          intro i
          simp only [αkx, hd_eq1, Nat.cast_one, div_one, Skx, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hdisj : Disjoint (A i) (Hkx p.1 p.2)
          · rw [if_pos hdisj, Finset.disjoint_iff_inter_eq_empty.mp hdisj]; simp
          · have h1 := hAi_le1 i
            have hge := Finset.one_le_card.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hdisj)
            have heq : (A i ∩ Hkx p.1 p.2).card = 1 := by omega
            rw [if_neg hdisj, heq]; norm_num
        have hSkx_card : Skx.card = q - 1 := by
          have h1 : (Skx.card : ℝ) = ((q - 1 : ℕ) : ℝ) := by
            rw [← hαsum]; simp_rw [hα_ind, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 1; congr 1; ext i; simp
          exact_mod_cast h1
        -- Covers B i (i ∈ Skx) are pairwise disjoint and cover W \ Hkx!
        have hB_part : ∀ w ∈ W, (Skx.filter (fun i => w ∈ B i)).card = if w ∈ Hkx p.1 p.2 then 0 else 1 := by
          intro w hwW
          have h1 := hBt_α w hwW
          simp_rw [hα_ind] at h1
          have h2 : (∑ i : Fin m, if w ∈ B i then (if i ∈ Skx then (1 : ℝ) else 0) else 0) =
              ((Skx.filter (fun i => w ∈ B i)).card : ℝ) := by
            have : ∀ i : Fin m, (if w ∈ B i then (if i ∈ Skx then (1 : ℝ) else 0) else 0) =
                if i ∈ Skx.filter (fun i => w ∈ B i) then (1 : ℝ) else 0 := by
              intro i; by_cases a : w ∈ B i <;> by_cases b : i ∈ Skx <;> simp [a, b]
            simp_rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 2; ext i; simp
          rw [h2] at h1
          by_cases hwH : w ∈ Hkx p.1 p.2
          · rw [if_pos hwH] at h1 ⊢; exact_mod_cast h1
          · rw [if_neg hwH] at h1 ⊢; exact_mod_cast h1
        have hB_disj : ∀ i ∈ Skx, ∀ j ∈ Skx, i ≠ j → Disjoint (B i) (B j) := by
          intro i hi j hj hij
          rw [Finset.disjoint_left]; intro w hwi hwj
          have hc := hB_part w (hB_subW i hwi)
          have hsub : ({i, j} : Finset (Fin m)) ⊆ Skx.filter (fun t => w ∈ B t) := by
            intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
            · exact Finset.mem_filter.mpr ⟨hi, hwi⟩
            · exact (Finset.mem_singleton.mp ht') ▸ Finset.mem_filter.mpr ⟨hj, hwj⟩
          have h2 := Finset.card_le_card hsub
          rw [Finset.card_pair hij, hc] at h2; split_ifs at h2 <;> omega
        -- For every T ∈ Skx.powersetCard r, apply htest_ineq!
        have hT_ineq : ∀ T ∈ Skx.powersetCard r,
            (∑ i ∈ T, (excess (B i) : ℝ)) ≤
              ((m - h : ℕ) : ℝ) - ∑ i ∈ T, ((B i \ P).card : ℝ) := by
          intro T hT
          rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
          let lamT : Fin m → ℝ := fun i => if i ∈ T then (1 : ℝ) else 0
          let HT : Finset α := W \ (T.biUnion B)
          have hsumT : ∑ i : Fin m, lamT i = (r : ℝ) := by
            simp only [lamT, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            have : Finset.univ.filter (fun i : Fin m => i ∈ T) = T := by ext i; simp
            rw [this, hTcard]
          have hBtT : ∀ w ∈ W, (∑ i : Fin m, if w ∈ B i then lamT i else 0) = if w ∈ HT then 0 else 1 := by
            intro w hwW
            have h1 : (∑ i : Fin m, if w ∈ B i then lamT i else 0) = ((T.filter (fun i => w ∈ B i)).card : ℝ) := by
              have : ∀ i : Fin m, (if w ∈ B i then lamT i else 0) =
                  if i ∈ T.filter (fun i => w ∈ B i) then (1 : ℝ) else 0 := by
                intro i; simp only [lamT]; by_cases a : w ∈ B i <;> by_cases b : i ∈ T <;> simp [a, b]
              simp_rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              congr 2; ext i; simp
            rw [h1]
            have hle1 : (T.filter (fun i => w ∈ B i)).card ≤ 1 := by
              have := Finset.card_le_card (Finset.filter_subset_filter (fun i => w ∈ B i) hTsub)
              have hc := hB_part w hwW; split_ifs at hc <;> omega
            by_cases hwHT : w ∈ HT
            · rw [if_pos hwHT]
              have hemp : T.filter (fun i => w ∈ B i) = ∅ := by
                ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
                rintro ⟨hiT, hwi⟩
                exact (Finset.mem_sdiff.mp hwHT).2 (Finset.mem_biUnion.mpr ⟨i, hiT, hwi⟩)
              rw [hemp]; simp
            · rw [if_neg hwHT]
              have hmem : w ∈ T.biUnion B := by
                by_contra hnot; exact hwHT (Finset.mem_sdiff.mpr ⟨hwW, hnot⟩)
              rcases Finset.mem_biUnion.mp hmem with ⟨i, hiT, hwi⟩
              have hge1 : 1 ≤ (T.filter (fun i => w ∈ B i)).card :=
                Finset.one_le_card.mpr ⟨i, Finset.mem_filter.mpr ⟨hiT, hwi⟩⟩
              have heq1 : (T.filter (fun i => w ∈ B i)).card = 1 := by omega
              rw [heq1]; simp
          have hti := htest_ineq lamT HT Finset.sdiff_subset (fun i => by simp only [lamT]; split_ifs <;> norm_num)
            hsumT hBtT
          have hlhs : (∑ i : Fin m, lamT i * (excess (B i) : ℝ)) = ∑ i ∈ T, (excess (B i) : ℝ) := by
            simp only [lamT]
            have : ∀ i : Fin m, (if i ∈ T then (1 : ℝ) else 0) * (excess (B i) : ℝ) =
                if i ∈ T then (excess (B i) : ℝ) else 0 := fun i => by split_ifs <;> ring
            simp_rw [this, ← Finset.sum_filter]
            refine Finset.sum_congr (by ext i; simp) (fun _ _ => rfl)
          have hcard_HTP : ((HT \ P).card : ℝ) = ((m - h : ℕ) : ℝ) - ∑ i ∈ T, ((B i \ P).card : ℝ) := by
            have hbiU_sub : T.biUnion (fun i => B i \ P) ⊆ W \ P := by
              intro w hw; rcases Finset.mem_biUnion.mp hw with ⟨i, _, hwi⟩
              exact Finset.mem_sdiff.mpr ⟨hB_subW i (Finset.mem_sdiff.mp hwi).1, (Finset.mem_sdiff.mp hwi).2⟩
            have hHTP_eq : HT \ P = (W \ P) \ (T.biUnion (fun i => B i \ P)) := by
              ext w; simp only [HT, Finset.mem_sdiff, Finset.mem_biUnion]
              constructor
              · rintro ⟨⟨hwW, hnot⟩, hwnP⟩
                exact ⟨⟨hwW, hwnP⟩, fun ⟨i, hiT, hwi, _⟩ => hnot ⟨i, hiT, hwi⟩⟩
              · rintro ⟨⟨hwW, hwnP⟩, hnot⟩
                exact ⟨⟨hwW, fun ⟨i, hiT, hwi⟩ => hnot ⟨i, hiT, hwi, hwnP⟩⟩, hwnP⟩
            have hpair_disj : (T : Set (Fin m)).PairwiseDisjoint (fun i => B i \ P) := fun i hi j hj hij =>
              Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset (hB_disj i (hTsub hi) j (hTsub hj) hij)
            have hnat : (HT \ P).card + ∑ i ∈ T, (B i \ P).card = m - h := by
              rw [hHTP_eq, ← Finset.card_biUnion hpair_disj,
                Finset.card_sdiff_add_card_eq_card hbiU_sub, Finset.card_sdiff_of_subset hPsubW]
            have hcast : ((HT \ P).card : ℝ) + ∑ i ∈ T, ((B i \ P).card : ℝ) = ((m - h : ℕ) : ℝ) := by
              rw [← Nat.cast_sum]; exact_mod_cast hnat
            linarith
          linarith
        -- Sum hT_ineq over all T ∈ Skx.powersetCard r!
        have hsum_over_T := Finset.sum_le_sum hT_ineq
        have hmem_cnt : ∀ i ∈ Skx,
            ((Skx.powersetCard r).filter (fun T => i ∈ T)).card = (q - 2).choose (r - 1) := by
          intro i hi
          have hbij : ((Skx.powersetCard r).filter (fun T => i ∈ T)).card =
              ((Skx.erase i).powersetCard (r - 1)).card := by
            refine Finset.card_bij (fun T _ => T.erase i) ?_ ?_ ?_
            · intro T hT
              rcases Finset.mem_filter.mp hT with ⟨hTp, hiT⟩
              rcases Finset.mem_powersetCard.mp hTp with ⟨hTsub, hTcard⟩
              exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase i hTsub,
                by rw [Finset.card_erase_of_mem hiT, hTcard]⟩
            · intro T₁ hT₁ T₂ hT₂ heq
              have hi1 := (Finset.mem_filter.mp hT₁).2
              have hi2 := (Finset.mem_filter.mp hT₂).2
              rw [← Finset.insert_erase hi1, ← Finset.insert_erase hi2, heq]
            · intro U hU
              rcases Finset.mem_powersetCard.mp hU with ⟨hUsub, hUcard⟩
              have hiU : i ∉ U := fun h => (Finset.mem_erase.mp (hUsub h)).1 rfl
              refine ⟨insert i U, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
                ⟨Finset.insert_subset_iff.mpr ⟨hi, Finset.Subset.trans hUsub (Finset.erase_subset _ _)⟩,
                 by rw [Finset.card_insert_of_notMem hiU, hUcard]; omega⟩,
                Finset.mem_insert_self _ _⟩, Finset.erase_insert hiU⟩
          rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hi, hSkx_card]
          have hsub : q - 1 - 1 = q - 2 := by omega
          rw [hsub]
        have hswap_Skx : ∀ f : Fin m → ℝ,
            (∑ T ∈ Skx.powersetCard r, ∑ i ∈ T, f i) =
              ((q - 2).choose (r - 1) : ℝ) * ∑ i ∈ Skx, f i := by
          intro f
          calc (∑ T ∈ Skx.powersetCard r, ∑ i ∈ T, f i)
              = ∑ T ∈ Skx.powersetCard r, ∑ i ∈ Skx, if i ∈ T then f i else 0 := by
                refine Finset.sum_congr rfl fun T hT => ?_
                rw [← Finset.sum_filter]
                refine Finset.sum_congr ?_ (fun _ _ => rfl)
                ext i; simp only [Finset.mem_filter]
                exact ⟨fun hi => ⟨(Finset.mem_powersetCard.mp hT).1 hi, hi⟩, fun h => h.2⟩
            _ = ∑ i ∈ Skx, ∑ T ∈ Skx.powersetCard r, if i ∈ T then f i else 0 := Finset.sum_comm
            _ = ∑ i ∈ Skx, ((q - 2).choose (r - 1) : ℝ) * f i := by
                refine Finset.sum_congr rfl fun i hi => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hmem_cnt i hi]
            _ = ((q - 2).choose (r - 1) : ℝ) * ∑ i ∈ Skx, f i := (Finset.mul_sum _ _ _).symm
        rw [hswap_Skx (fun i => (excess (B i) : ℝ)), Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_powersetCard, hSkx_card, nsmul_eq_mul,
          hswap_Skx (fun i => ((B i \ P).card : ℝ))] at hsum_over_T
        -- Also ∑_{i ∈ Skx} |B i \ P| = (m - h) - |Hkx \ P|!
        have hsum_BiP : (∑ i ∈ Skx, ((B i \ P).card : ℝ)) =
            ((m - h : ℕ) : ℝ) - ((Hkx p.1 p.2 \ P).card : ℝ) := by
          have hpair_disj : (Skx : Set (Fin m)).PairwiseDisjoint (fun i => B i \ P) := fun i hi j hj hij =>
            Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset (hB_disj i hi j hj hij)
          have hbiU_eq : Skx.biUnion (fun i => B i \ P) = (W \ P) \ (Hkx p.1 p.2 \ P) := by
            ext w; simp only [Finset.mem_biUnion, Finset.mem_sdiff]
            constructor
            · rintro ⟨i, hi, hwi, hwnP⟩
              have hwW := hB_subW i hwi
              have hwnH : w ∉ Hkx p.1 p.2 := by
                intro hwH
                have hc := hB_part w hwW; rw [if_pos hwH] at hc
                have : 1 ≤ (Skx.filter (fun j => w ∈ B j)).card :=
                  Finset.one_le_card.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hwi⟩⟩
                omega
              exact ⟨⟨hwW, hwnP⟩, fun h => hwnH h.1⟩
            · rintro ⟨⟨hwW, hwnP⟩, hnot⟩
              have hwnH : w ∉ Hkx p.1 p.2 := fun hwH => hnot ⟨hwH, hwnP⟩
              have hc := hB_part w hwW; rw [if_neg hwnH] at hc
              rcases Finset.card_pos.mp (by omega : 0 < (Skx.filter (fun j => w ∈ B j)).card) with ⟨i, hi⟩
              rcases Finset.mem_filter.mp hi with ⟨hiS, hwi⟩
              exact ⟨i, hiS, hwi, hwnP⟩
          have hsub_WP : Hkx p.1 p.2 \ P ⊆ W \ P := Finset.sdiff_subset_sdiff hHsub (Finset.Subset.refl P)
          have hnat : (∑ i ∈ Skx, (B i \ P).card) + (Hkx p.1 p.2 \ P).card = m - h := by
            rw [← Finset.card_biUnion hpair_disj, hbiU_eq, Finset.card_sdiff_add_card_eq_card hsub_WP,
              Finset.card_sdiff_of_subset hPsubW]
          have hcast : (∑ i ∈ Skx, ((B i \ P).card : ℝ)) + ((Hkx p.1 p.2 \ P).card : ℝ) =
              ((m - h : ℕ) : ℝ) := by rw [← Nat.cast_sum]; exact_mod_cast hnat
          linarith
        rw [hsum_BiP] at hsum_over_T
        -- Use binomial identity: (q - 1) * (q - 2).choose (r - 1) = r * (q - 1).choose r!
        have hbin_nat : (q - 1) * (q - 2).choose (r - 1) = r * (q - 1).choose r := by
          have h1 := Nat.add_one_mul_choose_eq (q - 2) (r - 1)
          have hq2' : q - 2 + 1 = q - 1 := by omega
          have hr1' : r - 1 + 1 = r := by omega
          rw [hq2', hr1'] at h1
          linarith
        have hbin : ((q - 1 : ℕ) : ℝ) * ((q - 2).choose (r - 1) : ℝ) =
            (r : ℝ) * ((q - 1).choose r : ℝ) := by exact_mod_cast hbin_nat
        have hch_pos : (0 : ℝ) < ((q - 1).choose r : ℝ) := by
          exact_mod_cast Nat.choose_pos (by omega : r ≤ q - 1)
        have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
        have hmul := mul_le_mul_of_nonneg_left hsum_over_T (le_of_lt hq1_pos)
        have hα_sum_ex : (∑ i : Fin m, αkx p.1 p.2 i * (excess (B i) : ℝ)) =
            ∑ i ∈ Skx, (excess (B i) : ℝ) := by
          simp_rw [hα_ind]
          have : ∀ i : Fin m, (if i ∈ Skx then (1 : ℝ) else 0) * (excess (B i) : ℝ) =
              if i ∈ Skx then (excess (B i) : ℝ) else 0 := fun i => by split_ifs <;> ring
          simp_rw [this, ← Finset.sum_filter]
          refine Finset.sum_congr (by ext i; simp) (fun _ _ => rfl)
        rw [hα_sum_ex]
        have hq1r : ((q - 1 : ℕ) : ℝ) - (r : ℝ) = ((q - 1 - r : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : r ≤ q - 1)]
        have hfac : ((q - 1).choose r : ℝ) * ((r : ℝ) * ∑ i ∈ Skx, (excess (B i) : ℝ)) ≤
            ((q - 1).choose r : ℝ) *
              (((q - 1 - r : ℕ) : ℝ) * ((m - h : ℕ) : ℝ) + (r : ℝ) * ((Hkx p.1 p.2 \ P).card : ℝ)) := by
          have hL : ((q - 1 : ℕ) : ℝ) * (((q - 2).choose (r - 1) : ℝ) * ∑ i ∈ Skx, (excess (B i) : ℝ)) =
              ((q - 1).choose r : ℝ) * ((r : ℝ) * ∑ i ∈ Skx, (excess (B i) : ℝ)) := by
            rw [← mul_assoc, hbin]; ring
          have hR : ((q - 1 : ℕ) : ℝ) * (((q - 1).choose r : ℝ) * ((m - h : ℕ) : ℝ) -
                ((q - 2).choose (r - 1) : ℝ) * (((m - h : ℕ) : ℝ) - ((Hkx p.1 p.2 \ P).card : ℝ))) =
              ((q - 1).choose r : ℝ) *
                (((q - 1 - r : ℕ) : ℝ) * ((m - h : ℕ) : ℝ) + (r : ℝ) * ((Hkx p.1 p.2 \ P).card : ℝ)) := by
            calc ((q - 1 : ℕ) : ℝ) * (((q - 1).choose r : ℝ) * ((m - h : ℕ) : ℝ) -
                    ((q - 2).choose (r - 1) : ℝ) * (((m - h : ℕ) : ℝ) - ((Hkx p.1 p.2 \ P).card : ℝ)))
                = ((q - 1).choose r : ℝ) * ((q - 1 : ℕ) : ℝ) * ((m - h : ℕ) : ℝ) -
                    (((q - 1 : ℕ) : ℝ) * ((q - 2).choose (r - 1) : ℝ)) * (((m - h : ℕ) : ℝ) - ((Hkx p.1 p.2 \ P).card : ℝ)) := by ring
              _ = ((q - 1).choose r : ℝ) * ((q - 1 : ℕ) : ℝ) * ((m - h : ℕ) : ℝ) -
                    ((r : ℝ) * ((q - 1).choose r : ℝ)) * (((m - h : ℕ) : ℝ) - ((Hkx p.1 p.2 \ P).card : ℝ)) := by rw [hbin]
              _ = ((q - 1).choose r : ℝ) *
                    ((((q - 1 : ℕ) : ℝ) - (r : ℝ)) * ((m - h : ℕ) : ℝ) + (r : ℝ) * ((Hkx p.1 p.2 \ P).card : ℝ)) := by ring
              _ = ((q - 1).choose r : ℝ) *
                    (((q - 1 - r : ℕ) : ℝ) * ((m - h : ℕ) : ℝ) + (r : ℝ) * ((Hkx p.1 p.2 \ P).card : ℝ)) := by rw [hq1r]
          linarith [hmul, hL, hR]
        exact le_of_mul_le_mul_left hfac hch_pos
      -- Sum hpair_ineq over all p ∈ Pairs!
      have htot_sum := Finset.sum_le_sum hpair_ineq
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, hPairs_card, nsmul_eq_mul,
        ← Finset.mul_sum, hsum_Hkx_sdiffP] at htot_sum
      have hlhs_swap : (∑ p ∈ Pairs, ∑ i : Fin m, αkx p.1 p.2 i * (excess (B i) : ℝ)) =
          ((d + 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) * (totalExcess : ℝ) := by
        rw [Finset.sum_comm]
        have h1 : ∀ i : Fin m, (∑ p ∈ Pairs, αkx p.1 p.2 i * (excess (B i) : ℝ)) =
            ((d + 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) * (excess (B i) : ℝ) := fun i => by
          rw [← Finset.sum_mul, hsum_αkx_i i]
        simp_rw [h1, ← Finset.mul_sum]
        rw [htot_eq, Nat.cast_sum]
      rw [hlhs_swap] at htot_sum
      -- Algebraic simplification at d = 1: cancel 2 * (q - 1) > 0!
      have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
      have hr_cast : (r : ℝ) * (totalExcess : ℝ) ≤ ((m - r * s : ℕ) : ℝ) * ((m - h : ℕ) : ℝ) := by
        have hm_eq : (m : ℝ) = (q : ℝ) * (s : ℝ) - 1 := by
          have : m + 1 = q * s := by omega
          have : (m : ℝ) + 1 = (q : ℝ) * (s : ℝ) := by exact_mod_cast this
          linarith
        have hq1_r : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ q)]; norm_num
        have hq1r_r : ((q - 1 - r : ℕ) : ℝ) = (q : ℝ) - 1 - (r : ℝ) := by
          rw [Nat.cast_sub (by omega : r ≤ q - 1), hq1_r]
        have hsd_r : ((s - d : ℕ) : ℝ) = (s : ℝ) - 1 := by
          rw [hd_eq1, Nat.cast_sub (by omega : 1 ≤ s)]; norm_num
        have hmrs_r : ((m - r * s : ℕ) : ℝ) = (m : ℝ) - (r : ℝ) * (s : ℝ) := by
          have hge_rs : r * s ≤ m := by
            have h1 : r * s ≤ (q - 1) * s := Nat.mul_le_mul_right s (by omega)
            omega
          rw [Nat.cast_sub hge_rs, Nat.cast_mul]
        rw [hd_eq1] at htot_sum
        push_cast at htot_sum
        have hfac : (2 * ((q - 1 : ℕ) : ℝ)) * ((r : ℝ) * (totalExcess : ℝ)) ≤
            (2 * ((q - 1 : ℕ) : ℝ)) * (((m - r * s : ℕ) : ℝ) * ((m - h : ℕ) : ℝ)) := by
          have hpol : (m : ℝ) * 2 * (((q - 1 - r : ℕ) : ℝ) * ((m - h : ℕ) : ℝ)) +
              (r : ℝ) * (((m - h : ℕ) : ℝ) * ((s - 1 : ℕ) : ℝ) * 2) =
              (2 * ((q - 1 : ℕ) : ℝ)) * (((m - r * s : ℕ) : ℝ) * ((m - h : ℕ) : ℝ)) := by
            have hs1_r : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [← hd_eq1]; exact hsd_r
            rw [hq1r_r, hs1_r, hq1_r, hmrs_r, hm_eq]; ring
          linarith
        exact le_of_mul_le_mul_left hfac (by positivity)
      exact_mod_cast hr_cast
    · -- Case q = r + 1 (arbitrary d ≥ 1): apply htest_ineq directly to each (k, x) ∈ Pairs!
      have hpair_ineq : ∀ p ∈ Pairs,
          (∑ i : Fin m, αkx p.1 p.2 i * (excess (B i) : ℝ)) ≤ ((Hkx p.1 p.2 \ P).card : ℝ) := by
        intro p hp
        have ⟨hHsub, _, _, hαnn, hαsum, hBt_α⟩ := hHkx_props p.1 p.2 (Finset.mem_sigma.mp hp).2
        have hαr : ∑ i : Fin m, αkx p.1 p.2 i = (r : ℝ) := by
          rw [hαsum, hq_eq]; simp
        exact htest_ineq (αkx p.1 p.2) (Hkx p.1 p.2) hHsub hαnn hαr hBt_α
      have htot_sum := Finset.sum_le_sum hpair_ineq
      rw [hsum_Hkx_sdiffP] at htot_sum
      have hlhs_swap : (∑ p ∈ Pairs, ∑ i : Fin m, αkx p.1 p.2 i * (excess (B i) : ℝ)) =
          ((d + 1 : ℕ) : ℝ) * (r : ℝ) * (totalExcess : ℝ) := by
        rw [Finset.sum_comm]
        have h1 : ∀ i : Fin m, (∑ p ∈ Pairs, αkx p.1 p.2 i * (excess (B i) : ℝ)) =
            ((d + 1 : ℕ) : ℝ) * (r : ℝ) * (excess (B i) : ℝ) := fun i => by
          rw [← Finset.sum_mul, hsum_αkx_i i, hq_eq]; simp
        simp_rw [h1, ← Finset.mul_sum]
        rw [htot_eq, Nat.cast_sum]
      rw [hlhs_swap] at htot_sum
      have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
      have hsd_eq : s - d = m - r * s := by
        have h1 : m + d = (r + 1) * s := by rw [← hq_eq]; omega
        have h2 : (r + 1) * s = r * s + s := by ring
        omega
      have hr_cast : (r : ℝ) * (totalExcess : ℝ) ≤ ((m - r * s : ℕ) : ℝ) * ((m - h : ℕ) : ℝ) := by
        rw [hsd_eq] at htot_sum
        have hfac : ((d + 1 : ℕ) : ℝ) * ((r : ℝ) * (totalExcess : ℝ)) ≤
            ((d + 1 : ℕ) : ℝ) * (((m - r * s : ℕ) : ℝ) * ((m - h : ℕ) : ℝ)) := by linarith
        exact le_of_mul_le_mul_left hfac hd1_pos
      exact_mod_cast hr_cast
  -- Helper: when C.card = 1, r - 2 ≤ h!
  have hh_ge_of_C1 : C.card = 1 → r - 2 ≤ h := by
    intro hC1
    rcases Finset.mem_image.mp hPmem with ⟨g, hgpriv, hPeq⟩
    have hgE := (Finset.mem_filter.mp hgpriv).1
    have hgD := (Finset.mem_filter.mp hgpriv).2
    have hge : r ≤ g.card := hmin ▸ Clutter.minEdgeSize_le_card hgE
    have hsub : g ⊆ insert u (C ∪ P) := by
      intro x hx
      by_cases hxD : x ∈ D
      · have : x ∈ g ∩ D := Finset.mem_inter.mpr ⟨hx, hxD⟩
        rw [hgD] at this; exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp this))
      · by_cases hxC : x ∈ C
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left P hxC)
        · refine Finset.mem_insert_of_mem (Finset.mem_union_right C ?_)
          rw [← hPeq]; exact Finset.mem_inter.mpr ⟨hx, Finset.mem_sdiff.mpr
            ⟨N.subset_ground g hgE hx, by simp [hxD, hxC]⟩⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le u (C ∪ P)
    have h3 := Finset.card_union_le C P
    omega
  have hcor1 : q = r + 1 → s = 3 → d = 1 → C.card = 1 →
      r * totalExcess ≤ 4 * r + 8 ∧ (9 ≤ r → totalExcess ≤ 4) := by
    intro hq1 hs3 hd1' hC1
    have hle := hexcess_bound (Or.inl hd1')
    have hm_eq : m = 3 * r + 2 := by
      have h1 : m + d = q * s := by omega
      rw [hq1, hs3, hd1'] at h1; omega
    have hh_ge := hh_ge_of_C1 hC1
    have h1 : r * totalExcess ≤ 4 * r + 8 := by
      have h2 : m - r * s = 2 := by rw [hs3, hm_eq]; omega
      have h3 : m - h ≤ 2 * r + 4 := by omega
      rw [h2] at hle; omega
    refine ⟨h1, fun hr9 => ?_⟩
    by_contra hgt
    have h5 : 5 ≤ totalExcess := by omega
    have : r * 5 ≤ r * totalExcess := Nat.mul_le_mul_left r h5
    omega
  have hcor2 : q = r + 2 → s = 2 → d = 1 → C.card = 1 →
      r * totalExcess ≤ 3 * r + 15 ∧ (16 ≤ r → totalExcess ≤ 3) := by
    intro hq2' hs2' hd1' hC1
    have hle := hexcess_bound (Or.inl hd1')
    have hm_eq : m = 2 * r + 3 := by
      have h1 : m + d = q * s := by omega
      rw [hq2', hs2', hd1'] at h1; omega
    have hh_ge := hh_ge_of_C1 hC1
    have h1 : r * totalExcess ≤ 3 * r + 15 := by
      have h2 : m - r * s = 3 := by rw [hs2', hm_eq]; omega
      have h3 : m - h ≤ r + 5 := by omega
      rw [h2] at hle; omega
    refine ⟨h1, fun hr16 => ?_⟩
    by_contra hgt
    have h4 : 4 ≤ totalExcess := by omega
    have : r * 4 ≤ r * totalExcess := Nat.mul_le_mul_left r h4
    omega
  exact ⟨hgood_le, hexcess_bound, hcor1, hcor2⟩

set_option maxHeartbeats 800000 in
private lemma nonsharp_part3a_thin3
    {r : ℕ} (hr : 3 ≤ r) {N : Clutter α}
    {D C : Finset α}
    {u : α}
    (hpart2 : ∀ L : List (Finset α),
      (∀ B₀ ∈ L, B₀ ∈ (N.minor D C).minSizeCovers) →
      L.length ≤ r →
      (∃ B₀ ∈ L, ¬ N.IsGoodCoverAt D C u B₀) →
      ∃ S ∈ N.privateOrdinaryTraces D C u,
        (∀ B₀ ∈ L, ¬ N.IsGoodCoverAt D C u B₀ → Disjoint B₀ S) ∧
        (∀ B₀ ∈ L, N.IsGoodCoverAt D C u B₀ → (B₀ ∩ S).card = 1))
    (hq1 : (N.minor D C).minEdgeSize = r + 1)
    (hs3 : (N.minor D C).tau = 3)
    (hd1' : (N.minor D C).minEdgeSize * (N.minor D C).tau - (N.minor D C).ground.card = 1) :
    let M := N.minor D C
    let badCovers := M.minSizeCovers.filter (fun B => ¬ N.IsGoodCoverAt D C u B)
    let goodCovers := M.minSizeCovers.filter (fun B => N.IsGoodCoverAt D C u B)
    let Zb := badCovers.biUnion id
    let IsForced : α → Prop := fun x => ∃ B ∈ goodCovers, B \ Zb = {x}
    (∀ B ∈ goodCovers, (B \ Zb).Nonempty) ∧
    (5 ≤ r → ∀ B ∈ goodCovers, ∀ v₁ ∈ B, ∀ v₂ ∈ B, v₁ ≠ v₂ → ¬ (IsForced v₁ ∧ IsForced v₂)) ∧
    (∀ (k : ℕ) (_ : Odd k) (cyc : ℕ → α) (badList : List (Finset α)),
      (∀ i < k, ∀ j < k, i ≠ j → cyc i ≠ cyc j) →
      (∀ B ∈ badList, B ∈ badCovers) →
      1 ≤ badList.length →
      (∀ i < k, ∃ z ∈ Zb,
        ({cyc i, cyc ((i + 1) % k), z} : Finset α) ∈ goodCovers ∧
        ∃ B ∈ badList, z ∈ B) →
      k + badList.length ≤ r → False) := by
  classical
  dsimp only
  set M := N.minor D C
  set q := M.minEdgeSize
  set s := M.tau
  set d := q * s - M.ground.card
  set badCovers := M.minSizeCovers.filter (fun B => ¬ N.IsGoodCoverAt D C u B)
  set goodCovers := M.minSizeCovers.filter (fun B => N.IsGoodCoverAt D C u B)
  set Zb := badCovers.biUnion id
  -- Helper: any finite subset X ⊆ Zb is covered by a list of badCovers of length X.card
  have hcover_Zb : ∀ X : Finset α, X ⊆ Zb →
      ∃ L : List (Finset α), L.length = X.card ∧
        (∀ B₀ ∈ L, B₀ ∈ badCovers) ∧ (∀ x ∈ X, ∃ B₀ ∈ L, x ∈ B₀) := by
    intro X hXZb
    let pick : α → Finset α := fun x =>
      if hx : x ∈ Zb then Classical.choose (Finset.mem_biUnion.mp hx) else ∅
    have hpick : ∀ x ∈ Zb, pick x ∈ badCovers ∧ x ∈ pick x := fun x hx => by
      simp only [pick, hx, ↓reduceDIte]
      exact Classical.choose_spec (Finset.mem_biUnion.mp hx)
    refine ⟨X.toList.map pick, by simp, ?_, ?_⟩
    · intro B₀ hB₀
      rcases List.mem_map.mp hB₀ with ⟨x, hx, rfl⟩
      exact (hpick x (hXZb (Finset.mem_toList.mp hx))).1
    · intro x hx
      exact ⟨pick x, List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hx, rfl⟩,
        (hpick x (hXZb hx)).2⟩
  refine ⟨?_, ?_, ?_⟩
  · -- (i) Every good triple has (B \ Zb).Nonempty
    intro B₀ hB₀
    by_contra hemp
    have hsub : B₀ ⊆ Zb := Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hemp)
    rcases Finset.mem_filter.mp hB₀ with ⟨hB₀min, hB₀good⟩
    have hB₀card : B₀.card = 3 := by
      have := (Finset.mem_filter.mp hB₀min).2
      change B₀.card = s at this; omega
    rcases hcover_Zb B₀ hsub with ⟨L, hLlen, hLbad, hLcov⟩
    have hLne : ∃ B₁ ∈ L, ¬ N.IsGoodCoverAt D C u B₁ := by
      rcases Finset.card_pos.mp (by omega : 0 < B₀.card) with ⟨x, hx⟩
      rcases hLcov x hx with ⟨B₁, hB₁L, _⟩
      exact ⟨B₁, hB₁L, (Finset.mem_filter.mp (hLbad B₁ hB₁L)).2⟩
    rcases hpart2 L (fun B₁ hB₁ => (Finset.mem_filter.mp (hLbad B₁ hB₁)).1) (by omega) hLne with
      ⟨S, hS, hSdisj, _⟩
    rcases hB₀good S hS with ⟨x, hx⟩
    rcases Finset.mem_inter.mp hx with ⟨hxB₀, hxS⟩
    rcases hLcov x hxB₀ with ⟨B₁, hB₁L, hxB₁⟩
    exact Finset.disjoint_left.mp (hSdisj B₁ hB₁L (Finset.mem_filter.mp (hLbad B₁ hB₁L)).2) hxB₁ hxS
  · -- (ii) At r ≥ 5, no good triple contains two forced vertices
    intro hr5 B₀ hB₀ v₁ hv₁ v₂ hv₂ hvne ⟨⟨B₁, hB₁, hB₁f⟩, ⟨B₂, hB₂, hB₂f⟩⟩
    rcases Finset.mem_filter.mp hB₀ with ⟨hB₀min, hB₀good⟩
    rcases Finset.mem_filter.mp hB₁ with ⟨hB₁min, hB₁good⟩
    rcases Finset.mem_filter.mp hB₂ with ⟨hB₂min, hB₂good⟩
    have hv₁B₁ : v₁ ∈ B₁ := (Finset.mem_sdiff.mp (hB₁f.symm ▸ Finset.mem_singleton_self v₁)).1
    have hv₂B₂ : v₂ ∈ B₂ := (Finset.mem_sdiff.mp (hB₂f.symm ▸ Finset.mem_singleton_self v₂)).1
    have hsub1 : B₁.erase v₁ ⊆ Zb := fun x hx => by
      by_contra hxn
      have : x ∈ B₁ \ Zb := Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hx, hxn⟩
      rw [hB₁f] at this; exact (Finset.mem_erase.mp hx).1 (Finset.mem_singleton.mp this)
    have hsub2 : B₂.erase v₂ ⊆ Zb := fun x hx => by
      by_contra hxn
      have : x ∈ B₂ \ Zb := Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hx, hxn⟩
      rw [hB₂f] at this; exact (Finset.mem_erase.mp hx).1 (Finset.mem_singleton.mp this)
    have hc1 : (B₁.erase v₁).card = 2 := by
      have h1 := (Finset.mem_filter.mp hB₁min).2; change B₁.card = s at h1
      rw [Finset.card_erase_of_mem hv₁B₁, h1, hs3]
    have hc2 : (B₂.erase v₂).card = 2 := by
      have h2 := (Finset.mem_filter.mp hB₂min).2; change B₂.card = s at h2
      rw [Finset.card_erase_of_mem hv₂B₂, h2, hs3]
    rcases hcover_Zb (B₁.erase v₁) hsub1 with ⟨L₁, hL₁len, hL₁bad, hL₁cov⟩
    rcases hcover_Zb (B₂.erase v₂) hsub2 with ⟨L₂, hL₂len, hL₂bad, hL₂cov⟩
    let L := B₀ :: (L₁ ++ L₂)
    have hLlen : L.length ≤ r := by simp [L, hL₁len, hL₂len, hc1, hc2]; omega
    have hLmem : ∀ B' ∈ L, B' ∈ M.minSizeCovers := fun B' hB' => by
      rcases List.mem_cons.mp hB' with rfl | hrest
      · exact hB₀min
      · rcases List.mem_append.mp hrest with h | h
        · exact (Finset.mem_filter.mp (hL₁bad B' h)).1
        · exact (Finset.mem_filter.mp (hL₂bad B' h)).1
    have hLbad : ∃ B' ∈ L, ¬ N.IsGoodCoverAt D C u B' := by
      rcases Finset.card_pos.mp (by omega : 0 < (B₁.erase v₁).card) with ⟨x, hx⟩
      rcases hL₁cov x hx with ⟨B', hB'1, _⟩
      exact ⟨B', List.mem_cons_of_mem _ (List.mem_append_left _ hB'1),
        (Finset.mem_filter.mp (hL₁bad B' hB'1)).2⟩
    rcases hpart2 L hLmem hLlen hLbad with ⟨S, hS, hSdisj, hSexact⟩
    -- S hits B₁ and avoids B₁.erase v₁, so v₁ ∈ S; similarly v₂ ∈ S!
    have hv₁S : v₁ ∈ S := by
      rcases hB₁good S hS with ⟨x, hx⟩
      rcases Finset.mem_inter.mp hx with ⟨hxB₁, hxS⟩
      by_cases hxv : x = v₁
      · exact hxv ▸ hxS
      · exfalso
        rcases hL₁cov x (Finset.mem_erase.mpr ⟨hxv, hxB₁⟩) with ⟨B', hB'1, hxB'⟩
        exact Finset.disjoint_left.mp (hSdisj B' (List.mem_cons_of_mem _ (List.mem_append_left _ hB'1))
          (Finset.mem_filter.mp (hL₁bad B' hB'1)).2) hxB' hxS
    have hv₂S : v₂ ∈ S := by
      rcases hB₂good S hS with ⟨x, hx⟩
      rcases Finset.mem_inter.mp hx with ⟨hxB₂, hxS⟩
      by_cases hxv : x = v₂
      · exact hxv ▸ hxS
      · exfalso
        rcases hL₂cov x (Finset.mem_erase.mpr ⟨hxv, hxB₂⟩) with ⟨B', hB'2, hxB'⟩
        exact Finset.disjoint_left.mp (hSdisj B' (List.mem_cons_of_mem _ (List.mem_append_right _ hB'2))
          (Finset.mem_filter.mp (hL₂bad B' hB'2)).2) hxB' hxS
    have hB₀ex := hSexact B₀ List.mem_cons_self hB₀good
    have hsub_pair : ({v₁, v₂} : Finset α) ⊆ B₀ ∩ S := by
      intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact Finset.mem_inter.mpr ⟨hv₁, hv₁S⟩
      · exact (Finset.mem_singleton.mp hq') ▸ Finset.mem_inter.mpr ⟨hv₂, hv₂S⟩
    have hle := Finset.card_le_card hsub_pair
    rw [Finset.card_pair hvne, hB₀ex] at hle; omega
  · -- (iii) Odd cycle avoidance
    intro k hkodd cyc badList hcyc_inj hbad_mem hbad_len htri hkc_le
    have hkpos : 0 < k := by rcases hkodd with ⟨c, hc⟩; omega
    let zf : ℕ → α := fun i =>
      if hi : i < k then Classical.choose (htri i hi) else cyc 0
    have hzf : ∀ i < k, zf i ∈ Zb ∧ ({cyc i, cyc ((i + 1) % k), zf i} : Finset α) ∈ goodCovers ∧
        ∃ B' ∈ badList, zf i ∈ B' := fun i hi => by
      simp only [zf, hi, ↓reduceDIte]; exact Classical.choose_spec (htri i hi)
    let goodList : List (Finset α) := (List.range k).map (fun i => {cyc i, cyc ((i + 1) % k), zf i})
    let L := badList ++ goodList
    have hLlen : L.length ≤ r := by simp [L, goodList]; omega
    have hLmem : ∀ B' ∈ L, B' ∈ M.minSizeCovers := fun B' hB' => by
      rcases List.mem_append.mp hB' with h | h
      · exact (Finset.mem_filter.mp (hbad_mem B' h)).1
      · rcases List.mem_map.mp h with ⟨i, hi, rfl⟩
        exact (Finset.mem_filter.mp (hzf i (List.mem_range.mp hi)).2.1).1
    have hLbad : ∃ B' ∈ L, ¬ N.IsGoodCoverAt D C u B' := by
      rcases List.exists_mem_of_length_pos (by omega : 0 < badList.length) with ⟨B', hB'⟩
      exact ⟨B', List.mem_append_left _ hB', (Finset.mem_filter.mp (hbad_mem B' hB')).2⟩
    rcases hpart2 L hLmem hLlen hLbad with ⟨S, hS, hSdisj, hSexact⟩
    -- For every i < k: zf i ∉ S, and ({cyc i, cyc ((i+1)%k), zf i} ∩ S).card = 1!
    -- Therefore cyc ((i+1)%k) ∈ S ↔ cyc i ∉ S!
    have halt : ∀ i < k, (cyc ((i + 1) % k) ∈ S ↔ cyc i ∉ S) := by
      intro i hi
      have ⟨_, hgi, ⟨B', hB'bad, hzB'⟩⟩ := hzf i hi
      have hz_nS : zf i ∉ S :=
        Finset.disjoint_left.mp (hSdisj B' (List.mem_append_left _ hB'bad)
          (Finset.mem_filter.mp (hbad_mem B' hB'bad)).2) hzB'
      have htri_mem : ({cyc i, cyc ((i + 1) % k), zf i} : Finset α) ∈ L :=
        List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
      have hex1 := hSexact _ htri_mem (Finset.mem_filter.mp hgi).2
      have hcard3 : ({cyc i, cyc ((i + 1) % k), zf i} : Finset α).card = 3 := by
        have h3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hgi).1).2
        change ({cyc i, cyc ((i + 1) % k), zf i} : Finset α).card = s at h3; omega
      have hne_c : cyc i ≠ cyc ((i + 1) % k) := by
        intro heq
        have hsub : ({cyc i, cyc ((i + 1) % k), zf i} : Finset α) ⊆ {cyc i, zf i} := by
          intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq2
          · exact Finset.mem_insert_self _ _
          · rcases Finset.mem_insert.mp hq2 with rfl | hq3
            · rw [← heq]; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem hq3
        have := Finset.card_le_card hsub
        have := Finset.card_insert_le (cyc i) {zf i}; simp at this; omega
      have hpair_eq : ({cyc i, cyc ((i + 1) % k), zf i} ∩ S) = ({cyc i, cyc ((i + 1) % k)} ∩ S) := by
        ext q; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨h1, hqS⟩ => ⟨by rcases h1 with rfl | rfl | rfl; left; rfl; right; rfl; exact False.elim (hz_nS hqS), hqS⟩,
          fun ⟨h1, hqS⟩ => ⟨by rcases h1 with rfl | rfl; left; rfl; right; left; rfl, hqS⟩⟩
      rw [hpair_eq] at hex1
      constructor
      · intro hnext hcur
        have hsub : ({cyc i, cyc ((i + 1) % k)} : Finset α) ⊆ ({cyc i, cyc ((i + 1) % k)} ∩ S) := by
          intro q hq; refine Finset.mem_inter.mpr ⟨hq, ?_⟩
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact hcur
          · exact (Finset.mem_singleton.mp hq') ▸ hnext
        have := Finset.card_le_card hsub; rw [Finset.card_pair hne_c, hex1] at this; omega
      · intro hncur
        rcases Finset.card_pos.mp (by omega : 0 < ({cyc i, cyc ((i + 1) % k)} ∩ S).card) with ⟨q, hq⟩
        rcases Finset.mem_inter.mp hq with ⟨hq2, hqS⟩
        rcases Finset.mem_insert.mp hq2 with rfl | hq'
        · exact False.elim (hncur hqS)
        · exact (Finset.mem_singleton.mp hq') ▸ hqS
    have hind : ∀ i < k, cyc i ∈ S ↔ (if Even i then cyc 0 ∈ S else cyc 0 ∉ S) := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ihi =>
        intro hlt
        have hprev := ihi (by omega)
        have hstep := halt i (by omega)
        rw [Nat.mod_eq_of_lt hlt] at hstep
        by_cases he : Even i
        · have hno : ¬ Even (i + 1) := Nat.even_add_one.not.mpr (not_not.mpr he)
          rw [if_pos he] at hprev; rw [if_neg hno, hstep, hprev]
        · have ho : Even (i + 1) := Nat.even_add_one.mpr he
          rw [if_neg he] at hprev; rw [if_pos ho, hstep, hprev, not_not]
    have hlast := hind (k - 1) (by omega)
    have heven_last : Even (k - 1) := by rcases hkodd with ⟨c, hc⟩; exact ⟨c, by omega⟩
    rw [if_pos heven_last] at hlast
    have hwrap := halt (k - 1) (by omega)
    have hmod0 : (k - 1 + 1) % k = 0 := by
      have : k - 1 + 1 = k := by omega
      rw [this, Nat.mod_self]
    rw [hmod0] at hwrap
    tauto

set_option maxHeartbeats 800000 in
private lemma nonsharp_part3b_wider
    {r : ℕ} (hr : 3 ≤ r) {N : Clutter α}
    {D C : Finset α}
    (hMleh : (N.minor D C).HasLehmanCore)
    (hMq : r + 1 ≤ (N.minor D C).minEdgeSize)
    {u : α}
    {P : Finset α} (hPmem : P ∈ N.privateOrdinaryTraces D C u)
    (hPmin : P.card = N.minPrivateTraceSize D C u) (hPh : P.card ≤ r - 1)
    (hcor2 : (N.minor D C).minEdgeSize = r + 2 → (N.minor D C).tau = 2 →
      (N.minor D C).minEdgeSize * (N.minor D C).tau - (N.minor D C).ground.card = 1 →
      C.card = 1 →
      r * (∑ B ∈ (N.minor D C).minSizeCovers, ((B ∩ P).card - if N.IsGoodCoverAt D C u B then 1 else 0)) ≤ 3 * r + 15 ∧
      (16 ≤ r → (∑ B ∈ (N.minor D C).minSizeCovers, ((B ∩ P).card - if N.IsGoodCoverAt D C u B then 1 else 0)) ≤ 3))
    (hpart2 : ∀ L : List (Finset α),
      (∀ B₀ ∈ L, B₀ ∈ (N.minor D C).minSizeCovers) →
      L.length ≤ r →
      (∃ B₀ ∈ L, ¬ N.IsGoodCoverAt D C u B₀) →
      ∃ S ∈ N.privateOrdinaryTraces D C u,
        (∀ B₀ ∈ L, ¬ N.IsGoodCoverAt D C u B₀ → Disjoint B₀ S) ∧
        (∀ B₀ ∈ L, N.IsGoodCoverAt D C u B₀ → (B₀ ∩ S).card = 1))
    (hs2' : (N.minor D C).tau = 2)
    (hd1' : (N.minor D C).minEdgeSize * (N.minor D C).tau - (N.minor D C).ground.card = 1)
    (hm2q : (N.minor D C).ground.card = 2 * (N.minor D C).minEdgeSize - 1)
    (v : ℕ → α)
    (hper : ∀ i, v (i + (N.minor D C).ground.card) = v i)
    (hinj : Set.InjOn v (Finset.range (N.minor D C).ground.card : Set ℕ))
    (hvimg : (Finset.range (N.minor D C).ground.card).image v = (N.minor D C).ground)
    (hcovs : (N.minor D C).minSizeCovers =
      (Finset.range (N.minor D C).ground.card).image (fun i => ({v i, v (i + 1)} : Finset α))) :
    let M := N.minor D C
    let m := M.ground.card
    let q := M.minEdgeSize
    let h := P.card
    let excess : Finset α → ℕ := fun B => (B ∩ P).card - if N.IsGoodCoverAt D C u B then 1 else 0
    let totalExcess : ℕ := ∑ B ∈ M.minSizeCovers, excess B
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
        ∀ P' ∈ N.privateOrdinaryTraces D C u, P'.card = h → P' = P) := by
  classical
  dsimp only
  set M := N.minor D C
  set W := M.ground
  set m := W.card
  set q := M.minEdgeSize
  set s := M.tau
  set d := q * s - m
  set h := P.card
  set excess : Finset α → ℕ := fun B => (B ∩ P).card - if N.IsGoodCoverAt D C u B then 1 else 0
  set totalExcess : ℕ := ∑ B ∈ M.minSizeCovers, excess B
  -- Basic structural facts
  obtain ⟨hMne, hq2, hs2, hlt, hAmin_card, hBmin_card, A, B, hA, hAinj, hB, hBinj, hAB⟩ := id hMleh
  have ⟨hd1, hd_le, hm_ge, hmat⟩ := lehman_core_bounds hMleh
  have ⟨hAdeg, hBdeg, hAtBu, hABt, hBinj_vec, hBt_inj⟩ := hmat A B hA hAinj hB hBinj hAB
  have hd1_d : 1 ≤ d := hd1
  have hd_le_d : d ≤ min q s - 1 := hd_le
  have hm_ge_d : (q - 1) * s + 1 ≤ m := hm_ge
  have hlt_d : m < q * s := hlt
  have hq2_q : 2 ≤ q := hq2
  have hs2_s : 2 ≤ s := hs2
  have hMq_q : r + 1 ≤ q := hMq
  have hW_eq : W = N.ground \ (D ∪ C) := by
    ext x; simp only [W, M, Clutter.minor, Clutter.delete, Clutter.contract,
      Finset.mem_sdiff, Finset.mem_union]; tauto
  have hTne : (N.privateOrdinaryTraces D C u).Nonempty := ⟨P, hPmem⟩
  have hPsubW : P ⊆ W := by
    rcases Finset.mem_image.mp hPmem with ⟨g, _, rfl⟩; rw [hW_eq]; exact Finset.inter_subset_right
  have h_le_card : ∀ S ∈ N.privateOrdinaryTraces D C u, h ≤ S.card := by
    intro S hS
    rw [show h = N.minPrivateTraceSize D C u from hPmin]
    simp only [Clutter.minPrivateTraceSize, hTne, ↓reduceDIte]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem Finset.card hS)
  have hBimg : M.minSizeCovers = Finset.univ.image B := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro S hS; rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩; exact hB i
    · rw [Finset.card_image_of_injective _ hBinj, Finset.card_fin, hBmin_card]
  have hBsurj : ∀ B₀ ∈ M.minSizeCovers, ∃ i : Fin m, B i = B₀ := by
    intro B₀ hB₀; rw [hBimg] at hB₀; rcases Finset.mem_image.mp hB₀ with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
  have hB_card : ∀ i : Fin m, (B i).card = s := fun i => (Finset.mem_filter.mp (hB i)).2
  have hA_card : ∀ i : Fin m, (A i).card = q := fun i => (Finset.mem_filter.mp (hA i)).2
  have hB_subW : ∀ i : Fin m, B i ⊆ W := fun i =>
    Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hB i)).1).1
  have hA_subW : ∀ i : Fin m, A i ⊆ W := fun i =>
    M.subset_ground (A i) (Finset.mem_filter.mp (hA i)).1
  have hB_cov : ∀ i : Fin m, M.IsCover (B i) := fun i =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp (hB i)).1).2.1
  have htot_eq : totalExcess = ∑ i : Fin m, excess (B i) := by
    simp only [totalExcess, hBimg]
    rw [Finset.sum_image (fun i _ j _ heq => hBinj heq)]
  have hgood_le : ∀ B₀ ∈ M.minSizeCovers, (if N.IsGoodCoverAt D C u B₀ then 1 else 0) ≤ (B₀ ∩ P).card := by
    intro B₀ _
    by_cases hg : N.IsGoodCoverAt D C u B₀
    · rw [if_pos hg]; exact Finset.one_le_card.mpr (hg P hPmem)
    · rw [if_neg hg]; exact Nat.zero_le _
  have hm_pos : 0 < m := by
    rcases hMne with ⟨e, he⟩
    have hge : 2 ≤ e.card := le_trans hq2 (Clutter.minEdgeSize_le_card he)
    exact lt_of_lt_of_le (by omega) (Finset.card_le_card (M.subset_ground e he))
  have hh_le_m : h ≤ m := Finset.card_le_card hPsubW
  set E : ℕ → Finset α := fun i => {v i, v (i + 1)}
  set isGoodEdge : ℕ → Prop := fun i => N.IsGoodCoverAt D C u (E i)
  set goodCount := ((Finset.range m).filter (fun i => isGoodEdge i)).card
  have hm3 : 3 ≤ m := by omega
  have hE_per : ∀ i, E (i + m) = E i := fun i => by
    simp only [E, hper i, Nat.add_right_comm i m 1, hper (i + 1)]
  have hE_mod : ∀ i, E i = E (i % m) := fun i => by
    simp only [E, periodic_val_mod hm_pos v hper i, periodic_val_mod hm_pos v hper (i + 1)]
    have h1 : (i + 1) % m = (i % m + 1) % m := (Nat.mod_add_mod i m 1).symm
    rw [h1, ← periodic_val_mod hm_pos v hper (i % m + 1)]
  have hgood_per : ∀ i, isGoodEdge (i + m) ↔ isGoodEdge i := fun i => by
    simp only [isGoodEdge, hE_per i]
  have hE_mem : ∀ i, E i ∈ M.minSizeCovers := fun i => by
    rw [hE_mod i, hcovs]
    exact Finset.mem_image.mpr ⟨i % m, Finset.mem_range.mpr (Nat.mod_lt i hm_pos), rfl⟩
  have hE_inj : Set.InjOn E (Finset.range m : Set ℕ) := by
    have hcard : ((Finset.range m).image E).card = (Finset.range m).card := by
      rw [← hcovs, hBmin_card, Finset.card_range]
    exact Finset.injOn_of_card_image_eq hcard
  -- Double-counting: for ANY S ⊆ W, ∑ B₀ ∈ M.minSizeCovers, (B₀ ∩ S).card = 2 * S.card!
  have hdouble_S : ∀ S ⊆ W, ∑ B₀ ∈ M.minSizeCovers, (B₀ ∩ S).card = 2 * S.card := by
    intro S hSW
    rw [hBimg, Finset.sum_image (fun i _ j _ h => hBinj h)]
    calc (∑ i : Fin m, (B i ∩ S).card)
        = ∑ i : Fin m, ∑ x ∈ S, if x ∈ B i then 1 else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1; ext x; simp [Finset.mem_inter, and_comm]
      _ = ∑ x ∈ S, ∑ i : Fin m, if x ∈ B i then 1 else 0 := Finset.sum_comm
      _ = ∑ x ∈ S, 2 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, hBdeg x (hSW hx)]
          exact hs2'
      _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- (2) totalExcess + goodCount = 2 * h
  have hsum_good : ∑ B₀ ∈ M.minSizeCovers, (if N.IsGoodCoverAt D C u B₀ then 1 else 0) = goodCount := by
    rw [hcovs, Finset.sum_image (fun i hi j hj heq => hE_inj hi hj heq)]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have htot_good_2h : totalExcess + goodCount = 2 * h := by
    rw [← hdouble_S P hPsubW, ← hsum_good]
    simp only [totalExcess, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun B₀ hB₀ => ?_
    have := hgood_le B₀ hB₀
    simp only [excess]; omega
  -- (1) Even-run parity
  have heven_run : ∀ a L : ℕ, 1 ≤ L → L < m →
      ¬ isGoodEdge (a + m - 1) →
      (∀ t < L, isGoodEdge (a + t)) →
      ¬ isGoodEdge (a + L) →
      Even L := by
    intro a L hL1 hLm hprev hall hnext
    -- Bound L ≤ goodCount ≤ 2 * h ≤ 2 * r - 2!
    have hL_le_good : L ≤ goodCount := by
      let f : ℕ → ℕ := fun t => (a + t) % m
      have hf_sub : (Finset.range L).image f ⊆ (Finset.range m).filter (fun i => isGoodEdge i) := by
        intro i hi; rcases Finset.mem_image.mp hi with ⟨t, ht, rfl⟩
        rw [Finset.mem_range] at ht
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hm_pos), ?_⟩
        have : isGoodEdge ((a + t) % m) ↔ isGoodEdge (a + t) := by
          simp only [isGoodEdge, ← hE_mod]
        exact this.mpr (hall t ht)
      have hf_inj : Set.InjOn f (Finset.range L : Set ℕ) := by
        intro t₁ ht₁ t₂ ht₂ heq
        rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
        have hsub : ∀ t < m, ((a + t) + (m - a % m)) % m = t := by
          intro t ht
          have h1 : a + t + (m - a % m) = (a / m + 1) * m + t := by
            have := Nat.div_add_mod a m; have := Nat.mod_lt a hm_pos
            have hmul : (a / m + 1) * m = m * (a / m) + m := by ring
            omega
          rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ht]
        have h2 : ((a + t₁) + (m - a % m)) % m = ((a + t₂) + (m - a % m)) % m := by
          dsimp only [f] at heq
          rw [Nat.add_mod (a + t₁), Nat.add_mod (a + t₂), heq]
        rw [hsub t₁ (by omega), hsub t₂ (by omega)] at h2; exact h2
      calc L = (Finset.range L).card := (Finset.card_range L).symm
        _ = ((Finset.range L).image f).card := (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ goodCount := Finset.card_le_card hf_sub
    by_contra hnot_even
    rcases Nat.even_or_odd L with he | ⟨k, hk⟩
    · exact hnot_even he
    · have hk_le : k + 2 ≤ r := by omega
      -- List E (a + m - 1), E (a + L), and the k even-numbered good edges E (a + 2*t + 1) (t < k)!
      let L_covs : List (Finset α) :=
        E (a + m - 1) :: E (a + L) :: (List.range k).map (fun t => E (a + 2 * t + 1))
      have hLlen : L_covs.length ≤ r := by simp [L_covs]; omega
      have hLmem : ∀ B₀ ∈ L_covs, B₀ ∈ M.minSizeCovers := fun B₀ hB₀ => by
        rcases List.mem_cons.mp hB₀ with rfl | h1
        · exact hE_mem _
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hE_mem _
          · rcases List.mem_map.mp h2 with ⟨t, _, rfl⟩; exact hE_mem _
      have hLbad : ∃ B₀ ∈ L_covs, ¬ N.IsGoodCoverAt D C u B₀ :=
        ⟨E (a + m - 1), List.mem_cons_self, hprev⟩
      rcases hpart2 L_covs hLmem hLlen hLbad with ⟨S, hS, hSdisj, hSexact⟩
      have hdisj_left : Disjoint (E (a + m - 1)) S := hSdisj _ List.mem_cons_self hprev
      have hdisj_right : Disjoint (E (a + L)) S :=
        hSdisj _ (List.mem_cons_of_mem _ List.mem_cons_self) hnext
      have hva_out : v a ∉ S := by
        have : v a ∈ E (a + m - 1) := by
          have h1 : a + m - 1 + 1 = a + m := by omega
          simp only [E, h1, hper a]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        exact Finset.disjoint_left.mp hdisj_left this
      have hvaL_out : v (a + L) ∉ S :=
        Finset.disjoint_left.mp hdisj_right (Finset.mem_insert_self _ _)
      have hne_adj : ∀ i : ℕ, v i ≠ v (i + 1) := by
        intro i heq
        have hmod := (periodic_inj_iff hm_pos v hper hinj i (i + 1)).mp heq
        have h1 : (i + 1) % m = (i % m + 1) % m := (Nat.mod_add_mod i m 1).symm
        have hlt := Nat.mod_lt i hm_pos
        by_cases hlt1 : i % m + 1 < m
        · rw [h1, Nat.mod_eq_of_lt hlt1] at hmod; omega
        · have : i % m + 1 = m := by omega
          rw [h1, this, Nat.mod_self] at hmod; omega
      -- Induction: ∀ t ≤ k, v (a + 2 * t) ∉ S!
      have halt : ∀ t ≤ k, v (a + 2 * t) ∉ S := by
        intro t
        induction t with
        | zero => intro _; simpa using hva_out
        | succ t iht =>
          intro htk
          have h0 : v (a + 2 * t) ∉ S := iht (by omega)
          have hgood_2t : isGoodEdge (a + 2 * t) := hall (2 * t) (by omega)
          rcases hgood_2t S hS with ⟨x, hx⟩
          rcases Finset.mem_inter.mp hx with ⟨hxE, hxS⟩
          have h1 : v (a + 2 * t + 1) ∈ S := by
            rcases Finset.mem_insert.mp hxE with rfl | hx'
            · exact False.elim (h0 hxS)
            · exact (Finset.mem_singleton.mp hx') ▸ hxS
          have hgood_odd : isGoodEdge (a + 2 * t + 1) := by
            have : a + 2 * t + 1 = a + (2 * t + 1) := by omega
            rw [this]; exact hall (2 * t + 1) (by omega)
          have hmem_odd : E (a + 2 * t + 1) ∈ L_covs :=
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_map.mpr ⟨t, List.mem_range.mpr (by omega), rfl⟩))
          have hex1 := hSexact _ hmem_odd hgood_odd
          intro h2
          have hidx : a + 2 * (t + 1) = (a + 2 * t + 1) + 1 := by omega
          rw [hidx] at h2
          have hsub : E (a + 2 * t + 1) ⊆ E (a + 2 * t + 1) ∩ S := by
            intro q hq; refine Finset.mem_inter.mpr ⟨hq, ?_⟩
            rcases Finset.mem_insert.mp hq with rfl | hq'
            · exact h1
            · exact (Finset.mem_singleton.mp hq') ▸ h2
          have := Finset.card_le_card hsub
          rw [Finset.card_pair (hne_adj _), hex1] at this; omega
      have h2k_out : v (a + 2 * k) ∉ S := halt k (le_refl k)
      have h2k1_out : v (a + 2 * k + 1) ∉ S := by
        have : a + 2 * k + 1 = a + L := by omega
        rw [this]; exact hvaL_out
      have hgood_last : isGoodEdge (a + 2 * k) := hall (2 * k) (by omega)
      rcases hgood_last S hS with ⟨x, hx⟩
      rcases Finset.mem_inter.mp hx with ⟨hxE, hxS⟩
      rcases Finset.mem_insert.mp hxE with rfl | hx'
      · exact h2k_out hxS
      · exact h2k1_out ((Finset.mem_singleton.mp hx') ▸ hxS)
  -- (3) Even goodCount → Even totalExcess!
  have heven_good : Even goodCount := by
    have hnot_all : goodCount < m := by omega
    have hex_bad : ∃ b0 < m, ¬ isGoodEdge b0 := by
      by_contra hall; push Not at hall
      have : (Finset.range m).filter (fun i => isGoodEdge i) = Finset.range m := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]; exact hall i
      have hc : goodCount = m := by simp only [goodCount, this, Finset.card_range]
      omega
    rcases hex_bad with ⟨b0, hb0m, hb0_bad⟩
    -- Shift by b0: goodCount = ((Finset.range m).filter (fun j => isGoodEdge (b0 + j))).card
    let Pg : ℕ → Prop := fun j => isGoodEdge (b0 + j)
    have hcard_shift : goodCount = ((Finset.range m).filter Pg).card := by
      refine Finset.card_bij (fun i _ => (i + m - b0) % m) ?_ ?_ ?_
      · intro i hi
        rcases Finset.mem_filter.mp hi with ⟨him, hgi⟩
        rw [Finset.mem_range] at him
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hm_pos), ?_⟩
        simp only [Pg, isGoodEdge, hE_mod (b0 + (i + m - b0) % m)]
        have hmod_eq : (b0 + (i + m - b0) % m) % m = i := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : b0 + (i + m - b0) = i + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt him]
        rw [hmod_eq]; exact hgi
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
        have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
        have hinv : ∀ i < m, (b0 + (i + m - b0) % m) % m = i := fun i hi => by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : b0 + (i + m - b0) = i + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        have := congrArg (fun t => (b0 + t) % m) heq
        rw [hinv i₁ h1, hinv i₂ h2] at this; exact this
      · intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hjm, hgj⟩
        rw [Finset.mem_range] at hjm
        refine ⟨(b0 + j) % m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hm_pos), ?_⟩, ?_⟩
        · simp only [isGoodEdge, ← hE_mod (b0 + j)]; exact hgj
        · have hmod : ((b0 + j) % m + m - b0) % m = j := by
            by_cases hlt2 : b0 + j < m
            · rw [Nat.mod_eq_of_lt hlt2]
              have h1 : b0 + j + m - b0 = j + m := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hjm]
            · have h1 : (b0 + j) % m = b0 + j - m := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [h1]
              have h2 : b0 + j - m + m - b0 = j := by omega
              rw [h2, Nat.mod_eq_of_lt hjm]
          exact hmod
    rw [hcard_shift]
    refine even_card_of_even_runs m Pg (by simpa [Pg] using hb0_bad)
      (by simpa [Pg, hgood_per] using hb0_bad) ?_
    intro a L hL1 haLm hall hleft hright
    have hLm : L < m := by
      by_contra hge
      have ha0 : a = 0 := by omega
      exact hb0_bad (by simpa [Pg, ha0] using hall 0 (by omega))
    have ha1 : 1 ≤ a := by
      by_contra h0; have ha0 : a = 0 := by omega
      exact hb0_bad (by simpa [Pg, ha0] using hall 0 (by omega))
    have hprev_bad : ¬ isGoodEdge (b0 + a + m - 1) := by
      have h1 : b0 + a + m - 1 = (b0 + (a - 1)) + m := by omega
      rw [h1, hgood_per]
      rcases hleft with rfl | hp
      · omega
      · exact hp
    exact heven_run (b0 + a) L hL1 hLm hprev_bad
      (fun t ht => by simpa [Pg, Nat.add_assoc] using hall t ht)
      (by simpa [Pg, Nat.add_assoc] using hright)
  have heven_tot : Even totalExcess := by
    rcases heven_good with ⟨k, hk⟩
    exact ⟨h - k, by omega⟩
  -- (4) q = r + 2, |C| = 1, r ≥ 16 → totalExcess ≤ 2
  have hle2 : q = r + 2 → C.card = 1 → 16 ≤ r → totalExcess ≤ 2 := by
    intro hq2' hC1 hr16
    have h3 := (hcor2 hq2' hs2' hd1' hC1).2 hr16
    rcases heven_tot with ⟨k, hk⟩
    omega
  -- (5) q = r + 2 and ≥ 3 odd maximal bad runs → totalExcess = 0 and unique shortest trace!
  have huniq_o3 : q = r + 2 →
      ∀ (badStarts : Finset ℕ), badStarts ⊆ Finset.range m → 3 ≤ badStarts.card →
        (∀ a ∈ badStarts, ∃ b : ℕ, Odd b ∧ b < m ∧
          isGoodEdge (a + m - 1) ∧
          (∀ t < b, ¬ isGoodEdge (a + t)) ∧
          isGoodEdge (a + b)) →
        totalExcess = 0 ∧
        ∀ P' ∈ N.privateOrdinaryTraces D C u, P'.card = h → P' = P := by
    intro hq2' badStarts hBSsub hBS3 hBSspec
    have hm_eq : m = 2 * r + 3 := by omega
    rcases Finset.card_pos.mp (by omega : 0 < badStarts.card) with ⟨a₀, ha₀⟩
    have ha₀m : a₀ < m := Finset.mem_range.mp (hBSsub ha₀)
    rcases hBSspec a₀ ha₀ with ⟨b₀, hb₀odd, _, ha₀_prev, ha₀_bad_all, _⟩
    have ha₀_bad : ¬ isGoodEdge a₀ := by
      have hb₀pos : 0 < b₀ := by rcases hb₀odd with ⟨c, hc⟩; omega
      simpa using ha₀_bad_all 0 hb₀pos
    rcases cycle_run_decomp hm3 v hper hinj isGoodEdge hgood_per heven_run a₀ ha₀_bad ha₀_prev
      0 (Nat.zero_le m) (fun _ => ⟨by simpa using ha₀_bad, by simpa using ha₀_prev⟩) with
      ⟨badIdx, goodIdx, R, oddCnt, hbadLen1, hbadIdx, hgoodIdx, hRidx, hRcard_eq, hlen_eq, hodd_ge, hSchar⟩
    -- Map badStarts injectively into the counted odd maximal bad runs in [0, m) → 3 ≤ oddCnt!
    have h3_le_odd : 3 ≤ oddCnt := by
      have hbij_le : badStarts.card ≤ ((Finset.range m).filter (fun s => 0 ≤ s ∧
          ∃ b : ℕ, Odd b ∧ b < m ∧ isGoodEdge (a₀ + s + m - 1) ∧
            (∀ t < b, ¬ isGoodEdge (a₀ + s + t)) ∧ isGoodEdge (a₀ + s + b))).card := by
        refine Finset.card_le_card_of_injOn (fun a => (a + m - a₀) % m) ?_ ?_
        · intro a ha
          have ham : a < m := Finset.mem_range.mp (hBSsub ha)
          rcases hBSspec a ha with ⟨b, hbodd, hbm, hgp, hba, hge⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Nat.zero_le, true_and]
          refine ⟨Nat.mod_lt _ hm_pos, b, hbodd, hbm, ?_, ?_, ?_⟩
          · have hshift : ∀ t, isGoodEdge (a₀ + (a + m - a₀) % m + t) ↔ isGoodEdge (a + t) := by
              intro t; simp only [isGoodEdge, hE_mod (a₀ + (a + m - a₀) % m + t), hE_mod (a + t)]
              have hmod : (a₀ + (a + m - a₀) % m + t) % m = (a + t) % m := by
                rw [Nat.add_mod (a₀ + _), Nat.add_mod a₀, Nat.mod_mod, ← Nat.add_mod a₀]
                have : a₀ + (a + m - a₀) = a + m := by omega
                rw [this, Nat.add_mod_right, ← Nat.add_mod]
              rw [hmod]
            have h1 : a₀ + (a + m - a₀) % m + m - 1 = a₀ + (a + m - a₀) % m + (m - 1) := by omega
            have h2 : a + m - 1 = a + (m - 1) := by omega
            rw [h1, hshift (m - 1), ← h2]; exact hgp
          · intro t ht
            have hshift : isGoodEdge (a₀ + (a + m - a₀) % m + t) ↔ isGoodEdge (a + t) := by
              simp only [isGoodEdge, hE_mod (a₀ + (a + m - a₀) % m + t), hE_mod (a + t)]
              have hmod : (a₀ + (a + m - a₀) % m + t) % m = (a + t) % m := by
                rw [Nat.add_mod (a₀ + _), Nat.add_mod a₀, Nat.mod_mod, ← Nat.add_mod a₀]
                have : a₀ + (a + m - a₀) = a + m := by omega
                rw [this, Nat.add_mod_right, ← Nat.add_mod]
              rw [hmod]
            rw [hshift]; exact hba t ht
          · have hshift : isGoodEdge (a₀ + (a + m - a₀) % m + b) ↔ isGoodEdge (a + b) := by
              simp only [isGoodEdge, hE_mod (a₀ + (a + m - a₀) % m + b), hE_mod (a + b)]
              have hmod : (a₀ + (a + m - a₀) % m + b) % m = (a + b) % m := by
                rw [Nat.add_mod (a₀ + _), Nat.add_mod a₀, Nat.mod_mod, ← Nat.add_mod a₀]
                have : a₀ + (a + m - a₀) = a + m := by omega
                rw [this, Nat.add_mod_right, ← Nat.add_mod]
              rw [hmod]
            rw [hshift]; exact hge
        · intro a₁ ha₁ a₂ ha₂ heq
          have h1 := Finset.mem_range.mp (hBSsub ha₁)
          have h2 := Finset.mem_range.mp (hBSsub ha₂)
          have hinv : ∀ a < m, (a₀ + (a + m - a₀) % m) % m = a := fun a ha => by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have : a₀ + (a + m - a₀) = a + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
          have := congrArg (fun t => (a₀ + t) % m) heq
          rw [hinv a₁ h1, hinv a₂ h2] at this; exact this
      omega
    -- Therefore (badIdx ++ goodIdx).length ≤ r, and badIdx has length ≥ 1!
    let L_covs : List (Finset α) := (badIdx ++ goodIdx).map E
    have hLlen : L_covs.length ≤ r := by simp [L_covs]; omega
    have hLmem : ∀ B₀ ∈ L_covs, B₀ ∈ M.minSizeCovers := fun B₀ hB₀ => by
      rcases List.mem_map.mp hB₀ with ⟨i, _, rfl⟩; exact hE_mem i
    have hLbad : ∃ B₀ ∈ L_covs, ¬ N.IsGoodCoverAt D C u B₀ := by
      rcases List.exists_mem_of_length_pos (lt_of_lt_of_le Nat.zero_lt_one (hbadLen1 hm_pos)) with ⟨i0, hi0⟩
      exact ⟨E i0, List.mem_map.mpr ⟨i0, List.mem_append_left _ hi0, rfl⟩, hbadIdx i0 hi0⟩
    rcases hpart2 L_covs hLmem hLlen hLbad with ⟨S0, hS0, hS0disj, hS0exact⟩
    -- Helper: any S ∈ privateOrdinaryTraces satisfying badIdx-disjoint and goodIdx-exact equals R!
    have hRsubW : R ⊆ W := by
      intro x hx; rcases hRidx x hx with ⟨t, _, _, rfl⟩
      rw [← hvimg, periodic_val_mod hm_pos v hper]
      exact Finset.mem_image_of_mem v (Finset.mem_range.mpr (Nat.mod_lt _ hm_pos))
    have hEq_R : ∀ S ∈ N.privateOrdinaryTraces D C u,
        (∀ i ∈ badIdx, Disjoint (E i) S) →
        (∀ i ∈ goodIdx, (E i ∩ S).card = 1) →
        S = R := by
      intro S hS hSb hSg
      have hSsubW : S ⊆ W := by
        rcases Finset.mem_image.mp hS with ⟨g, _, rfl⟩; rw [hW_eq]; exact Finset.inter_subset_right
      have hiff := hSchar S
        (fun i hi => ⟨Finset.disjoint_left.mp (hSb i hi) (Finset.mem_insert_self _ _),
          Finset.disjoint_left.mp (hSb i hi) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩)
        hSg
        (fun t _ _ hgt => by
          rcases hgt S hS with ⟨x, hx⟩
          rcases Finset.mem_inter.mp hx with ⟨hxE, hxS⟩
          rcases Finset.mem_insert.mp hxE with rfl | hx'
          · exact Or.inl hxS
          · exact Or.inr ((Finset.mem_singleton.mp hx') ▸ hxS))
      ext x
      by_cases hxW : x ∈ W
      · rw [← hvimg] at hxW
        rcases Finset.mem_image.mp hxW with ⟨j, hj, rfl⟩
        rw [Finset.mem_range] at hj
        set t := (j + m - a₀) % m
        have htm : t < m := Nat.mod_lt _ hm_pos
        have hv_eq : v (a₀ + t) = v j := by
          rw [periodic_val_mod hm_pos v hper (a₀ + t), periodic_val_mod hm_pos v hper j]
          have hmod : (a₀ + (j + m - a₀) % m) % m = j % m := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have : a₀ + (j + m - a₀) = j + m := by omega
            rw [this, Nat.add_mod_right]
          rw [hmod]
        rw [← hv_eq]
        exact hiff t (Nat.zero_le t) htm
      · exact ⟨fun hx => False.elim (hxW (hSsubW hx)), fun hx => False.elim (hxW (hRsubW hx))⟩
    have hS0_eq_R : S0 = R := hEq_R S0 hS0
      (fun i hi => hS0disj (E i) (List.mem_map.mpr ⟨i, List.mem_append_left _ hi, rfl⟩) (hbadIdx i hi))
      (fun i hi => hS0exact (E i) (List.mem_map.mpr ⟨i, List.mem_append_right _ hi, rfl⟩) (hgoodIdx i hi))
    have hRmem : R ∈ N.privateOrdinaryTraces D C u := hS0_eq_R ▸ hS0
    -- Show 2 * R.card = goodCount (shifting by a₀ preserves cardinality of good edges!)
    have h2R_eq_good : 2 * R.card = goodCount := by
      rw [hRcard_eq]
      refine Finset.card_bij (fun s _ => (a₀ + s) % m) ?_ ?_ ?_
      · intro s hs
        rcases Finset.mem_filter.mp hs with ⟨hsm, _, hgs⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hm_pos), ?_⟩
        simp only [isGoodEdge, ← hE_mod (a₀ + s)]; exact hgs
      · intro s₁ hs₁ s₂ hs₂ heq
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hs₁).1
        have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hs₂).1
        have hsub : ∀ t < m, ((a₀ + t) + (m - a₀ % m)) % m = t := fun t ht => by
          have : a₀ + t + (m - a₀ % m) = (a₀ / m + 1) * m + t := by
            have := Nat.div_add_mod a₀ m; have := Nat.mod_lt a₀ hm_pos
            have hmul : (a₀ / m + 1) * m = m * (a₀ / m) + m := by ring
            omega
          rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ht]
        have h3 : ((a₀ + s₁) + (m - a₀ % m)) % m = ((a₀ + s₂) + (m - a₀ % m)) % m := by
          rw [Nat.add_mod (a₀ + s₁), Nat.add_mod (a₀ + s₂), heq]
        rw [hsub s₁ h1, hsub s₂ h2] at h3; exact h3
      · intro i hi
        rcases Finset.mem_filter.mp hi with ⟨him, hgi⟩
        rw [Finset.mem_range] at him
        refine ⟨(i + m - a₀) % m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hm_pos),
          Nat.zero_le _, ?_⟩, ?_⟩
        · simp only [isGoodEdge, hE_mod (a₀ + (i + m - a₀) % m)]
          have hmod : (a₀ + (i + m - a₀) % m) % m = i := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have : a₀ + (i + m - a₀) = i + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt him]
          rw [hmod]; exact hgi
        · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : a₀ + (i + m - a₀) = i + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt him]
    -- Since R is an actual u-private trace, h ≤ R.card, while 2 * h = totalExcess + goodCount ≥ goodCount = 2 * R.card!
    have hR_ge_h : h ≤ R.card := h_le_card R hRmem
    have htot0 : totalExcess = 0 := by omega
    -- Now for ANY P' ∈ privateOrdinaryTraces with P'.card = h:
    -- 2 * P'.card = 2 * h = goodCount = ∑_{B₀ ∈ minSizeCovers} |B₀ ∩ P'| forces
    -- Disjoint B₀ P' for all bad B₀ and |B₀ ∩ P'| = 1 for all good B₀, hence P' = R!
    have hshort_eq_R : ∀ P' ∈ N.privateOrdinaryTraces D C u, P'.card = h → P' = R := by
      intro P' hP'mem hP'card
      have hP'subW : P' ⊆ W := by
        rcases Finset.mem_image.mp hP'mem with ⟨g, _, rfl⟩; rw [hW_eq]; exact Finset.inter_subset_right
      have hsum_P' : ∑ B₀ ∈ M.minSizeCovers, (B₀ ∩ P').card = goodCount := by
        rw [hdouble_S P' hP'subW, hP'card]; omega
      have hterm_ge : ∀ B₀ ∈ M.minSizeCovers,
          (if N.IsGoodCoverAt D C u B₀ then 1 else 0) ≤ (B₀ ∩ P').card := by
        intro B₀ _
        by_cases hg : N.IsGoodCoverAt D C u B₀
        · rw [if_pos hg]; exact Finset.one_le_card.mpr (hg P' hP'mem)
        · rw [if_neg hg]; exact Nat.zero_le _
      have hterm_eq : ∀ B₀ ∈ M.minSizeCovers,
          (B₀ ∩ P').card = if N.IsGoodCoverAt D C u B₀ then 1 else 0 := by
        intro B₀ hB₀
        by_contra hne
        have hlt := lt_of_le_of_ne (hterm_ge B₀ hB₀) (Ne.symm hne)
        have hsum_lt := Finset.sum_lt_sum hterm_ge ⟨B₀, hB₀, hlt⟩
        rw [hsum_good, hsum_P'] at hsum_lt; omega
      refine hEq_R P' hP'mem (fun i hi => ?_) (fun i hi => ?_)
      · have h := hterm_eq (E i) (hE_mem i)
        rw [if_neg (hbadIdx i hi)] at h
        exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h)
      · have h := hterm_eq (E i) (hE_mem i)
        rw [if_pos (hgoodIdx i hi)] at h
        exact h
    exact ⟨htot0, fun P' hP'mem hP'card => (hshort_eq_R P' hP'mem hP'card).trans (hshort_eq_R P hPmem rfl).symm⟩
  exact ⟨heven_run, htot_good_2h, heven_tot, hle2, huniq_o3⟩

set_option maxHeartbeats 400000 in
/-- Theorem 5.5 (`thm:nonsharp`): All-rank nonsharp excess bound, repeated-label
avoidance/exactness theorem, thin three-cover odd-cycle avoidance, and wider odd-cycle
even-run parity / unique shortest trace theorem. -/
theorem theorem_5_5_proved (hL22 : Lemma22Poly α)
    (r : ℕ) (hr : 3 ≤ r) (N : Clutter α)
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
    ((∀ B ∈ M.minSizeCovers, (if N.IsGoodCoverAt D C u B then 1 else 0) ≤ (B ∩ P).card) ∧
      ((d = 1 ∨ q = r + 1) → r * totalExcess ≤ (m - r * s) * (m - h)) ∧
      (q = r + 1 → s = 3 → d = 1 → C.card = 1 → r * totalExcess ≤ 4 * r + 8 ∧
        (9 ≤ r → totalExcess ≤ 4)) ∧
      (q = r + 2 → s = 2 → d = 1 → C.card = 1 → r * totalExcess ≤ 3 * r + 15 ∧
        (16 ≤ r → totalExcess ≤ 3))) ∧
    (∀ L : List (Finset α),
      (∀ B ∈ L, B ∈ M.minSizeCovers) →
      L.length ≤ r →
      (∃ B ∈ L, ¬ N.IsGoodCoverAt D C u B) →
      ∃ S ∈ N.privateOrdinaryTraces D C u,
        (∀ B ∈ L, ¬ N.IsGoodCoverAt D C u B → Disjoint B S) ∧
        (∀ B ∈ L, N.IsGoodCoverAt D C u B → (B ∩ S).card = 1)) ∧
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
            ∀ P' ∈ N.privateOrdinaryTraces D C u, P'.card = h → P' = P)) := by
  classical
  dsimp only
  have hpart1 := nonsharp_part1_excess hL22 hr hmm hmin hD hC hDC hD2 hMleh hMq hu hPmem hPmin hPh
  have hpart2 := nonsharp_part2_rep_label hL22 hr hmm hmin hD hC hDC hD2 hMleh hMq hu ⟨P, hPmem⟩
  have hpart3a := fun hq1 hs3 hd1' => nonsharp_part3a_thin3 hr hpart2 hq1 hs3 hd1'
  have hpart3b := fun hs2' hd1' hm2q v hper hinj hvimg hcovs =>
    nonsharp_part3b_wider hr hMleh hMq hPmem hPmin hPh hpart1.2.2.2 hpart2 hs2' hd1' hm2q v hper hinj hvimg hcovs
  exact ⟨hpart1, hpart2, hpart3a, hpart3b⟩

end Proofs

end DingClutter
