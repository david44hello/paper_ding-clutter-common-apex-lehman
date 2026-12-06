/-
Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import DingClutter.Defs.Constructions
public import DingClutter.Proofs.Basic
public import DingClutter.Proofs.Polyhedral
public import DingClutter.Proofs.NStarCerts

/-!
# Section 3 Proofs (Part 2): The Non-mni Lehman-Core Family `N_r*` and `N_3*` Minor-Minimality

Unconditional proofs of:
- `theorem_3_3_NStar_family_proved` (`thm:Nrstar`),
- `proposition_3_4_N3star_minor_minimal_proved` (`prop:N3star-minimal`).
-/

@[expose] public section

open scoped BigOperators

namespace DingClutter

namespace Clutter

/-! ## General Circulant `C_m^k` Infrastructure -/

/-- The `i`-th cyclic `k`-interval `{(i + t) % m : 0 ≤ t < k}` on `Finset.range m`. -/
def circEdge (m k i : ℕ) : Finset ℕ :=
  (Finset.range k).image (fun t => (i + t) % m)

lemma circulantEdges_eq_image (m k : ℕ) :
    circulantEdges m k = (Finset.range m).image (circEdge m k) := rfl

lemma mem_circEdge_iff {m k i x : ℕ} (hm : 0 < m) (hkm : k ≤ m) (hi : i < m) :
    x ∈ circEdge m k i ↔ x < m ∧ (x + m - i) % m < k := by
  simp only [circEdge, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨t, htk, rfl⟩
    refine ⟨Nat.mod_lt _ hm, ?_⟩
    have hlt : t < m := lt_of_lt_of_le htk hkm
    by_cases hsum : i + t < m
    · rw [Nat.mod_eq_of_lt hsum]
      have h1 : i + t + m - i = m + t := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
      exact htk
    · have hmod : (i + t) % m = i + t - m := by
        rw [Nat.mod_eq_sub_mod (by omega : m ≤ i + t), Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have h3 : i + t - m + m - i = t := by omega
      rw [h3, Nat.mod_eq_of_lt hlt]
      exact htk
  · rintro ⟨hxm, hdist⟩
    refine ⟨(x + m - i) % m, hdist, ?_⟩
    by_cases hix : i ≤ x
    · have hmod : (x + m - i) % m = x - i := by
        have h1 : x + m - i = m + (x - i) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have h2 : i + (x - i) = x := by omega
      rw [h2, Nat.mod_eq_of_lt hxm]
    · have hmod : (x + m - i) % m = x + m - i := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have h2 : i + (x + m - i) = m + x := by omega
      rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt hxm]

lemma circEdge_subset_range (m k i : ℕ) (hm : 0 < m) :
    circEdge m k i ⊆ Finset.range m := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
  exact Finset.mem_range.mpr (Nat.mod_lt _ hm)

lemma circEdge_card {m k i : ℕ} (hkm : k ≤ m) :
    (circEdge m k i).card = k := by
  unfold circEdge
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_range k
  · intro t₁ ht₁ t₂ ht₂ hEq
    have h1 : t₁ < k := Finset.mem_range.mp (Finset.mem_coe.mp ht₁)
    have h2 : t₂ < k := Finset.mem_range.mp (Finset.mem_coe.mp ht₂)
    have hmod : (i + t₁) % m = (i + t₂) % m := hEq
    have hq : (i + t₁) / m = (i + t₂) / m := by
      have d1 := Nat.div_add_mod (i + t₁) m
      have d2 := Nat.div_add_mod (i + t₂) m
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : m * ((i + t₁) / m + 1) ≤ m * ((i + t₂) / m) :=
          Nat.mul_le_mul_left m hlt
        rw [Nat.mul_add, mul_one] at this
        omega
      · have : m * ((i + t₂) / m + 1) ≤ m * ((i + t₁) / m) :=
          Nat.mul_le_mul_left m hgt
        rw [Nat.mul_add, mul_one] at this
        omega
    have d1 := Nat.div_add_mod (i + t₁) m
    have d2 := Nat.div_add_mod (i + t₂) m
    rw [hq, hmod] at d1
    omega

lemma circEdge_inj {m k i j : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) (hi : i < m) (hj : j < m)
    (hEq : circEdge m k i = circEdge m k j) : i = j := by
  have hm : 0 < m := by omega
  have hi_mem : i ∈ circEdge m k i := by
    rw [mem_circEdge_iff hm (le_of_lt hkm) hi]
    refine ⟨hi, ?_⟩
    have h1 : i + m - i = m := by omega
    rw [h1, Nat.mod_self]
    omega
  have hi_in_j : i ∈ circEdge m k j := hEq ▸ hi_mem
  have hpred_not_i : (i + m - 1) % m ∉ circEdge m k i := by
    rw [mem_circEdge_iff hm (le_of_lt hkm) hi]
    intro ⟨_, hlt⟩
    have hdist : ((i + m - 1) % m + m - i) % m = m - 1 := by
      by_cases hi0 : i = 0
      · subst hi0
        have h1 : (0 + m - 1) % m = m - 1 := by
          have : 0 + m - 1 = m - 1 := by omega
          rw [this, Nat.mod_eq_of_lt (show m - 1 < m by omega)]
        rw [h1]
        have h2 : m - 1 + m - 0 = m + (m - 1) := by omega
        rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (show m - 1 < m by omega)]
      · have h1 : (i + m - 1) % m = i - 1 := by
          have : i + m - 1 = m + (i - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [h1]
        have h2 : i - 1 + m - i = m - 1 := by omega
        rw [h2, Nat.mod_eq_of_lt (by omega)]
    rw [hdist] at hlt
    omega
  have hpred_not_j : (i + m - 1) % m ∉ circEdge m k j := hEq ▸ hpred_not_i
  rw [mem_circEdge_iff hm (le_of_lt hkm) hj] at hi_in_j
  by_contra hij
  have hd_pos : 1 ≤ (i + m - j) % m := by
    by_contra h0
    have hzero : (i + m - j) % m = 0 := by omega
    by_cases hji : j ≤ i
    · have h1 : i + m - j = m + (i - j) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hzero
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hzero
      omega
  apply hpred_not_j
  rw [mem_circEdge_iff hm (le_of_lt hkm) hj]
  refine ⟨Nat.mod_lt _ hm, ?_⟩
  have hd_pred : ((i + m - 1) % m + m - j) % m = (i + m - j) % m - 1 := by
    by_cases hi0 : i = 0
    · subst hi0
      have h1 : (0 + m - 1) % m = m - 1 := by
        have : 0 + m - 1 = m - 1 := by omega
        rw [this, Nat.mod_eq_of_lt (show m - 1 < m by omega)]
      rw [h1]
      have hjpos : 1 ≤ j := by omega
      have hL : (m - 1 + m - j) % m = m - 1 - j := by
        have h2 : m - 1 + m - j = m + (m - 1 - j) := by omega
        rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hR : (0 + m - j) % m = m - j := by
        have h3 : 0 + m - j = m - j := by omega
        rw [h3, Nat.mod_eq_of_lt (by omega)]
      rw [hL, hR]; omega
    · have h1 : (i + m - 1) % m = i - 1 := by
        have : i + m - 1 = m + (i - 1) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      by_cases hji : j ≤ i - 1
      · have hL : (i - 1 + m - j) % m = i - 1 - j := by
          have : i - 1 + m - j = m + (i - 1 - j) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hR : (i + m - j) % m = i - j := by
          have : i + m - j = m + (i - j) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hL, hR]; omega
      · have hL : (i - 1 + m - j) % m = i - 1 + m - j := Nat.mod_eq_of_lt (by omega)
        have hji' : i < j := by omega
        have hR : (i + m - j) % m = i + m - j := Nat.mod_eq_of_lt (by omega)
        rw [hL, hR]; omega
  rw [hd_pred]
  omega

lemma circulant_edges_eq {m k : ℕ} (hm : 0 < m) (hkm : k ≤ m) :
    (circulant m k).edges = circulantEdges m k := by
  apply ofMinimal_edges_eq
  · intro e he
    rw [circulantEdges_eq_image] at he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact circEdge_subset_range m k i hm
  · intro e₁ he₁ e₂ he₂ hsub
    rw [circulantEdges_eq_image] at he₁ he₂
    rcases Finset.mem_image.mp he₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨i₂, _, rfl⟩
    have hc1 : (circEdge m k i₁).card = k := circEdge_card hkm
    have hc2 : (circEdge m k i₂).card = k := circEdge_card hkm
    exact Finset.eq_of_subset_of_card_le hsub (by omega)

lemma circEdge_double_count {m k : ℕ} (hkm : k ≤ m) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range m, ∑ v ∈ circEdge m k i, f v = k * ∑ v ∈ Finset.range m, f v := by
  by_cases hm : m = 0
  · subst hm; simp
  have hm_pos : 0 < m := by omega
  have h1 : ∑ i ∈ Finset.range m, ∑ v ∈ circEdge m k i, f v =
      ∑ i ∈ Finset.range m, ∑ v ∈ Finset.range m, if v ∈ circEdge m k i then f v else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_filter]
    have hfil : (Finset.range m).filter (· ∈ circEdge m k i) = circEdge m k i := by
      ext v
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨circEdge_subset_range m k i hm_pos h, h⟩⟩
    rw [hfil]
  rw [h1, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  have hvm : v < m := Finset.mem_range.mp hv
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  congr 1
  have hset : (Finset.range m).filter (fun i => v ∈ circEdge m k i) =
      (Finset.range k).image (fun t => (v + m - t) % m) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨him, hmem⟩
      rw [mem_circEdge_iff hm_pos hkm him] at hmem
      refine ⟨(v + m - i) % m, hmem.2, ?_⟩
      by_cases hiv : i ≤ v
      · have hmod : (v + m - i) % m = v - i := by
          have h2 : v + m - i = m + (v - i) := by omega
          rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have h3 : v + m - (v - i) = m + i := by omega
        rw [h3, Nat.add_mod_left, Nat.mod_eq_of_lt him]
      · have hmod : (v + m - i) % m = v + m - i := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have h3 : v + m - (v + m - i) = i := by omega
        rw [h3, Nat.mod_eq_of_lt him]
    · rintro ⟨t, htk, rfl⟩
      refine ⟨Nat.mod_lt _ hm_pos, ?_⟩
      rw [mem_circEdge_iff hm_pos hkm (Nat.mod_lt _ hm_pos)]
      refine ⟨hvm, ?_⟩
      have htm : t < m := lt_of_lt_of_le htk hkm
      by_cases htv : t ≤ v
      · have hmod : (v + m - t) % m = v - t := by
          have h2 : v + m - t = m + (v - t) := by omega
          rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have h3 : v + m - (v - t) = m + t := by omega
        rw [h3, Nat.add_mod_left, Nat.mod_eq_of_lt htm]
        exact htk
      · have hmod : (v + m - t) % m = v + m - t := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have h3 : v + m - (v + m - t) = t := by omega
        rw [h3, Nat.mod_eq_of_lt htm]
        exact htk
  rw [hset, Finset.card_image_of_injOn]
  · exact Finset.card_range k
  · intro t₁ ht₁ t₂ ht₂ hEq
    dsimp only at hEq
    have h1' : t₁ < m := lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_coe.mp ht₁)) hkm
    have h2' : t₂ < m := lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_coe.mp ht₂)) hkm
    by_cases hv1 : t₁ ≤ v <;> by_cases hv2 : t₂ ≤ v
    · have e1 : (v + m - t₁) % m = v - t₁ := by
        have : v + m - t₁ = m + (v - t₁) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have e2 : (v + m - t₂) % m = v - t₂ := by
        have : v + m - t₂ = m + (v - t₂) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [e1, e2] at hEq; omega
    · have e1 : (v + m - t₁) % m = v - t₁ := by
        have : v + m - t₁ = m + (v - t₁) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have e2 : (v + m - t₂) % m = v + m - t₂ := Nat.mod_eq_of_lt (by omega)
      rw [e1, e2] at hEq; omega
    · have e1 : (v + m - t₁) % m = v + m - t₁ := Nat.mod_eq_of_lt (by omega)
      have e2 : (v + m - t₂) % m = v - t₂ := by
        have : v + m - t₂ = m + (v - t₂) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [e1, e2] at hEq; omega
    · have e1 : (v + m - t₁) % m = v + m - t₁ := Nat.mod_eq_of_lt (by omega)
      have e2 : (v + m - t₂) % m = v + m - t₂ := Nat.mod_eq_of_lt (by omega)
      rw [e1, e2] at hEq; omega

/-! ## Basic Structure of `N_r*` (`r ≥ 3`) -/

lemma nStarOrder_eq {r : ℕ} (hr : 3 ≤ r) :
    nStarOrder r = r * (2 * r - 1) - 1 := by
  rcases Nat.exists_eq_add_of_le hr with ⟨k, rfl⟩
  unfold nStarOrder
  have h1 : 3 + k - 1 = 2 + k := by omega
  have h2 : 2 * (3 + k) - 1 = 5 + 2 * k := by omega
  rw [h1, h2]
  have h3 : (2 + k) * (2 * (3 + k) + 1) + 1 = (3 + k) * (5 + 2 * k) := by ring
  omega

lemma nStarOrder_pos {r : ℕ} (hr : 3 ≤ r) : 0 < nStarOrder r := by
  rcases Nat.exists_eq_add_of_le hr with ⟨k, rfl⟩
  unfold nStarOrder
  have : 3 + k - 1 = 2 + k := by omega
  rw [this]; nlinarith

lemma r_lt_nStarOrder {r : ℕ} (hr : 3 ≤ r) : r < nStarOrder r := by
  rcases Nat.exists_eq_add_of_le hr with ⟨k, rfl⟩
  unfold nStarOrder
  have : 3 + k - 1 = 2 + k := by omega
  rw [this]; nlinarith

/-- The `j`-th `(r + 1)`-edge of `N_r*` on `W_{2r+1}`. -/
def nStarWEdge (r j : ℕ) : Finset ℕ :=
  (Finset.range (r + 1)).image (fun t => (r - 1) * ((j + t) % (2 * r + 1)))

lemma nStarWEdges_eq_image (r : ℕ) :
    nStarWEdges r = (Finset.range (2 * r + 1)).image (nStarWEdge r) := rfl

lemma nStarWEdge_subset_W (r j : ℕ) : nStarWEdge r j ⊆ nStarW r := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
  exact Finset.mem_image.mpr ⟨(j + t) % (2 * r + 1),
    Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩

lemma nStarW_subset_range {r : ℕ} (hr : 3 ≤ r) : nStarW r ⊆ Finset.range (nStarOrder r) := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
  have hj' : j < 2 * r + 1 := Finset.mem_range.mp hj
  rw [Finset.mem_range]
  unfold nStarOrder
  exact Nat.mul_lt_mul_of_pos_left hj' (by omega)

lemma nStarWEdge_card {r : ℕ} (hr : 3 ≤ r) (j : ℕ) : (nStarWEdge r j).card = r + 1 := by
  have hL : 0 < r - 1 := by omega
  have h1 : nStarWEdge r j = (circEdge (2 * r + 1) (r + 1) j).image (fun u => (r - 1) * u) := by
    ext x
    simp only [nStarWEdge, circEdge, Finset.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(j + t) % (2 * r + 1), ⟨t, ht, rfl⟩, rfl⟩
    · rintro ⟨u, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t, ht, rfl⟩
  rw [h1, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hL h)]
  exact circEdge_card (by omega)

lemma circEdge_not_subset_nStarW {r : ℕ} (hr : 3 ≤ r) (i : ℕ) :
    ¬ circEdge (nStarOrder r) r i ⊆ nStarW r := by
  intro hsub
  have h0 : i % nStarOrder r ∈ nStarW r :=
    hsub (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩)
  have h1 : (i + 1) % nStarOrder r ∈ nStarW r :=
    hsub (Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩)
  rcases Finset.mem_image.mp h0 with ⟨j₀, _, hj₀⟩
  rcases Finset.mem_image.mp h1 with ⟨j₁, _, hj₁⟩
  have hdiv_n : (r - 1) ∣ nStarOrder r := ⟨2 * r + 1, rfl⟩
  have hdiv0 : (r - 1) ∣ i := by
    have hm : (r - 1) ∣ i % nStarOrder r := ⟨j₀, hj₀.symm⟩
    have hq := Nat.div_add_mod i (nStarOrder r)
    rw [← hq]
    exact dvd_add (dvd_mul_of_dvd_left hdiv_n _) hm
  have hdiv1 : (r - 1) ∣ (i + 1) := by
    have hm : (r - 1) ∣ (i + 1) % nStarOrder r := ⟨j₁, hj₁.symm⟩
    have hq := Nat.div_add_mod (i + 1) (nStarOrder r)
    rw [← hq]
    exact dvd_add (dvd_mul_of_dvd_left hdiv_n _) hm
  have hdiv_one : (r - 1) ∣ 1 := (Nat.dvd_add_right hdiv0).mp hdiv1
  have hle1 : r - 1 ≤ 1 := Nat.le_of_dvd (by omega) hdiv_one
  omega

lemma NStar_edges_eq {r : ℕ} (hr : 3 ≤ r) : (NStar r).edges = NStarEdges r := by
  have hn : 0 < nStarOrder r := nStarOrder_pos hr
  have hrn : r ≤ nStarOrder r := le_of_lt (r_lt_nStarOrder hr)
  apply ofMinimal_edges_eq
  · intro e he
    rw [NStarEdges, circulantEdges_eq_image, nStarWEdges_eq_image] at he
    rcases Finset.mem_union.mp he with he1 | he2
    · rcases Finset.mem_image.mp he1 with ⟨i, _, rfl⟩
      exact circEdge_subset_range (nStarOrder r) r i hn
    · rcases Finset.mem_image.mp he2 with ⟨j, _, rfl⟩
      exact (nStarWEdge_subset_W r j).trans (nStarW_subset_range hr)
  · intro e₁ he₁ e₂ he₂ hsub
    rw [NStarEdges, circulantEdges_eq_image, nStarWEdges_eq_image] at he₁ he₂
    rcases Finset.mem_union.mp he₁ with h1 | h1 <;>
    rcases Finset.mem_union.mp he₂ with h2 | h2
    · rcases Finset.mem_image.mp h1 with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨i₂, _, rfl⟩
      exact Finset.eq_of_subset_of_card_le hsub (by rw [circEdge_card hrn, circEdge_card hrn])
    · rcases Finset.mem_image.mp h1 with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨j₂, _, rfl⟩
      exact absurd (hsub.trans (nStarWEdge_subset_W r j₂)) (circEdge_not_subset_nStarW hr i₁)
    · rcases Finset.mem_image.mp h1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨i₂, _, rfl⟩
      have hle := Finset.card_le_card hsub
      rw [nStarWEdge_card hr j₁, circEdge_card hrn] at hle
      omega
    · rcases Finset.mem_image.mp h1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨j₂, _, rfl⟩
      exact Finset.eq_of_subset_of_card_le hsub (by rw [nStarWEdge_card hr j₁, nStarWEdge_card hr j₂])

lemma NStar_minEdgeSize {r : ℕ} (hr : 3 ≤ r) :
    (NStar r).minEdgeSize = r ∧ (NStar r).minEdges = circulantEdges (nStarOrder r) r := by
  have hE := NStar_edges_eq hr
  have hrn : r ≤ nStarOrder r := le_of_lt (r_lt_nStarOrder hr)
  have hmin : (NStar r).minEdgeSize = r := by
    apply le_antisymm
    · have h0 : circEdge (nStarOrder r) r 0 ∈ (NStar r).edges := by
        rw [hE, NStarEdges, circulantEdges_eq_image]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨0, Finset.mem_range.mpr (nStarOrder_pos hr), rfl⟩)
      exact (minEdgeSize_le h0).trans (le_of_eq (circEdge_card hrn))
    · have hne : (NStar r).edges.Nonempty := ⟨circEdge (nStarOrder r) r 0, by
        rw [hE, NStarEdges, circulantEdges_eq_image]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨0, Finset.mem_range.mpr (nStarOrder_pos hr), rfl⟩)⟩
      rcases exists_mem_minEdges hne with ⟨e, he, hec⟩
      have he' : e ∈ NStarEdges r := hE ▸ (Finset.mem_filter.mp he).1
      rw [NStarEdges, circulantEdges_eq_image, nStarWEdges_eq_image] at he'
      rcases Finset.mem_union.mp he' with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
        have hc := circEdge_card (i := i) hrn
        omega
      · rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
        have hc := nStarWEdge_card hr j
        omega
  refine ⟨hmin, ?_⟩
  ext e
  simp only [minEdges, Finset.mem_filter, hE, hmin, NStarEdges, Finset.mem_union]
  constructor
  · rintro ⟨h1 | h2, hcard⟩
    · exact h1
    · rw [nStarWEdges_eq_image] at h2
      rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
      have hc := nStarWEdge_card hr j
      omega
  · intro h1
    refine ⟨Or.inl h1, ?_⟩
    rw [circulantEdges_eq_image] at h1
    rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
    exact circEdge_card hrn

/-! ## Core Covers and Lehman Core Property of `N_r*` -/

/-- The `j`-th core cover `B'_j = {(j + r - 1 + r t) % n : 0 ≤ t < 2r - 1}` of `N_r*`,
aligned so that `(A_i ∩ B'_j).card = 1 + (if i = j then 1 else 0)`. -/
def nStarCover (r j : ℕ) : Finset ℕ :=
  (Finset.range (2 * r - 1)).image (fun t => (j + (r - 1) + r * t) % nStarOrder r)

lemma nStarCover_subset_range {r : ℕ} (hr : 3 ≤ r) (j : ℕ) :
    nStarCover r j ⊆ Finset.range (nStarOrder r) := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
  exact Finset.mem_range.mpr (Nat.mod_lt _ (nStarOrder_pos hr))

lemma nStarCover_card {r : ℕ} (hr : 3 ≤ r) (j : ℕ) :
    (nStarCover r j).card = 2 * r - 1 := by
  have hn_eq := nStarOrder_eq hr
  unfold nStarCover
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_range (2 * r - 1)
  · intro t₁ ht₁ t₂ ht₂ hEq
    have h1 : t₁ < 2 * r - 1 := Finset.mem_range.mp (Finset.mem_coe.mp ht₁)
    have h2 : t₂ < 2 * r - 1 := Finset.mem_range.mp (Finset.mem_coe.mp ht₂)
    set n := nStarOrder r
    have hdiff_lt : ∀ a b : ℕ, a < b → b < 2 * r - 1 → r * (b - a) < n := by
      intro a b hab hb
      have : b - a ≤ 2 * r - 2 := by omega
      have hmul : r * (b - a) ≤ r * (2 * r - 2) := Nat.mul_le_mul_left r this
      have hprod : r * (2 * r - 2) + r = r * (2 * r - 1) := by
        have : (2 * r - 2) + 1 = 2 * r - 1 := by omega
        calc r * (2 * r - 2) + r = r * ((2 * r - 2) + 1) := by ring
          _ = r * (2 * r - 1) := by rw [this]
      omega
    have hcontra : ∀ a b : ℕ, a < b → b < 2 * r - 1 →
        (j + (r - 1) + r * a) % n ≠ (j + (r - 1) + r * b) % n := by
      intro a b hab hb hmod
      have hdlt := hdiff_lt a b hab hb
      have hsub : j + (r - 1) + r * b = (j + (r - 1) + r * a) + r * (b - a) := by
        have : r * b = r * a + r * (b - a) := by
          rw [← Nat.mul_add, Nat.add_sub_of_le (le_of_lt hab)]
        omega
      have hd1 := Nat.div_add_mod (j + (r - 1) + r * a) n
      have hd2 := Nat.div_add_mod (j + (r - 1) + r * b) n
      have hq : n * ((j + (r - 1) + r * b) / n - (j + (r - 1) + r * a) / n) = r * (b - a) := by
        rw [Nat.mul_sub_left_distrib]
        omega
      have hqpos : 1 ≤ (j + (r - 1) + r * b) / n - (j + (r - 1) + r * a) / n := by
        by_contra h0
        have : (j + (r - 1) + r * b) / n - (j + (r - 1) + r * a) / n = 0 := by omega
        rw [this, mul_zero] at hq
        have : 1 ≤ r * (b - a) := Nat.mul_pos (by omega) (by omega)
        omega
      have : n ≤ r * (b - a) := by
        calc n = n * 1 := (mul_one n).symm
          _ ≤ n * ((j + (r - 1) + r * b) / n - (j + (r - 1) + r * a) / n) :=
              Nat.mul_le_mul_left n hqpos
          _ = r * (b - a) := hq
      omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcontra t₁ t₂ hlt h2 hEq
    · exact hcontra t₂ t₁ hgt h1 hEq.symm

/-- Exact intersection cardinality `|A_i ∩ B'_j| = 1 + δ_{i, j}` for `i, j < n`. -/
lemma circEdge_inter_nStarCover_card {r i j : ℕ} (hr : 3 ≤ r)
    (hi : i < nStarOrder r) (hj : j < nStarOrder r) :
    (circEdge (nStarOrder r) r i ∩ nStarCover r j).card = 1 + if i = j then 1 else 0 := by
  set n := nStarOrder r
  have hn_pos : 0 < n := nStarOrder_pos hr
  have hn_eq : n = r * (2 * r - 1) - 1 := nStarOrder_eq hr
  have hrn : r ≤ n := le_of_lt (r_lt_nStarOrder hr)
  let u : ℕ := (j + (r - 1) + n - i) % n
  have hu_lt : u < n := Nat.mod_lt _ hn_pos
  have hshift : ∀ t : ℕ, ((j + (r - 1) + r * t) % n + n - i) % n = (u + r * t) % n := by
    intro t
    have h1 : ((j + (r - 1) + r * t) % n + n - i) % n =
        ((j + (r - 1) + r * t) + n - i) % n := by
      have hlt1 : i ≤ (j + (r - 1) + r * t) % n + n := by omega
      have hlt2 : i ≤ (j + (r - 1) + r * t) + n := by omega
      have hmod : ((j + (r - 1) + r * t) % n + n - i + i) % n =
          ((j + (r - 1) + r * t) + n - i + i) % n := by
        rw [Nat.sub_add_cancel hlt1, Nat.sub_add_cancel hlt2, Nat.add_mod_right, Nat.add_mod_right,
            Nat.mod_mod]
      have hcancel : ∀ a b : ℕ, (a + i) % n = (b + i) % n → a % n = b % n := by
        intro a b hab
        have hstep : ((a + i) + (n - i)) % n = ((b + i) + (n - i)) % n := by
          rw [Nat.add_mod, hab, ← Nat.add_mod]
        have ha : (a + i) + (n - i) = a + n := by omega
        have hb : (b + i) + (n - i) = b + n := by omega
        rw [ha, hb, Nat.add_mod_right, Nat.add_mod_right] at hstep
        exact hstep
      exact hcancel _ _ hmod
    have h2 : (j + (r - 1) + r * t) + n - i = (j + (r - 1) + n - i) + r * t := by omega
    calc ((j + (r - 1) + r * t) % n + n - i) % n
        = ((j + (r - 1) + r * t) + n - i) % n := h1
      _ = ((j + (r - 1) + n - i) + r * t) % n := by rw [h2]
      _ = (u + r * t) % n := by simp [u, Nat.add_mod]
  let hitT : Finset ℕ := (Finset.range (2 * r - 1)).filter (fun t => (u + r * t) % n < r)
  have hinter_eq : circEdge n r i ∩ nStarCover r j =
      hitT.image (fun t => (j + (r - 1) + r * t) % n) := by
    ext x
    simp only [Finset.mem_inter, nStarCover, hitT, Finset.mem_image, Finset.mem_filter,
      Finset.mem_range]
    constructor
    · rintro ⟨hxA, t, ht, rfl⟩
      rw [mem_circEdge_iff hn_pos hrn hi] at hxA
      rw [hshift t] at hxA
      exact ⟨t, ⟨ht, hxA.2⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hlt⟩, rfl⟩
      refine ⟨?_, t, ht, rfl⟩
      rw [mem_circEdge_iff hn_pos hrn hi, hshift t]
      exact ⟨Nat.mod_lt _ hn_pos, hlt⟩
  have hinj_t : Set.InjOn (fun t => (j + (r - 1) + r * t) % n) (hitT : Set ℕ) := by
    have hinj_all : Set.InjOn (fun t => (j + (r - 1) + r * t) % n) (Finset.range (2 * r - 1) : Set ℕ) := by
      have hc := nStarCover_card hr j
      unfold nStarCover at hc
      exact (Finset.card_image_iff (f := fun t => (j + (r - 1) + r * t) % n)
        (s := Finset.range (2 * r - 1))).mp (by rw [hc, Finset.card_range])
    exact hinj_all.mono (Finset.filter_subset _ _)
  rw [hinter_eq, Finset.card_image_of_injOn hinj_t]
  have hu_eq_iff : u = r - 1 ↔ i = j := by
    dsimp only [u]
    constructor
    · intro heq
      have h1 : (j + (r - 1) + n - i) % n = (r - 1) % n := by
        rw [heq, Nat.mod_eq_of_lt (by omega)]
      by_cases hij : i ≤ j + (r - 1)
      · have h2 : j + (r - 1) + n - i = n + (j + (r - 1) - i) := by omega
        rw [h2, Nat.add_mod_left] at h1
        by_cases hlt : j + (r - 1) - i < n
        · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)] at h1
          omega
        · have hlt2 : j + (r - 1) - i - n < n := by omega
          rw [Nat.mod_eq_sub_mod (by omega : n ≤ j + (r - 1) - i),
              Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt (by omega)] at h1
          omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
        omega
    · intro hEq
      subst hEq
      have h1 : i + (r - 1) + n - i = n + (r - 1) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hprod_bound : r * (2 * r - 2) = n + 1 - r := by
    have : r * (2 * r - 2) + r = r * (2 * r - 1) := by
      have h1 : (2 * r - 2) + 1 = 2 * r - 1 := by omega
      calc r * (2 * r - 2) + r = r * ((2 * r - 2) + 1) := by ring
        _ = r * (2 * r - 1) := by rw [h1]
    omega
  by_cases hu1 : u = r - 1
  · have hij : i = j := hu_eq_iff.mp hu1
    have hhit : hitT = {0, 2 * r - 2} := by
      ext t
      simp only [hitT, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      rw [hu1]
      constructor
      · rintro ⟨ht, hlt⟩
        by_cases ht0 : t = 0
        · left; exact ht0
        · by_cases htlast : t = 2 * r - 2
          · right; exact htlast
          · exfalso
            have ht_ge1 : 1 ≤ t := by omega
            have ht_le : t ≤ 2 * r - 3 := by omega
            have hlo : r ≤ (r - 1) + r * t := by
              have : r * 1 ≤ r * t := Nat.mul_le_mul_left r ht_ge1
              omega
            have hhi : (r - 1) + r * t < n := by
              have h1 : r * t ≤ r * (2 * r - 3) := Nat.mul_le_mul_left r ht_le
              have h2 : r * (2 * r - 3) + r = r * (2 * r - 2) := by
                have : (2 * r - 3) + 1 = 2 * r - 2 := by omega
                calc r * (2 * r - 3) + r = r * ((2 * r - 3) + 1) := by ring
                  _ = r * (2 * r - 2) := by rw [this]
              omega
            rw [Nat.mod_eq_of_lt hhi] at hlt
            omega
      · rintro (rfl | rfl)
        · refine ⟨by omega, ?_⟩
          simp [Nat.mod_eq_of_lt (by omega : r - 1 < n)]
          omega
        · refine ⟨by omega, ?_⟩
          have hsum : (r - 1) + r * (2 * r - 2) = n := by omega
          rw [hsum, Nat.mod_self]
          omega
    rw [hhit, Finset.card_pair (by omega : (0 : ℕ) ≠ 2 * r - 2)]
    simp [hij]
  · have hij : i ≠ j := fun h => hu1 (hu_eq_iff.mpr h)
    simp only [hij, ↓reduceIte, add_zero]
    by_cases hu2 : u < r - 1
    · have hhit : hitT = {0} := by
        ext t
        simp only [hitT, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨ht, hlt⟩
          by_contra ht0
          have ht1 : 1 ≤ t := by omega
          have htle : t ≤ 2 * r - 2 := by omega
          have hlo : r ≤ u + r * t := by
            have : r * 1 ≤ r * t := Nat.mul_le_mul_left r ht1
            omega
          have hhi : u + r * t < n := by
            have : r * t ≤ r * (2 * r - 2) := Nat.mul_le_mul_left r htle
            omega
          rw [Nat.mod_eq_of_lt hhi] at hlt
          omega
        · rintro rfl
          refine ⟨by omega, ?_⟩
          simp [Nat.mod_eq_of_lt hu_lt]
          omega
      rw [hhit, Finset.card_singleton]
    · have hur : r ≤ u := by omega
      let t₀ : ℕ := (n - u + r - 1) / r
      have ht₀_bounds : 1 ≤ t₀ ∧ t₀ < 2 * r - 1 ∧ n ≤ u + r * t₀ ∧ u + r * t₀ < n + r := by
        have hdm : r * t₀ + (n - u + r - 1) % r = n - u + r - 1 := Nat.div_add_mod (n - u + r - 1) r
        have hmodlt : (n - u + r - 1) % r < r := Nat.mod_lt _ (by omega)
        have hnum_ge : r ≤ n - u + r - 1 := by omega
        have hnum_lt : n - u + r - 1 < r * (2 * r - 1) := by omega
        have h1 : 1 ≤ t₀ := Nat.div_pos hnum_ge (by omega)
        have h2 : t₀ < 2 * r - 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
          rw [mul_comm]; exact hnum_lt)
        refine ⟨h1, h2, by omega, by omega⟩
      have hhit : hitT = {t₀} := by
        ext t
        simp only [hitT, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨ht, hlt⟩
          have hhi2 : u + r * t < 2 * n := by
            have : r * t ≤ r * (2 * r - 2) := Nat.mul_le_mul_left r (by omega)
            omega
          by_cases hlt_n : u + r * t < n
          · rw [Nat.mod_eq_of_lt hlt_n] at hlt
            omega
          · have hmod : (u + r * t) % n = u + r * t - n := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hmod] at hlt
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt' | hgt'
            · have : r * (t + 1) ≤ r * t₀ := Nat.mul_le_mul_left r hlt'
              rw [Nat.mul_add, mul_one] at this
              omega
            · have : r * (t₀ + 1) ≤ r * t := Nat.mul_le_mul_left r hgt'
              rw [Nat.mul_add, mul_one] at this
              omega
        · rintro rfl
          refine ⟨ht₀_bounds.2.1, ?_⟩
          have hmod : (u + r * t₀) % n = u + r * t₀ - n := by
            rw [Nat.mod_eq_sub_mod ht₀_bounds.2.2.1, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          omega
      rw [hhit, Finset.card_singleton]

lemma nStarCover_hits_WEdge {r : ℕ} (hr : 3 ≤ r) (j k : ℕ) :
    (nStarCover r j ∩ nStarWEdge r k).Nonempty := by
  set L := r - 1
  set n := nStarOrder r
  have hL : 2 ≤ L := by omega
  have hn_def : n = L * (2 * r + 1) := rfl
  let a : ℕ := j + L
  let t₀ : ℕ := (L - a % L) % L
  have ht₀_lt : t₀ < L := Nat.mod_lt _ (by omega)
  let t₁ : ℕ := t₀ + L
  have ht₀_rng : t₀ < 2 * r - 1 := by omega
  have ht₁_rng : t₁ < 2 * r - 1 := by omega
  have hdiv0 : L ∣ a + r * t₀ := by
    have hr_eq : r = L + 1 := by omega
    have hsum : a + r * t₀ = L * t₀ + (a + t₀) := by rw [hr_eq]; ring
    rw [hsum]
    apply dvd_add (dvd_mul_right L t₀)
    have hdm := Nat.div_add_mod a L
    have hm_lt : a % L < L := Nat.mod_lt _ (by omega)
    by_cases hm0 : a % L = 0
    · have ht00 : t₀ = 0 := by simp [t₀, hm0]
      rw [ht00, add_zero]
      exact ⟨a / L, by omega⟩
    · have ht0v : t₀ = L - a % L := Nat.mod_eq_of_lt (by omega)
      rw [ht0v]
      exact ⟨a / L + 1, by rw [Nat.mul_add, mul_one]; omega⟩
  have hdiv0_mod : L ∣ (a + r * t₀) % n := by
    have hdm := Nat.div_add_mod (a + r * t₀) n
    have hdiv_n : L ∣ n := ⟨2 * r + 1, rfl⟩
    have hsub : (a + r * t₀) % n + n * ((a + r * t₀) / n) = a + r * t₀ := by omega
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_left hdiv_n _)).mp (hsub.symm ▸ hdiv0)
  rcases hdiv0_mod with ⟨j₀, hj₀⟩
  have hj₀_lt : j₀ < 2 * r + 1 := by
    have hlt : (a + r * t₀) % n < L * (2 * r + 1) := Nat.mod_lt _ (nStarOrder_pos hr)
    rw [hj₀] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hval1' : (a + r * t₁) % n = L * ((j₀ + r) % (2 * r + 1)) := by
    have h1 : a + r * t₁ = (a + r * t₀) + L * r := by dsimp only [t₁]; ring
    have h2 : (a + r * t₁) % n = ((a + r * t₀) % n + L * r) % n := by
      calc (a + r * t₁) % n
          = ((a + r * t₀) + L * r) % n := by rw [h1]
        _ = ((a + r * t₀) % n + (L * r) % n) % n := Nat.add_mod _ _ _
        _ = ((a + r * t₀) % n % n + (L * r) % n) % n := by rw [Nat.mod_mod]
        _ = ((a + r * t₀) % n + L * r) % n := (Nat.add_mod _ _ _).symm
    rw [h2, hj₀, ← Nat.mul_add, hn_def, Nat.mul_mod_mul_left]
  let k' : ℕ := k % (2 * r + 1)
  have hk'_lt : k' < 2 * r + 1 := Nat.mod_lt _ (by omega)
  let d : ℕ := (j₀ + (2 * r + 1) - k') % (2 * r + 1)
  have hd_lt : d < 2 * r + 1 := Nat.mod_lt _ (by omega)
  by_cases hd : d < r + 1
  · refine ⟨L * j₀, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_image.mpr ⟨t₀, Finset.mem_range.mpr ht₀_rng, hj₀⟩
    · have hmem_c : j₀ ∈ circEdge (2 * r + 1) (r + 1) k' :=
        (mem_circEdge_iff (by omega) (by omega) hk'_lt).mpr ⟨hj₀_lt, hd⟩
      rcases Finset.mem_image.mp hmem_c with ⟨s, hs, hsEq⟩
      refine Finset.mem_image.mpr ⟨s, hs, ?_⟩
      have hks : (k + s) % (2 * r + 1) = (k' + s) % (2 * r + 1) := by
        simp [k', Nat.add_mod]
      rw [hks, hsEq]
  · refine ⟨L * ((j₀ + r) % (2 * r + 1)), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_image.mpr ⟨t₁, Finset.mem_range.mpr ht₁_rng, hval1'⟩
    · have hmem_c : (j₀ + r) % (2 * r + 1) ∈ circEdge (2 * r + 1) (r + 1) k' := by
        rw [mem_circEdge_iff (by omega) (by omega) hk'_lt]
        refine ⟨Nat.mod_lt _ (by omega), ?_⟩
        have hstep : ((j₀ + r) % (2 * r + 1) + (2 * r + 1) - k') % (2 * r + 1) =
            (d + r) % (2 * r + 1) := by
          have hcancel : ∀ x y : ℕ, (x + k') % (2 * r + 1) = (y + k') % (2 * r + 1) →
              x % (2 * r + 1) = y % (2 * r + 1) := by
            intro x y hxy
            have h3 : ((x + k') + ((2 * r + 1) - k')) % (2 * r + 1) =
                ((y + k') + ((2 * r + 1) - k')) % (2 * r + 1) := by
              rw [Nat.add_mod, hxy, ← Nat.add_mod]
            have hx : (x + k') + ((2 * r + 1) - k') = x + (2 * r + 1) := by omega
            have hy : (y + k') + ((2 * r + 1) - k') = y + (2 * r + 1) := by omega
            rw [hx, hy, Nat.add_mod_right, Nat.add_mod_right] at h3
            exact h3
          apply hcancel
          have hL1 : (j₀ + r) % (2 * r + 1) + (2 * r + 1) - k' + k' =
              (j₀ + r) % (2 * r + 1) + (2 * r + 1) := by omega
          rw [hL1, Nat.add_mod_right, Nat.mod_mod]
          have hR1 : (d + r + k') % (2 * r + 1) = ((j₀ + (2 * r + 1) - k') + r + k') % (2 * r + 1) := by
            have ha1 : (d + (r + k')) % (2 * r + 1) = ((j₀ + (2 * r + 1) - k') + (r + k')) % (2 * r + 1) := by
              dsimp only [d]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            simpa [add_assoc] using ha1
          rw [hR1]
          have hR2 : (j₀ + (2 * r + 1) - k') + r + k' = (j₀ + r) + (2 * r + 1) := by omega
          rw [hR2, Nat.add_mod_right]
        rw [hstep]
        have hsub : (d + r) % (2 * r + 1) = d + r - (2 * r + 1) := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub]
        omega
      rcases Finset.mem_image.mp hmem_c with ⟨s, hs, hsEq⟩
      refine Finset.mem_image.mpr ⟨s, hs, ?_⟩
      have hks : (k + s) % (2 * r + 1) = (k' + s) % (2 * r + 1) := by
        simp [k', Nat.add_mod]
      rw [hks, hsEq]

lemma nStarCover_isCover {r : ℕ} (hr : 3 ≤ r) (j : ℕ) (hj : j < nStarOrder r) :
    (NStar r).IsCover (nStarCover r j) := by
  refine ⟨nStarCover_subset_range hr j, ?_⟩
  intro e he
  rw [NStar_edges_eq hr, NStarEdges, circulantEdges_eq_image, nStarWEdges_eq_image] at he
  rcases Finset.mem_union.mp he with h1 | h2
  · rcases Finset.mem_image.mp h1 with ⟨i, hi, rfl⟩
    have hc := circEdge_inter_nStarCover_card hr (Finset.mem_range.mp hi) hj
    rw [Finset.inter_comm]
    exact Finset.card_pos.mp (by omega)
  · rcases Finset.mem_image.mp h2 with ⟨k, _, rfl⟩
    exact nStarCover_hits_WEdge hr j k

lemma NStar_tau_and_covers {r : ℕ} (hr : 3 ≤ r) :
    (NStar r).tau = 2 * r - 1 ∧
    (NStar r).tauR r = nStarOrder r ∧
    (NStar r).minSizeCovers = (Finset.range (nStarOrder r)).image (nStarCover r) ∧
    (NStar r).HasLehmanCore := by
  set n := nStarOrder r
  have hn_pos : 0 < n := nStarOrder_pos hr
  have hn_eq : n = r * (2 * r - 1) - 1 := nStarOrder_eq hr
  have hrn : r ≤ n := le_of_lt (r_lt_nStarOrder hr)
  have hE := NStar_edges_eq hr
  have hmin := NStar_minEdgeSize hr
  have hempty : ∅ ∉ (NStar r).edges := minEdgeSize_pos_imp_not_empty_mem (by omega)
  have hcov_ge : ∀ C : Finset ℕ, (NStar r).IsCover C → 2 * r - 1 ≤ C.card := by
    intro C hC
    have hsum_ge : n ≤ ∑ i ∈ Finset.range n, (C ∩ circEdge n r i).card := by
      calc n = ∑ _i ∈ Finset.range n, 1 := by simp
        _ ≤ ∑ i ∈ Finset.range n, (C ∩ circEdge n r i).card := by
            apply Finset.sum_le_sum
            intro i hi
            have he : circEdge n r i ∈ (NStar r).edges := by
              rw [hE, NStarEdges, circulantEdges_eq_image]
              exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
            exact Finset.card_pos.mpr (hC.2 _ he)
    have hdc := circEdge_double_count hrn (fun v => if v ∈ C then 1 else 0)
    have hL : ∑ i ∈ Finset.range n, ∑ v ∈ circEdge n r i, (if v ∈ C then 1 else 0) =
        ∑ i ∈ Finset.range n, (C ∩ circEdge n r i).card := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_const_zero, add_zero]
      congr 1; ext v; simp [and_comm]
    have hR : ∑ v ∈ Finset.range n, (if v ∈ C then 1 else 0) = C.card := by
      rw [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_const_zero, add_zero]
      congr 1; ext v; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hC.1 h, h⟩⟩
    rw [hL, hR] at hdc
    have hle : r * (2 * r - 1) - 1 ≤ r * C.card := by omega
    have hlt_mul : r * (2 * r - 2) < r * C.card := by
      have : r * (2 * r - 2) + r = r * (2 * r - 1) := by
        have h1 : (2 * r - 2) + 1 = 2 * r - 1 := by omega
        calc r * (2 * r - 2) + r = r * ((2 * r - 2) + 1) := by ring
          _ = r * (2 * r - 1) := by rw [h1]
      omega
    have := Nat.lt_of_mul_lt_mul_left hlt_mul
    omega
  have htau : (NStar r).tau = 2 * r - 1 := by
    apply le_antisymm
    · have hle := tau_le_card_of_isCover (nStarCover_isCover hr 0 hn_pos)
      rwa [nStarCover_card hr 0] at hle
    · rcases exists_optimal_minSizeCover hempty with ⟨B, hB, hBcard⟩
      have hBmin : (NStar r).IsMinCover B :=
        isMinCover_iff_mem_minCovers.mp (Finset.mem_filter.mp hB).1
      rw [hBcard]
      exact hcov_ge B hBmin.1
  have htauR : (NStar r).tauR r = n := by
    apply le_antisymm
    · have h1 := tauRW_le_of_isRCover (w := fun _ => 1) hempty
        (isRCover_ones_of_minEdgeSize (le_of_eq hmin.1.symm))
      simpa [tauR, NStar, ofMinimal] using h1
    · rcases exists_optimal_isRCover_nat hempty (fun _ => 1) (r := r) with ⟨y, hy, hcost⟩
      have hsum_ge : r * n ≤ ∑ i ∈ Finset.range n, ∑ v ∈ circEdge n r i, y v := by
        calc r * n = ∑ _i ∈ Finset.range n, r := by simp [mul_comm]
          _ ≤ ∑ i ∈ Finset.range n, ∑ v ∈ circEdge n r i, y v := by
              apply Finset.sum_le_sum
              intro i hi
              exact hy _ (by
                rw [hE, NStarEdges, circulantEdges_eq_image]
                exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
      rw [circEdge_double_count hrn y] at hsum_ge
      have hle : n ≤ ∑ v ∈ Finset.range n, y v := Nat.le_of_mul_le_mul_left hsum_ge (by omega)
      have hcost' : (NStar r).tauR r = ∑ v ∈ Finset.range n, y v := by
        simpa [tauR, NStar, ofMinimal] using hcost
      omega
  have hminCov_eq : (NStar r).minSizeCovers = (Finset.range n).image (nStarCover r) := by
    ext C
    simp only [minSizeCovers, Finset.mem_filter, htau, Finset.mem_image, Finset.mem_range]
    rw [isMinCover_iff_mem_minCovers]
    constructor
    · rintro ⟨hCmin, hCcard⟩
      have hdc := circEdge_double_count hrn (fun v => if v ∈ C then 1 else 0)
      have hL : ∑ i ∈ Finset.range n, (C ∩ circEdge n r i).card = n + 1 := by
        have h1 : ∑ i ∈ Finset.range n, ∑ v ∈ circEdge n r i, (if v ∈ C then 1 else 0) =
            ∑ i ∈ Finset.range n, (C ∩ circEdge n r i).card := by
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_const_zero, add_zero]
          congr 1; ext v; simp [and_comm]
        have h2 : ∑ v ∈ Finset.range n, (if v ∈ C then 1 else 0) = C.card := by
          rw [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_const_zero, add_zero]
          congr 1; ext v; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hCmin.1.1 h, h⟩⟩
        rw [h1, h2, hCcard] at hdc
        omega
      have hge1 : ∀ i ∈ Finset.range n, 1 ≤ (C ∩ circEdge n r i).card := fun i hi =>
        Finset.card_pos.mpr (hCmin.1.2 _ (by
          rw [hE, NStarEdges, circulantEdges_eq_image]
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)))
      have hex_i0 : ∃ i₀ ∈ Finset.range n, (C ∩ circEdge n r i₀).card = 2 ∧
          ∀ i ∈ Finset.range n, i ≠ i₀ → (C ∩ circEdge n r i).card = 1 := by
        have hsum_ex : ∑ i ∈ Finset.range n, ((C ∩ circEdge n r i).card - 1) = 1 := by
          have h1 : ∑ i ∈ Finset.range n, (((C ∩ circEdge n r i).card - 1) + 1) = n + 1 := by
            rw [← hL]
            apply Finset.sum_congr rfl; intro i hi; have := hge1 i hi; omega
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h1
          omega
        have hex : ∃ i₀ ∈ Finset.range n, 1 ≤ (C ∩ circEdge n r i₀).card - 1 := by
          by_contra hno; push Not at hno
          have hz : ∑ i ∈ Finset.range n, ((C ∩ circEdge n r i).card - 1) = 0 :=
            Finset.sum_eq_zero (fun i hi => by have := hno i hi; omega)
          omega
        rcases hex with ⟨i₀, hi₀, hi₀_pos⟩
        have hrest := Finset.add_sum_erase (Finset.range n) (fun i => (C ∩ circEdge n r i).card - 1) hi₀
        rw [hsum_ex] at hrest
        have hi₀_eq : (C ∩ circEdge n r i₀).card - 1 = 1 := by omega
        have hsum_er : ∑ i ∈ (Finset.range n).erase i₀, ((C ∩ circEdge n r i).card - 1) = 0 := by omega
        refine ⟨i₀, hi₀, by have := hge1 i₀ hi₀; omega, ?_⟩
        intro i hi hne
        have h0 := (Finset.sum_eq_zero_iff.mp hsum_er) i (Finset.mem_erase.mpr ⟨hne, hi⟩)
        have := hge1 i hi
        omega
      rcases hex_i0 with ⟨i₀, hi₀, hi₀_2, hother_1⟩
      have hi₀_lt : i₀ < n := Finset.mem_range.mp hi₀
      have hr1 : r + 1 ≤ n := by
        have hlt := r_lt_nStarOrder hr; omega
      have hslide : ∀ a < n,
          (C ∩ circEdge n r ((a + 1) % n)).card + (if a ∈ C then 1 else 0) =
          (C ∩ circEdge n r a).card + (if (a + r) % n ∈ C then 1 else 0) := by
        intro a ha
        let M := (Finset.range (r - 1)).image (fun t => (a + 1 + t) % n)
        have ha_notM : a ∉ M := by
          simp only [M, Finset.mem_image, Finset.mem_range]
          rintro ⟨t, ht, hEq⟩
          have h1 : (a + (1 + t)) % n = (a + 0) % n := by
            rw [← add_assoc, hEq, add_zero, Nat.mod_eq_of_lt ha]
          have hinj := (Finset.card_image_iff (f := fun s => (a + s) % n) (s := Finset.range r)).mp
            (by rw [← circEdge, circEdge_card hrn, Finset.card_range])
          have := hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) h1
          omega
        have har_notM : (a + r) % n ∉ M := by
          simp only [M, Finset.mem_image, Finset.mem_range]
          rintro ⟨t, ht, hEq⟩
          have h1 : (a + (1 + t)) % n = (a + r) % n := by rw [← add_assoc, hEq]
          have hinj := (Finset.card_image_iff (f := fun s => (a + s) % n) (s := Finset.range (r + 1))).mp
            (by rw [← circEdge, circEdge_card hr1, Finset.card_range])
          have := hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) h1
          omega
        have hAa : circEdge n r a = insert a M := by
          ext x
          simp only [circEdge, M, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨t, ht, rfl⟩
            by_cases ht0 : t = 0
            · left; simp [ht0, Nat.mod_eq_of_lt ha]
            · right; refine ⟨t - 1, by omega, ?_⟩
              have : a + 1 + (t - 1) = a + t := by omega
              rw [this]
          · rintro (rfl | ⟨t, ht, rfl⟩)
            · exact ⟨0, by omega, by simp [Nat.mod_eq_of_lt ha]⟩
            · exact ⟨t + 1, by omega, by congr 1; omega⟩
        have hAa1 : circEdge n r ((a + 1) % n) = insert ((a + r) % n) M := by
          ext x
          simp only [circEdge, M, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨t, ht, rfl⟩
            have hmod : ((a + 1) % n + t) % n = (a + 1 + t) % n := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [hmod]
            by_cases ht_last : t = r - 1
            · left; rw [ht_last]; congr 1; omega
            · right; exact ⟨t, by omega, rfl⟩
          · rintro (rfl | ⟨t, ht, rfl⟩)
            · refine ⟨r - 1, by omega, ?_⟩
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              congr 1; omega
            · refine ⟨t, by omega, ?_⟩
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hC1' : (C ∩ circEdge n r a).card = (C ∩ M).card + if a ∈ C then 1 else 0 := by
          rw [hAa]
          by_cases haC : a ∈ C
          · rw [Finset.inter_insert_of_mem haC,
                Finset.card_insert_of_notMem (fun h => ha_notM (Finset.mem_inter.mp h).2)]
            simp [haC]
          · rw [Finset.inter_insert_of_notMem haC]
            simp [haC]
        have hC2' : (C ∩ circEdge n r ((a + 1) % n)).card =
            (C ∩ M).card + if (a + r) % n ∈ C then 1 else 0 := by
          rw [hAa1]
          by_cases harC : (a + r) % n ∈ C
          · rw [Finset.inter_insert_of_mem harC,
                Finset.card_insert_of_notMem (fun h => har_notM (Finset.mem_inter.mp h).2)]
            simp [harC]
          · rw [Finset.inter_insert_of_notMem harC]
            simp [harC]
        omega
      have hstart : (i₀ + (r - 1)) % n ∈ C := by
        let a := (i₀ + n - 1) % n
        have ha : a < n := Nat.mod_lt _ hn_pos
        have ha1 : (a + 1) % n = i₀ := by
          dsimp only [a]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : i₀ + n - 1 + 1 = i₀ + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi₀_lt]
        have ha_ne : a ≠ i₀ := by
          intro hEq
          have h1 : (i₀ + 1) % n = i₀ := hEq ▸ ha1
          by_cases hlast : i₀ + 1 < n
          · rw [Nat.mod_eq_of_lt hlast] at h1; omega
          · have : i₀ + 1 = n := by omega
            rw [this, Nat.mod_self] at h1; omega
        have hs := hslide a ha
        rw [ha1, hi₀_2, hother_1 a (Finset.mem_range.mpr ha) ha_ne] at hs
        have har : (a + r) % n = (i₀ + (r - 1)) % n := by
          dsimp only [a]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : i₀ + n - 1 + r = (i₀ + (r - 1)) + n := by omega
          rw [this, Nat.add_mod_right]
        rw [har] at hs
        by_contra hnot
        simp [hnot] at hs
        split_ifs at hs <;> omega
      have hchain : ∀ t < 2 * r - 1, (i₀ + (r - 1) + r * t) % n ∈ C := by
        intro t
        induction t with
        | zero => intro _; simpa using hstart
        | succ t ih =>
          intro ht
          have hprev : (i₀ + (r - 1) + r * t) % n ∈ C := ih (by omega)
          let a := (i₀ + (r - 1) + r * t) % n
          have ha : a < n := Nat.mod_lt _ hn_pos
          have hdiff : r - 1 + r * t < n - 1 := by
            have ht_le : t ≤ 2 * r - 3 := by omega
            have h1 : r * t ≤ r * (2 * r - 3) := Nat.mul_le_mul_left r ht_le
            have h2 : r * (2 * r - 3) + 2 * r = r * (2 * r - 1) := by
              have : (2 * r - 3) + 2 = 2 * r - 1 := by omega
              calc r * (2 * r - 3) + 2 * r = r * ((2 * r - 3) + 2) := by ring
                _ = r * (2 * r - 1) := by rw [this]
            omega
          have ha_ne : a ≠ i₀ := by
            intro hEq
            have h1 : (i₀ + (r - 1 + r * t)) % n = (i₀ + 0) % n := by
              have hEq' : (i₀ + (r - 1) + r * t) % n = i₀ := hEq
              rw [← add_assoc, hEq', add_zero, Nat.mod_eq_of_lt hi₀_lt]
            have hmod : (r - 1 + r * t) % n = 0 := by
              have hcancel : ∀ x y : ℕ, (i₀ + x) % n = (i₀ + y) % n → x % n = y % n := by
                intro x y hxy
                have h3 : ((i₀ + x) + (n - i₀)) % n = ((i₀ + y) + (n - i₀)) % n := by
                  rw [Nat.add_mod, hxy, ← Nat.add_mod]
                have hx : (i₀ + x) + (n - i₀) = x + n := by omega
                have hy : (i₀ + y) + (n - i₀) = y + n := by omega
                rw [hx, hy, Nat.add_mod_right, Nat.add_mod_right] at h3
                exact h3
              simpa using hcancel _ 0 h1
            rw [Nat.mod_eq_of_lt (by omega)] at hmod
            omega
          have ha1_ne : (a + 1) % n ≠ i₀ := by
            intro hEq
            have h1 : (i₀ + (r - 1 + r * t + 1)) % n = (i₀ + 0) % n := by
              have hl : (a + 1) % n = (i₀ + (r - 1 + r * t + 1)) % n := by
                dsimp only [a]
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                congr 1; omega
              rw [← hl, hEq, add_zero, Nat.mod_eq_of_lt hi₀_lt]
            have hmod : (r - 1 + r * t + 1) % n = 0 := by
              have hcancel : ∀ x y : ℕ, (i₀ + x) % n = (i₀ + y) % n → x % n = y % n := by
                intro x y hxy
                have h3 : ((i₀ + x) + (n - i₀)) % n = ((i₀ + y) + (n - i₀)) % n := by
                  rw [Nat.add_mod, hxy, ← Nat.add_mod]
                have hx : (i₀ + x) + (n - i₀) = x + n := by omega
                have hy : (i₀ + y) + (n - i₀) = y + n := by omega
                rw [hx, hy, Nat.add_mod_right, Nat.add_mod_right] at h3
                exact h3
              simpa using hcancel _ 0 h1
            rw [Nat.mod_eq_of_lt (by omega)] at hmod
            omega
          have hs := hslide a ha
          rw [hother_1 a (Finset.mem_range.mpr ha) ha_ne,
              hother_1 ((a + 1) % n) (Finset.mem_range.mpr (Nat.mod_lt _ hn_pos)) ha1_ne] at hs
          have har : (a + r) % n = (i₀ + (r - 1) + r * (t + 1)) % n := by
            dsimp only [a]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            congr 1; ring
          rw [har] at hs
          have ha_in : a ∈ C := hprev
          simp only [ha_in, ↓reduceIte] at hs
          by_contra hnot
          simp [hnot] at hs
      have hsub : nStarCover r i₀ ⊆ C := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
        exact hchain t (Finset.mem_range.mp ht)
      have hEq : nStarCover r i₀ = C :=
        Finset.eq_of_subset_of_card_le hsub (by rw [nStarCover_card hr i₀, hCcard])
      exact ⟨i₀, hi₀_lt, hEq⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨⟨nStarCover_isCover hr j hj, ?_⟩, nStarCover_card hr j⟩
      intro B' _ hB'cov hB'sub
      have hge := hcov_ge B' hB'cov
      exact Finset.eq_of_subset_of_card_le hB'sub (by rw [nStarCover_card hr j]; exact hge)
  have hB_inj : Set.InjOn (nStarCover r) (Finset.range n : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ hEq
    have h1 := circEdge_inter_nStarCover_card hr (Finset.mem_range.mp hj₁) (Finset.mem_range.mp hj₁)
    have h2 := circEdge_inter_nStarCover_card hr (Finset.mem_range.mp hj₁) (Finset.mem_range.mp hj₂)
    rw [hEq] at h1
    by_contra hne
    simp [hne] at h1 h2
    omega
  have hA_inj : Set.InjOn (circEdge n r) (Finset.range n : Set ℕ) := fun i₁ hi₁ i₂ hi₂ hEq =>
    circEdge_inj (by omega) (r_lt_nStarOrder hr) (Finset.mem_range.mp hi₁)
      (Finset.mem_range.mp hi₂) hEq
  have hGcard : (NStar r).ground.card = n := by
    change (Finset.range n).card = n; exact Finset.card_range n
  have hleh : (NStar r).HasLehmanCore := by
    unfold HasLehmanCore
    have hne : (NStar r).edges.Nonempty := ⟨circEdge n r 0, by
      rw [hE, NStarEdges, circulantEdges_eq_image]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn_pos, rfl⟩)⟩
    have hminE_card : (NStar r).minEdges.card = (NStar r).ground.card := by
      rw [hmin.2, hGcard, circulantEdges_eq_image, Finset.card_image_of_injOn hA_inj, Finset.card_range]
    have hminC_card : (NStar r).minSizeCovers.card = (NStar r).ground.card := by
      rw [hminCov_eq, hGcard, Finset.card_image_of_injOn hB_inj, Finset.card_range]
    refine ⟨hne, by omega, by omega, by rw [hGcard, hmin.1, htau]; omega, hminE_card, hminC_card, ?_⟩
    let A : Fin (NStar r).ground.card → Finset ℕ := fun i => circEdge n r i.1
    let B : Fin (NStar r).ground.card → Finset ℕ := fun j => nStarCover r j.1
    refine ⟨A, B, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [hmin.2, circulantEdges_eq_image]
      have hi_lt : i.1 < n := by rw [← hGcard]; exact i.2
      exact Finset.mem_image.mpr ⟨i.1, Finset.mem_range.mpr hi_lt, rfl⟩
    · intro i₁ i₂ hEq
      have hi₁ : i₁.1 < n := by rw [← hGcard]; exact i₁.2
      have hi₂ : i₂.1 < n := by rw [← hGcard]; exact i₂.2
      exact Fin.ext (hA_inj (Finset.mem_range.mpr hi₁) (Finset.mem_range.mpr hi₂) hEq)
    · intro j
      rw [hminCov_eq]
      have hj_lt : j.1 < n := by rw [← hGcard]; exact j.2
      exact Finset.mem_image.mpr ⟨j.1, Finset.mem_range.mpr hj_lt, rfl⟩
    · intro j₁ j₂ hEq
      have hj₁ : j₁.1 < n := by rw [← hGcard]; exact j₁.2
      have hj₂ : j₂.1 < n := by rw [← hGcard]; exact j₂.2
      exact Fin.ext (hB_inj (Finset.mem_range.mpr hj₁) (Finset.mem_range.mpr hj₂) hEq)
    · intro i j
      have hi_lt : i.1 < n := by rw [← hGcard]; exact i.2
      have hj_lt : j.1 < n := by rw [← hGcard]; exact j.2
      have hc := circEdge_inter_nStarCover_card hr hi_lt hj_lt
      have hd : (NStar r).minEdgeSize * (NStar r).tau - (NStar r).ground.card = 1 := by
        rw [hmin.1, htau, hGcard]; omega
      rw [hd]
      have hiff : i.1 = j.1 ↔ i = j := ⟨Fin.ext, congr_arg Fin.val⟩
      simpa [A, B, hiff] using hc
  exact ⟨htau, htauR, hminCov_eq, hleh⟩

/-! ## Theorem 3.3(3): Non-mni and Blocker Comparison -/

private lemma circulant_odd_props {r : ℕ} (hr : 3 ≤ r) :
    (circulant (2 * r + 1) (r + 1)).tau = 2 ∧
    ¬ (circulant (2 * r + 1) (r + 1)).IsIdeal := by
  set m := 2 * r + 1
  have hm : 0 < m := by omega
  have hE : (circulant m (r + 1)).edges = (Finset.range m).image (circEdge m (r + 1)) :=
    circulant_edges_eq hm (by omega)
  have hempty : ∅ ∉ (circulant m (r + 1)).edges := by
    rw [hE]
    intro h0
    rcases Finset.mem_image.mp h0 with ⟨i, _, hi⟩
    have hc := circEdge_card (m := m) (k := r + 1) (i := i) (by omega)
    rw [hi] at hc; simp at hc
  have hcov2 : (circulant m (r + 1)).IsCover ({0, r + 1} : Finset ℕ) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_range.mpr (by omega)
      · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_range.mpr (by omega)
    · intro e he
      rw [hE] at he
      rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
      have him : i < m := Finset.mem_range.mp hi
      by_cases hi0 : (0 + m - i) % m < r + 1
      · refine ⟨0, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, ?_⟩⟩
        rw [mem_circEdge_iff hm (by omega) him]
        exact ⟨hm, hi0⟩
      · refine ⟨r + 1, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩⟩
        rw [mem_circEdge_iff hm (by omega) him]
        refine ⟨by omega, ?_⟩
        by_cases hi_zero : i = 0
        · subst hi_zero; simp at hi0
        · have h1 : (0 + m - i) % m = m - i := by
            have : 0 + m - i = m - i := by omega
            rw [this, Nat.mod_eq_of_lt (show m - i < m by omega)]
          rw [h1] at hi0
          have h2 : r + 1 + m - i = m + (r + 1 - i) := by omega
          rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          omega
  have hge2 : ∀ B : Finset ℕ, (circulant m (r + 1)).IsCover B → 2 ≤ B.card := by
    intro B hB
    by_contra hlt
    by_cases h0 : B = ∅
    · subst h0
      have he0 : circEdge m (r + 1) 0 ∈ (circulant m (r + 1)).edges := by
        rw [hE]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm, rfl⟩
      rcases hB.2 _ he0 with ⟨x, hx⟩
      exact Finset.notMem_empty x (Finset.mem_inter.mp hx).1
    · have hc1 : B.card = 1 := by
        have := (Finset.nonempty_iff_ne_empty.mpr h0).card_pos; omega
      rcases Finset.card_eq_one.mp hc1 with ⟨v, rfl⟩
      have hvm : v < m := Finset.mem_range.mp (hB.1 (Finset.mem_singleton_self v))
      let i := (v + 1) % m
      have him : i < m := Nat.mod_lt _ hm
      have hei : circEdge m (r + 1) i ∈ (circulant m (r + 1)).edges := by
        rw [hE]; exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr him, rfl⟩
      rcases hB.2 _ hei with ⟨x, hx⟩
      have hxv : x = v := Finset.mem_singleton.mp (Finset.mem_inter.mp hx).1
      have hv_in : v ∈ circEdge m (r + 1) i := hxv ▸ (Finset.mem_inter.mp hx).2
      have hmem := (mem_circEdge_iff hm (by omega) him).mp hv_in
      have hdist : (v + m - i) % m = m - 1 := by
        dsimp only [i]
        by_cases hlast : v + 1 < m
        · rw [Nat.mod_eq_of_lt hlast]
          have : v + m - (v + 1) = m - 1 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        · have : v + 1 = m := by omega
          rw [this, Nat.mod_self]
          have : v + m - 0 = m + (m - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hdist] at hmem
      omega
  have htau : (circulant m (r + 1)).tau = 2 := by
    apply le_antisymm
    · exact (tau_le_card_of_isCover hcov2).trans (by rw [Finset.card_pair (by omega)])
    · rcases exists_optimal_minSizeCover hempty with ⟨B, hB, hBcard⟩
      have hBmin : (circulant m (r + 1)).IsMinCover B :=
        isMinCover_iff_mem_minCovers.mp (Finset.mem_filter.mp hB).1
      rw [hBcard]; exact hge2 B hBmin.1
  refine ⟨htau, ?_⟩
  intro hid
  have hidr : (circulant m (r + 1)).IsRIdeal (r + 1) := hid (r + 1) (by omega)
  have heq : (circulant m (r + 1)).tauR (r + 1) = (r + 1) * (circulant m (r + 1)).tau := by
    have h := (isRIdeal_iff_tauRW hempty).mp hidr (fun _ => 1)
    simpa [tauR, tau, tauW] using h
  have hle : (circulant m (r + 1)).tauR (r + 1) ≤ m := by
    have hrc : (circulant m (r + 1)).IsRCover (r + 1) (fun _ => 1) := by
      intro e he
      rw [hE] at he
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      simpa using (le_of_eq (circEdge_card (m := m) (k := r + 1) (i := i) (by omega)).symm)
    have h1 := tauRW_le_of_isRCover (w := fun _ => 1) hempty hrc
    simpa [tauR, circulant, ofMinimal] using h1
  rw [htau] at heq
  omega

private lemma NStar_delete_outside_W_iso {r : ℕ} (hr : 3 ≤ r) :
    Clutter.IsIso ((NStar r).delete (Finset.range (nStarOrder r) \ nStarW r))
      (circulant (2 * r + 1) (r + 1)) := by
  set L := r - 1
  set n := nStarOrder r
  have hL : 2 ≤ L := by omega
  have hLpos : 0 < L := by omega
  have hE := NStar_edges_eq hr
  have hG : ((NStar r).delete (Finset.range n \ nStarW r)).ground = nStarW r := by
    change Finset.range n \ (Finset.range n \ nStarW r) = nStarW r
    exact Finset.sdiff_sdiff_eq_self (nStarW_subset_range hr)
  have hEd : ((NStar r).delete (Finset.range n \ nStarW r)).edges = nStarWEdges r := by
    ext e
    simp only [delete, Finset.mem_filter, hE, NStarEdges, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h2, hdisj⟩
      · rw [circulantEdges_eq_image] at h1
        rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
        have hsub : circEdge n r i ⊆ nStarW r := by
          intro x hx
          have hxn : x ∈ Finset.range n := circEdge_subset_range n r i (nStarOrder_pos hr) hx
          by_contra hxW
          exact Finset.disjoint_left.mp hdisj hx (Finset.mem_sdiff.mpr ⟨hxn, hxW⟩)
        exact absurd hsub (circEdge_not_subset_nStarW hr i)
      · exact h2
    · intro h2
      refine ⟨Or.inr h2, ?_⟩
      rw [nStarWEdges_eq_image] at h2
      rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
      rw [Finset.disjoint_left]
      intro x hx hxs
      exact (Finset.mem_sdiff.mp hxs).2 (nStarWEdge_subset_W r j hx)
  refine ⟨fun x => x / L, ?_, ?_⟩
  · rw [hG]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨j, hj, rfl⟩
      change (L * j) / L ∈ (Finset.range (2 * r + 1) : Set ℕ)
      rw [Nat.mul_div_cancel_left j hLpos]
      exact Finset.mem_coe.mpr hj
    · intro x hx y hy hxy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨j₂, _, rfl⟩
      dsimp only at hxy
      change (L * j₁) / L = (L * j₂) / L at hxy
      rw [Nat.mul_div_cancel_left j₁ hLpos, Nat.mul_div_cancel_left j₂ hLpos] at hxy
      rw [hxy]
    · intro j hj
      exact ⟨L * j, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_coe.mp hj, rfl⟩),
        Nat.mul_div_cancel_left j hLpos⟩
  · rw [hEd, circulant_edges_eq (by omega) (by omega), circulantEdges_eq_image, nStarWEdges_eq_image]
    ext e
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨nStarWEdge r j, ⟨j, hj, rfl⟩, ?_⟩
      ext u
      simp only [nStarWEdge, circEdge, Finset.mem_image]
      constructor
      · rintro ⟨x, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨t, ht, (Nat.mul_div_cancel_left _ hLpos).symm⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨L * ((j + t) % (2 * r + 1)), ⟨t, ht, rfl⟩, Nat.mul_div_cancel_left _ hLpos⟩
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      refine ⟨j, hj, ?_⟩
      ext u
      simp only [nStarWEdge, circEdge, Finset.mem_image]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨L * ((j + t) % (2 * r + 1)), ⟨t, ht, rfl⟩, Nat.mul_div_cancel_left _ hLpos⟩
      · rintro ⟨x, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨t, ht, (Nat.mul_div_cancel_left _ hLpos).symm⟩

/-- Shared all-`r ≥ 3` blocker inclusion: under `f j = (2 * j) % (2 * r + 1)`, every `(r + 1)`-arc
of `C_{2r+1}^{r+1}` maps to a minimal cover of `C_{2r+1}^2`. -/
private lemma circulant_blocker_subset {r : ℕ} (hr : 3 ≤ r) :
    let m := 2 * r + 1
    let f : ℕ → ℕ := fun j => (2 * j) % m
    Set.BijOn f (Finset.range m : Set ℕ) (Finset.range m : Set ℕ) ∧
    (circulant m (r + 1)).edges.image (Finset.image f) ⊆ (circulant m 2).blocker.edges := by
  intro m f
  have hm : 0 < m := by omega
  have hbij : Set.BijOn f (Finset.range m : Set ℕ) (Finset.range m : Set ℕ) := by
    refine ⟨?_, ?_, ?_⟩
    · intro j _; exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hm))
    · intro x hx y hy hxy
      have hxm : x < m := Finset.mem_range.mp (Finset.mem_coe.mp hx)
      have hym : y < m := Finset.mem_range.mp (Finset.mem_coe.mp hy)
      dsimp only [f] at hxy
      by_cases hx2 : 2 * x < m <;> by_cases hy2 : 2 * y < m
      · rw [Nat.mod_eq_of_lt hx2, Nat.mod_eq_of_lt hy2] at hxy; omega
      · rw [Nat.mod_eq_of_lt hx2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hxy
        omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hy2] at hxy
        omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hxy
        omega
    · intro y hy
      have hym : y < m := Finset.mem_range.mp (Finset.mem_coe.mp hy)
      refine ⟨((r + 1) * y) % m, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hm)), ?_⟩
      dsimp only [f]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have h1 : 2 * ((r + 1) * y) = m * y + y := by dsimp only [m]; ring
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hym]
  have hE2 : (circulant m 2).edges = (Finset.range m).image (circEdge m 2) :=
    circulant_edges_eq hm (by omega)
  have hEr : (circulant m (r + 1)).edges = (Finset.range m).image (circEdge m (r + 1)) :=
    circulant_edges_eq hm (by omega)
  have h2edge : ∀ a < m, circEdge m 2 a = {a, (a + 1) % m} := by
    intro a ha
    ext x
    simp only [circEdge, Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · left; simp [Nat.mod_eq_of_lt ha]
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, by simp [Nat.mod_eq_of_lt ha]⟩
      · exact ⟨1, by omega, rfl⟩
  refine ⟨hbij, ?_⟩
  intro B hB
  rw [hEr] at hB
  rcases Finset.mem_image.mp hB with ⟨e, he, rfl⟩
  rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
  have hjm : j < m := Finset.mem_range.mp hj
  change (circEdge m (r + 1) j).image f ∈ (circulant m 2).minCovers
  rw [isMinCover_iff_mem_minCovers]
  let B' := (circEdge m (r + 1) j).image f
  have hB'sub : B' ⊆ Finset.range m := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt _ hm)
  have hB'mem : ∀ t < r + 1, (2 * j + 2 * t) % m ∈ B' := fun t ht => by
    refine Finset.mem_image.mpr ⟨(j + t) % m, Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, rfl⟩, ?_⟩
    dsimp only [f]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    congr 1; ring
  have hnot_odd : ∀ s < r, (2 * j + 1 + 2 * s) % m ∉ B' := by
    intro s hs hmem
    rcases Finset.mem_image.mp hmem with ⟨u, hu, hfu⟩
    rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
    have htr : t < r + 1 := Finset.mem_range.mp ht
    dsimp only [f] at hfu
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod] at hfu
    have h1 : (2 * j + 2 * t) % m = (2 * j + (2 * s + 1)) % m := by
      have : 2 * (j + t) = 2 * j + 2 * t := by ring
      have h2 : 2 * j + 1 + 2 * s = 2 * j + (2 * s + 1) := by ring
      rw [← this, ← h2]; exact hfu
    have hcancel : (2 * t) % m = (2 * s + 1) % m := by
      have h3 : ((2 * j + 2 * t) + (m - (2 * j) % m)) % m =
          ((2 * j + (2 * s + 1)) + (m - (2 * j) % m)) % m := by
        rw [Nat.add_mod, h1, ← Nat.add_mod]
      have h4 : ∀ z : ℕ, ((2 * j + z) + (m - (2 * j) % m)) % m = z % m := by
        intro z
        have hdm := Nat.div_add_mod (2 * j) m
        have hlt := Nat.mod_lt (2 * j) hm
        have heq : (2 * j + z) + (m - (2 * j) % m) = m * (2 * j / m + 1) + z := by
          rw [Nat.mul_add, mul_one]; omega
        rw [heq, Nat.mul_add_mod]
      rw [h4, h4] at h3
      exact h3
    rw [Nat.mod_eq_of_lt (by omega : 2 * t < m),
        Nat.mod_eq_of_lt (by omega : 2 * s + 1 < m)] at hcancel
    omega
  have hcov : (circulant m 2).IsCover B' := by
    refine ⟨hB'sub, ?_⟩
    intro e2 he2
    rw [hE2] at he2
    rcases Finset.mem_image.mp he2 with ⟨a, ha, rfl⟩
    have ham : a < m := Finset.mem_range.mp ha
    rw [h2edge a ham]
    by_contra hno
    have ha_not : a ∉ B' := fun h => hno ⟨a, Finset.mem_inter.mpr ⟨h, Finset.mem_insert_self _ _⟩⟩
    have ha1_not : (a + 1) % m ∉ B' := fun h =>
      hno ⟨(a + 1) % m, Finset.mem_inter.mpr ⟨h, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩
    rcases hbij.2.2 (Finset.mem_coe.mpr ha) with ⟨u, hu, hfu⟩
    have hum : u < m := Finset.mem_range.mp (Finset.mem_coe.mp hu)
    have hu_not : u ∉ circEdge m (r + 1) j := fun h => ha_not (hfu ▸ Finset.mem_image_of_mem f h)
    rw [mem_circEdge_iff hm (by omega) hjm] at hu_not
    push Not at hu_not
    have hd_ge : r + 1 ≤ (u + m - j) % m := hu_not hum
    have hd_lt : (u + m - j) % m < m := Nat.mod_lt _ hm
    let s : ℕ := (u + m - j) % m - (r + 1)
    have ha_eq : a = (2 * j + 1 + 2 * s) % m := by
      rw [← hfu]
      dsimp only [f]
      have hu_eq : u = (j + (u + m - j) % m) % m := by
        by_cases hju : j ≤ u
        · have hmod : (u + m - j) % m = u - j := by
            have h1 : u + m - j = m + (u - j) := by omega
            rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          have h2 : j + (u - j) = u := by omega
          rw [h2, Nat.mod_eq_of_lt hum]
        · have hmod : (u + m - j) % m = u + m - j := Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          have h2 : j + (u + m - j) = m + u := by omega
          rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt hum]
      have hs_eq : (u + m - j) % m = r + 1 + s := by omega
      rw [hu_eq, hs_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have h3 : 2 * (j + (r + 1 + s)) = m + (2 * j + 1 + 2 * s) := by dsimp only [m]; ring
      rw [h3, Nat.add_mod_left]
    have ha1_eq : (a + 1) % m = (2 * j + 2 * (s + 1)) % m := by
      rw [ha_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; ring
    exact ha1_not (ha1_eq ▸ hB'mem (s + 1) (by omega))
  refine ⟨hcov, ?_⟩
  intro B₀ _ hB₀cov hB₀sub
  apply Finset.Subset.antisymm hB₀sub
  intro x hxB'
  by_contra hxB₀
  rcases Finset.mem_image.mp hxB' with ⟨u, hu, rfl⟩
  rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
  have htr : t < r + 1 := Finset.mem_range.mp ht
  have hfx : f ((j + t) % m) = (2 * j + 2 * t) % m := by
    dsimp only [f]; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; congr 1; ring
  by_cases hlt : t < r
  · let a := (2 * j + 2 * t) % m
    have ham : a < m := Nat.mod_lt _ hm
    have he2 : circEdge m 2 a ∈ (circulant m 2).edges := by
      rw [hE2]; exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ham, rfl⟩
    rcases hB₀cov.2 _ he2 with ⟨y, hy⟩
    rcases Finset.mem_inter.mp hy with ⟨hyB₀, hyE⟩
    rw [h2edge a ham] at hyE
    rcases Finset.mem_insert.mp hyE with rfl | hy1
    · exact hxB₀ (hfx.symm ▸ hyB₀)
    · rw [Finset.mem_singleton.mp hy1] at hyB₀
      have ha1 : (a + 1) % m = (2 * j + 1 + 2 * t) % m := by
        dsimp only [a]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; ring
      exact hnot_odd t hlt (ha1 ▸ hB₀sub hyB₀)
  · have htr_eq : t = r := by omega
    subst t
    let a := (2 * j + 1 + 2 * (r - 1)) % m
    have ham : a < m := Nat.mod_lt _ hm
    have he2 : circEdge m 2 a ∈ (circulant m 2).edges := by
      rw [hE2]; exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ham, rfl⟩
    rcases hB₀cov.2 _ he2 with ⟨y, hy⟩
    rcases Finset.mem_inter.mp hy with ⟨hyB₀, hyE⟩
    rw [h2edge a ham] at hyE
    rcases Finset.mem_insert.mp hyE with rfl | hy1
    · exact hnot_odd (r - 1) (by omega) (hB₀sub hyB₀)
    · rw [Finset.mem_singleton.mp hy1] at hyB₀
      have ha1 : (a + 1) % m = (2 * j + 2 * r) % m := by
        dsimp only [a]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      exact hxB₀ (hfx.symm ▸ ha1 ▸ hyB₀)

private lemma circulant_7_4_iso_blocker :
    Clutter.IsIso (circulant 7 4) (circulant 7 2).blocker := by
  have h := circulant_blocker_subset (r := 3) (by omega)
  let f : ℕ → ℕ := fun j => (2 * j) % 7
  refine ⟨f, h.1, Finset.Subset.antisymm ?_ h.2⟩
  -- Every minimal cover B of C_7^2 has an image preimage in C_7^4:
  -- since |B| ≥ 4 and every maximal independent set of C_7 has size 3 (checked via 128 bitmasks!),
  -- in fact if B ⊆ range 7 is a minimal cover of C_7^2, its complement I = range 7 \ B is an
  -- independent set of C_7 of size ≤ 3; if |I| ≤ 2, some vertex of B is non-adjacent to I,
  -- contradicting minimality! So |I| = 3, which on C_7 is uniquely {(a, a+2, a+4) % 7}!
  intro B hB
  change B ∈ (circulant 7 2).minCovers at hB
  rw [isMinCover_iff_mem_minCovers] at hB
  have hE2 : (circulant 7 2).edges = (Finset.range 7).image (circEdge 7 2) :=
    circulant_edges_eq (by omega) (by omega)
  have hcov_pair : ∀ a < 7, a ∈ B ∨ (a + 1) % 7 ∈ B := by
    intro a ha
    have he : circEdge 7 2 a ∈ (circulant 7 2).edges := by
      rw [hE2]; exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, rfl⟩
    rcases hB.1.2 _ he with ⟨x, hx⟩
    rcases Finset.mem_inter.mp hx with ⟨hxB, hxE⟩
    rcases Finset.mem_image.mp hxE with ⟨t, ht, rfl⟩
    have ht2 := Finset.mem_range.mp ht
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · left; simpa [Nat.mod_eq_of_lt ha] using hxB
    · right; exact hxB
  -- Every x ∈ B has at least one neighbor outside B (by minimality of B)
  have hmin_nbr : ∀ x ∈ B, (x + 1) % 7 ∉ B ∨ (x + 6) % 7 ∉ B := by
    intro x hx
    by_contra hboth
    push Not at hboth
    have hcov_er : (circulant 7 2).IsCover (B.erase x) := by
      refine ⟨(Finset.erase_subset x B).trans hB.1.1, ?_⟩
      intro e he
      rw [hE2] at he
      rcases Finset.mem_image.mp he with ⟨a, ha, rfl⟩
      have ha7 : a < 7 := Finset.mem_range.mp ha
      have ha_in : a ∈ circEdge 7 2 a := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega),
        by simp [Nat.mod_eq_of_lt ha7]⟩
      have ha1_in : (a + 1) % 7 ∈ circEdge 7 2 a := Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
      by_cases hax : a = x
      · subst hax
        exact ⟨(a + 1) % 7, Finset.mem_inter.mpr
          ⟨Finset.mem_erase.mpr ⟨by omega, hboth.1⟩, ha1_in⟩⟩
      · by_cases ha1x : (a + 1) % 7 = x
        · have hx7 : x < 7 := Finset.mem_range.mp (hB.1.1 hx)
          have ha_eq : a = (x + 6) % 7 := by omega
          exact ⟨a, Finset.mem_inter.mpr
            ⟨Finset.mem_erase.mpr ⟨hax, ha_eq ▸ hboth.2⟩, ha_in⟩⟩
        · rcases hcov_pair a ha7 with h1 | h2
          · exact ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hax, h1⟩, ha_in⟩⟩
          · exact ⟨(a + 1) % 7, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨ha1x, h2⟩, ha1_in⟩⟩
    have hEq := hB.2 (B.erase x) (Finset.mem_powerset.mpr ((Finset.erase_subset x B).trans hB.1.1))
      hcov_er (Finset.erase_subset x B)
    exact (Finset.mem_erase.mp (hEq.symm ▸ hx)).1 rfl
  -- Encode B as a 7-bit mask; by pure-kernel decide over 128 masks, B = (circEdge 7 4 j).image f!
  have hB_in_range : ∀ x ∈ B, x < 7 := fun x hx => Finset.mem_range.mp (hB.1.1 hx)
  -- Check via a tiny Bool function on 7 Booleans!
  let p : Fin 7 → Bool := fun i => decide (i.1 ∈ B)
  have hp_cov : ∀ a : Fin 7, p a = true ∨ p ⟨(a.1 + 1) % 7, Nat.mod_lt _ (by omega)⟩ = true := by
    intro a
    rcases hcov_pair a.1 a.2 with h1 | h2
    · left; simp [p, h1]
    · right; simp [p, h2]
  have hp_min : ∀ a : Fin 7, p a = true →
      p ⟨(a.1 + 1) % 7, Nat.mod_lt _ (by omega)⟩ = false ∨
      p ⟨(a.1 + 6) % 7, Nat.mod_lt _ (by omega)⟩ = false := by
    intro a ha
    have haB : a.1 ∈ B := of_decide_eq_true ha
    rcases hmin_nbr a.1 haB with h1 | h2
    · left; simp [p, h1]
    · right; simp [p, h2]
  have hex_j : ∃ j < 7, ∀ a : Fin 7, p a = decide (a.1 ∈ (circEdge 7 4 j).image f) := by
    -- Check all 128 functions b0..b6 : Bool by `cases` or `decide` on Fin 7 → Bool?
    -- Wait: 7 nested `Bool` variables = 2^7 = 128 cases, instant by `decide`!
    have hall : ∀ (b0 b1 b2 b3 b4 b5 b6 : Bool),
        let g : ℕ → Bool := fun x => match x with
          | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | _ => b6
        (∀ a ∈ List.range 7, g a = true ∨ g ((a + 1) % 7) = true) →
        (∀ a ∈ List.range 7, g a = true → g ((a + 1) % 7) = false ∨ g ((a + 6) % 7) = false) →
        ∃ j ∈ List.range 7, ∀ a ∈ List.range 7,
          g a = ((List.range 4).any (fun t => decide (((2 * (j + t)) % 7) = a))) := by
      decide
    let g : ℕ → Bool := fun x => match x with
      | 0 => p 0 | 1 => p 1 | 2 => p 2 | 3 => p 3 | 4 => p 4 | 5 => p 5 | _ => p 6
    have hgp : ∀ (a : Fin 7), g a.1 = p a := by
      intro ⟨av, hav⟩
      rcases (show av = 0 ∨ av = 1 ∨ av = 2 ∨ av = 3 ∨ av = 4 ∨ av = 5 ∨ av = 6 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have h1 : ∀ a ∈ List.range 7, g a = true ∨ g ((a + 1) % 7) = true := by
      intro a ha
      have ha7 : a < 7 := List.mem_range.mp ha
      rw [hgp ⟨a, ha7⟩, hgp ⟨(a + 1) % 7, Nat.mod_lt _ (by omega)⟩]
      exact hp_cov ⟨a, ha7⟩
    have h2 : ∀ a ∈ List.range 7, g a = true →
        g ((a + 1) % 7) = false ∨ g ((a + 6) % 7) = false := by
      intro a ha hga
      have ha7 : a < 7 := List.mem_range.mp ha
      rw [hgp ⟨a, ha7⟩] at hga
      rw [hgp ⟨(a + 1) % 7, Nat.mod_lt _ (by omega)⟩, hgp ⟨(a + 6) % 7, Nat.mod_lt _ (by omega)⟩]
      exact hp_min ⟨a, ha7⟩ hga
    rcases hall (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) h1 h2 with ⟨j, hj, hmatch⟩
    refine ⟨j, List.mem_range.mp hj, fun a => ?_⟩
    have hm : g a.1 = ((List.range 4).any (fun t => decide (((2 * (j + t)) % 7) = a.1))) :=
      hmatch a.1 (List.mem_range.mpr a.2)
    rw [hgp a] at hm
    rw [hm, Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
    simp only [List.mem_range, decide_eq_true_eq, Finset.mem_image, circEdge, Finset.mem_range, f]
    constructor
    · rintro ⟨t, ht, hEq⟩
      refine ⟨(j + t) % 7, ⟨t, ht, rfl⟩, ?_⟩
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      exact hEq
    · rintro ⟨_, ⟨t, ht, rfl⟩, hEq⟩
      refine ⟨t, ht, ?_⟩
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod] at hEq
      exact hEq
  rcases hex_j with ⟨j, hj, hmatch⟩
  rw [circulant_edges_eq (by omega) (by omega), circulantEdges_eq_image]
  refine Finset.mem_image.mpr ⟨circEdge 7 4 j, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩, ?_⟩
  ext x
  by_cases hx7 : x < 7
  · have hm := hmatch ⟨x, hx7⟩
    dsimp only [p] at hm
    exact (decide_eq_decide.mp hm).symm
  · constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨_, _, rfl⟩
      exact absurd (Nat.mod_lt _ (by omega)) hx7
    · intro hx; exact absurd (hB_in_range x hx) hx7

private lemma circulant_blocker_ssubset {r : ℕ} (hr : 4 ≤ r) :
    ∃ f : ℕ → ℕ,
      Set.BijOn f (Finset.range (2 * r + 1) : Set ℕ) (Finset.range (2 * r + 1) : Set ℕ) ∧
      (circulant (2 * r + 1) (r + 1)).edges.image (Finset.image f) ⊂
        (circulant (2 * r + 1) 2).blocker.edges := by
  set m := 2 * r + 1
  have hm : 0 < m := by omega
  let f : ℕ → ℕ := fun j => (2 * j) % m
  have hbase := circulant_blocker_subset (r := r) (by omega)
  have hbij : Set.BijOn f (Finset.range m : Set ℕ) (Finset.range m : Set ℕ) := hbase.1
  have hsub : (circulant m (r + 1)).edges.image (Finset.image f) ⊆ (circulant m 2).blocker.edges := hbase.2
  have hE2 : (circulant m 2).edges = (Finset.range m).image (circEdge m 2) :=
    circulant_edges_eq hm (by omega)
  have hEr : (circulant m (r + 1)).edges = (Finset.range m).image (circEdge m (r + 1)) :=
    circulant_edges_eq hm (by omega)
  have h2edge : ∀ a < m, circEdge m 2 a = {a, (a + 1) % m} := by
    intro a ha
    ext x
    simp only [circEdge, Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · left; simp [Nat.mod_eq_of_lt ha]
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, by simp [Nat.mod_eq_of_lt ha]⟩
      · exact ⟨1, by omega, rfl⟩
  let I : Finset ℕ := ({0, 3, 6} : Finset ℕ) ∪ (Finset.range (r - 4)).image (fun s => 8 + 2 * s)
  have hI_sub : I ⊆ Finset.range m := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rw [Finset.mem_range]; rcases h1 with rfl | rfl | rfl <;> omega
    · rcases Finset.mem_image.mp h2 with ⟨s, hs, rfl⟩
      have := Finset.mem_range.mp hs
      rw [Finset.mem_range]; omega
  have hI_card : I.card = r - 1 := by
    have hdisj : Disjoint ({0, 3, 6} : Finset ℕ) ((Finset.range (r - 4)).image (fun s => 8 + 2 * s)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨s, _, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
      omega
    rw [Finset.card_union_of_disjoint hdisj]
    have hc1 : ({0, 3, 6} : Finset ℕ).card = 3 := by decide
    have hc2 : ((Finset.range (r - 4)).image (fun s => 8 + 2 * s)).card = r - 4 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
    omega
  let B_big : Finset ℕ := Finset.range m \ I
  have hBbig_mem : B_big ∈ (circulant m 2).blocker.edges := by
    change B_big ∈ (circulant m 2).minCovers
    rw [isMinCover_iff_mem_minCovers]
    have hI_mem : ∀ x, x ∈ I ↔ x = 0 ∨ x = 3 ∨ x = 6 ∨ (∃ s < r - 4, x = 8 + 2 * s) := by
      intro x
      simp only [I, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_range]
      tauto
    have hI_indep : ∀ a < m, ¬ (a ∈ I ∧ (a + 1) % m ∈ I) := by
      intro a ham ⟨ha, ha1⟩
      rw [hI_mem] at ha ha1
      by_cases hlast : a + 1 < m
      · rw [Nat.mod_eq_of_lt hlast] at ha1
        rcases ha with rfl | rfl | rfl | ⟨s, hs, rfl⟩ <;>
        rcases ha1 with h | h | h | ⟨s', hs', h⟩ <;> omega
      · have ha_eq : a = m - 1 := by omega
        rcases ha with rfl | rfl | rfl | ⟨s, hs, h⟩ <;> omega
    have hI_max : ∀ x ∈ B_big, ∃ y ∈ I, y = (x + 1) % m ∨ x = (y + 1) % m := by
      intro x hx
      have hxm : x < m := Finset.mem_range.mp (Finset.mem_sdiff.mp hx).1
      have hxnotI : x ∉ I := (Finset.mem_sdiff.mp hx).2
      rw [hI_mem] at hxnotI
      by_cases hx1 : x = 1
      · subst hx1; exact ⟨0, (hI_mem 0).mpr (Or.inl rfl), Or.inr (by simp [Nat.mod_eq_of_lt (by omega : 1 < m)])⟩
      · by_cases hx2 : x = 2
        · subst hx2; exact ⟨3, (hI_mem 3).mpr (Or.inr (Or.inl rfl)), Or.inl (by simp [Nat.mod_eq_of_lt (by omega : 3 < m)])⟩
        · by_cases hx4 : x = 4
          · subst hx4; exact ⟨3, (hI_mem 3).mpr (Or.inr (Or.inl rfl)), Or.inr (by simp [Nat.mod_eq_of_lt (by omega : 4 < m)])⟩
          · by_cases hx5 : x = 5
            · subst hx5; exact ⟨6, (hI_mem 6).mpr (Or.inr (Or.inr (Or.inl rfl))), Or.inl (by simp [Nat.mod_eq_of_lt (by omega : 6 < m)])⟩
            · by_cases hx7 : x = 7
              · subst hx7; exact ⟨6, (hI_mem 6).mpr (Or.inr (Or.inr (Or.inl rfl))), Or.inr (by simp [Nat.mod_eq_of_lt (by omega : 7 < m)])⟩
              · by_cases hxlast : x = m - 1
                · subst hxlast
                  refine ⟨0, (hI_mem 0).mpr (Or.inl rfl), Or.inl ?_⟩
                  have : m - 1 + 1 = m := by omega
                  rw [this, Nat.mod_self]
                · have hx_ge8 : 8 ≤ x := by omega
                  have hx_odd : x % 2 = 1 := by
                    by_contra hev
                    apply hxnotI
                    right; right; right
                    exact ⟨(x - 8) / 2, by omega, by omega⟩
                  by_cases hx9 : x = 9
                  · subst hx9
                    refine ⟨8, (hI_mem 8).mpr (Or.inr (Or.inr (Or.inr ⟨0, by omega, by omega⟩))), Or.inr ?_⟩
                    rw [Nat.mod_eq_of_lt (by omega)]
                  · refine ⟨x - 1, (hI_mem (x - 1)).mpr (Or.inr (Or.inr (Or.inr ⟨(x - 9) / 2, by omega, by omega⟩))), Or.inr ?_⟩
                    have : x - 1 + 1 = x := by omega
                    rw [this, Nat.mod_eq_of_lt hxm]
    have hBbig_cov : (circulant m 2).IsCover B_big := by
      refine ⟨Finset.sdiff_subset, ?_⟩
      intro e he
      rw [hE2] at he
      rcases Finset.mem_image.mp he with ⟨a, ha, rfl⟩
      have ham : a < m := Finset.mem_range.mp ha
      rw [h2edge a ham]
      by_cases haI : a ∈ I
      · have ha1_notI : (a + 1) % m ∉ I := fun h => hI_indep a ham ⟨haI, h⟩
        exact ⟨(a + 1) % m, Finset.mem_inter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hm), ha1_notI⟩,
           Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩
      · exact ⟨a, Finset.mem_inter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨ha, haI⟩, Finset.mem_insert_self _ _⟩⟩
    refine ⟨hBbig_cov, ?_⟩
    intro B₀ _ hB₀cov hB₀sub
    apply Finset.Subset.antisymm hB₀sub
    intro x hx
    by_contra hx0
    rcases hI_max x hx with ⟨y, hyI, hy_eq | hx_eq⟩
    · have hxm : x < m := Finset.mem_range.mp (Finset.mem_sdiff.mp hx).1
      have he : circEdge m 2 x ∈ (circulant m 2).edges := by
        rw [hE2]; exact Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr hxm, rfl⟩
      rcases hB₀cov.2 _ he with ⟨z, hz⟩
      rcases Finset.mem_inter.mp hz with ⟨hzB₀, hzE⟩
      rw [h2edge x hxm] at hzE
      rcases Finset.mem_insert.mp hzE with rfl | hz1
      · exact hx0 hzB₀
      · rw [Finset.mem_singleton.mp hz1, ← hy_eq] at hzB₀
        exact (Finset.mem_sdiff.mp (hB₀sub hzB₀)).2 hyI
    · have hym : y < m := Finset.mem_range.mp (hI_sub hyI)
      have he : circEdge m 2 y ∈ (circulant m 2).edges := by
        rw [hE2]; exact Finset.mem_image.mpr ⟨y, Finset.mem_range.mpr hym, rfl⟩
      rcases hB₀cov.2 _ he with ⟨z, hz⟩
      rcases Finset.mem_inter.mp hz with ⟨hzB₀, hzE⟩
      rw [h2edge y hym] at hzE
      rcases Finset.mem_insert.mp hzE with rfl | hz1
      · exact (Finset.mem_sdiff.mp (hB₀sub hzB₀)).2 hyI
      · rw [Finset.mem_singleton.mp hz1, ← hx_eq] at hzB₀
        exact hx0 hzB₀
  have hBbig_not : B_big ∉ (circulant m (r + 1)).edges.image (Finset.image f) := by
    intro hmem
    rw [hEr] at hmem
    rcases Finset.mem_image.mp hmem with ⟨e, he, hEq⟩
    rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
    have hc1 : B_big.card = r + 2 := by
      dsimp only [B_big]
      rw [Finset.card_sdiff_of_subset hI_sub, Finset.card_range, hI_card]
      omega
    have hc2 : ((circEdge m (r + 1) j).image f).card = r + 1 := by
      rw [Finset.card_image_of_injOn (hbij.2.1.mono (circEdge_subset_range m (r + 1) j hm)),
          circEdge_card (by omega)]
    rw [hEq] at hc2
    omega
  exact ⟨f, hbij, Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq => hBbig_not (hEq ▸ hBbig_mem)⟩⟩

/-! ## Theorem 3.3(4): `r ≥ 4` Explicit Triangle-Minor Collapse (`C_3^2 ≅ J_2`) -/

private lemma circulant_3_2_props (r : ℕ) (hr : 4 ≤ r) :
    Clutter.IsIso (circulant 3 2) (Jk 2) ∧
    (circulant 3 2).tau = 2 ∧
    (circulant 3 2).tauR r = (3 * r + 1) / 2 ∧
    (circulant 3 2).tauR r < 2 * r := by
  have hE32 : (circulant 3 2).edges = {{0, 1}, {1, 2}, {0, 2}} := by
    rw [circulant_edges_eq (by omega) (by omega)]; decide
  have hJk2 : (Jk 2).edges = {{0, 1}, {1, 2}, {0, 2}} := by
    rw [Jk_edges_eq (by omega)]; decide
  have hiso : Clutter.IsIso (circulant 3 2) (Jk 2) := by
    refine ⟨id, Set.bijOn_id _, ?_⟩
    rw [hJk2, hE32]; decide
  have hempty : ∅ ∉ (circulant 3 2).edges := by rw [hE32]; decide
  have htau : (circulant 3 2).tau = 2 := by
    have hcov : (circulant 3 2).IsCover ({0, 1} : Finset ℕ) := by
      unfold IsCover; rw [hE32]
      change ({0, 1} : Finset ℕ) ⊆ Finset.range 3 ∧ _; decide
    have hle : (circulant 3 2).tau ≤ 2 := tau_le_card_of_isCover hcov
    rcases exists_optimal_minSizeCover hempty with ⟨B, hB, hBcard⟩
    have hBmin : (circulant 3 2).IsMinCover B :=
      isMinCover_iff_mem_minCovers.mp (Finset.mem_filter.mp hB).1
    have hall : ∀ S ∈ (Finset.range 3).powerset,
        (∀ e ∈ ({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset ℕ)), (S ∩ e).Nonempty) → 2 ≤ S.card := by
      decide
    have hge := hall B (Finset.mem_powerset.mpr hBmin.1.1) (fun e he => hBmin.1.2 e (hE32 ▸ he))
    omega
  have htauR : (circulant 3 2).tauR r = (3 * r + 1) / 2 := by
    apply le_antisymm
    · let y : ℕ → ℕ := fun v => if v = 0 then r / 2 else (r + 1) / 2
      have hy : (circulant 3 2).IsRCover r y := by
        intro e he
        rw [hE32] at he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]; simp [y]; omega
        · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]; simp [y]; omega
        · rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 2)]; simp [y]; omega
      have h1 := tauRW_le_of_isRCover (w := fun _ => 1) hempty hy
      have hsum : ∑ v ∈ (circulant 3 2).ground, 1 * y v = (3 * r + 1) / 2 := by
        change ∑ v ∈ Finset.range 3, 1 * y v = _
        have h3 : ∑ v ∈ Finset.range 3, 1 * y v = y 0 + y 1 + y 2 := by
          simp [Finset.sum_range_succ, add_assoc]
        rw [h3]
        have hy0 : y 0 = r / 2 := rfl
        have hy1 : y 1 = (r + 1) / 2 := rfl
        have hy2 : y 2 = (r + 1) / 2 := rfl
        rw [hy0, hy1, hy2]
        rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> omega
      rw [hsum] at h1
      exact h1
    · rcases exists_optimal_isRCover_nat hempty (fun _ => 1) (r := r) with ⟨y, hy, hcost⟩
      have h01 : r ≤ y 0 + y 1 := by
        have h := hy {0, 1} (by rw [hE32]; decide)
        rwa [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] at h
      have h12 : r ≤ y 1 + y 2 := by
        have h := hy {1, 2} (by rw [hE32]; decide)
        rwa [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at h
      have h02 : r ≤ y 0 + y 2 := by
        have h := hy {0, 2} (by rw [hE32]; decide)
        rwa [Finset.sum_pair (by decide : (0 : ℕ) ≠ 2)] at h
      have hsum : ∑ v ∈ (circulant 3 2).ground, 1 * y v = y 0 + y 1 + y 2 := by
        change ∑ v ∈ Finset.range 3, 1 * y v = _
        simp [Finset.sum_range_succ, add_assoc]
      rw [hsum] at hcost
      have hcost' : (circulant 3 2).tauR r = y 0 + y 1 + y 2 := hcost
      omega
  exact ⟨hiso, htau, htauR, by omega⟩

private lemma NStar_triangle_minor_iso {r : ℕ} (hr : 4 ≤ r) :
    let n := nStarOrder r
    let L := r - 1
    let K := nStarTriangleK r
    let Mtri := (NStar r).minor (Finset.range n \ K) (K \ ({0, 1, L} : Finset ℕ))
    Clutter.IsIso Mtri (circulant 3 2) ∧
    ¬ (NStar r).IsMinorMinimalNonRIdeal r := by
  intro n L K Mtri
  have hr3 : 3 ≤ r := by omega
  have hL3 : 3 ≤ L := by omega
  have hn_pos : 0 < n := nStarOrder_pos hr3
  have hn_def : n = L * (2 * r + 1) := rfl
  have hrn : r ≤ n := le_of_lt (r_lt_nStarOrder hr3)
  have hE_eq : (NStar r).edges = NStarEdges r := NStar_edges_eq hr3
  -- Handy explicit size inequalities for r ≥ 4 (L = r - 1 ≥ 3, n = L * (2*r + 1) ≥ 27)
  have hn_ge27 : 27 ≤ n := by
    have : 3 * 9 ≤ L * (2 * r + 1) := Nat.mul_le_mul hL3 (by omega)
    omega
  have hL_lt_n : 4 * L < n := by
    have : L * 4 < L * (2 * r + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    linarith
  have hrL_gap : r * L + L + 2 < n := by
    have h1 : (r + 1) * L + r * L = n := by rw [hn_def]; ring
    have h2 : 4 * L ≤ r * L := Nat.mul_le_mul_right L hr
    have h3 : (r + 1) * L = r * L + L := by ring
    omega
  have hK_sub : K ⊆ Finset.range n := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨t, _, rfl⟩
      exact Finset.mem_range.mpr (Nat.mod_lt _ hn_pos)
    · rcases Finset.mem_image.mp h2 with ⟨t, ht, rfl⟩
      have ht' : t < r - 1 := Finset.mem_range.mp ht
      rw [Finset.mem_range]
      have hle : (t + 2) * L ≤ r * L := Nat.mul_le_mul_right L (by omega)
      change (t + 2) * L < n
      omega
  have hK_mem : ∀ x < n, x ∈ K ↔
      x ≤ L + 1 ∨ n + 1 - L ≤ x ∨ ∃ j, 2 ≤ j ∧ j ≤ r ∧ x = j * L := by
    intro x hxn
    simp only [K, nStarTriangleK, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · by_cases ht' : t < L - 1
        · right; left
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        · left
          have h1 : n + 1 - L + t = n + (t + 1 - L) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          omega
      · right; right
        exact ⟨t + 2, by omega, by omega, rfl⟩
    · rintro (hx1 | hx2 | ⟨j, hj1, hj2, rfl⟩)
      · left
        refine ⟨x + L - 1, by omega, ?_⟩
        have h1 : n + 1 - L + (x + L - 1) = n + x := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hxn]
      · left
        refine ⟨x - (n + 1 - L), by omega, ?_⟩
        have h1 : n + 1 - L + (x - (n + 1 - L)) = x := by omega
        rw [h1, Nat.mod_eq_of_lt hxn]
      · right
        exact ⟨j - 2, by omega, by congr 1; omega⟩
  have h01L_sub_K : ({0, 1, L} : Finset ℕ) ⊆ K := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (hK_mem 0 hn_pos).mpr (Or.inl (by omega))
    · exact (hK_mem 1 (by omega)).mpr (Or.inl (by omega))
    · exact (hK_mem L (by omega)).mpr (Or.inl (by omega))
  have hMtri_ground : Mtri.ground = {0, 1, L} := by
    change (Finset.range n \ (Finset.range n \ K)) \ (K \ ({0, 1, L} : Finset ℕ)) = {0, 1, L}
    rw [Finset.sdiff_sdiff_eq_self hK_sub, Finset.sdiff_sdiff_eq_self h01L_sub_K]
  have hdel_edges : ∀ e, e ∈ ((NStar r).delete (Finset.range n \ K)).edges ↔
      e ∈ NStarEdges r ∧ e ⊆ K := by
    intro e
    change e ∈ (NStar r).edges.filter (fun f => Disjoint f (Finset.range n \ K)) ↔ _
    rw [Finset.mem_filter, hE_eq]
    constructor
    · rintro ⟨he, hdisj⟩
      refine ⟨he, fun x hx => ?_⟩
      have hxn : x ∈ Finset.range n := (NStar r).subset_ground e (hE_eq.symm ▸ he) hx
      by_contra hxK
      exact Finset.disjoint_left.mp hdisj hx (Finset.mem_sdiff.mpr ⟨hxn, hxK⟩)
    · rintro ⟨he, hsub⟩
      refine ⟨he, Finset.disjoint_left.mpr fun x hx hxs => (Finset.mem_sdiff.mp hxs).2 (hsub hx)⟩
  have hsdiff_eq : ∀ e : Finset ℕ, e ⊆ K → e \ (K \ ({0, 1, L} : Finset ℕ)) = e ∩ {0, 1, L} := by
    intro e he
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ⟨hxe, hnot⟩
      refine ⟨hxe, ?_⟩
      by_contra hx3
      exact hnot ⟨he hxe, hx3⟩
    · rintro ⟨hxe, hx3⟩
      exact ⟨hxe, fun h => h.2 hx3⟩
  let raw := (((NStar r).delete (Finset.range n \ K)).edges).image (fun e => e \ (K \ ({0, 1, L} : Finset ℕ)))
  have h01_in : ({0, 1} : Finset ℕ) ∈ raw := by
    have hsub : circEdge n r (n - 1) ⊆ K := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      have htr : t < r := Finset.mem_range.mp ht
      by_cases ht0 : t = 0
      · subst ht0
        rw [add_zero, Nat.mod_eq_of_lt (by omega)]
        exact (hK_mem (n - 1) (by omega)).mpr (Or.inr (Or.inl (by omega)))
      · have h1 : n - 1 + t = n + (t - 1) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        exact (hK_mem (t - 1) (by omega)).mpr (Or.inl (by omega))
    refine Finset.mem_image.mpr ⟨circEdge n r (n - 1), ?_, ?_⟩
    · rw [hdel_edges, NStarEdges, circulantEdges_eq_image]
      exact ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨n - 1, Finset.mem_range.mpr (by omega), rfl⟩), hsub⟩
    · rw [hsdiff_eq _ hsub]
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        mem_circEdge_iff hn_pos hrn (by omega : n - 1 < n)]
      constructor
      · rintro ⟨⟨_, hdist⟩, rfl | rfl | rfl⟩
        · left; rfl
        · right; rfl
        · exfalso
          have h1 : L + n - (n - 1) = L + 1 := by omega
          rw [h1, Nat.mod_eq_of_lt (by omega)] at hdist
          omega
      · rintro (rfl | rfl)
        · refine ⟨⟨hn_pos, ?_⟩, Or.inl rfl⟩
          have : (0 + n - (n - 1)) % n = 1 := by
            have h1 : 0 + n - (n - 1) = 1 := by omega
            rw [h1, Nat.mod_eq_of_lt (by omega)]
          rw [this]; omega
        · refine ⟨⟨by omega, ?_⟩, Or.inr (Or.inl rfl)⟩
          have : (1 + n - (n - 1)) % n = 2 := by
            have h1 : 1 + n - (n - 1) = 2 := by omega
            rw [h1, Nat.mod_eq_of_lt (by omega)]
          rw [this]; omega
  have h1L_in : ({1, L} : Finset ℕ) ∈ raw := by
    have hsub : circEdge n r 1 ⊆ K := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      have htr : t < r := Finset.mem_range.mp ht
      rw [Nat.mod_eq_of_lt (by omega : 1 + t < n)]
      exact (hK_mem (1 + t) (by omega)).mpr (Or.inl (by omega))
    refine Finset.mem_image.mpr ⟨circEdge n r 1, ?_, ?_⟩
    · rw [hdel_edges, NStarEdges, circulantEdges_eq_image]
      exact ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩), hsub⟩
    · rw [hsdiff_eq _ hsub]
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        mem_circEdge_iff hn_pos hrn (by omega : 1 < n)]
      constructor
      · rintro ⟨⟨_, hdist⟩, rfl | rfl | rfl⟩
        · exfalso
          have h1 : (0 + n - 1) % n = n - 1 := by
            have : 0 + n - 1 = n - 1 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [h1] at hdist
          omega
        · left; rfl
        · right; rfl
      · rintro (rfl | rfl)
        · refine ⟨⟨by omega, ?_⟩, Or.inr (Or.inl rfl)⟩
          have : 1 + n - 1 = n := by omega
          rw [this, Nat.mod_self]; omega
        · refine ⟨⟨by omega, ?_⟩, Or.inr (Or.inr rfl)⟩
          have : L + n - 1 = n + (L - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
  have h0L_in : ({0, L} : Finset ℕ) ∈ raw := by
    have hsub : nStarWEdge r 0 ⊆ K := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      have htr : t < r + 1 := Finset.mem_range.mp ht
      rw [zero_add, Nat.mod_eq_of_lt (by omega : t < 2 * r + 1)]
      have hlt : L * t < n := by
        rw [hn_def]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      rw [hK_mem (L * t) hlt]
      by_cases ht2 : t ≤ 1
      · left; rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> omega
      · right; right; exact ⟨t, by omega, by omega, mul_comm L t⟩
    refine Finset.mem_image.mpr ⟨nStarWEdge r 0, ?_, ?_⟩
    · rw [hdel_edges, NStarEdges, nStarWEdges_eq_image]
      exact ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩), hsub⟩
    · rw [hsdiff_eq _ hsub]
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, nStarWEdge,
        Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨t, ht, rfl⟩, h0 | h1 | hL⟩
        · left; exact h0
        · exfalso
          have hdiv : L ∣ 1 := ⟨(0 + t) % (2 * r + 1), h1.symm⟩
          have := Nat.le_of_dvd (by omega) hdiv
          omega
        · right; exact hL
      · rintro (rfl | rfl)
        · exact ⟨⟨0, by omega, by simp⟩, Or.inl rfl⟩
        · exact ⟨⟨1, by omega, by
            rw [zero_add, Nat.mod_eq_of_lt (show 1 < 2 * r + 1 by omega), mul_one]⟩,
            Or.inr (Or.inr rfl)⟩
  have hraw_sup : ∀ f ∈ raw, ({0, 1} : Finset ℕ) ⊆ f ∨ ({1, L} : Finset ℕ) ⊆ f ∨ ({0, L} : Finset ℕ) ⊆ f := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨e, he, rfl⟩
    rw [hdel_edges] at he
    rcases he with ⟨heN, heK⟩
    rw [hsdiff_eq e heK]
    rw [NStarEdges, circulantEdges_eq_image, nStarWEdges_eq_image] at heN
    rcases Finset.mem_union.mp heN with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨i, hi, rfl⟩
      have hin : i < n := Finset.mem_range.mp hi
      have hno_tail : ∀ x ∈ circEdge n r i, x ≤ L + 1 ∨ n + 1 - L ≤ x := by
        intro x hx
        have hxn : x < n := Finset.mem_range.mp (circEdge_subset_range n r i hn_pos hx)
        rcases (hK_mem x hxn).mp (heK hx) with hle | hge | ⟨j, hj2, hjr, rfl⟩
        · exact Or.inl hle
        · exact Or.inr hge
        · exfalso
          rcases Finset.mem_image.mp hx with ⟨t, ht, htEq⟩
          have htr : t < r := Finset.mem_range.mp ht
          have hjL_le : j * L ≤ r * L := Nat.mul_le_mul_right L hjr
          have hjL_ge : 2 * L ≤ j * L := Nat.mul_le_mul_right L hj2
          have hnotK_plus : j * L + 1 ∉ K := by
            rw [hK_mem (j * L + 1) (by omega)]
            rintro (h1 | h2 | ⟨j', _, _, hEq⟩)
            · omega
            · omega
            · have hdiv : L ∣ 1 := by
                have hA : L ∣ j * L := dvd_mul_left L j
                have hB : L ∣ j' * L := dvd_mul_left L j'
                rw [← hEq] at hB
                exact (Nat.dvd_add_right hA).mp hB
              have := Nat.le_of_dvd (by omega) hdiv; omega
          have hnotK_minus : j * L - 1 ∉ K := by
            rw [hK_mem (j * L - 1) (by omega)]
            rintro (h1 | h2 | ⟨j', _, _, hEq⟩)
            · omega
            · omega
            · have hdiv : L ∣ 1 := by
                have hA : L ∣ j' * L := dvd_mul_left L j'
                have hB : L ∣ j * L := dvd_mul_left L j
                have hsum : j' * L + 1 = j * L := by omega
                rw [← hsum] at hB
                exact (Nat.dvd_add_right hA).mp hB
              have := Nat.le_of_dvd (by omega) hdiv; omega
          by_cases ht_last : t + 1 < r
          · have hmem : (i + (t + 1)) % n ∈ circEdge n r i :=
              Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr ht_last, rfl⟩
            have hval : (i + (t + 1)) % n = j * L + 1 := by
              have : i + (t + 1) = (i + t) + 1 := by omega
              rw [this, Nat.add_mod, htEq,
                  Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : j * L + 1 < n)]
            exact hnotK_plus (hval ▸ heK hmem)
          · have ht_pos : 1 ≤ t := by omega
            have hmem : (i + (t - 1)) % n ∈ circEdge n r i :=
              Finset.mem_image.mpr ⟨t - 1, Finset.mem_range.mpr (by omega), rfl⟩
            have hval : (i + (t - 1)) % n = j * L - 1 := by
              have h1 : ((i + (t - 1)) % n + 1) % n = j * L := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                have : i + (t - 1) + 1 = i + t := by omega
                rw [this, htEq]
              have hlt : (i + (t - 1)) % n < n := Nat.mod_lt _ hn_pos
              by_cases hlast : (i + (t - 1)) % n + 1 < n
              · rw [Nat.mod_eq_of_lt hlast] at h1; omega
              · have : (i + (t - 1)) % n + 1 = n := by omega
                rw [this, Nat.mod_self] at h1; omega
            exact hnotK_minus (hval ▸ heK hmem)
      have hi_arc := hno_tail i (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega),
        by simp [Nat.mod_eq_of_lt hin]⟩)
      rcases hi_arc with hi_le | hi_ge
      · have hend := hno_tail ((i + (r - 1)) % n)
          (Finset.mem_image.mpr ⟨r - 1, Finset.mem_range.mpr (by omega), rfl⟩)
        rw [Nat.mod_eq_of_lt (by omega : i + (r - 1) < n)] at hend
        have hi1 : i ≤ 1 := by
          rcases hend with h1 | h2 <;> omega
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · left
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩,
              Finset.mem_insert_self _ _⟩
          · rw [Finset.mem_singleton.mp hx1]
            exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega),
              by rw [zero_add, Nat.mod_eq_of_lt (by omega)]⟩,
              Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
        · right; left
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxL
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega),
              by rw [add_zero, Nat.mod_eq_of_lt (by omega)]⟩,
              Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
          · rw [Finset.mem_singleton.mp hxL]
            refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨L - 1, Finset.mem_range.mpr (by omega), ?_⟩,
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
            have h1 : 1 + (L - 1) = L := by omega
            rw [h1, Nat.mod_eq_of_lt (by omega)]
      · left
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨n - i, Finset.mem_range.mpr (by omega), ?_⟩,
            Finset.mem_insert_self _ _⟩
          have : i + (n - i) = n := by omega
          rw [this, Nat.mod_self]
        · rw [Finset.mem_singleton.mp hx1]
          refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨n - i + 1, Finset.mem_range.mpr (by omega), ?_⟩,
            Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
          have : i + (n - i + 1) = n + 1 := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
      have hKW_sub : nStarWEdge r j ⊆ nStarWEdge r 0 := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
        set u := (j + t) % (2 * r + 1)
        have hu_lt : u < 2 * r + 1 := Nat.mod_lt _ (by omega)
        have hLu_lt : L * u < n := by rw [hn_def]; exact Nat.mul_lt_mul_of_pos_left hu_lt (by omega)
        have hLuK := (hK_mem (L * u) hLu_lt).mp (heK hx)
        have hu_le_r : u ≤ r := by
          rcases hLuK with h1 | h2 | ⟨j', _, hjr, hEq⟩
          · by_contra hgt
            have : L * 2 ≤ L * u := Nat.mul_le_mul_left L (by omega)
            omega
          · have : L * u ≤ L * (2 * r) := Nat.mul_le_mul_left L (by omega)
            have : L * (2 * r) + L = n := by rw [hn_def]; ring
            omega
          · have : u = j' := Nat.eq_of_mul_eq_mul_left (by omega : 0 < L) (by rw [hEq, mul_comm])
            omega
        exact Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr (by omega),
          by rw [zero_add, Nat.mod_eq_of_lt hu_lt]⟩
      have hEq0 : nStarWEdge r j = nStarWEdge r 0 :=
        Finset.eq_of_subset_of_card_le hKW_sub (by rw [nStarWEdge_card hr3, nStarWEdge_card hr3])
      rw [hEq0]
      right; right
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxL
      · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩,
          Finset.mem_insert_self _ _⟩
      · rw [Finset.mem_singleton.mp hxL]
        refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), ?_⟩,
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
        rw [zero_add, Nat.mod_eq_of_lt (show 1 < 2 * r + 1 by omega), mul_one]
  have hMtri_edges : Mtri.edges = {{0, 1}, {1, L}, {0, L}} := by
    change minimalize raw = {{0, 1}, {1, L}, {0, L}}
    ext f
    simp only [mem_minimalize, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hf, hmin⟩
      rcases hraw_sup f hf with h | h | h
      · left; exact (hmin _ h01_in h).symm
      · right; left; exact (hmin _ h1L_in h).symm
      · right; right; exact (hmin _ h0L_in h).symm
    · rintro (rfl | rfl | rfl)
      · refine ⟨h01_in, fun f' hf' hsub => ?_⟩
        rcases hraw_sup f' hf' with h | h | h
        · exact Finset.Subset.antisymm hsub h
        · exfalso; have : L ∈ ({0, 1} : Finset ℕ) := hsub (h (Finset.mem_insert_of_mem (Finset.mem_singleton_self L)))
          simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
        · exfalso; have : L ∈ ({0, 1} : Finset ℕ) := hsub (h (Finset.mem_insert_of_mem (Finset.mem_singleton_self L)))
          simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
      · refine ⟨h1L_in, fun f' hf' hsub => ?_⟩
        rcases hraw_sup f' hf' with h | h | h
        · exfalso; have : 0 ∈ ({1, L} : Finset ℕ) := hsub (h (Finset.mem_insert_self 0 _))
          simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
        · exact Finset.Subset.antisymm hsub h
        · exfalso; have : 0 ∈ ({1, L} : Finset ℕ) := hsub (h (Finset.mem_insert_self 0 _))
          simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
      · refine ⟨h0L_in, fun f' hf' hsub => ?_⟩
        rcases hraw_sup f' hf' with h | h | h
        · exfalso; have : 1 ∈ ({0, L} : Finset ℕ) := hsub (h (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)))
          simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
        · exfalso; have : 1 ∈ ({0, L} : Finset ℕ) := hsub (h (Finset.mem_insert_self 1 _))
          simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
        · exact Finset.Subset.antisymm hsub h
  let g : ℕ → ℕ := fun x => if x = 0 then 0 else if x = 1 then 1 else 2
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = 1 := by simp [g]
  have hgL : g L = 2 := by simp [g, show L ≠ 0 by omega, show L ≠ 1 by omega]
  have hiso : Clutter.IsIso Mtri (circulant 3 2) := by
    refine ⟨g, ?_, ?_⟩
    · rw [hMtri_ground]
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
        change g x ∈ Finset.range 3
        rcases hx with rfl | rfl | rfl
        · rw [hg0]; decide
        · rw [hg1]; decide
        · rw [hgL]; decide
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          simp [hg0, hg1, hgL] at hxy ⊢
      · intro y hy
        change y ∈ Finset.range 3 at hy
        have hy3 := Finset.mem_range.mp hy
        rcases (show y = 0 ∨ y = 1 ∨ y = 2 by omega) with rfl | rfl | rfl
        · exact ⟨0, by simp, hg0⟩
        · exact ⟨1, by simp, hg1⟩
        · exact ⟨L, by simp, hgL⟩
    · rw [hMtri_edges, circulant_edges_eq (by omega) (by omega)]
      have h32 : circulantEdges 3 2 = {{0, 1}, {1, 2}, {0, 2}} := by decide
      rw [h32]
      ext e
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨{0, 1}, Or.inl rfl, by simp [hg0, hg1]⟩
        · exact ⟨{1, L}, Or.inr (Or.inl rfl), by simp [hg1, hgL]⟩
        · exact ⟨{0, L}, Or.inr (Or.inr rfl), by simp [hg0, hgL]⟩
      · rintro ⟨f, rfl | rfl | rfl, rfl⟩
        · left; simp [hg0, hg1]
        · right; left; simp [hg1, hgL]
        · right; right; simp [hg0, hgL]
  refine ⟨hiso, ?_⟩
  intro hmm
  have hDsub : Finset.range n \ K ⊆ (NStar r).ground := Finset.sdiff_subset
  have hCsub : K \ ({0, 1, L} : Finset ℕ) ⊆ (NStar r).ground := Finset.sdiff_subset.trans hK_sub
  have hdisj : Disjoint (Finset.range n \ K) (K \ ({0, 1, L} : Finset ℕ)) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  have hne : ((Finset.range n \ K) ∪ (K \ ({0, 1, L} : Finset ℕ))).Nonempty := by
    refine ⟨2 * L, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)⟩
    · exact (hK_mem (2 * L) (by omega)).mpr (Or.inr (Or.inr ⟨2, le_rfl, by omega, rfl⟩))
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hidM : Mtri.IsRIdeal r := hmm.2 _ _ hDsub hCsub hdisj hne
  have hisoJk2 : Clutter.IsIso Mtri (Jk 2) := hiso.trans (circulant_3_2_props r hr).1
  have hidJk2 : (Jk 2).IsRIdeal r := (hisoJk2.isRIdeal_iff (by omega)).mp hidM
  exact lemma_2_3_Jk_non_r_ideal (by omega) (by omega) hidJk2

/-! ## Theorem 3.3 (`thm:Nrstar`) -/

/-- Theorem 3.3 (`thm:Nrstar`): All-`r` (`r ≥ 3`) non-mni Lehman-core family `N_r*`
and `r ≥ 4` explicit `C_3^2 ≅ J_2` triangle-minor collapse. -/
theorem theorem_3_3_NStar_family_proved (r : ℕ) (hr : 3 ≤ r) :
    let n := nStarOrder r
    let W := nStarW r
    let Mdel := (NStar r).delete (Finset.range n \ W)
    ((NStar r).edges = NStarEdges r ∧
      (NStar r).minEdgeSize = r ∧
      (NStar r).tau = 2 * r - 1 ∧
      (NStar r).tauR r = n ∧
      n = r * (2 * r - 1) - 1 ∧
      n < r * (NStar r).tau) ∧
    (NStar r).HasLehmanCore ∧
    (¬ (NStar r).IsMNI ∧
      Clutter.IsIso Mdel (circulant (2 * r + 1) (r + 1)) ∧
      ¬ (circulant (2 * r + 1) (r + 1)).IsIdeal ∧
      (circulant (2 * r + 1) (r + 1)).tau = 2 ∧
      (r = 3 → Clutter.IsIso (circulant 7 4) (circulant 7 2).blocker) ∧
      (4 ≤ r → ∃ f : ℕ → ℕ,
        Set.BijOn f (Finset.range (2 * r + 1) : Set ℕ) (Finset.range (2 * r + 1) : Set ℕ) ∧
        (circulant (2 * r + 1) (r + 1)).edges.image (Finset.image f) ⊂
          (circulant (2 * r + 1) 2).blocker.edges)) ∧
    (4 ≤ r →
      let L := r - 1
      let K := nStarTriangleK r
      let Mtri := (NStar r).minor (Finset.range n \ K) (K \ ({0, 1, L} : Finset ℕ))
      ¬ (NStar r).IsMinorMinimalNonRIdeal r ∧
      Clutter.IsIso Mtri (circulant 3 2) ∧
      Clutter.IsIso (circulant 3 2) (Jk 2) ∧
      (circulant 3 2).tau = 2 ∧
      (circulant 3 2).tauR r = (3 * r + 1) / 2 ∧
      (circulant 3 2).tauR r < 2 * r) := by
  intro n W Mdel
  have h1 := NStar_edges_eq hr
  have h2 := (NStar_minEdgeSize hr).1
  have h3 := NStar_tau_and_covers hr
  have hn_eq := nStarOrder_eq hr
  have hlt : n < r * (NStar r).tau := by
    rw [h3.1]
    have hprod : 1 ≤ r * (2 * r - 1) := Nat.mul_pos (by omega) (by omega)
    omega
  have hisoDel := NStar_delete_outside_W_iso hr
  have hodd := circulant_odd_props hr
  have hnotMNI : ¬ (NStar r).IsMNI := by
    intro hmni
    have hDsub : Finset.range n \ W ⊆ (NStar r).ground := Finset.sdiff_subset
    have h1notW : 1 ∉ W := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
      have hdiv : (r - 1) ∣ 1 := ⟨j, hj.symm⟩
      have := Nat.le_of_dvd (by omega) hdiv
      omega
    have hne : (Finset.range n \ W ∪ ∅).Nonempty :=
      ⟨1, Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_range.mpr (by have := r_lt_nStarOrder hr; omega), h1notW⟩)⟩
    have hidM := hmni.2 (Finset.range n \ W) ∅ hDsub (Finset.empty_subset _)
      (Finset.disjoint_empty_right _) hne
    have hMeq : (NStar r).minor (Finset.range n \ W) ∅ = Mdel := by
      simp [minor, contract, minimalize_eq_self_of_antichain Mdel.antichain, Mdel]
    rw [hMeq] at hidM
    exact hodd.2 (hisoDel.isIdeal_iff.mp hidM)
  refine ⟨⟨h1, h2, h3.1, h3.2.1, hn_eq, hlt⟩, h3.2.2.2,
    ⟨hnotMNI, hisoDel, hodd.2, hodd.1, fun _ => circulant_7_4_iso_blocker,
      fun hr4 => circulant_blocker_ssubset hr4⟩, ?_⟩
  intro hr4
  have htri := NStar_triangle_minor_iso hr4
  have h32 := circulant_3_2_props r hr4
  exact ⟨htri.2, htri.1, h32.1, h32.2.1, h32.2.2.1, h32.2.2.2⟩

/-! ## Proposition 3.4 (`prop:N3star-minimal`): Minor-Minimality of `N_3*` -/

/-- Explicit 21-edge list representation of `N_3*` for fast pure-kernel `List` checks. -/
private def nStar3EdgesList : List (List ℕ) :=
  [[0, 1, 2], [1, 2, 3], [2, 3, 4], [3, 4, 5], [4, 5, 6], [5, 6, 7], [6, 7, 8],
   [7, 8, 9], [8, 9, 10], [9, 10, 11], [10, 11, 12], [11, 12, 13], [12, 13, 0], [13, 0, 1],
   [0, 2, 4, 6], [2, 4, 6, 8], [4, 6, 8, 10], [6, 8, 10, 12],
   [8, 10, 12, 0], [10, 12, 0, 2], [12, 0, 2, 4]]

private def listSubset (a b : List ℕ) : Bool :=
  a.all (fun x => b.contains x)

private def listSetEq (a b : List ℕ) : Bool :=
  listSubset a b && listSubset b a

private lemma listSubset_iff (a b : List ℕ) :
    listSubset a b = true ↔ a.toFinset ⊆ b.toFinset := by
  simp only [listSubset, List.all_eq_true, List.contains_iff_mem, Finset.subset_iff, List.mem_toFinset]

private lemma listSetEq_iff (a b : List ℕ) :
    listSetEq a b = true ↔ a.toFinset = b.toFinset := by
  simp only [listSetEq, Bool.and_eq_true, listSubset_iff]
  exact ⟨fun h => Finset.Subset.antisymm h.1 h.2, fun h => ⟨h ▸ le_rfl, h ▸ le_rfl⟩⟩

private lemma NStar3_edges_eq_list :
    (NStar 3).edges = (nStar3EdgesList.map List.toFinset).toFinset := by
  rw [NStar_edges_eq (by omega)]
  have hn14 : nStarOrder 3 = 14 := rfl
  ext e
  simp only [NStarEdges, circulantEdges_eq_image, nStarWEdges_eq_image, hn14, Finset.mem_union,
    Finset.mem_image, Finset.mem_range, List.mem_toFinset, List.mem_map]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
          i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨[0, 1, 2], by decide, by decide⟩
      · exact ⟨[1, 2, 3], by decide, by decide⟩
      · exact ⟨[2, 3, 4], by decide, by decide⟩
      · exact ⟨[3, 4, 5], by decide, by decide⟩
      · exact ⟨[4, 5, 6], by decide, by decide⟩
      · exact ⟨[5, 6, 7], by decide, by decide⟩
      · exact ⟨[6, 7, 8], by decide, by decide⟩
      · exact ⟨[7, 8, 9], by decide, by decide⟩
      · exact ⟨[8, 9, 10], by decide, by decide⟩
      · exact ⟨[9, 10, 11], by decide, by decide⟩
      · exact ⟨[10, 11, 12], by decide, by decide⟩
      · exact ⟨[11, 12, 13], by decide, by decide⟩
      · exact ⟨[12, 13, 0], by decide, by decide⟩
      · exact ⟨[13, 0, 1], by decide, by decide⟩
    · rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨[0, 2, 4, 6], by decide, by decide⟩
      · exact ⟨[2, 4, 6, 8], by decide, by decide⟩
      · exact ⟨[4, 6, 8, 10], by decide, by decide⟩
      · exact ⟨[6, 8, 10, 12], by decide, by decide⟩
      · exact ⟨[8, 10, 12, 0], by decide, by decide⟩
      · exact ⟨[10, 12, 0, 2], by decide, by decide⟩
      · exact ⟨[12, 0, 2, 4], by decide, by decide⟩
  · rintro ⟨l, hl, rfl⟩
    simp only [nStar3EdgesList, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨0, by omega, by decide⟩
    · exact Or.inl ⟨1, by omega, by decide⟩
    · exact Or.inl ⟨2, by omega, by decide⟩
    · exact Or.inl ⟨3, by omega, by decide⟩
    · exact Or.inl ⟨4, by omega, by decide⟩
    · exact Or.inl ⟨5, by omega, by decide⟩
    · exact Or.inl ⟨6, by omega, by decide⟩
    · exact Or.inl ⟨7, by omega, by decide⟩
    · exact Or.inl ⟨8, by omega, by decide⟩
    · exact Or.inl ⟨9, by omega, by decide⟩
    · exact Or.inl ⟨10, by omega, by decide⟩
    · exact Or.inl ⟨11, by omega, by decide⟩
    · exact Or.inl ⟨12, by omega, by decide⟩
    · exact Or.inl ⟨13, by omega, by decide⟩
    · exact Or.inr ⟨0, by omega, by decide⟩
    · exact Or.inr ⟨1, by omega, by decide⟩
    · exact Or.inr ⟨2, by omega, by decide⟩
    · exact Or.inr ⟨3, by omega, by decide⟩
    · exact Or.inr ⟨4, by omega, by decide⟩
    · exact Or.inr ⟨5, by omega, by decide⟩
    · exact Or.inr ⟨6, by omega, by decide⟩

private lemma delete_edges_eq_of_list (v : ℕ) (target : List (List ℕ))
    (h1 : (nStar3EdgesList.filter (fun e => !e.contains v)).all
      (fun e => target.any (fun t => listSetEq e t)) = true)
    (h2 : target.all (fun t =>
      (nStar3EdgesList.filter (fun e => !e.contains v)).any (fun e => listSetEq e t)) = true) :
    ((NStar 3).delete {v}).edges = (target.map List.toFinset).toFinset := by
  ext f
  simp only [delete, Finset.mem_filter, NStar3_edges_eq_list, Finset.disjoint_singleton_right]
  simp only [List.mem_toFinset, List.mem_map]
  rw [List.all_eq_true] at h1 h2
  constructor
  · rintro ⟨⟨e, he, rfl⟩, hvnot⟩
    have hfilt : e ∈ nStar3EdgesList.filter (fun l => !l.contains v) := by
      refine List.mem_filter.mpr ⟨he, ?_⟩
      simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
      exact fun h => hvnot (List.mem_toFinset.mpr h)
    rcases List.any_eq_true.mp (h1 e hfilt) with ⟨t, ht, hEq⟩
    exact ⟨t, ht, ((listSetEq_iff e t).mp hEq).symm⟩
  · rintro ⟨t, ht, rfl⟩
    rcases List.any_eq_true.mp (h2 t ht) with ⟨e, he, hEq⟩
    rcases List.mem_filter.mp he with ⟨heL, hvnot⟩
    have hset := (listSetEq_iff e t).mp hEq
    refine ⟨⟨e, heL, hset⟩, ?_⟩
    rw [← hset, List.mem_toFinset]
    simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem] at hvnot
    exact hvnot

private lemma contract_edges_eq_of_list (v : ℕ) (target : List (List ℕ))
    (h1 : (nStar3EdgesList.map (fun e => e.filter (fun x => decide (x ≠ v)))).all
      (fun e => target.any (fun t => listSubset t e)) = true)
    (h2 : target.all (fun t =>
      (nStar3EdgesList.map (fun e => e.filter (fun x => decide (x ≠ v)))).any
        (fun e => listSetEq e t)) = true)
    (hanti : target.all (fun t₁ => target.all (fun t₂ =>
      !listSubset t₁ t₂ || listSetEq t₁ t₂)) = true) :
    ((NStar 3).contract {v}).edges = (target.map List.toFinset).toFinset := by
  let rawL := nStar3EdgesList.map (fun e => e.filter (fun x => decide (x ≠ v)))
  have hraw : (NStar 3).edges.image (fun e => e \ {v}) = (rawL.map List.toFinset).toFinset := by
    rw [NStar3_edges_eq_list]
    ext f
    simp only [rawL, Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
      refine ⟨e.filter (fun x => decide (x ≠ v)), ⟨e, he, rfl⟩, ?_⟩
      ext x; simp [Finset.mem_sdiff]
    · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
      refine ⟨e.toFinset, ⟨e, he, rfl⟩, ?_⟩
      ext x; simp [Finset.mem_sdiff]
  change minimalize ((NStar 3).edges.image (fun e => e \ {v})) = (target.map List.toFinset).toFinset
  rw [hraw]
  rw [List.all_eq_true] at h1 h2 hanti
  ext f
  simp only [mem_minimalize, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨⟨e, he, rfl⟩, hmin⟩
    rcases List.any_eq_true.mp (h1 e he) with ⟨t, ht, hsub⟩
    rcases List.any_eq_true.mp (h2 t ht) with ⟨e', he', hEq⟩
    have hsub' : t.toFinset ⊆ e.toFinset := (listSubset_iff t e).mp hsub
    have hEq' : e'.toFinset = t.toFinset := (listSetEq_iff e' t).mp hEq
    have hteq : t.toFinset = e.toFinset := hmin t.toFinset ⟨e', he', hEq'⟩ hsub'
    exact ⟨t, ht, hteq⟩
  · rintro ⟨t, ht, rfl⟩
    rcases List.any_eq_true.mp (h2 t ht) with ⟨e, he, hEq⟩
    refine ⟨⟨e, he, (listSetEq_iff e t).mp hEq⟩, ?_⟩
    rintro f' ⟨e', he', rfl⟩ hsub'
    rcases List.any_eq_true.mp (h1 e' he') with ⟨t', ht', hsub_t'⟩
    have hsub1 : t'.toFinset ⊆ e'.toFinset := (listSubset_iff t' e').mp hsub_t'
    have hsub2 : t'.toFinset ⊆ t.toFinset := hsub1.trans hsub'
    have ha := List.all_eq_true.mp (hanti t' ht') t ht
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq] at ha
    have ht'eq : t'.toFinset = t.toFinset := by
      rcases ha with hnot | hEq'
      · exact absurd ((listSubset_iff t' t).mpr hsub2) hnot
      · exact (listSetEq_iff t' t).mp hEq'
    exact Finset.Subset.antisymm hsub' (ht'eq ▸ hsub1)

private lemma isCover_of_list_check (M : Clutter ℕ) (vDel : ℕ)
    (hG : M.ground = (Finset.range 14).erase vDel)
    (edges covers : List (List ℕ))
    (hEeq : M.edges = (edges.map List.toFinset).toFinset)
    (hchk : covers.all (fun B =>
      B.all (fun x => decide (x < 14 ∧ x ≠ vDel)) &&
      edges.all (fun e => e.any (fun v => B.contains v))) = true) :
    ∀ B ∈ covers, M.IsCover B.toFinset := by
  rw [List.all_eq_true] at hchk
  intro B hB
  have h1 := hchk B hB
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at h1
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [hG, Finset.mem_erase, Finset.mem_range]
    have := h1.1 x (List.mem_toFinset.mp hx)
    exact ⟨this.2, this.1⟩
  · intro f hf
    rw [hEeq] at hf
    rcases List.mem_map.mp (List.mem_toFinset.mp hf) with ⟨e, he, rfl⟩
    rcases h1.2 e he with ⟨v, hve, hvB⟩
    exact ⟨v, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hvB, List.mem_toFinset.mpr hve⟩⟩

private lemma NStar3_shift2_step_iso :
    let f : ℕ → ℕ := fun x => (x + 2) % 14
    Set.BijOn f ((NStar 3).ground : Set ℕ) ((NStar 3).ground : Set ℕ) ∧
    (NStar 3).edges = (NStar 3).edges.image (fun e => e.image f) := by
  intro f
  have hbij : Set.BijOn f ((NStar 3).ground : Set ℕ) ((NStar 3).ground : Set ℕ) := by
    change Set.BijOn f (Finset.range 14 : Set ℕ) (Finset.range 14 : Set ℕ)
    refine ⟨?_, ?_, ?_⟩
    · intro x _; exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
    · intro x hx y hy hxy
      have hx14 := Finset.mem_range.mp (Finset.mem_coe.mp hx)
      have hy14 := Finset.mem_range.mp (Finset.mem_coe.mp hy)
      dsimp only [f] at hxy; omega
    · intro y hy
      have hy14 := Finset.mem_range.mp (Finset.mem_coe.mp hy)
      refine ⟨(y + 12) % 14, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (by omega))), ?_⟩
      dsimp only [f]; omega
  refine ⟨hbij, ?_⟩
  rw [NStar3_edges_eq_list]
  have hchk1 : nStar3EdgesList.all (fun e =>
      nStar3EdgesList.any (fun e' => listSetEq (e'.map f) e)) = true := by decide
  have hchk2 : nStar3EdgesList.all (fun e' =>
      nStar3EdgesList.any (fun e => listSetEq (e'.map f) e)) = true := by decide
  rw [List.all_eq_true] at hchk1 hchk2
  ext s
  simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
  have hmap_toFinset : ∀ l : List ℕ, l.toFinset.image f = (l.map f).toFinset := by
    intro l; ext x; simp
  constructor
  · rintro ⟨e, he, rfl⟩
    rcases List.any_eq_true.mp (hchk1 e he) with ⟨e', he', hEq⟩
    refine ⟨e'.toFinset, ⟨e', he', rfl⟩, ?_⟩
    rw [hmap_toFinset]
    exact (listSetEq_iff (e'.map f) e).mp hEq
  · rintro ⟨_, ⟨e', he', rfl⟩, rfl⟩
    rcases List.any_eq_true.mp (hchk2 e' he') with ⟨e, he, hEq⟩
    refine ⟨e, he, ?_⟩
    rw [hmap_toFinset]
    exact ((listSetEq_iff (e'.map f) e).mp hEq).symm

private lemma NStar3_shift2_iso (k : ℕ) :
    let f : ℕ → ℕ := fun x => (x + 2 * k) % 14
    Set.BijOn f ((NStar 3).ground : Set ℕ) ((NStar 3).ground : Set ℕ) ∧
    (NStar 3).edges = (NStar 3).edges.image (fun e => e.image f) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro x hx; change x ∈ Finset.range 14 at hx; have := Finset.mem_range.mp hx
        change (x + 2 * 0) % 14 ∈ Finset.range 14; exact Finset.mem_range.mpr (by omega)
      · intro x hx y hy hxy
        change x ∈ Finset.range 14 at hx; change y ∈ Finset.range 14 at hy
        have := Finset.mem_range.mp hx; have := Finset.mem_range.mp hy
        dsimp only at hxy; omega
      · intro y hy; change y ∈ Finset.range 14 at hy; have := Finset.mem_range.mp hy
        exact ⟨y, hy, by dsimp only; omega⟩
    · ext e
      simp only [Finset.mem_image]
      constructor
      · intro he
        refine ⟨e, he, ?_⟩
        ext x
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨y, hy, rfl⟩
          have hy14 : y < 14 := Finset.mem_range.mp ((NStar 3).subset_ground e he hy)
          simpa [Nat.mod_eq_of_lt hy14] using hy
        · intro hx
          have hx14 : x < 14 := Finset.mem_range.mp ((NStar 3).subset_ground e he hx)
          exact ⟨x, hx, by simp [Nat.mod_eq_of_lt hx14]⟩
      · rintro ⟨e', he', rfl⟩
        have hEq : e'.image (fun x => (x + 2 * 0) % 14) = e' := by
          ext x
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨y, hy, rfl⟩
            have hy14 : y < 14 := Finset.mem_range.mp ((NStar 3).subset_ground e' he' hy)
            simpa [Nat.mod_eq_of_lt hy14] using hy
          · intro hx
            have hx14 : x < 14 := Finset.mem_range.mp ((NStar 3).subset_ground e' he' hx)
            exact ⟨x, hx, by simp [Nat.mod_eq_of_lt hx14]⟩
        rwa [hEq]
  | succ k ih =>
    have hstep := NStar3_shift2_step_iso
    have hcomp : ∀ x : ℕ, ((x + 2 * k) % 14 + 2) % 14 = (x + 2 * (k + 1)) % 14 := by
      intro x; omega
    have hbij : Set.BijOn (fun x => (x + 2 * (k + 1)) % 14) ((NStar 3).ground : Set ℕ) ((NStar 3).ground : Set ℕ) := by
      have hc := hstep.1.comp ih.1
      exact hc.congr (fun x _ => hcomp x)
    refine ⟨hbij, ?_⟩
    conv_lhs => rw [hstep.2, ih.2]
    rw [Finset.image_image]
    apply Finset.image_congr
    intro e _
    dsimp only [Function.comp_apply]
    rw [Finset.image_image]
    apply Finset.image_congr
    intro x _
    exact hcomp x

private lemma NStar3_del0_ideal :
    ((NStar 3).delete {0}).IsRIdeal 2 ∧ ((NStar 3).delete {0}).IsRIdeal 3 := by
  have hE : ((NStar 3).delete {0}).edges = (NStarCerts.del0Edges.map List.toFinset).toFinset :=
    delete_edges_eq_of_list 0 NStarCerts.del0Edges (by decide) (by decide)
  have hG : ((NStar 3).delete {0}).ground = (Finset.range 14).erase 0 :=
    Finset.sdiff_singleton_eq_erase _ _
  exact NStarCerts.isRIdeal_two_and_three_of_certs ((NStar 3).delete {0}) 0 hG
    NStarCerts.del0Edges NStarCerts.del0Covers hE (by decide) (by decide)
    (isCover_of_list_check _ 0 hG NStarCerts.del0Edges NStarCerts.del0Covers hE (by decide))
    NStarCerts.del0Tree2 NStarCerts.del0Tree3 NStarCerts.del0_tree2_ok NStarCerts.del0_tree3_ok

private lemma NStar3_con0_ideal :
    ((NStar 3).contract {0}).IsRIdeal 2 ∧ ((NStar 3).contract {0}).IsRIdeal 3 := by
  have hE : ((NStar 3).contract {0}).edges = (NStarCerts.con0Edges.map List.toFinset).toFinset :=
    contract_edges_eq_of_list 0 NStarCerts.con0Edges (by decide) (by decide) (by decide)
  have hG : ((NStar 3).contract {0}).ground = (Finset.range 14).erase 0 :=
    Finset.sdiff_singleton_eq_erase _ _
  exact NStarCerts.isRIdeal_two_and_three_of_certs ((NStar 3).contract {0}) 0 hG
    NStarCerts.con0Edges NStarCerts.con0Covers hE (by decide) (by decide)
    (isCover_of_list_check _ 0 hG NStarCerts.con0Edges NStarCerts.con0Covers hE (by decide))
    NStarCerts.con0Tree2 NStarCerts.con0Tree3 NStarCerts.con0_tree2_ok NStarCerts.con0_tree3_ok

private lemma NStar3_con1_ideal :
    ((NStar 3).contract {1}).IsRIdeal 2 ∧ ((NStar 3).contract {1}).IsRIdeal 3 := by
  have hE : ((NStar 3).contract {1}).edges = (NStarCerts.con1Edges.map List.toFinset).toFinset :=
    contract_edges_eq_of_list 1 NStarCerts.con1Edges (by decide) (by decide) (by decide)
  have hG : ((NStar 3).contract {1}).ground = (Finset.range 14).erase 1 :=
    Finset.sdiff_singleton_eq_erase _ _
  exact NStarCerts.isRIdeal_two_and_three_of_certs ((NStar 3).contract {1}) 1 hG
    NStarCerts.con1Edges NStarCerts.con1Covers hE (by decide) (by decide)
    (isCover_of_list_check _ 1 hG NStarCerts.con1Edges NStarCerts.con1Covers hE (by decide))
    NStarCerts.con1Tree2 NStarCerts.con1Tree3 NStarCerts.con1_tree2_ok NStarCerts.con1_tree3_ok

private lemma NStar3_del1_ideal :
    ((NStar 3).delete {1}).IsRIdeal 2 ∧ ((NStar 3).delete {1}).IsRIdeal 3 := by
  have hE : ((NStar 3).delete {1}).edges = (NStarCerts.del1Edges.map List.toFinset).toFinset :=
    delete_edges_eq_of_list 1 NStarCerts.del1Edges (by decide) (by decide)
  have hG : ((NStar 3).delete {1}).ground = (Finset.range 14).erase 1 :=
    Finset.sdiff_singleton_eq_erase _ _
  exact NStarCerts.isRIdeal_two_and_three_of_certs ((NStar 3).delete {1}) 1 hG
    NStarCerts.del1Edges NStarCerts.del1Covers hE (by decide) (by decide)
    (isCover_of_list_check _ 1 hG NStarCerts.del1Edges NStarCerts.del1Covers hE (by decide))
    NStarCerts.del1Tree2 NStarCerts.del1Tree3 NStarCerts.del1_tree2_ok NStarCerts.del1_tree3_ok

private lemma NStar3_cover_deg_five (v : ℕ) (hv : v ∈ Finset.range 14) :
    ((Finset.range 14).filter (fun j => v ∈ nStarCover 3 j)).card = 5 := by
  have hv14 : v < 14 := Finset.mem_range.mp hv
  have hset : (Finset.range 14).filter (fun j => v ∈ nStarCover 3 j) =
      (Finset.range 5).image (fun t => (v + 14 - (2 + 3 * t) % 14) % 14) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, nStarCover]
    have hn14 : nStarOrder 3 = 14 := rfl
    rw [hn14]
    constructor
    · rintro ⟨hj14, t, ht5, hEq⟩
      refine ⟨t, ht5, ?_⟩
      omega
    · rintro ⟨t, ht5, rfl⟩
      exact ⟨Nat.mod_lt _ (by omega), t, ht5, by omega⟩
  rw [hset, Finset.card_image_of_injOn]
  · exact Finset.card_range 5
  · intro t₁ ht₁ t₂ ht₂ hEq
    have h1 : t₁ < 5 := Finset.mem_range.mp (Finset.mem_coe.mp ht₁)
    have h2 : t₂ < 5 := Finset.mem_range.mp (Finset.mem_coe.mp ht₂)
    dsimp only at hEq
    omega

/-- Proposition 3.4 (`prop:N3star-minimal`): At `r = 3, n = 14`, `N_3*` (`21` edges) is
`2`-ideal and minor-minimal non-`3`-ideal, yet not minimally non-ideal. -/
theorem proposition_3_4_N3star_minor_minimal_proved :
    (NStar 3).ground.card = 14 ∧
    (NStar 3).edges.card = 21 ∧
    (NStar 3).IsRIdeal 2 ∧
    (NStar 3).IsMinorMinimalNonRIdeal 3 ∧
    ¬ (NStar 3).IsMNI ∧
    Clutter.IsIso ((NStar 3).delete (Finset.range 14 \ nStarW 3)) (circulant 7 4) ∧
    Clutter.IsIso (circulant 7 4) (circulant 7 2).blocker := by
  have hthm := theorem_3_3_NStar_family_proved 3 (by omega)
  have hGcard : (NStar 3).ground.card = 14 := by change (Finset.range 14).card = 14; simp
  have hEcard : (NStar 3).edges.card = 21 := by rw [NStar3_edges_eq_list]; decide
  have hdel0 := NStar3_del0_ideal
  have hcon0 := NStar3_con0_ideal
  have hcon1 := NStar3_con1_ideal
  have hdel1 := NStar3_del1_ideal
  -- Extend to ALL v ∈ Finset.range 14 via +2 mod 14 symmetry
  have hall_1v : ∀ v ∈ (NStar 3).ground,
      ((NStar 3).delete {v}).IsRIdeal 3 ∧
      ((NStar 3).contract {v}).IsRIdeal 2 ∧ ((NStar 3).contract {v}).IsRIdeal 3 := by
    intro v hv
    have hv14 : v < 14 := Finset.mem_range.mp hv
    let k : ℕ := (7 - v / 2) % 7
    have hsh := NStar3_shift2_iso k
    let f : ℕ → ℕ := fun x => (x + 2 * k) % 14
    have hfv : f v = v % 2 := by dsimp only [f, k]; omega
    have himg : ({v} : Finset ℕ).image f = {v % 2} := by simp [hfv]
    have hisoD : Clutter.IsIso ((NStar 3).delete {v}) ((NStar 3).delete {v % 2}) := by
      have hm := IsIso.minor_iso f hsh.1 hsh.2 (Finset.singleton_subset_iff.mpr hv) (Finset.empty_subset _)
      rw [himg] at hm
      simpa [minor, contract, minimalize_eq_self_of_antichain ((NStar 3).delete _).antichain] using hm
    have hisoC : Clutter.IsIso ((NStar 3).contract {v}) ((NStar 3).contract {v % 2}) := by
      have hm := IsIso.minor_iso f hsh.1 hsh.2 (Finset.empty_subset _) (Finset.singleton_subset_iff.mpr hv)
      rw [himg] at hm
      simpa [minor, delete] using hm
    rcases (show v % 2 = 0 ∨ v % 2 = 1 by omega) with h0 | h1
    · rw [h0] at hisoD hisoC
      exact ⟨(hisoD.isRIdeal_iff (by omega)).mpr hdel0.2,
        (hisoC.isRIdeal_iff (by omega)).mpr hcon0.1,
        (hisoC.isRIdeal_iff (by omega)).mpr hcon0.2⟩
    · rw [h1] at hisoD hisoC
      exact ⟨(hisoD.isRIdeal_iff (by omega)).mpr hdel1.2,
        (hisoC.isRIdeal_iff (by omega)).mpr hcon1.1,
        (hisoC.isRIdeal_iff (by omega)).mpr hcon1.2⟩
  have hempty : ∅ ∉ (NStar 3).edges := by rw [NStar3_edges_eq_list]; decide
  have hmm3 : (NStar 3).IsMinorMinimalNonRIdeal 3 := by
    refine ⟨?_, ?_⟩
    · intro hid
      have heq := (isRIdeal_iff_tauRW hempty).mp hid (fun _ => 1)
      have h1 : (NStar 3).tauR 3 = 14 := hthm.1.2.2.2.1
      have h2 : (NStar 3).tau = 5 := hthm.1.2.2.1
      change (NStar 3).tauR 3 = 3 * (NStar 3).tau at heq
      omega
    · intro D C hD hC hDC hne
      rcases hne with ⟨x, hx⟩
      rcases Finset.mem_union.mp hx with hxD | hxC
      · have hDeq : D = {x} ∪ D.erase x := by
          ext y; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
          by_cases hyx : y = x <;> simp [hyx, hxD]
        have hm_eq : (NStar 3).minor D C = ((NStar 3).delete {x}).minor (D.erase x) C := by
          conv_lhs => rw [hDeq]
          rw [minor, ← delete_delete, minor]
        rw [hm_eq]
        apply isRIdeal_minor (by omega) (hall_1v x (hD hxD)).1
        · intro y hy
          exact Finset.mem_sdiff.mpr ⟨hD (Finset.mem_of_mem_erase hy),
            Finset.notMem_singleton.mpr (Finset.ne_of_mem_erase hy)⟩
        · intro y hy
          exact Finset.mem_sdiff.mpr ⟨hC hy,
            Finset.notMem_singleton.mpr (fun h => Finset.disjoint_left.mp hDC hxD (h ▸ hy))⟩
        · exact Finset.disjoint_of_subset_left (Finset.erase_subset x D) hDC
      · have hCeq : C = {x} ∪ C.erase x := by
          ext y; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
          by_cases hyx : y = x <;> simp [hyx, hxC]
        have hdisj_Dx : Disjoint D {x} :=
          Finset.disjoint_singleton_right.mpr (Finset.disjoint_right.mp hDC hxC)
        have hm_eq : (NStar 3).minor D C = ((NStar 3).contract {x}).minor D (C.erase x) := by
          conv_lhs => rw [hCeq]
          rw [minor, ← contract_contract, delete_contract_comm _ hdisj_Dx, minor]
        rw [hm_eq]
        apply isRIdeal_minor (by omega) (hall_1v x (hC hxC)).2.2
        · intro y hy
          exact Finset.mem_sdiff.mpr ⟨hD hy,
            Finset.notMem_singleton.mpr (fun h => Finset.disjoint_right.mp hDC hxC (h ▸ hy))⟩
        · intro y hy
          exact Finset.mem_sdiff.mpr ⟨hC (Finset.mem_of_mem_erase hy),
            Finset.notMem_singleton.mpr (Finset.ne_of_mem_erase hy)⟩
        · exact Finset.disjoint_of_subset_right (Finset.erase_subset x C) hDC
  have hid2 : (NStar 3).IsRIdeal 2 := by
    rw [isRIdeal_iff_tauRW hempty]
    intro w
    apply le_antisymm
    · have hle := tauWeighted_le_mul_tauWeighted_one (NStar 3) 2 w
      rw [tauWeighted_eq_cast_tauRW hempty, tauWeighted_eq_cast_tauRW hempty] at hle
      exact_mod_cast hle
    · rcases exists_optimal_isRCover_nat hempty w (r := 2) with ⟨y, hy, hcost⟩
      rw [hcost]
      by_cases hzero : ∃ v ∈ (NStar 3).ground, y v = 0
      · rcases hzero with ⟨v, hv, hyv⟩
        have hyC : ((NStar 3).contract {v}).IsRCover 2 y := by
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
        have hemptyC : ∅ ∉ ((NStar 3).contract {v}).edges := fun h0 =>
          not_isRCover_of_empty_mem (by omega) h0 y hyC
        have htauW_le : (NStar 3).tauW w ≤ ((NStar 3).contract {v}).tauW w := by
          rcases exists_optimal_isMinCover hemptyC w with ⟨B, hB, hBcost⟩
          rw [hBcost]
          exact tauW_le_of_isCover ((isCover_contract_iff hB.1.1).mp hB.1)
        have hC_eq : ((NStar 3).contract {v}).tauRW 2 w = 2 * ((NStar 3).contract {v}).tauW w :=
          (isRIdeal_iff_tauRW hemptyC).mp (hall_1v v hv).2.1 w
        have hleC := tauRW_le_of_isRCover (w := w) hemptyC hyC
        have hsum_le : ∑ u ∈ ((NStar 3).contract {v}).ground, w u * y u ≤
            ∑ u ∈ (NStar 3).ground, w u * y u :=
          Finset.sum_le_sum_of_subset Finset.sdiff_subset
        omega
      · push Not at hzero
        have h14 : 14 * (NStar 3).tauW w ≤ ∑ j ∈ Finset.range 14, ∑ v ∈ nStarCover 3 j, w v := by
          calc 14 * (NStar 3).tauW w = ∑ _j ∈ Finset.range 14, (NStar 3).tauW w := by simp
            _ ≤ ∑ j ∈ Finset.range 14, ∑ v ∈ nStarCover 3 j, w v := by
                apply Finset.sum_le_sum
                intro j hj
                exact tauW_le_of_isCover (nStarCover_isCover (by omega) j (Finset.mem_range.mp hj))
        have hdc : ∑ j ∈ Finset.range 14, ∑ v ∈ nStarCover 3 j, w v =
            5 * ∑ v ∈ Finset.range 14, w v := by
          have hswap : ∑ j ∈ Finset.range 14, ∑ v ∈ nStarCover 3 j, w v =
              ∑ j ∈ Finset.range 14, ∑ v ∈ Finset.range 14,
                if v ∈ nStarCover 3 j then w v else 0 := by
            apply Finset.sum_congr rfl; intro j _
            rw [← Finset.sum_filter]
            have hfil : (Finset.range 14).filter (· ∈ nStarCover 3 j) = nStarCover 3 j := by
              ext v; simp only [Finset.mem_filter]
              exact ⟨fun h => h.2, fun h => ⟨nStarCover_subset_range (by omega) j h, h⟩⟩
            rw [hfil]
          rw [hswap, Finset.sum_comm, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro v hv
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
              NStar3_cover_deg_five v hv]
        have hsum_le : ∑ v ∈ Finset.range 14, w v ≤ ∑ v ∈ (NStar 3).ground, w v * y v := by
          change ∑ v ∈ Finset.range 14, w v ≤ ∑ v ∈ Finset.range 14, w v * y v
          apply Finset.sum_le_sum
          intro v hv
          have hyv : 1 ≤ y v := by have := hzero v hv; omega
          exact Nat.le_mul_of_pos_right (w v) (by omega)
        omega
  exact ⟨hGcard, hEcard, hid2, hmm3, hthm.2.2.1.1, hthm.2.2.1.2.1, hthm.2.2.1.2.2.2.2.1 rfl⟩

end Clutter

end DingClutter
