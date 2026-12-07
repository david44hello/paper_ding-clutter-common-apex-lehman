/-
Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import DingClutter.Defs.Constructions
public import DingClutter.Proofs.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact

/-!
# Section 2 Proofs: Polyhedral Characterization, `J_k` & Lehman Bounds, Basic Minor-Minimal Structure

Unconditional proofs of:
- `lemma_2_2_r_ideal_polyhedral_proved` (`lem:r-ideal-poly`),
- `lemma_2_3_Jk_non_r_ideal`, `lemma_2_3_Jk_minor_eq_poly`, `lemma_2_3_lehman_bounds_poly`,
  and `lemma_2_3_Jk_and_lehman_bounds_proved` (`lem:Jk-lehman`),
- `lemma_2_4_basic_mm_structure_proved` (`lem:basic-mm`).
-/

@[expose] public section

open scoped BigOperators

namespace DingClutter

namespace Clutter

variable {α : Type*} [DecidableEq α]

/-! ## Section 2.1: Separating Hyperplane and Lemma 2.2 (`lem:r-ideal-poly`) -/

/-- Standard finite probability simplex over `{B // B ∈ H.minCovers}`. -/
private def simpSet (H : Clutter α) : Set ({B // B ∈ H.minCovers} → ℝ) :=
  { μ | (∀ B, 0 ≤ μ B) ∧ ∑ B, μ B = 1 }

/-- Projection of `Q_int(H)` onto the finite-dimensional space `{v // v ∈ H.ground} → ℝ`. -/
private def qIntSub (H : Clutter α) : Set ({v // v ∈ H.ground} → ℝ) :=
  { x | ∃ μ ∈ simpSet H,
        ∀ v : {v // v ∈ H.ground},
          (∑ B : {B // B ∈ H.minCovers}, if v.1 ∈ B.1 then μ B else 0) ≤ x v }

private lemma mem_intCoveringPolyhedron_iff_qIntSub {H : Clutter α} {x : α → ℝ}
    (hx0 : ∀ v, v ∉ H.ground → x v = 0) :
    x ∈ H.intCoveringPolyhedron ↔ (fun v : {v // v ∈ H.ground} => x v.1) ∈ qIntSub H := by
  classical
  constructor
  · rintro ⟨_, t, μ, hμ, hsum, hle⟩
    refine ⟨fun B => if B.1 ∈ t then μ B.1 else 0, ⟨?_, ?_⟩, ?_⟩
    · intro B
      dsimp only
      split_ifs with hBt
      · exact le_of_lt (hμ B.1 hBt).2
      · exact le_rfl
    · have hsub : t ⊆ H.minCovers := fun B hB =>
        isMinCover_iff_mem_minCovers.mpr (hμ B hB).1
      calc ∑ B : {B // B ∈ H.minCovers}, (if B.1 ∈ t then μ B.1 else 0)
          = ∑ B ∈ H.minCovers, (if B ∈ t then μ B else 0) := by
              rw [Finset.sum_coe_sort H.minCovers (fun B => if B ∈ t then μ B else 0)]
        _ = ∑ B ∈ H.minCovers.filter (· ∈ t), μ B := by rw [Finset.sum_filter]
        _ = ∑ B ∈ t, μ B := by
              congr 1; ext B; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hsub h
        _ = 1 := hsum
    · intro v
      have hsub : t ⊆ H.minCovers := fun B hB =>
        isMinCover_iff_mem_minCovers.mpr (hμ B hB).1
      have heq : (∑ B : {B // B ∈ H.minCovers}, if v.1 ∈ B.1 then (if B.1 ∈ t then μ B.1 else 0) else 0) =
          ∑ B ∈ t, if v.1 ∈ B then μ B else 0 := by
        calc ∑ B : {B // B ∈ H.minCovers}, (if v.1 ∈ B.1 then (if B.1 ∈ t then μ B.1 else 0) else 0)
            = ∑ B ∈ H.minCovers, (if B ∈ t then (if v.1 ∈ B then μ B else 0) else 0) := by
                rw [Finset.sum_coe_sort H.minCovers
                  (fun B => if v.1 ∈ B then (if B ∈ t then μ B else 0) else 0)]
                refine Finset.sum_congr rfl fun B _ => ?_
                split_ifs <;> rfl
          _ = ∑ B ∈ H.minCovers.filter (· ∈ t), (if v.1 ∈ B then μ B else 0) := by rw [Finset.sum_filter]
          _ = ∑ B ∈ t, (if v.1 ∈ B then μ B else 0) := by
                congr 1; ext B; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hsub h
      rw [heq]
      exact hle v.1 v.2
  · rintro ⟨μ, ⟨hμ0, hμ1⟩, hle⟩
    let μ' : Finset α → ℝ := fun B => if hB : B ∈ H.minCovers then μ ⟨B, hB⟩ else 0
    let t := H.minCovers.filter (fun B => 0 < μ' B)
    refine ⟨hx0, t, μ', ?_, ?_, ?_⟩
    · intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hBmc, hpos⟩
      exact ⟨isMinCover_iff_mem_minCovers.mp hBmc, hpos⟩
    · calc ∑ B ∈ t, μ' B
          = ∑ B ∈ H.minCovers, if 0 < μ' B then μ' B else 0 := Finset.sum_filter _ _
        _ = ∑ B ∈ H.minCovers, μ' B := by
              refine Finset.sum_congr rfl fun B hB => ?_
              have hnn : 0 ≤ μ' B := by simp only [μ', hB, ↓reduceDIte]; exact hμ0 ⟨B, hB⟩
              split_ifs with hp
              · rfl
              · exact (le_antisymm (not_lt.mp hp) hnn).symm
        _ = ∑ B : {B // B ∈ H.minCovers}, μ B := by
              rw [← Finset.sum_coe_sort H.minCovers μ']
              refine Finset.sum_congr rfl fun B _ => by simp [μ', B.2]
        _ = 1 := hμ1
    · intro v hv
      have heq : (∑ B ∈ t, if v ∈ B then μ' B else 0) =
          ∑ B : {B // B ∈ H.minCovers}, if v ∈ B.1 then μ B else 0 := by
        calc ∑ B ∈ t, (if v ∈ B then μ' B else 0)
            = ∑ B ∈ H.minCovers, if 0 < μ' B then (if v ∈ B then μ' B else 0) else 0 :=
                Finset.sum_filter _ _
          _ = ∑ B ∈ H.minCovers, if v ∈ B then μ' B else 0 := by
                refine Finset.sum_congr rfl fun B hB => ?_
                have hnn : 0 ≤ μ' B := by simp only [μ', hB, ↓reduceDIte]; exact hμ0 ⟨B, hB⟩
                split_ifs with hp hvB
                · rfl
                · rfl
                · exact (le_antisymm (not_lt.mp hp) hnn).symm
                · rfl
          _ = ∑ B : {B // B ∈ H.minCovers}, if v ∈ B.1 then μ B else 0 := by
                rw [← Finset.sum_coe_sort H.minCovers (fun B => if v ∈ B then μ' B else 0)]
                refine Finset.sum_congr rfl fun B _ => by simp [μ', B.2]
      rw [heq]
      exact hle ⟨v, hv⟩

private lemma convex_qIntSub (H : Clutter α) : Convex ℝ (qIntSub H) := by
  rintro x ⟨μ₁, ⟨hμ₁0, hμ₁1⟩, hle₁⟩ y ⟨μ₂, ⟨hμ₂0, hμ₂1⟩, hle₂⟩ a b ha hb hab
  refine ⟨a • μ₁ + b • μ₂, ⟨fun B => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hμ₁0 B)) (mul_nonneg hb (hμ₂0 B)), by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hμ₁1, hμ₂1, mul_one, hab]⟩, fun v => ?_⟩
  have h1 : (∑ B : {B // B ∈ H.minCovers}, if v.1 ∈ B.1 then (a • μ₁ + b • μ₂) B else 0) =
      a * (∑ B : {B // B ∈ H.minCovers}, if v.1 ∈ B.1 then μ₁ B else 0) +
      b * (∑ B : {B // B ∈ H.minCovers}, if v.1 ∈ B.1 then μ₂ B else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun B _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [h1]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hle₁ v) ha) (mul_le_mul_of_nonneg_left (hle₂ v) hb)

private lemma isCompact_simpSet (H : Clutter α) : IsCompact (simpSet H) := by
  have hbox : IsCompact (Set.pi Set.univ (fun _ : {B // B ∈ H.minCovers} => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : simpSet H ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
    intro μ ⟨hnn, hsum⟩ B _
    refine ⟨hnn B, ?_⟩
    calc μ B ≤ ∑ B', μ B' := Finset.single_le_sum (fun B' _ => hnn B') (Finset.mem_univ B)
      _ = 1 := hsum
  have hclosed : IsClosed (simpSet H) := by
    have heq : simpSet H =
        (⋂ B : {B // B ∈ H.minCovers}, { μ | 0 ≤ μ B }) ∩ { μ | ∑ B, μ B = (1 : ℝ) } := by
      ext μ; simp [simpSet]
    rw [heq]
    refine IsClosed.inter (isClosed_iInter fun B => isClosed_le continuous_const (continuous_apply B))
      (isClosed_eq (continuous_finsetSum _ fun B _ => continuous_apply B) continuous_const)
  exact hbox.of_isClosed_subset hclosed hsub

private lemma isClosed_qIntSub (H : Clutter α) : IsClosed (qIntSub H) := by
  rw [← isSeqClosed_iff_isClosed]
  intro xs x hxs htend
  choose μ hμ hle using hxs
  rcases (isCompact_simpSet H).isSeqCompact hμ with ⟨μ₀, hμ₀, φ, hφ, hμtend⟩
  refine ⟨μ₀, hμ₀, fun v => ?_⟩
  have hL : Filter.Tendsto
      (fun n => ∑ B : {B // B ∈ H.minCovers}, if v.1 ∈ B.1 then μ (φ n) B else 0)
      Filter.atTop
      (nhds (∑ B : {B // B ∈ H.minCovers}, if v.1 ∈ B.1 then μ₀ B else 0)) := by
    refine tendsto_finsetSum _ fun B _ => ?_
    by_cases hvB : v.1 ∈ B.1
    · simp only [hvB, ↓reduceIte]
      exact (continuous_apply B).tendsto μ₀ |>.comp hμtend
    · simp only [hvB, ↓reduceIte]
      exact tendsto_const_nhds
  have hR : Filter.Tendsto (fun n => xs (φ n) v) Filter.atTop (nhds (x v)) :=
    ((continuous_apply v).tendsto x).comp (htend.comp hφ.tendsto_atTop)
  exact le_of_tendsto_of_tendsto hL hR (Filter.Eventually.of_forall fun n => hle (φ n) v)

/-- Separating hyperplane lemma: if `x₀ ≥ 0` (supported on `H.ground`) is not in `Q_int(H)`,
there exists `z ∈ Q(b(H))` with `∑ v ∈ H.ground, z v * x₀ v < 1`. -/
lemma exists_blocker_point_separating {H : Clutter α} (h : ∅ ∉ H.edges)
    {x₀ : α → ℝ} (hx0_nn : ∀ v ∈ H.ground, 0 ≤ x₀ v)
    (hx0_out : ∀ v, v ∉ H.ground → x₀ v = 0)
    (hnot : x₀ ∉ H.intCoveringPolyhedron) :
    ∃ z ∈ H.blocker.coveringPolyhedron, (∑ v ∈ H.ground, z v * x₀ v) < 1 := by
  classical
  have hnotSub : (fun v : {v // v ∈ H.ground} => x₀ v.1) ∉ qIntSub H :=
    fun hmem => hnot ((mem_intCoveringPolyhedron_iff_qIntSub hx0_out).mpr hmem)
  rcases geometric_hahn_banach_point_closed (convex_qIntSub H) (isClosed_qIntSub H) hnotSub with
    ⟨f, u, hfx, hfb⟩
  let c : {v // v ∈ H.ground} → ℝ := fun v => f (Pi.single v 1)
  have hf_eq : ∀ b : {v // v ∈ H.ground} → ℝ, f b = ∑ v : {v // v ∈ H.ground}, c v * b v := by
    intro b
    have hb : b = ∑ v : {v // v ∈ H.ground}, b v • Pi.single v (1 : ℝ) := by
      ext v
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hb]
    rw [map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  -- Pick one minimal cover B₀ (exists since ∅ ∉ H.edges)
  rcases exists_isMinCover_subset (isCover_ground_of_not_mem_empty h) with ⟨B₀, hB₀, _⟩
  have hB₀mc : B₀ ∈ H.minCovers := isMinCover_iff_mem_minCovers.mpr hB₀
  have h_ind_mem : ∀ B : {B // B ∈ H.minCovers},
      (fun v : {v // v ∈ H.ground} => if v.1 ∈ B.1 then (1 : ℝ) else 0) ∈ qIntSub H := by
    intro B
    refine ⟨Pi.single (M := fun _ => ℝ) B (1 : ℝ), ⟨fun B' => by
        by_cases hBB' : B' = B
        · subst hBB'; simp
        · simp [hBB'],
      by simp⟩, fun v => ?_⟩
    have hsum1 : (∑ B' : {B // B ∈ H.minCovers},
        if v.1 ∈ B'.1 then Pi.single (M := fun _ => ℝ) B (1 : ℝ) B' else 0) =
        if v.1 ∈ B.1 then (1 : ℝ) else 0 := by
      rw [Finset.sum_eq_single B]
      · simp
      · intro B' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ B) h
    rw [hsum1]
  have hc_nn : ∀ v : {v // v ∈ H.ground}, 0 ≤ c v := by
    intro v
    by_contra hneg
    push Not at hneg
    let b₀ : {w // w ∈ H.ground} → ℝ := fun w => if w.1 ∈ B₀ then 1 else 0
    let ev : {w // w ∈ H.ground} → ℝ := Pi.single (M := fun _ => ℝ) v (1 : ℝ)
    have hb₀ : b₀ ∈ qIntSub H := h_ind_mem ⟨B₀, hB₀mc⟩
    let t : ℝ := max 0 ((f b₀ - u) / (-c v) + 1)
    have ht0 : 0 ≤ t := le_max_left _ _
    have hbt : b₀ + t • ev ∈ qIntSub H := by
      rcases hb₀ with ⟨μ, hμ, hle⟩
      refine ⟨μ, hμ, fun w => ?_⟩
      calc (∑ B : {B // B ∈ H.minCovers}, if w.1 ∈ B.1 then μ B else 0)
          ≤ b₀ w := hle w
        _ ≤ b₀ w + t * ev w := by
            have h1 : 0 ≤ t * ev w := by
              by_cases hwv : w = v
              · subst hwv; simp [ev, ht0]
              · simp [ev, hwv]
            linarith
        _ = (b₀ + t • ev) w := by simp
    have hlt := hfb _ hbt
    have hval : f (b₀ + t • ev) = f b₀ + t * c v := by
      rw [map_add, map_smul, smul_eq_mul]
    rw [hval] at hlt
    have hpos : 0 < -c v := by linarith
    have htge : (f b₀ - u) / (-c v) + 1 ≤ t := le_max_right _ _
    have hmul : (f b₀ - u) + (-c v) ≤ t * (-c v) := by
      have := mul_le_mul_of_nonneg_right htge (le_of_lt hpos)
      rwa [add_mul, div_mul_cancel₀ _ (ne_of_gt hpos), one_mul] at this
    linarith
  have hfx_nn : 0 ≤ f (fun v : {v // v ∈ H.ground} => x₀ v.1) := by
    rw [hf_eq]
    exact Finset.sum_nonneg fun v _ => mul_nonneg (hc_nn v) (hx0_nn v.1 v.2)
  have hu_pos : 0 < u := lt_of_le_of_lt hfx_nn hfx
  let z : α → ℝ := fun v => if hv : v ∈ H.ground then c ⟨v, hv⟩ / u else 0
  refine ⟨z, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro v hv
    change v ∈ H.ground at hv
    simp only [z, hv, ↓reduceDIte]
    exact div_nonneg (hc_nn ⟨v, hv⟩) (le_of_lt hu_pos)
  · intro v hv
    change v ∉ H.ground at hv
    simp only [z, hv, ↓reduceDIte]
  · intro B hB
    have hBmc : B ∈ H.minCovers := hB
    have hlt := hfb _ (h_ind_mem ⟨B, hBmc⟩)
    rw [hf_eq] at hlt
    have hsum : (∑ v ∈ B, z v) =
        (∑ v : {v // v ∈ H.ground}, c v * (if v.1 ∈ B then (1 : ℝ) else 0)) / u := by
      rw [Finset.sum_div]
      have hBG : B ⊆ H.ground := (isMinCover_iff_mem_minCovers.mp hBmc).1.1
      calc ∑ v ∈ B, z v
          = ∑ v ∈ H.ground, if v ∈ B then z v else 0 := by
              rw [← Finset.sum_filter]
              congr 1; ext v; simp only [Finset.mem_filter]; exact ⟨fun hv => ⟨hBG hv, hv⟩, fun hv => hv.2⟩
        _ = ∑ v : {v // v ∈ H.ground}, if v.1 ∈ B then z v.1 else 0 :=
              (Finset.sum_coe_sort H.ground (fun v => if v ∈ B then z v else 0)).symm
        _ = ∑ v : {v // v ∈ H.ground}, c v * (if v.1 ∈ B then (1 : ℝ) else 0) / u := by
              refine Finset.sum_congr rfl fun v _ => ?_
              by_cases hvB : v.1 ∈ B
              · simp [z, v.2, hvB]
              · simp [hvB]
    rw [hsum]
    exact le_of_lt ((one_lt_div hu_pos).mpr hlt)
  · have hsum : (∑ v ∈ H.ground, z v * x₀ v) =
        (f (fun v : {v // v ∈ H.ground} => x₀ v.1)) / u := by
      rw [hf_eq, Finset.sum_div, ← Finset.sum_coe_sort H.ground (fun v => z v * x₀ v)]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [z, v.2, ↓reduceDIte, div_mul_eq_mul_div]
    rw [hsum]
    exact (div_lt_one hu_pos).mpr hfx

/-- Rational perturbation: a real blocker witness `z ∈ Q(b(H))` with `z · y < r` yields an
integer weight `w : α → ℕ` violating `H.IsRIdeal r`. -/
lemma not_isRIdeal_of_blocker_witness {H : Clutter α} {r : ℕ} (hr : 1 ≤ r)
    {z : α → ℝ} (hz : z ∈ H.blocker.coveringPolyhedron)
    {y : α → ℕ} (hy : H.IsRCover r y)
    (hlt : (∑ v ∈ H.ground, z v * (y v : ℝ)) < (r : ℝ)) :
    ¬ H.IsRIdeal r := by
  classical
  have hgap : 0 < (r : ℝ) - ∑ v ∈ H.ground, z v * (y v : ℝ) := by linarith
  let M : ℝ := (∑ v ∈ H.ground, (y v : ℝ)) + 1
  have hMpos : 0 < M := by
    have : 0 ≤ ∑ v ∈ H.ground, (y v : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  let eps : ℝ := ((r : ℝ) - ∑ v ∈ H.ground, z v * (y v : ℝ)) / M
  have heps : 0 < eps := div_pos hgap hMpos
  have hrat : ∀ v ∈ H.ground, ∃ q : ℚ, z v ≤ (q : ℝ) ∧ (q : ℝ) < z v + eps := by
    intro v _
    rcases exists_rat_btwn (show z v < z v + eps by linarith) with ⟨q, h1, h2⟩
    exact ⟨q, le_of_lt h1, h2⟩
  choose q hq_ge hq_lt using fun (v : {v // v ∈ H.ground}) => hrat v.1 v.2
  let D : ℕ := ∏ v : {v // v ∈ H.ground}, (q v).den
  have hDpos : 0 < D := Finset.prod_pos fun v _ => (q v).pos
  have hq_nn : ∀ v : {v // v ∈ H.ground}, (0 : ℚ) ≤ q v := by
    intro v
    have h0 : (0 : ℝ) ≤ (q v : ℝ) := le_trans (hz.1 v.1 v.2) (hq_ge v)
    exact_mod_cast h0
  let w : α → ℕ := fun v =>
    if hv : v ∈ H.ground then
      ((q ⟨v, hv⟩).num.toNat) * (D / (q ⟨v, hv⟩).den)
    else 0
  have hw_cast : ∀ v : {v // v ∈ H.ground}, (w v.1 : ℝ) = (D : ℝ) * (q v : ℝ) := by
    rintro ⟨v, hv⟩
    simp only [w, hv, ↓reduceDIte]
    have hdvd : (q ⟨v, hv⟩).den ∣ D :=
      Finset.dvd_prod_of_mem (fun w : {w // w ∈ H.ground} => (q w).den)
        (Finset.mem_univ (⟨v, hv⟩ : {w // w ∈ H.ground}))
    have hnum_nn : 0 ≤ (q ⟨v, hv⟩).num := Rat.num_nonneg.mpr (hq_nn ⟨v, hv⟩)
    have hq_eq : (q ⟨v, hv⟩ : ℝ) = ((q ⟨v, hv⟩).num : ℝ) / ((q ⟨v, hv⟩).den : ℝ) := Rat.cast_def _
    have hden_pos : (0 : ℝ) < ((q ⟨v, hv⟩).den : ℝ) := Nat.cast_pos.mpr (q ⟨v, hv⟩).pos
    have hnum_cast : (((q ⟨v, hv⟩).num.toNat : ℕ) : ℝ) = ((q ⟨v, hv⟩).num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum_nn
    rw [hq_eq, Nat.cast_mul, hnum_cast, Nat.cast_div hdvd (ne_of_gt hden_pos)]
    field_simp [ne_of_gt hden_pos]
  intro hid
  rcases (isRIdeal_iff_nat hr).mp hid w y hy with ⟨B, hBmin, hle⟩
  have hBmc : B ∈ H.blocker.edges := isMinCover_iff_mem_minCovers.mpr hBmin
  have hBG : B ⊆ H.ground := hBmin.1.1
  have hsumB_real : (D : ℝ) ≤ ∑ v ∈ B, (w v : ℝ) := by
    have hzB : (1 : ℝ) ≤ ∑ v ∈ B, z v := hz.2.2 B hBmc
    calc (D : ℝ) = (D : ℝ) * 1 := (mul_one _).symm
      _ ≤ (D : ℝ) * ∑ v ∈ B, z v := mul_le_mul_of_nonneg_left hzB (Nat.cast_nonneg D)
      _ = ∑ v ∈ B, (D : ℝ) * z v := by rw [Finset.mul_sum]
      _ ≤ ∑ v ∈ B, (w v : ℝ) := by
            refine Finset.sum_le_sum fun v hv => ?_
            rw [hw_cast ⟨v, hBG hv⟩]
            exact mul_le_mul_of_nonneg_left (hq_ge ⟨v, hBG hv⟩) (Nat.cast_nonneg D)
  have hsumB : D ≤ ∑ v ∈ B, w v := by
    have : (D : ℝ) ≤ ((∑ v ∈ B, w v : ℕ) : ℝ) := by simpa using hsumB_real
    exact_mod_cast this
  have hsum_wy_real : (∑ v ∈ H.ground, (w v : ℝ) * (y v : ℝ)) < (D : ℝ) * (r : ℝ) := by
    have h1 : (∑ v ∈ H.ground, (w v : ℝ) * (y v : ℝ)) =
        (D : ℝ) * ∑ v : {v // v ∈ H.ground}, (q v : ℝ) * (y v.1 : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_coe_sort H.ground (fun v => (w v : ℝ) * (y v : ℝ))]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hw_cast v]; ring
    rw [h1]
    have h2 : (∑ v : {v // v ∈ H.ground}, (q v : ℝ) * (y v.1 : ℝ)) < (r : ℝ) := by
      have hle_eps : (∑ v : {v // v ∈ H.ground}, (q v : ℝ) * (y v.1 : ℝ)) ≤
          ∑ v : {v // v ∈ H.ground}, (z v.1 + eps) * (y v.1 : ℝ) := by
        refine Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_right (le_of_lt (hq_lt v)) (Nat.cast_nonneg _)
      have hexpand : (∑ v : {v // v ∈ H.ground}, (z v.1 + eps) * (y v.1 : ℝ)) =
          (∑ v ∈ H.ground, z v * (y v : ℝ)) + eps * ∑ v ∈ H.ground, (y v : ℝ) := by
        simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_coe_sort H.ground (fun v => z v * (y v : ℝ)),
          Finset.sum_coe_sort H.ground (fun v => (y v : ℝ))]
      have hlt_eps : eps * (∑ v ∈ H.ground, (y v : ℝ)) < (r : ℝ) - ∑ v ∈ H.ground, z v * (y v : ℝ) := by
        have hsum_lt : (∑ v ∈ H.ground, (y v : ℝ)) < M := by simp [M]
        calc eps * ∑ v ∈ H.ground, (y v : ℝ) < eps * M := mul_lt_mul_of_pos_left hsum_lt heps
          _ = (r : ℝ) - ∑ v ∈ H.ground, z v * (y v : ℝ) := div_mul_cancel₀ _ (ne_of_gt hMpos)
      linarith
    exact mul_lt_mul_of_pos_left h2 (Nat.cast_pos.mpr hDpos)
  have hsum_wy : ∑ v ∈ H.ground, w v * y v < D * r := by
    have : ((∑ v ∈ H.ground, w v * y v : ℕ) : ℝ) < ((D * r : ℕ) : ℝ) := by
      simpa [Nat.cast_sum, Nat.cast_mul] using hsum_wy_real
    exact_mod_cast this
  have hcontr : D * r ≤ ∑ v ∈ H.ground, w v * y v := by
    rw [mul_comm]; exact le_trans (Nat.mul_le_mul_left r hsumB) hle
  omega

/-- Proved Lemma 2.2 (`lem:r-ideal-poly`). -/
theorem lemma_2_2_r_ideal_polyhedral_proved (H : Clutter α)
    (_hne : H.edges.Nonempty) (hnempty : ∅ ∉ H.edges) (r : ℕ) (hr : 1 ≤ r) :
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
    (H.IsIdeal ↔ H.coveringPolyhedron = H.intCoveringPolyhedron) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : H.IsRIdeal r ↔
      ∀ y : α → ℕ, H.IsRCover r y →
        (fun v => if v ∈ H.ground then (y v : ℝ) / (r : ℝ) else 0) ∈ H.intCoveringPolyhedron := by
    constructor
    · intro hid y hy
      by_contra hnot
      rcases exists_blocker_point_separating hnempty
        (fun v hv => by simp [hv]; positivity)
        (fun v hv => by simp [hv]) hnot with ⟨z, hz, hlt⟩
      have hsum : (∑ v ∈ H.ground, z v * (y v : ℝ)) < (r : ℝ) := by
        have heq : (∑ v ∈ H.ground, z v * (if v ∈ H.ground then (y v : ℝ) / (r : ℝ) else 0)) =
            (∑ v ∈ H.ground, z v * (y v : ℝ)) / (r : ℝ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun v hv => by simp [hv, mul_div_assoc]
        rw [heq] at hlt
        exact (div_lt_one hr_pos).mp hlt
      exact not_isRIdeal_of_blocker_witness hr hz hy hsum hid
    · intro hmem
      rw [isRIdeal_iff_nat hr]
      intro w y hy
      rcases hmem y hy with ⟨_, t, μ, hμ, hsum1, hle⟩
      rcases exists_optimal_isMinCover hnempty w with ⟨Bstar, hBstar, hBeq⟩
      refine ⟨Bstar, hBstar, ?_⟩
      have hreal : (r : ℝ) * (∑ v ∈ Bstar, (w v : ℝ)) ≤ ∑ v ∈ H.ground, (w v : ℝ) * (y v : ℝ) := by
        have hstep : (∑ v ∈ Bstar, (w v : ℝ)) ≤ ∑ v ∈ H.ground, (w v : ℝ) * ((y v : ℝ) / (r : ℝ)) := by
          calc ∑ v ∈ Bstar, (w v : ℝ)
              = (∑ B ∈ t, μ B) * ∑ v ∈ Bstar, (w v : ℝ) := by rw [hsum1, one_mul]
            _ = ∑ B ∈ t, μ B * ∑ v ∈ Bstar, (w v : ℝ) := by rw [Finset.sum_mul]
            _ ≤ ∑ B ∈ t, μ B * ∑ v ∈ B, (w v : ℝ) := by
                  refine Finset.sum_le_sum fun B hB =>
                    mul_le_mul_of_nonneg_left ?_ (le_of_lt (hμ B hB).2)
                  have hnat : ∑ v ∈ Bstar, w v ≤ ∑ v ∈ B, w v := by
                    rw [← hBeq]; exact tauW_le_of_isCover (hμ B hB).1.1
                  exact_mod_cast hnat
            _ = ∑ B ∈ t, ∑ v ∈ H.ground, (w v : ℝ) * (if v ∈ B then μ B else 0) := by
                  refine Finset.sum_congr rfl fun B hB => ?_
                  rw [Finset.mul_sum]
                  have hBG : B ⊆ H.ground := (hμ B hB).1.1.1
                  calc ∑ v ∈ B, μ B * (w v : ℝ)
                      = ∑ v ∈ H.ground, if v ∈ B then (w v : ℝ) * μ B else 0 := by
                          rw [← Finset.sum_filter]
                          have hfilt : H.ground.filter (· ∈ B) = B := by
                            ext v; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hv => hBG hv
                          rw [hfilt]
                          exact Finset.sum_congr rfl fun v _ => mul_comm _ _
                    _ = ∑ v ∈ H.ground, (w v : ℝ) * (if v ∈ B then μ B else 0) :=
                          Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
            _ = ∑ v ∈ H.ground, (w v : ℝ) * (∑ B ∈ t, if v ∈ B then μ B else 0) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
            _ ≤ ∑ v ∈ H.ground, (w v : ℝ) * ((y v : ℝ) / (r : ℝ)) := by
                  refine Finset.sum_le_sum fun v hv =>
                    mul_le_mul_of_nonneg_left (by simpa [hv] using hle v hv) (Nat.cast_nonneg _)
        have hmul := mul_le_mul_of_nonneg_left hstep (le_of_lt hr_pos)
        have hsimp : (r : ℝ) * (∑ v ∈ H.ground, (w v : ℝ) * ((y v : ℝ) / (r : ℝ))) =
            ∑ v ∈ H.ground, (w v : ℝ) * (y v : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          field_simp [ne_of_gt hr_pos]
        linarith
      have hreal' : ((r * ∑ v ∈ Bstar, w v : ℕ) : ℝ) ≤ ((∑ v ∈ H.ground, w v * y v : ℕ) : ℝ) := by
        simpa [Nat.cast_mul, Nat.cast_sum] using hreal
      exact_mod_cast hreal'
  have h2 : ¬ H.IsRIdeal r ↔
      ∃ z ∈ H.blocker.coveringPolyhedron, ∃ y : α → ℕ, H.IsRCover r y ∧
        (∑ v ∈ H.ground, z v * (y v : ℝ)) < (r : ℝ) := by
    constructor
    · intro hnot
      rw [h1] at hnot
      push Not at hnot
      rcases hnot with ⟨y, hy, hynot⟩
      rcases exists_blocker_point_separating hnempty
        (fun v hv => by simp [hv]; positivity)
        (fun v hv => by simp [hv]) hynot with ⟨z, hz, hlt⟩
      refine ⟨z, hz, y, hy, ?_⟩
      have heq : (∑ v ∈ H.ground, z v * (if v ∈ H.ground then (y v : ℝ) / (r : ℝ) else 0)) =
          (∑ v ∈ H.ground, z v * (y v : ℝ)) / (r : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun v hv => by simp [hv, mul_div_assoc]
      rw [heq] at hlt
      exact (div_lt_one hr_pos).mp hlt
    · rintro ⟨z, hz, y, hy, hlt⟩
      exact not_isRIdeal_of_blocker_witness hr hz hy hlt
  have h3 : H.IsRIdeal r →
      (∀ k : ℕ, 1 ≤ k → k ≤ r → H.IsRIdeal k) ∧
      ∀ D C : Finset α, D ⊆ H.ground → C ⊆ H.ground → Disjoint D C →
        (H.minor D C).IsRIdeal r := fun hid =>
    ⟨fun _ hk hkr => isRIdeal_mono hk hkr hid,
     fun _ _ hD hC hDC => isRIdeal_minor hr hid hD hC hDC⟩
  have h4 : H.IsIdeal ↔ H.coveringPolyhedron = H.intCoveringPolyhedron := by
    constructor
    · intro hideal
      apply Set.Subset.antisymm
      · intro x hx
        by_contra hnot
        rcases exists_blocker_point_separating hnempty hx.1 hx.2.1 hnot with ⟨z, hz, hlt⟩
        have hgap : 0 < 1 - ∑ v ∈ H.ground, z v * x v := by linarith
        let S : ℝ := ∑ v ∈ H.ground, z v
        have hSnn : 0 ≤ S := Finset.sum_nonneg fun v hv => hz.1 v hv
        rcases exists_nat_gt (S / (1 - ∑ v ∈ H.ground, z v * x v)) with ⟨N, hN⟩
        let k : ℕ := max 1 N
        have hk1 : 1 ≤ k := le_max_left _ _
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hS_lt : S < (k : ℝ) * (1 - ∑ v ∈ H.ground, z v * x v) := by
          have hNle : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
          have hlt' : S / (1 - ∑ v ∈ H.ground, z v * x v) < (k : ℝ) := lt_of_lt_of_le hN hNle
          exact (div_lt_iff₀ hgap).mp hlt'
        let y : α → ℕ := fun v => Nat.ceil ((k : ℝ) * x v)
        have hy : H.IsRCover k y := by
          intro e he
          have heG : e ⊆ H.ground := H.subset_ground e he
          have hreal : (k : ℝ) ≤ ∑ v ∈ e, (y v : ℝ) := by
            calc (k : ℝ) = (k : ℝ) * 1 := (mul_one _).symm
              _ ≤ (k : ℝ) * ∑ v ∈ e, x v := mul_le_mul_of_nonneg_left (hx.2.2 e he) (le_of_lt hk_pos)
              _ = ∑ v ∈ e, (k : ℝ) * x v := by rw [Finset.mul_sum]
              _ ≤ ∑ v ∈ e, (y v : ℝ) := Finset.sum_le_sum fun v _ => Nat.le_ceil _
          exact_mod_cast (by simpa [Nat.cast_sum] using hreal : ((k : ℕ) : ℝ) ≤ ((∑ v ∈ e, y v : ℕ) : ℝ))
        have hcost : (∑ v ∈ H.ground, z v * (y v : ℝ)) < (k : ℝ) := by
          have hle1 : (∑ v ∈ H.ground, z v * (y v : ℝ)) ≤
              ∑ v ∈ H.ground, z v * ((k : ℝ) * x v + 1) := by
            refine Finset.sum_le_sum fun v hv =>
              mul_le_mul_of_nonneg_left ?_ (hz.1 v hv)
            have hnn : 0 ≤ (k : ℝ) * x v := mul_nonneg (le_of_lt hk_pos) (hx.1 v hv)
            exact le_of_lt (Nat.ceil_lt_add_one hnn)
          have hexp : (∑ v ∈ H.ground, z v * ((k : ℝ) * x v + 1)) =
              (k : ℝ) * (∑ v ∈ H.ground, z v * x v) + S := by
            simp_rw [mul_add, mul_one, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun v _ => by ring
          linarith
        exact not_isRIdeal_of_blocker_witness hk1 hz hy hcost (hideal k hk1)
      · rintro x ⟨hxout, t, μ, hμ, hsum1, hle⟩
        refine ⟨fun v hv => le_trans (Finset.sum_nonneg fun B hB => by
            split_ifs
            · exact le_of_lt (hμ B hB).2
            · exact le_rfl) (hle v hv), hxout, fun e he => ?_⟩
        have heG : e ⊆ H.ground := H.subset_ground e he
        calc (1 : ℝ) = ∑ B ∈ t, μ B := hsum1.symm
          _ ≤ ∑ B ∈ t, ∑ v ∈ e, (if v ∈ B then μ B else 0) := by
                refine Finset.sum_le_sum fun B hB => ?_
                rcases (hμ B hB).1.1.2 e he with ⟨v, hv⟩
                rw [Finset.mem_inter] at hv
                calc μ B = (if v ∈ B then μ B else 0) := by simp [hv.1]
                  _ ≤ ∑ u ∈ e, (if u ∈ B then μ B else 0) :=
                      Finset.single_le_sum (f := fun u => if u ∈ B then μ B else 0)
                        (fun u _ => by split_ifs; exact le_of_lt (hμ B hB).2; exact le_rfl) hv.2
          _ = ∑ v ∈ e, ∑ B ∈ t, (if v ∈ B then μ B else 0) := Finset.sum_comm
          _ ≤ ∑ v ∈ e, x v := Finset.sum_le_sum fun v hv => hle v (heG hv)
    · intro heq k hk1
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [isRIdeal_iff_nat hk1]
      intro w y hy
      have hxQ : (fun v => if v ∈ H.ground then (y v : ℝ) / (k : ℝ) else 0) ∈ H.coveringPolyhedron := by
        refine ⟨fun v hv => by simp [hv]; positivity, fun v hv => by simp [hv], fun e he => ?_⟩
        have heG : e ⊆ H.ground := H.subset_ground e he
        have hsum : (∑ v ∈ e, if v ∈ H.ground then (y v : ℝ) / (k : ℝ) else 0) =
            ((∑ v ∈ e, y v : ℕ) : ℝ) / (k : ℝ) := by
          rw [Nat.cast_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun v hv => by simp [heG hv]
        rw [hsum]
        exact (one_le_div hk_pos).mpr (Nat.cast_le.mpr (hy e he))
      rw [heq] at hxQ
      rcases hxQ with ⟨_, t, μ, hμ, hsum1, hle⟩
      rcases exists_optimal_isMinCover hnempty w with ⟨Bstar, hBstar, hBeq⟩
      refine ⟨Bstar, hBstar, ?_⟩
      have hstep : (∑ v ∈ Bstar, (w v : ℝ)) ≤ ∑ v ∈ H.ground, (w v : ℝ) * ((y v : ℝ) / (k : ℝ)) := by
        calc ∑ v ∈ Bstar, (w v : ℝ)
            = (∑ B ∈ t, μ B) * ∑ v ∈ Bstar, (w v : ℝ) := by rw [hsum1, one_mul]
          _ = ∑ B ∈ t, μ B * ∑ v ∈ Bstar, (w v : ℝ) := by rw [Finset.sum_mul]
          _ ≤ ∑ B ∈ t, μ B * ∑ v ∈ B, (w v : ℝ) := by
                refine Finset.sum_le_sum fun B hB =>
                  mul_le_mul_of_nonneg_left ?_ (le_of_lt (hμ B hB).2)
                have hnat : ∑ v ∈ Bstar, w v ≤ ∑ v ∈ B, w v := by
                  rw [← hBeq]; exact tauW_le_of_isCover (hμ B hB).1.1
                exact_mod_cast hnat
          _ = ∑ B ∈ t, ∑ v ∈ H.ground, (w v : ℝ) * (if v ∈ B then μ B else 0) := by
                refine Finset.sum_congr rfl fun B hB => ?_
                rw [Finset.mul_sum]
                have hBG : B ⊆ H.ground := (hμ B hB).1.1.1
                calc ∑ v ∈ B, μ B * (w v : ℝ)
                    = ∑ v ∈ H.ground, if v ∈ B then (w v : ℝ) * μ B else 0 := by
                        rw [← Finset.sum_filter]
                        have hfilt : H.ground.filter (· ∈ B) = B := by
                          ext v; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hv => hBG hv
                        rw [hfilt]
                        exact Finset.sum_congr rfl fun v _ => mul_comm _ _
                  _ = ∑ v ∈ H.ground, (w v : ℝ) * (if v ∈ B then μ B else 0) :=
                        Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
          _ = ∑ v ∈ H.ground, (w v : ℝ) * (∑ B ∈ t, if v ∈ B then μ B else 0) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
          _ ≤ ∑ v ∈ H.ground, (w v : ℝ) * ((y v : ℝ) / (k : ℝ)) := by
                refine Finset.sum_le_sum fun v hv =>
                  mul_le_mul_of_nonneg_left (by simpa [hv] using hle v hv) (Nat.cast_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left hstep (le_of_lt hk_pos)
      have hsimp : (k : ℝ) * (∑ v ∈ H.ground, (w v : ℝ) * ((y v : ℝ) / (k : ℝ))) =
          ∑ v ∈ H.ground, (w v : ℝ) * (y v : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by field_simp [ne_of_gt hk_pos]
      have hreal' : ((k * ∑ v ∈ Bstar, w v : ℕ) : ℝ) ≤ ((∑ v ∈ H.ground, w v * y v : ℕ) : ℝ) := by
        simpa [Nat.cast_mul, Nat.cast_sum] using (hsimp ▸ hmul)
      exact_mod_cast hreal'
  exact ⟨h1, h2, h3, h4⟩

/-! ## Section 2.2: `J_k` Obstruction and Lehman Core Matrix Bounds (Lemma 2.3) -/

lemma Jk_edges_eq {k : ℕ} (hk : 2 ≤ k) : (Jk k).edges = JkEdges k := by
  unfold Jk
  apply ofMinimal_edges_eq
  · intro e he
    simp only [JkEdges, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
      Finset.mem_range] at he
    rcases he with rfl | ⟨i, ⟨_, hi⟩, rfl⟩
    · exact Finset.erase_subset _ _
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  · intro e₁ he₁ e₂ he₂ hsub
    simp only [JkEdges, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
      Finset.mem_range] at he₁ he₂
    rcases he₁ with rfl | ⟨i₁, ⟨hi₁0, hi₁⟩, rfl⟩
    · rcases he₂ with rfl | ⟨i₂, ⟨hi₂0, hi₂⟩, rfl⟩
      · rfl
      · exfalso
        have h1 : 1 ∈ (Finset.range (k + 1)).erase 0 := Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
        have h2 : 2 ∈ (Finset.range (k + 1)).erase 0 := Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
        have h1' := hsub h1
        have h2' := hsub h2
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1' h2'
        omega
    · rcases he₂ with rfl | ⟨i₂, ⟨hi₂0, hi₂⟩, rfl⟩
      · exfalso
        have h0 : (0 : ℕ) ∈ ({0, i₁} : Finset ℕ) := by simp
        exact (Finset.mem_erase.mp (hsub h0)).1 rfl
      · have hi1 : i₁ ∈ ({0, i₂} : Finset ℕ) := hsub (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi1
        rcases hi1 with h0 | heq
        · exact absurd h0 hi₁0
        · rw [heq]

lemma lemma_2_3_Jk_non_r_ideal {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) : ¬ (Jk k).IsRIdeal r := by
  have hedges : (Jk k).edges = JkEdges k := Jk_edges_eq hk
  have hleaves_card : ((Finset.range (k + 1)).erase 0).card = k := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
    omega
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let z : ℕ → ℝ := fun v =>
    if v = 0 then ((k - 1 : ℕ) : ℝ) / (k : ℝ)
    else if v ≤ k then (1 : ℝ) / (k : ℝ)
    else 0
  have hz_mem : z ∈ (Jk k).blocker.coveringPolyhedron := by
    refine ⟨fun v _ => by simp only [z]; split_ifs <;> positivity,
            fun v hv => by
              change v ∉ Finset.range (k + 1) at hv
              rw [Finset.mem_range, not_lt] at hv
              simp only [z]
              split_ifs with h0 hle
              · omega
              · omega
              · rfl,
            fun B hB => ?_⟩
    have hBcov : (Jk k).IsCover B := (isMinCover_iff_mem_minCovers.mp hB).1
    by_cases h0 : 0 ∈ B
    · have hleaf : (Finset.range (k + 1)).erase 0 ∈ (Jk k).edges := by
        rw [hedges]; simp [JkEdges]
      rcases hBcov.2 _ hleaf with ⟨i, hi⟩
      rw [Finset.mem_inter, Finset.mem_erase, Finset.mem_range] at hi
      have hsub : ({0, i} : Finset ℕ) ⊆ B := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> [exact h0; exact hi.1]
      have hne0i : (0 : ℕ) ≠ i := Ne.symm hi.2.1
      calc (1 : ℝ) = ((k - 1 : ℕ) : ℝ) / (k : ℝ) + 1 / (k : ℝ) := by
            have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
              simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ k)
            rw [hk1]; field_simp [ne_of_gt hkpos]; ring
        _ = z 0 + z i := by
            have hile : i ≤ k := by omega
            simp [z, hi.2.1, hile]
        _ = ∑ v ∈ ({0, i} : Finset ℕ), z v := by rw [Finset.sum_pair hne0i]
        _ ≤ ∑ v ∈ B, z v := Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => by
            simp only [z]; split_ifs <;> positivity
    · have hsub : (Finset.range (k + 1)).erase 0 ⊆ B := by
        intro i hi
        have he : ({0, i} : Finset ℕ) ∈ (Jk k).edges := by
          rw [hedges]; simp only [JkEdges, Finset.mem_insert, Finset.mem_image]
          exact Or.inr ⟨i, hi, rfl⟩
        rcases hBcov.2 _ he with ⟨v, hv⟩
        rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv.2 with rfl | rfl
        · exact absurd hv.1 h0
        · exact hv.1
      calc (1 : ℝ) = (k : ℝ) * ((1 : ℝ) / (k : ℝ)) := by field_simp [ne_of_gt hkpos]
        _ = ∑ v ∈ (Finset.range (k + 1)).erase 0, z v := by
            have hcongr : ∀ v ∈ (Finset.range (k + 1)).erase 0, z v = (1 : ℝ) / (k : ℝ) := by
              intro v hv
              rw [Finset.mem_erase, Finset.mem_range] at hv
              have hvle : v ≤ k := by omega
              simp [z, hv.1, hvle]
            rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hleaves_card, nsmul_eq_mul]
        _ ≤ ∑ v ∈ B, z v := Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => by
            simp only [z]; split_ifs <;> positivity
  have hground : (Jk k).ground = Finset.range (k + 1) := rfl
  have hsum_split : ∀ y : ℕ → ℕ,
      (∑ v ∈ (Jk k).ground, z v * (y v : ℝ)) =
        ((k - 1 : ℕ) : ℝ) / (k : ℝ) * (y 0 : ℝ) +
        (1 / (k : ℝ)) * ∑ i ∈ (Finset.range (k + 1)).erase 0, (y i : ℝ) := by
    intro y
    have h0mem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    rw [hground, ← Finset.add_sum_erase (Finset.range (k + 1)) (fun v => z v * (y v : ℝ)) h0mem,
        Finset.mul_sum]
    have h0term : z 0 * (y 0 : ℝ) = ((k - 1 : ℕ) : ℝ) / (k : ℝ) * (y 0 : ℝ) := by simp [z]
    have hrest : (∑ i ∈ (Finset.range (k + 1)).erase 0, z i * (y i : ℝ)) =
        ∑ i ∈ (Finset.range (k + 1)).erase 0, 1 / (k : ℝ) * (y i : ℝ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_erase, Finset.mem_range] at hi
      have hile : i ≤ k := by omega
      simp [z, hi.1, hile]
    rw [h0term, hrest]
  by_cases hrk : r < k
  · let y : ℕ → ℕ := fun v => if v = 0 then r - 1 else 1
    have hy : (Jk k).IsRCover r y := by
      intro e he
      rw [hedges] at he
      simp only [JkEdges, Finset.mem_insert, Finset.mem_image] at he
      rcases he with rfl | ⟨i, hi, rfl⟩
      · have h1 : ∑ v ∈ (Finset.range (k + 1)).erase 0, y v = k := by
          have : ∀ v ∈ (Finset.range (k + 1)).erase 0, y v = 1 := fun v hv => by
            simp [y, (Finset.mem_erase.mp hv).1]
          rw [Finset.sum_congr rfl this, Finset.sum_const, hleaves_card]; simp
        omega
      · have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
        rw [Finset.sum_pair hi0.symm]
        simp [y, hi0]
        omega
    have hlt : (∑ v ∈ (Jk k).ground, z v * (y v : ℝ)) < (r : ℝ) := by
      rw [hsum_split]
      have hsumy : (∑ i ∈ (Finset.range (k + 1)).erase 0, (y i : ℝ)) = (k : ℝ) := by
        have : ∀ i ∈ (Finset.range (k + 1)).erase 0, (y i : ℝ) = 1 := fun i hi => by
          simp [y, (Finset.mem_erase.mp hi).1]
        rw [Finset.sum_congr rfl this, Finset.sum_const, hleaves_card]; simp
      rw [hsumy]
      have hy0 : (y 0 : ℝ) = (r : ℝ) - 1 := by simp [y, Nat.cast_sub (by omega : 1 ≤ r)]
      rw [hy0]
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ k)
      rw [hk1]
      have hcalc : ((k : ℝ) - 1) / (k : ℝ) * ((r : ℝ) - 1) + 1 / (k : ℝ) * (k : ℝ) =
          (r : ℝ) - ((r : ℝ) - 1) / (k : ℝ) := by
        field_simp [ne_of_gt hkpos]; ring
      rw [hcalc]
      have hr1 : (0 : ℝ) < ((r : ℝ) - 1) / (k : ℝ) :=
        div_pos (by have : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr; linarith) hkpos
      linarith
    exact not_isRIdeal_of_blocker_witness (by omega) hz_mem hy hlt
  · push Not at hrk
    let q : ℕ := r / k
    let t : ℕ := r % k
    have hq1 : 1 ≤ q := Nat.div_pos hrk (by omega)
    have hdiv : q * k + t = r := by rw [mul_comm]; exact Nat.div_add_mod r k
    have htlt : t < k := Nat.mod_lt r (by omega)
    let y : ℕ → ℕ := fun v => if v = 0 then r - q else if v ≤ t then q + 1 else q
    have hqle : q ≤ r := by nlinarith
    have hsumy_nat : ∑ i ∈ (Finset.range (k + 1)).erase 0, y i = r := by
      have h1 : ∀ i ∈ (Finset.range (k + 1)).erase 0, y i = q + if i ≤ t then 1 else 0 := by
        intro i hi
        simp only [y, (Finset.mem_erase.mp hi).1, ↓reduceIte]
        split_ifs <;> omega
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, hleaves_card,
          smul_eq_mul, mul_comm, Finset.sum_boole]
      have hfilt : ((Finset.range (k + 1)).erase 0).filter (· ≤ t) = (Finset.range (t + 1)).erase 0 := by
        ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]; omega
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega : 0 < t + 1)), Finset.card_range]
      simp only [Nat.cast_id]
      omega
    have hy : (Jk k).IsRCover r y := by
      intro e he
      rw [hedges] at he
      simp only [JkEdges, Finset.mem_insert, Finset.mem_image] at he
      rcases he with rfl | ⟨i, hi, rfl⟩
      · omega
      · have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
        rw [Finset.sum_pair hi0.symm]
        simp only [y, ↓reduceIte, hi0]
        split_ifs <;> omega
    have hlt : (∑ v ∈ (Jk k).ground, z v * (y v : ℝ)) < (r : ℝ) := by
      rw [hsum_split]
      have hsumy : (∑ i ∈ (Finset.range (k + 1)).erase 0, (y i : ℝ)) = (r : ℝ) := by
        rw [← Nat.cast_sum, hsumy_nat]
      rw [hsumy]
      have hy0 : (y 0 : ℝ) = (r : ℝ) - (q : ℝ) := by simp [y, Nat.cast_sub hqle]
      rw [hy0]
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ k)
      rw [hk1]
      have hcalc : ((k : ℝ) - 1) / (k : ℝ) * ((r : ℝ) - (q : ℝ)) + 1 / (k : ℝ) * (r : ℝ) =
          (r : ℝ) - (q : ℝ) * ((k : ℝ) - 1) / (k : ℝ) := by
        field_simp [ne_of_gt hkpos]; ring
      rw [hcalc]
      have hpos : (0 : ℝ) < (q : ℝ) * ((k : ℝ) - 1) / (k : ℝ) := by
        have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
        have hkgt : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
        exact div_pos (mul_pos hqpos (by linarith)) hkpos
      linarith
    exact not_isRIdeal_of_blocker_witness (by omega) hz_mem hy hlt

/-- Polymorphic Lemma 2.3(1): any minor-minimal non-`r`-ideal clutter with a `J_k` minor is
isomorphic to `J_k`. -/
lemma lemma_2_3_Jk_minor_eq_poly (H : Clutter α) {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r)
    (hmm : H.IsMinorMinimalNonRIdeal r) (hmin : H.HasMinor (Jk k)) :
    Clutter.IsIso H (Jk k) := by
  rcases hmin with ⟨D, C, hD, hC, hDC, hiso⟩
  by_cases hne : (D ∪ C).Nonempty
  · have hid := hmm.2 D C hD hC hDC hne
    exact absurd ((hiso.isRIdeal_iff (by omega)).mp hid) (lemma_2_3_Jk_non_r_ideal hk hr)
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hne
    rcases hne with ⟨rfl, rfl⟩
    simpa using hiso

/-- Polymorphic Lemma 2.3(2): Lehman core bounds, nonsingularity of `A` and `B`, and
transpose identity `Aᵀ B = J + d I`. -/
lemma lemma_2_3_lehman_bounds_poly (M : Clutter α)
    (A B : Fin M.ground.card → Finset α)
    (v : Fin M.ground.card ≃ {x // x ∈ M.ground})
    (hne : M.edges.Nonempty) (hr₀ : 2 ≤ M.minEdgeSize) (hs₀ : 2 ≤ M.tau)
    (hlt : M.ground.card < M.minEdgeSize * M.tau)
    (hAmem : ∀ i, A i ∈ M.minEdges) (_hAinj : Function.Injective A)
    (hBmem : ∀ j, B j ∈ M.minSizeCovers) (_hBinj : Function.Injective B)
    (hinter : ∀ i j, (A i ∩ B j).card = 1 + if i = j then M.minEdgeSize * M.tau - M.ground.card else 0) :
    let n' := M.ground.card
    let r₀ := M.minEdgeSize
    let s₀ := M.tau
    let d := r₀ * s₀ - n'
    let Amat : Matrix (Fin n') (Fin n') ℚ := Matrix.of (fun i j => if (v j).1 ∈ A i then 1 else 0)
    let Bmat : Matrix (Fin n') (Fin n') ℚ := Matrix.of (fun i j => if (v j).1 ∈ B i then 1 else 0)
    d ≤ min r₀ s₀ - 1 ∧
    (r₀ - 1) * s₀ + 1 ≤ n' ∧
    Amat.det ≠ 0 ∧
    Bmat.det ≠ 0 ∧
    Amat.transpose * Bmat = Matrix.of (fun i j => (1 : ℚ) + if i = j then (d : ℚ) else 0) ∧
    (∀ r : ℕ, r + 1 ≤ r₀ → r * s₀ + 1 ≤ n' ∧ r * M.tau < n') := by
  intro n' r₀ s₀ d Amat Bmat
  have hn_pos : 0 < n' := by
    rcases exists_mem_minEdges hne with ⟨e, he, hec⟩
    have hsub : e ⊆ M.ground := M.subset_ground e (Finset.mem_filter.mp he).1
    have hle : e.card ≤ M.ground.card := Finset.card_le_card hsub
    omega
  have hd_pos : 1 ≤ d := by dsimp only [d, r₀, s₀, n']; omega
  let i0 : Fin n' := ⟨0, hn_pos⟩
  have hAcard : ∀ i, (A i).card = r₀ := fun i => (Finset.mem_filter.mp (hAmem i)).2
  have hBcard : ∀ j, (B j).card = s₀ := fun j => (Finset.mem_filter.mp (hBmem j)).2
  have hAG : ∀ i, A i ⊆ M.ground := fun i => M.subset_ground _ (Finset.mem_filter.mp (hAmem i)).1
  have hBG : ∀ j, B j ⊆ M.ground := fun j => (isMinCover_iff_mem_minCovers.mp (Finset.mem_filter.mp (hBmem j)).1).1.1
  have hd_le_r : 1 + d ≤ r₀ := by
    calc 1 + d = (A i0 ∩ B i0).card := by simpa [d, r₀, s₀, n'] using (hinter i0 i0).symm
      _ ≤ (A i0).card := Finset.card_le_card Finset.inter_subset_left
      _ = r₀ := hAcard i0
  have hd_le_s : 1 + d ≤ s₀ := by
    calc 1 + d = (A i0 ∩ B i0).card := by simpa [d, r₀, s₀, n'] using (hinter i0 i0).symm
      _ ≤ (B i0).card := Finset.card_le_card Finset.inter_subset_right
      _ = s₀ := hBcard i0
  have hd_le : d ≤ min r₀ s₀ - 1 := by omega
  have hn_ge : (r₀ - 1) * s₀ + 1 ≤ n' := by
    have hmul : (r₀ - 1) * s₀ + s₀ = r₀ * s₀ := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    dsimp only [d] at hd_le_s
    omega
  -- Matrix algebra over ℚ
  let J : Matrix (Fin n') (Fin n') ℚ := Matrix.of (fun _ _ => 1)
  let Mmat : Matrix (Fin n') (Fin n') ℚ := J + (d : ℚ) • (1 : Matrix (Fin n') (Fin n') ℚ)
  have hAB : Amat * Bmat.transpose = Mmat := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Amat, Bmat, Mmat, J, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
    have hsum : (∑ k : Fin n', (if (v k).1 ∈ A i then (1 : ℚ) else 0) *
        (if (v k).1 ∈ B j then (1 : ℚ) else 0)) = ((A i ∩ B j).card : ℚ) := by
      have hterm : ∀ k : Fin n',
          (if (v k).1 ∈ A i then (1 : ℚ) else 0) * (if (v k).1 ∈ B j then (1 : ℚ) else 0) =
          if (v k).1 ∈ A i ∩ B j then 1 else 0 := by
        intro k
        by_cases h1 : (v k).1 ∈ A i <;> by_cases h2 : (v k).1 ∈ B j <;> simp [h1, h2]
      rw [Finset.sum_congr rfl (fun k _ => hterm k)]
      rw [Fintype.sum_equiv v _ (fun x : {x // x ∈ M.ground} => if x.1 ∈ A i ∩ B j then (1 : ℚ) else 0)
        (fun _ => rfl)]
      rw [Finset.sum_coe_sort M.ground (fun x => if x ∈ A i ∩ B j then (1 : ℚ) else 0)]
      rw [Finset.sum_boole]
      have hfilt : M.ground.filter (· ∈ A i ∩ B j) = A i ∩ B j := by
        ext x
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hx => hAG i (Finset.mem_inter.mp hx).1
      rw [hfilt]
    rw [hsum, hinter i j]
    split_ifs with hij <;> simp [d, r₀, s₀, n']
  have hd_q : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnd_q : ((n' : ℚ) + (d : ℚ)) ≠ 0 := by
    have : (0 : ℚ) < (n' : ℚ) + (d : ℚ) := by positivity
    exact ne_of_gt this
  let Minv : Matrix (Fin n') (Fin n') ℚ :=
    ((1 : ℚ) / (d : ℚ)) • (1 : Matrix (Fin n') (Fin n') ℚ) -
    ((1 : ℚ) / ((d : ℚ) * ((n' : ℚ) + (d : ℚ)))) • J
  have hJJ : J * J = (n' : ℚ) • J := by
    ext i j
    simp [Matrix.mul_apply, J, Finset.card_univ]
  have hMMinv : Mmat * Minv = 1 := by
    ext i j
    simp only [Mmat, Minv, Matrix.mul_sub, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hJJ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, J, Matrix.of_apply, smul_eq_mul]
    split_ifs <;> field_simp [hd_q, hnd_q] <;> ring
  have hdetM : Mmat.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hMMinv
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hdetAB : Amat.det * Bmat.det ≠ 0 := by
    rw [← Matrix.det_transpose Bmat, ← Matrix.det_mul, hAB]
    exact hdetM
  have hdetA : Amat.det ≠ 0 := left_ne_zero_of_mul hdetAB
  have hdetB : Bmat.det ≠ 0 := right_ne_zero_of_mul hdetAB
  -- Row sums of Amat and Bmat
  have hArow : ∀ i : Fin n', ∑ k : Fin n', Amat i k = (r₀ : ℚ) := by
    intro i
    simp only [Amat, Matrix.of_apply]
    rw [Fintype.sum_equiv v _ (fun x : {x // x ∈ M.ground} => if x.1 ∈ A i then (1 : ℚ) else 0) (fun _ => rfl)]
    rw [Finset.sum_coe_sort M.ground (fun x => if x ∈ A i then (1 : ℚ) else 0), Finset.sum_boole]
    have hfilt : M.ground.filter (· ∈ A i) = A i := by
      ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hx => hAG i hx
    rw [hfilt, hAcard i]
  have hBrow : ∀ j : Fin n', ∑ k : Fin n', Bmat j k = (s₀ : ℚ) := by
    intro j
    simp only [Bmat, Matrix.of_apply]
    rw [Fintype.sum_equiv v _ (fun x : {x // x ∈ M.ground} => if x.1 ∈ B j then (1 : ℚ) else 0) (fun _ => rfl)]
    rw [Finset.sum_coe_sort M.ground (fun x => if x ∈ B j then (1 : ℚ) else 0), Finset.sum_boole]
    have hfilt : M.ground.filter (· ∈ B j) = B j := by
      ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hx => hBG j hx
    rw [hfilt, hBcard j]
  have hnd_eq : (n' : ℚ) + (d : ℚ) = (r₀ : ℚ) * (s₀ : ℚ) := by
    have hnat : n' + d = r₀ * s₀ := by dsimp only [d, r₀, s₀, n']; omega
    exact_mod_cast hnat
  have hAJ : Amat * J = (r₀ : ℚ) • J := by
    ext i j
    simp only [Matrix.mul_apply, J, Matrix.of_apply, mul_one, Matrix.smul_apply, smul_eq_mul]
    exact hArow i
  have hBJ : Bmat * J = (s₀ : ℚ) • J := by
    ext i j
    simp only [Matrix.mul_apply, J, Matrix.of_apply, mul_one, Matrix.smul_apply, smul_eq_mul]
    exact hBrow i
  have hAinv_mul : Amat⁻¹ * Amat = 1 := Matrix.nonsing_inv_mul Amat (isUnit_iff_ne_zero.mpr hdetA)
  have hBinv_mul : Bmat⁻¹ * Bmat = 1 := Matrix.nonsing_inv_mul Bmat (isUnit_iff_ne_zero.mpr hdetB)
  have hMJ : Mmat * J = ((r₀ : ℚ) * (s₀ : ℚ)) • J := by
    simp only [Mmat, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, hJJ]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, J, Matrix.of_apply, smul_eq_mul, mul_one]
    exact hnd_eq
  have hBA : Bmat * Amat.transpose = Mmat := by
    have htr := congrArg Matrix.transpose hAB
    rw [Matrix.transpose_mul, Matrix.transpose_transpose] at htr
    have hMtr : Mmat.transpose = Mmat := by
      ext i j; simp only [Mmat, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, J, Matrix.of_apply, eq_comm]
    rwa [hMtr] at htr
  have hAtJ : Amat.transpose * J = (r₀ : ℚ) • J := by
    have h1 : Bmat * (Amat.transpose * J) = Bmat * ((r₀ : ℚ) • J) := by
      rw [← Matrix.mul_assoc, hBA, hMJ, Matrix.mul_smul, hBJ, smul_smul, mul_comm]
    calc Amat.transpose * J = 1 * (Amat.transpose * J) := (Matrix.one_mul _).symm
      _ = (Bmat⁻¹ * Bmat) * (Amat.transpose * J) := by rw [hBinv_mul]
      _ = Bmat⁻¹ * (Bmat * (Amat.transpose * J)) := Matrix.mul_assoc _ _ _
      _ = Bmat⁻¹ * (Bmat * ((r₀ : ℚ) • J)) := by rw [h1]
      _ = (Bmat⁻¹ * Bmat) * ((r₀ : ℚ) • J) := (Matrix.mul_assoc _ _ _).symm
      _ = (r₀ : ℚ) • J := by rw [hBinv_mul, Matrix.one_mul]
  have hJA : J * Amat = (r₀ : ℚ) • J := by
    have htr := congrArg Matrix.transpose hAtJ
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul] at htr
    have hJtr : J.transpose = J := by ext i j; simp [J]
    rwa [hJtr] at htr
  have hAM_comm : Amat * Mmat = Mmat * Amat := by
    simp only [Mmat, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, hAJ, hJA]
  have hBtA : Bmat.transpose * Amat = Mmat := by
    calc Bmat.transpose * Amat
        = 1 * (Bmat.transpose * Amat) := (Matrix.one_mul _).symm
      _ = (Amat⁻¹ * Amat) * (Bmat.transpose * Amat) := by rw [hAinv_mul]
      _ = Amat⁻¹ * ((Amat * Bmat.transpose) * Amat) := by simp [Matrix.mul_assoc]
      _ = Amat⁻¹ * (Mmat * Amat) := by rw [hAB]
      _ = Amat⁻¹ * (Amat * Mmat) := by rw [hAM_comm]
      _ = (Amat⁻¹ * Amat) * Mmat := (Matrix.mul_assoc _ _ _).symm
      _ = Mmat := by rw [hAinv_mul, Matrix.one_mul]
  have hAtB : Amat.transpose * Bmat = Matrix.of (fun i j => (1 : ℚ) + if i = j then (d : ℚ) else 0) := by
    have htr := congrArg Matrix.transpose hBtA
    rw [Matrix.transpose_mul, Matrix.transpose_transpose] at htr
    rw [htr]
    ext i j
    simp only [Mmat, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, J, Matrix.of_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, eq_comm]
  refine ⟨hd_le, hn_ge, hdetA, hdetB, hAtB, fun r hr => ?_⟩
  have h1 : r * s₀ + 1 ≤ (r₀ - 1) * s₀ + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_right s₀ (by omega)) 1
  have h2 : r * s₀ + 1 ≤ n' := le_trans h1 hn_ge
  exact ⟨h2, Nat.lt_of_succ_le h2⟩

/-- Proved Lemma 2.3 (`lem:Jk-lehman`). -/
theorem lemma_2_3_Jk_and_lehman_bounds_proved :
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
      (∀ r : ℕ, r + 1 ≤ r₀ → r * s₀ + 1 ≤ n' ∧ r * M.tau < n')) := by
  refine ⟨fun k hk r hr => lemma_2_3_Jk_non_r_ideal hk hr,
          fun H k r hk hr hmm hmin => lemma_2_3_Jk_minor_eq_poly H hk hr hmm hmin,
          fun M A B v hne hr₀ hs₀ hlt _ _ hAmem hAinj hBmem hBinj hinter =>
            lemma_2_3_lehman_bounds_poly M A B v hne hr₀ hs₀ hlt hAmem hAinj hBmem hBinj hinter⟩

/-! ## Section 2.3: Basic Structure of Minor-Minimal Non-`r`-Ideal Clutters (Lemma 2.4) -/

/-- Proved Lemma 2.4 (`lem:basic-mm`). -/
theorem lemma_2_4_basic_mm_structure_proved (r : ℕ) (hr : 3 ≤ r) (N : Clutter α)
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
      ∃ F ∈ N.edges, (F \ T).card ≤ r - 2) := by
  intro δ
  have hδ : 0 < δ := by
    rcases hgap with ⟨y₀, hy₀, hlt₀⟩
    have hle := hyMin y₀ hy₀
    show 0 < (r : ℝ) - ∑ v ∈ N.ground, z v * (yStar v : ℝ)
    linarith
  have hcost_lt : (∑ v ∈ N.ground, z v * (yStar v : ℝ)) < (r : ℝ) := by linarith
  -- Restriction of z to any contraction minor N / C lies in Q(b(N / C))
  have hz_contract : ∀ C : Finset α, C ⊆ N.ground →
      (fun v => if v ∈ N.ground \ C then z v else 0) ∈ (N.contract C).blocker.coveringPolyhedron := by
    intro C _
    refine ⟨fun v hv => by
              change v ∈ N.ground \ C at hv
              simp only [hv, ↓reduceIte]
              exact hz.1 v (Finset.sdiff_subset hv),
            fun v hv => by
              change v ∉ N.ground \ C at hv
              simp only [hv, ↓reduceIte],
            fun B hB => ?_⟩
    have hBcov : (N.contract C).IsCover B := (isMinCover_iff_mem_minCovers.mp hB).1
    have hBsub : B ⊆ N.ground \ C := hBcov.1
    have hNcov : N.IsCover B := (isCover_contract_iff hBsub).mp hBcov
    rcases exists_isMinCover_subset hNcov with ⟨B', hB'min, hB'sub⟩
    have hB'le : (1 : ℝ) ≤ ∑ v ∈ B', z v := hz.2.2 B' (isMinCover_iff_mem_minCovers.mpr hB'min)
    calc (1 : ℝ) ≤ ∑ v ∈ B', z v := hB'le
      _ ≤ ∑ v ∈ B, z v := Finset.sum_le_sum_of_subset_of_nonneg hB'sub (fun v hv _ => hz.1 v (Finset.sdiff_subset (hBsub hv)))
      _ = ∑ v ∈ B, if v ∈ N.ground \ C then z v else 0 :=
            Finset.sum_congr rfl fun v hv => by simp [hBsub hv]
  -- (1a) z v > 0 for all v ∈ N.ground
  have hz_pos : ∀ v ∈ N.ground, 0 < z v := by
    intro v hv
    have hnn := hz.1 v hv
    by_contra hnot
    have hzv0 : z v = 0 := le_antisymm (not_lt.mp hnot) hnn
    have hz_del : (fun u => if u ∈ N.ground \ {v} then z u else 0) ∈
        (N.delete {v}).blocker.coveringPolyhedron := by
      refine ⟨fun u hu => by
                change u ∈ N.ground \ {v} at hu
                simp only [hu, ↓reduceIte]
                exact hz.1 u (Finset.sdiff_subset hu),
              fun u hu => by
                change u ∉ N.ground \ {v} at hu
                simp only [hu, ↓reduceIte],
              fun B hB => ?_⟩
      have hBcov : (N.delete {v}).IsCover B := (isMinCover_iff_mem_minCovers.mp hB).1
      have hBsub : B ⊆ N.ground \ {v} := hBcov.1
      have hNcov : N.IsCover (B ∪ {v}) := (isCover_delete_iff (Finset.singleton_subset_iff.mpr hv) hBsub).mp hBcov
      rcases exists_isMinCover_subset hNcov with ⟨B', hB'min, hB'sub⟩
      have h1 : (1 : ℝ) ≤ ∑ u ∈ B', z u := hz.2.2 B' (isMinCover_iff_mem_minCovers.mpr hB'min)
      have hv_notB : v ∉ B := fun hvB => (Finset.mem_sdiff.mp (hBsub hvB)).2 (Finset.mem_singleton_self v)
      calc (1 : ℝ) ≤ ∑ u ∈ B', z u := h1
        _ ≤ ∑ u ∈ B ∪ {v}, z u := Finset.sum_le_sum_of_subset_of_nonneg hB'sub
              (fun u hu _ => hz.1 u (hNcov.1 hu))
        _ = (∑ u ∈ B, z u) + z v := by
              rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr hv_notB), Finset.sum_singleton]
        _ = ∑ u ∈ B, z u := by rw [hzv0, add_zero]
        _ = ∑ u ∈ B, if u ∈ N.ground \ {v} then z u else 0 :=
              Finset.sum_congr rfl fun u hu => by simp [hBsub hu]
    have hydel : (N.delete {v}).IsRCover r yStar := fun e he => hyStar e (Finset.mem_filter.mp he).1
    have hcost_del : (∑ u ∈ (N.delete {v}).ground,
        (if u ∈ N.ground \ {v} then z u else 0) * (yStar u : ℝ)) < (r : ℝ) := by
      have heq : (∑ u ∈ (N.delete {v}).ground,
          (if u ∈ N.ground \ {v} then z u else 0) * (yStar u : ℝ)) =
          ∑ u ∈ N.ground, z u * (yStar u : ℝ) := by
        simp only [delete]
        rw [← Finset.sum_sdiff (Finset.singleton_subset_iff.mpr hv)]
        have hv0 : ∑ u ∈ ({v} : Finset α), z u * (yStar u : ℝ) = 0 := by simp [hzv0]
        rw [hv0, add_zero]
        exact Finset.sum_congr rfl fun u hu => by simp [hu]
      rw [heq]; exact hcost_lt
    have hid_del : (N.delete {v}).IsRIdeal r := by
      have h := hmm.2 {v} ∅ (Finset.singleton_subset_iff.mpr hv) (Finset.empty_subset _)
        (Finset.disjoint_empty_right _) (by simp)
      simpa [minor] using h
    exact not_isRIdeal_of_blocker_witness (by omega) hz_del hydel hcost_del hid_del
  -- Helper: any optimal r-cover y (same cost as yStar) has y v ≥ 1 for all v ∈ N.ground
  have hy_ge_one : ∀ y : α → ℕ, N.IsRCover r y →
      (∑ v ∈ N.ground, z v * (y v : ℝ)) < (r : ℝ) → ∀ v ∈ N.ground, 1 ≤ y v := by
    intro y hy hylt v hv
    by_contra h0
    have hyv0 : y v = 0 := by omega
    have hyc : (N.contract {v}).IsRCover r y := by
      intro f hf
      rcases mem_minimalize.mp hf with ⟨hfimg, _⟩
      rcases Finset.mem_image.mp hfimg with ⟨e, he, rfl⟩
      have hsum : ∑ u ∈ e \ {v}, y u = ∑ u ∈ e, y u := by
        by_cases hve : v ∈ e
        · rw [← Finset.sum_sdiff (Finset.singleton_subset_iff.mpr hve)]
          simp [hyv0]
        · rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hve]
      rw [hsum]
      exact hy e he
    have hcost_c : (∑ u ∈ (N.contract {v}).ground,
        (if u ∈ N.ground \ {v} then z u else 0) * (y u : ℝ)) < (r : ℝ) := by
      have heq : (∑ u ∈ (N.contract {v}).ground,
          (if u ∈ N.ground \ {v} then z u else 0) * (y u : ℝ)) =
          ∑ u ∈ N.ground, z u * (y u : ℝ) := by
        simp only [contract]
        rw [← Finset.sum_sdiff (Finset.singleton_subset_iff.mpr hv)]
        have hv0 : ∑ u ∈ ({v} : Finset α), z u * (y u : ℝ) = 0 := by simp [hyv0]
        rw [hv0, add_zero]
        exact Finset.sum_congr rfl fun u hu => by simp [hu]
      rw [heq]; exact hylt
    have hid_c : (N.contract {v}).IsRIdeal r := by
      have h := hmm.2 ∅ {v} (Finset.empty_subset _) (Finset.singleton_subset_iff.mpr hv)
        (Finset.disjoint_empty_left _) (by simp)
      simpa [minor] using h
    exact not_isRIdeal_of_blocker_witness (by omega)
      (hz_contract {v} (Finset.singleton_subset_iff.mpr hv)) hyc hcost_c hid_c
  have hones_rc : N.IsRCover r (fun _ => 1) := isRCover_ones_of_minEdgeSize (le_of_eq hmin.symm)
  have hy_eq_one : ∀ y : α → ℕ, N.IsRCover r y →
      (∑ v ∈ N.ground, z v * (y v : ℝ)) = (∑ v ∈ N.ground, z v * (yStar v : ℝ)) →
      ∀ v ∈ N.ground, y v = 1 := by
    intro y hy hyeq v hv
    have hge := hy_ge_one y hy (hyeq ▸ hcost_lt)
    have hle_ones : (∑ u ∈ N.ground, z u * (y u : ℝ)) ≤ ∑ u ∈ N.ground, z u * (1 : ℝ) := by
      rw [hyeq]; simpa using hyMin (fun _ => 1) hones_rc
    by_contra hne1
    have hge2 : (2 : ℝ) ≤ (y v : ℝ) := by exact_mod_cast (by have := hge v hv; omega : 2 ≤ y v)
    have hstrict : (∑ u ∈ N.ground, z u * (1 : ℝ)) < ∑ u ∈ N.ground, z u * (y u : ℝ) := by
      apply Finset.sum_lt_sum
      · intro u hu
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hge u hu) (le_of_lt (hz_pos u hu))
      · exact ⟨v, hv, mul_lt_mul_of_pos_left (by linarith) (hz_pos v hv)⟩
    linarith
  have hyStar_eq_one : ∀ v ∈ N.ground, yStar v = 1 := hy_eq_one yStar hyStar rfl
  have hz_sum : ∑ v ∈ N.ground, z v = (r : ℝ) - δ := by
    have heq : (∑ v ∈ N.ground, z v * (yStar v : ℝ)) = ∑ v ∈ N.ground, z v :=
      Finset.sum_congr rfl fun v hv => by rw [hyStar_eq_one v hv]; simp
    show ∑ v ∈ N.ground, z v = (r : ℝ) - ((r : ℝ) - ∑ v ∈ N.ground, z v * (yStar v : ℝ))
    linarith
  -- Every vertex lies in at least one r-edge
  have hv_in_minEdge : ∀ v ∈ N.ground, ∃ h ∈ N.minEdges, v ∈ h := by
    intro v hv
    by_contra hno
    push Not at hno
    have hrc : (N.contract {v}).IsRCover r (fun _ => 1) := by
      intro f hf
      rcases mem_minimalize.mp hf with ⟨hfimg, _⟩
      rcases Finset.mem_image.mp hfimg with ⟨e, he, rfl⟩
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      by_cases hve : v ∈ e
      · have hge : r ≤ e.card := hmin ▸ minEdgeSize_le he
        have hne_r : e.card ≠ r := fun hec => hno e (Finset.mem_filter.mpr ⟨he, hmin ▸ hec⟩) hve
        rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hve]
        omega
      · rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hve]
        exact hmin ▸ minEdgeSize_le he
    have hcost_c : (∑ u ∈ (N.contract {v}).ground,
        (if u ∈ N.ground \ {v} then z u else 0) * ((1 : ℕ) : ℝ)) < (r : ℝ) := by
      simp only [contract, Nat.cast_one, mul_one]
      have hsum : (∑ u ∈ N.ground \ {v}, if u ∈ N.ground \ {v} then z u else 0) =
          (∑ u ∈ N.ground, z u) - z v := by
        rw [← Finset.sum_sdiff (Finset.singleton_subset_iff.mpr hv)]
        simp only [Finset.sum_singleton, add_sub_cancel_right]
        exact Finset.sum_congr rfl fun u hu => by simp [hu]
      rw [hsum, hz_sum]
      have := hz_pos v hv
      linarith
    have hid_c : (N.contract {v}).IsRIdeal r := by
      have h := hmm.2 ∅ {v} (Finset.empty_subset _) (Finset.singleton_subset_iff.mpr hv)
        (Finset.disjoint_empty_left _) (by simp)
      simpa [minor] using h
    exact not_isRIdeal_of_blocker_witness (by omega)
      (hz_contract {v} (Finset.singleton_subset_iff.mpr hv)) hrc hcost_c hid_c
  -- (2) Link-cover floor
  have hlink_floor : ∀ s ∈ N.ground, ∀ C : Finset α, (N.linkClutter s).IsCover C →
      z s + δ ≤ ∑ v ∈ C, z v := by
    intro s hs C hC
    have hCG : C ⊆ N.ground \ {s} := by
      intro x hx
      have := Finset.mem_erase.mp (hC.1 hx)
      exact Finset.mem_sdiff.mpr ⟨this.2, Finset.notMem_singleton.mpr this.1⟩
    let y : α → ℕ := fun u => (if u ∈ N.ground \ {s} then 1 else 0) + (if u ∈ C then 1 else 0)
    have hyc : (N.contract {s}).IsRCover r y := by
      intro f hf
      rcases mem_minimalize.mp hf with ⟨hfimg, _⟩
      rcases Finset.mem_image.mp hfimg with ⟨e, he, rfl⟩
      have hsubG : e \ {s} ⊆ N.ground \ {s} := Finset.sdiff_subset_sdiff (N.subset_ground e he) (Finset.Subset.refl _)
      have hsum1 : ∑ u ∈ e \ {s}, (if u ∈ N.ground \ {s} then (1 : ℕ) else 0) = (e \ {s}).card := by
        rw [Finset.sum_congr rfl (g := fun _ => (1 : ℕ)) (fun u hu => by simp only [hsubG hu, ↓reduceIte]),
            Finset.sum_const, smul_eq_mul, mul_one]
      rw [Finset.sum_add_distrib, hsum1]
      by_cases hse : s ∈ e
      · by_cases her : e.card = r
        · have he_min : e ∈ N.minEdges := Finset.mem_filter.mpr ⟨he, hmin ▸ her⟩
          have hfe : e.erase s ∈ (N.linkClutter s).edges := by
            simp only [linkClutter, Finset.mem_image, Finset.mem_filter]
            exact ⟨e, ⟨he_min, hse⟩, rfl⟩
          rcases hC.2 _ hfe with ⟨w, hw⟩
          rw [Finset.mem_inter] at hw
          have hw_sdiff : w ∈ e \ {s} := by rw [Finset.sdiff_singleton_eq_erase]; exact hw.2
          have hC1 : 1 ≤ ∑ u ∈ e \ {s}, (if u ∈ C then 1 else 0) :=
            calc 1 = (if w ∈ C then 1 else 0) := by simp [hw.1]
              _ ≤ ∑ u ∈ e \ {s}, (if u ∈ C then 1 else 0) :=
                  Finset.single_le_sum (f := fun u => if u ∈ C then 1 else 0) (fun _ _ => Nat.zero_le _) hw_sdiff
          have hcard : (e \ {s}).card = r - 1 := by
            rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hse, her]
          omega
        · have hge : r ≤ e.card := hmin ▸ minEdgeSize_le he
          have hcard : (e \ {s}).card ≥ r := by
            rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hse]; omega
          omega
      · have hcard : (e \ {s}).card ≥ r := by
          rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hse]
          exact hmin ▸ minEdgeSize_le he
        omega
    have hid_c : (N.contract {s}).IsRIdeal r := by
      have h := hmm.2 ∅ {s} (Finset.empty_subset _) (Finset.singleton_subset_iff.mpr hs)
        (Finset.disjoint_empty_left _) (by simp)
      simpa [minor] using h
    have hge_r : (r : ℝ) ≤ ∑ u ∈ (N.contract {s}).ground,
        (if u ∈ N.ground \ {s} then z u else 0) * (y u : ℝ) := by
      by_contra hlt
      push Not at hlt
      exact not_isRIdeal_of_blocker_witness (by omega)
        (hz_contract {s} (Finset.singleton_subset_iff.mpr hs)) hyc hlt hid_c
    have hcost_eq : (∑ u ∈ (N.contract {s}).ground,
        (if u ∈ N.ground \ {s} then z u else 0) * (y u : ℝ)) =
        (∑ u ∈ N.ground, z u) - z s + ∑ u ∈ C, z u := by
      simp only [contract, y]
      have h1 : (∑ u ∈ N.ground \ {s}, (if u ∈ N.ground \ {s} then z u else 0) *
          (((if u ∈ N.ground \ {s} then 1 else 0) + (if u ∈ C then 1 else 0) : ℕ) : ℝ)) =
          (∑ u ∈ N.ground \ {s}, z u) + ∑ u ∈ N.ground \ {s}, if u ∈ C then z u else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u hu => ?_
        by_cases huC : u ∈ C
        · simp [hu, huC]; ring
        · simp [hu, huC]
      rw [h1]
      have h2 : (∑ u ∈ N.ground \ {s}, z u) = (∑ u ∈ N.ground, z u) - z s := by
        rw [← Finset.sum_sdiff (Finset.singleton_subset_iff.mpr hs), Finset.sum_singleton]
        ring
      have h3 : (∑ u ∈ N.ground \ {s}, if u ∈ C then z u else 0) = ∑ u ∈ C, z u := by
        rw [← Finset.sum_filter]
        congr 1; ext u; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hu => hCG hu
      rw [h2, h3]
    rw [hcost_eq, hz_sum] at hge_r
    linarith
  -- (3) No twins
  have hno_twins : ∀ a ∈ N.ground, ∀ b ∈ N.ground, a ≠ b → N.minEdgeStar a ≠ N.minEdgeStar b := by
    intro a ha b hb hab heq
    have hcov_ab : (N.linkClutter a).IsCover {b} := by
      refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hab.symm, hb⟩), fun f hf => ?_⟩
      simp only [linkClutter, Finset.mem_image, Finset.mem_filter] at hf
      rcases hf with ⟨h, ⟨hhmin, hah⟩, rfl⟩
      have hmem : h ∈ N.minEdgeStar a := Finset.mem_filter.mpr ⟨hhmin, hah⟩
      rw [heq] at hmem
      have hbh : b ∈ h := (Finset.mem_filter.mp hmem).2
      exact ⟨b, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self b, Finset.mem_erase.mpr ⟨hab.symm, hbh⟩⟩⟩
    have hcov_ba : (N.linkClutter b).IsCover {a} := by
      refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hab, ha⟩), fun f hf => ?_⟩
      simp only [linkClutter, Finset.mem_image, Finset.mem_filter] at hf
      rcases hf with ⟨h, ⟨hhmin, hbh⟩, rfl⟩
      have hmem : h ∈ N.minEdgeStar b := Finset.mem_filter.mpr ⟨hhmin, hbh⟩
      rw [← heq] at hmem
      have hah : a ∈ h := (Finset.mem_filter.mp hmem).2
      exact ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self a, Finset.mem_erase.mpr ⟨hab, hah⟩⟩⟩
    have h1 := hlink_floor a ha {b} hcov_ab
    have h2 := hlink_floor b hb {a} hcov_ba
    simp only [Finset.sum_singleton] at h1 h2
    linarith
  -- (4) Complement witness
  have hcomp : ∀ T : Finset α, T.Nonempty → N.IsCover T →
      ∃ F ∈ N.edges, (F \ T).card ≤ r - 2 := by
    intro T hTne hTcov
    by_contra hno
    push Not at hno
    have hTge : ∀ F ∈ N.edges, r - 1 ≤ (F \ T).card := fun F hF => by have := hno F hF; omega
    have hrc : (N.contract T).IsRCover (r - 1) (fun _ => 1) := by
      intro f hf
      rcases mem_minimalize.mp hf with ⟨hfimg, _⟩
      rcases Finset.mem_image.mp hfimg with ⟨F, hF, rfl⟩
      simpa [Finset.sum_const] using hTge F hF
    have hid_T : (N.contract T).IsRIdeal (r - 1) := by
      have hid_r : (N.contract T).IsRIdeal r := by
        have h := hmm.2 ∅ T (Finset.empty_subset _) hTcov.1 (Finset.disjoint_empty_left _)
          (by simpa using hTne)
        simpa [minor] using h
      exact isRIdeal_mono (by omega) (by omega) hid_r
    have hge_r1 : ((r - 1 : ℕ) : ℝ) ≤
        ∑ v ∈ (N.contract T).ground, (if v ∈ N.ground \ T then z v else 0) * ((1 : ℕ) : ℝ) := by
      by_contra hlt
      push Not at hlt
      exact not_isRIdeal_of_blocker_witness (by omega) (hz_contract T hTcov.1) hrc hlt hid_T
    have hsum_compl : (∑ v ∈ (N.contract T).ground,
        (if v ∈ N.ground \ T then z v else 0) * ((1 : ℕ) : ℝ)) = ∑ v ∈ N.ground \ T, z v := by
      simp only [contract, Nat.cast_one, mul_one]
      exact Finset.sum_congr rfl fun v hv => by simp [hv]
    rw [hsum_compl] at hge_r1
    rcases exists_isMinCover_subset hTcov with ⟨T', hT'min, hT'sub⟩
    have hzT : (1 : ℝ) ≤ ∑ v ∈ T, z v := by
      calc (1 : ℝ) ≤ ∑ v ∈ T', z v := hz.2.2 T' (isMinCover_iff_mem_minCovers.mpr hT'min)
        _ ≤ ∑ v ∈ T, z v := Finset.sum_le_sum_of_subset_of_nonneg hT'sub (fun v hv _ => hz.1 v (hTcov.1 hv))
    have hsplit : (∑ v ∈ N.ground \ T, z v) + ∑ v ∈ T, z v = ∑ v ∈ N.ground, z v :=
      Finset.sum_sdiff hTcov.1
    have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ r)
    rw [hr1_cast] at hge_r1
    linarith
  exact ⟨hδ, hz_pos, hyStar_eq_one, hy_eq_one, hz_sum, hv_in_minEdge, hlink_floor, hno_twins, hcomp⟩

end Clutter

end DingClutter
