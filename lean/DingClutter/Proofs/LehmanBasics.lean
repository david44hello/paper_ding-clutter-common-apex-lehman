/-
Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import DingClutter.Defs.Core
public import DingClutter.Proofs.ClutterBasics
public import DingClutter.Proofs.CommonApexBase
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 Foundations: Polymorphic Lehman-Core Algebra & One-Hole Packing Law

Self-contained zero-external-hypothesis algebraic toolkit for any clutter `M : Clutter α`
satisfying `M.HasLehmanCore`:
- explicit inverse `(J + d I)⁻¹ = (1/d) I - (1/(d(m+d))) J` over `ℚ` and `ℝ`,
- `Amat * Bmatᵀ = J + d I` implies `Bmatᵀ * Amat = J + d I` and `Amatᵀ * Bmat = J + d I`,
- vertex-sum identities `Aᵀ B u = (∑ u) 1 + d u` and `A Bᵀ λ = (∑ λ) 1 + d λ`,
- injectivity of `B` and `Bᵀ` (uniqueness of cover weights `λ` and of trace indicator `1_P`),
- sharp-order identities (`q = r + 1`, `d = s - 1`, `B i ⊆ A i`), and
- the universal one-hole law `λ i = (1 - 1_{j ∈ A i}) / d` (`eq:one-hole-law`).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace DingClutter

namespace Proofs

variable {α : Type*} [DecidableEq α]

/-! ### Explicit Inverse of `J + d I` and Polymorphic Lehman Core Algebra -/

lemma lehman_core_bounds {M : Clutter α} (hM : M.HasLehmanCore) :
    let m := M.ground.card
    let q := M.minEdgeSize
    let s := M.tau
    let d := q * s - m
    1 ≤ d ∧ d ≤ min q s - 1 ∧ (q - 1) * s + 1 ≤ m ∧
    ∀ (A B : Fin m → Finset α),
      (∀ i, A i ∈ M.minEdges) → Function.Injective A →
      (∀ j, B j ∈ M.minSizeCovers) → Function.Injective B →
      (∀ i j, (A i ∩ B j).card = 1 + if i = j then d else 0) →
      (∀ x ∈ M.ground, (Finset.univ.filter (fun i : Fin m => x ∈ A i)).card = q) ∧
      (∀ x ∈ M.ground, (Finset.univ.filter (fun i : Fin m => x ∈ B i)).card = s) ∧
      (∀ (u : α → ℝ), (∀ x, x ∉ M.ground → u x = 0) → ∀ x ∈ M.ground,
        (∑ i : Fin m, if x ∈ A i then (∑ y ∈ B i, u y) else 0) =
          (∑ y ∈ M.ground, u y) + (d : ℝ) * u x) ∧
      (∀ (lam : Fin m → ℝ), ∀ i : Fin m,
        (∑ x ∈ A i, ∑ j : Fin m, if x ∈ B j then lam j else 0) =
          (∑ j : Fin m, lam j) + (d : ℝ) * lam i) ∧
      (∀ (u w : α → ℝ), (∀ x, x ∉ M.ground → u x = 0) → (∀ x, x ∉ M.ground → w x = 0) →
        (∀ i : Fin m, ∑ x ∈ B i, u x = ∑ x ∈ B i, w x) → ∀ x ∈ M.ground, u x = w x) ∧
      (∀ (lam₁ lam₂ : Fin m → ℝ),
        (∀ x ∈ M.ground, (∑ i : Fin m, if x ∈ B i then lam₁ i else 0) =
          ∑ i : Fin m, if x ∈ B i then lam₂ i else 0) →
        ∀ i : Fin m, lam₁ i = lam₂ i) := by
  classical
  dsimp only
  set m := M.ground.card
  set q := M.minEdgeSize
  set s := M.tau
  set d := q * s - m
  rcases hM with ⟨hMne, hq2, hs2, hlt, hAmin_card, hBmin_card, A0, B0, hA0, hA0inj, hB0, hB0inj, hAB0⟩
  have hd1 : 1 ≤ d := by dsimp only [d, q, s, m]; omega
  have hm_pos : 0 < M.ground.card := by
    rcases hMne with ⟨e, he⟩
    have hcard : 2 ≤ e.card := le_trans hq2 (Clutter.minEdgeSize_le_card he)
    exact lt_of_lt_of_le (by omega) (Finset.card_le_card (M.subset_ground e he))
  have hd_le : d ≤ min q s - 1 := by
    have h0 : (A0 ⟨0, hm_pos⟩ ∩ B0 ⟨0, hm_pos⟩).card = 1 + d := by
      simpa [d, q, s, m] using hAB0 ⟨0, hm_pos⟩ ⟨0, hm_pos⟩
    have hA0c : (A0 ⟨0, hm_pos⟩).card = q := (Finset.mem_filter.mp (hA0 ⟨0, hm_pos⟩)).2
    have hB0c : (B0 ⟨0, hm_pos⟩).card = s := (Finset.mem_filter.mp (hB0 ⟨0, hm_pos⟩)).2
    have h1 : (A0 ⟨0, hm_pos⟩ ∩ B0 ⟨0, hm_pos⟩).card ≤ (A0 ⟨0, hm_pos⟩).card :=
      Finset.card_le_card Finset.inter_subset_left
    have h2 : (A0 ⟨0, hm_pos⟩ ∩ B0 ⟨0, hm_pos⟩).card ≤ (B0 ⟨0, hm_pos⟩).card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  have hm_ge : (q - 1) * s + 1 ≤ m := by
    have hqs : (q - 1) * s + s = q * s := by
      calc (q - 1) * s + s = (q - 1 + 1) * s := by ring
        _ = q * s := by congr 1; omega
    omega
  refine ⟨hd1, hd_le, hm_ge, ?_⟩
  intro A B hA hAinj hB hBinj hAB
  -- Build Fin m ≃ {x // x ∈ M.ground} and incidence matrices over ℝ
  let v : Fin m ≃ {x // x ∈ M.ground} := Fintype.equivOfCardEq (by simp [m])
  let Amat : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => if (v j).1 ∈ A i then 1 else 0
  let Bmat : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => if (v j).1 ∈ B i then 1 else 0
  let J : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun _ _ => 1
  let K : Matrix (Fin m) (Fin m) ℝ := J + (d : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hmd_pos_r : (0 : ℝ) < (m : ℝ) + (d : ℝ) := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    linarith
  let C : Matrix (Fin m) (Fin m) ℝ :=
    (1 / (d : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ) - (1 / ((d : ℝ) * ((m : ℝ) + (d : ℝ)))) • J
  -- Verify J * J = m • J, K * C = 1, and C * K = 1
  have hJJ : J * J = (m : ℝ) • J := by
    ext i j; simp [J, Matrix.mul_apply]
  have hKC : K * C = 1 := by
    ext i j
    simp only [K, C, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_one, hJJ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, J, Matrix.of_apply]
    have hdne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos_r
    have hmdne : (m : ℝ) + (d : ℝ) ≠ 0 := ne_of_gt hmd_pos_r
    by_cases hij : i = j <;> simp [hij] <;> field_simp <;> ring
  have hCK : C * K = 1 := by
    ext i j
    simp only [K, C, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_one, hJJ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, J, Matrix.of_apply]
    have hdne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos_r
    have hmdne : (m : ℝ) + (d : ℝ) ≠ 0 := ne_of_gt hmd_pos_r
    by_cases hij : i = j <;> simp [hij] <;> field_simp <;> ring
  -- Verify Amat * Bmatᵀ = K
  have hAB_mat : Amat * Bmatᵀ = K := by
    ext i j
    simp only [Amat, Bmat, K, J, Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply]
    have hsum_inter : (∑ k : Fin m, (if (v k).1 ∈ A i then (1 : ℝ) else 0) *
        (if (v k).1 ∈ B j then 1 else 0)) = ((A i ∩ B j).card : ℝ) := by
      have h1 : ∀ k : Fin m, (if (v k).1 ∈ A i then (1 : ℝ) else 0) *
          (if (v k).1 ∈ B j then 1 else 0) = if (v k).1 ∈ A i ∩ B j then 1 else 0 := by
        intro k; by_cases h1 : (v k).1 ∈ A i <;> by_cases h2 : (v k).1 ∈ B j <;>
          simp [h1, h2, Finset.mem_inter]
      simp_rw [h1]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      have himg : (Finset.univ.filter (fun k : Fin m => (v k).1 ∈ A i ∩ B j)).image (fun k => (v k).1) =
          A i ∩ B j := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact hk
        · intro hx
          have hxG : x ∈ M.ground := M.subset_ground (A i) (Finset.mem_filter.mp (hA i)).1 (Finset.mem_inter.mp hx).1
          exact ⟨v.symm ⟨x, hxG⟩, by simpa using hx, by simp⟩
      have hinj_v : Function.Injective (fun k : Fin m => (v k).1) :=
        fun a b hab => v.injective (Subtype.ext hab)
      rw [← Finset.card_image_of_injective _ hinj_v, himg]
    rw [hsum_inter, hAB i j]
    split_ifs <;> push_cast <;> ring
  -- Hence Amat * (Bmatᵀ * C) = 1 and (C * Amat) * Bmatᵀ = 1; by square-matrix commutativity, both invert!
  have hA_rinv : Amat * (Bmatᵀ * C) = 1 := by rw [← Matrix.mul_assoc, hAB_mat, hKC]
  have hA_linv : (Bmatᵀ * C) * Amat = 1 := mul_eq_one_comm.mp hA_rinv
  have hBt_linv : (C * Amat) * Bmatᵀ = 1 := by rw [Matrix.mul_assoc, hAB_mat, hCK]
  have hBt_rinv : Bmatᵀ * (C * Amat) = 1 := mul_eq_one_comm.mp hBt_linv
  -- Row sums of Amat = q and Bmat = s
  have hA_row : ∀ i : Fin m, ∑ j : Fin m, Amat i j = (q : ℝ) := by
    intro i
    simp only [Amat, Matrix.of_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have himg : (Finset.univ.filter (fun j : Fin m => (v j).1 ∈ A i)).image (fun j => (v j).1) = A i := by
      ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hx
        have hxG := M.subset_ground (A i) (Finset.mem_filter.mp (hA i)).1 hx
        exact ⟨v.symm ⟨x, hxG⟩, by simpa using hx, by simp⟩
    have hinj_v : Function.Injective (fun j : Fin m => (v j).1) :=
      fun a b hab => v.injective (Subtype.ext hab)
    rw [← Finset.card_image_of_injective _ hinj_v, himg, (Finset.mem_filter.mp (hA i)).2]
  have hB_row : ∀ i : Fin m, ∑ j : Fin m, Bmat i j = (s : ℝ) := by
    intro i
    simp only [Bmat, Matrix.of_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have himg : (Finset.univ.filter (fun j : Fin m => (v j).1 ∈ B i)).image (fun j => (v j).1) = B i := by
      ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hx
        have hxG := (Finset.mem_filter.mp (Finset.mem_filter.mp (hB i)).1).1 |> Finset.mem_powerset.mp |> (· hx)
        exact ⟨v.symm ⟨x, hxG⟩, by simpa using hx, by simp⟩
    have hinj_v : Function.Injective (fun j : Fin m => (v j).1) :=
      fun a b hab => v.injective (Subtype.ext hab)
    rw [← Finset.card_image_of_injective _ hinj_v, himg, (Finset.mem_filter.mp (hB i)).2]
  -- Deduce Amat * J = q • J, Bmat * J = s • J, and hence Bmatᵀ * J = s • J and Amatᵀ * J = q • J!
  have hAJ : Amat * J = (q : ℝ) • J := by
    ext i j; simp only [Matrix.mul_apply, J, Matrix.of_apply, mul_one, Matrix.smul_apply, smul_eq_mul]
    exact hA_row i
  have hBJ : Bmat * J = (s : ℝ) • J := by
    ext i j; simp only [Matrix.mul_apply, J, Matrix.of_apply, mul_one, Matrix.smul_apply, smul_eq_mul]
    exact hB_row i
  have hmd_eq : (m : ℝ) + (d : ℝ) = (q : ℝ) * (s : ℝ) := by
    have : m + d = q * s := by omega
    exact_mod_cast this
  have hKJ : K * J = ((q : ℝ) * (s : ℝ)) • J := by
    rw [show K = J + (d : ℝ) • 1 from rfl, Matrix.add_mul, hJJ, Matrix.smul_mul, Matrix.one_mul,
      ← add_smul, hmd_eq]
  have hBtJ : Bmatᵀ * J = (s : ℝ) • J := by
    have h1 : Amat * (Bmatᵀ * J) = Amat * ((s : ℝ) • J) := by
      rw [← Matrix.mul_assoc, hAB_mat, hKJ, Matrix.mul_smul, hAJ, smul_smul]; ring_nf
    calc Bmatᵀ * J = 1 * (Bmatᵀ * J) := (Matrix.one_mul _).symm
      _ = ((Bmatᵀ * C) * Amat) * (Bmatᵀ * J) := by rw [hA_linv]
      _ = (Bmatᵀ * C) * (Amat * (Bmatᵀ * J)) := by rw [Matrix.mul_assoc]
      _ = (Bmatᵀ * C) * (Amat * ((s : ℝ) • J)) := by rw [h1]
      _ = ((Bmatᵀ * C) * Amat) * ((s : ℝ) • J) := by rw [← Matrix.mul_assoc]
      _ = (s : ℝ) • J := by rw [hA_linv, Matrix.one_mul]
  have hAtJ : Amatᵀ * J = (q : ℝ) • J := by
    have hBA_mat : Bmat * Amatᵀ = K := by
      have ht := congrArg Matrix.transpose hAB_mat
      rw [Matrix.transpose_mul, Matrix.transpose_transpose] at ht
      have hKt : Kᵀ = K := by
        ext i j; simp [K, J, Matrix.one_apply, eq_comm]
      rwa [hKt] at ht
    have h1 : Bmat * (Amatᵀ * J) = Bmat * ((q : ℝ) • J) := by
      rw [← Matrix.mul_assoc, hBA_mat, hKJ, Matrix.mul_smul, hBJ, smul_smul]
    have hB_rinv : (Amatᵀ * C) * Bmat = 1 := by
      have h2 : Bmat * (Amatᵀ * C) = 1 := by rw [← Matrix.mul_assoc, hBA_mat, hKC]
      exact mul_eq_one_comm.mp h2
    calc Amatᵀ * J = 1 * (Amatᵀ * J) := (Matrix.one_mul _).symm
      _ = ((Amatᵀ * C) * Bmat) * (Amatᵀ * J) := by rw [hB_rinv]
      _ = (Amatᵀ * C) * (Bmat * (Amatᵀ * J)) := by rw [Matrix.mul_assoc]
      _ = (Amatᵀ * C) * (Bmat * ((q : ℝ) • J)) := by rw [h1]
      _ = ((Amatᵀ * C) * Bmat) * ((q : ℝ) • J) := by rw [← Matrix.mul_assoc]
      _ = (q : ℝ) • J := by rw [hB_rinv, Matrix.one_mul]
  -- Hence J * Amat = q • J = Amat * J, so K * Amat = Amat * K, giving Bmatᵀ * Amat = K and Amatᵀ * Bmat = K!
  have hJA : J * Amat = (q : ℝ) • J := by
    have ht := congrArg Matrix.transpose hAtJ
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul] at ht
    have hJt : Jᵀ = J := by ext i j; simp [J]
    rwa [hJt] at ht
  have hKA : K * Amat = Amat * K := by
    rw [show K = J + (d : ℝ) • 1 from rfl, Matrix.add_mul, Matrix.mul_add, hJA, hAJ,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have hBtA : Bmatᵀ * Amat = K := by
    have h1 : Amat * (Bmatᵀ * Amat) = Amat * K := by
      rw [← Matrix.mul_assoc, hAB_mat, hKA]
    calc Bmatᵀ * Amat = 1 * (Bmatᵀ * Amat) := (Matrix.one_mul _).symm
      _ = ((Bmatᵀ * C) * Amat) * (Bmatᵀ * Amat) := by rw [hA_linv]
      _ = (Bmatᵀ * C) * (Amat * (Bmatᵀ * Amat)) := by rw [Matrix.mul_assoc]
      _ = (Bmatᵀ * C) * (Amat * K) := by rw [h1]
      _ = ((Bmatᵀ * C) * Amat) * K := by rw [← Matrix.mul_assoc]
      _ = K := by rw [hA_linv, Matrix.one_mul]
  have hAtB : Amatᵀ * Bmat = K := by
    have ht := congrArg Matrix.transpose hBtA
    rw [Matrix.transpose_mul, Matrix.transpose_transpose] at ht
    have hKt : Kᵀ = K := by ext i j; simp [K, J, Matrix.one_apply, eq_comm]
    rwa [hKt] at ht
  -- Extract all 6 conclusions cleanly!
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Column sum of A = q
    intro x hx
    let j := v.symm ⟨x, hx⟩
    have hj : (v j).1 = x := by simp [j]
    have hentry := congrArg (fun M => M j j) hAtJ
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Amat, J, Matrix.smul_apply,
      Matrix.of_apply, mul_one, smul_eq_mul, hj] at hentry
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at hentry
    exact_mod_cast hentry
  · -- Column sum of B = s
    intro x hx
    let j := v.symm ⟨x, hx⟩
    have hj : (v j).1 = x := by simp [j]
    have hentry := congrArg (fun M => M j j) hBtJ
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Bmat, J, Matrix.smul_apply,
      Matrix.of_apply, mul_one, smul_eq_mul, hj] at hentry
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at hentry
    exact_mod_cast hentry
  · -- Aᵀ B u = (∑ u) 1 + d u
    intro u _ x hx
    let jx := v.symm ⟨x, hx⟩
    have hjx : (v jx).1 = x := by simp [jx]
    let uvec : Fin m → ℝ := fun k => u (v k).1
    have hvec := congrFun (congrArg (fun M => M.mulVec uvec) hAtB) jx
    rw [← Matrix.mulVec_mulVec] at hvec
    have hlhs : (Amatᵀ.mulVec (Bmat.mulVec uvec)) jx =
        ∑ i : Fin m, if x ∈ A i then (∑ y ∈ B i, u y) else 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Amat, Bmat, Matrix.of_apply, hjx]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hxA : x ∈ A i
      · simp only [hxA, ↓reduceIte, one_mul]
        calc ∑ k : Fin m, (if (v k).1 ∈ B i then (1 : ℝ) else 0) * u (v k).1
            = ∑ k : Fin m, if (v k).1 ∈ B i then u (v k).1 else 0 :=
              Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
          _ = ∑ y ∈ M.ground, if y ∈ B i then u y else 0 := by
              refine Finset.sum_nbij (fun k => (v k).1) (fun k _ => (v k).2)
                (fun a _ b _ h => v.injective (Subtype.ext h))
                (fun y hy => ⟨v.symm ⟨y, hy⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
          _ = ∑ y ∈ B i, u y := by
              rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext y; simp only [Finset.mem_filter]
              exact ⟨fun h => h.2, fun hy => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (hB i)).1).1 |>
                Finset.mem_powerset.mp |> (· hy), hy⟩⟩
      · simp [hxA]
    have hrhs : (K.mulVec uvec) jx = (∑ y ∈ M.ground, u y) + (d : ℝ) * u x := by
      simp only [Matrix.mulVec, dotProduct, K, J, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.of_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, one_mul]
      have h1 : ∑ k : Fin m, uvec k = ∑ y ∈ M.ground, u y :=
        Finset.sum_nbij (fun k => (v k).1) (fun k _ => (v k).2)
          (fun a _ b _ h => v.injective (Subtype.ext h))
          (fun y hy => ⟨v.symm ⟨y, hy⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
      have h2 : ∑ k : Fin m, (d : ℝ) * (if jx = k then 1 else 0) * uvec k = (d : ℝ) * u x := by
        rw [Finset.sum_eq_single jx]
        · simp [uvec, hjx]
        · intro k _ hne; simp [Ne.symm hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [h1, h2]
    rw [← hlhs, ← hrhs, hvec]
  · -- A Bᵀ lam = (∑ lam) 1 + d lam
    intro lam i
    have hvec := congrFun (congrArg (fun M => M.mulVec lam) hAB_mat) i
    rw [← Matrix.mulVec_mulVec] at hvec
    have hlhs : (Amat.mulVec (Bmatᵀ.mulVec lam)) i =
        ∑ x ∈ A i, ∑ j : Fin m, if x ∈ B j then lam j else 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Amat, Bmat, Matrix.of_apply]
      calc ∑ k : Fin m, (if (v k).1 ∈ A i then (1 : ℝ) else 0) *
              (∑ j : Fin m, (if (v k).1 ∈ B j then 1 else 0) * lam j)
          = ∑ k : Fin m, if (v k).1 ∈ A i then (∑ j : Fin m, if (v k).1 ∈ B j then lam j else 0) else 0 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases h : (v k).1 ∈ A i
            · simp only [h, ↓reduceIte, one_mul]
              exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
            · simp [h]
        _ = ∑ x ∈ M.ground, if x ∈ A i then (∑ j : Fin m, if x ∈ B j then lam j else 0) else 0 :=
            Finset.sum_nbij (fun k => (v k).1) (fun k _ => (v k).2)
              (fun a _ b _ h => v.injective (Subtype.ext h))
              (fun y hy => ⟨v.symm ⟨y, hy⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
        _ = ∑ x ∈ A i, ∑ j : Fin m, if x ∈ B j then lam j else 0 := by
            rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext x; simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun hx => ⟨M.subset_ground (A i) (Finset.mem_filter.mp (hA i)).1 hx, hx⟩⟩
    have hrhs : (K.mulVec lam) i = (∑ j : Fin m, lam j) + (d : ℝ) * lam i := by
      simp only [Matrix.mulVec, dotProduct, K, J, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.of_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, one_mul]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hne; simp [Ne.symm hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [← hlhs, ← hrhs, hvec]
  · -- Injectivity of B on vertex vectors
    intro u w _ _ hEq x hx
    let uvec : Fin m → ℝ := fun k => u (v k).1
    let wvec : Fin m → ℝ := fun k => w (v k).1
    have hBuw : Bmat.mulVec uvec = Bmat.mulVec wvec := by
      ext i
      have hconv : ∀ f : α → ℝ, (Bmat.mulVec (fun k => f (v k).1)) i = ∑ y ∈ B i, f y := by
        intro f
        simp only [Matrix.mulVec, dotProduct, Bmat, Matrix.of_apply]
        calc ∑ k : Fin m, (if (v k).1 ∈ B i then (1 : ℝ) else 0) * f (v k).1
            = ∑ k : Fin m, if (v k).1 ∈ B i then f (v k).1 else 0 :=
              Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
          _ = ∑ y ∈ M.ground, if y ∈ B i then f y else 0 :=
              Finset.sum_nbij (fun k => (v k).1) (fun k _ => (v k).2)
                (fun a _ b _ h => v.injective (Subtype.ext h))
                (fun y hy => ⟨v.symm ⟨y, hy⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
          _ = ∑ y ∈ B i, f y := by
              rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext y; simp only [Finset.mem_filter]
              exact ⟨fun h => h.2, fun hy => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (hB i)).1).1 |>
                Finset.mem_powerset.mp |> (· hy), hy⟩⟩
      rw [hconv u, hconv w, hEq i]
    have hB_linv : (C * Amatᵀ) * Bmat = 1 := by
      rw [Matrix.mul_assoc, hAtB, hCK]
    have huw : uvec = wvec := by
      calc uvec = (1 : Matrix (Fin m) (Fin m) ℝ).mulVec uvec := (Matrix.one_mulVec _).symm
        _ = ((C * Amatᵀ) * Bmat).mulVec uvec := by rw [hB_linv]
        _ = (C * Amatᵀ).mulVec (Bmat.mulVec uvec) := by rw [Matrix.mulVec_mulVec]
        _ = (C * Amatᵀ).mulVec (Bmat.mulVec wvec) := by rw [hBuw]
        _ = ((C * Amatᵀ) * Bmat).mulVec wvec := Matrix.mulVec_mulVec _ _ _
        _ = wvec := by rw [hB_linv, Matrix.one_mulVec]
    have hpt := congrFun huw (v.symm ⟨x, hx⟩)
    simpa [uvec, wvec] using hpt
  · -- Injectivity of Bᵀ on cover-weight vectors
    intro lam₁ lam₂ hEq i
    have hBt_eq : Bmatᵀ.mulVec lam₁ = Bmatᵀ.mulVec lam₂ := by
      ext k
      have hconv : ∀ l : Fin m → ℝ, (Bmatᵀ.mulVec l) k = ∑ j : Fin m, if (v k).1 ∈ B j then l j else 0 := by
        intro l
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Bmat, Matrix.of_apply]
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [hconv lam₁, hconv lam₂, hEq (v k).1 (v k).2]
    have hlam : lam₁ = lam₂ := by
      calc lam₁ = (1 : Matrix (Fin m) (Fin m) ℝ).mulVec lam₁ := (Matrix.one_mulVec _).symm
        _ = ((C * Amat) * Bmatᵀ).mulVec lam₁ := by rw [hBt_linv]
        _ = (C * Amat).mulVec (Bmatᵀ.mulVec lam₁) := by rw [Matrix.mulVec_mulVec]
        _ = (C * Amat).mulVec (Bmatᵀ.mulVec lam₂) := by rw [hBt_eq]
        _ = ((C * Amat) * Bmatᵀ).mulVec lam₂ := Matrix.mulVec_mulVec _ _ _
        _ = lam₂ := by rw [hBt_linv, Matrix.one_mulVec]
    exact congrFun hlam i

/-! ### Sharp-Order Identities (`eq:sharp-identities`) and One-Hole Law (`eq:one-hole-law`) -/

lemma sharp_order_identities {r : ℕ} {M : Clutter α}
    (hM : M.HasLehmanCore) (hMq : r + 1 ≤ M.minEdgeSize)
    (hsharp : M.ground.card = r * M.tau + 1) :
    let m := M.ground.card
    let s := M.tau
    let d := M.minEdgeSize * s - m
    M.minEdgeSize = r + 1 ∧ d = s - 1 ∧
    ∀ (A B : Fin m → Finset α),
      (∀ i, A i ∈ M.minEdges) → Function.Injective A →
      (∀ j, B j ∈ M.minSizeCovers) → Function.Injective B →
      (∀ i j, (A i ∩ B j).card = 1 + if i = j then d else 0) →
      ∀ i : Fin m, B i ⊆ A i := by
  dsimp only
  have ⟨hd1, hd_le, hm_ge, _⟩ := lehman_core_bounds hM
  have hs2 : 2 ≤ M.tau := hM.2.2.1
  have hq_eq : M.minEdgeSize = r + 1 := by
    have h1 : (M.minEdgeSize - 1) * M.tau + 1 ≤ r * M.tau + 1 := hsharp ▸ hm_ge
    have h2 : M.minEdgeSize - 1 ≤ r := Nat.le_of_mul_le_mul_right (by omega) (by omega : 0 < M.tau)
    omega
  have hd_eq : M.minEdgeSize * M.tau - M.ground.card = M.tau - 1 := by
    rw [hq_eq, hsharp]
    have : (r + 1) * M.tau = r * M.tau + M.tau := by ring
    omega
  refine ⟨hq_eq, hd_eq, ?_⟩
  intro A B _ _ hB _ hAB i
  have hBi_card : (B i).card = M.tau := (Finset.mem_filter.mp (hB i)).2
  have hinter_card : (A i ∩ B i).card = M.tau := by
    have h1 := hAB i i; simp only [↓reduceIte] at h1; omega
  have heq : A i ∩ B i = B i := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  exact heq ▸ Finset.inter_subset_left

/-- Universal one-hole packing law (`eq:one-hole-law`): on a sharp-order Lehman clutter `M`
with matched `A, B`, if an `r`-ideal packing on a clutter `N'` (whose ground set contains
`M.ground.erase j` and whose edges include `M.contract {j}`) uses unit capacity `1` on
`M.ground.erase j` and `0` on `j`, then every supported cover intersects `M.ground` in a
minimum cover `B i` with exact scaled weight `λ i = (1 - 1_{j ∈ A i}) / d`! -/
lemma sharp_one_hole_law {r : ℕ} (hr : 1 ≤ r) {M : Clutter α}
    (hM : M.HasLehmanCore) (hMq : r + 1 ≤ M.minEdgeSize)
    (hsharp : M.ground.card = r * M.tau + 1)
    {A B : Fin M.ground.card → Finset α}
    (hA : ∀ i, A i ∈ M.minEdges) (hAinj : Function.Injective A)
    (hB : ∀ j, B j ∈ M.minSizeCovers) (hBinj : Function.Injective B)
    (hAB : ∀ i j, (A i ∩ B j).card = 1 + if i = j then M.minEdgeSize * M.tau - M.ground.card else 0)
    {j : α} (hj : j ∈ M.ground)
    {t : Finset (Finset α)} {μ : Finset α → ℝ}
    (hμ_pos : ∀ C ∈ t, 0 < μ C)
    (hsum1 : ∑ C ∈ t, μ C = 1)
    (hC_cov : ∀ C ∈ t, (M.contract {j}).IsCover (C ∩ M.ground))
    (hdom_W : ∀ x ∈ M.ground.erase j, (r : ℝ) * (∑ C ∈ t, if x ∈ C then μ C else 0) ≤ 1)
    (hno_j : ∀ C ∈ t, j ∉ C) :
    (∀ C ∈ t, ∃ i : Fin M.ground.card, C ∩ M.ground = B i) ∧
    (∀ i : Fin M.ground.card,
      (r : ℝ) * (∑ C ∈ t.filter (fun C => C ∩ M.ground = B i), μ C) =
        (1 - if j ∈ A i then (1 : ℝ) else 0) / ((M.tau - 1 : ℕ) : ℝ)) := by
  classical
  have ⟨hq_eq, hd_eq, _⟩ := sharp_order_identities hM hMq hsharp
  have ⟨hd1, _, _, hmat⟩ := lehman_core_bounds hM
  have ⟨_, _, _, hABt_lam, _, _⟩ := hmat A B hA hAinj hB hBinj hAB
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hC_ge_s : ∀ C ∈ t, M.tau ≤ (C ∩ M.ground).card := fun C hC =>
    tau_le_card_of_isCover (Clutter.isCover_of_contract (hC_cov C hC))
  have her_card : (M.ground.erase j).card = r * M.tau := by
    have := Finset.card_erase_add_one hj; omega
  have hswap : ∑ C ∈ t, (r : ℝ) * μ C * ((C ∩ M.ground).card : ℝ) =
      ∑ x ∈ M.ground.erase j, (r : ℝ) * (∑ C ∈ t, if x ∈ C then μ C else 0) := by
    calc ∑ C ∈ t, (r : ℝ) * μ C * ((C ∩ M.ground).card : ℝ)
        = ∑ C ∈ t, ∑ x ∈ M.ground.erase j, if x ∈ C then (r : ℝ) * μ C else 0 := by
          refine Finset.sum_congr rfl fun C hC => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          congr 2; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter]
          exact ⟨fun ⟨hxC, hxG⟩ => ⟨⟨fun h => hno_j C hC (h ▸ hxC), hxG⟩, hxC⟩,
            fun ⟨⟨_, hxG⟩, hxC⟩ => ⟨hxC, hxG⟩⟩
      _ = ∑ x ∈ M.ground.erase j, ∑ C ∈ t, if x ∈ C then (r : ℝ) * μ C else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun x _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun C _ => by split_ifs <;> ring
  have hlo : (r : ℝ) * (M.tau : ℝ) ≤ ∑ C ∈ t, (r : ℝ) * μ C * ((C ∩ M.ground).card : ℝ) := by
    calc (r : ℝ) * (M.tau : ℝ) = ∑ C ∈ t, (r : ℝ) * μ C * (M.tau : ℝ) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, hsum1, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun C hC => by
          have hge : (M.tau : ℝ) ≤ ((C ∩ M.ground).card : ℝ) := by exact_mod_cast hC_ge_s C hC
          exact mul_le_mul_of_nonneg_left hge (le_of_lt (mul_pos hrpos (hμ_pos C hC)))
  have hhi : ∑ x ∈ M.ground.erase j, (r : ℝ) * (∑ C ∈ t, if x ∈ C then μ C else 0) ≤ (r : ℝ) * (M.tau : ℝ) := by
    calc _ ≤ ∑ _x ∈ M.ground.erase j, (1 : ℝ) := Finset.sum_le_sum hdom_W
      _ = ((M.ground.erase j).card : ℝ) := by simp
      _ = (r : ℝ) * (M.tau : ℝ) := by exact_mod_cast her_card
  have hC_eq_s : ∀ C ∈ t, (C ∩ M.ground).card = M.tau := by
    intro C hC
    have hdiff : ∑ C' ∈ t, ((r : ℝ) * μ C' * ((C' ∩ M.ground).card : ℝ) - (r : ℝ) * μ C' * (M.tau : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum1, mul_one]; linarith
    have hnn : ∀ C' ∈ t, 0 ≤ (r : ℝ) * μ C' * ((C' ∩ M.ground).card : ℝ) - (r : ℝ) * μ C' * (M.tau : ℝ) := by
      intro C' hC'
      have hge : (M.tau : ℝ) ≤ ((C' ∩ M.ground).card : ℝ) := by exact_mod_cast hC_ge_s C' hC'
      have hpos := mul_pos hrpos (hμ_pos C' hC')
      nlinarith
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff C hC
    have hcr : ((C ∩ M.ground).card : ℝ) = (M.tau : ℝ) :=
      mul_left_cancel₀ (ne_of_gt (mul_pos hrpos (hμ_pos C hC))) (by linarith)
    exact_mod_cast hcr
  have hsat_W : ∀ x ∈ M.ground.erase j, (r : ℝ) * (∑ C ∈ t, if x ∈ C then μ C else 0) = 1 := by
    intro x hx
    have hdiff : ∑ x' ∈ M.ground.erase j, ((1 : ℝ) - (r : ℝ) * (∑ C ∈ t, if x' ∈ C then μ C else 0)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcast : ((M.ground.erase j).card : ℝ) = (r : ℝ) * (M.tau : ℝ) := by exact_mod_cast her_card
      linarith
    have hnn : ∀ x' ∈ M.ground.erase j, 0 ≤ (1 : ℝ) - (r : ℝ) * (∑ C ∈ t, if x' ∈ C then μ C else 0) :=
      fun x' hx' => by linarith [hdom_W x' hx']
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff x hx
    linarith
  have hB_surj : Finset.univ.image B = M.minSizeCovers := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro S hS; rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩; exact hB i
    · rw [Finset.card_image_of_injective _ hBinj, Finset.card_fin, hM.2.2.2.2.2.1]
  have hC_in_B : ∀ C ∈ t, ∃ i : Fin M.ground.card, C ∩ M.ground = B i := by
    intro C hC
    have hcov : M.IsCover (C ∩ M.ground) := Clutter.isCover_of_contract (hC_cov C hC)
    have hcard : (C ∩ M.ground).card = M.tau := hC_eq_s C hC
    have hminC : M.IsMinCover (C ∩ M.ground) := by
      refine ⟨hcov, fun B' _ hB'cov hB'sub => ?_⟩
      have hge := tau_le_card_of_isCover hB'cov
      exact Finset.eq_of_subset_of_card_le hB'sub (by omega)
    have hmem_ms : C ∩ M.ground ∈ M.minSizeCovers :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hcov.1, hminC⟩, hcard⟩
    rw [← hB_surj] at hmem_ms
    rcases Finset.mem_image.mp hmem_ms with ⟨i, _, hi⟩
    exact ⟨i, hi.symm⟩
  refine ⟨hC_in_B, ?_⟩
  let lam : Fin M.ground.card → ℝ := fun i => (r : ℝ) * (∑ C ∈ t.filter (fun C => C ∩ M.ground = B i), μ C)
  have hlam_sum : ∑ i : Fin M.ground.card, lam i = (r : ℝ) := by
    have hpart : ∑ i : Fin M.ground.card, ∑ C ∈ t.filter (fun C => C ∩ M.ground = B i), μ C = ∑ C ∈ t, μ C := by
      calc ∑ i : Fin M.ground.card, ∑ C ∈ t.filter (fun C => C ∩ M.ground = B i), μ C
          = ∑ i : Fin M.ground.card, ∑ C ∈ t, if C ∩ M.ground = B i then μ C else 0 :=
            Finset.sum_congr rfl fun i _ => Finset.sum_filter _ _
        _ = ∑ C ∈ t, ∑ i : Fin M.ground.card, if C ∩ M.ground = B i then μ C else 0 := Finset.sum_comm
        _ = ∑ C ∈ t, μ C := by
            refine Finset.sum_congr rfl fun C hC => ?_
            rcases hC_in_B C hC with ⟨i₀, hi₀⟩
            rw [Finset.sum_eq_single i₀]
            · simp [hi₀]
            · intro i _ hne; exact if_neg fun h => hne (hBinj (hi₀.symm.trans h)).symm
            · intro h; exact False.elim (h (Finset.mem_univ _))
    simp only [lam, ← Finset.mul_sum, hpart, hsum1, mul_one]
  have hBt_lam : ∀ x ∈ M.ground, (∑ i : Fin M.ground.card, if x ∈ B i then lam i else 0) = if x = j then 0 else 1 := by
    intro x hx
    have h1 : (∑ i : Fin M.ground.card, if x ∈ B i then lam i else 0) =
        (r : ℝ) * (∑ C ∈ t, if x ∈ C then μ C else 0) := by
      calc ∑ i : Fin M.ground.card, (if x ∈ B i then (r : ℝ) * ∑ C ∈ t.filter (fun C => C ∩ M.ground = B i), μ C else 0)
          = (r : ℝ) * ∑ i : Fin M.ground.card, ∑ C ∈ t, if x ∈ B i ∧ C ∩ M.ground = B i then μ C else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hxB : x ∈ B i
            · simp only [hxB, true_and, ↓reduceIte, Finset.sum_filter]
            · simp only [hxB, false_and, ↓reduceIte, Finset.sum_const_zero, mul_zero]
        _ = (r : ℝ) * ∑ C ∈ t, ∑ i : Fin M.ground.card, if x ∈ B i ∧ C ∩ M.ground = B i then μ C else 0 := by
            rw [Finset.sum_comm]
        _ = (r : ℝ) * ∑ C ∈ t, if x ∈ C then μ C else 0 := by
            congr 1; refine Finset.sum_congr rfl fun C hC => ?_
            rcases hC_in_B C hC with ⟨i₀, hi₀⟩
            rw [Finset.sum_eq_single i₀]
            · have hiff : x ∈ B i₀ ↔ x ∈ C := by rw [← hi₀]; simp [Finset.mem_inter, hx]
              simp [hi₀, hiff]
            · intro i _ hne; exact if_neg fun h => hne (hBinj (hi₀.symm.trans h.2)).symm
            · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [h1]
    by_cases hxj : x = j
    · rw [hxj, if_pos rfl]
      have h0 : ∑ C ∈ t, (if j ∈ C then μ C else 0) = 0 :=
        Finset.sum_eq_zero fun C hC => if_neg (hno_j C hC)
      rw [h0, mul_zero]
    · rw [if_neg hxj]; exact hsat_W x (Finset.mem_erase.mpr ⟨hxj, hx⟩)
  intro i
  have hAB_i := hABt_lam lam i
  have hlhs_i : ∑ x ∈ A i, (∑ k : Fin M.ground.card, if x ∈ B k then lam k else 0) =
      (r : ℝ) + 1 - if j ∈ A i then (1 : ℝ) else 0 := by
    have h1 : ∑ x ∈ A i, (∑ k : Fin M.ground.card, if x ∈ B k then lam k else 0) =
        ∑ x ∈ A i, (if x = j then (0 : ℝ) else 1) :=
      Finset.sum_congr rfl fun x hx => hBt_lam x (M.subset_ground (A i) (Finset.mem_filter.mp (hA i)).1 hx)
    rw [h1]
    have hAi_card : (A i).card = r + 1 := by rw [← hq_eq]; exact (Finset.mem_filter.mp (hA i)).2
    by_cases hjA : j ∈ A i
    · rw [if_pos hjA, ← Finset.add_sum_erase (A i) _ hjA, if_pos rfl, zero_add]
      calc ∑ x ∈ (A i).erase j, (if x = j then (0 : ℝ) else 1)
          = ∑ _x ∈ (A i).erase j, (1 : ℝ) := Finset.sum_congr rfl fun x hx => if_neg (Finset.mem_erase.mp hx).1
        _ = (((A i).erase j).card : ℝ) := by simp
        _ = (r : ℝ) + 1 - 1 := by rw [Finset.card_erase_of_mem hjA, hAi_card]; simp
    · rw [if_neg hjA]
      calc ∑ x ∈ A i, (if x = j then (0 : ℝ) else 1)
          = ∑ _x ∈ A i, (1 : ℝ) := Finset.sum_congr rfl fun x hx => ite_eq_right_iff.mpr (fun (h : x = j) => False.elim (hjA (h ▸ hx)))
        _ = ((A i).card : ℝ) := by simp
        _ = (r : ℝ) + 1 - 0 := by rw [hAi_card]; push_cast; ring
  rw [hlhs_i, hlam_sum] at hAB_i
  have hd_cast : ((M.minEdgeSize * M.tau - M.ground.card : ℕ) : ℝ) = ((M.tau - 1 : ℕ) : ℝ) := by
    exact_mod_cast hd_eq
  have hs2 : 2 ≤ M.tau := hM.2.2.1
  have hd_pos : (0 : ℝ) < ((M.tau - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M.tau - 1)
  have heq : lam i * ((M.tau - 1 : ℕ) : ℝ) = 1 - if j ∈ A i then (1 : ℝ) else 0 := by
    rw [← hd_cast]; linarith
  exact (eq_div_iff (ne_of_gt hd_pos)).mpr heq

end Proofs

end DingClutter
