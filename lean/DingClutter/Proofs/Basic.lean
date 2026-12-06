/-
Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import DingClutter.Defs.Core
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Basic Clutter, Minor, Cover, and Isomorphism Infrastructure

Shared combinatorial toolkit used across all proof modules:
- `minimalize` characterization,
- minimal covers and `IsCover` / `IsRCover` basics,
- `tauWeighted` / `tauRW` / `tau` / `tauR` / `IsRIdeal` properties (including degenerate minors),
- deletion / contraction / minor composition, commutativity, and cover lifts,
- `Clutter.IsIso` transport of all clutter invariants,
- `minEdgeSize` and `minEdges` utilities.
-/

@[expose] public section

open scoped BigOperators

namespace DingClutter

namespace Clutter

variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-! ## 1. `minimalize` -/

lemma mem_minimalize {S : Finset (Finset α)} {e : Finset α} :
    e ∈ minimalize S ↔ e ∈ S ∧ ∀ e' ∈ S, e' ⊆ e → e' = e := by
  simp [minimalize]

lemma exists_mem_minimalize_subset {S : Finset (Finset α)} {e : Finset α} (he : e ∈ S) :
    ∃ e' ∈ minimalize S, e' ⊆ e := by
  induction hn : e.card using Nat.strong_induction_on generalizing e with
  | h k ih =>
    by_cases hmin : ∀ e' ∈ S, e' ⊆ e → e' = e
    · exact ⟨e, mem_minimalize.mpr ⟨he, hmin⟩, Finset.Subset.refl e⟩
    · push Not at hmin
      rcases hmin with ⟨e', he', hsub, hne⟩
      have hssub : e' ⊂ e := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
      have hcard : e'.card < k := hn ▸ Finset.card_lt_card hssub
      rcases ih e'.card hcard he' rfl with ⟨e'', he'', hsub'⟩
      exact ⟨e'', he'', Finset.Subset.trans hsub' hsub⟩

lemma minimalize_eq_self_of_antichain {S : Finset (Finset α)}
    (hanti : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ⊆ e₂ → e₁ = e₂) :
    minimalize S = S := by
  ext e
  simp only [mem_minimalize, and_iff_left_iff_imp]
  intro he e' he' hsub
  exact hanti e' he' e he hsub

lemma ofMinimal_edges_eq {V : Finset α} {S : Finset (Finset α)}
    (hsub : ∀ e ∈ S, e ⊆ V)
    (hanti : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ⊆ e₂ → e₁ = e₂) :
    (ofMinimal V S).edges = S := by
  have himg : S.image (fun e => e ∩ V) = S := by
    ext e
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨f, hf, rfl⟩
      rwa [Finset.inter_eq_left.mpr (hsub f hf)]
    · intro he
      exact ⟨e, he, Finset.inter_eq_left.mpr (hsub e he)⟩
  simp only [ofMinimal, himg]
  exact minimalize_eq_self_of_antichain hanti

/-! ## 2. Covers and Minimal Covers -/

lemma isCover_iff_mem_covers {H : Clutter α} {B : Finset α} :
    B ∈ H.covers ↔ H.IsCover B := by
  simp only [covers, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  exact fun h => h.1

lemma isMinCover_iff_mem_minCovers {H : Clutter α} {B : Finset α} :
    B ∈ H.minCovers ↔ H.IsMinCover B := by
  simp only [minCovers, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  exact fun h => h.1.1

lemma isMinCover_iff {H : Clutter α} {B : Finset α} :
    H.IsMinCover B ↔ H.IsCover B ∧ ∀ B', H.IsCover B' → B' ⊆ B → B' = B := by
  constructor
  · rintro ⟨hB, hmin⟩
    exact ⟨hB, fun B' hB' hsub => hmin B' (Finset.mem_powerset.mpr hB'.1) hB' hsub⟩
  · rintro ⟨hB, hmin⟩
    exact ⟨hB, fun B' _ hB' hsub => hmin B' hB' hsub⟩

lemma exists_isMinCover_subset {H : Clutter α} {B : Finset α} (hB : H.IsCover B) :
    ∃ B', H.IsMinCover B' ∧ B' ⊆ B := by
  induction hn : B.card using Nat.strong_induction_on generalizing B with
  | h k ih =>
    by_cases hmin : ∀ B', H.IsCover B' → B' ⊆ B → B' = B
    · exact ⟨B, isMinCover_iff.mpr ⟨hB, hmin⟩, Finset.Subset.refl B⟩
    · push Not at hmin
      rcases hmin with ⟨B', hB', hsub, hne⟩
      have hcard : B'.card < k := hn ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
      rcases ih B'.card hcard hB' rfl with ⟨B'', hB'', hsub'⟩
      exact ⟨B'', hB'', Finset.Subset.trans hsub' hsub⟩

lemma isCover_ground_of_not_mem_empty {H : Clutter α} (h : ∅ ∉ H.edges) :
    H.IsCover H.ground := by
  refine ⟨Finset.Subset.refl _, fun e he => ?_⟩
  rw [Finset.inter_eq_right.mpr (H.subset_ground e he)]
  exact Finset.nonempty_iff_ne_empty.mpr (fun hemp => h (hemp ▸ he))

lemma not_isCover_of_empty_mem {H : Clutter α} (h : ∅ ∈ H.edges) (B : Finset α) :
    ¬ H.IsCover B := by
  intro hB
  have := hB.2 ∅ h
  simp at this

lemma isCover_mono {H : Clutter α} {B B' : Finset α}
    (hB : H.IsCover B) (hsub : B ⊆ B') (hground : B' ⊆ H.ground) :
    H.IsCover B' :=
  ⟨hground, fun e he => (hB.2 e he).mono (Finset.inter_subset_inter_right hsub)⟩

lemma isRCover_of_isCover {H : Clutter α} {B : Finset α} (hB : H.IsCover B) (r : ℕ) :
    H.IsRCover r (fun v => if v ∈ B then r else 0) := by
  intro e he
  rcases hB.2 e he with ⟨v, hv⟩
  rw [Finset.mem_inter] at hv
  calc r = (if v ∈ B then r else 0) := by simp [hv.1]
    _ ≤ ∑ u ∈ e, (if u ∈ B then r else 0) :=
        Finset.single_le_sum (f := fun u => if u ∈ B then r else 0) (fun _ _ => Nat.zero_le _) hv.2

lemma isRCover_const_of_not_mem_empty {H : Clutter α} (h : ∅ ∉ H.edges) (r : ℕ) :
    H.IsRCover r (fun _ => r) := by
  intro e he
  have hne : e.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun hemp => h (hemp ▸ he))
  have h1 : 1 ≤ e.card := Finset.one_le_card.mpr hne
  simp only [Finset.sum_const, smul_eq_mul]
  calc r = 1 * r := (one_mul r).symm
    _ ≤ e.card * r := Nat.mul_le_mul_right r h1

lemma isRCover_add {H : Clutter α} {r₁ r₂ : ℕ} {y₁ y₂ : α → ℕ}
    (h₁ : H.IsRCover r₁ y₁) (h₂ : H.IsRCover r₂ y₂) :
    H.IsRCover (r₁ + r₂) (fun v => y₁ v + y₂ v) := by
  intro e he
  rw [Finset.sum_add_distrib]
  exact Nat.add_le_add (h₁ e he) (h₂ e he)

lemma isRCover_one_iff_support_cover {H : Clutter α} {y : α → ℕ} :
    H.IsRCover 1 y → H.IsCover (H.ground.filter (fun v => 1 ≤ y v)) := by
  intro hy
  refine ⟨Finset.filter_subset _ _, fun e he => ?_⟩
  have hsum : 1 ≤ ∑ v ∈ e, y v := hy e he
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hzero : ∀ v ∈ e, y v = 0 := by
    intro v hv
    by_contra hne
    have hv1 : 1 ≤ y v := Nat.one_le_iff_ne_zero.mpr hne
    have : v ∈ H.ground.filter (fun v => 1 ≤ y v) ∩ e :=
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨H.subset_ground e he hv, hv1⟩, hv⟩
    rw [hemp] at this
    exact Finset.notMem_empty v this
  rw [Finset.sum_eq_zero hzero] at hsum
  omega

lemma not_isRCover_of_empty_mem {H : Clutter α} {r : ℕ} (hr : 1 ≤ r)
    (h : ∅ ∈ H.edges) (y : α → ℕ) : ¬ H.IsRCover r y := by
  intro hy
  have := hy ∅ h
  simp at this
  omega

/-! ## 3. `tauWeighted`, `tauRW`, `tau`, `tauR`, and `IsRIdeal` -/

lemma tauWeighted_le_of_isRCover {H : Clutter α} {r : ℕ} {w y : α → ℕ} (hy : H.IsRCover r y) :
    H.tauWeighted r w ≤ ((∑ v ∈ H.ground, w v * y v : ℕ) : ENat) :=
  iInf₂_le y hy

lemma tauWeighted_eq_top_of_empty_mem {H : Clutter α} {r : ℕ} (hr : 1 ≤ r)
    (h : ∅ ∈ H.edges) (w : α → ℕ) :
    H.tauWeighted r w = ⊤ := by
  unfold tauWeighted
  simp [not_isRCover_of_empty_mem hr h]

lemma tauWeighted_eq_zero_of_edges_empty {H : Clutter α} (h : H.edges = ∅) (r : ℕ) (w : α → ℕ) :
    H.tauWeighted r w = 0 := by
  apply le_antisymm _ zero_le
  have h0 : H.IsRCover r (fun _ => 0) := by intro e he; simp [h] at he
  calc H.tauWeighted r w ≤ ((∑ v ∈ H.ground, w v * 0 : ℕ) : ENat) := tauWeighted_le_of_isRCover h0
    _ = 0 := by simp

lemma exists_optimal_isRCover {H : Clutter α} {r : ℕ} (h : ∅ ∉ H.edges) (w : α → ℕ) :
    ∃ y : α → ℕ, H.IsRCover r y ∧
      H.tauWeighted r w = ((∑ v ∈ H.ground, w v * y v : ℕ) : ENat) := by
  classical
  let S : Set ℕ := { k | ∃ y : α → ℕ, H.IsRCover r y ∧ k = ∑ v ∈ H.ground, w v * y v }
  have hSne : S.Nonempty := ⟨∑ v ∈ H.ground, w v * r, fun _ => r, isRCover_const_of_not_mem_empty h r, rfl⟩
  let m := Nat.find hSne
  have hm : m ∈ S := Nat.find_spec hSne
  rcases hm with ⟨y, hy, hyeq⟩
  refine ⟨y, hy, le_antisymm (tauWeighted_le_of_isRCover hy) ?_⟩
  refine le_iInf₂ fun y' hy' => ?_
  rw [← hyeq]
  exact Nat.cast_le.mpr (Nat.find_min' hSne ⟨y', hy', rfl⟩)

lemma tauWeighted_eq_cast_tauRW {H : Clutter α} {r : ℕ} (h : ∅ ∉ H.edges) (w : α → ℕ) :
    H.tauWeighted r w = (H.tauRW r w : ENat) := by
  rcases exists_optimal_isRCover (r := r) h w with ⟨y, _, hy⟩
  rw [tauRW, hy, ENat.toNat_natCast]

lemma tauRW_le_of_isRCover {H : Clutter α} {r : ℕ} {w y : α → ℕ} (h : ∅ ∉ H.edges)
    (hy : H.IsRCover r y) :
    H.tauRW r w ≤ ∑ v ∈ H.ground, w v * y v := by
  have hle := tauWeighted_le_of_isRCover (w := w) hy
  rw [tauWeighted_eq_cast_tauRW h w] at hle
  exact Nat.cast_le.mp hle

lemma exists_optimal_isRCover_nat {H : Clutter α} {r : ℕ} (h : ∅ ∉ H.edges) (w : α → ℕ) :
    ∃ y : α → ℕ, H.IsRCover r y ∧ H.tauRW r w = ∑ v ∈ H.ground, w v * y v := by
  rcases exists_optimal_isRCover (r := r) h w with ⟨y, hy, heq⟩
  refine ⟨y, hy, ?_⟩
  rw [tauWeighted_eq_cast_tauRW h w] at heq
  exact Nat.cast_injective heq

lemma tauW_le_of_isCover {H : Clutter α} {w : α → ℕ} {B : Finset α} (hB : H.IsCover B) :
    H.tauW w ≤ ∑ v ∈ B, w v := by
  have hne : ∅ ∉ H.edges := fun hemp => not_isCover_of_empty_mem hemp B hB
  have hrc := isRCover_of_isCover hB 1
  have hle := tauRW_le_of_isRCover (w := w) hne hrc
  have hsum : (∑ v ∈ H.ground, w v * (if v ∈ B then 1 else 0)) = ∑ v ∈ B, w v := by
    calc ∑ v ∈ H.ground, w v * (if v ∈ B then 1 else 0)
        = ∑ v ∈ H.ground, if v ∈ B then w v else 0 := by
            refine Finset.sum_congr rfl fun v _ => ?_; split_ifs <;> simp
      _ = ∑ v ∈ H.ground.filter (· ∈ B), w v := by rw [Finset.sum_filter]
      _ = ∑ v ∈ B, w v := by
            congr 1; ext v; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hv => hB.1 hv
  rw [tauW]
  exact hsum ▸ hle

lemma exists_optimal_isMinCover {H : Clutter α} (h : ∅ ∉ H.edges) (w : α → ℕ) :
    ∃ B : Finset α, H.IsMinCover B ∧ H.tauW w = ∑ v ∈ B, w v := by
  rcases exists_optimal_isRCover_nat (r := 1) h w with ⟨y, hy, hyeq⟩
  have hcov : H.IsCover (H.ground.filter (fun v => 1 ≤ y v)) := isRCover_one_iff_support_cover hy
  rcases exists_isMinCover_subset hcov with ⟨B, hBmin, hBsub⟩
  refine ⟨B, hBmin, le_antisymm (tauW_le_of_isCover hBmin.1) ?_⟩
  rw [tauW, hyeq]
  calc ∑ v ∈ B, w v
      ≤ ∑ v ∈ H.ground.filter (fun v => 1 ≤ y v), w v :=
        Finset.sum_le_sum_of_subset_of_nonneg hBsub (fun _ _ _ => Nat.zero_le _)
    _ = ∑ v ∈ H.ground, if 1 ≤ y v then w v else 0 := by rw [Finset.sum_filter]
    _ ≤ ∑ v ∈ H.ground, w v * y v := by
        refine Finset.sum_le_sum fun v _ => ?_
        split_ifs with h1
        · exact Nat.le_mul_of_pos_right _ (by omega)
        · exact Nat.zero_le _

lemma tau_le_card_of_isCover {H : Clutter α} {B : Finset α} (hB : H.IsCover B) :
    H.tau ≤ B.card := by
  simpa [tau, tauR, tauW] using tauW_le_of_isCover (w := fun _ => 1) hB

lemma exists_optimal_minSizeCover {H : Clutter α} (h : ∅ ∉ H.edges) :
    ∃ B : Finset α, B ∈ H.minSizeCovers ∧ H.tau = B.card := by
  rcases exists_optimal_isMinCover h (fun _ => 1) with ⟨B, hB, hcard⟩
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hcard
  refine ⟨B, Finset.mem_filter.mpr ⟨isMinCover_iff_mem_minCovers.mpr hB, hcard.symm⟩, hcard⟩

lemma tauWeighted_le_mul_tauWeighted_one (H : Clutter α) (r : ℕ) (w : α → ℕ) :
    H.tauWeighted r w ≤ (r : ENat) * H.tauWeighted 1 w := by
  by_cases hemp : ∅ ∈ H.edges
  · by_cases hr0 : r = 0
    · subst hr0
      have h0 : H.IsRCover 0 (fun _ => 0) := fun _ _ => Nat.zero_le _
      calc H.tauWeighted 0 w ≤ ((∑ v ∈ H.ground, w v * 0 : ℕ) : ENat) := tauWeighted_le_of_isRCover h0
        _ = 0 := by simp
        _ ≤ _ := zero_le
    · rw [tauWeighted_eq_top_of_empty_mem (Nat.one_le_iff_ne_zero.mpr hr0) hemp,
          tauWeighted_eq_top_of_empty_mem le_rfl hemp]
      simp [hr0]
  · rcases exists_optimal_isMinCover hemp w with ⟨B, hB, hBeq⟩
    rw [tauWeighted_eq_cast_tauRW hemp w, tauWeighted_eq_cast_tauRW hemp w]
    change ((H.tauRW r w : ℕ) : ENat) ≤ (r : ENat) * ((H.tauW w : ℕ) : ENat)
    rw [← Nat.cast_mul, Nat.cast_le, hBeq]
    have hle := tauRW_le_of_isRCover (w := w) hemp (isRCover_of_isCover hB.1 r)
    have hsum : (∑ v ∈ H.ground, w v * (if v ∈ B then r else 0)) = r * ∑ v ∈ B, w v := by
      calc ∑ v ∈ H.ground, w v * (if v ∈ B then r else 0)
          = ∑ v ∈ H.ground, if v ∈ B then r * w v else 0 := by
              refine Finset.sum_congr rfl fun v _ => ?_; split_ifs <;> ring
        _ = ∑ v ∈ H.ground.filter (· ∈ B), r * w v := by rw [Finset.sum_filter]
        _ = ∑ v ∈ B, r * w v := by
              congr 1; ext v; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hv => hB.1.1 hv
        _ = r * ∑ v ∈ B, w v := by rw [Finset.mul_sum]
    exact hsum ▸ hle

lemma isRIdeal_of_empty_mem {H : Clutter α} {r : ℕ} (hr : 1 ≤ r) (h : ∅ ∈ H.edges) :
    H.IsRIdeal r := by
  intro w
  rw [tauWeighted_eq_top_of_empty_mem hr h, tauWeighted_eq_top_of_empty_mem le_rfl h]
  have hr0 : (r : ENat) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [hr0]

lemma isRIdeal_of_edges_empty {H : Clutter α} (h : H.edges = ∅) (r : ℕ) :
    H.IsRIdeal r := by
  intro w
  simp [tauWeighted_eq_zero_of_edges_empty h]

lemma not_isRIdeal_imp {H : Clutter α} {r : ℕ} (hr : 1 ≤ r) (h : ¬ H.IsRIdeal r) :
    H.edges.Nonempty ∧ ∅ ∉ H.edges := by
  refine ⟨?_, fun hemp => h (isRIdeal_of_empty_mem hr hemp)⟩
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  exact h (isRIdeal_of_edges_empty hemp r)

lemma isRIdeal_iff_nat {H : Clutter α} {r : ℕ} (hr : 1 ≤ r) :
    H.IsRIdeal r ↔
      ∀ (w y : α → ℕ), H.IsRCover r y →
        ∃ B : Finset α, H.IsMinCover B ∧ r * ∑ v ∈ B, w v ≤ ∑ v ∈ H.ground, w v * y v := by
  by_cases hemp : ∅ ∈ H.edges
  · constructor
    · intro _ w y hy; exact absurd hy (not_isRCover_of_empty_mem hr hemp y)
    · intro _; exact isRIdeal_of_empty_mem hr hemp
  · constructor
    · intro hid w y hy
      rcases exists_optimal_isMinCover hemp w with ⟨B, hB, hBeq⟩
      refine ⟨B, hB, ?_⟩
      have heq := hid w
      rw [tauWeighted_eq_cast_tauRW hemp w, tauWeighted_eq_cast_tauRW hemp w] at heq
      change ((H.tauRW r w : ℕ) : ENat) = (r : ENat) * ((H.tauW w : ℕ) : ENat) at heq
      rw [← Nat.cast_mul] at heq
      have hnat : H.tauRW r w = r * H.tauW w := Nat.cast_injective heq
      rw [← hBeq, ← hnat]
      exact tauRW_le_of_isRCover hemp hy
    · intro hall w
      apply le_antisymm (tauWeighted_le_mul_tauWeighted_one H r w)
      rw [tauWeighted_eq_cast_tauRW hemp w, tauWeighted_eq_cast_tauRW hemp w]
      rcases exists_optimal_isRCover_nat (r := r) hemp w with ⟨y, hy, hyeq⟩
      rcases hall w y hy with ⟨B, hB, hle⟩
      change (r : ENat) * ((H.tauW w : ℕ) : ENat) ≤ ((H.tauRW r w : ℕ) : ENat)
      rw [← Nat.cast_mul, Nat.cast_le, hyeq]
      exact le_trans (Nat.mul_le_mul_left r (tauW_le_of_isCover hB.1)) hle

lemma isRIdeal_iff_tauRW {H : Clutter α} {r : ℕ} (h : ∅ ∉ H.edges) :
    H.IsRIdeal r ↔ ∀ w : α → ℕ, H.tauRW r w = r * H.tauW w := by
  constructor
  · intro hid w
    have heq := hid w
    rw [tauWeighted_eq_cast_tauRW h w, tauWeighted_eq_cast_tauRW h w] at heq
    change ((H.tauRW r w : ℕ) : ENat) = (r : ENat) * ((H.tauW w : ℕ) : ENat) at heq
    rw [← Nat.cast_mul] at heq
    exact Nat.cast_injective heq
  · intro hnat w
    rw [tauWeighted_eq_cast_tauRW h w, tauWeighted_eq_cast_tauRW h w]
    change ((H.tauRW r w : ℕ) : ENat) = (r : ENat) * ((H.tauW w : ℕ) : ENat)
    rw [← Nat.cast_mul, hnat w]

lemma isMinorMinimalNonRIdeal_nonempty {H : Clutter α} {r : ℕ} (hr : 1 ≤ r)
    (hmm : H.IsMinorMinimalNonRIdeal r) :
    H.edges.Nonempty ∧ ∅ ∉ H.edges :=
  not_isRIdeal_imp hr hmm.1

/-! ## 4. Minors (`delete`, `contract`, `minor`) and Cover Lifts -/

private lemma finset_sdiff_sdiff (A B C : Finset α) : (A \ B) \ C = A \ (B ∪ C) := by
  ext x; simp [and_assoc, not_or]

private lemma finset_sdiff_comm (A B C : Finset α) : (A \ B) \ C = (A \ C) \ B := by
  ext x; simp only [Finset.mem_sdiff]; tauto

@[simp] lemma delete_empty (H : Clutter α) : H.delete ∅ = H := by
  cases H
  simp [delete]

@[simp] lemma contract_empty (H : Clutter α) : H.contract ∅ = H := by
  cases H with
  | mk V E hsub hanti =>
    simp only [contract, Finset.sdiff_empty]
    have himg : E.image (fun e => e) = E := Finset.image_id
    simp only [himg]
    congr 1
    exact minimalize_eq_self_of_antichain hanti

@[simp] lemma minor_empty (H : Clutter α) : H.minor ∅ ∅ = H := by
  simp [minor]

lemma delete_delete (H : Clutter α) (D₁ D₂ : Finset α) :
    (H.delete D₁).delete D₂ = H.delete (D₁ ∪ D₂) := by
  cases H with
  | mk V E hsub hanti =>
    simp only [delete, Finset.filter_filter]
    congr 1
    · exact finset_sdiff_sdiff V D₁ D₂
    · ext e
      simp only [Finset.mem_filter, Finset.disjoint_union_right]

lemma contract_contract (H : Clutter α) (C₁ C₂ : Finset α) :
    (H.contract C₁).contract C₂ = H.contract (C₁ ∪ C₂) := by
  cases H with
  | mk V E hsub hanti =>
    simp only [contract]
    congr 1
    · exact finset_sdiff_sdiff V C₁ C₂
    · ext e
      simp only [mem_minimalize, Finset.mem_image]
      constructor
      · rintro ⟨⟨f, hf, rfl⟩, hmin⟩
        rcases hf with ⟨⟨g, hg, rfl⟩, _⟩
        refine ⟨⟨g, hg, (finset_sdiff_sdiff g C₁ C₂).symm⟩, ?_⟩
        rintro e' ⟨g', hg', rfl⟩ hsub'
        rcases exists_mem_minimalize_subset (Finset.mem_image_of_mem (fun s => s \ C₁) hg') with
          ⟨f', hf', hf'sub⟩
        have hsub2 : f' \ C₂ ⊆ (g \ C₁) \ C₂ := by
          calc f' \ C₂ ⊆ (g' \ C₁) \ C₂ := Finset.sdiff_subset_sdiff hf'sub (Finset.Subset.refl _)
            _ = g' \ (C₁ ∪ C₂) := finset_sdiff_sdiff g' C₁ C₂
            _ ⊆ (g \ C₁) \ C₂ := hsub'
        have heq := hmin (f' \ C₂) ⟨f', by simpa [mem_minimalize] using hf', rfl⟩ hsub2
        apply Finset.Subset.antisymm hsub'
        rw [← heq, ← finset_sdiff_sdiff g' C₁ C₂]
        exact Finset.sdiff_subset_sdiff hf'sub (Finset.Subset.refl _)
      · rintro ⟨⟨g, hg, rfl⟩, hmin⟩
        rcases exists_mem_minimalize_subset (Finset.mem_image_of_mem (fun s => s \ C₁) hg) with
          ⟨f, hf, hfsub⟩
        rcases mem_minimalize.mp hf with ⟨hfimg, _⟩
        rcases Finset.mem_image.mp hfimg with ⟨g₀, hg₀, rfl⟩
        have hsub2 : g₀ \ (C₁ ∪ C₂) ⊆ g \ (C₁ ∪ C₂) := by
          rw [← finset_sdiff_sdiff g₀ C₁ C₂, ← finset_sdiff_sdiff g C₁ C₂]
          exact Finset.sdiff_subset_sdiff hfsub (Finset.Subset.refl _)
        have heq : g₀ \ (C₁ ∪ C₂) = g \ (C₁ ∪ C₂) := hmin _ ⟨g₀, hg₀, rfl⟩ hsub2
        refine ⟨⟨g₀ \ C₁, by simpa [mem_minimalize] using hf, by rw [finset_sdiff_sdiff, heq]⟩, ?_⟩
        rintro e' ⟨f', hf', rfl⟩ hsub'
        rcases hf' with ⟨⟨g', hg', rfl⟩, _⟩
        rw [finset_sdiff_sdiff] at hsub' ⊢
        exact hmin _ ⟨g', hg', rfl⟩ hsub'

lemma delete_contract_comm (H : Clutter α) {D C : Finset α} (hDC : Disjoint D C) :
    (H.delete D).contract C = (H.contract C).delete D := by
  cases H with
  | mk V E hsub hanti =>
    simp only [delete, contract]
    congr 1
    · exact finset_sdiff_comm V D C
    · ext e
      simp only [mem_minimalize, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨f, ⟨hfE, hfD⟩, rfl⟩, hmin⟩
        have heD : Disjoint (f \ C) D := Disjoint.mono_left Finset.sdiff_subset hfD
        refine ⟨⟨⟨f, hfE, rfl⟩, ?_⟩, heD⟩
        rintro e' ⟨g, hgE, rfl⟩ hsub'
        have hgD : Disjoint g D := by
          rw [Finset.disjoint_left] at heD ⊢
          intro x hxg hxD
          have hxC : x ∉ C := Finset.disjoint_left.mp hDC hxD
          exact heD (hsub' (Finset.mem_sdiff.mpr ⟨hxg, hxC⟩)) hxD
        exact hmin (g \ C) ⟨g, ⟨hgE, hgD⟩, rfl⟩ hsub'
      · rintro ⟨⟨⟨f, hfE, rfl⟩, hmin⟩, hfCD⟩
        have hfD : Disjoint f D := by
          rw [Finset.disjoint_left] at hfCD ⊢
          intro x hxf hxD
          have hxC : x ∉ C := Finset.disjoint_left.mp hDC hxD
          exact hfCD (Finset.mem_sdiff.mpr ⟨hxf, hxC⟩) hxD
        refine ⟨⟨f, ⟨hfE, hfD⟩, rfl⟩, ?_⟩
        rintro e' ⟨g, ⟨hgE, _⟩, rfl⟩ hsub'
        exact hmin (g \ C) ⟨g, hgE, rfl⟩ hsub'

lemma minor_minor (H : Clutter α) {D₁ C₁ D₂ C₂ : Finset α}
    (hsubD₂ : D₂ ⊆ H.ground \ (D₁ ∪ C₁)) :
    (H.minor D₁ C₁).minor D₂ C₂ = H.minor (D₁ ∪ D₂) (C₁ ∪ C₂) := by
  have hD₂C₁ : Disjoint D₂ C₁ :=
    Finset.disjoint_left.mpr fun x hx₂ hxC₁ =>
      (Finset.mem_sdiff.mp (hsubD₂ hx₂)).2 (Finset.mem_union_right _ hxC₁)
  unfold minor
  rw [← delete_contract_comm (H.delete D₁) hD₂C₁, delete_delete, contract_contract]

lemma minor_ground (H : Clutter α) (D C : Finset α) :
    (H.minor D C).ground = H.ground \ (D ∪ C) :=
  finset_sdiff_sdiff H.ground D C

lemma isCover_delete_iff {H : Clutter α} {D B : Finset α} (hD : D ⊆ H.ground)
    (hB : B ⊆ H.ground \ D) :
    (H.delete D).IsCover B ↔ H.IsCover (B ∪ D) := by
  constructor
  · intro hcov
    refine ⟨Finset.union_subset (Finset.Subset.trans hB Finset.sdiff_subset) hD, fun e he => ?_⟩
    by_cases hdisj : Disjoint e D
    · rcases hcov.2 e (Finset.mem_filter.mpr ⟨he, hdisj⟩) with ⟨v, hv⟩
      rw [Finset.mem_inter] at hv
      exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_union_left D hv.1, hv.2⟩⟩
    · rw [Finset.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨v, hve, hvD⟩
      exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_union_right B hvD, hve⟩⟩
  · intro hcov
    refine ⟨hB, fun e he => ?_⟩
    rcases Finset.mem_filter.mp he with ⟨heE, heD⟩
    rcases hcov.2 e heE with ⟨v, hv⟩
    rw [Finset.mem_inter, Finset.mem_union] at hv
    rcases hv.1 with hvB | hvD
    · exact ⟨v, Finset.mem_inter.mpr ⟨hvB, hv.2⟩⟩
    · exact absurd hvD (Finset.disjoint_left.mp heD hv.2)

lemma isCover_contract_iff {H : Clutter α} {C B : Finset α} (hB : B ⊆ H.ground \ C) :
    (H.contract C).IsCover B ↔ H.IsCover B := by
  have hBC : Disjoint B C :=
    Finset.disjoint_left.mpr fun v hvB hvC => (Finset.mem_sdiff.mp (hB hvB)).2 hvC
  constructor
  · intro hcov
    refine ⟨Finset.Subset.trans hB Finset.sdiff_subset, fun e he => ?_⟩
    rcases exists_mem_minimalize_subset (Finset.mem_image_of_mem (fun s => s \ C) he) with
      ⟨f, hf, hfsub⟩
    rcases hcov.2 f hf with ⟨v, hv⟩
    rw [Finset.mem_inter] at hv
    exact ⟨v, Finset.mem_inter.mpr ⟨hv.1, (Finset.mem_sdiff.mp (hfsub hv.2)).1⟩⟩
  · intro hcov
    refine ⟨hB, fun f hf => ?_⟩
    rcases mem_minimalize.mp hf with ⟨hfimg, _⟩
    rcases Finset.mem_image.mp hfimg with ⟨e, he, rfl⟩
    rcases hcov.2 e he with ⟨v, hv⟩
    rw [Finset.mem_inter] at hv
    have hvC : v ∉ C := Finset.disjoint_left.mp hBC hv.1
    exact ⟨v, Finset.mem_inter.mpr ⟨hv.1, Finset.mem_sdiff.mpr ⟨hv.2, hvC⟩⟩⟩

lemma isCover_minor_iff {H : Clutter α} {D C B : Finset α} (hD : D ⊆ H.ground)
    (hB : B ⊆ H.ground \ (D ∪ C)) :
    (H.minor D C).IsCover B ↔ H.IsCover (B ∪ D) := by
  have hB' : B ⊆ (H.delete D).ground \ C := by
    rw [delete, finset_sdiff_sdiff]; exact hB
  have hBD : B ⊆ H.ground \ D :=
    Finset.Subset.trans hB (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_left)
  rw [minor, isCover_contract_iff hB', isCover_delete_iff hD hBD]

lemma isRCover_delete_lift {H : Clutter α} {D : Finset α} {r : ℕ} {y : α → ℕ}
    (hy : (H.delete D).IsRCover r y) :
    H.IsRCover r (fun v => if v ∈ D then r else y v) := by
  intro e he
  by_cases hdisj : Disjoint e D
  · have hsum : (∑ v ∈ e, if v ∈ D then r else y v) = ∑ v ∈ e, y v :=
      Finset.sum_congr rfl fun v hv => ite_eq_right (Finset.disjoint_left.mp hdisj hv)
    rw [hsum]
    exact hy e (Finset.mem_filter.mpr ⟨he, hdisj⟩)
  · rw [Finset.not_disjoint_iff] at hdisj
    rcases hdisj with ⟨v, hve, hvD⟩
    calc r = (if v ∈ D then r else y v) := by simp [hvD]
      _ ≤ ∑ u ∈ e, (if u ∈ D then r else y u) :=
          Finset.single_le_sum (f := fun u => if u ∈ D then r else y u) (fun _ _ => Nat.zero_le _) hve

lemma isRCover_contract_lift {H : Clutter α} {C : Finset α} {r : ℕ} {y : α → ℕ}
    (hy : (H.contract C).IsRCover r y) :
    H.IsRCover r (fun v => if v ∈ C then 0 else y v) := by
  intro e he
  rcases exists_mem_minimalize_subset (Finset.mem_image_of_mem (fun s => s \ C) he) with
    ⟨f, hf, hfsub⟩
  have hle := hy f hf
  have hsube : f ⊆ e := Finset.Subset.trans hfsub Finset.sdiff_subset
  have hsum : (∑ v ∈ f, if v ∈ C then 0 else y v) = ∑ v ∈ f, y v :=
    Finset.sum_congr rfl fun v hv => ite_eq_right (Finset.mem_sdiff.mp (hfsub hv)).2
  calc r ≤ ∑ v ∈ f, y v := hle
    _ = ∑ v ∈ f, (if v ∈ C then 0 else y v) := hsum.symm
    _ ≤ ∑ v ∈ e, (if v ∈ C then 0 else y v) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsube (fun _ _ _ => Nat.zero_le _)

lemma isRIdeal_delete {H : Clutter α} {r : ℕ} (hr : 1 ≤ r) (hid : H.IsRIdeal r)
    {D : Finset α} (hD : D ⊆ H.ground) : (H.delete D).IsRIdeal r := by
  rw [isRIdeal_iff_nat hr] at hid ⊢
  intro w y hy
  let w' : α → ℕ := fun v => if v ∈ D then 0 else w v
  let y' : α → ℕ := fun v => if v ∈ D then r else y v
  rcases hid w' y' (isRCover_delete_lift hy) with ⟨B, hBmin, hle⟩
  have hBD : (H.delete D).IsCover (B \ D) := by
    rw [isCover_delete_iff hD (Finset.sdiff_subset_sdiff hBmin.1.1 (Finset.Subset.refl _))]
    exact isCover_mono hBmin.1 (by intro x hx; by_cases hxD : x ∈ D <;> simp [hx, hxD])
      (Finset.union_subset (Finset.Subset.trans Finset.sdiff_subset hBmin.1.1) hD)
  rcases exists_isMinCover_subset hBD with ⟨B', hB'min, hB'sub⟩
  refine ⟨B', hB'min, ?_⟩
  have hsumB : ∑ v ∈ B', w v ≤ ∑ v ∈ B, w' v := by
    calc ∑ v ∈ B', w v
        ≤ ∑ v ∈ B \ D, w v := Finset.sum_le_sum_of_subset_of_nonneg hB'sub (fun _ _ _ => Nat.zero_le _)
      _ = ∑ v ∈ B \ D, w' v := Finset.sum_congr rfl fun v hv => by simp [w', (Finset.mem_sdiff.mp hv).2]
      _ ≤ ∑ v ∈ B, w' v := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.zero_le _)
  have hsumG : ∑ v ∈ H.ground, w' v * y' v = ∑ v ∈ (H.delete D).ground, w v * y v := by
    simp only [delete, w', y']
    rw [← Finset.sum_sdiff hD]
    have hD0 : ∑ v ∈ D, (if v ∈ D then 0 else w v) * (if v ∈ D then r else y v) = 0 :=
      Finset.sum_eq_zero fun v hv => by simp [hv]
    rw [hD0, add_zero]
    exact Finset.sum_congr rfl fun v hv => by simp [(Finset.mem_sdiff.mp hv).2]
  calc r * ∑ v ∈ B', w v ≤ r * ∑ v ∈ B, w' v := Nat.mul_le_mul_left r hsumB
    _ ≤ ∑ v ∈ H.ground, w' v * y' v := hle
    _ = ∑ v ∈ (H.delete D).ground, w v * y v := hsumG

lemma isRIdeal_contract {H : Clutter α} {r : ℕ} (hr : 1 ≤ r) (hid : H.IsRIdeal r)
    {C : Finset α} (hC : C ⊆ H.ground) : (H.contract C).IsRIdeal r := by
  rw [isRIdeal_iff_nat hr] at hid ⊢
  intro w y hy
  let M : ℕ := ∑ v ∈ (H.contract C).ground, w v * y v + 1
  let w' : α → ℕ := fun v => if v ∈ C then M else w v
  let y' : α → ℕ := fun v => if v ∈ C then 0 else y v
  rcases hid w' y' (isRCover_contract_lift hy) with ⟨B, hBmin, hle⟩
  have hsumG : ∑ v ∈ H.ground, w' v * y' v = ∑ v ∈ (H.contract C).ground, w v * y v := by
    simp only [contract, w', y']
    rw [← Finset.sum_sdiff hC]
    have hC0 : ∑ v ∈ C, (if v ∈ C then M else w v) * (if v ∈ C then 0 else y v) = 0 :=
      Finset.sum_eq_zero fun v hv => by simp [hv]
    rw [hC0, add_zero]
    exact Finset.sum_congr rfl fun v hv => by simp [(Finset.mem_sdiff.mp hv).2]
  rw [hsumG] at hle
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro v hvB hvC
    have hMv : M ≤ ∑ u ∈ B, w' u := by
      calc M = w' v := by simp [w', hvC]
        _ ≤ ∑ u ∈ B, w' u := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hvB
    have hrM : M ≤ r * ∑ u ∈ B, w' u := le_trans hMv (Nat.le_mul_of_pos_left _ (by omega))
    omega
  have hBsub : B ⊆ H.ground \ C := Finset.subset_sdiff.mpr ⟨hBmin.1.1, hBC⟩
  have hBcov : (H.contract C).IsCover B := (isCover_contract_iff hBsub).mpr hBmin.1
  rcases exists_isMinCover_subset hBcov with ⟨B', hB'min, hB'sub⟩
  refine ⟨B', hB'min, ?_⟩
  have hsumB : ∑ v ∈ B', w v ≤ ∑ v ∈ B, w' v := by
    calc ∑ v ∈ B', w v
        ≤ ∑ v ∈ B, w v := Finset.sum_le_sum_of_subset_of_nonneg hB'sub (fun _ _ _ => Nat.zero_le _)
      _ = ∑ v ∈ B, w' v := Finset.sum_congr rfl fun v hv => by
            simp [w', Finset.disjoint_left.mp hBC hv]
  exact le_trans (Nat.mul_le_mul_left r hsumB) hle

lemma isRIdeal_minor {H : Clutter α} {r : ℕ} (hr : 1 ≤ r) (hid : H.IsRIdeal r)
    {D C : Finset α} (hD : D ⊆ H.ground) (hC : C ⊆ H.ground) (hDC : Disjoint D C) :
    (H.minor D C).IsRIdeal r := by
  have hC' : C ⊆ (H.delete D).ground := Finset.subset_sdiff.mpr ⟨hC, hDC.symm⟩
  exact isRIdeal_contract hr (isRIdeal_delete hr hid hD) hC'

lemma isRIdeal_mono {H : Clutter α} {r k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r) (hid : H.IsRIdeal r) :
    H.IsRIdeal k := by
  rw [isRIdeal_iff_nat hk]
  intro w y hy
  by_cases hemp : ∅ ∈ H.edges
  · exact absurd hy (not_isRCover_of_empty_mem hk hemp y)
  · rcases exists_optimal_isMinCover hemp w with ⟨Bstar, hBstar, hBeq⟩
    have hy' : H.IsRCover r (fun v => y v + if v ∈ Bstar then r - k else 0) := by
      have h1 := isRCover_add hy (isRCover_of_isCover hBstar.1 (r - k))
      rwa [Nat.add_sub_cancel' hkr] at h1
    rcases (isRIdeal_iff_nat (le_trans hk hkr)).mp hid w _ hy' with ⟨B, hBmin, hle⟩
    refine ⟨Bstar, hBstar, ?_⟩
    have hBstar_le : ∑ v ∈ Bstar, w v ≤ ∑ v ∈ B, w v := by
      rw [← hBeq]; exact tauW_le_of_isCover hBmin.1
    have hsum : ∑ v ∈ H.ground, w v * (y v + if v ∈ Bstar then r - k else 0) =
        (∑ v ∈ H.ground, w v * y v) + (r - k) * ∑ v ∈ Bstar, w v := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      calc ∑ v ∈ H.ground, w v * (if v ∈ Bstar then r - k else 0)
          = ∑ v ∈ H.ground, if v ∈ Bstar then (r - k) * w v else 0 :=
              Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
        _ = ∑ v ∈ H.ground.filter (· ∈ Bstar), (r - k) * w v := by rw [Finset.sum_filter]
        _ = ∑ v ∈ Bstar, (r - k) * w v := by
              congr 1; ext v; simp only [Finset.mem_filter, and_iff_right_iff_imp]
              exact fun hv => hBstar.1.1 hv
        _ = (r - k) * ∑ v ∈ Bstar, w v := by rw [Finset.mul_sum]
    rw [hsum] at hle
    have hmul : r * ∑ v ∈ Bstar, w v = k * ∑ v ∈ Bstar, w v + (r - k) * ∑ v ∈ Bstar, w v := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' hkr]
    have hle2 : r * ∑ v ∈ Bstar, w v ≤ (∑ v ∈ H.ground, w v * y v) + (r - k) * ∑ v ∈ Bstar, w v :=
      le_trans (Nat.mul_le_mul_left r hBstar_le) hle
    omega

/-! ## 5. Clutter Isomorphism Transport -/

lemma IsIso.refl (H : Clutter α) : IsIso H H := by
  refine ⟨id, Set.bijOn_id _, ?_⟩
  simp

lemma IsIso.symm_of_nonempty {H₁ : Clutter α} {H₂ : Clutter β}
    (hne : Nonempty α) (h : IsIso H₁ H₂) : IsIso H₂ H₁ := by
  classical
  rcases h with ⟨f, hbij, hedges⟩
  let g := Function.invFunOn f (H₁.ground : Set α)
  have hinv := hbij.invOn_invFunOn
  have hmaps_g : Set.MapsTo g (H₂.ground : Set β) (H₁.ground : Set α) := fun b hb =>
    Function.invFunOn_mem (hbij.surjOn hb)
  have hbij_g : Set.BijOn g (H₂.ground : Set β) (H₁.ground : Set α) :=
    hinv.symm.bijOn hmaps_g hbij.mapsTo
  refine ⟨g, hbij_g, ?_⟩
  rw [hedges, Finset.image_image]
  symm
  convert Finset.image_id (s := H₁.edges) using 1
  refine Finset.image_congr fun e he => ?_
  ext x
  simp only [Function.comp_apply, Finset.mem_image, id_eq]
  constructor
  · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
    have hinv1 : g (f a) = a := hinv.1 (H₁.subset_ground e he ha)
    rwa [hinv1]
  · intro hx
    exact ⟨f x, ⟨x, hx, rfl⟩, hinv.1 (H₁.subset_ground e he hx)⟩

lemma IsIso.symm {H₁ : Clutter α} {H₂ : Clutter β} [Nonempty α] (h : IsIso H₁ H₂) :
    IsIso H₂ H₁ :=
  h.symm_of_nonempty ‹Nonempty α›

lemma IsIso.trans {H₁ : Clutter α} {H₂ : Clutter β} {H₃ : Clutter γ}
    (h₁₂ : IsIso H₁ H₂) (h₂₃ : IsIso H₂ H₃) : IsIso H₁ H₃ := by
  rcases h₁₂ with ⟨f, hbf, hef⟩
  rcases h₂₃ with ⟨g, hbg, heg⟩
  refine ⟨g ∘ f, hbg.comp hbf, ?_⟩
  rw [heg, hef, Finset.image_image]
  refine Finset.image_congr fun e _ => ?_
  simp [Finset.image_image]

lemma IsIso.ground_card {H₁ : Clutter α} {H₂ : Clutter β} (h : IsIso H₁ H₂) :
    H₁.ground.card = H₂.ground.card := by
  rcases h with ⟨f, hbij, _⟩
  exact Finset.card_bij (fun a _ => f a) (fun a ha => hbij.mapsTo ha)
    (fun a₁ ha₁ a₂ ha₂ heq => hbij.injOn ha₁ ha₂ heq)
    (fun b hb => by rcases hbij.surjOn hb with ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩)

lemma IsIso.edges_card {H₁ : Clutter α} {H₂ : Clutter β} (h : IsIso H₁ H₂) :
    H₁.edges.card = H₂.edges.card := by
  rcases h with ⟨f, hbij, hedges⟩
  rw [hedges, Finset.card_image_of_injOn]
  intro e₁ he₁ e₂ he₂ heq
  change e₁.image f = e₂.image f at heq
  ext x
  constructor
  · intro hx
    have hfx : f x ∈ e₂.image f := by rw [← heq]; exact Finset.mem_image_of_mem f hx
    rcases Finset.mem_image.mp hfx with ⟨y, hy, hfy⟩
    have hxy := hbij.injOn (H₁.subset_ground e₁ he₁ hx) (H₁.subset_ground e₂ he₂ hy) hfy.symm
    exact hxy ▸ hy
  · intro hx
    have hfx : f x ∈ e₁.image f := by rw [heq]; exact Finset.mem_image_of_mem f hx
    rcases Finset.mem_image.mp hfx with ⟨y, hy, hfy⟩
    have hxy := hbij.injOn (H₁.subset_ground e₂ he₂ hx) (H₁.subset_ground e₁ he₁ hy) hfy.symm
    exact hxy ▸ hy

lemma IsIso.minEdgeSize_eq {H₁ : Clutter α} {H₂ : Clutter β} (h : IsIso H₁ H₂) :
    H₁.minEdgeSize = H₂.minEdgeSize := by
  rcases h with ⟨f, hbij, hedges⟩
  have hcard : ∀ e ∈ H₁.edges, (e.image f).card = e.card := fun e he =>
    Finset.card_image_of_injOn (hbij.injOn.mono (H₁.subset_ground e he))
  unfold minEdgeSize
  by_cases hne : H₁.edges.Nonempty
  · have hne₂ : H₂.edges.Nonempty := by rw [hedges]; exact hne.image _
    simp only [hne, hne₂, ↓reduceDIte]
    congr 1
    ext k
    simp only [hedges, Finset.mem_image]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨e.image f, ⟨e, he, rfl⟩, hcard e he⟩
    · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
      exact ⟨e, he, (hcard e he).symm⟩
  · have hne₂ : ¬ H₂.edges.Nonempty := by rw [hedges]; simp [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [hne, hne₂, ↓reduceDIte]

lemma IsIso.tauWeighted_eq {H₁ : Clutter α} {H₂ : Clutter β} (f : α → β)
    (hbij : Set.BijOn f (H₁.ground : Set α) (H₂.ground : Set β))
    (hedges : H₂.edges = H₁.edges.image (fun e => e.image f))
    (r : ℕ) (w₂ : β → ℕ) :
    H₂.tauWeighted r w₂ = H₁.tauWeighted r (w₂ ∘ f) := by
  classical
  by_cases hne : H₁.ground.Nonempty
  · rcases hne with ⟨a₀, _⟩
    have : Nonempty α := ⟨a₀⟩
    let g := Function.invFunOn f (H₁.ground : Set α)
    have hinv := hbij.invOn_invFunOn
    have hmaps_g : Set.MapsTo g (H₂.ground : Set β) (H₁.ground : Set α) := fun b hb =>
      Function.invFunOn_mem (hbij.surjOn hb)
    have hbij_g : Set.BijOn g (H₂.ground : Set β) (H₁.ground : Set α) :=
      hinv.symm.bijOn hmaps_g hbij.mapsTo
    apply le_antisymm
    · refine le_iInf₂ fun y₁ hy₁ => ?_
      let y₂ : β → ℕ := fun b => y₁ (g b)
      have hy₂ : H₂.IsRCover r y₂ := by
        intro e₂ he₂
        rw [hedges] at he₂
        rcases Finset.mem_image.mp he₂ with ⟨e₁, he₁, rfl⟩
        have hsum : ∑ b ∈ e₁.image f, y₂ b = ∑ a ∈ e₁, y₁ a := by
          rw [Finset.sum_image (fun a₁ ha₁ a₂ ha₂ heq =>
            hbij.injOn (H₁.subset_ground e₁ he₁ ha₁) (H₁.subset_ground e₁ he₁ ha₂) heq)]
          refine Finset.sum_congr rfl fun a ha => ?_
          dsimp only [y₂, g]
          rw [hinv.1 (H₁.subset_ground e₁ he₁ ha)]
        rw [hsum]
        exact hy₁ e₁ he₁
      have hcost : ∑ b ∈ H₂.ground, w₂ b * y₂ b = ∑ a ∈ H₁.ground, (w₂ ∘ f) a * y₁ a := by
        refine Finset.sum_bij (fun b _ => g b) (fun b hb => hbij_g.mapsTo hb)
          (fun b₁ hb₁ b₂ hb₂ heq => hbij_g.injOn hb₁ hb₂ heq)
          (fun a ha => ⟨f a, hbij.mapsTo ha, hinv.1 ha⟩) ?_
        intro b hb
        dsimp only [y₂, g, Function.comp_apply]
        rw [hinv.2 hb]
      calc H₂.tauWeighted r w₂ ≤ ((∑ b ∈ H₂.ground, w₂ b * y₂ b : ℕ) : ENat) :=
            tauWeighted_le_of_isRCover hy₂
        _ = ((∑ a ∈ H₁.ground, (w₂ ∘ f) a * y₁ a : ℕ) : ENat) := by rw [hcost]
    · refine le_iInf₂ fun y₂ hy₂ => ?_
      let y₁ : α → ℕ := fun a => y₂ (f a)
      have hy₁ : H₁.IsRCover r y₁ := by
        intro e₁ he₁
        have he₂ : e₁.image f ∈ H₂.edges := by rw [hedges]; exact Finset.mem_image_of_mem _ he₁
        have hsum : ∑ a ∈ e₁, y₁ a = ∑ b ∈ e₁.image f, y₂ b := by
          rw [Finset.sum_image (fun a₁ ha₁ a₂ ha₂ heq =>
            hbij.injOn (H₁.subset_ground e₁ he₁ ha₁) (H₁.subset_ground e₁ he₁ ha₂) heq)]
        rw [hsum]
        exact hy₂ _ he₂
      have hcost : ∑ a ∈ H₁.ground, (w₂ ∘ f) a * y₁ a = ∑ b ∈ H₂.ground, w₂ b * y₂ b := by
        refine Finset.sum_bij (fun a _ => f a) (fun a ha => hbij.mapsTo ha)
          (fun a₁ ha₁ a₂ ha₂ heq => hbij.injOn ha₁ ha₂ heq)
          (fun b hb => by rcases hbij.surjOn hb with ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩) ?_
        intro a _
        rfl
      calc H₁.tauWeighted r (w₂ ∘ f) ≤ ((∑ a ∈ H₁.ground, (w₂ ∘ f) a * y₁ a : ℕ) : ENat) :=
            tauWeighted_le_of_isRCover hy₁
        _ = ((∑ b ∈ H₂.ground, w₂ b * y₂ b : ℕ) : ENat) := by rw [hcost]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hne₂ : H₂.ground = ∅ := by
      ext b; simp only [Finset.notMem_empty, iff_false]
      intro hb; rcases hbij.surjOn hb with ⟨a, ha, _⟩; simp [hne] at ha
    by_cases he : H₁.edges = ∅
    · have he₂ : H₂.edges = ∅ := by rw [hedges, he]; simp
      rw [tauWeighted_eq_zero_of_edges_empty he₂, tauWeighted_eq_zero_of_edges_empty he]
    · have hemp₁ : ∅ ∈ H₁.edges := by
        rcases Finset.nonempty_iff_ne_empty.mpr he with ⟨e, hemem⟩
        have hsub : e ⊆ ∅ := hne ▸ H₁.subset_ground e hemem
        rwa [Finset.subset_empty.mp hsub] at hemem
      have hemp₂ : ∅ ∈ H₂.edges := by
        rw [hedges]; exact Finset.mem_image.mpr ⟨∅, hemp₁, by simp⟩
      by_cases hr0 : r = 0
      · subst hr0
        have h0₁ : H₁.IsRCover 0 (fun _ => 0) := fun _ _ => Nat.zero_le _
        have h0₂ : H₂.IsRCover 0 (fun _ => 0) := fun _ _ => Nat.zero_le _
        have z1 : H₁.tauWeighted 0 (w₂ ∘ f) = 0 :=
          le_antisymm (by simpa [hne] using tauWeighted_le_of_isRCover (w := w₂ ∘ f) h0₁) zero_le
        have z2 : H₂.tauWeighted 0 w₂ = 0 :=
          le_antisymm (by simpa [hne₂] using tauWeighted_le_of_isRCover (w := w₂) h0₂) zero_le
        rw [z1, z2]
      · rw [tauWeighted_eq_top_of_empty_mem (Nat.one_le_iff_ne_zero.mpr hr0) hemp₂,
            tauWeighted_eq_top_of_empty_mem (Nat.one_le_iff_ne_zero.mpr hr0) hemp₁]

lemma IsIso.isRIdeal_imp {H₁ : Clutter α} {H₂ : Clutter β} (h : IsIso H₁ H₂) (r : ℕ)
    (hid : H₁.IsRIdeal r) : H₂.IsRIdeal r := by
  rcases h with ⟨f, hbij, hedges⟩
  intro w₂
  rw [IsIso.tauWeighted_eq f hbij hedges r w₂, IsIso.tauWeighted_eq f hbij hedges 1 w₂]
  exact hid (w₂ ∘ f)

lemma IsIso.isRIdeal_iff {H₁ : Clutter α} {H₂ : Clutter β} (h : IsIso H₁ H₂) {r : ℕ} (hr : 1 ≤ r) :
    H₁.IsRIdeal r ↔ H₂.IsRIdeal r := by
  constructor
  · exact h.isRIdeal_imp r
  · intro hid₂
    by_cases hne : H₁.ground.Nonempty
    · rcases hne with ⟨a₀, _⟩
      exact (h.symm_of_nonempty ⟨a₀⟩).isRIdeal_imp r hid₂
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      by_cases he : H₁.edges = ∅
      · exact isRIdeal_of_edges_empty he r
      · rcases Finset.nonempty_iff_ne_empty.mpr he with ⟨e, hemem⟩
        have hsub : e ⊆ ∅ := hne ▸ H₁.subset_ground e hemem
        exact isRIdeal_of_empty_mem hr (Finset.subset_empty.mp hsub ▸ hemem)

lemma IsIso.isIdeal_iff {H₁ : Clutter α} {H₂ : Clutter β} (h : IsIso H₁ H₂) :
    H₁.IsIdeal ↔ H₂.IsIdeal :=
  forall₂_congr fun _ hr => h.isRIdeal_iff hr

lemma IsIso.tauR_eq {H₁ : Clutter α} {H₂ : Clutter β} (h : IsIso H₁ H₂) (r : ℕ) :
    H₁.tauR r = H₂.tauR r := by
  rcases h with ⟨f, hbij, hedges⟩
  simp only [tauR, tauRW]
  have heq := IsIso.tauWeighted_eq f hbij hedges r (fun _ => 1)
  simpa [Function.comp_def] using congrArg ENat.toNat heq.symm

lemma IsIso.tau_eq {H₁ : Clutter α} {H₂ : Clutter β} (h : IsIso H₁ H₂) :
    H₁.tau = H₂.tau :=
  h.tauR_eq 1

lemma IsIso.minor_iso {H₁ : Clutter α} {H₂ : Clutter β} (f : α → β)
    (hbij : Set.BijOn f (H₁.ground : Set α) (H₂.ground : Set β))
    (hedges : H₂.edges = H₁.edges.image (fun e => e.image f))
    {D C : Finset α} (hD : D ⊆ H₁.ground) (hC : C ⊆ H₁.ground) :
    IsIso (H₁.minor D C) (H₂.minor (D.image f) (C.image f)) := by
  refine ⟨f, ?_, ?_⟩
  · have hgr : (H₂.minor (D.image f) (C.image f)).ground =
        ((H₁.minor D C).ground).image f := by
      rw [minor_ground, minor_ground]
      ext b
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hb, hnot⟩
        rcases hbij.surjOn hb with ⟨a, ha, rfl⟩
        refine ⟨a, ⟨ha, ?_⟩, rfl⟩
        rintro (haD | haC)
        · exact hnot (Or.inl ⟨a, haD, rfl⟩)
        · exact hnot (Or.inr ⟨a, haC, rfl⟩)
      · rintro ⟨a, ⟨ha, hnot⟩, rfl⟩
        refine ⟨hbij.mapsTo ha, ?_⟩
        rintro (⟨a', ha'D, hfa⟩ | ⟨a', ha'C, hfa⟩)
        · have heq := hbij.injOn (hD ha'D) ha hfa
          exact hnot (Or.inl (heq ▸ ha'D))
        · have heq := hbij.injOn (hC ha'C) ha hfa
          exact hnot (Or.inr (heq ▸ ha'C))
    rw [hgr]
    exact ⟨fun a ha => Finset.mem_image_of_mem f ha,
      hbij.injOn.mono (by rw [minor_ground]; exact Finset.sdiff_subset),
      fun b hb => by rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩⟩
  · have hraw : ((H₂.delete (D.image f)).edges.image (fun e => e \ C.image f)) =
        ((H₁.delete D).edges.image (fun e => e \ C)).image (fun e => e.image f) := by
      ext s
      simp only [delete, hedges, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨_, ⟨⟨e, he, rfl⟩, hdisj⟩, rfl⟩
        have hdisj₁ : Disjoint e D := by
          rw [Finset.disjoint_left] at hdisj ⊢
          intro a hae haD
          exact hdisj (Finset.mem_image_of_mem f hae) (Finset.mem_image_of_mem f haD)
        refine ⟨e \ C, ⟨e, ⟨he, hdisj₁⟩, rfl⟩, ?_⟩
        ext b
        simp only [Finset.mem_image, Finset.mem_sdiff]
        constructor
        · rintro ⟨a, ⟨hae, haC⟩, rfl⟩
          refine ⟨⟨a, hae, rfl⟩, ?_⟩
          rintro ⟨a', ha'C, hfa⟩
          exact haC (hbij.injOn (hC ha'C) (H₁.subset_ground e he hae) hfa ▸ ha'C)
        · rintro ⟨⟨a, hae, rfl⟩, hnot⟩
          exact ⟨a, ⟨hae, fun haC => hnot ⟨a, haC, rfl⟩⟩, rfl⟩
      · rintro ⟨_, ⟨e, ⟨he, hdisj₁⟩, rfl⟩, rfl⟩
        have hdisj₂ : Disjoint (e.image f) (D.image f) := by
          rw [Finset.disjoint_left]
          intro b hb1 hb2
          rcases Finset.mem_image.mp hb1 with ⟨a, hae, rfl⟩
          rcases Finset.mem_image.mp hb2 with ⟨a', ha'D, hfa⟩
          exact Finset.disjoint_left.mp hdisj₁ hae (hbij.injOn (hD ha'D) (H₁.subset_ground e he hae) hfa ▸ ha'D)
        refine ⟨e.image f, ⟨⟨e, he, rfl⟩, hdisj₂⟩, ?_⟩
        ext b
        simp only [Finset.mem_image, Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨a, hae, rfl⟩, hnot⟩
          exact ⟨a, ⟨hae, fun haC => hnot ⟨a, haC, rfl⟩⟩, rfl⟩
        · rintro ⟨a, ⟨hae, haC⟩, rfl⟩
          refine ⟨⟨a, hae, rfl⟩, ?_⟩
          rintro ⟨a', ha'C, hfa⟩
          exact haC (hbij.injOn (hC ha'C) (H₁.subset_ground e he hae) hfa ▸ ha'C)
    simp only [minor, contract, hraw]
    ext s
    simp only [mem_minimalize, Finset.mem_image]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hmin⟩
      refine ⟨t, ⟨ht, ?_⟩, rfl⟩
      intro t' ht' hsub
      have hsub_img : t'.image f ⊆ t.image f := Finset.image_subset_image hsub
      have heq_img := hmin (t'.image f) ⟨t', ht', rfl⟩ hsub_img
      rcases ht with ⟨e, he, rfl⟩
      rcases ht' with ⟨e', he', rfl⟩
      have hsubG : e \ C ⊆ H₁.ground := Finset.Subset.trans Finset.sdiff_subset (H₁.subset_ground e (Finset.mem_filter.mp he).1)
      have hsubG' : e' \ C ⊆ H₁.ground := Finset.Subset.trans Finset.sdiff_subset (H₁.subset_ground e' (Finset.mem_filter.mp he').1)
      ext a
      constructor
      · intro ha; exact hsub ha
      · intro ha
        have hfa : f a ∈ (e' \ C).image f := by rw [heq_img]; exact Finset.mem_image_of_mem f ha
        rcases Finset.mem_image.mp hfa with ⟨a', ha', hfa'⟩
        exact hbij.injOn (hsubG' ha') (hsubG ha) hfa' ▸ ha'
    · rintro ⟨t, ⟨ht, hmin⟩, rfl⟩
      refine ⟨⟨t, ht, rfl⟩, ?_⟩
      rintro _ ⟨t', ht', rfl⟩ hsub_img
      rcases ht with ⟨e, he, rfl⟩
      rcases ht' with ⟨e', he', rfl⟩
      have hsubG : e \ C ⊆ H₁.ground := Finset.Subset.trans Finset.sdiff_subset (H₁.subset_ground e (Finset.mem_filter.mp he).1)
      have hsubG' : e' \ C ⊆ H₁.ground := Finset.Subset.trans Finset.sdiff_subset (H₁.subset_ground e' (Finset.mem_filter.mp he').1)
      have hsub : e' \ C ⊆ e \ C := by
        intro a ha
        have hfa : f a ∈ (e \ C).image f := hsub_img (Finset.mem_image_of_mem f ha)
        rcases Finset.mem_image.mp hfa with ⟨a', ha', hfa'⟩
        exact hbij.injOn (hsubG ha') (hsubG' ha) hfa' ▸ ha'
      rw [hmin (e' \ C) ⟨e', he', rfl⟩ hsub]

lemma IsIso.hasMinor_imp [Nonempty α] {H₁ : Clutter α} {H₂ : Clutter β} {K : Clutter γ}
    (h : IsIso H₁ H₂) (hm : H₁.HasMinor K) : H₂.HasMinor K := by
  rcases h with ⟨f, hbij, hedges⟩
  rcases hm with ⟨D, C, hD, hC, hDC, hiso⟩
  refine ⟨D.image f, C.image f,
    Finset.image_subset_iff.mpr fun a ha => hbij.mapsTo (hD ha),
    Finset.image_subset_iff.mpr fun a ha => hbij.mapsTo (hC ha), ?_,
    (IsIso.minor_iso f hbij hedges hD hC).symm.trans hiso⟩
  rw [Finset.disjoint_left]
  intro b hb1 hb2
  rcases Finset.mem_image.mp hb1 with ⟨a, haD, rfl⟩
  rcases Finset.mem_image.mp hb2 with ⟨a', ha'C, hfa⟩
  exact Finset.disjoint_left.mp hDC haD (hbij.injOn (hC ha'C) (hD haD) hfa ▸ ha'C)

lemma IsIso.hasMinor_iff [Nonempty α] [Nonempty β] {H₁ : Clutter α} {H₂ : Clutter β} {K : Clutter γ}
    (h : IsIso H₁ H₂) : H₁.HasMinor K ↔ H₂.HasMinor K :=
  ⟨h.hasMinor_imp, h.symm.hasMinor_imp⟩

lemma IsIso.isMinorMinimalNonRIdeal_imp {H₁ : Clutter α} {H₂ : Clutter β}
    (h : IsIso H₁ H₂) {r : ℕ} (hr : 1 ≤ r) (hmm : H₁.IsMinorMinimalNonRIdeal r) :
    H₂.IsMinorMinimalNonRIdeal r := by
  rcases not_isRIdeal_imp hr hmm.1 with ⟨⟨e₀, he₀⟩, hnemp⟩
  have he₀ne : e₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun hemp => hnemp (hemp ▸ he₀))
  rcases he₀ne with ⟨a₀, ha₀⟩
  have : Nonempty α := ⟨a₀⟩
  refine ⟨fun hid => hmm.1 ((h.isRIdeal_iff hr).mpr hid), ?_⟩
  rcases h.symm with ⟨g, hbij, hedges⟩
  intro D C hD hC hDC hne
  have hD' : D.image g ⊆ H₁.ground := Finset.image_subset_iff.mpr fun b hb => hbij.mapsTo (hD hb)
  have hC' : C.image g ⊆ H₁.ground := Finset.image_subset_iff.mpr fun b hb => hbij.mapsTo (hC hb)
  have hDC' : Disjoint (D.image g) (C.image g) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    rcases Finset.mem_image.mp ha1 with ⟨b, hbD, rfl⟩
    rcases Finset.mem_image.mp ha2 with ⟨b', hb'C, hgb⟩
    exact Finset.disjoint_left.mp hDC hbD (hbij.injOn (hC hb'C) (hD hbD) hgb ▸ hb'C)
  have hne' : (D.image g ∪ C.image g).Nonempty := by
    rcases hne with ⟨b, hb⟩
    rcases Finset.mem_union.mp hb with hbD | hbC
    · exact ⟨g b, Finset.mem_union_left _ (Finset.mem_image_of_mem g hbD)⟩
    · exact ⟨g b, Finset.mem_union_right _ (Finset.mem_image_of_mem g hbC)⟩
  exact ((IsIso.minor_iso g hbij hedges hD hC).isRIdeal_iff hr).mpr (hmm.2 _ _ hD' hC' hDC' hne')

lemma IsIso.isMinorMinimalNonRIdeal_iff [Nonempty α] [Nonempty β] {H₁ : Clutter α} {H₂ : Clutter β}
    (h : IsIso H₁ H₂) {r : ℕ} (hr : 1 ≤ r) :
    H₁.IsMinorMinimalNonRIdeal r ↔ H₂.IsMinorMinimalNonRIdeal r :=
  ⟨h.isMinorMinimalNonRIdeal_imp hr, h.symm.isMinorMinimalNonRIdeal_imp hr⟩

lemma IsIso.hasLehmanCore_imp {A : Clutter α} {B : Clutter β}
    (hAB : IsIso A B) (hleh : A.HasLehmanCore) : B.HasLehmanCore := by
  rcases hAB with ⟨f, hbij, hedges⟩
  have hAB' : IsIso A B := ⟨f, hbij, hedges⟩
  have hcard : A.ground.card = B.ground.card := hAB'.ground_card
  have hmin : A.minEdgeSize = B.minEdgeSize := hAB'.minEdgeSize_eq
  have htau : A.tau = B.tau := hAB'.tau_eq
  have hme : B.minEdges = A.minEdges.image (fun e => e.image f) := by
    ext s
    simp only [minEdges, hedges, hmin, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨e, he, rfl⟩, hsc⟩
      refine ⟨e, ⟨he, ?_⟩, rfl⟩
      rwa [Finset.card_image_of_injOn (hbij.injOn.mono (A.subset_ground e he))] at hsc
    · rintro ⟨e, ⟨he, hec⟩, rfl⟩
      exact ⟨⟨e, he, rfl⟩, by rw [Finset.card_image_of_injOn (hbij.injOn.mono (A.subset_ground e he))]; exact hec⟩
  have hcov_iff : ∀ C ⊆ A.ground, A.IsCover C ↔ B.IsCover (C.image f) := by
    intro C hCG
    constructor
    · intro hC
      refine ⟨Finset.image_subset_iff.mpr fun a ha => hbij.mapsTo (hCG ha), fun e₂ he₂ => ?_⟩
      rw [hedges] at he₂
      rcases Finset.mem_image.mp he₂ with ⟨e₁, he₁, rfl⟩
      rcases hC.2 e₁ he₁ with ⟨a, ha⟩
      rw [Finset.mem_inter] at ha
      exact ⟨f a, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem f ha.1, Finset.mem_image_of_mem f ha.2⟩⟩
    · intro hC
      refine ⟨hCG, fun e₁ he₁ => ?_⟩
      rcases hC.2 (e₁.image f) (by rw [hedges]; exact Finset.mem_image_of_mem _ he₁) with ⟨b, hb⟩
      rw [Finset.mem_inter] at hb
      rcases Finset.mem_image.mp hb.1 with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp hb.2 with ⟨a₂, ha₂, hfa⟩
      have heq := hbij.injOn (A.subset_ground e₁ he₁ ha₂) (hCG ha₁) hfa
      exact ⟨a₁, Finset.mem_inter.mpr ⟨ha₁, heq ▸ ha₂⟩⟩
  have hmc : B.minSizeCovers = A.minSizeCovers.image (fun C => C.image f) := by
    ext s
    simp only [minSizeCovers, Finset.mem_filter, isMinCover_iff_mem_minCovers, isMinCover_iff,
      Finset.mem_image, htau]
    constructor
    · rintro ⟨⟨hsC, hsmin⟩, hsc⟩
      let C := A.ground.filter (fun a => f a ∈ s)
      have hCG : C ⊆ A.ground := Finset.filter_subset _ _
      have hCimg : C.image f = s := by
        ext b
        simp only [C, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨a, ⟨_, hfa⟩, rfl⟩; exact hfa
        · intro hb
          rcases hbij.surjOn (hsC.1 hb) with ⟨a, ha, rfl⟩
          exact ⟨a, ⟨ha, hb⟩, rfl⟩
      have hCcov : A.IsCover C := (hcov_iff C hCG).mpr (hCimg ▸ hsC)
      have hCmin : ∀ C', A.IsCover C' → C' ⊆ C → C' = C := by
        intro C' hC' hsub
        have hsub_img : C'.image f ⊆ s := hCimg ▸ Finset.image_subset_image hsub
        have heq_img := hsmin (C'.image f) ((hcov_iff C' hC'.1).mp hC') hsub_img
        ext a
        constructor
        · intro ha; exact hsub ha
        · intro ha
          have hfa : f a ∈ C'.image f := heq_img.symm ▸ (hCimg ▸ Finset.mem_image_of_mem f ha)
          rcases Finset.mem_image.mp hfa with ⟨a', ha', hfa'⟩
          exact hbij.injOn (hC'.1 ha') (hCG ha) hfa' ▸ ha'
      refine ⟨C, ⟨⟨hCcov, hCmin⟩, ?_⟩, hCimg⟩
      rw [← Finset.card_image_of_injOn (hbij.injOn.mono hCG), hCimg, hsc]
    · rintro ⟨C, ⟨⟨hCcov, hCmin⟩, hCc⟩, rfl⟩
      refine ⟨⟨(hcov_iff C hCcov.1).mp hCcov, ?_⟩, ?_⟩
      · intro s' hs' hsub'
        let C' := A.ground.filter (fun a => f a ∈ s')
        have hC'G : C' ⊆ A.ground := Finset.filter_subset _ _
        have hC'img : C'.image f = s' := by
          ext b
          simp only [C', Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨a, ⟨_, hfa⟩, rfl⟩; exact hfa
          · intro hb
            rcases hbij.surjOn (hs'.1 hb) with ⟨a, ha, rfl⟩
            exact ⟨a, ⟨ha, hb⟩, rfl⟩
        have hC'sub : C' ⊆ C := by
          intro a ha
          have hfa : f a ∈ C.image f := hsub' (Finset.mem_filter.mp ha).2
          rcases Finset.mem_image.mp hfa with ⟨a', ha', hfa'⟩
          exact hbij.injOn (hCcov.1 ha') (hC'G ha) hfa' ▸ ha'
        have hC'eq := hCmin C' ((hcov_iff C' hC'G).mpr (hC'img ▸ hs')) hC'sub
        rw [← hC'img, hC'eq]
      · rw [Finset.card_image_of_injOn (hbij.injOn.mono hCcov.1), hCc]
  rcases hleh with ⟨hne, hr₀, hs₀, hlt, hme_c, hmc_c, Afn, Bfn, hAmem, hAinj, hBmem, hBinj, hinter⟩
  have himg_inj : ∀ S : Finset (Finset α), (∀ s ∈ S, s ⊆ A.ground) →
      Set.InjOn (fun s => s.image f) (S : Set (Finset α)) := by
    intro S hSG s₁ hs₁ s₂ hs₂ heq
    change s₁.image f = s₂.image f at heq
    ext a
    constructor
    · intro ha
      have hfa : f a ∈ s₂.image f := by rw [← heq]; exact Finset.mem_image_of_mem f ha
      rcases Finset.mem_image.mp hfa with ⟨a', ha', hfa'⟩
      exact hbij.injOn (hSG s₂ hs₂ ha') (hSG s₁ hs₁ ha) hfa' ▸ ha'
    · intro ha
      have hfa : f a ∈ s₁.image f := by rw [heq]; exact Finset.mem_image_of_mem f ha
      rcases Finset.mem_image.mp hfa with ⟨a', ha', hfa'⟩
      exact hbij.injOn (hSG s₁ hs₁ ha') (hSG s₂ hs₂ ha) hfa' ▸ ha'
  refine ⟨by rw [hedges]; exact hne.image _, hmin ▸ hr₀, htau ▸ hs₀, hcard ▸ hmin ▸ htau ▸ hlt, ?_, ?_,
    fun i => (Afn (Fin.cast hcard.symm i)).image f,
    fun j => (Bfn (Fin.cast hcard.symm j)).image f, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hme, Finset.card_image_of_injOn (himg_inj A.minEdges fun s hs => A.subset_ground s (Finset.mem_filter.mp hs).1), ← hcard]
    exact hme_c
  · rw [hmc, Finset.card_image_of_injOn (himg_inj A.minSizeCovers fun s hs => (isMinCover_iff_mem_minCovers.mp (Finset.mem_filter.mp hs).1).1.1), ← hcard]
    exact hmc_c
  · intro i; rw [hme]; exact Finset.mem_image_of_mem _ (hAmem _)
  · intro i₁ i₂ heq
    have h1 := himg_inj A.minEdges (fun s hs => A.subset_ground s (Finset.mem_filter.mp hs).1)
      (hAmem _) (hAmem _) heq
    exact Fin.ext (by simpa using congrArg Fin.val (hAinj h1))
  · intro j; rw [hmc]; exact Finset.mem_image_of_mem _ (hBmem _)
  · intro j₁ j₂ heq
    have h1 := himg_inj A.minSizeCovers (fun s hs => (isMinCover_iff_mem_minCovers.mp (Finset.mem_filter.mp hs).1).1.1)
      (hBmem _) (hBmem _) heq
    exact Fin.ext (by simpa using congrArg Fin.val (hBinj h1))
  · intro i j
    have hAG : Afn (Fin.cast hcard.symm i) ⊆ A.ground :=
      A.subset_ground _ (Finset.mem_filter.mp (hAmem _)).1
    have hBG : Bfn (Fin.cast hcard.symm j) ⊆ A.ground :=
      (isMinCover_iff_mem_minCovers.mp (Finset.mem_filter.mp (hBmem _)).1).1.1
    have hinter_img : (Afn (Fin.cast hcard.symm i)).image f ∩ (Bfn (Fin.cast hcard.symm j)).image f =
        (Afn (Fin.cast hcard.symm i) ∩ Bfn (Fin.cast hcard.symm j)).image f := by
      ext b
      simp only [Finset.mem_inter, Finset.mem_image]
      constructor
      · rintro ⟨⟨a₁, ha₁, rfl⟩, ⟨a₂, ha₂, hfa⟩⟩
        have heq := hbij.injOn (hBG ha₂) (hAG ha₁) hfa
        exact ⟨a₁, ⟨ha₁, heq ▸ ha₂⟩, rfl⟩
      · rintro ⟨a, ⟨ha₁, ha₂⟩, rfl⟩
        exact ⟨⟨a, ha₁, rfl⟩, ⟨a, ha₂, rfl⟩⟩
    rw [hinter_img, Finset.card_image_of_injOn (hbij.injOn.mono (Finset.Subset.trans Finset.inter_subset_left hAG))]
    have hcast : (Fin.cast hcard.symm i = Fin.cast hcard.symm j) ↔ (i = j) :=
      ⟨fun h => Fin.ext (by simpa using congrArg Fin.val h), fun h => by rw [h]⟩
    rw [hinter]
    simp only [hcast, hmin, htau, hcard]

lemma IsIso.hasLehmanCore_iff [Nonempty α] [Nonempty β] {H₁ : Clutter α} {H₂ : Clutter β}
    (h : IsIso H₁ H₂) : H₁.HasLehmanCore ↔ H₂.HasLehmanCore :=
  ⟨h.hasLehmanCore_imp, h.symm.hasLehmanCore_imp⟩

/-! ## 6. `minEdgeSize` and `minEdges` -/

lemma minEdgeSize_le {H : Clutter α} {e : Finset α} (he : e ∈ H.edges) :
    H.minEdgeSize ≤ e.card := by
  have hne : H.edges.Nonempty := ⟨e, he⟩
  unfold minEdgeSize
  simp only [hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem Finset.card he)

lemma exists_mem_minEdges {H : Clutter α} (hne : H.edges.Nonempty) :
    ∃ e ∈ H.minEdges, e.card = H.minEdgeSize := by
  have hm : H.minEdgeSize ∈ H.edges.image Finset.card := by
    unfold minEdgeSize
    simp only [hne, ↓reduceDIte]
    exact Finset.min'_mem _ _
  rcases Finset.mem_image.mp hm with ⟨e, he, hec⟩
  exact ⟨e, Finset.mem_filter.mpr ⟨he, hec⟩, hec⟩

lemma minEdgeSize_pos_imp_not_empty_mem {H : Clutter α} (h : 1 ≤ H.minEdgeSize) :
    ∅ ∉ H.edges := by
  intro hemp
  have := minEdgeSize_le hemp
  simp at this
  omega

lemma isRCover_ones_of_minEdgeSize {H : Clutter α} {r : ℕ} (h : r ≤ H.minEdgeSize) :
    H.IsRCover r (fun _ => 1) := by
  intro e he
  simp only [Finset.sum_const, smul_eq_mul, mul_one]
  exact le_trans h (minEdgeSize_le he)

end Clutter

end DingClutter
