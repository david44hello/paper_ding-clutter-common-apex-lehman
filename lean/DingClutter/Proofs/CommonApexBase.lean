/-
Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import DingClutter.Defs.Core
public import DingClutter.Defs.Constructions
public import DingClutter.Proofs.ClutterBasics
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 (Part 1): Universal Common-Apex Structure & Contraction-Deletion Ceiling

Unconditional proofs (hypothesis-parametrized on Section 2 `Lemma 2.2`, `Lemma 2.3(1)`,
and `Lemma 2.4`) of:
- Theorem 4.1 (`theorem_4_1_common_apex_structure`),
- Lemma 4.2 (`lemma_4_2_contraction_deletion_ceiling`),
plus reusable common-apex helpers (`commonApex_exists_witness`, `commonApex_exact_inter_U1_le_one`,
`commonApex_tau_link_ge_two`) imported by `CommonApexExclusion.lean`.
-/

@[expose] public section

open scoped BigOperators

namespace DingClutter

namespace Proofs

variable {α : Type*} [DecidableEq α]

/-! ### Exact Section 2 Hypothesis Types (Matching `Paper/Statements.lean`) -/

abbrev Lemma22Poly (α : Type*) [DecidableEq α] : Prop :=
  ∀ (H : Clutter α), H.edges.Nonempty → ∅ ∉ H.edges → ∀ r : ℕ, 1 ≤ r →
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
    (H.IsIdeal ↔ H.coveringPolyhedron = H.intCoveringPolyhedron)

abbrev Lemma23Jk : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ r : ℕ, 2 ≤ r → ¬ (Jk k).IsRIdeal r

abbrev Lemma24BasicMM (α : Type*) [DecidableEq α] : Prop :=
  ∀ (r : ℕ), 3 ≤ r → ∀ (N : Clutter α),
    N.IsMinorMinimalNonRIdeal r → N.minEdgeSize = r →
    ∀ (z : α → ℝ), z ∈ N.blocker.coveringPolyhedron →
    (∃ y : α → ℕ, N.IsRCover r y ∧ (∑ v ∈ N.ground, z v * (y v : ℝ)) < (r : ℝ)) →
    ∀ (yStar : α → ℕ), N.IsRCover r yStar →
    (∀ y : α → ℕ, N.IsRCover r y →
      (∑ v ∈ N.ground, z v * (yStar v : ℝ)) ≤ (∑ v ∈ N.ground, z v * (y v : ℝ))) →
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
      ∃ F ∈ N.edges, (F \ T).card ≤ r - 2)

/-! ### Elementary `tau` Helpers -/

lemma tau_le_card_of_isCover {H : Clutter α} {B : Finset α} (hB : H.IsCover B) :
    H.tau ≤ B.card := by
  let y : α → ℕ := fun v => if v ∈ B then 1 else 0
  have hy : H.IsRCover 1 y := by
    intro e he
    rcases hB.2 e he with ⟨x, hx⟩
    rw [Finset.mem_inter] at hx
    have h1 : y x = 1 := ite_eq_left_iff.mpr (fun h => False.elim (h hx.1))
    calc 1 = y x := h1.symm
      _ ≤ ∑ v ∈ e, y v := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx.2
  have hsum : ∑ v ∈ H.ground, 1 * y v = B.card := by
    simp only [one_mul, y, Finset.sum_boole, Nat.cast_id]
    congr 1
    ext v
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hv => hB.1 hv
  have hle : H.tauWeighted 1 (fun _ => 1) ≤ (B.card : ENat) := by
    calc H.tauWeighted 1 (fun _ => 1)
        ≤ ((∑ v ∈ H.ground, 1 * y v : ℕ) : ENat) := iInf₂_le y hy
      _ = (B.card : ENat) := by rw [hsum]
  unfold Clutter.tau Clutter.tauR Clutter.tauRW
  exact ENat.toNat_le_of_le_natCast hle

lemma exists_isCover_card_eq_tau {H : Clutter α} (hnempty : ∅ ∉ H.edges) :
    ∃ B : Finset α, H.IsCover B ∧ B.card = H.tau := by
  classical
  have hone : H.IsRCover 1 (fun _ => 1) := by
    intro e he
    have hne : e.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => hnempty (h ▸ he))
    simpa using Finset.one_le_card.mpr hne
  have hmem : ∃ y : α → ℕ, H.IsRCover 1 y ∧
      ((∑ v ∈ H.ground, 1 * y v : ℕ) : ENat) = H.tauWeighted 1 (fun _ => 1) := by
    let S : Set ℕ := { m | ∃ y : α → ℕ, H.IsRCover 1 y ∧ ∑ v ∈ H.ground, 1 * y v = m }
    have hSne : S.Nonempty := ⟨∑ v ∈ H.ground, 1 * 1, fun _ => 1, hone, rfl⟩
    let m₀ := Nat.find hSne
    have hm₀ : m₀ ∈ S := Nat.find_spec hSne
    rcases hm₀ with ⟨y₀, hy₀, hsum₀⟩
    refine ⟨y₀, hy₀, ?_⟩
    apply le_antisymm
    · rw [hsum₀]
      refine le_iInf fun y => le_iInf fun hy => ?_
      have hle : m₀ ≤ ∑ v ∈ H.ground, 1 * y v := Nat.find_min' hSne ⟨y, hy, rfl⟩
      exact_mod_cast hle
    · exact iInf₂_le y₀ hy₀
  rcases hmem with ⟨y₀, hy₀, hEq⟩
  let B : Finset α := H.ground.filter (fun v => 1 ≤ y₀ v)
  have hBcov : H.IsCover B := by
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro e he
    have hge := hy₀ e he
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hzero : ∀ v ∈ e, y₀ v = 0 := by
      intro v hve
      by_contra hne0
      have hv1 : 1 ≤ y₀ v := Nat.pos_of_ne_zero hne0
      have hvB : v ∈ B := Finset.mem_filter.mpr ⟨H.subset_ground e he hve, hv1⟩
      have : v ∈ B ∩ e := Finset.mem_inter.mpr ⟨hvB, hve⟩
      rw [h] at this
      exact Finset.notMem_empty v this
    have : ∑ v ∈ e, y₀ v = 0 := Finset.sum_eq_zero hzero
    omega
  have hBcard_le : B.card ≤ ∑ v ∈ H.ground, 1 * y₀ v := by
    calc B.card = ∑ _v ∈ B, 1 := by simp
      _ ≤ ∑ v ∈ B, 1 * y₀ v := by
          refine Finset.sum_le_sum fun v hv => ?_
          simpa using (Finset.mem_filter.mp hv).2
      _ ≤ ∑ v ∈ H.ground, 1 * y₀ v :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have htau_eq : H.tau = ∑ v ∈ H.ground, 1 * y₀ v := by
    unfold Clutter.tau Clutter.tauR Clutter.tauRW
    rw [← hEq, ENat.toNat_natCast]
  have hge := tau_le_card_of_isCover hBcov
  exact ⟨B, hBcov, by omega⟩

lemma one_le_tau_of_edges_nonempty {H : Clutter α}
    (hne : H.edges.Nonempty) (hnempty : ∅ ∉ H.edges) : 1 ≤ H.tau := by
  rcases exists_isCover_card_eq_tau hnempty with ⟨B, hB, hcard⟩
  rcases hne with ⟨e, he⟩
  rcases hB.2 e he with ⟨x, hx⟩
  have : 1 ≤ B.card := Finset.one_le_card.mpr ⟨x, (Finset.mem_inter.mp hx).1⟩
  omega

lemma le_tau_of_forall_cover {H : Clutter α} (hnempty : ∅ ∉ H.edges) {k : ℕ}
    (h : ∀ B : Finset α, H.IsCover B → k ≤ B.card) : k ≤ H.tau := by
  rcases exists_isCover_card_eq_tau hnempty with ⟨B, hB, hcard⟩
  rw [← hcard]
  exact h B hB

/-! ### Common-Apex Basic Lemmas -/

lemma linkClutter_mem_contract {N : Clutter α} {r : ℕ} (hr : 2 ≤ r)
    (hmin : N.minEdgeSize = r) {d₀ : α} {f : Finset α}
    (hf : f ∈ (N.linkClutter d₀).edges) :
    f ∈ (N.contract {d₀}).edges ∧ f.card = r - 1 ∧ insert d₀ f ∈ N.minEdges ∧ d₀ ∉ f := by
  rcases Finset.mem_image.mp hf with ⟨h, hh, rfl⟩
  rcases Finset.mem_filter.mp hh with ⟨hhmin, hd₀h⟩
  rcases Finset.mem_filter.mp hhmin with ⟨hhE, hhcard⟩
  rw [hmin] at hhcard
  have hd₀_nmem : d₀ ∉ h.erase d₀ := Finset.notMem_erase d₀ h
  have hcard : (h.erase d₀).card = r - 1 := by
    rw [Finset.card_erase_of_mem hd₀h, hhcard]
  have hins : insert d₀ (h.erase d₀) = h := Finset.insert_erase hd₀h
  have hsdiff : h \ {d₀} = h.erase d₀ := by ext x; simp [and_comm]
  have hmin_ins : insert d₀ (h.erase d₀) ∈ N.minEdges := by rw [hins]; exact hhmin
  refine ⟨?_, hcard, hmin_ins, hd₀_nmem⟩
  rw [Clutter.contract, Clutter.mem_minimalize]
  refine ⟨Finset.mem_image.mpr ⟨h, hhE, hsdiff⟩, ?_⟩
  rintro e' he' hsub
  rcases Finset.mem_image.mp he' with ⟨g, hgE, rfl⟩
  have hgr : r ≤ g.card := hmin ▸ Clutter.minEdgeSize_le_card hgE
  have hg_sub : g ⊆ h := by
    intro x hxg
    by_cases hxd : x = d₀
    · exact hxd ▸ hd₀h
    · have hx1 : x ∈ g \ {d₀} := Finset.mem_sdiff.mpr ⟨hxg, by simp [hxd]⟩
      exact Finset.mem_of_mem_erase (hsub hx1)
  have hgh : g = h := N.antichain g hgE h hhE hg_sub
  rw [hgh, hsdiff]

/-- Every edge of `N / {d₀}` has size at least `r - 1`. -/
lemma contract_singleton_edge_card_ge {N : Clutter α} {r : ℕ}
    (hmin : N.minEdgeSize = r) (d₀ : α) {e : Finset α}
    (he : e ∈ (N.contract {d₀}).edges) : r - 1 ≤ e.card := by
  rcases (Clutter.mem_minimalize.mp he).1 |> Finset.mem_image.mp with ⟨g, hgE, rfl⟩
  have hgr : r ≤ g.card := hmin ▸ Clutter.minEdgeSize_le_card hgE
  have hle : g.card - ({d₀} : Finset α).card ≤ (g \ {d₀}).card := Finset.le_card_sdiff {d₀} g
  simp at hle
  omega

/-- Extract an optimal blocker witness `z` and `δ > 0` for any minor-minimal non-`r`-ideal clutter
with `minEdgeSize = r ≥ 3`. -/
lemma exists_optimal_mm_witness (hL22 : Lemma22Poly α) (hL24 : Lemma24BasicMM α)
    {r : ℕ} (hr : 3 ≤ r) {N : Clutter α}
    (hmm : N.IsMinorMinimalNonRIdeal r) (hmin : N.minEdgeSize = r) :
    ∃ (z : α → ℝ),
      z ∈ N.blocker.coveringPolyhedron ∧
      let δ : ℝ := (r : ℝ) - ∑ v ∈ N.ground, z v
      (0 < δ) ∧
      (∀ v ∈ N.ground, 0 < z v) ∧
      (∀ v ∈ N.ground, ∃ h ∈ N.minEdges, v ∈ h) ∧
      (∀ s ∈ N.ground, ∀ C : Finset α, (N.linkClutter s).IsCover C → z s + δ ≤ ∑ v ∈ C, z v) ∧
      (∀ a ∈ N.ground, ∀ b ∈ N.ground, a ≠ b → N.minEdgeStar a ≠ N.minEdgeStar b) ∧
      (∀ T : Finset α, T.Nonempty → N.IsCover T → ∃ F ∈ N.edges, (F \ T).card ≤ r - 2) := by
  have hne : N.edges.Nonempty := Clutter.edges_nonempty_of_minEdgeSize_pos (by omega)
  have hnempty : ∅ ∉ N.edges := Clutter.empty_not_mem_edges_of_minEdgeSize_pos (by omega)
  have hr1 : 1 ≤ r := by omega
  have h22 := hL22 N hne hnempty r hr1
  rcases h22.2.1.mp hmm.1 with ⟨z, hz, y₀, hy₀, hgap0⟩
  rcases Clutter.exists_min_rCover hz ⟨y₀, hy₀, hgap0⟩ with ⟨yStar, hyStar, hyMin⟩
  have h24 := hL24 r hr N hmm hmin z hz ⟨y₀, hy₀, hgap0⟩ yStar hyStar hyMin
  have hsum_eq : ∑ v ∈ N.ground, z v * (yStar v : ℝ) = ∑ v ∈ N.ground, z v := by
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [h24.2.2.1 v hv]
    simp
  refine ⟨z, hz, ?_⟩
  dsimp only
  rw [← hsum_eq]
  exact ⟨h24.1, h24.2.1, h24.2.2.2.2.2.1, h24.2.2.2.2.2.2.1, h24.2.2.2.2.2.2.2.1,
    h24.2.2.2.2.2.2.2.2⟩

/-- Any `z ∈ N.blocker.coveringPolyhedron` with `∑ v ∈ N.ground, z v < r` automatically satisfies
all conclusions of Lemma 2.4 (since `y = 1` is an `r`-cover of cost `< r`). -/
lemma mm_witness_props_of_gap (hL24 : Lemma24BasicMM α)
    {r : ℕ} (hr : 3 ≤ r) {N : Clutter α}
    (hmm : N.IsMinorMinimalNonRIdeal r) (hmin : N.minEdgeSize = r)
    {z : α → ℝ} (hz : z ∈ N.blocker.coveringPolyhedron)
    (hgap : (∑ v ∈ N.ground, z v) < (r : ℝ)) :
    let δ : ℝ := (r : ℝ) - ∑ v ∈ N.ground, z v
    (0 < δ) ∧
    (∀ v ∈ N.ground, 0 < z v) ∧
    (∀ v ∈ N.ground, ∃ h ∈ N.minEdges, v ∈ h) ∧
    (∀ s ∈ N.ground, ∀ C : Finset α, (N.linkClutter s).IsCover C → z s + δ ≤ ∑ v ∈ C, z v) ∧
    (∀ a ∈ N.ground, ∀ b ∈ N.ground, a ≠ b → N.minEdgeStar a ≠ N.minEdgeStar b) ∧
    (∀ T : Finset α, T.Nonempty → N.IsCover T → ∃ F ∈ N.edges, (F \ T).card ≤ r - 2) := by
  have hone : N.IsRCover r (fun _ => 1) :=
    Clutter.isRCover_const_one (fun e he => hmin ▸ Clutter.minEdgeSize_le_card he)
  have hgap' : ∃ y : α → ℕ, N.IsRCover r y ∧ (∑ v ∈ N.ground, z v * (y v : ℝ)) < (r : ℝ) :=
    ⟨fun _ => 1, hone, by simpa using hgap⟩
  rcases Clutter.exists_min_rCover hz hgap' with ⟨yStar, hyStar, hyMin⟩
  have h24 := hL24 r hr N hmm hmin z hz hgap' yStar hyStar hyMin
  have hsum_eq : ∑ v ∈ N.ground, z v * (yStar v : ℝ) = ∑ v ∈ N.ground, z v := by
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [h24.2.2.1 v hv]; simp
  dsimp only
  rw [← hsum_eq]
  exact ⟨h24.1, h24.2.1, h24.2.2.2.2.2.1, h24.2.2.2.2.2.2.1, h24.2.2.2.2.2.2.2.1,
    h24.2.2.2.2.2.2.2.2⟩

/-- In the common-apex setting, `τ(Hlink) ≥ 2` and `N₀ = N \ {d₀}` is nonempty (hence `1 ≤ Δ`). -/
lemma commonApex_basics (hL22 : Lemma22Poly α) (hL24 : Lemma24BasicMM α)
    {r : ℕ} (hr : 3 ≤ r) {N : Clutter α}
    (hmm : N.IsMinorMinimalNonRIdeal r) (hmin : N.minEdgeSize = r)
    {d₀ : α} (hd₀ : d₀ ∈ N.ground) (hapex : ∀ h ∈ N.minEdges, d₀ ∈ h) :
    (N.delete {d₀}).edges.Nonempty ∧
    1 ≤ N.nextEdgeSize - r ∧
    N.nextEdgeSize = r + (N.nextEdgeSize - r) ∧
    (∀ C : Finset α, (N.linkClutter d₀).IsCover C → 2 ≤ C.card) := by
  rcases exists_optimal_mm_witness hL22 hL24 hr hmm hmin with
    ⟨z, hz, hδpos, hzpos, hcovmin, hlink, _, _⟩
  set δ : ℝ := (r : ℝ) - ∑ v ∈ N.ground, z v
  set W := N.ground.erase d₀
  have hNd₀_ideal_r : (N.contract {d₀}).IsRIdeal r := by
    have h := hmm.2 ∅ {d₀} (Finset.empty_subset _) (Finset.singleton_subset_iff.mpr hd₀)
      (Finset.disjoint_empty_left _) (by simp)
    rwa [Clutter.minor_empty_left] at h
  have hne : N.edges.Nonempty := Clutter.edges_nonempty_of_minEdgeSize_pos (by omega)
  rcases Clutter.minEdges_nonempty_of_edges_nonempty hne with ⟨h₀, hh₀⟩
  have hf₀ : h₀.erase d₀ ∈ (N.linkClutter d₀).edges :=
    Finset.mem_image.mpr ⟨h₀, Finset.mem_filter.mpr ⟨hh₀, hapex h₀ hh₀⟩, rfl⟩
  have hNd₀_ne : (N.contract {d₀}).edges.Nonempty :=
    ⟨h₀.erase d₀, (linkClutter_mem_contract (by omega) hmin hf₀).1⟩
  have hNd₀_nempty : ∅ ∉ (N.contract {d₀}).edges := by
    intro hem
    have := contract_singleton_edge_card_ge hmin d₀ hem
    simp at this; omega
  have hNd₀_ideal_rm1 : (N.contract {d₀}).IsRIdeal (r - 1) :=
    (hL22 (N.contract {d₀}) hNd₀_ne hNd₀_nempty r (by omega)).2.2.1 hNd₀_ideal_r |>.1 (r - 1)
      (by omega) (by omega)
  have hone_rm1 : (N.contract {d₀}).IsRCover (r - 1) (fun _ => 1) :=
    Clutter.isRCover_const_one (fun e he => contract_singleton_edge_card_ge hmin d₀ he)
  have hint_rm1 :=
    (hL22 (N.contract {d₀}) hNd₀_ne hNd₀_nempty (r - 1) (by omega)).1.mp hNd₀_ideal_rm1
      (fun _ => 1) hone_rm1
  have hW_ge : ((r - 1 : ℕ) : ℝ) ≤ ∑ v ∈ (N.contract {d₀}).ground, z v * (1 : ℝ) := by
    simpa using Clutter.z_dot_ge_of_intCovering hz (by omega : 1 ≤ r - 1) hint_rm1
  have hgr_eq : (N.contract {d₀}).ground = W := by
    ext x; simp [Clutter.contract, W, and_comm]
  rw [hgr_eq] at hW_ge
  have hsum_split : ∑ v ∈ N.ground, z v = z d₀ + ∑ v ∈ W, z v :=
    (Finset.add_sum_erase N.ground z hd₀).symm
  have hzd₀_lt : z d₀ < 1 := by
    have hrm1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp
    simp only [mul_one] at hW_ge
    linarith
  have hN₀_ne : (N.delete {d₀}).edges.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hcov_d₀ : N.IsCover {d₀} := by
      refine ⟨Finset.singleton_subset_iff.mpr hd₀, ?_⟩
      intro e he
      by_contra hdisj
      rw [Finset.not_nonempty_iff_eq_empty] at hdisj
      have hdisj' : Disjoint e {d₀} := Finset.disjoint_iff_inter_eq_empty.mpr
        (by rw [Finset.inter_comm]; exact hdisj)
      have hedel : e ∈ (N.delete {d₀}).edges := Finset.mem_filter.mpr ⟨he, hdisj'⟩
      rw [h] at hedel
      exact Finset.notMem_empty e hedel
    have hge1 := Clutter.sum_blocker_ge_one_of_isCover hz hcov_d₀
    simp at hge1
    linarith
  have hlarger_ne : (N.edges.filter (fun e => N.minEdgeSize < e.card)).Nonempty := by
    rcases hN₀_ne with ⟨e, he⟩
    rcases Finset.mem_filter.mp he with ⟨heE, heD⟩
    have hd₀_nmem : d₀ ∉ e := Finset.disjoint_singleton_right.mp heD
    have hcard_ge : r ≤ e.card := hmin ▸ Clutter.minEdgeSize_le_card heE
    have hcard_ne : e.card ≠ r := by
      intro heq
      have hmem : e ∈ N.minEdges := Finset.mem_filter.mpr ⟨heE, by rw [hmin, heq]⟩
      exact hd₀_nmem (hapex e hmem)
    exact ⟨e, Finset.mem_filter.mpr ⟨heE, by rw [hmin]; omega⟩⟩
  have hnext_gt : r < N.nextEdgeSize := by
    unfold Clutter.nextEdgeSize
    rw [dif_pos hlarger_ne]
    have hmem := Finset.min'_mem _ (hlarger_ne.image Finset.card)
    rcases Finset.mem_image.mp hmem with ⟨e, he, hcard⟩
    have hlt := (Finset.mem_filter.mp he).2
    rw [hmin] at hlt
    omega
  have htau_link : ∀ C : Finset α, (N.linkClutter d₀).IsCover C → 2 ≤ C.card := by
    intro C hC
    have hCne : C.Nonempty := by
      rcases hC.2 (h₀.erase d₀) hf₀ with ⟨x, hx⟩
      exact ⟨x, (Finset.mem_inter.mp hx).1⟩
    by_contra hlt
    have hcard1 : C.card = 1 := by
      have := Finset.one_le_card.mpr hCne
      omega
    rcases Finset.card_eq_one.mp hcard1 with ⟨w, rfl⟩
    have hwW : w ∈ W := hC.1 (Finset.mem_singleton_self w)
    have hwG : w ∈ N.ground := Finset.mem_of_mem_erase hwW
    have hwd₀ : w ≠ d₀ := (Finset.mem_erase.mp hwW).1
    have hd₀_cov_w : (N.linkClutter w).IsCover {d₀} := by
      refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hwd₀.symm, hd₀⟩), ?_⟩
      intro f hf
      rcases Finset.mem_image.mp hf with ⟨h, hh, rfl⟩
      have hd₀h : d₀ ∈ h := hapex h (Finset.mem_filter.mp hh).1
      exact ⟨d₀, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self d₀,
        Finset.mem_erase.mpr ⟨hwd₀.symm, hd₀h⟩⟩⟩
    have h1 := hlink w hwG {d₀} hd₀_cov_w
    have h2 := hlink d₀ hd₀ {w} hC
    simp at h1 h2
    linarith
  exact ⟨hN₀_ne, by omega, by omega, htau_link⟩

/-- Any minimal cover `B ∈ b(N / {d₀})` that hits every `f ∈ E(Hlink)` in exactly one vertex
must satisfy `(B ∩ U₁).card ≤ 1` (else `N / (W \ B)` contains a `J_k` minor, contradicting
`hL23Jk`). -/
lemma commonApex_exact_inter_U1_le_one (hL22 : Lemma22Poly α) (hL23Jk : Lemma23Jk)
    (hL24 : Lemma24BasicMM α)
    {r : ℕ} (hr : 3 ≤ r) {N : Clutter α}
    (hmm : N.IsMinorMinimalNonRIdeal r) (hmin : N.minEdgeSize = r)
    {d₀ : α} (hd₀ : d₀ ∈ N.ground) (hapex : ∀ h ∈ N.minEdges, d₀ ∈ h)
    {B : Finset α} (hBmin : (N.contract {d₀}).IsMinCover B)
    (hBexact : ∀ f ∈ (N.linkClutter d₀).edges, (B ∩ f).card = 1) :
    (B ∩ N.commonApexU1 d₀).card ≤ 1 := by
  have ⟨hN₀_ne, _, _, _⟩ := commonApex_basics hL22 hL24 hr hmm hmin hd₀ hapex
  rcases exists_optimal_mm_witness hL22 hL24 hr hmm hmin with ⟨_, _, _, _, hcovmin, _, _, _⟩
  set W := N.ground.erase d₀
  set N₀ := N.delete {d₀}
  set U₁ := N.commonApexU1 d₀
  have hBW : B ⊆ W := by
    have h1 := hBmin.1.1
    simpa [Clutter.contract, W, Finset.sdiff_singleton_eq_erase] using h1
  have hd₀_nB : d₀ ∉ B := fun h => (Finset.mem_erase.mp (hBW h)).1 rfl
  -- Prove there exists e_B ∈ N₀.edges with (e_B ∩ B).card ≤ 1
  suffices hex : ∃ eB ∈ N₀.edges, (eB ∩ B).card ≤ 1 by
    rcases hex with ⟨eB, heB, hcard⟩
    have hU₁sub : U₁ ⊆ eB := fun u hu => (Finset.mem_filter.mp hu).2 eB heB
    calc (B ∩ U₁).card ≤ (B ∩ eB).card := Finset.card_le_card (Finset.inter_subset_inter_left hU₁sub)
      _ = (eB ∩ B).card := by rw [Finset.inter_comm]
      _ ≤ 1 := hcard
  by_contra hcontra
  push Not at hcontra
  -- Every e ∈ N₀.edges satisfies 2 ≤ (e ∩ B).card
  -- Show W \ B is nonempty
  have hne : N.edges.Nonempty := Clutter.edges_nonempty_of_minEdgeSize_pos (by omega)
  rcases Clutter.minEdges_nonempty_of_edges_nonempty hne with ⟨h₀, hh₀⟩
  have hf₀ : h₀.erase d₀ ∈ (N.linkClutter d₀).edges :=
    Finset.mem_image.mpr ⟨h₀, Finset.mem_filter.mpr ⟨hh₀, hapex h₀ hh₀⟩, rfl⟩
  have hWB_ne : (W \ B).Nonempty := by
    have hfcard : (h₀.erase d₀).card = r - 1 := (linkClutter_mem_contract (by omega) hmin hf₀).2.1
    have hinter : (B ∩ h₀.erase d₀).card = 1 := hBexact (h₀.erase d₀) hf₀
    have hdiff : ((h₀.erase d₀) \ B).card = r - 2 := by
      have := Finset.card_sdiff_add_card_inter (h₀.erase d₀) B
      rw [Finset.inter_comm] at this
      omega
    have hne_diff : ((h₀.erase d₀) \ B).Nonempty := Finset.card_pos.mp (by omega)
    rcases hne_diff with ⟨x, hx⟩
    rw [Finset.mem_sdiff] at hx
    exact ⟨x, Finset.mem_sdiff.mpr ⟨(N.linkClutter d₀).subset_ground _ hf₀ hx.1, hx.2⟩⟩
  -- Form J := N.contract (W \ B)
  let J := N.contract (W \ B)
  have hJground : J.ground = insert d₀ B := by
    ext x
    simp only [J, Clutter.contract, Finset.mem_sdiff, Finset.mem_insert, W, Finset.mem_erase]
    constructor
    · rintro ⟨hxG, hnot⟩
      by_cases hxd : x = d₀
      · left; exact hxd
      · right
        by_contra hxB
        exact hnot ⟨⟨hxd, hxG⟩, hxB⟩
    · rintro (rfl | hxB)
      · exact ⟨hd₀, fun h => h.1.1 rfl⟩
      · exact ⟨Finset.mem_of_mem_erase (hBW hxB), fun h => h.2 hxB⟩
  -- Every e ∈ N.edges satisfies (e \ (W \ B)) ∩ B is nonempty (since B covers N / {d₀})
  have hBcovN : N.IsCover B := Clutter.isCover_of_contract hBmin.1
  have hproj_eq : ∀ e ∈ N.edges, e \ (W \ B) = (if d₀ ∈ e then insert d₀ (e ∩ B) else e ∩ B) := by
    intro e he
    ext x
    by_cases hd₀e : d₀ ∈ e
    · simp only [hd₀e, ↓reduceIte, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_inter, W,
        Finset.mem_erase]
      constructor
      · rintro ⟨hxe, hnot⟩
        by_cases hxd : x = d₀
        · left; exact hxd
        · right
          refine ⟨hxe, ?_⟩
          by_contra hxB
          exact hnot ⟨⟨hxd, N.subset_ground e he hxe⟩, hxB⟩
      · rintro (rfl | ⟨hxe, hxB⟩)
        · exact ⟨hd₀e, fun h => h.1.1 rfl⟩
        · exact ⟨hxe, fun h => h.2 hxB⟩
    · simp only [hd₀e, ↓reduceIte, Finset.mem_sdiff, Finset.mem_inter, W, Finset.mem_erase]
      constructor
      · rintro ⟨hxe, hnot⟩
        have hxd : x ≠ d₀ := fun h => hd₀e (h ▸ hxe)
        refine ⟨hxe, ?_⟩
        by_contra hxB
        exact hnot ⟨⟨hxd, N.subset_ground e he hxe⟩, hxB⟩
      · rintro ⟨hxe, hxB⟩
        exact ⟨hxe, fun h => h.2 hxB⟩
  -- For every e ∈ N.edges, either d₀ ∈ e and |e \ (W\B)| ≥ 2 (containing d₀ and some b ∈ B),
  -- or d₀ ∉ e and e \ (W\B) = e ∩ B has card ≥ 2
  have hproj_size : ∀ e ∈ N.edges, 2 ≤ (e \ (W \ B)).card := by
    intro e he
    rw [hproj_eq e he]
    by_cases hd₀e : d₀ ∈ e
    · rw [if_pos hd₀e]
      rcases hBcovN.2 e he with ⟨b, hb⟩
      rw [Finset.mem_inter] at hb
      have hb_mem : b ∈ e ∩ B := Finset.mem_inter.mpr ⟨hb.2, hb.1⟩
      have hd₀_nmem : d₀ ∉ e ∩ B := fun h => hd₀_nB (Finset.mem_inter.mp h).2
      rw [Finset.card_insert_of_notMem hd₀_nmem]
      have : 1 ≤ (e ∩ B).card := Finset.one_le_card.mpr ⟨b, hb_mem⟩
      omega
    · rw [if_neg hd₀e]
      have heN₀ : e ∈ N₀.edges := Finset.mem_filter.mpr
        ⟨he, Finset.disjoint_singleton_right.mpr hd₀e⟩
      exact hcontra e heN₀
  -- Every {d₀, b} for b ∈ B is an edge of J
  have hpair_mem_J : ∀ b ∈ B, ({d₀, b} : Finset α) ∈ J.edges := by
    intro b hb
    have hbG : b ∈ N.ground := Finset.mem_of_mem_erase (hBW hb)
    rcases hcovmin b hbG with ⟨h, hhmin, hbh⟩
    have hhE : h ∈ N.edges := (Finset.mem_filter.mp hhmin).1
    have hd₀h : d₀ ∈ h := hapex h hhmin
    have hf : h.erase d₀ ∈ (N.linkClutter d₀).edges :=
      Finset.mem_image.mpr ⟨h, Finset.mem_filter.mpr ⟨hhmin, hd₀h⟩, rfl⟩
    have hinter1 : (B ∩ h.erase d₀).card = 1 := hBexact _ hf
    have hbd : b ≠ d₀ := (Finset.mem_erase.mp (hBW hb)).1
    have hb_in : b ∈ B ∩ h.erase d₀ := Finset.mem_inter.mpr ⟨hb, Finset.mem_erase.mpr ⟨hbd, hbh⟩⟩
    have heq_inter : h ∩ B = {b} := by
      have h1 : B ∩ h.erase d₀ = {b} := by
        rcases Finset.card_eq_one.mp hinter1 with ⟨x, hx⟩
        rw [hx] at hb_in ⊢
        rw [Finset.mem_singleton.mp hb_in]
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hxh, hxB⟩
        have hxd : x ≠ d₀ := fun h => hd₀_nB (h ▸ hxB)
        have : x ∈ B ∩ h.erase d₀ := Finset.mem_inter.mpr ⟨hxB, Finset.mem_erase.mpr ⟨hxd, hxh⟩⟩
        rw [h1] at this
        exact Finset.mem_singleton.mp this
      · rintro rfl
        exact ⟨hbh, hb⟩
    have hproj_h : h \ (W \ B) = {d₀, b} := by
      rw [hproj_eq h hhE, if_pos hd₀h, heq_inter]
    simp only [J, Clutter.contract, Clutter.mem_minimalize]
    refine ⟨Finset.mem_image.mpr ⟨h, hhE, hproj_h⟩, ?_⟩
    rintro e' he' hsub
    rcases Finset.mem_image.mp he' with ⟨g, hgE, rfl⟩
    have hcard_ge : 2 ≤ (g \ (W \ B)).card := hproj_size g hgE
    have hpair_card : ({d₀, b} : Finset α).card = 2 := Finset.card_pair hbd.symm
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  -- Pick an inclusion-minimal member S* of {e ∩ B : e ∈ N₀.edges}
  let fam := N₀.edges.image (fun e => e ∩ B)
  have hfam_ne : fam.Nonempty := hN₀_ne.image _
  rcases hfam_ne with ⟨S₀, hS₀⟩
  rcases Clutter.exists_minimalize_subset hS₀ with ⟨Sstar, hSstar_min, _⟩
  rcases Clutter.mem_minimalize.mp hSstar_min with ⟨hSstar_fam, hSstar_ismin⟩
  rcases Finset.mem_image.mp hSstar_fam with ⟨eStar, heStarN₀, hSstar_eq⟩
  have hSstar_subB : Sstar ⊆ B := hSstar_eq ▸ Finset.inter_subset_right
  have hk_ge2 : 2 ≤ Sstar.card := by
    rw [← hSstar_eq]
    exact hcontra eStar heStarN₀
  -- Show Sstar ∈ J.edges
  have hSstar_mem_J : Sstar ∈ J.edges := by
    have heStarE : eStar ∈ N.edges := (Finset.mem_filter.mp heStarN₀).1
    have hd₀_neStar : d₀ ∉ eStar := Finset.disjoint_singleton_right.mp (Finset.mem_filter.mp heStarN₀).2
    have hproj_eStar : eStar \ (W \ B) = Sstar := by
      rw [hproj_eq eStar heStarE, if_neg hd₀_neStar, hSstar_eq]
    simp only [J, Clutter.contract, Clutter.mem_minimalize]
    refine ⟨Finset.mem_image.mpr ⟨eStar, heStarE, hproj_eStar⟩, ?_⟩
    rintro e' he' hsub
    rcases Finset.mem_image.mp he' with ⟨g, hgE, rfl⟩
    by_cases hd₀g : d₀ ∈ g
    · exfalso
      have hd₀_in : d₀ ∈ g \ (W \ B) := by
        rw [hproj_eq g hgE, if_pos hd₀g]; exact Finset.mem_insert_self _ _
      exact hd₀_nB (hSstar_subB (hsub hd₀_in))
    · have hgN₀ : g ∈ N₀.edges := Finset.mem_filter.mpr
        ⟨hgE, Finset.disjoint_singleton_right.mpr hd₀g⟩
      rw [hproj_eq g hgE, if_neg hd₀g] at hsub ⊢
      exact hSstar_ismin (g ∩ B) (Finset.mem_image.mpr ⟨g, hgN₀, rfl⟩) hsub
  -- Delete B \ Sstar from J to get J' = N.minor (B \ Sstar) (W \ B)
  have hdisj_BS : Disjoint (B \ Sstar) (W \ B) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx1).1
  let J' := J.delete (B \ Sstar)
  have hJ'_eq : J' = N.minor (B \ Sstar) (W \ B) := by
    simp only [J', J, Clutter.minor]
    rw [Clutter.delete_contract_comm N hdisj_BS]
  have hJ'_ideal : J'.IsRIdeal r := by
    rw [hJ'_eq]
    refine hmm.2 (B \ Sstar) (W \ B) ?_ ?_ hdisj_BS ?_
    · exact Finset.Subset.trans Finset.sdiff_subset (Finset.Subset.trans hBW (Finset.erase_subset _ _))
    · exact Finset.Subset.trans Finset.sdiff_subset (Finset.erase_subset _ _)
    · exact hWB_ne.mono Finset.subset_union_right
  -- Show J' is isomorphic to Jk (Sstar.card)
  have hJ'_ground : J'.ground = insert d₀ Sstar := by
    ext x
    simp only [J', Clutter.delete, hJground, Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨(rfl | hxB), hnot⟩
      · left; rfl
      · right; by_contra hxS; exact hnot ⟨hxB, hxS⟩
    · rintro (rfl | hxS)
      · exact ⟨Or.inl rfl, fun h => hd₀_nB h.1⟩
      · exact ⟨Or.inr (hSstar_subB hxS), fun h => h.2 hxS⟩
  have hJ'_edges : J'.edges = insert Sstar (Sstar.image (fun b => ({d₀, b} : Finset α))) := by
    ext e
    simp only [J', Clutter.delete, Finset.mem_filter, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨heJ, hdisj⟩
      have he_sub : e ⊆ insert d₀ Sstar := by
        rw [← hJ'_ground]
        exact Finset.subset_sdiff.mpr ⟨J.subset_ground e heJ, hdisj⟩
      by_cases hd₀e : d₀ ∈ e
      · -- e contains d₀; pick b ∈ e \ {d₀} ⊆ Sstar, then {d₀, b} ⊆ e so e = {d₀, b}
        have hne_eb : (e.erase d₀).Nonempty := by
          rcases (Clutter.mem_minimalize.mp heJ).1 |> Finset.mem_image.mp with ⟨g, hgE, rfl⟩
          have hge := hproj_size g hgE
          have : 1 ≤ ((g \ (W \ B)).erase d₀).card := by
            rw [Finset.card_erase_of_mem hd₀e]; omega
          exact Finset.card_pos.mp this
        rcases hne_eb with ⟨b, hb⟩
        have hbS : b ∈ Sstar := by
          have hb_in := he_sub (Finset.mem_of_mem_erase hb)
          rcases Finset.mem_insert.mp hb_in with rfl | hbS
          · exact False.elim ((Finset.mem_erase.mp hb).1 rfl)
          · exact hbS
        have hsub_pair : ({d₀, b} : Finset α) ⊆ e := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hd₀e
          · rw [Finset.mem_singleton.mp hx']
            exact Finset.mem_of_mem_erase hb
        have heq := J.antichain {d₀, b} (hpair_mem_J b (hSstar_subB hbS)) e heJ hsub_pair
        right; exact ⟨b, hbS, heq⟩
      · -- d₀ ∉ e, so e ⊆ Sstar; by antichain on J, e = Sstar
        have heS : e ⊆ Sstar := by
          intro x hxe
          rcases Finset.mem_insert.mp (he_sub hxe) with rfl | hxS
          · exact False.elim (hd₀e hxe)
          · exact hxS
        left
        exact J.antichain e heJ Sstar hSstar_mem_J heS
    · rintro (rfl | ⟨b, hbS, rfl⟩)
      · refine ⟨hSstar_mem_J, ?_⟩
        rw [Finset.disjoint_left]
        intro x hxS hxBS
        exact (Finset.mem_sdiff.mp hxBS).2 hxS
      · refine ⟨hpair_mem_J b (hSstar_subB hbS), ?_⟩
        rw [Finset.disjoint_left]
        intro x hx hxBS
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hd₀_nB (Finset.mem_sdiff.mp hxBS).1
        · rw [Finset.mem_singleton.mp hx'] at hxBS
          exact (Finset.mem_sdiff.mp hxBS).2 hbS
  -- Build Clutter.IsIso (Jk k) J'
  set k := Sstar.card
  have hJk_edges : (Jk k).edges = JkEdges k := by
    unfold Jk Clutter.ofMinimal
    dsimp only
    ext e
    simp only [Clutter.mem_minimalize, Finset.mem_image]
    have hsub_rng : ∀ f ∈ JkEdges k, f ∩ Finset.range (k + 1) = f := by
      intro f hf
      refine Finset.inter_eq_left.mpr ?_
      simp only [JkEdges, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
        Finset.mem_range] at hf
      rcases hf with rfl | ⟨i, ⟨_, hi⟩, rfl⟩
      · exact Finset.erase_subset _ _
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_range.mpr (by omega)
        · exact Finset.mem_range.mpr hi
    have hanti : ∀ f₁ ∈ JkEdges k, ∀ f₂ ∈ JkEdges k, f₁ ⊆ f₂ → f₁ = f₂ := by
      intro f₁ hf₁ f₂ hf₂ hsub
      simp only [JkEdges, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
        Finset.mem_range] at hf₁ hf₂
      rcases hf₁ with rfl | ⟨i, ⟨hi0, hi⟩, rfl⟩ <;> rcases hf₂ with rfl | ⟨j, ⟨hj0, hj⟩, rfl⟩
      · rfl
      · exfalso
        have hcard1 : ((Finset.range (k + 1)).erase 0).card = k := by
          rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
          omega
        have h0_mem : 0 ∉ (Finset.range (k + 1)).erase 0 := Finset.notMem_erase _ _
        have hsub' : (Finset.range (k + 1)).erase 0 ⊆ {j} := by
          intro x hx
          have := hsub hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · exact False.elim (h0_mem hx)
          · exact Finset.mem_singleton_self _
        have hle := Finset.card_le_card hsub'
        simp at hle
        omega
      · exfalso
        have h0 := hsub (Finset.mem_insert_self 0 {i})
        exact (Finset.mem_erase.mp h0).1 rfl
      · have hij : i ∈ ({0, j} : Finset ℕ) := hsub (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hij
        rcases hij with rfl | rfl
        · exact False.elim (hi0 rfl)
        · rfl
    constructor
    · rintro ⟨⟨f, hf, rfl⟩, _⟩
      rwa [hsub_rng f hf]
    · intro he
      refine ⟨⟨e, he, hsub_rng e he⟩, ?_⟩
      rintro e' ⟨f, hf, rfl⟩ hsub
      rw [hsub_rng f hf] at hsub ⊢
      exact hanti f hf e he hsub
  have hiso : Clutter.IsIso (Jk k) J' := by
    classical
    -- Bijection between (Finset.range (k + 1)).erase 0 and Sstar
    have hcard_leaves : ((Finset.range (k + 1)).erase 0).card = Sstar.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
      omega
    let e_leaves : {x // x ∈ (Finset.range (k + 1)).erase 0} ≃ {y // y ∈ Sstar} :=
      Fintype.equivOfCardEq (by simp [hcard_leaves])
    let f : ℕ → α := fun i =>
      if hi : i ∈ (Finset.range (k + 1)).erase 0 then (e_leaves ⟨i, hi⟩).1 else d₀
    have hfd₀ : f 0 = d₀ := by simp [f]
    have hbij : Set.BijOn f ((Jk k).ground : Set ℕ) (J'.ground : Set α) := by
      have hgr_Jk : (Jk k).ground = Finset.range (k + 1) := rfl
      rw [hgr_Jk, hJ'_ground]
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_range] at hi
        simp only [Finset.mem_coe, Finset.mem_insert]
        by_cases hi0 : i = 0
        · left; simp [f, hi0]
        · right
          have hmem : i ∈ (Finset.range (k + 1)).erase 0 :=
            Finset.mem_erase.mpr ⟨hi0, Finset.mem_range.mpr hi⟩
          simp only [f, hmem, ↓reduceDIte]
          exact (e_leaves ⟨i, hmem⟩).2
      · intro i₁ hi₁ i₂ hi₂ hfeq
        simp only [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
        by_cases h1 : i₁ = 0 <;> by_cases h2 : i₂ = 0
        · rw [h1, h2]
        · exfalso
          have hm2 : i₂ ∈ (Finset.range (k + 1)).erase 0 :=
            Finset.mem_erase.mpr ⟨h2, Finset.mem_range.mpr hi₂⟩
          simp only [f, h1, hm2, ↓reduceDIte, Finset.notMem_erase] at hfeq
          exact hd₀_nB (hSstar_subB (hfeq ▸ (e_leaves ⟨i₂, hm2⟩).2))
        · exfalso
          have hm1 : i₁ ∈ (Finset.range (k + 1)).erase 0 :=
            Finset.mem_erase.mpr ⟨h1, Finset.mem_range.mpr hi₁⟩
          simp only [f, h2, hm1, ↓reduceDIte, Finset.notMem_erase] at hfeq
          exact hd₀_nB (hSstar_subB (hfeq.symm ▸ (e_leaves ⟨i₁, hm1⟩).2))
        · have hm1 : i₁ ∈ (Finset.range (k + 1)).erase 0 :=
            Finset.mem_erase.mpr ⟨h1, Finset.mem_range.mpr hi₁⟩
          have hm2 : i₂ ∈ (Finset.range (k + 1)).erase 0 :=
            Finset.mem_erase.mpr ⟨h2, Finset.mem_range.mpr hi₂⟩
          simp only [f, hm1, hm2, ↓reduceDIte] at hfeq
          have hsub_eq : e_leaves ⟨i₁, hm1⟩ = e_leaves ⟨i₂, hm2⟩ := Subtype.ext hfeq
          have := e_leaves.injective hsub_eq
          exact congrArg Subtype.val this
      · intro y hy
        simp only [Finset.mem_coe, Finset.mem_insert] at hy
        rcases hy with rfl | hyS
        · exact ⟨0, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), hfd₀⟩
        · let pre := e_leaves.symm ⟨y, hyS⟩
          refine ⟨pre.1, Finset.mem_coe.mpr (Finset.mem_of_mem_erase pre.2), ?_⟩
          have hpre_eq : (⟨pre.1, pre.2⟩ : {x // x ∈ (Finset.range (k + 1)).erase 0}) = pre := rfl
          simp only [f, pre.2, ↓reduceDIte, hpre_eq]
          exact congrArg Subtype.val (e_leaves.apply_symm_apply ⟨y, hyS⟩)
    refine ⟨f, hbij, ?_⟩
    rw [hJ'_edges, hJk_edges]
    have himg_leaves : ((Finset.range (k + 1)).erase 0).image f = Sstar := by
      ext y
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩
        simp only [f, hi, ↓reduceDIte]
        exact (e_leaves ⟨i, hi⟩).2
      · intro hyS
        let pre := e_leaves.symm ⟨y, hyS⟩
        refine ⟨pre.1, pre.2, ?_⟩
        have hpre_eq : (⟨pre.1, pre.2⟩ : {x // x ∈ (Finset.range (k + 1)).erase 0}) = pre := rfl
        simp only [f, pre.2, ↓reduceDIte, hpre_eq]
        exact congrArg Subtype.val (e_leaves.apply_symm_apply ⟨y, hyS⟩)
    simp only [JkEdges, Finset.image_insert, Finset.image_image, himg_leaves]
    congr 1
    rw [← himg_leaves, Finset.image_image]
    refine Finset.image_congr fun i _ => ?_
    simp [hfd₀]
  have hJk_ideal : (Jk k).IsRIdeal r := (Clutter.isIso_isRIdeal_iff hiso r).mpr hJ'_ideal
  exact hL23Jk k hk_ge2 r (by omega) hJk_ideal

/-! ### Theorem 4.1 (`thm:base-structure`) -/

set_option maxHeartbeats 800000 in
/-- Theorem 4.1 (`thm:base-structure`): All-`r` exact-transversal packing, universal
`τ(N₀) = 1`, multi-sink descent, quadratic rank floor `r ≥ (Δ + 1)² + 2 ≥ 6`,
and sharpened order ceiling `n ≤ (r - 1) ⌊r / 2⌋ + 1`. -/
theorem theorem_4_1_proved (hL22 : Lemma22Poly α) (hL23Jk : Lemma23Jk)
    (hL24 : Lemma24BasicMM α)
    (r : ℕ) (hr : 3 ≤ r) (N : Clutter α)
    (hmm : N.IsMinorMinimalNonRIdeal r) (hmin : N.minEdgeSize = r)
    (d₀ : α) (hd₀ : d₀ ∈ N.ground) (hapex : ∀ h ∈ N.minEdges, d₀ ∈ h) :
    let W := N.ground.erase d₀
    let Hlink := N.linkClutter d₀
    let N₀ := N.delete {d₀}
    let U₁ := N.commonApexU1 d₀
    let X := W \ U₁
    let Δ := N.nextEdgeSize - r
    N₀.edges.Nonempty ∧
    1 ≤ Δ ∧ N.nextEdgeSize = r + Δ ∧
    (∃ (Bset : Finset (Finset α)) (lam : Finset α → ℝ),
      (∀ B ∈ Bset, (N.contract {d₀}).IsMinCover B ∧ 0 < lam B) ∧
      (∑ B ∈ Bset, lam B = 1) ∧
      (∀ w ∈ W, (∑ B ∈ Bset, if w ∈ B then lam B else 0) = 1 / ((r : ℝ) - 1)) ∧
      (∀ B ∈ Bset, ∀ f ∈ Hlink.edges, (B ∩ f).card = 1) ∧
      (∀ B ∈ Bset, Δ + 2 ≤ B.card ∧ 3 ≤ B.card) ∧
      (r - 1) * (Δ + 2) ≤ W.card ∧
      3 * (r - 1) ≤ W.card ∧
      3 * r - 2 ≤ N.ground.card ∧
      U₁.Nonempty ∧ N₀.tau = 1 ∧
      (∀ B ∈ Bset, (B ∩ U₁).card ≤ 1) ∧
      (∀ B ∈ Bset, B.card ≤ U₁.card) ∧
      U₁.card ≤ r - 1 ∧
      (∀ v ∈ X, Δ + 1 ≤ (N.sinkSet d₀ v).card) ∧
      (∀ u ∈ U₁, (N.sinkNeighbors d₀ u).card ≤ r - 2) ∧
      (Δ + 1) * W.card ≤ (r + Δ - 1) * U₁.card ∧
      (Δ + 1) ^ 2 + 2 ≤ r ∧
      6 ≤ r ∧
      N.nextEdgeSize ≤ r + Nat.sqrt (r - 2) - 1 ∧
      (∀ B ∈ Bset,
        (∀ v ∈ B \ U₁, N.sinkSet d₀ v ⊆ U₁ \ B) ∧
        (B \ U₁ : Set α).PairwiseDisjoint (fun v => N.sinkSet d₀ v) ∧
        (Δ + 1) * B.card ≤ U₁.card + Δ * (B ∩ U₁).card ∧
        B.card ≤ (r + Δ - 1) / (Δ + 1)) ∧
      (U₁.card = r - 1 ∨ (Δ + 1) * (Δ + 2) ≤ U₁.card) ∧
      N.ground.card ≤ (r - 1) * ((r + Δ - 1) / (Δ + 1)) + 1 ∧
      N.ground.card ≤ (r - 1) * (r / 2) + 1) := by
  dsimp only
  set W := N.ground.erase d₀
  set Hlink := N.linkClutter d₀
  set N₀ := N.delete {d₀}
  set U₁ := N.commonApexU1 d₀
  set X := W \ U₁
  set Δ := N.nextEdgeSize - r
  have ⟨hN₀_ne, hΔ1, hnext_eq, htau_link⟩ :=
    commonApex_basics hL22 hL24 hr hmm hmin hd₀ hapex
  rcases exists_optimal_mm_witness hL22 hL24 hr hmm hmin with
    ⟨z, hz, hδpos, hzpos, hcovmin, hlink_floor, hnotwins, hcomp_wit⟩
  set δ : ℝ := (r : ℝ) - ∑ v ∈ N.ground, z v
  have hne : N.edges.Nonempty := Clutter.edges_nonempty_of_minEdgeSize_pos (by omega)
  have hnempty : ∅ ∉ N.edges := Clutter.empty_not_mem_edges_of_minEdgeSize_pos (by omega)
  -- (1) Exact-transversal packing on N / {d₀}
  have hNd₀_ideal_r : (N.contract {d₀}).IsRIdeal r := by
    have h := hmm.2 ∅ {d₀} (Finset.empty_subset _) (Finset.singleton_subset_iff.mpr hd₀)
      (Finset.disjoint_empty_left _) (by simp)
    rwa [Clutter.minor_empty_left] at h
  rcases Clutter.minEdges_nonempty_of_edges_nonempty hne with ⟨h₀, hh₀⟩
  have hf₀ : h₀.erase d₀ ∈ Hlink.edges :=
    Finset.mem_image.mpr ⟨h₀, Finset.mem_filter.mpr ⟨hh₀, hapex h₀ hh₀⟩, rfl⟩
  have hNd₀_ne : (N.contract {d₀}).edges.Nonempty :=
    ⟨h₀.erase d₀, (linkClutter_mem_contract (by omega) hmin hf₀).1⟩
  have hNd₀_nempty : ∅ ∉ (N.contract {d₀}).edges := by
    intro hem
    have := contract_singleton_edge_card_ge hmin d₀ hem
    simp at this; omega
  have hNd₀_ideal_rm1 : (N.contract {d₀}).IsRIdeal (r - 1) :=
    (hL22 (N.contract {d₀}) hNd₀_ne hNd₀_nempty r (by omega)).2.2.1 hNd₀_ideal_r |>.1 (r - 1)
      (by omega) (by omega)
  have hone_rm1 : (N.contract {d₀}).IsRCover (r - 1) (fun _ => 1) :=
    Clutter.isRCover_const_one (fun e he => contract_singleton_edge_card_ge hmin d₀ he)
  have hint_rm1 :=
    (hL22 (N.contract {d₀}) hNd₀_ne hNd₀_nempty (r - 1) (by omega)).1.mp hNd₀_ideal_rm1
      (fun _ => 1) hone_rm1
  rcases hint_rm1 with ⟨_, Bset, lam, hlam, hsum_lam, hdom_lam⟩
  have hgr_eq : (N.contract {d₀}).ground = W := by
    ext x; simp [Clutter.contract, W, and_comm]
  have hdom_W : ∀ w ∈ (N.contract {d₀}).ground,
      (∑ B ∈ Bset, if w ∈ B then lam B else 0) ≤ ((1 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ) := by
    intro w hw
    have hd := hdom_lam w hw
    simpa [hw] using hd
  have hBexact : ∀ B ∈ Bset, ∀ f ∈ Hlink.edges, (B ∩ f).card = 1 := by
    intro B hB f hf
    have ⟨hf_con, hf_card, _, _⟩ := linkClutter_mem_contract (by omega) hmin hf
    have htight : ∑ _v ∈ f, (1 : ℕ) = r - 1 := by simpa using hf_card
    exact (Clutter.packing_tight_edge (by omega : 1 ≤ r - 1) hlam hsum_lam hdom_W hf_con htight).1 B hB
  have hrm1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp
  have hdeg_W : ∀ w ∈ W, (∑ B ∈ Bset, if w ∈ B then lam B else 0) = 1 / ((r : ℝ) - 1) := by
    intro w hw
    have hwG : w ∈ N.ground := Finset.mem_of_mem_erase hw
    rcases hcovmin w hwG with ⟨h, hhmin, hwh⟩
    have hd₀h : d₀ ∈ h := hapex h hhmin
    have hf : h.erase d₀ ∈ Hlink.edges :=
      Finset.mem_image.mpr ⟨h, Finset.mem_filter.mpr ⟨hhmin, hd₀h⟩, rfl⟩
    have ⟨hf_con, hf_card, _, _⟩ := linkClutter_mem_contract (by omega) hmin hf
    have htight : ∑ _v ∈ h.erase d₀, (1 : ℕ) = r - 1 := by simpa using hf_card
    have hwf : w ∈ h.erase d₀ := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1, hwh⟩
    have hsat := (Clutter.packing_tight_edge (by omega : 1 ≤ r - 1) hlam hsum_lam hdom_W
      hf_con htight).2 w hwf
    simpa [hrm1_cast] using hsat
  -- Every B ∈ Bset has |B| ≥ Δ + 2 ≥ 3
  have hBcard_ge : ∀ B ∈ Bset, Δ + 2 ≤ B.card ∧ 3 ≤ B.card := by
    intro B hB
    have hBcov : N.IsCover B := Clutter.isCover_of_contract (hlam B hB).1.1
    have hBne : B.Nonempty := by
      rcases hBcov.2 h₀ (Finset.mem_filter.mp hh₀).1 with ⟨x, hx⟩
      exact ⟨x, (Finset.mem_inter.mp hx).1⟩
    rcases hcomp_wit B hBne hBcov with ⟨F, hFE, hFsdiff⟩
    have hF_not_min : F ∉ N.minEdges := by
      intro hFmin
      have hd₀F : d₀ ∈ F := hapex F hFmin
      have hf : F.erase d₀ ∈ Hlink.edges :=
        Finset.mem_image.mpr ⟨F, Finset.mem_filter.mpr ⟨hFmin, hd₀F⟩, rfl⟩
      have hcard1 := hBexact B hB (F.erase d₀) hf
      have hd₀_nB : d₀ ∉ B := by
        have hBW : B ⊆ W := hgr_eq ▸ (hlam B hB).1.1.1
        exact fun h => (Finset.mem_erase.mp (hBW h)).1 rfl
      have hFB : F ∩ B = B ∩ F.erase d₀ := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨hxF, hxB⟩
          exact ⟨hxB, fun h => hd₀_nB (h ▸ hxB), hxF⟩
        · rintro ⟨hxB, _, hxF⟩
          exact ⟨hxF, hxB⟩
      have hFcard : F.card = r := by
        have := (Finset.mem_filter.mp hFmin).2; omega
      have hadd := Finset.card_sdiff_add_card_inter F B
      rw [hFB, hcard1, hFcard] at hadd
      omega
    have hFgt : N.minEdgeSize < F.card := by
      have hge := Clutter.minEdgeSize_le_card hFE
      have hne_c : F.card ≠ N.minEdgeSize := fun heq => hF_not_min (Finset.mem_filter.mpr ⟨hFE, heq⟩)
      omega
    have hFnext : N.nextEdgeSize ≤ F.card := by
      unfold Clutter.nextEdgeSize
      have hne_l : (N.edges.filter (fun e => N.minEdgeSize < e.card)).Nonempty :=
        ⟨F, Finset.mem_filter.mpr ⟨hFE, hFgt⟩⟩
      rw [dif_pos hne_l]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem Finset.card (Finset.mem_filter.mpr ⟨hFE, hFgt⟩))
    have hadd := Finset.card_sdiff_add_card_inter F B
    have hinter_le : (F ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
    omega
  -- Double-count |W| = (r - 1) * ∑ lam B * |B|
  have hW_dc : (W.card : ℝ) / ((r : ℝ) - 1) = ∑ B ∈ Bset, lam B * (B.card : ℝ) := by
    calc (W.card : ℝ) / ((r : ℝ) - 1)
        = ∑ _w ∈ W, (1 / ((r : ℝ) - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ = ∑ w ∈ W, (∑ B ∈ Bset, if w ∈ B then lam B else 0) :=
          Finset.sum_congr rfl fun w hw => (hdeg_W w hw).symm
      _ = ∑ B ∈ Bset, ∑ w ∈ W, if w ∈ B then lam B else 0 := Finset.sum_comm
      _ = ∑ B ∈ Bset, lam B * (B.card : ℝ) := by
          refine Finset.sum_congr rfl fun B hB => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          congr 2
          congr 1
          ext w
          simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun hw => ⟨hgr_eq ▸ (hlam B hB).1.1.1 hw, hw⟩⟩
  have hrm1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hW_ge_Δ : (r - 1) * (Δ + 2) ≤ W.card := by
    have h1 : ((Δ + 2 : ℕ) : ℝ) ≤ ∑ B ∈ Bset, lam B * (B.card : ℝ) := by
      calc ((Δ + 2 : ℕ) : ℝ) = ∑ B ∈ Bset, lam B * ((Δ + 2 : ℕ) : ℝ) := by
            rw [← Finset.sum_mul, hsum_lam, one_mul]
        _ ≤ ∑ B ∈ Bset, lam B * (B.card : ℝ) := by
            refine Finset.sum_le_sum fun B hB => ?_
            have hle : ((Δ + 2 : ℕ) : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast (hBcard_ge B hB).1
            exact mul_le_mul_of_nonneg_left hle (le_of_lt (hlam B hB).2)
    rw [← hW_dc] at h1
    have h2 : ((r - 1 : ℕ) : ℝ) * ((Δ + 2 : ℕ) : ℝ) ≤ (W.card : ℝ) := by
      rw [hrm1_cast]
      have := (le_div_iff₀ hrm1_pos).mp h1
      linarith
    exact_mod_cast h2
  have hW_ge_3 : 3 * (r - 1) ≤ W.card := by nlinarith
  have hNcard_eq : N.ground.card = W.card + 1 := by
    have h1 : W.card + 1 = N.ground.card := Finset.card_erase_add_one hd₀
    omega
  have hN_ge : 3 * r - 2 ≤ N.ground.card := by omega
  -- (2) Multi-sink descent on X: for any u ∈ X, ∃ w ∈ W \ {u}, linkStar w ⊆ linkStar u ∧ z w < z u
  have hdescent : ∀ u ∈ X, ∃ w ∈ W.erase u,
      N.linkStar d₀ w ⊆ N.linkStar d₀ u ∧ z w + δ ≤ z u := by
    intro u huX
    have huW : u ∈ W := (Finset.mem_sdiff.mp huX).1
    have hu_nU₁ : u ∉ U₁ := (Finset.mem_sdiff.mp huX).2
    have huG : u ∈ N.ground := Finset.mem_of_mem_erase huW
    have hud₀ : u ≠ d₀ := (Finset.mem_erase.mp huW).1
    -- There exists e* ∈ N₀.edges avoiding u
    have hex_e : ∃ eStar ∈ N₀.edges, u ∉ eStar := by
      by_contra h
      push Not at h
      exact hu_nU₁ (Finset.mem_filter.mpr ⟨huW, h⟩)
    rcases hex_e with ⟨eStar, heStar, hu_neStar⟩
    -- Since tau(Hlink) ≥ 2, there exists f_surv ∈ Hlink.edges avoiding u
    have hex_f : ∃ fSurv ∈ Hlink.edges, u ∉ fSurv := by
      by_contra h
      push Not at h
      have hcov_u : Hlink.IsCover {u} := by
        refine ⟨Finset.singleton_subset_iff.mpr huW, ?_⟩
        intro f hf
        exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self u, h f hf⟩⟩
      have := htau_link {u} hcov_u
      simp at this
    rcases hex_f with ⟨fSurv, hfSurv, hu_nfSurv⟩
    -- Work on proper r-ideal minor N \ {u}
    have hNu_ideal : (N.delete {u}).IsRIdeal r := by
      have h := hmm.2 {u} ∅ (Finset.singleton_subset_iff.mpr huG) (Finset.empty_subset _)
        (Finset.disjoint_empty_right _) (by simp)
      rwa [Clutter.minor_empty_right] at h
    have hfSurv_edge : insert d₀ fSurv ∈ (N.delete {u}).edges := by
      have ⟨_, _, hmin_ins, _⟩ := linkClutter_mem_contract (by omega) hmin hfSurv
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmin_ins).1, ?_⟩
      rw [Finset.disjoint_singleton_right]
      simp [Finset.mem_insert, hud₀, hu_nfSurv]
    have hNu_ne : (N.delete {u}).edges.Nonempty := ⟨insert d₀ fSurv, hfSurv_edge⟩
    have hNu_nempty : ∅ ∉ (N.delete {u}).edges := fun hem =>
      hnempty (Finset.mem_filter.mp hem).1
    have hone_Nu : (N.delete {u}).IsRCover r (fun _ => 1) :=
      Clutter.isRCover_const_one (fun e he => hmin ▸ Clutter.minEdgeSize_le_card (Finset.mem_filter.mp he).1)
    rcases (hL22 (N.delete {u}) hNu_ne hNu_nempty r (by omega)).1.mp hNu_ideal (fun _ => 1) hone_Nu with
      ⟨_, Cset, μ, hμ, hsum_μ, hdom_μ⟩
    have hdom_Nu : ∀ v ∈ (N.delete {u}).ground,
        (∑ C ∈ Cset, if v ∈ C then μ C else 0) ≤ ((1 : ℕ) : ℝ) / (r : ℝ) := by
      intro v hv; simpa [hv] using hdom_μ v hv
    have hfSurv_tight : ∑ _v ∈ insert d₀ fSurv, (1 : ℕ) = r := by
      have ⟨_, hfcard, _, hd₀_nf⟩ := linkClutter_mem_contract (by omega) hmin hfSurv
      simp [Finset.card_insert_of_notMem hd₀_nf, hfcard]; omega
    have hsat_d₀ := (Clutter.packing_tight_edge (by omega : 1 ≤ r) hμ hsum_μ hdom_Nu
      hfSurv_edge hfSurv_tight).2 d₀ (Finset.mem_insert_self _ _)
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hex_Cd₀ : ∃ C ∈ Cset, d₀ ∈ C := by
      by_contra h
      push Not at h
      have hzero : (∑ C ∈ Cset, if d₀ ∈ C then μ C else 0) = 0 :=
        Finset.sum_eq_zero fun C hC => if_neg (h C hC)
      rw [hzero] at hsat_d₀
      have : (0 : ℝ) < 1 / (r : ℝ) := by positivity
      linarith
    rcases hex_Cd₀ with ⟨C, hC, hd₀C⟩
    have heStar_Nu : eStar ∈ (N.delete {u}).edges := by
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heStar).1, ?_⟩
      exact Finset.disjoint_singleton_right.mpr hu_neStar
    rcases (hμ C hC).1.1.2 eStar heStar_Nu with ⟨w, hw⟩
    rw [Finset.mem_inter] at hw
    have hw_ne_d₀ : w ≠ d₀ := fun h =>
      Finset.disjoint_singleton_right.mp (Finset.mem_filter.mp heStar).2 (h ▸ hw.2)
    have hw_ne_u : w ≠ u := fun h => hu_neStar (h ▸ hw.2)
    have hwW : w ∈ W.erase u :=
      Finset.mem_erase.mpr ⟨hw_ne_u, Finset.mem_erase.mpr ⟨hw_ne_d₀,
        N.subset_ground eStar (Finset.mem_filter.mp heStar).1 hw.2⟩⟩
    have hstar_sub : N.linkStar d₀ w ⊆ N.linkStar d₀ u := by
      intro f hf
      rcases Finset.mem_filter.mp hf with ⟨hfH, hwf⟩
      refine Finset.mem_filter.mpr ⟨hfH, ?_⟩
      by_contra hu_nf
      have hins_Nu : insert d₀ f ∈ (N.delete {u}).edges := by
        have ⟨_, _, hmin_ins, _⟩ := linkClutter_mem_contract (by omega) hmin hfH
        refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmin_ins).1, ?_⟩
        rw [Finset.disjoint_singleton_right]
        simp [Finset.mem_insert, hud₀, hu_nf]
      have hins_tight : ∑ _v ∈ insert d₀ f, (1 : ℕ) = r := by
        have ⟨_, hfcard, _, hd₀_nf⟩ := linkClutter_mem_contract (by omega) hmin hfH
        simp [Finset.card_insert_of_notMem hd₀_nf, hfcard]; omega
      have hcard1 := (Clutter.packing_tight_edge (by omega : 1 ≤ r) hμ hsum_μ hdom_Nu
        hins_Nu hins_tight).1 C hC
      have hsub2 : ({d₀, w} : Finset α) ⊆ C ∩ insert d₀ f := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_inter.mpr ⟨hd₀C, Finset.mem_insert_self _ _⟩
        · rw [Finset.mem_singleton.mp hx']
          exact Finset.mem_inter.mpr ⟨hw.1, Finset.mem_insert_of_mem hwf⟩
      have h2 := Finset.card_le_card hsub2
      rw [Finset.card_pair hw_ne_d₀.symm, hcard1] at h2
      omega
    have hcov_link_w : (N.linkClutter w).IsCover {u} := by
      refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hw_ne_u.symm, huG⟩), ?_⟩
      intro g hg
      rcases Finset.mem_image.mp hg with ⟨h, hh, rfl⟩
      rcases Finset.mem_filter.mp hh with ⟨hhmin, hwh⟩
      have hd₀h : d₀ ∈ h := hapex h hhmin
      have hf : h.erase d₀ ∈ N.linkStar d₀ w :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨h, Finset.mem_filter.mpr ⟨hhmin, hd₀h⟩, rfl⟩,
          Finset.mem_erase.mpr ⟨hw_ne_d₀, hwh⟩⟩
      have huf : u ∈ h.erase d₀ := (Finset.mem_filter.mp (hstar_sub hf)).2
      exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self u,
        Finset.mem_erase.mpr ⟨hw_ne_u.symm, Finset.mem_of_mem_erase huf⟩⟩⟩
    have hz_step := hlink_floor w (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hwW))
      {u} hcov_link_w
    simp at hz_step
    exact ⟨w, hwW, hstar_sub, hz_step⟩
  -- Hence U₁ is nonempty and N₀.tau = 1
  have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
  have hU₁_ne : U₁.Nonempty := by
    rcases Finset.exists_min_image W z hWne with ⟨w₀, hw₀W, hw₀Min⟩
    by_cases hw₀U₁ : w₀ ∈ U₁
    · exact ⟨w₀, hw₀U₁⟩
    · exfalso
      rcases hdescent w₀ (Finset.mem_sdiff.mpr ⟨hw₀W, hw₀U₁⟩) with ⟨w', hw'W, _, hzw⟩
      have := hw₀Min w' (Finset.mem_of_mem_erase hw'W)
      linarith
  have hN₀_tau : N₀.tau = 1 := by
    have hge1 : 1 ≤ N₀.tau := one_le_tau_of_edges_nonempty hN₀_ne
      (fun hem => hnempty (Finset.mem_filter.mp hem).1)
    rcases hU₁_ne with ⟨u₀, hu₀⟩
    have hcov_u₀ : N₀.IsCover {u₀} := by
      refine ⟨Finset.singleton_subset_iff.mpr ?_, ?_⟩
      · have hu₀W := (Finset.mem_filter.mp hu₀).1
        simpa [N₀, Clutter.delete, W, Finset.sdiff_singleton_eq_erase] using hu₀W
      · intro e he
        exact ⟨u₀, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self u₀,
          (Finset.mem_filter.mp hu₀).2 e he⟩⟩
    have hle1 := tau_le_card_of_isCover hcov_u₀
    simp at hle1
    omega
  -- Every v ∈ X reaches a sink in U₁ (by finite descent on W.filter (z · < z v))
  have hsink_ne : ∀ v ∈ X, (N.sinkSet d₀ v).Nonempty := by
    intro v hvX
    suffices hgen : ∀ n : ℕ, ∀ v ∈ W, (W.filter (fun w => z w < z v)).card ≤ n →
        (v ∈ U₁ ∨ (N.sinkSet d₀ v).Nonempty) by
      rcases hgen W.card v (Finset.mem_sdiff.mp hvX).1 (Finset.card_le_card (Finset.filter_subset _ _)) with
        hvU | hs
      · exact False.elim ((Finset.mem_sdiff.mp hvX).2 hvU)
      · exact hs
    intro n
    induction n with
    | zero =>
      intro v hvW hcard0
      by_cases hvU : v ∈ U₁
      · exact Or.inl hvU
      · exfalso
        rcases hdescent v (Finset.mem_sdiff.mpr ⟨hvW, hvU⟩) with ⟨w, hwW, _, hzw⟩
        have hw_mem : w ∈ W.filter (fun x => z x < z v) :=
          Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hwW, by linarith⟩
        have hpos : 0 < (W.filter (fun x => z x < z v)).card := Finset.card_pos.mpr ⟨w, hw_mem⟩
        omega
    | succ n ih =>
      intro v hvW hcard
      by_cases hvU : v ∈ U₁
      · exact Or.inl hvU
      · rcases hdescent v (Finset.mem_sdiff.mpr ⟨hvW, hvU⟩) with ⟨w, hwW, hstar, hzw⟩
        have hwW' : w ∈ W := Finset.mem_of_mem_erase hwW
        have hss : W.filter (fun x => z x < z w) ⊂ W.filter (fun x => z x < z v) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx => Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hx).1, by linarith [(Finset.mem_filter.mp hx).2]⟩, ?_⟩
          intro heq
          have hw_in : w ∈ W.filter (fun x => z x < z v) :=
            Finset.mem_filter.mpr ⟨hwW', by linarith⟩
          rw [← heq] at hw_in
          linarith [(Finset.mem_filter.mp hw_in).2]
        have hlt := Finset.card_lt_card hss
        rcases ih w hwW' (by omega) with hwU | ⟨u, hu⟩
        · exact Or.inr ⟨w, Finset.mem_filter.mpr ⟨hwU, hstar⟩⟩
        · rcases Finset.mem_filter.mp hu with ⟨huU, hstar_u⟩
          exact Or.inr ⟨u, Finset.mem_filter.mpr ⟨huU, Finset.Subset.trans hstar_u hstar⟩⟩
  -- Every B ∈ Bset has |B ∩ U₁| ≤ 1
  have hB_U₁ : ∀ B ∈ Bset, (B ∩ U₁).card ≤ 1 := fun B hB =>
    commonApex_exact_inter_U1_le_one hL22 hL23Jk hL24 hr hmm hmin hd₀ hapex (hlam B hB).1
      (hBexact B hB)
  -- |U₁| ≤ r - 1
  have hU₁_le : U₁.card ≤ r - 1 := by
    have hU₁_subW : U₁ ⊆ W := Finset.filter_subset _ _
    have hdc : (U₁.card : ℝ) / ((r : ℝ) - 1) = ∑ B ∈ Bset, lam B * ((B ∩ U₁).card : ℝ) := by
      calc (U₁.card : ℝ) / ((r : ℝ) - 1)
          = ∑ _u ∈ U₁, (1 / ((r : ℝ) - 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ = ∑ u ∈ U₁, (∑ B ∈ Bset, if u ∈ B then lam B else 0) :=
            Finset.sum_congr rfl fun u hu => (hdeg_W u (hU₁_subW hu)).symm
        _ = ∑ B ∈ Bset, ∑ u ∈ U₁, if u ∈ B then lam B else 0 := Finset.sum_comm
        _ = ∑ B ∈ Bset, lam B * ((B ∩ U₁).card : ℝ) := by
            refine Finset.sum_congr rfl fun B _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            congr 2; congr 1
            ext u; simp [Finset.mem_inter, and_comm]
    have hle1 : ∑ B ∈ Bset, lam B * ((B ∩ U₁).card : ℝ) ≤ 1 := by
      calc ∑ B ∈ Bset, lam B * ((B ∩ U₁).card : ℝ)
          ≤ ∑ B ∈ Bset, lam B * 1 := by
            refine Finset.sum_le_sum fun B hB => ?_
            have h1 : ((B ∩ U₁).card : ℝ) ≤ 1 := by exact_mod_cast hB_U₁ B hB
            exact mul_le_mul_of_nonneg_left h1 (le_of_lt (hlam B hB).2)
        _ = 1 := by simpa using hsum_lam
    rw [← hdc] at hle1
    have hle2 : (U₁.card : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by
      rw [hrm1_cast]
      exact (div_le_iff₀ hrm1_pos).mp hle1 |>.trans_eq (by ring)
    exact_mod_cast hle2
  -- For every B ∈ Bset and v ∈ B \ U₁, Sig(v) ⊆ U₁ \ B, and pairwise disjoint across v ∈ B \ U₁
  have hsink_disj : ∀ B ∈ Bset,
      (∀ v ∈ B \ U₁, N.sinkSet d₀ v ⊆ U₁ \ B) ∧
      (B \ U₁ : Set α).PairwiseDisjoint (fun v => N.sinkSet d₀ v) := by
    intro B hB
    have hsub : ∀ v ∈ B \ U₁, N.sinkSet d₀ v ⊆ U₁ \ B := by
      intro v hv u hu
      rcases Finset.mem_filter.mp hu with ⟨huU, hstar⟩
      refine Finset.mem_sdiff.mpr ⟨huU, ?_⟩
      intro huB
      have huG : u ∈ N.ground := Finset.mem_of_mem_erase (Finset.mem_filter.mp huU).1
      rcases hcovmin u huG with ⟨h, hhmin, huh⟩
      have hf : h.erase d₀ ∈ N.linkStar d₀ u :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨h, Finset.mem_filter.mpr ⟨hhmin, hapex h hhmin⟩, rfl⟩,
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp huU).1).1, huh⟩⟩
      have hvf : v ∈ h.erase d₀ := (Finset.mem_filter.mp (hstar hf)).2
      have huf : u ∈ h.erase d₀ := (Finset.mem_filter.mp hf).2
      have hv_ne_u : v ≠ u := fun heq => (Finset.mem_sdiff.mp hv).2 (heq ▸ huU)
      have h2 : ({v, u} : Finset α) ⊆ B ∩ h.erase d₀ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hv).1, hvf⟩
        · rw [Finset.mem_singleton.mp hx']
          exact Finset.mem_inter.mpr ⟨huB, huf⟩
      have hle := Finset.card_le_card h2
      rw [Finset.card_pair hv_ne_u, hBexact B hB _ (Finset.mem_filter.mp hf).1] at hle
      omega
    refine ⟨hsub, ?_⟩
    intro v₁ hv₁ v₂ hv₂ hne_v
    have hv₁' : v₁ ∈ B \ U₁ := Finset.mem_coe.mp (Finset.coe_sdiff B U₁ ▸ hv₁)
    have hv₂' : v₂ ∈ B \ U₁ := Finset.mem_coe.mp (Finset.coe_sdiff B U₁ ▸ hv₂)
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂
    rcases Finset.mem_filter.mp hu₁ with ⟨huU, hstar₁⟩
    rcases Finset.mem_filter.mp hu₂ with ⟨_, hstar₂⟩
    have huG : u ∈ N.ground := Finset.mem_of_mem_erase (Finset.mem_filter.mp huU).1
    rcases hcovmin u huG with ⟨h, hhmin, huh⟩
    have hf : h.erase d₀ ∈ N.linkStar d₀ u :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨h, Finset.mem_filter.mpr ⟨hhmin, hapex h hhmin⟩, rfl⟩,
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp huU).1).1, huh⟩⟩
    have hv₁f : v₁ ∈ h.erase d₀ := (Finset.mem_filter.mp (hstar₁ hf)).2
    have hv₂f : v₂ ∈ h.erase d₀ := (Finset.mem_filter.mp (hstar₂ hf)).2
    have h2 : ({v₁, v₂} : Finset α) ⊆ B ∩ h.erase d₀ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hv₁').1, hv₁f⟩
      · rw [Finset.mem_singleton.mp hx']
        exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hv₂').1, hv₂f⟩
    have hle := Finset.card_le_card h2
    rw [Finset.card_pair hne_v, hBexact B hB _ (Finset.mem_filter.mp hf).1] at hle
    omega
  -- |B| ≤ |U₁| for all B ∈ Bset (from disjoint nonempty sinks inside U₁ \ B)
  have hB_le_U₁ : ∀ B ∈ Bset, B.card ≤ U₁.card := by
    intro B hB
    have h1 : ((B \ U₁).biUnion (fun v => N.sinkSet d₀ v)).card =
        ∑ v ∈ B \ U₁, (N.sinkSet d₀ v).card :=
      Finset.card_biUnion (fun v₁ hv₁ v₂ hv₂ hne =>
        (hsink_disj B hB).2 ((Finset.coe_sdiff B U₁).symm ▸ Finset.mem_coe.mpr hv₁)
          ((Finset.coe_sdiff B U₁).symm ▸ Finset.mem_coe.mpr hv₂) hne)
    have h2 : (B \ U₁).card ≤ ∑ v ∈ B \ U₁, (N.sinkSet d₀ v).card := by
      calc (B \ U₁).card = ∑ _v ∈ B \ U₁, 1 := by simp
        _ ≤ ∑ v ∈ B \ U₁, (N.sinkSet d₀ v).card := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hvX : v ∈ X := Finset.mem_sdiff.mpr
              ⟨hgr_eq ▸ (hlam B hB).1.1.1 (Finset.mem_sdiff.mp hv).1, (Finset.mem_sdiff.mp hv).2⟩
            exact Finset.one_le_card.mpr (hsink_ne v hvX)
    have h3 : (B \ U₁).biUnion (fun v => N.sinkSet d₀ v) ⊆ U₁ \ B := by
      intro u hu
      rcases Finset.mem_biUnion.mp hu with ⟨v, hv, huv⟩
      exact (hsink_disj B hB).1 v hv huv
    have h4 : (B \ U₁).card ≤ (U₁ \ B).card := by
      have := Finset.card_le_card h3; omega
    have hadd1 := Finset.card_sdiff_add_card_inter B U₁
    have hadd2 := Finset.card_sdiff_add_card_inter U₁ B
    rw [Finset.inter_comm] at hadd2
    omega
  -- (3) Multi-sink lower bound: |Sig(v)| ≥ Δ + 1 for every v ∈ X
  have hsink_ge : ∀ v ∈ X, Δ + 1 ≤ (N.sinkSet d₀ v).card := by
    by_contra hbad
    push Not at hbad
    let Sbad := X.filter (fun v => (N.sinkSet d₀ v).card ≤ Δ)
    have hSbad_ne : Sbad.Nonempty := by
      rcases hbad with ⟨v, hvX, hlt⟩
      exact ⟨v, Finset.mem_filter.mpr ⟨hvX, by omega⟩⟩
    rcases Finset.exists_min_image Sbad z hSbad_ne with ⟨vStar, hvStar_mem, hvStar_min⟩
    rcases Finset.mem_filter.mp hvStar_mem with ⟨hvStarX, hA_le⟩
    have hvStarW : vStar ∈ W := (Finset.mem_sdiff.mp hvStarX).1
    have hvStar_nU₁ : vStar ∉ U₁ := (Finset.mem_sdiff.mp hvStarX).2
    have hvStarG : vStar ∈ N.ground := Finset.mem_of_mem_erase hvStarW
    have hvStar_ne_d₀ : vStar ≠ d₀ := (Finset.mem_erase.mp hvStarW).1
    set A := N.sinkSet d₀ vStar
    have hA_subU₁ : A ⊆ U₁ := Finset.filter_subset _ _
    have hA_subW : A ⊆ W := Finset.Subset.trans hA_subU₁ (Finset.filter_subset _ _)
    have hA_subG : A ⊆ N.ground := Finset.Subset.trans hA_subW (Finset.erase_subset _ _)
    have hdisj_vA : Disjoint ({vStar} : Finset α) A := by
      rw [Finset.disjoint_singleton_left]
      exact fun h => hvStar_nU₁ (hA_subU₁ h)
    -- Proper r-ideal minor N_A := N.minor {vStar} A
    let NA := N.minor {vStar} A
    have hNA_ideal : NA.IsRIdeal r :=
      hmm.2 {vStar} A (Finset.singleton_subset_iff.mpr hvStarG) hA_subG hdisj_vA (by simp)
    -- Every r-edge avoiding vStar also avoids A; every larger edge loses at most |A| ≤ Δ
    have hNA_card_ge : ∀ e ∈ NA.edges, r ≤ e.card := by
      intro e he
      rcases (Clutter.mem_minimalize.mp he).1 |> Finset.mem_image.mp with ⟨g, hgdel, rfl⟩
      rcases Finset.mem_filter.mp hgdel with ⟨hgE, hgv⟩
      have hv_ng : vStar ∉ g := Finset.disjoint_singleton_right.mp hgv
      by_cases hgr : g.card = r
      · have hgmin : g ∈ N.minEdges := Finset.mem_filter.mpr ⟨hgE, by rw [hmin, hgr]⟩
        have hdisj_gA : Disjoint g A := by
          rw [Finset.disjoint_left]
          intro a hag haA
          have hstar := (Finset.mem_filter.mp haA).2
          have had₀ : a ≠ d₀ := (Finset.mem_erase.mp (hA_subW haA)).1
          have hf : g.erase d₀ ∈ N.linkStar d₀ a :=
            Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨hgmin, hapex g hgmin⟩, rfl⟩,
              Finset.mem_erase.mpr ⟨had₀, hag⟩⟩
          have hv_in : vStar ∈ g.erase d₀ := (Finset.mem_filter.mp (hstar hf)).2
          exact hv_ng (Finset.mem_of_mem_erase hv_in)
        rw [Finset.sdiff_eq_self_of_disjoint hdisj_gA, hgr]
      · have hgt : N.minEdgeSize < g.card := by
          have := Clutter.minEdgeSize_le_card hgE; omega
        have hge_next : N.nextEdgeSize ≤ g.card := by
          unfold Clutter.nextEdgeSize
          have hne_l : (N.edges.filter (fun e => N.minEdgeSize < e.card)).Nonempty :=
            ⟨g, Finset.mem_filter.mpr ⟨hgE, hgt⟩⟩
          rw [dif_pos hne_l]
          exact Finset.min'_le _ _ (Finset.mem_image_of_mem Finset.card (Finset.mem_filter.mpr ⟨hgE, hgt⟩))
        have hle := Finset.le_card_sdiff A g
        omega
    -- Every r-edge avoiding vStar survives as an r-edge of NA
    have hsurv_r : ∀ f ∈ Hlink.edges, vStar ∉ f → insert d₀ f ∈ NA.edges := by
      intro f hf hv_nf
      have ⟨_, hfcard, hmin_ins, hd₀_nf⟩ := linkClutter_mem_contract (by omega) hmin hf
      have hinsE : insert d₀ f ∈ N.edges := (Finset.mem_filter.mp hmin_ins).1
      have hdisj_v : Disjoint (insert d₀ f) {vStar} := by
        rw [Finset.disjoint_singleton_right]; simp [Finset.mem_insert, hvStar_ne_d₀, hv_nf]
      have hdisj_A : Disjoint (insert d₀ f) A := by
        rw [Finset.disjoint_left]
        intro a ha haA
        rcases Finset.mem_insert.mp ha with rfl | haf
        · exact (Finset.mem_erase.mp (hA_subW haA)).1 rfl
        · have hstar := (Finset.mem_filter.mp haA).2
          have hf_in : f ∈ N.linkStar d₀ a := Finset.mem_filter.mpr ⟨hf, haf⟩
          exact hv_nf (Finset.mem_filter.mp (hstar hf_in)).2
      simp only [NA, Clutter.minor, Clutter.contract, Clutter.mem_minimalize]
      refine ⟨Finset.mem_image.mpr ⟨insert d₀ f, Finset.mem_filter.mpr ⟨hinsE, hdisj_v⟩,
        Finset.sdiff_eq_self_of_disjoint hdisj_A⟩, ?_⟩
      rintro e' he' hsub
      rcases Finset.mem_image.mp he' with ⟨g, hgdel, rfl⟩
      have hge_r : r ≤ (g \ A).card := by
        rcases Clutter.exists_minimalize_subset (S := (N.delete {vStar}).edges.image (fun t => t \ A))
          (Finset.mem_image.mpr ⟨g, hgdel, rfl⟩) with ⟨e'', he''min, he''sub⟩
        exact le_trans (hNA_card_ge e'' he''min) (Finset.card_le_card he''sub)
      have hcard_ins : (insert d₀ f).card = r := by
        rw [Finset.card_insert_of_notMem hd₀_nf, hfcard]; omega
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    -- At least one r-edge avoids vStar (using a block B ∈ Bset containing vStar)
    have hex_Bv : ∃ B ∈ Bset, vStar ∈ B := by
      by_contra h
      push Not at h
      have h0 : (∑ B ∈ Bset, if vStar ∈ B then lam B else 0) = 0 :=
        Finset.sum_eq_zero fun B hB => if_neg (h B hB)
      rw [hdeg_W vStar hvStarW] at h0
      have : (0 : ℝ) < 1 / ((r : ℝ) - 1) := by positivity
      linarith
    rcases hex_Bv with ⟨Bv, hBv, hv_in_Bv⟩
    have hex_x : ∃ x ∈ Bv, x ≠ vStar := by
      have h3 := (hBcard_ge Bv hBv).2
      have hne_er : (Bv.erase vStar).Nonempty := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hv_in_Bv]; omega)
      rcases hne_er with ⟨x, hx⟩
      exact ⟨x, Finset.mem_of_mem_erase hx, (Finset.mem_erase.mp hx).1⟩
    rcases hex_x with ⟨x, hxBv, hxv⟩
    have hxG : x ∈ N.ground := Finset.mem_of_mem_erase (hgr_eq ▸ (hlam Bv hBv).1.1.1 hxBv)
    rcases hcovmin x hxG with ⟨hx_edge, hhx_min, hx_in⟩
    have hfx : hx_edge.erase d₀ ∈ Hlink.edges :=
      Finset.mem_image.mpr ⟨hx_edge, Finset.mem_filter.mpr ⟨hhx_min, hapex hx_edge hhx_min⟩, rfl⟩
    have hv_nfx : vStar ∉ hx_edge.erase d₀ := by
      intro hv_in
      have h2 : ({vStar, x} : Finset α) ⊆ Bv ∩ hx_edge.erase d₀ := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact Finset.mem_inter.mpr ⟨hv_in_Bv, hv_in⟩
        · rw [Finset.mem_singleton.mp hy']
          have hxd₀ : x ≠ d₀ := (Finset.mem_erase.mp (hgr_eq ▸ (hlam Bv hBv).1.1.1 hxBv)).1
          exact Finset.mem_inter.mpr ⟨hxBv, Finset.mem_erase.mpr ⟨hxd₀, hx_in⟩⟩
      have hle := Finset.card_le_card h2
      rw [Finset.card_pair hxv.symm, hBexact Bv hBv _ hfx] at hle
      omega
    have hNA_ne : NA.edges.Nonempty := ⟨insert d₀ (hx_edge.erase d₀), hsurv_r _ hfx hv_nfx⟩
    have hNA_nempty : ∅ ∉ NA.edges := fun hem => by
      have := hNA_card_ge ∅ hem; simp at this; omega
    -- Also pick e* ∈ N₀.edges avoiding vStar
    have hex_eStar : ∃ eStar ∈ N₀.edges, vStar ∉ eStar := by
      by_contra h
      push Not at h
      exact hvStar_nU₁ (Finset.mem_filter.mpr ⟨hvStarW, h⟩)
    rcases hex_eStar with ⟨eStar, heStar, hv_neStar⟩
    -- Apply Lemma 2.2(1) to NA
    have hone_NA : NA.IsRCover r (fun _ => 1) := Clutter.isRCover_const_one hNA_card_ge
    rcases (hL22 NA hNA_ne hNA_nempty r (by omega)).1.mp hNA_ideal (fun _ => 1) hone_NA with
      ⟨_, Cset, μ, hμ, hsum_μ, hdom_μ⟩
    have hdom_NA : ∀ v ∈ NA.ground,
        (∑ C ∈ Cset, if v ∈ C then μ C else 0) ≤ ((1 : ℕ) : ℝ) / (r : ℝ) := by
      intro v hv; simpa [hv] using hdom_μ v hv
    have hfx_tight : ∑ _v ∈ insert d₀ (hx_edge.erase d₀), (1 : ℕ) = r := by
      have ⟨_, hfcard, _, hd₀_nf⟩ := linkClutter_mem_contract (by omega) hmin hfx
      rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_insert_of_notMem hd₀_nf, hfcard]
      omega
    have hsat_d₀ := (Clutter.packing_tight_edge (by omega : 1 ≤ r) hμ hsum_μ hdom_NA
      (hsurv_r _ hfx hv_nfx) hfx_tight).2 d₀ (Finset.mem_insert_self _ _)
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hex_Cd₀ : ∃ C ∈ Cset, d₀ ∈ C := by
      by_contra h
      push Not at h
      have h0 : (∑ C ∈ Cset, if d₀ ∈ C then μ C else 0) = 0 :=
        Finset.sum_eq_zero fun C hC => if_neg (h C hC)
      rw [h0] at hsat_d₀
      have : (0 : ℝ) < 1 / (r : ℝ) := by positivity
      linarith
    rcases hex_Cd₀ with ⟨C, hC, hd₀C⟩
    -- eStar \ A contains an edge of NA, hit by C at some w* ∈ W \ (A ∪ {vStar})
    have heStar_del : eStar ∈ (N.delete {vStar}).edges :=
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heStar).1,
        Finset.disjoint_singleton_right.mpr hv_neStar⟩
    rcases Clutter.exists_minimalize_subset (S := (N.delete {vStar}).edges.image (fun t => t \ A))
      (Finset.mem_image.mpr ⟨eStar, heStar_del, rfl⟩) with ⟨eSub, heSub_NA, heSub_sub⟩
    rcases (hμ C hC).1.1.2 eSub heSub_NA with ⟨wStar, hwStar⟩
    rw [Finset.mem_inter] at hwStar
    have hwStar_sdiff : wStar ∈ eStar \ A := heSub_sub hwStar.2
    have hwStar_eStar : wStar ∈ eStar := (Finset.mem_sdiff.mp hwStar_sdiff).1
    have hwStar_nA : wStar ∉ A := (Finset.mem_sdiff.mp hwStar_sdiff).2
    have hwStar_ne_d₀ : wStar ≠ d₀ := fun h =>
      Finset.disjoint_singleton_right.mp (Finset.mem_filter.mp heStar).2 (h ▸ hwStar_eStar)
    have hwStar_ne_v : wStar ≠ vStar := fun h => hv_neStar (h ▸ hwStar_eStar)
    have hwStarG : wStar ∈ N.ground :=
      N.subset_ground eStar (Finset.mem_filter.mp heStar).1 hwStar_eStar
    have hwStarW : wStar ∈ W := Finset.mem_erase.mpr ⟨hwStar_ne_d₀, hwStarG⟩
    -- Show linkStar wStar ⊆ linkStar vStar
    have hstar_wv : N.linkStar d₀ wStar ⊆ N.linkStar d₀ vStar := by
      intro f hf
      rcases Finset.mem_filter.mp hf with ⟨hfH, hwf⟩
      refine Finset.mem_filter.mpr ⟨hfH, ?_⟩
      by_contra hv_nf
      have hins_NA := hsurv_r f hfH hv_nf
      have hins_tight : ∑ _v ∈ insert d₀ f, (1 : ℕ) = r := by
        have ⟨_, hfcard, _, hd₀_nf⟩ := linkClutter_mem_contract (by omega) hmin hfH
        simp [Finset.card_insert_of_notMem hd₀_nf, hfcard]; omega
      have hcard1 := (Clutter.packing_tight_edge (by omega : 1 ≤ r) hμ hsum_μ hdom_NA
        hins_NA hins_tight).1 C hC
      have h2 : ({d₀, wStar} : Finset α) ⊆ C ∩ insert d₀ f := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact Finset.mem_inter.mpr ⟨hd₀C, Finset.mem_insert_self _ _⟩
        · rw [Finset.mem_singleton.mp hy']
          exact Finset.mem_inter.mpr ⟨hwStar.1, Finset.mem_insert_of_mem hwf⟩
      have hle := Finset.card_le_card h2
      rw [Finset.card_pair hwStar_ne_d₀.symm, hcard1] at hle
      omega
    -- z wStar + δ ≤ z vStar
    have hcov_lw : (N.linkClutter wStar).IsCover {vStar} := by
      refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hwStar_ne_v.symm, hvStarG⟩), ?_⟩
      intro g hg
      rcases Finset.mem_image.mp hg with ⟨h, hh, rfl⟩
      rcases Finset.mem_filter.mp hh with ⟨hhmin, hwh⟩
      have hd₀h := hapex h hhmin
      have hf : h.erase d₀ ∈ N.linkStar d₀ wStar :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨h, Finset.mem_filter.mpr ⟨hhmin, hd₀h⟩, rfl⟩,
          Finset.mem_erase.mpr ⟨hwStar_ne_d₀, hwh⟩⟩
      have hvf : vStar ∈ h.erase d₀ := (Finset.mem_filter.mp (hstar_wv hf)).2
      exact ⟨vStar, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self vStar,
        Finset.mem_erase.mpr ⟨hwStar_ne_v.symm, Finset.mem_of_mem_erase hvf⟩⟩⟩
    have hzw : z wStar + δ ≤ z vStar := by
      have := hlink_floor wStar hwStarG {vStar} hcov_lw
      simpa using this
    by_cases hwU₁ : wStar ∈ U₁
    · exact hwStar_nA (Finset.mem_filter.mpr ⟨hwU₁, hstar_wv⟩)
    · have hwX : wStar ∈ X := Finset.mem_sdiff.mpr ⟨hwStarW, hwU₁⟩
      have hsink_sub : N.sinkSet d₀ wStar ⊆ A := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huU, hsu⟩
        exact Finset.mem_filter.mpr ⟨huU, Finset.Subset.trans hsu hstar_wv⟩
      have hwBad : wStar ∈ Sbad := Finset.mem_filter.mpr
        ⟨hwX, le_trans (Finset.card_le_card hsink_sub) hA_le⟩
      have hmin_v := hvStar_min wStar hwBad
      linarith
  -- |N_G(u)| ≤ r - 2 for all u ∈ U₁
  have hNG_le : ∀ u ∈ U₁, (N.sinkNeighbors d₀ u).card ≤ r - 2 := by
    intro u hu
    have huW : u ∈ W := (Finset.mem_filter.mp hu).1
    have huG : u ∈ N.ground := Finset.mem_of_mem_erase huW
    have hud₀ : u ≠ d₀ := (Finset.mem_erase.mp huW).1
    rcases hcovmin u huG with ⟨h, hhmin, huh⟩
    have hf : h.erase d₀ ∈ N.linkStar d₀ u :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨h, Finset.mem_filter.mpr ⟨hhmin, hapex h hhmin⟩, rfl⟩,
        Finset.mem_erase.mpr ⟨hud₀, huh⟩⟩
    have hsub : N.sinkNeighbors d₀ u ⊆ (h.erase d₀).erase u := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvX, huv⟩
      have hvu : v ≠ u := fun heq => (Finset.mem_sdiff.mp hvX).2 (heq ▸ hu)
      have hstar := (Finset.mem_filter.mp huv).2
      exact Finset.mem_erase.mpr ⟨hvu, (Finset.mem_filter.mp (hstar hf)).2⟩
    have hfcard : (h.erase d₀).card = r - 1 :=
      (linkClutter_mem_contract (by omega) hmin (Finset.mem_filter.mp hf).1).2.1
    have hu_in_f : u ∈ h.erase d₀ := (Finset.mem_filter.mp hf).2
    calc (N.sinkNeighbors d₀ u).card ≤ ((h.erase d₀).erase u).card := Finset.card_le_card hsub
      _ = r - 2 := by rw [Finset.card_erase_of_mem hu_in_f, hfcard]; omega
  -- Bipartite double count: (Δ + 1)|W| ≤ (r + Δ - 1)|U₁|
  have hbip_eq : ∑ v ∈ X, (N.sinkSet d₀ v).card = ∑ u ∈ U₁, (N.sinkNeighbors d₀ u).card := by
    calc ∑ v ∈ X, (N.sinkSet d₀ v).card
        = ∑ v ∈ X, ∑ u ∈ U₁, if u ∈ N.sinkSet d₀ v then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1; ext u; simp only [Finset.mem_filter]
          exact ⟨fun h => ⟨(Finset.mem_filter.mp h).1, h⟩, fun h => h.2⟩
      _ = ∑ u ∈ U₁, ∑ v ∈ X, if u ∈ N.sinkSet d₀ v then 1 else 0 := Finset.sum_comm
      _ = ∑ u ∈ U₁, (N.sinkNeighbors d₀ u).card := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          rfl
  have hX_card : X.card + U₁.card = W.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hrank_ineq : (Δ + 1) * W.card ≤ (r + Δ - 1) * U₁.card := by
    have hlo : (Δ + 1) * X.card ≤ ∑ v ∈ X, (N.sinkSet d₀ v).card := by
      calc (Δ + 1) * X.card = ∑ _v ∈ X, (Δ + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ X, (N.sinkSet d₀ v).card := Finset.sum_le_sum fun v hv => hsink_ge v hv
    have hhi : ∑ u ∈ U₁, (N.sinkNeighbors d₀ u).card ≤ (r - 2) * U₁.card := by
      calc ∑ u ∈ U₁, (N.sinkNeighbors d₀ u).card
          ≤ ∑ _u ∈ U₁, (r - 2) := Finset.sum_le_sum fun u hu => hNG_le u hu
        _ = (r - 2) * U₁.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hmid : (Δ + 1) * X.card ≤ (r - 2) * U₁.card := by omega
    -- Add (Δ + 1) * U₁.card to both sides
    have hadd : (Δ + 1) * X.card + (Δ + 1) * U₁.card ≤ (r - 2) * U₁.card + (Δ + 1) * U₁.card :=
      Nat.add_le_add_right hmid _
    have hlhs : (Δ + 1) * X.card + (Δ + 1) * U₁.card = (Δ + 1) * W.card := by
      rw [← mul_add, hX_card]
    have hrhs : (r - 2) * U₁.card + (Δ + 1) * U₁.card = (r + Δ - 1) * U₁.card := by
      rw [← add_mul]; congr 1; omega
    omega
  have hr_quad : (Δ + 1) ^ 2 + 2 ≤ r := by
    have h1 : (Δ + 1) * ((r - 1) * (Δ + 2)) ≤ (r + Δ - 1) * (r - 1) :=
      calc (Δ + 1) * ((r - 1) * (Δ + 2))
          ≤ (Δ + 1) * W.card := Nat.mul_le_mul_left _ hW_ge_Δ
        _ ≤ (r + Δ - 1) * U₁.card := hrank_ineq
        _ ≤ (r + Δ - 1) * (r - 1) := Nat.mul_le_mul_left _ hU₁_le
    have h2 : (Δ + 1) * (Δ + 2) * (r - 1) ≤ (r + Δ - 1) * (r - 1) := by
      linarith
    have h3 : (Δ + 1) * (Δ + 2) ≤ r + Δ - 1 :=
      Nat.le_of_mul_le_mul_right h2 (by omega : 0 < r - 1)
    have h4 : (Δ + 1) * (Δ + 2) + 1 ≤ r + Δ := by omega
    nlinarith
  have hr6 : 6 ≤ r := by nlinarith
  have hnext_sqrt : N.nextEdgeSize ≤ r + Nat.sqrt (r - 2) - 1 := by
    have hsq1 : (Δ + 1) * (Δ + 1) ≤ r - 2 := by
      have hsq_eq : (Δ + 1) * (Δ + 1) = (Δ + 1) ^ 2 := by ring
      omega
    have hsq : Δ + 1 ≤ Nat.sqrt (r - 2) := Nat.le_sqrt.mpr hsq1
    omega
  -- (4) Block cap & order ceiling
  have hblock_cap : ∀ B ∈ Bset,
      (Δ + 1) * B.card ≤ U₁.card + Δ * (B ∩ U₁).card ∧
      B.card ≤ (r + Δ - 1) / (Δ + 1) := by
    intro B hB
    have h1 : (Δ + 1) * (B \ U₁).card ≤ (U₁ \ B).card := by
      have hbi : ((B \ U₁).biUnion (fun v => N.sinkSet d₀ v)).card =
          ∑ v ∈ B \ U₁, (N.sinkSet d₀ v).card :=
        Finset.card_biUnion (fun v₁ hv₁ v₂ hv₂ hne =>
          (hsink_disj B hB).2 ((Finset.coe_sdiff B U₁).symm ▸ Finset.mem_coe.mpr hv₁)
            ((Finset.coe_sdiff B U₁).symm ▸ Finset.mem_coe.mpr hv₂) hne)
      have hsub : (B \ U₁).biUnion (fun v => N.sinkSet d₀ v) ⊆ U₁ \ B := by
        intro u hu
        rcases Finset.mem_biUnion.mp hu with ⟨v, hv, huv⟩
        exact (hsink_disj B hB).1 v hv huv
      have hlo : (Δ + 1) * (B \ U₁).card ≤ ∑ v ∈ B \ U₁, (N.sinkSet d₀ v).card := by
        calc (Δ + 1) * (B \ U₁).card
            = ∑ _v ∈ B \ U₁, (Δ + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ v ∈ B \ U₁, (N.sinkSet d₀ v).card := by
              refine Finset.sum_le_sum fun v hv => hsink_ge v ?_
              exact Finset.mem_sdiff.mpr
                ⟨hgr_eq ▸ (hlam B hB).1.1.1 (Finset.mem_sdiff.mp hv).1, (Finset.mem_sdiff.mp hv).2⟩
      have hhi := Finset.card_le_card hsub
      omega
    have haddB := Finset.card_sdiff_add_card_inter B U₁
    have haddU := Finset.card_sdiff_add_card_inter U₁ B
    rw [Finset.inter_comm] at haddU
    have hcap1 : (Δ + 1) * B.card ≤ U₁.card + Δ * (B ∩ U₁).card := by nlinarith
    have hcap2 : B.card ≤ (r + Δ - 1) / (Δ + 1) := by
      refine (Nat.le_div_iff_mul_le (by omega : 0 < Δ + 1)).mpr ?_
      have hBU := hB_U₁ B hB
      have hmul : B.card * (Δ + 1) = (Δ + 1) * B.card := Nat.mul_comm _ _
      have hrhs : U₁.card + Δ * (B ∩ U₁).card ≤ r + Δ - 1 := by
        have hΔm : Δ * (B ∩ U₁).card ≤ Δ := by
          calc Δ * (B ∩ U₁).card ≤ Δ * 1 := Nat.mul_le_mul_left Δ hBU
            _ = Δ := Nat.mul_one Δ
        omega
      omega
    exact ⟨hcap1, hcap2⟩
  have hU₁_dich : U₁.card = r - 1 ∨ (Δ + 1) * (Δ + 2) ≤ U₁.card := by
    by_cases heq : U₁.card = r - 1
    · exact Or.inl heq
    · right
      have hlt : U₁.card < r - 1 := by omega
      have hex_B0 : ∃ B₀ ∈ Bset, (B₀ ∩ U₁).card = 0 := by
        by_contra h
        push Not at h
        have hU₁_subW : U₁ ⊆ W := Finset.filter_subset _ _
        have hdc : (U₁.card : ℝ) / ((r : ℝ) - 1) = ∑ B ∈ Bset, lam B * ((B ∩ U₁).card : ℝ) := by
          calc (U₁.card : ℝ) / ((r : ℝ) - 1)
              = ∑ _u ∈ U₁, (1 / ((r : ℝ) - 1)) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
            _ = ∑ u ∈ U₁, (∑ B ∈ Bset, if u ∈ B then lam B else 0) :=
                Finset.sum_congr rfl fun u hu => (hdeg_W u (hU₁_subW hu)).symm
            _ = ∑ B ∈ Bset, ∑ u ∈ U₁, if u ∈ B then lam B else 0 := Finset.sum_comm
            _ = ∑ B ∈ Bset, lam B * ((B ∩ U₁).card : ℝ) := by
                refine Finset.sum_congr rfl fun B _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
                congr 2; congr 1; ext u; simp [Finset.mem_inter, and_comm]
        have hge1 : (1 : ℝ) ≤ ∑ B ∈ Bset, lam B * ((B ∩ U₁).card : ℝ) := by
          calc (1 : ℝ) = ∑ B ∈ Bset, lam B * 1 := by simpa using hsum_lam.symm
            _ ≤ ∑ B ∈ Bset, lam B * ((B ∩ U₁).card : ℝ) := by
                refine Finset.sum_le_sum fun B hB => ?_
                have hpos : 1 ≤ (B ∩ U₁).card := Nat.pos_of_ne_zero (h B hB)
                have h1 : (1 : ℝ) ≤ ((B ∩ U₁).card : ℝ) := by exact_mod_cast hpos
                exact mul_le_mul_of_nonneg_left h1 (le_of_lt (hlam B hB).2)
        rw [← hdc] at hge1
        have hge2 : ((r - 1 : ℕ) : ℝ) ≤ (U₁.card : ℝ) := by
          rw [hrm1_cast]
          exact (le_div_iff₀ hrm1_pos).mp hge1 |>.trans_eq (by ring) |> le_of_eq_of_le (by ring)
        have hge3 : r - 1 ≤ U₁.card := by exact_mod_cast hge2
        omega
      rcases hex_B0 with ⟨B₀, hB₀, hB₀_zero⟩
      have hcap := (hblock_cap B₀ hB₀).1
      rw [hB₀_zero, mul_zero, add_zero] at hcap
      have hB₀_ge := (hBcard_ge B₀ hB₀).1
      nlinarith
  have hceil1 : N.ground.card ≤ (r - 1) * ((r + Δ - 1) / (Δ + 1)) + 1 := by
    set M := (r + Δ - 1) / (Δ + 1)
    have hsum_le : ∑ B ∈ Bset, lam B * (B.card : ℝ) ≤ (M : ℝ) := by
      calc ∑ B ∈ Bset, lam B * (B.card : ℝ)
          ≤ ∑ B ∈ Bset, lam B * (M : ℝ) := by
            refine Finset.sum_le_sum fun B hB => ?_
            have hle : (B.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast (hblock_cap B hB).2
            exact mul_le_mul_of_nonneg_left hle (le_of_lt (hlam B hB).2)
        _ = (M : ℝ) := by rw [← Finset.sum_mul, hsum_lam, one_mul]
    rw [← hW_dc] at hsum_le
    have hW_le : (W.card : ℝ) ≤ ((r - 1 : ℕ) : ℝ) * (M : ℝ) := by
      rw [hrm1_cast]
      have := (div_le_iff₀ hrm1_pos).mp hsum_le
      linarith
    have hW_le_nat : W.card ≤ (r - 1) * M := by exact_mod_cast hW_le
    omega
  have hdiv_le : (r + Δ - 1) / (Δ + 1) ≤ r / 2 := by
    refine (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr ?_
    set q := (r + Δ - 1) / (Δ + 1)
    have h1 : q * (Δ + 1) ≤ r + Δ - 1 := Nat.div_mul_le_self _ _
    by_cases hq0 : q = 0
    · omega
    · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
      have h2 : q * 2 + (Δ - 1) * q = q * (Δ + 1) := by
        have : 2 + (Δ - 1) = Δ + 1 := by omega
        calc q * 2 + (Δ - 1) * q = q * (2 + (Δ - 1)) := by ring
          _ = q * (Δ + 1) := by rw [this]
      have h3 : Δ - 1 ≤ (Δ - 1) * q := Nat.le_mul_of_pos_right _ hq1
      omega
  have hceil2 : N.ground.card ≤ (r - 1) * (r / 2) + 1 :=
    le_trans hceil1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hdiv_le) 1)
  refine ⟨hN₀_ne, hΔ1, hnext_eq, Bset, lam, hlam, hsum_lam, hdeg_W, hBexact, hBcard_ge,
    hW_ge_Δ, hW_ge_3, hN_ge, hU₁_ne, hN₀_tau, hB_U₁, hB_le_U₁, hU₁_le, hsink_ge, hNG_le,
    hrank_ineq, hr_quad, hr6, hnext_sqrt, ?_, hU₁_dich, hceil1, hceil2⟩
  intro B hB
  exact ⟨(hsink_disj B hB).1, (hsink_disj B hB).2, (hblock_cap B hB).1, (hblock_cap B hB).2⟩

/-! ### Lemma 4.2 (`lem:tau-MU1-bound`) -/

set_option maxHeartbeats 800000 in
/-- Lemma 4.2 (`lem:tau-MU1-bound`): Contraction-deletion cover ceiling and zero
`(r - 1)`-partitions for `r ≥ 6`. -/
theorem lemma_4_2_proved (hL22 : Lemma22Poly α) (hL23Jk : Lemma23Jk)
    (hL24 : Lemma24BasicMM α)
    (r : ℕ) (hr : 6 ≤ r) (N : Clutter α)
    (hmm : N.IsMinorMinimalNonRIdeal r) (hmin : N.minEdgeSize = r)
    (d₀ : α) (hd₀ : d₀ ∈ N.ground) (hapex : ∀ h ∈ N.minEdges, d₀ ∈ h)
    (z : α → ℝ) (hz : z ∈ N.blocker.coveringPolyhedron)
    (hgap : (∑ v ∈ N.ground, z v) < (r : ℝ))
    (vStar : α) (hvStar : vStar ∈ N.ground.erase d₀ \ N.commonApexU1 d₀)
    (hvMin : ∀ w ∈ N.ground.erase d₀ \ N.commonApexU1 d₀, z vStar ≤ z w) :
    let W := N.ground.erase d₀
    let Hlink := N.linkClutter d₀
    let N₀ := N.delete {d₀}
    let U₁ := N.commonApexU1 d₀
    let Δ := N.nextEdgeSize - r
    let Hv := Hlink.edges.filter (fun f => vStar ∉ f)
    let Zv := (W.erase vStar).filter (fun w => ∀ f ∈ Hv, w ∉ f)
    Zv = N.sinkSet d₀ vStar ∧
    (∀ x ∈ W, ∃ f ∈ Hv, x ∉ f) ∧
    ((N₀.contract U₁).delete {vStar}).tau ≤ (W.card - 2 * r + Δ + 2) / (Δ + 1) ∧
    (Δ = 1 → N.ground.card = 3 * r - 2 →
      ((N₀.contract U₁).delete {vStar}).tau ≤ r / 2 ∧
      (N₀.contract U₁).tau ≤ r / 2 + 1 ∧
      (U₁.card = r - 1 →
        ¬ ∃ P : Fin (r - 1) → Finset α,
          (∀ i, (N.contract {d₀}).IsMinCover (P i)) ∧
          (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
          Finset.univ.biUnion P = W)) := by
  dsimp only
  set W := N.ground.erase d₀
  set Hlink := N.linkClutter d₀
  set N₀ := N.delete {d₀}
  set U₁ := N.commonApexU1 d₀
  set X := W \ U₁
  set Δ := N.nextEdgeSize - r
  set Hv := Hlink.edges.filter (fun f => vStar ∉ f)
  set Zv := (W.erase vStar).filter (fun w => ∀ f ∈ Hv, w ∉ f)
  have hr3 : 3 ≤ r := by omega
  have h41 := theorem_4_1_proved hL22 hL23Jk hL24 r hr3 N hmm hmin d₀ hd₀ hapex
  rcases h41 with ⟨hN₀_ne, hΔ1, hnext_eq, Bset, lam, hlam, hsum_lam, hdeg_W, hBexact, hBcard_ge,
    hW_ge_Δ, hW_ge_3, hN_ge, hU₁_ne, hN₀_tau, hB_U₁, hB_le_U₁, hU₁_le, hsink_ge, hNG_le,
    hrank_ineq, hr_quad, _, hnext_sqrt, hB_disj, hU₁_dich, hceil1, hceil2⟩
  have ⟨hδpos, hzpos, hcovmin, hlink_floor, _, hcomp_wit⟩ :=
    mm_witness_props_of_gap hL24 hr3 hmm hmin hz hgap
  set δ : ℝ := (r : ℝ) - ∑ v ∈ N.ground, z v
  have hvStarW : vStar ∈ W := (Finset.mem_sdiff.mp hvStar).1
  have hvStar_nU₁ : vStar ∉ U₁ := (Finset.mem_sdiff.mp hvStar).2
  have hvStarG : vStar ∈ N.ground := Finset.mem_of_mem_erase hvStarW
  have hvStar_ne_d₀ : vStar ≠ d₀ := (Finset.mem_erase.mp hvStarW).1
  -- Show Zv = Sig(vStar)
  have hZv_eq : Zv = N.sinkSet d₀ vStar := by
    ext w
    simp only [Zv, Clutter.sinkSet, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hw_nev, hwW⟩, havoid⟩
      have hstar : N.linkStar d₀ w ⊆ N.linkStar d₀ vStar := by
        intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfH, hwf⟩
        refine Finset.mem_filter.mpr ⟨hfH, ?_⟩
        by_contra hv_nf
        exact havoid f (Finset.mem_filter.mpr ⟨hfH, hv_nf⟩) hwf
      by_cases hwU₁ : w ∈ U₁
      · exact ⟨hwU₁, hstar⟩
      · exfalso
        have hwG : w ∈ N.ground := Finset.mem_of_mem_erase hwW
        have hwd₀ : w ≠ d₀ := (Finset.mem_erase.mp hwW).1
        have hcov_lw : (N.linkClutter w).IsCover {vStar} := by
          refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hw_nev.symm, hvStarG⟩), ?_⟩
          intro g hg
          rcases Finset.mem_image.mp hg with ⟨h, hh, rfl⟩
          rcases Finset.mem_filter.mp hh with ⟨hhmin, hwh⟩
          have hf : h.erase d₀ ∈ N.linkStar d₀ w :=
            Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨h, Finset.mem_filter.mpr ⟨hhmin, hapex h hhmin⟩, rfl⟩,
              Finset.mem_erase.mpr ⟨hwd₀, hwh⟩⟩
          have hvf : vStar ∈ h.erase d₀ := (Finset.mem_filter.mp (hstar hf)).2
          exact ⟨vStar, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self vStar,
            Finset.mem_erase.mpr ⟨hw_nev.symm, Finset.mem_of_mem_erase hvf⟩⟩⟩
        have hzw := hlink_floor w hwG {vStar} hcov_lw
        simp at hzw
        have hmin_w := hvMin w (Finset.mem_sdiff.mpr ⟨hwW, hwU₁⟩)
        linarith
    · rintro ⟨hwU₁, hstar⟩
      have hwW : w ∈ W := (Finset.mem_filter.mp hwU₁).1
      have hw_nev : w ≠ vStar := fun h => hvStar_nU₁ (h ▸ hwU₁)
      refine ⟨⟨hw_nev, hwW⟩, ?_⟩
      intro f hf hwf
      rcases Finset.mem_filter.mp hf with ⟨hfH, hv_nf⟩
      exact hv_nf (Finset.mem_filter.mp (hstar (Finset.mem_filter.mpr ⟨hfH, hwf⟩))).2
  -- (1a) Empty intersection of H_{v*}
  have hinter_empty : ∀ x ∈ W, ∃ f ∈ Hv, x ∉ f := by
    intro x hxW
    by_contra h
    push Not at h
    -- Pick B ∈ Bset containing x
    have hex_Bx : ∃ B ∈ Bset, x ∈ B := by
      by_contra hnone
      push Not at hnone
      have h0 : (∑ B ∈ Bset, if x ∈ B then lam B else 0) = 0 :=
        Finset.sum_eq_zero fun B hB => if_neg (hnone B hB)
      rw [hdeg_W x hxW] at h0
      have hrpos : (0 : ℝ) < (r : ℝ) - 1 := by
        have : (6 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        linarith
      have : (0 : ℝ) < 1 / ((r : ℝ) - 1) := by positivity
      linarith
    rcases hex_Bx with ⟨B, hB, hxB⟩
    have hgr_eq : (N.contract {d₀}).ground = W := by
      ext y; simp [Clutter.contract, W, and_comm]
    have hBW : B ⊆ W := hgr_eq ▸ (hlam B hB).1.1.1
    -- Every w ∈ B.erase x avoids all f ∈ Hv, so w ∈ insert vStar Zv = insert vStar (Sig(vStar))
    have hBer_sub : B.erase x ⊆ insert vStar (N.sinkSet d₀ vStar) := by
      intro w hw
      have hwB : w ∈ B := Finset.mem_of_mem_erase hw
      have hwx : w ≠ x := (Finset.mem_erase.mp hw).1
      by_cases hwv : w = vStar
      · exact Finset.mem_insert.mpr (Or.inl hwv)
      · refine Finset.mem_insert.mpr (Or.inr ?_)
        rw [← hZv_eq]
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwv, hBW hwB⟩, ?_⟩
        intro f hf hwf
        have hxf : x ∈ f := h f hf
        have h2 : ({w, x} : Finset α) ⊆ B ∩ f := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact Finset.mem_inter.mpr ⟨hwB, hwf⟩
          · rw [Finset.mem_singleton.mp hy']
            exact Finset.mem_inter.mpr ⟨hxB, hxf⟩
        have hle := Finset.card_le_card h2
        rw [Finset.card_pair hwx, hBexact B hB f (Finset.mem_filter.mp hf).1] at hle
        omega
    have hB3 := (hBcard_ge B hB).2
    by_cases hvB : vStar ∈ B
    · have hex_w : ∃ w ∈ (B.erase x).erase vStar, True := by
        have hc1 : (B.erase x).card = B.card - 1 := Finset.card_erase_of_mem hxB
        have hc2 : ((B.erase x).erase vStar).card ≥ B.card - 2 := by
          by_cases hxv : vStar = x
          · rw [Finset.erase_eq_of_notMem (by simp [hxv]), hc1]; omega
          · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxv, hvB⟩), hc1]; omega
        rcases Finset.card_pos.mp (by omega : 0 < ((B.erase x).erase vStar).card) with ⟨w, hw⟩
        exact ⟨w, hw, trivial⟩
      rcases hex_w with ⟨w, hw, _⟩
      have hwv : w ≠ vStar := (Finset.mem_erase.mp hw).1
      have hwB : w ∈ B := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
      have hw_sink : w ∈ N.sinkSet d₀ vStar := by
        have hmem := hBer_sub (Finset.mem_of_mem_erase hw)
        rcases Finset.mem_insert.mp hmem with rfl | hs
        · exact False.elim (hwv rfl)
        · exact hs
      have hwG : w ∈ N.ground := Finset.mem_of_mem_erase (hBW hwB)
      have hwd₀ : w ≠ d₀ := (Finset.mem_erase.mp (hBW hwB)).1
      rcases hcovmin w hwG with ⟨h, hhmin, hwh⟩
      have hf : h.erase d₀ ∈ N.linkStar d₀ w :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨h, Finset.mem_filter.mpr ⟨hhmin, hapex h hhmin⟩, rfl⟩,
          Finset.mem_erase.mpr ⟨hwd₀, hwh⟩⟩
      have hvf : vStar ∈ h.erase d₀ := (Finset.mem_filter.mp ((Finset.mem_filter.mp hw_sink).2 hf)).2
      have hwf : w ∈ h.erase d₀ := (Finset.mem_filter.mp hf).2
      have h2 : ({w, vStar} : Finset α) ⊆ B ∩ h.erase d₀ := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact Finset.mem_inter.mpr ⟨hwB, hwf⟩
        · rw [Finset.mem_singleton.mp hy']
          exact Finset.mem_inter.mpr ⟨hvB, hvf⟩
      have hle := Finset.card_le_card h2
      rw [Finset.card_pair hwv, hBexact B hB _ (Finset.mem_filter.mp hf).1] at hle
      omega
    · have hsubU₁ : B.erase x ⊆ B ∩ U₁ := by
        intro w hw
        have hmem := hBer_sub hw
        rcases Finset.mem_insert.mp hmem with rfl | hs
        · exact False.elim (hvB (Finset.mem_of_mem_erase hw))
        · exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hw, (Finset.mem_filter.mp hs).1⟩
      have hle := Finset.card_le_card hsubU₁
      rw [Finset.card_erase_of_mem hxB] at hle
      have hBU : (B ∩ U₁).card ≤ 1 := hB_U₁ B hB
      omega
  -- (1b) Cover ceiling on M' := (N₀.contract U₁).delete {vStar}
  set M' := (N₀.contract U₁).delete {vStar}
  set t := M'.tau
  have hM'_nempty : ∅ ∉ M'.edges := by
    intro hem
    rcases Finset.mem_filter.mp hem with ⟨hem1, _⟩
    rcases (Clutter.mem_minimalize.mp hem1).1 |> Finset.mem_image.mp with ⟨e, heN₀, he_eq⟩
    have heE : e ∈ N.edges := (Finset.mem_filter.mp heN₀).1
    have hd₀_ne : d₀ ∉ e := Finset.disjoint_singleton_right.mp (Finset.mem_filter.mp heN₀).2
    have hcard_ge : r ≤ e.card := hmin ▸ Clutter.minEdgeSize_le_card heE
    have hsub : e ⊆ U₁ := Finset.sdiff_eq_empty_iff_subset.mp he_eq
    have hle := Finset.card_le_card hsub
    have hU₁_le' : U₁.card ≤ r - 1 := hU₁_le
    omega
  have ht_bound : t ≤ (W.card - 2 * r + Δ + 2) / (Δ + 1) := by
    by_cases ht2 : t ≤ 2
    · refine (Nat.le_div_iff_mul_le (by omega : 0 < Δ + 1)).mpr ?_
      have hW_ge_Δ' : (r - 1) * (Δ + 2) ≤ W.card := hW_ge_Δ
      have hΔ1' : 1 ≤ Δ := hΔ1
      have hmul_r : (r - 1) * (Δ + 2) + (Δ + 2) = r * (Δ + 2) := by
        rw [← Nat.succ_mul]; congr 1; omega
      have hge1 : 2 * r ≤ W.card := by nlinarith
      have hmul_le : 2 * (Δ + 1) + 2 * r ≤ W.card + Δ + 2 := by nlinarith
      have ht_mul : t * (Δ + 1) ≤ 2 * (Δ + 1) := Nat.mul_le_mul_right _ ht2
      omega
    · push Not at ht2
      -- 3 ≤ t
      have hSigge : Δ + 1 ≤ (N.sinkSet d₀ vStar).card := hsink_ge vStar hvStar
      rcases Finset.exists_subset_card_eq (by omega : Δ ≤ (N.sinkSet d₀ vStar).card) with
        ⟨A, hA_subSig, hA_card⟩
      have hA_subU₁ : A ⊆ U₁ := Finset.Subset.trans hA_subSig (Finset.filter_subset _ _)
      have hA_subW : A ⊆ W := Finset.Subset.trans hA_subU₁ (Finset.filter_subset _ _)
      have hA_subG : A ⊆ N.ground := Finset.Subset.trans hA_subW (Finset.erase_subset _ _)
      have hdisj_vA : Disjoint ({vStar} : Finset α) A := by
        rw [Finset.disjoint_singleton_left]; exact fun h => hvStar_nU₁ (hA_subU₁ h)
      let R := N.minor {vStar} A
      have hR_ideal : R.IsRIdeal r :=
        hmm.2 {vStar} A (Finset.singleton_subset_iff.mpr hvStarG) hA_subG hdisj_vA (by simp)
      have hR_card_ge : ∀ e ∈ R.edges, r ≤ e.card := by
        intro e he
        rcases (Clutter.mem_minimalize.mp he).1 |> Finset.mem_image.mp with ⟨g, hgdel, rfl⟩
        rcases Finset.mem_filter.mp hgdel with ⟨hgE, hgv⟩
        have hv_ng : vStar ∉ g := Finset.disjoint_singleton_right.mp hgv
        by_cases hgr : g.card = r
        · have hgmin : g ∈ N.minEdges := Finset.mem_filter.mpr ⟨hgE, by rw [hmin, hgr]⟩
          have hdisj_gA : Disjoint g A := by
            rw [Finset.disjoint_left]
            intro a hag haA
            have hstar := (Finset.mem_filter.mp (hA_subSig haA)).2
            have had₀ : a ≠ d₀ := (Finset.mem_erase.mp (hA_subW haA)).1
            have hf : g.erase d₀ ∈ N.linkStar d₀ a :=
              Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨hgmin, hapex g hgmin⟩, rfl⟩,
                Finset.mem_erase.mpr ⟨had₀, hag⟩⟩
            exact hv_ng (Finset.mem_of_mem_erase (Finset.mem_filter.mp (hstar hf)).2)
          rw [Finset.sdiff_eq_self_of_disjoint hdisj_gA, hgr]
        · have hgt : N.minEdgeSize < g.card := by
            have := Clutter.minEdgeSize_le_card hgE; omega
          have hge_next : N.nextEdgeSize ≤ g.card := by
            unfold Clutter.nextEdgeSize
            have hne_l : (N.edges.filter (fun e => N.minEdgeSize < e.card)).Nonempty :=
              ⟨g, Finset.mem_filter.mpr ⟨hgE, hgt⟩⟩
            rw [dif_pos hne_l]
            exact Finset.min'_le _ _ (Finset.mem_image_of_mem Finset.card (Finset.mem_filter.mpr ⟨hgE, hgt⟩))
          have hle := Finset.le_card_sdiff A g
          omega
      have hsurv_r : ∀ f ∈ Hv, insert d₀ f ∈ R.edges := by
        intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfH, hv_nf⟩
        have ⟨_, hfcard, hmin_ins, hd₀_nf⟩ := linkClutter_mem_contract (by omega) hmin hfH
        have hinsE : insert d₀ f ∈ N.edges := (Finset.mem_filter.mp hmin_ins).1
        have hdisj_v : Disjoint (insert d₀ f) {vStar} := by
          rw [Finset.disjoint_singleton_right]; simp [Finset.mem_insert, hvStar_ne_d₀, hv_nf]
        have hdisj_A : Disjoint (insert d₀ f) A := by
          rw [Finset.disjoint_left]
          intro a ha haA
          rcases Finset.mem_insert.mp ha with rfl | haf
          · exact (Finset.mem_erase.mp (hA_subW haA)).1 rfl
          · exact hv_nf (Finset.mem_filter.mp ((Finset.mem_filter.mp (hA_subSig haA)).2
              (Finset.mem_filter.mpr ⟨hfH, haf⟩))).2
        simp only [R, Clutter.minor, Clutter.contract, Clutter.mem_minimalize]
        refine ⟨Finset.mem_image.mpr ⟨insert d₀ f, Finset.mem_filter.mpr ⟨hinsE, hdisj_v⟩,
          Finset.sdiff_eq_self_of_disjoint hdisj_A⟩, ?_⟩
        rintro e' he' hsub
        rcases Finset.mem_image.mp he' with ⟨g, hgdel, rfl⟩
        have hge_r : r ≤ (g \ A).card := by
          rcases Clutter.exists_minimalize_subset (S := (N.delete {vStar}).edges.image (fun t => t \ A))
            (Finset.mem_image.mpr ⟨g, hgdel, rfl⟩) with ⟨e'', he''min, he''sub⟩
          exact le_trans (hR_card_ge e'' he''min) (Finset.card_le_card he''sub)
        have hcard_ins : (insert d₀ f).card = r := by
          rw [Finset.card_insert_of_notMem hd₀_nf, hfcard]; omega
        exact Finset.eq_of_subset_of_card_le hsub (by omega)
      have hHv_ne : Hv.Nonempty := by
        rcases hinter_empty vStar hvStarW with ⟨f, hf, _⟩
        exact ⟨f, hf⟩
      rcases hHv_ne with ⟨f₀, hf₀⟩
      have hR_ne : R.edges.Nonempty := ⟨insert d₀ f₀, hsurv_r f₀ hf₀⟩
      have hR_nempty : ∅ ∉ R.edges := fun hem => by
        have := hR_card_ge ∅ hem; simp at this; omega
      have hone_R : R.IsRCover r (fun _ => 1) := Clutter.isRCover_const_one hR_card_ge
      rcases (hL22 R hR_ne hR_nempty r (by omega)).1.mp hR_ideal (fun _ => 1) hone_R with
        ⟨_, Cset, μ, hμ, hsum_μ, hdom_μ⟩
      have hdom_R : ∀ v ∈ R.ground,
          (∑ C ∈ Cset, if v ∈ C then μ C else 0) ≤ ((1 : ℕ) : ℝ) / (r : ℝ) := by
        intro v hv; simpa [hv] using hdom_μ v hv
      have hC_exact_Hv : ∀ f ∈ Hv,
          (∀ C ∈ Cset, (C ∩ insert d₀ f).card = 1) ∧
          (∀ x ∈ insert d₀ f, (∑ C ∈ Cset, if x ∈ C then μ C else 0) = 1 / (r : ℝ)) := by
        intro f hf
        have hfH := (Finset.mem_filter.mp hf).1
        have ⟨_, hfcard, _, hd₀_nf⟩ := linkClutter_mem_contract (by omega) hmin hfH
        have htight : ∑ _v ∈ insert d₀ f, (1 : ℕ) = r := by
          simp [Finset.card_insert_of_notMem hd₀_nf, hfcard]; omega
        simpa using Clutter.packing_tight_edge (by omega : 1 ≤ r) hμ hsum_μ hdom_R
          (hsurv_r f hf) htight
      -- Partition Cset into Cin (d₀ ∈ C) and Cout (d₀ ∉ C)
      let Cin := Cset.filter (fun C => d₀ ∈ C)
      let Cout := Cset.filter (fun C => d₀ ∉ C)
      have hCin_mass : ∑ C ∈ Cin, μ C = 1 / (r : ℝ) := by
        rw [Finset.sum_filter]
        exact (hC_exact_Hv f₀ hf₀).2 d₀ (Finset.mem_insert_self _ _)
      have hCout_mass : ∑ C ∈ Cout, μ C = ((r : ℝ) - 1) / (r : ℝ) := by
        have hpart : ∑ C ∈ Cin, μ C + ∑ C ∈ Cout, μ C = ∑ C ∈ Cset, μ C :=
          Finset.sum_filter_add_sum_filter_not Cset (fun C => d₀ ∈ C) μ
        rw [hCin_mass, hsum_μ] at hpart
        have hrne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
        field_simp at hpart ⊢
        linarith
      -- Let Wrest := W \ (insert vStar (Sig(vStar))) and Sig' := Sig(vStar) \ A
      let Sig' := N.sinkSet d₀ vStar \ A
      let Wrest := W \ insert vStar (N.sinkSet d₀ vStar)
      -- Every x ∈ Wrest lies in some f ∈ Hv
      have hWrest_in_Hv : ∀ x ∈ Wrest, ∃ f ∈ Hv, x ∈ f := by
        intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxW, hnot⟩
        have hxv : x ≠ vStar := fun h => hnot (Finset.mem_insert.mpr (Or.inl h))
        have hx_nZv : x ∉ Zv := by rw [hZv_eq]; exact fun h => hnot (Finset.mem_insert.mpr (Or.inr h))
        by_contra hnone
        push Not at hnone
        exact hx_nZv (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxv, hxW⟩, hnone⟩)
      -- Every C ∈ Cin avoids Wrest, hence C ⊆ insert d₀ Sig', and meets Sig' (using e* ∈ N₀ avoiding vStar)
      have hex_eStar : ∃ eStar ∈ N₀.edges, vStar ∉ eStar := by
        by_contra h; push Not at h
        exact hvStar_nU₁ (Finset.mem_filter.mpr ⟨hvStarW, h⟩)
      rcases hex_eStar with ⟨eStar, heStar, hv_neStar⟩
      have hR_ground_part : R.ground = insert d₀ (Wrest ∪ Sig') := by
        ext x
        simp only [R, Clutter.minor, Clutter.delete, Clutter.contract, Finset.mem_sdiff,
          Finset.mem_singleton, Finset.mem_insert, Finset.mem_union, Wrest, Sig', W, Finset.mem_erase]
        constructor
        · rintro ⟨⟨hxG, hxv⟩, hxA⟩
          by_cases hxd : x = d₀
          · left; exact hxd
          · right
            by_cases hxSig : x ∈ N.sinkSet d₀ vStar
            · right; exact ⟨hxSig, hxA⟩
            · left; exact ⟨⟨hxd, hxG⟩, by simp [hxv, hxSig]⟩
        · rintro (rfl | ⟨⟨hxd, hxG⟩, hnot⟩ | ⟨hxSig, hxA⟩)
          · refine ⟨⟨hd₀, hvStar_ne_d₀.symm⟩, fun h => (Finset.mem_erase.mp (hA_subW h)).1 rfl⟩
          · have hxv : x ≠ vStar := fun h => hnot (Or.inl h)
            have hxSig : x ∉ N.sinkSet d₀ vStar := fun h => hnot (Or.inr h)
            exact ⟨⟨hxG, hxv⟩, fun h => hxSig (hA_subSig h)⟩
          · have hxW : x ∈ W := (Finset.mem_filter.mp (Finset.mem_filter.mp hxSig).1).1
            have hxv : x ≠ vStar := fun h => hvStar_nU₁ (h ▸ (Finset.mem_filter.mp hxSig).1)
            exact ⟨⟨Finset.mem_of_mem_erase hxW, hxv⟩, hxA⟩
      have hCin_avoids_Wrest : ∀ C ∈ Cin, ∀ x ∈ Wrest, x ∉ C := by
        intro C hC x hx hxC
        rcases Finset.mem_filter.mp hC with ⟨hCset, hd₀C⟩
        rcases hWrest_in_Hv x hx with ⟨f, hf, hxf⟩
        have hxd₀ : x ≠ d₀ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).1
        have h2 : ({d₀, x} : Finset α) ⊆ C ∩ insert d₀ f := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact Finset.mem_inter.mpr ⟨hd₀C, Finset.mem_insert_self _ _⟩
          · rw [Finset.mem_singleton.mp hy']
            exact Finset.mem_inter.mpr ⟨hxC, Finset.mem_insert_of_mem hxf⟩
        have hle := Finset.card_le_card h2
        rw [Finset.card_pair hxd₀.symm, (hC_exact_Hv f hf).1 C hCset] at hle
        omega
      have hCin_hits_Sig' : ∀ C ∈ Cin, 1 ≤ (C ∩ Sig').card := by
        intro C hC
        have hCset := (Finset.mem_filter.mp hC).1
        have heStar_del : eStar ∈ (N.delete {vStar}).edges :=
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heStar).1,
            Finset.disjoint_singleton_right.mpr hv_neStar⟩
        rcases Clutter.exists_minimalize_subset (S := (N.delete {vStar}).edges.image (fun t => t \ A))
          (Finset.mem_image.mpr ⟨eStar, heStar_del, rfl⟩) with ⟨eSub, heSub_R, heSub_sub⟩
        rcases (hμ C hCset).1.1.2 eSub heSub_R with ⟨y, hy⟩
        rw [Finset.mem_inter] at hy
        have hy_eStar : y ∈ eStar := (Finset.mem_sdiff.mp (heSub_sub hy.2)).1
        have hyd₀ : y ≠ d₀ := fun h =>
          Finset.disjoint_singleton_right.mp (Finset.mem_filter.mp heStar).2 (h ▸ hy_eStar)
        have hy_R : y ∈ R.ground := (hμ C hCset).1.1.1 hy.1
        rw [hR_ground_part] at hy_R
        rcases Finset.mem_insert.mp hy_R with rfl | hyU
        · exact False.elim (hyd₀ rfl)
        · rcases Finset.mem_union.mp hyU with hyW | hySig'
          · exact False.elim (hCin_avoids_Wrest C hC y hyW hy.1)
          · exact Finset.one_le_card.mpr ⟨y, Finset.mem_inter.mpr ⟨hy.1, hySig'⟩⟩
      -- Sum over Sig' on Cout ≤ (|Sig'| - 1) / r
      have hSig'_Cout : ∑ u ∈ Sig', ∑ C ∈ Cout, (if u ∈ C then μ C else 0) ≤
          ((Sig'.card : ℝ) - 1) / (r : ℝ) := by
        have h1 : 1 / (r : ℝ) ≤ ∑ u ∈ Sig', ∑ C ∈ Cin, (if u ∈ C then μ C else 0) := by
          calc 1 / (r : ℝ) = ∑ C ∈ Cin, μ C * 1 := by simpa using hCin_mass.symm
            _ ≤ ∑ C ∈ Cin, μ C * ((C ∩ Sig').card : ℝ) := by
                refine Finset.sum_le_sum fun C hC => ?_
                have hle : (1 : ℝ) ≤ ((C ∩ Sig').card : ℝ) := by exact_mod_cast hCin_hits_Sig' C hC
                exact mul_le_mul_of_nonneg_left hle (le_of_lt (hμ C (Finset.mem_filter.mp hC).1).2)
            _ = ∑ u ∈ Sig', ∑ C ∈ Cin, (if u ∈ C then μ C else 0) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun C _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
                congr 2; congr 1; ext u; simp [Finset.mem_inter, and_comm]
        have h2 : ∑ u ∈ Sig', (∑ C ∈ Cin, (if u ∈ C then μ C else 0) +
            ∑ C ∈ Cout, (if u ∈ C then μ C else 0)) ≤ (Sig'.card : ℝ) / (r : ℝ) := by
          calc ∑ u ∈ Sig', (∑ C ∈ Cin, (if u ∈ C then μ C else 0) +
                ∑ C ∈ Cout, (if u ∈ C then μ C else 0))
              = ∑ u ∈ Sig', ∑ C ∈ Cset, (if u ∈ C then μ C else 0) := by
                refine Finset.sum_congr rfl fun u _ => ?_
                exact Finset.sum_filter_add_sum_filter_not Cset (fun C => d₀ ∈ C)
                  (fun C => if u ∈ C then μ C else 0)
            _ ≤ ∑ _u ∈ Sig', ((1 : ℕ) : ℝ) / (r : ℝ) := by
                refine Finset.sum_le_sum fun u hu => hdom_R u ?_
                rw [hR_ground_part]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hu)
            _ = (Sig'.card : ℝ) / (r : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul]; simp [div_eq_mul_inv]
        rw [Finset.sum_add_distrib] at h2
        have : ((Sig'.card : ℝ) - 1) / (r : ℝ) = (Sig'.card : ℝ) / (r : ℝ) - 1 / (r : ℝ) := by ring
        linarith
      -- For every x ∈ Wrest, ∑_{C ∈ Cout, x ∈ C} μ C = 1 / r
      have hWrest_Cout : ∀ x ∈ Wrest,
          (∑ C ∈ Cout, if x ∈ C then μ C else 0) = 1 / (r : ℝ) := by
        intro x hx
        rcases hWrest_in_Hv x hx with ⟨f, hf, hxf⟩
        have htot := (hC_exact_Hv f hf).2 x (Finset.mem_insert_of_mem hxf)
        have hpart := Finset.sum_filter_add_sum_filter_not Cset (fun C => d₀ ∈ C)
          (fun C => if x ∈ C then μ C else 0)
        have hCin0 : (∑ C ∈ Cin, if x ∈ C then μ C else 0) = 0 :=
          Finset.sum_eq_zero fun C hC => if_neg (hCin_avoids_Wrest C hC x hx)
        linarith
      -- Upper bound on ∑_{C ∈ Cout} μ C * |C|
      have hdisj_WSig' : Disjoint Wrest Sig' := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hx2).1)
      have hcard_Wrest_Sig' : Wrest.card + Sig'.card = W.card - Δ - 1 := by
        have hsub1 : insert vStar (N.sinkSet d₀ vStar) ⊆ W := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact hvStarW
          · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hxs).1).1
        have h1 : Wrest.card + (insert vStar (N.sinkSet d₀ vStar)).card = W.card :=
          Finset.card_sdiff_add_card_eq_card hsub1
        have hv_nsink : vStar ∉ N.sinkSet d₀ vStar := fun h =>
          hvStar_nU₁ (Finset.mem_filter.mp h).1
        rw [Finset.card_insert_of_notMem hv_nsink] at h1
        have h2 : Sig'.card + A.card = (N.sinkSet d₀ vStar).card :=
          Finset.card_sdiff_add_card_eq_card hA_subSig
        rw [hA_card] at h2
        omega
      have hCout_size_sum : ∑ C ∈ Cout, μ C * (C.card : ℝ) ≤
          ((W.card : ℝ) - (Δ : ℝ) - 2) / (r : ℝ) := by
        have hC_sub : ∀ C ∈ Cout, C ⊆ Wrest ∪ Sig' := by
          intro C hC x hxC
          have hCset := (Finset.mem_filter.mp hC).1
          have hd₀_nC := (Finset.mem_filter.mp hC).2
          have hxR := (hμ C hCset).1.1.1 hxC
          rw [hR_ground_part] at hxR
          rcases Finset.mem_insert.mp hxR with rfl | hxU
          · exact False.elim (hd₀_nC hxC)
          · exact hxU
        have hswap : ∑ C ∈ Cout, μ C * (C.card : ℝ) =
            ∑ x ∈ Wrest, (∑ C ∈ Cout, if x ∈ C then μ C else 0) +
            ∑ u ∈ Sig', (∑ C ∈ Cout, if u ∈ C then μ C else 0) := by
          rw [← Finset.sum_union hdisj_WSig', Finset.sum_comm]
          refine Finset.sum_congr rfl fun C hC => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          congr 2; congr 1
          ext x
          simp only [Finset.mem_filter]
          exact ⟨fun hx => ⟨hC_sub C hC hx, hx⟩, fun h => h.2⟩
        have hWrest_sum : ∑ x ∈ Wrest, (∑ C ∈ Cout, if x ∈ C then μ C else 0) =
            (Wrest.card : ℝ) / (r : ℝ) := by
          calc ∑ x ∈ Wrest, (∑ C ∈ Cout, if x ∈ C then μ C else 0)
              = ∑ _x ∈ Wrest, (1 / (r : ℝ)) := Finset.sum_congr rfl hWrest_Cout
            _ = (Wrest.card : ℝ) / (r : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
        have hcast : (Wrest.card : ℝ) + (Sig'.card : ℝ) = (W.card : ℝ) - (Δ : ℝ) - 1 := by
          have hge_W : Δ + 1 ≤ W.card := by
            have h1 : (r - 1) * (Δ + 2) ≤ W.card := hW_ge_Δ
            have h2 : Δ + 2 ≤ (r - 1) * (Δ + 2) := Nat.le_mul_of_pos_left _ (by omega)
            omega
          have : (Wrest.card + Sig'.card : ℕ) + (Δ + 1) = W.card := by omega
          have hR : ((Wrest.card : ℝ) + (Sig'.card : ℝ)) + ((Δ : ℝ) + 1) = (W.card : ℝ) := by
            exact_mod_cast this
          linarith
        rw [hswap, hWrest_sum]
        have : ((W.card : ℝ) - (Δ : ℝ) - 2) / (r : ℝ) =
            (Wrest.card : ℝ) / (r : ℝ) + ((Sig'.card : ℝ) - 1) / (r : ℝ) := by
          rw [← add_div]; congr 1; linarith
        linarith
      -- Sum over U₁ \ A on Cout ≤ (r - Δ - 2) / r
      have hU₁A_Cout : ∑ u ∈ U₁ \ A, ∑ C ∈ Cout, (if u ∈ C then μ C else 0) ≤
          ((r : ℝ) - (Δ : ℝ) - 2) / (r : ℝ) := by
        have hpartU : U₁ \ A = (U₁ \ N.sinkSet d₀ vStar) ∪ Sig' := by
          ext u
          simp only [Finset.mem_sdiff, Finset.mem_union, Sig']
          constructor
          · rintro ⟨huU, huA⟩
            by_cases huSig : u ∈ N.sinkSet d₀ vStar
            · right; exact ⟨huSig, huA⟩
            · left; exact ⟨huU, huSig⟩
          · rintro (⟨huU, huSig⟩ | ⟨huSig, huA⟩)
            · exact ⟨huU, fun h => huSig (hA_subSig h)⟩
            · exact ⟨(Finset.mem_filter.mp huSig).1, huA⟩
        have hdisjU : Disjoint (U₁ \ N.sinkSet d₀ vStar) Sig' := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          exact (Finset.mem_sdiff.mp hu1).2 (Finset.mem_sdiff.mp hu2).1
        have hsubWrest : U₁ \ N.sinkSet d₀ vStar ⊆ Wrest := by
          intro u hu
          rcases Finset.mem_sdiff.mp hu with ⟨huU, huSig⟩
          have huv : u ≠ vStar := fun h => hvStar_nU₁ (h ▸ huU)
          exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp huU).1, by simp [huv, huSig]⟩
        rw [hpartU, Finset.sum_union hdisjU]
        have h1 : ∑ u ∈ U₁ \ N.sinkSet d₀ vStar, ∑ C ∈ Cout, (if u ∈ C then μ C else 0) =
            ((U₁ \ N.sinkSet d₀ vStar).card : ℝ) / (r : ℝ) := by
          calc ∑ u ∈ U₁ \ N.sinkSet d₀ vStar, ∑ C ∈ Cout, (if u ∈ C then μ C else 0)
              = ∑ _u ∈ U₁ \ N.sinkSet d₀ vStar, (1 / (r : ℝ)) :=
                Finset.sum_congr rfl fun u hu => hWrest_Cout u (hsubWrest hu)
            _ = ((U₁ \ N.sinkSet d₀ vStar).card : ℝ) / (r : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
        have hcardU : (U₁ \ N.sinkSet d₀ vStar).card + Sig'.card + Δ = U₁.card := by
          have h1c : (U₁ \ N.sinkSet d₀ vStar).card + (N.sinkSet d₀ vStar).card = U₁.card :=
            Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _ : N.sinkSet d₀ vStar ⊆ U₁)
          have h2c : Sig'.card + A.card = (N.sinkSet d₀ vStar).card :=
            Finset.card_sdiff_add_card_eq_card hA_subSig
          rw [hA_card] at h2c
          omega
        have hle_r : ((U₁ \ N.sinkSet d₀ vStar).card : ℝ) + ((Sig'.card : ℝ) - 1) ≤
            (r : ℝ) - (Δ : ℝ) - 2 := by
          have hU₁_le' : U₁.card ≤ r - 1 := hU₁_le
          have hnat : (U₁ \ N.sinkSet d₀ vStar).card + Sig'.card + Δ ≤ r - 1 := by omega
          have hreal : ((U₁ \ N.sinkSet d₀ vStar).card : ℝ) + (Sig'.card : ℝ) + (Δ : ℝ) ≤
              (r : ℝ) - 1 := by
            have h1' : ((U₁ \ N.sinkSet d₀ vStar).card + Sig'.card + Δ : ℕ) + 1 ≤ r := by omega
            have h2' : (((U₁ \ N.sinkSet d₀ vStar).card : ℝ) + (Sig'.card : ℝ) + (Δ : ℝ)) + 1 ≤
                (r : ℝ) := by exact_mod_cast h1'
            linarith
          linarith
        have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
        rw [h1]
        have h2 : ((U₁ \ N.sinkSet d₀ vStar).card : ℝ) / (r : ℝ) + ((Sig'.card : ℝ) - 1) / (r : ℝ) ≤
            ((r : ℝ) - (Δ : ℝ) - 2) / (r : ℝ) := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right hle_r (le_of_lt hrpos)
        linarith
      -- Every C ∈ Cout has |C| ≥ 2, and if Disjoint C (U₁ \ A) then |C| ≥ t
      have hCout_ge2 : ∀ C ∈ Cout, 2 ≤ C.card := by
        intro C hC
        rcases Finset.mem_filter.mp hC with ⟨hCset, hd₀_nC⟩
        have hneC : C.Nonempty := by
          rcases (hμ C hCset).1.1.2 (insert d₀ f₀) (hsurv_r f₀ hf₀) with ⟨x, hx⟩
          exact ⟨x, (Finset.mem_inter.mp hx).1⟩
        by_contra hlt
        have hc1 : C.card = 1 := by
          have := Finset.one_le_card.mpr hneC; omega
        rcases Finset.card_eq_one.mp hc1 with ⟨x, hx⟩
        have hxR : x ∈ R.ground := (hμ C hCset).1.1.1 (hx ▸ Finset.mem_singleton_self x)
        have hxd₀ : x ≠ d₀ := fun h => hd₀_nC (hx ▸ h ▸ Finset.mem_singleton_self x)
        have hxW : x ∈ W := Finset.mem_erase.mpr ⟨hxd₀,
          Finset.sdiff_subset (Finset.sdiff_subset hxR)⟩
        rcases hinter_empty x hxW with ⟨f, hf, hxf⟩
        rcases (hμ C hCset).1.1.2 (insert d₀ f) (hsurv_r f hf) with ⟨y, hy⟩
        rw [Finset.mem_inter, hx, Finset.mem_singleton] at hy
        rcases hy with ⟨rfl, hyf⟩
        rcases Finset.mem_insert.mp hyf with rfl | hxf'
        · exact hxd₀ rfl
        · exact hxf hxf'
      have hCout_disj_ge_t : ∀ C ∈ Cout, Disjoint C (U₁ \ A) → t ≤ C.card := by
        intro C hC hdisj
        rcases Finset.mem_filter.mp hC with ⟨hCset, hd₀_nC⟩
        have hC_cov_M' : M'.IsCover C := by
          refine ⟨?_, ?_⟩
          · intro x hxC
            have hxR := (hμ C hCset).1.1.1 hxC
            have hx_nU₁A : x ∉ U₁ \ A := Finset.disjoint_left.mp hdisj hxC
            simp only [M', N₀, Clutter.delete, Clutter.contract, Finset.mem_sdiff,
              Finset.mem_singleton] at hxR ⊢
            simp only [R, Clutter.minor, Clutter.delete, Clutter.contract, Finset.mem_sdiff,
              Finset.mem_singleton] at hxR
            have hx_nU₁ : x ∉ U₁ := fun hxU => hx_nU₁A (Finset.mem_sdiff.mpr ⟨hxU, hxR.2⟩)
            refine ⟨⟨⟨hxR.1.1, fun h => hd₀_nC (h ▸ hxC)⟩, hx_nU₁⟩, hxR.1.2⟩
          · intro e heM'
            rcases Finset.mem_filter.mp heM' with ⟨heCon, hev⟩
            rcases (Clutter.mem_minimalize.mp heCon).1 |> Finset.mem_image.mp with ⟨g, hgN₀, rfl⟩
            have hv_ng : vStar ∉ g := by
              intro hvg
              have hv_in : vStar ∈ g \ U₁ := Finset.mem_sdiff.mpr ⟨hvg, hvStar_nU₁⟩
              exact Finset.disjoint_singleton_right.mp hev hv_in
            have hg_del : g ∈ (N.delete {vStar}).edges :=
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hgN₀).1,
                Finset.disjoint_singleton_right.mpr hv_ng⟩
            rcases Clutter.exists_minimalize_subset (S := (N.delete {vStar}).edges.image (fun t => t \ A))
              (Finset.mem_image.mpr ⟨g, hg_del, rfl⟩) with ⟨eSub, heSub_R, heSub_sub⟩
            rcases (hμ C hCset).1.1.2 eSub heSub_R with ⟨x, hx⟩
            rw [Finset.mem_inter] at hx
            have hxs : x ∈ g \ A := heSub_sub hx.2
            have hx_nU₁ : x ∉ U₁ := fun hxU =>
              Finset.disjoint_left.mp hdisj hx.1 (Finset.mem_sdiff.mpr ⟨hxU, (Finset.mem_sdiff.mp hxs).2⟩)
            exact ⟨x, Finset.mem_inter.mpr ⟨hx.1,
              Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hxs).1, hx_nU₁⟩⟩⟩
        exact tau_le_card_of_isCover hC_cov_M'
      -- Let Q_set := Cout.filter (Disjoint · (U₁ \ A))
      let Qset := Cout.filter (fun C => Disjoint C (U₁ \ A))
      let Qcomp := Cout.filter (fun C => ¬ Disjoint C (U₁ \ A))
      have hQ_part : ∑ C ∈ Qset, μ C + ∑ C ∈ Qcomp, μ C = ∑ C ∈ Cout, μ C :=
        Finset.sum_filter_add_sum_filter_not Cout (fun C => Disjoint C (U₁ \ A)) μ
      have hQcomp_le : ∑ C ∈ Qcomp, μ C ≤ ((r : ℝ) - (Δ : ℝ) - 2) / (r : ℝ) := by
        calc ∑ C ∈ Qcomp, μ C
            = ∑ C ∈ Qcomp, μ C * 1 := by simp
          _ ≤ ∑ C ∈ Qcomp, μ C * ((C ∩ (U₁ \ A)).card : ℝ) := by
              refine Finset.sum_le_sum fun C hC => ?_
              have hnd : ¬ Disjoint C (U₁ \ A) := (Finset.mem_filter.mp hC).2
              have hneI : (C ∩ (U₁ \ A)).Nonempty :=
                Finset.not_disjoint_iff_nonempty_inter.mp hnd
              have h1 : (1 : ℝ) ≤ ((C ∩ (U₁ \ A)).card : ℝ) := by
                exact_mod_cast Finset.one_le_card.mpr hneI
              exact mul_le_mul_of_nonneg_left h1
                (le_of_lt (hμ C (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1).2)
          _ ≤ ∑ C ∈ Cout, μ C * ((C ∩ (U₁ \ A)).card : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun C hC _ => mul_nonneg (le_of_lt (hμ C (Finset.mem_filter.mp hC).1).2) (Nat.cast_nonneg _))
          _ = ∑ u ∈ U₁ \ A, ∑ C ∈ Cout, (if u ∈ C then μ C else 0) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun C _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
              congr 2; congr 1; ext u; simp [Finset.mem_inter, and_comm]
          _ ≤ ((r : ℝ) - (Δ : ℝ) - 2) / (r : ℝ) := hU₁A_Cout
      have hQset_ge : ((Δ : ℝ) + 1) / (r : ℝ) ≤ ∑ C ∈ Qset, μ C := by
        have : ((r : ℝ) - 1) / (r : ℝ) - ((r : ℝ) - (Δ : ℝ) - 2) / (r : ℝ) =
            ((Δ : ℝ) + 1) / (r : ℝ) := by ring
        linarith [hQ_part, hCout_mass, hQcomp_le]
      -- Lower bound ∑_{C ∈ Cout} μ C * |C| ≥ 2 * (r - 1)/r + (t - 2) * Q_mass
      have hCout_lo : 2 * (((r : ℝ) - 1) / (r : ℝ)) + ((t : ℝ) - 2) * (∑ C ∈ Qset, μ C) ≤
          ∑ C ∈ Cout, μ C * (C.card : ℝ) := by
        have hsplit := (Finset.sum_filter_add_sum_filter_not Cout (fun C => Disjoint C (U₁ \ A))
          (fun C => μ C * (C.card : ℝ))).symm
        rw [hsplit]
        have h1 : (t : ℝ) * ∑ C ∈ Qset, μ C ≤ ∑ C ∈ Qset, μ C * (C.card : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun C hC => ?_
          have hge : (t : ℝ) ≤ (C.card : ℝ) := by
            exact_mod_cast hCout_disj_ge_t C (Finset.mem_filter.mp hC).1 (Finset.mem_filter.mp hC).2
          have hpos := (hμ C (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1).2
          nlinarith
        have h2 : 2 * ∑ C ∈ Qcomp, μ C ≤ ∑ C ∈ Qcomp, μ C * (C.card : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun C hC => ?_
          have hge : (2 : ℝ) ≤ (C.card : ℝ) := by
            exact_mod_cast hCout_ge2 C (Finset.mem_filter.mp hC).1
          have hpos := (hμ C (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1).2
          nlinarith
        linarith [hQ_part, hCout_mass]
      have ht_ge2_r : (0 : ℝ) ≤ (t : ℝ) - 2 := by
        have : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
        linarith
      have hcomb : 2 * (((r : ℝ) - 1) / (r : ℝ)) + ((t : ℝ) - 2) * (((Δ : ℝ) + 1) / (r : ℝ)) ≤
          ((W.card : ℝ) - (Δ : ℝ) - 2) / (r : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hQset_ge ht_ge2_r
        linarith
      have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have hmul_r := mul_le_mul_of_nonneg_left hcomb (le_of_lt hrpos)
      have hclean : 2 * ((r : ℝ) - 1) + ((t : ℝ) - 2) * ((Δ : ℝ) + 1) ≤
          (W.card : ℝ) - (Δ : ℝ) - 2 := by
        have hrne : (r : ℝ) ≠ 0 := ne_of_gt hrpos
        have hl : (r : ℝ) * (2 * (((r : ℝ) - 1) / (r : ℝ)) +
            ((t : ℝ) - 2) * (((Δ : ℝ) + 1) / (r : ℝ))) =
            2 * ((r : ℝ) - 1) + ((t : ℝ) - 2) * ((Δ : ℝ) + 1) := by field_simp
        have hrr : (r : ℝ) * (((W.card : ℝ) - (Δ : ℝ) - 2) / (r : ℝ)) =
            (W.card : ℝ) - (Δ : ℝ) - 2 := by field_simp
        linarith
      have hnat_ineq : (Δ + 1) * t + 2 * r ≤ W.card + Δ + 2 := by
        have hreal : ((Δ + 1 : ℕ) : ℝ) * (t : ℝ) + 2 * (r : ℝ) ≤
            (W.card : ℝ) + (Δ : ℝ) + 2 := by
          push_cast; linarith
        exact_mod_cast hreal
      refine (Nat.le_div_iff_mul_le (by omega : 0 < Δ + 1)).mpr ?_
      have hW_ge2r : 2 * r ≤ W.card := by
        have h1 : (r - 1) * (Δ + 2) ≤ W.card := hW_ge_Δ
        have hΔ1' : 1 ≤ Δ := hΔ1
        have hmul : (r - 1) * (Δ + 2) + (Δ + 2) = r * (Δ + 2) := by rw [← Nat.succ_mul]; congr 1; omega
        nlinarith
      have hcomm : t * (Δ + 1) = (Δ + 1) * t := mul_comm _ _
      omega
  -- (2) Specialize to Δ = 1 and n = 3r - 2
  refine ⟨hZv_eq, hinter_empty, ht_bound, ?_⟩
  intro hΔ_eq hn_eq
  have hWcard : W.card = 3 * (r - 1) := by
    have h1 : W.card + 1 = N.ground.card := Finset.card_erase_add_one hd₀
    omega
  have ht_half : t ≤ r / 2 := by
    rw [hWcard, hΔ_eq] at ht_bound
    have hnum : 3 * (r - 1) - 2 * r + 1 + 2 = r := by omega
    rw [hnum] at ht_bound
    exact ht_bound
  have hN₀U₁_tau : (N₀.contract U₁).tau ≤ r / 2 + 1 := by
    rcases exists_isCover_card_eq_tau hM'_nempty with ⟨T, hTcov, hTcard⟩
    have hv_in_gr : vStar ∈ (N₀.contract U₁).ground := by
      simp only [N₀, Clutter.delete, Clutter.contract, Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨⟨hvStarG, hvStar_ne_d₀⟩, hvStar_nU₁⟩
    have hT_ins : (N₀.contract U₁).IsCover (insert vStar T) := by
      refine ⟨Finset.insert_subset_iff.mpr ⟨hv_in_gr, Finset.Subset.trans hTcov.1 Finset.sdiff_subset⟩, ?_⟩
      intro e he
      by_cases hve : vStar ∈ e
      · exact ⟨vStar, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hve⟩⟩
      · have heM' : e ∈ M'.edges :=
          Finset.mem_filter.mpr ⟨he, Finset.disjoint_singleton_right.mpr hve⟩
        rcases hTcov.2 e heM' with ⟨x, hx⟩
        rw [Finset.mem_inter] at hx
        exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hx.1, hx.2⟩⟩
    have hle := tau_le_card_of_isCover hT_ins
    have hcard_le : (insert vStar T).card ≤ T.card + 1 := Finset.card_insert_le _ _
    omega
  refine ⟨ht_half, hN₀U₁_tau, ?_⟩
  intro hU₁_eq
  rintro ⟨P, hPmin, hPdisj, hPunion⟩
  -- Every P i hits every f ∈ Hlink.edges in exactly 1 vertex (since P partitions W and |f| = r - 1)
  have hPexact : ∀ i : Fin (r - 1), ∀ f ∈ Hlink.edges, (P i ∩ f).card = 1 := by
    intro i f hf
    have ⟨hf_con, hf_card, _, _⟩ := linkClutter_mem_contract (by omega) hmin hf
    have hge1 : ∀ j : Fin (r - 1), 1 ≤ (P j ∩ f).card := fun j =>
      Finset.one_le_card.mpr ((hPmin j).1.2 f hf_con)
    have hsum_eq : ∑ j : Fin (r - 1), (P j ∩ f).card = f.card := by
      have hbi : (Finset.univ.biUnion (fun j : Fin (r - 1) => P j ∩ f)).card =
          ∑ j : Fin (r - 1), (P j ∩ f).card := by
        refine Finset.card_biUnion ?_
        intro j₁ _ j₂ _ hne
        exact (hPdisj j₁ j₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
      rw [← hbi]
      congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      constructor
      · rintro ⟨_, _, hxf⟩; exact hxf
      · intro hxf
        have hxW : x ∈ W := Hlink.subset_ground f hf hxf
        rw [← hPunion] at hxW
        rcases Finset.mem_biUnion.mp hxW with ⟨j, _, hxj⟩
        exact ⟨j, hxj, hxf⟩
    have hsum_ge : ∑ j ∈ Finset.univ.erase i, 1 ≤ ∑ j ∈ Finset.univ.erase i, (P j ∩ f).card :=
      Finset.sum_le_sum fun j _ => hge1 j
    have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin (r - 1) => (P j ∩ f).card)
      (Finset.mem_univ i)
    have hcard_er : (Finset.univ.erase i).card = r - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    simp [hcard_er] at hsum_ge
    have h1 := hge1 i
    omega
  -- By commonApex_exact_inter_U1_le_one, |(P i) ∩ U₁| ≤ 1 for all i; summing = |U₁| = r - 1 forces = 1
  have hPU₁_eq1 : ∀ i : Fin (r - 1), (P i ∩ U₁).card = 1 := by
    have hle1 : ∀ i : Fin (r - 1), (P i ∩ U₁).card ≤ 1 := fun i =>
      commonApex_exact_inter_U1_le_one hL22 hL23Jk hL24 hr3 hmm hmin hd₀ hapex (hPmin i)
        (hPexact i)
    have hsum_eq : ∑ j : Fin (r - 1), (P j ∩ U₁).card = r - 1 := by
      have hbi : (Finset.univ.biUnion (fun j : Fin (r - 1) => P j ∩ U₁)).card =
          ∑ j : Fin (r - 1), (P j ∩ U₁).card := by
        refine Finset.card_biUnion ?_
        intro j₁ _ j₂ _ hne
        exact (hPdisj j₁ j₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
      have hun_U₁ : Finset.univ.biUnion (fun j : Fin (r - 1) => P j ∩ U₁) = U₁ := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
        constructor
        · rintro ⟨_, _, hxU⟩; exact hxU
        · intro hxU
          have hxW : x ∈ W := (Finset.mem_filter.mp hxU).1
          rw [← hPunion] at hxW
          rcases Finset.mem_biUnion.mp hxW with ⟨j, _, hxj⟩
          exact ⟨j, hxj, hxU⟩
      rw [← hbi, hun_U₁, hU₁_eq]
    intro i
    have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin (r - 1) => (P j ∩ U₁).card)
      (Finset.mem_univ i)
    have hsum_le : ∑ j ∈ Finset.univ.erase i, (P j ∩ U₁).card ≤ ∑ _j ∈ Finset.univ.erase i, 1 :=
      Finset.sum_le_sum fun j _ => hle1 j
    have hcard_er : (Finset.univ.erase i).card = r - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    simp [hcard_er] at hsum_le
    have h1 := hle1 i
    omega
  -- For each i, Lemma 2.4(4) gives h_i ∈ N₀.edges with ∅ ≠ h_i \ U₁ ⊆ P i \ U₁
  have hex_edge : ∀ i : Fin (r - 1), ∃ h ∈ N₀.edges, h \ U₁ ⊆ P i \ U₁ := by
    intro i
    have hPcov : N.IsCover (P i) := Clutter.isCover_of_contract (hPmin i).1
    have hPne : (P i).Nonempty := Finset.card_pos.mp
      (by have := hPU₁_eq1 i; have := Finset.card_le_card (Finset.inter_subset_left : P i ∩ U₁ ⊆ P i); omega)
    rcases hcomp_wit (P i) hPne hPcov with ⟨h, hhE, hhsdiff⟩
    have hd₀_nh : d₀ ∉ h := by
      intro hd₀h
      -- h hits every P j (j ≠ i) plus d₀, all pairwise disjoint and outside P i!
      have hd₀_nPi : d₀ ∉ P i := fun hmem => by
        have hgr : (N.contract {d₀}).ground = W := by ext x; simp [Clutter.contract, W, and_comm]
        exact (Finset.mem_erase.mp (hgr ▸ (hPmin i).1.1 hmem)).1 rfl
      have hhits : ∀ j : Fin (r - 1), j ≠ i → (P j ∩ (h \ P i)).Nonempty := by
        intro j hji
        rcases (Clutter.isCover_of_contract (hPmin j).1).2 h hhE with ⟨x, hx⟩
        rw [Finset.mem_inter] at hx
        have hx_nPi : x ∉ P i := Finset.disjoint_left.mp (hPdisj j i hji) hx.1
        exact ⟨x, Finset.mem_inter.mpr ⟨hx.1, Finset.mem_sdiff.mpr ⟨hx.2, hx_nPi⟩⟩⟩
      have hsub : insert d₀ ((Finset.univ.erase i).biUnion (fun j => P j ∩ (h \ P i))) ⊆ h \ P i := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxU
        · exact Finset.mem_sdiff.mpr ⟨hd₀h, hd₀_nPi⟩
        · rcases Finset.mem_biUnion.mp hxU with ⟨j, _, hxj⟩
          exact (Finset.mem_inter.mp hxj).2
      have hd₀_nbi : d₀ ∉ (Finset.univ.erase i).biUnion (fun j => P j ∩ (h \ P i)) := by
        intro hmem
        rcases Finset.mem_biUnion.mp hmem with ⟨j, _, hxj⟩
        have hgr : (N.contract {d₀}).ground = W := by ext x; simp [Clutter.contract, W, and_comm]
        exact (Finset.mem_erase.mp (hgr ▸ (hPmin j).1.1 (Finset.mem_inter.mp hxj).1)).1 rfl
      have hcard_bi : ((Finset.univ.erase i).biUnion (fun j => P j ∩ (h \ P i))).card =
          ∑ j ∈ Finset.univ.erase i, (P j ∩ (h \ P i)).card := by
        refine Finset.card_biUnion ?_
        intro j₁ _ j₂ _ hne
        exact (hPdisj j₁ j₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
      have hsum_ge : r - 2 ≤ ∑ j ∈ Finset.univ.erase i, (P j ∩ (h \ P i)).card := by
        have hcard_er : (Finset.univ.erase i).card = r - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          omega
        calc r - 2 = ∑ _j ∈ Finset.univ.erase i, 1 := by simp [hcard_er]
          _ ≤ ∑ j ∈ Finset.univ.erase i, (P j ∩ (h \ P i)).card :=
              Finset.sum_le_sum fun j hj => Finset.one_le_card.mpr (hhits j (Finset.mem_erase.mp hj).1)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hd₀_nbi, hcard_bi] at hle
      omega
    have hhN₀ : h ∈ N₀.edges := Finset.mem_filter.mpr
      ⟨hhE, Finset.disjoint_singleton_right.mpr hd₀_nh⟩
    have hU₁_sub_h : U₁ ⊆ h := fun u hu => (Finset.mem_filter.mp hu).2 h hhN₀
    have hU₁sdiff_sub : U₁ \ P i ⊆ h \ P i := Finset.sdiff_subset_sdiff hU₁_sub_h (Finset.Subset.refl _)
    have hU₁sdiff_card : (U₁ \ P i).card = r - 2 := by
      have hadd := Finset.card_sdiff_add_card_inter U₁ (P i)
      rw [Finset.inter_comm, hPU₁_eq1 i, hU₁_eq] at hadd
      omega
    have heq_sdiff : U₁ \ P i = h \ P i :=
      Finset.eq_of_subset_of_card_le hU₁sdiff_sub (by omega)
    refine ⟨h, hhN₀, ?_⟩
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxh, hxU₁⟩
    refine Finset.mem_sdiff.mpr ⟨?_, hxU₁⟩
    by_contra hxPi
    have hx_in : x ∈ h \ P i := Finset.mem_sdiff.mpr ⟨hxh, hxPi⟩
    rw [← heq_sdiff] at hx_in
    exact hxU₁ (Finset.mem_sdiff.mp hx_in).1
  -- Pick a minimum cover T of M' (|T| = t ≤ r / 2); T hits P i \ U₁ for every i with vStar ∉ P i
  rcases exists_isCover_card_eq_tau hM'_nempty with ⟨T, hTcov, hTcard⟩
  have hgood_i : (Finset.univ.filter (fun i : Fin (r - 1) => vStar ∉ P i)).card ≥ r - 2 := by
    have hv_in_un : vStar ∈ Finset.univ.biUnion P := hPunion.symm ▸ hvStarW
    rcases Finset.mem_biUnion.mp hv_in_un with ⟨i₀, _, hvPi₀⟩
    have hsub : Finset.univ.erase i₀ ⊆ Finset.univ.filter (fun i : Fin (r - 1) => vStar ∉ P i) := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      exact Finset.disjoint_left.mp (hPdisj i₀ i (Finset.mem_erase.mp hi).1.symm) hvPi₀
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin] at hle
    omega
  have hT_hits : ∀ i : Fin (r - 1), vStar ∉ P i → (T ∩ (P i \ U₁)).Nonempty := by
    intro i hv_nPi
    rcases hex_edge i with ⟨h, hhN₀, hhsub⟩
    have hv_nh : vStar ∉ h \ U₁ := fun hv => hv_nPi (Finset.mem_sdiff.mp (hhsub hv)).1
    rcases Clutter.exists_minimalize_subset (S := N₀.edges.image (fun f => f \ U₁))
      (Finset.mem_image.mpr ⟨h, hhN₀, rfl⟩) with ⟨eSub, heSub_con, heSub_sub⟩
    have heSub_M' : eSub ∈ M'.edges :=
      Finset.mem_filter.mpr ⟨heSub_con,
        Finset.disjoint_singleton_right.mpr (fun hv => hv_nh (heSub_sub hv))⟩
    rcases hTcov.2 eSub heSub_M' with ⟨x, hx⟩
    rw [Finset.mem_inter] at hx
    exact ⟨x, Finset.mem_inter.mpr ⟨hx.1, hhsub (heSub_sub hx.2)⟩⟩
  let goodI := Finset.univ.filter (fun i : Fin (r - 1) => vStar ∉ P i)
  have hbi_sub : goodI.biUnion (fun i => T ∩ (P i \ U₁)) ⊆ T := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
    exact (Finset.mem_inter.mp hxi).1
  have hbi_card : (goodI.biUnion (fun i => T ∩ (P i \ U₁))).card =
      ∑ i ∈ goodI, (T ∩ (P i \ U₁)).card := by
    refine Finset.card_biUnion ?_
    intro i₁ _ i₂ _ hne
    exact (hPdisj i₁ i₂ hne).mono
      (Finset.Subset.trans Finset.inter_subset_right Finset.sdiff_subset)
      (Finset.Subset.trans Finset.inter_subset_right Finset.sdiff_subset)
  have hsum_ge : goodI.card ≤ ∑ i ∈ goodI, (T ∩ (P i \ U₁)).card := by
    calc goodI.card = ∑ _i ∈ goodI, 1 := by simp
      _ ≤ ∑ i ∈ goodI, (T ∩ (P i \ U₁)).card :=
          Finset.sum_le_sum fun i hi =>
            Finset.one_le_card.mpr (hT_hits i (Finset.mem_filter.mp hi).2)
  have hle_T := Finset.card_le_card hbi_sub
  have hgood_i' : r - 2 ≤ goodI.card := hgood_i
  omega

end Proofs

end DingClutter
