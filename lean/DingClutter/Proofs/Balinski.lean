/-
Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.List.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balinski's Extreme-Point Decomposition for Fractional Perfect Matchings

Self-contained elementary proof (zero external hypotheses, zero topology) of Balinski's
half-integrality theorem for loopless multigraphs used in Theorem 4.3 (`thm:boundary-r67`):

Every fractional perfect matching `x : β → ℝ` (`0 ≤ x e`, `∑_{e ∋ v} x e = 1` for all `v ∈ X`)
on a finite loopless multigraph `(X, E, ends)` is a convex combination of half-integral
extreme points `xᵢ ∈ {0, 1/2, 1}^E` whose `1`-edges form vertex-disjoint `K₂`-blocks and
whose `1/2`-edges decompose into vertex-disjoint simple odd cycles of length `≥ 3`.
-/

@[expose] public section

open scoped BigOperators

namespace DingClutter

namespace Balinski

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A finite loopless multigraph with vertex set `verts`, edge labels `edges`, and 2-element endpoint sets. -/
structure Multigraph (α β : Type*) [DecidableEq α] [DecidableEq β] where
  verts : Finset α
  edges : Finset β
  ends : β → Finset α
  ends_sub : ∀ e ∈ edges, ends e ⊆ verts
  ends_card : ∀ e ∈ edges, (ends e).card = 2

/-- A fractional perfect matching on `G`. -/
def IsFracPM (G : Multigraph α β) (x : β → ℝ) : Prop :=
  (∀ e ∈ G.edges, 0 ≤ x e) ∧
  (∀ e, e ∉ G.edges → x e = 0) ∧
  (∀ v ∈ G.verts, (∑ e ∈ G.edges, if v ∈ G.ends e then x e else 0) = 1)

/-- A simple odd cycle in `G`: `len` distinct vertices (`Odd len`, `3 ≤ len`) and `len` edges
linking consecutive vertices cyclically. -/
structure OddCycle (G : Multigraph α β) where
  len : ℕ
  odd_len : Odd len
  len_ge3 : 3 ≤ len
  vtx : Fin len → α
  edge : Fin len → β
  vtx_mem : ∀ i, vtx i ∈ G.verts
  vtx_inj : Function.Injective vtx
  edge_mem : ∀ i, edge i ∈ G.edges
  edge_ends : ∀ i, G.ends (edge i) = {vtx i, vtx ⟨(i.val + 1) % len, Nat.mod_lt _ (by omega)⟩}

/-- The vertex set of an odd cycle. -/
def OddCycle.vertSet {G : Multigraph α β} (C : OddCycle G) : Finset α :=
  Finset.univ.image C.vtx

/-- The edge set of an odd cycle. -/
def OddCycle.edgeSet {G : Multigraph α β} (C : OddCycle G) : Finset β :=
  Finset.univ.image C.edge

lemma OddCycle.edge_inj {G : Multigraph α β} (C : OddCycle G) : Function.Injective C.edge := by
  intro i j hij
  have heq : G.ends (C.edge i) = G.ends (C.edge j) := congrArg G.ends hij
  rw [C.edge_ends i, C.edge_ends j] at heq
  set i' : Fin C.len := ⟨(i.val + 1) % C.len, Nat.mod_lt _ (by have := C.len_ge3; omega)⟩
  set j' : Fin C.len := ⟨(j.val + 1) % C.len, Nat.mod_lt _ (by have := C.len_ge3; omega)⟩
  have hmem : C.vtx i ∈ ({C.vtx j, C.vtx j'} : Finset α) := by
    rw [← heq]; exact Finset.mem_insert_self _ _
  have hmem' : C.vtx i' ∈ ({C.vtx j, C.vtx j'} : Finset α) := by
    rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem hmem'
  rcases hmem with h1 | h1
  · exact C.vtx_inj h1
  · rcases hmem' with h2 | h2
    · have hi : i = j' := C.vtx_inj h1
      have hj : i' = j := C.vtx_inj h2
      have hlen := C.len_ge3
      have h1v : i.val = (j.val + 1) % C.len := congrArg Fin.val hi
      have h2v : (i.val + 1) % C.len = j.val := congrArg Fin.val hj
      have : (j.val + 2) % C.len = j.val := by
        calc (j.val + 2) % C.len = ((j.val + 1) + 1) % C.len := by ring_nf
          _ = ((j.val + 1) % C.len + 1) % C.len := (Nat.mod_add_mod _ _ _).symm
          _ = (i.val + 1) % C.len := by rw [← h1v]
          _ = j.val := h2v
      have hlt : j.val < C.len := j.isLt
      by_cases hcase : j.val + 2 < C.len
      · rw [Nat.mod_eq_of_lt hcase] at this; omega
      · have hsub : (j.val + 2) % C.len = j.val + 2 - C.len := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at this; omega
    · have hi : i = j' := C.vtx_inj h1
      have hi' : i' = j' := C.vtx_inj h2
      have : i = i' := hi.trans hi'.symm
      have h1v : i.val = (i.val + 1) % C.len := congrArg Fin.val this
      have hlen := C.len_ge3
      have hlt : i.val < C.len := i.isLt
      by_cases hcase : i.val + 1 < C.len
      · rw [Nat.mod_eq_of_lt hcase] at h1v; omega
      · have : (i.val + 1) % C.len = 0 := by
          have heq' : i.val + 1 = C.len := by omega
          rw [heq', Nat.mod_self]
        rw [this] at h1v; omega

lemma OddCycle.vertSet_card {G : Multigraph α β} (C : OddCycle G) :
    C.vertSet.card = C.len := by
  rw [OddCycle.vertSet, Finset.card_image_of_injective _ C.vtx_inj, Finset.card_fin]

/-- A half-integral extreme fractional perfect matching. -/
def IsHalfIntegralExtreme (G : Multigraph α β) (x : β → ℝ) : Prop :=
  IsFracPM G x ∧
  (∀ e ∈ G.edges, x e = 0 ∨ x e = 1 / 2 ∨ x e = 1) ∧
  ∃ (k2 : Finset β) (cycles : List (OddCycle G)),
    k2 ⊆ G.edges ∧
    (∀ e ∈ k2, x e = 1) ∧
    (∀ e ∈ G.edges, x e = 1 → e ∈ k2) ∧
    (∀ e₁ ∈ k2, ∀ e₂ ∈ k2, e₁ ≠ e₂ → Disjoint (G.ends e₁) (G.ends e₂)) ∧
    (∀ C ∈ cycles, ∀ e ∈ C.edgeSet, x e = 1 / 2) ∧
    (∀ e ∈ G.edges, x e = 1 / 2 → ∃ C ∈ cycles, e ∈ C.edgeSet) ∧
    cycles.Pairwise (fun C₁ C₂ => Disjoint C₁.vertSet C₂.vertSet) ∧
    (∀ e ∈ k2, ∀ C ∈ cycles, Disjoint (G.ends e) C.vertSet) ∧
    (∀ v ∈ G.verts, (∃ e ∈ k2, v ∈ G.ends e) ∨ (∃ C ∈ cycles, v ∈ C.vertSet))

/-! ### Perturbation Splitting Lemma -/

private lemma support_split {G : Multigraph α β} {x d : β → ℝ}
    (hx : IsFracPM G x)
    (hsupp : ∀ e, x e = 0 → d e = 0)
    (hne : ∃ e ∈ G.edges, d e ≠ 0)
    (hbal : ∀ v ∈ G.verts, (∑ e ∈ G.edges, if v ∈ G.ends e then d e else 0) = 0) :
    ∃ (tpos tneg : ℝ), 0 < tpos ∧ 0 < tneg ∧
      let x1 := fun e => x e + tpos * d e
      let x2 := fun e => x e - tneg * d e
      IsFracPM G x1 ∧ IsFracPM G x2 ∧
      (G.edges.filter (fun e => 0 < x1 e)).card < (G.edges.filter (fun e => 0 < x e)).card ∧
      (G.edges.filter (fun e => 0 < x2 e)).card < (G.edges.filter (fun e => 0 < x e)).card ∧
      ∀ e, x e = (tneg / (tpos + tneg)) * x1 e + (tpos / (tpos + tneg)) * x2 e := by
  let Spos := G.edges.filter (fun e => 0 < d e)
  let Sneg := G.edges.filter (fun e => d e < 0)
  have hSpos_ne : Spos.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hle0 : ∀ e ∈ G.edges, d e ≤ 0 := by
      intro e he; by_contra hgt; push Not at hgt
      have : e ∈ Spos := Finset.mem_filter.mpr ⟨he, hgt⟩
      rw [h] at this; exact Finset.notMem_empty e this
    rcases hne with ⟨e₀, he₀, hd₀⟩
    have hlt0 : d e₀ < 0 := lt_of_le_of_ne (hle0 e₀ he₀) hd₀
    have hne_end : (G.ends e₀).Nonempty := Finset.card_pos.mp (by rw [G.ends_card e₀ he₀]; omega)
    rcases hne_end with ⟨v, hv⟩
    have hvG : v ∈ G.verts := G.ends_sub e₀ he₀ hv
    have hsum := hbal v hvG
    have hterm : (if v ∈ G.ends e₀ then d e₀ else 0) < 0 := by simp [hv, hlt0]
    have hrest : ∑ e ∈ G.edges.erase e₀, (if v ∈ G.ends e then d e else 0) ≤ 0 :=
      Finset.sum_nonpos fun e he => by
        split_ifs
        · exact hle0 e (Finset.mem_of_mem_erase he)
        · exact le_refl 0
    have hsp := Finset.add_sum_erase G.edges (fun e => if v ∈ G.ends e then d e else 0) he₀
    linarith
  have hSneg_ne : Sneg.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hge0 : ∀ e ∈ G.edges, 0 ≤ d e := by
      intro e he; by_contra hlt; push Not at hlt
      have : e ∈ Sneg := Finset.mem_filter.mpr ⟨he, hlt⟩
      rw [h] at this; exact Finset.notMem_empty e this
    rcases hne with ⟨e₀, he₀, hd₀⟩
    have hgt0 : 0 < d e₀ := lt_of_le_of_ne (hge0 e₀ he₀) hd₀.symm
    have hne_end : (G.ends e₀).Nonempty := Finset.card_pos.mp (by rw [G.ends_card e₀ he₀]; omega)
    rcases hne_end with ⟨v, hv⟩
    have hvG : v ∈ G.verts := G.ends_sub e₀ he₀ hv
    have hsum := hbal v hvG
    have hterm : 0 < (if v ∈ G.ends e₀ then d e₀ else 0) := by simp [hv, hgt0]
    have hrest : 0 ≤ ∑ e ∈ G.edges.erase e₀, (if v ∈ G.ends e then d e else 0) :=
      Finset.sum_nonneg fun e he => by
        split_ifs
        · exact hge0 e (Finset.mem_of_mem_erase he)
        · exact le_refl 0
    have hsp := Finset.add_sum_erase G.edges (fun e => if v ∈ G.ends e then d e else 0) he₀
    linarith
  rcases Finset.exists_min_image Sneg (fun e => x e / (-d e)) hSneg_ne with ⟨e_neg, he_neg, hmin_neg⟩
  rcases Finset.exists_min_image Spos (fun e => x e / d e) hSpos_ne with ⟨e_pos, he_pos, hmin_pos⟩
  set tpos := x e_neg / (-d e_neg)
  set tneg := x e_pos / d e_pos
  have hx_pos_of_d : ∀ e ∈ G.edges, d e ≠ 0 → 0 < x e := by
    intro e he hde
    have hge := hx.1 e he
    have hne0 : x e ≠ 0 := fun h0 => hde (hsupp e h0)
    exact lt_of_le_of_ne hge hne0.symm
  have htpos : 0 < tpos := by
    rcases Finset.mem_filter.mp he_neg with ⟨heE, hdlt⟩
    have hxp : 0 < x e_neg := hx_pos_of_d e_neg heE (ne_of_lt hdlt)
    exact div_pos hxp (by linarith)
  have htneg : 0 < tneg := by
    rcases Finset.mem_filter.mp he_pos with ⟨heE, hdgt⟩
    have hxp : 0 < x e_pos := hx_pos_of_d e_pos heE (ne_of_gt hdgt)
    exact div_pos hxp hdgt
  refine ⟨tpos, tneg, htpos, htneg, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro e he
      by_cases hdn : d e < 0
      · have hle := hmin_neg e (Finset.mem_filter.mpr ⟨he, hdn⟩)
        have hpos_d : 0 < -d e := by linarith
        have hmul := (le_div_iff₀ hpos_d).mp hle
        linarith
      · push Not at hdn
        have := hx.1 e he; nlinarith
    · intro e he
      have hx0 : x e = 0 := hx.2.1 e he
      dsimp only
      rw [hx0, hsupp e hx0]; ring
    · intro v hv
      have h1 : ∑ e ∈ G.edges, (if v ∈ G.ends e then x e + tpos * d e else 0) =
          (∑ e ∈ G.edges, if v ∈ G.ends e then x e else 0) +
          tpos * (∑ e ∈ G.edges, if v ∈ G.ends e then d e else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      rw [h1, hx.2.2 v hv, hbal v hv]; ring
  · refine ⟨?_, ?_, ?_⟩
    · intro e he
      by_cases hdp : 0 < d e
      · have hle := hmin_pos e (Finset.mem_filter.mpr ⟨he, hdp⟩)
        have hmul := (le_div_iff₀ hdp).mp hle
        linarith
      · push Not at hdp
        have := hx.1 e he; nlinarith
    · intro e he
      have hx0 : x e = 0 := hx.2.1 e he
      dsimp only
      rw [hx0, hsupp e hx0]; ring
    · intro v hv
      have h1 : ∑ e ∈ G.edges, (if v ∈ G.ends e then x e - tneg * d e else 0) =
          (∑ e ∈ G.edges, if v ∈ G.ends e then x e else 0) -
          tneg * (∑ e ∈ G.edges, if v ∈ G.ends e then d e else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      rw [h1, hx.2.2 v hv, hbal v hv]; ring
  · refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heE, hpos1⟩
      dsimp only at hpos1
      refine Finset.mem_filter.mpr ⟨heE, ?_⟩
      by_contra hxle; push Not at hxle
      have hx0 : x e = 0 := le_antisymm hxle (hx.1 e heE)
      rw [hx0, hsupp e hx0] at hpos1; linarith
    · intro heq
      rcases Finset.mem_filter.mp he_neg with ⟨heE, hdlt⟩
      have hxp : 0 < x e_neg := hx_pos_of_d e_neg heE (ne_of_lt hdlt)
      have hin : e_neg ∈ G.edges.filter (fun e => 0 < x e) := Finset.mem_filter.mpr ⟨heE, hxp⟩
      rw [← heq] at hin
      have hpos1 := (Finset.mem_filter.mp hin).2
      dsimp only at hpos1
      have hzero : x e_neg + tpos * d e_neg = 0 := by
        have hd0 : d e_neg ≠ 0 := ne_of_lt hdlt
        simp only [tpos]; field_simp; ring
      linarith
  · refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heE, hpos2⟩
      dsimp only at hpos2
      refine Finset.mem_filter.mpr ⟨heE, ?_⟩
      by_contra hxle; push Not at hxle
      have hx0 : x e = 0 := le_antisymm hxle (hx.1 e heE)
      rw [hx0, hsupp e hx0] at hpos2; linarith
    · intro heq
      rcases Finset.mem_filter.mp he_pos with ⟨heE, hdgt⟩
      have hxp : 0 < x e_pos := hx_pos_of_d e_pos heE (ne_of_gt hdgt)
      have hin : e_pos ∈ G.edges.filter (fun e => 0 < x e) := Finset.mem_filter.mpr ⟨heE, hxp⟩
      rw [← heq] at hin
      have hpos2 := (Finset.mem_filter.mp hin).2
      dsimp only at hpos2
      have hzero : x e_pos - tneg * d e_pos = 0 := by
        have hne0 : d e_pos ≠ 0 := ne_of_gt hdgt
        simp only [tneg]; field_simp; linarith
      linarith
  · intro e
    have hsum_ne : tpos + tneg ≠ 0 := by linarith
    field_simp; ring

/-! ### Alternating Walk Weights & Telescoping Identity -/

/-- Alternating weight `(-1)^i * c` supported on a walk of edges `e : Fin k → β`. -/
private def walkWeight (c : ℝ) {k : ℕ} (e : Fin k → β) (b : β) : ℝ :=
  ∑ i : Fin k, if e i = b then (if Even i.val then c else -c) else 0

private lemma walkWeight_eq_zero_of_not_mem (c : ℝ) {k : ℕ} (e : Fin k → β)
    {b : β} (hb : ∀ i : Fin k, e i ≠ b) : walkWeight c e b = 0 :=
  Finset.sum_eq_zero fun i _ => if_neg (hb i)

private lemma walkWeight_apply_of_inj (c : ℝ) {k : ℕ} {e : Fin k → β}
    (hinj : Function.Injective e) (i₀ : Fin k) :
    walkWeight c e (e i₀) = if Even i₀.val then c else -c := by
  unfold walkWeight
  rw [Finset.sum_eq_single i₀]
  · simp
  · intro i _ hne
    exact if_neg (fun h => hne (hinj h))
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma sum_walkWeight_at_vertex {G : Multigraph α β} (c : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (v : Fin (k + 1) → α) (e : Fin k → β)
    (he_mem : ∀ i : Fin k, e i ∈ G.edges)
    (he_ends : ∀ i : Fin k, G.ends (e i) = {v i.castSucc, v i.succ}) (u : α) :
    (∑ b ∈ G.edges, if u ∈ G.ends b then walkWeight c e b else 0) =
      (if u = v 0 then c else 0) +
      (if u = v (Fin.last k) then (if Even (k - 1) then c else -c) else 0) := by
  have hstep1 : (∑ b ∈ G.edges, if u ∈ G.ends b then walkWeight c e b else 0) =
      ∑ i : Fin k, if u ∈ G.ends (e i) then (if Even i.val then c else -c) else 0 := by
    unfold walkWeight
    calc (∑ b ∈ G.edges, if u ∈ G.ends b then
            ∑ i : Fin k, (if e i = b then (if Even i.val then c else -c) else 0) else 0)
        = ∑ b ∈ G.edges, ∑ i : Fin k,
            if u ∈ G.ends b then (if e i = b then (if Even i.val then c else -c) else 0) else 0 := by
          refine Finset.sum_congr rfl fun b _ => ?_
          split_ifs <;> simp
      _ = ∑ i : Fin k, ∑ b ∈ G.edges,
            if u ∈ G.ends b then (if e i = b then (if Even i.val then c else -c) else 0) else 0 :=
          Finset.sum_comm
      _ = ∑ i : Fin k, if u ∈ G.ends (e i) then (if Even i.val then c else -c) else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single (e i)]
          · simp
          · intro b _ hne
            by_cases h1 : u ∈ G.ends b
            · simp [h1, Ne.symm hne]
            · simp [h1]
          · intro h; exact False.elim (h (he_mem i))
  rw [hstep1]
  have hsplit : ∀ i : Fin k,
      (if u ∈ G.ends (e i) then (if Even i.val then c else -c) else 0) =
      (if u = v i.castSucc then (if Even i.val then c else -c) else 0) +
      (if u = v i.succ then (if Even i.val then c else -c) else 0) := by
    intro i
    have hcard : (G.ends (e i)).card = 2 := G.ends_card (e i) (he_mem i)
    rw [he_ends i] at hcard ⊢
    have hne : v i.castSucc ≠ v i.succ := by
      intro heq; rw [heq, Finset.pair_eq_singleton] at hcard; simp at hcard
    by_cases h1 : u = v i.castSucc
    · have h2 : u ≠ v i.succ := h1 ▸ hne
      simp [Finset.mem_insert, Finset.mem_singleton, h1, h2, hne]
    · by_cases h2 : u = v i.succ
      · simp [Finset.mem_insert, Finset.mem_singleton, h1, h2, hne.symm]
      · simp [Finset.mem_insert, Finset.mem_singleton, h1, h2]
  simp_rw [hsplit]
  clear hstep1 hsplit he_mem he_ends e
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp [Fin.sum_univ_one]
    | succ m' =>
      rw [Fin.sum_univ_castSucc]
      have hih := ih (by omega) (fun i => v i.castSucc)
      have hcast_eq : ∑ x : Fin (m' + 1),
          ((if u = v x.castSucc.castSucc then if Even x.castSucc.val then c else -c else 0) +
           (if u = v x.castSucc.succ then if Even x.castSucc.val then c else -c else 0)) =
          (if u = v 0 then c else 0) +
          (if u = v (Fin.last (m' + 1)).castSucc then
            if Even m' then c else -c else 0) := by
        have hcongr : ∑ x : Fin (m' + 1),
            ((if u = v x.castSucc.castSucc then if Even x.castSucc.val then c else -c else 0) +
             (if u = v x.castSucc.succ then if Even x.castSucc.val then c else -c else 0)) =
            ∑ x : Fin (m' + 1),
            ((if u = v x.castSucc.castSucc then if Even x.val then c else -c else 0) +
             (if u = v x.succ.castSucc then if Even x.val then c else -c else 0)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Fin.val_castSucc, ← Fin.castSucc_succ]
        rw [hcongr]
        exact hih
      rw [hcast_eq]
      have hpar : Even (m' + 1) ↔ ¬ Even m' := by
        rw [Nat.even_add_one]
      have hlast_eq : (Fin.last (m' + 1)).castSucc = (Fin.last (m' + 1)).castSucc := rfl
      have hsucc_eq : (Fin.last (m' + 1)).succ = Fin.last (m' + 1 + 1) := rfl
      rw [hsucc_eq]
      by_cases hm : Even m'
      · have hm1 : ¬ Even (m' + 1) := by rwa [hpar, not_not]
        simp only [Fin.val_last, hm, hm1, ↓reduceIte, Nat.add_sub_cancel]
        split_ifs <;> ring
      · have hm1 : Even (m' + 1) := by rwa [hpar]
        simp only [Fin.val_last, hm, hm1, ↓reduceIte, Nat.add_sub_cancel]
        split_ifs <;> ring

/-! ### Graph Decomposition when No Balanced Perturbation Exists -/

private lemma exists_other_end {G : Multigraph α β} {e : β} (he : e ∈ G.edges)
    {u : α} (hu : u ∈ G.ends e) :
    ∃ w : α, w ≠ u ∧ G.ends e = {u, w} := by
  have hcard : (G.ends e).card = 2 := G.ends_card e he
  have her_card : ((G.ends e).erase u).card = 1 := by
    rw [Finset.card_erase_of_mem hu, hcard]
  rcases Finset.card_eq_one.mp her_card with ⟨w, hw⟩
  have hwu : w ≠ u := fun h => (Finset.mem_erase.mp (hw ▸ Finset.mem_singleton_self w)).1 h
  refine ⟨w, hwu, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_cases hxu : x = u
    · left; exact hxu
    · right
      have : x ∈ (G.ends e).erase u := Finset.mem_erase.mpr ⟨hxu, hx⟩
      rw [hw] at this; exact Finset.mem_singleton.mp this
  · rintro (rfl | rfl)
    · exact hu
    · exact Finset.mem_of_mem_erase (by rw [hw]; exact Finset.mem_singleton_self _)

/-- Walking forward in a subgraph `H` where every active vertex has degree ≥ 2 produces a simple
cycle (distinct vertices `v : Fin L → α`, distinct edges `e : Fin L → β`, `L ≥ 2`). -/
private lemma exists_simple_cycle {G : Multigraph α β} {H : Finset β}
    (hH_sub : H ⊆ G.edges) (hH_ne : H.Nonempty)
    (hdeg2 : ∀ v ∈ G.verts, (∃ e ∈ H, v ∈ G.ends e) → 2 ≤ (H.filter (fun e => v ∈ G.ends e)).card) :
    ∃ (L : ℕ) (_ : 2 ≤ L) (v : Fin L → α) (e : Fin L → β),
      Function.Injective v ∧ Function.Injective e ∧
      (∀ i, v i ∈ G.verts) ∧ (∀ i, e i ∈ H) ∧
      ∀ i : Fin L, G.ends (e i) = {v i, v ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩} := by
  classical
  -- Build a maximal simple path (v_0, ..., v_k) with distinct vertices and distinct edges in H
  let ValidPath (k : ℕ) : Prop :=
    ∃ (v : Fin (k + 1) → α) (e : Fin k → β),
      Function.Injective v ∧
      (∀ i, v i ∈ G.verts) ∧ (∀ i, e i ∈ H) ∧
      ∀ i : Fin k, G.ends (e i) = {v i.castSucc, v i.succ}
  have h1 : ValidPath 1 := by
    rcases hH_ne with ⟨e₀, he₀⟩
    have hne_end : (G.ends e₀).Nonempty := Finset.card_pos.mp (by rw [G.ends_card e₀ (hH_sub he₀)]; omega)
    rcases hne_end with ⟨u₀, hu₀⟩
    rcases exists_other_end (hH_sub he₀) hu₀ with ⟨u₁, hu₁u₀, hends⟩
    refine ⟨fun i => if i.val = 0 then u₀ else u₁, fun _ => e₀, ?_, ?_, fun _ => he₀, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [hu₁u₀.symm]
    · intro i; fin_cases i
      · exact G.ends_sub e₀ (hH_sub he₀) hu₀
      · exact G.ends_sub e₀ (hH_sub he₀) (hends ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · intro i; fin_cases i; exact hends
  -- Any valid path has k + 1 ≤ G.verts.card, so there is a maximum k
  have hbdd : ∀ k, ValidPath k → k ≤ G.verts.card := by
    rintro k ⟨v, _, hv_inj, hv_mem, _, _⟩
    have hsub : Finset.univ.image v ⊆ G.verts := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hv_mem i
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hv_inj, Finset.card_fin] at hle
    omega
  -- Pick maximum k ≤ G.verts.card with ValidPath k
  let ks := (Finset.range (G.verts.card + 1)).filter (fun k => ValidPath k)
  have hks_ne : ks.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
    have := hbdd 1 h1; omega), h1⟩⟩
  let k := ks.max' hks_ne
  have hk_valid : ValidPath k := (Finset.mem_filter.mp (Finset.max'_mem ks hks_ne)).2
  have hk_ge1 : 1 ≤ k := Finset.le_max' ks 1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
    have := hbdd 1 h1; omega), h1⟩)
  have hk_max : ¬ ValidPath (k + 1) := by
    intro hkp1
    have hmem : k + 1 ∈ ks := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := hbdd (k + 1) hkp1; omega), hkp1⟩
    have := Finset.le_max' ks (k + 1) hmem
    omega
  rcases hk_valid with ⟨v, e, hv_inj, hv_mem, he_mem, he_ends⟩
  -- At the last vertex v (Fin.last k), there is an edge f ∈ H distinct from e ⟨k - 1, _⟩
  let elast := e ⟨k - 1, by omega⟩
  have hlast_in_elast : v (Fin.last k) ∈ G.ends elast := by
    have heq := he_ends ⟨k - 1, by omega⟩
    have hsucc : (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k := by ext; simp; omega
    rw [heq, hsucc]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hdeg := hdeg2 (v (Fin.last k)) (hv_mem (Fin.last k)) ⟨elast, he_mem _, hlast_in_elast⟩
  have hex_f : ∃ f ∈ H, v (Fin.last k) ∈ G.ends f ∧ f ≠ elast := by
    have hne_er : ((H.filter (fun f => v (Fin.last k) ∈ G.ends f)).erase elast).Nonempty := by
      refine Finset.card_pos.mp ?_
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he_mem _, hlast_in_elast⟩)]
      omega
    rcases hne_er with ⟨f, hf⟩
    rcases Finset.mem_erase.mp hf with ⟨hfne, hff⟩
    rcases Finset.mem_filter.mp hff with ⟨hfH, hfv⟩
    exact ⟨f, hfH, hfv, hfne⟩
  rcases hex_f with ⟨f, hfH, hfv, hfne⟩
  rcases exists_other_end (hH_sub hfH) hfv with ⟨w, hwne, hf_ends⟩
  -- By maximality of k, w must already appear among {v 0, ..., v k}
  have hw_in : ∃ j : Fin (k + 1), v j = w := by
    by_contra h
    push Not at h
    apply hk_max
    refine ⟨Fin.snoc v w, Fin.snoc e f, ?_, ?_, ?_, ?_⟩
    · intro i₁ i₂
      refine Fin.lastCases ?_ (fun i₁' => ?_) i₁ <;> refine Fin.lastCases ?_ (fun i₂' => ?_) i₂
      · intro _; rfl
      · intro heq; simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
        exact False.elim (h i₂' heq.symm)
      · intro heq; simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
        exact False.elim (h i₁' heq)
      · intro heq; simp only [Fin.snoc_castSucc] at heq
        exact congrArg Fin.castSucc (hv_inj heq)
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [Fin.snoc_last]
        exact G.ends_sub f (hH_sub hfH) (hf_ends ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · simp only [Fin.snoc_castSucc]; exact hv_mem i'
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [Fin.snoc_last]; exact hfH
      · simp only [Fin.snoc_castSucc]; exact he_mem i'
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [Fin.snoc_last]
        have h2 : (Fin.last k).succ = Fin.last (k + 1) := rfl
        rw [Fin.snoc_castSucc, h2, Fin.snoc_last, hf_ends]
      · simp only [Fin.snoc_castSucc]
        rw [← Fin.castSucc_succ, Fin.snoc_castSucc]
        exact he_ends i'
  rcases hw_in with ⟨j, hjw⟩
  have hj_lt : j.val < k := by
    have hjne : j ≠ Fin.last k := fun heq => hwne (by rw [← hjw, heq])
    have := j.isLt; have := Fin.val_ne_of_ne hjne; simp at this; omega
  set L := k - j.val + 1
  -- Check L ≥ 2: always true since j.val < k!
  -- Wait: if j.val = k - 1, then L = 2, and f ≠ elast is a parallel 2-cycle!
  have hL2 : 2 ≤ L := by omega
  let vc : Fin L → α := fun i => v ⟨j.val + i.val, by omega⟩
  let ec : Fin L → β := fun i =>
    if hi : i.val < k - j.val then e ⟨j.val + i.val, by omega⟩ else f
  have hvc_inj : Function.Injective vc := by
    intro i₁ i₂ heq
    have := hv_inj heq
    have : j.val + i₁.val = j.val + i₂.val := congrArg Fin.val this
    ext; omega
  have hec_mem : ∀ i : Fin L, ec i ∈ H := by
    intro i; simp only [ec]; split_ifs
    · exact he_mem _
    · exact hfH
  have hec_ends : ∀ i : Fin L, G.ends (ec i) = {vc i, vc ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩} := by
    intro i
    simp only [ec]
    by_cases hi : i.val < k - j.val
    · rw [dif_pos hi, he_ends ⟨j.val + i.val, by omega⟩]
      have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [vc, Fin.castSucc_mk, Fin.succ_mk, hmod, Nat.add_assoc]
    · rw [dif_neg hi]
      have hival : i.val = k - j.val := by have := i.isLt; omega
      have hmod : (i.val + 1) % L = 0 := by
        have : i.val + 1 = L := by omega
        rw [this, Nat.mod_self]
      have hvi : vc i = v (Fin.last k) := by
        simp only [vc]; congr 1; ext; simp; omega
      have hv0 : vc ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = w := by
        simp only [vc, hmod, add_zero, Fin.eta, hjw]
      rw [hvi, hv0, hf_ends]
  have hec_inj : Function.Injective ec := by
    intro i₁ i₂ heq
    by_cases h1 : i₁.val < k - j.val <;> by_cases h2 : i₂.val < k - j.val
    · -- Both are edges e (j + i₁) and e (j + i₂); compare endpoint sets!
      have hend : G.ends (ec i₁) = G.ends (ec i₂) := congrArg G.ends heq
      rw [hec_ends i₁, hec_ends i₂] at hend
      have hm1 : (i₁.val + 1) % L = i₁.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hm2 : (i₂.val + 1) % L = i₂.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hmem : vc i₁ ∈ ({vc i₂, vc ⟨(i₂.val + 1) % L, Nat.mod_lt _ (by omega)⟩} : Finset α) := by
        rw [← hend]; exact Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact hvc_inj h
      · have hmem' : vc ⟨(i₁.val + 1) % L, Nat.mod_lt _ (by omega)⟩ ∈
            ({vc i₂, vc ⟨(i₂.val + 1) % L, Nat.mod_lt _ (by omega)⟩} : Finset α) := by
          rw [← hend]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem'
        have h1' : i₁.val = (i₂.val + 1) % L := congrArg Fin.val (hvc_inj h)
        rcases hmem' with h' | h'
        · have h2' : (i₁.val + 1) % L = i₂.val := congrArg Fin.val (hvc_inj h')
          omega
        · have h2' : (i₁.val + 1) % L = (i₂.val + 1) % L := congrArg Fin.val (hvc_inj h')
          omega
    · exfalso
      -- ec i₁ = e (j + i₁) and ec i₂ = f; if equal, compare endpoints!
      have hi₂ : i₂.val = k - j.val := by have := i₂.isLt; omega
      simp only [ec, dif_pos h1, dif_neg h2] at heq
      by_cases hj1 : j.val + i₁.val = k - 1
      · have : e ⟨j.val + i₁.val, by omega⟩ = elast := by congr 1; ext; exact hj1
        rw [this] at heq; exact hfne heq.symm
      · have hend : G.ends (e ⟨j.val + i₁.val, by omega⟩) = G.ends f := congrArg G.ends heq
        rw [he_ends _, hf_ends] at hend
        simp only [Fin.castSucc_mk, Fin.succ_mk] at hend
        have hmem : v (Fin.last k) ∈ ({v ⟨j.val + i₁.val, by omega⟩, v ⟨j.val + i₁.val + 1, by omega⟩} : Finset α) := by
          rw [hend]; exact Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · have := congrArg Fin.val (hv_inj h); simp at this; omega
        · have := congrArg Fin.val (hv_inj h); simp at this; omega
    · exfalso
      have hi₁ : i₁.val = k - j.val := by have := i₁.isLt; omega
      simp only [ec, dif_neg h1, dif_pos h2] at heq
      by_cases hj2 : j.val + i₂.val = k - 1
      · have : e ⟨j.val + i₂.val, by omega⟩ = elast := by congr 1; ext; exact hj2
        rw [this] at heq; exact hfne heq
      · have hend : G.ends f = G.ends (e ⟨j.val + i₂.val, by omega⟩) := congrArg G.ends heq
        rw [he_ends _, hf_ends] at hend
        simp only [Fin.castSucc_mk, Fin.succ_mk] at hend
        have hmem : v (Fin.last k) ∈ ({v ⟨j.val + i₂.val, by omega⟩, v ⟨j.val + i₂.val + 1, by omega⟩} : Finset α) := by
          rw [← hend]; exact Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · have := congrArg Fin.val (hv_inj h); simp at this; omega
        · have := congrArg Fin.val (hv_inj h); simp at this; omega
    · ext; have := i₁.isLt; have := i₂.isLt; omega
  exact ⟨L, hL2, vc, ec, hvc_inj, hec_inj, fun i => hv_mem _, hec_mem, hec_ends⟩

/-- An even simple cycle in `S` immediately yields a nonzero balanced perturbation supported on `S`. -/
private lemma balanced_of_even_cycle {G : Multigraph α β} {x : β → ℝ}
    {L : ℕ} (hL2 : 2 ≤ L) (hLeven : Even L)
    (v : Fin L → α) (e : Fin L → β)
    (he_inj : Function.Injective e)
    (he_supp : ∀ i, e i ∈ G.edges ∧ 0 < x (e i))
    (he_ends : ∀ i : Fin L, G.ends (e i) = {v i, v ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩}) :
    ∃ d : β → ℝ, (∀ b, x b = 0 → d b = 0) ∧ (∃ b ∈ G.edges, d b ≠ 0) ∧
      ∀ u ∈ G.verts, (∑ b ∈ G.edges, if u ∈ G.ends b then d b else 0) = 0 := by
  classical
  let v' : Fin (L + 1) → α := fun i => if hi : i.val < L then v ⟨i.val, hi⟩ else v ⟨0, by omega⟩
  have hv'_ends : ∀ i : Fin L, G.ends (e i) = {v' i.castSucc, v' i.succ} := by
    intro i
    rw [he_ends i]
    have h1 : v' i.castSucc = v i := by simp [v', i.isLt]
    have h2 : v' i.succ = v ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
      simp only [v', Fin.val_succ]
      by_cases hlt : i.val + 1 < L
      · rw [dif_pos hlt]; congr 1; ext; exact (Nat.mod_eq_of_lt hlt).symm
      · rw [dif_neg hlt]
        have heq : i.val + 1 = L := by have := i.isLt; omega
        congr 1; ext; simp [heq]
    rw [h1, h2]
  refine ⟨walkWeight 1 e, ?_, ?_, ?_⟩
  · intro b hxb
    refine walkWeight_eq_zero_of_not_mem 1 e fun i hi => ?_
    have := (he_supp i).2
    rw [hi, hxb] at this; linarith
  · refine ⟨e ⟨0, by omega⟩, (he_supp ⟨0, by omega⟩).1, ?_⟩
    rw [walkWeight_apply_of_inj 1 he_inj ⟨0, by omega⟩]
    simp
  · intro u _
    rw [sum_walkWeight_at_vertex 1 (by omega) v' e (fun i => (he_supp i).1) hv'_ends u]
    have hv0 : v' 0 = v ⟨0, by omega⟩ := by simp [v', (by omega : 0 < L)]
    have hvL : v' (Fin.last L) = v ⟨0, by omega⟩ := by simp [v']
    have hodd : ¬ Even (L - 1) := by
      rcases hLeven with ⟨m, hm⟩
      have hm1 : 1 ≤ m := by omega
      intro ⟨k, hk⟩; omega
    rw [hv0, hvL, if_neg hodd]
    split_ifs <;> ring

/-- If an odd cycle `C` in `H` (edges with `0 < x e < 1`) has an outgoing edge `f ∈ H \ C.edgeSet`
meeting `C.vertSet`, then there exists a nonzero balanced perturbation supported on `H`. -/
private lemma balanced_of_cycle_plus_extra {G : Multigraph α β} {x : β → ℝ}
    {H : Finset β} (hH_sub : ∀ e ∈ H, e ∈ G.edges ∧ 0 < x e)
    (hdeg2 : ∀ v ∈ G.verts, (∃ e ∈ H, v ∈ G.ends e) → 2 ≤ (H.filter (fun e => v ∈ G.ends e)).card)
    (C : OddCycle G) (hC_H : ∀ i, C.edge i ∈ H)
    {f₀ : β} (hf₀H : f₀ ∈ H) (hf₀_nC : f₀ ∉ C.edgeSet)
    {i₀ : Fin C.len} (hf₀_u : C.vtx i₀ ∈ G.ends f₀) :
    ∃ d : β → ℝ, (∀ b, x b = 0 → d b = 0) ∧ (∃ b ∈ G.edges, d b ≠ 0) ∧
      ∀ u ∈ G.verts, (∑ b ∈ G.edges, if u ∈ G.ends b then d b else 0) = 0 := by
  classical
  -- Helper: starting from u₀ = C.vtx i₀ along f₀, build a maximal simple path (v_0,...,v_k)
  -- with v_0 = C.vtx i₀, e_0 = f₀, all v_1,...,v_k distinct and outside C.vertSet, all edges in H \ C.edgeSet
  -- Wait: first check the other endpoint w₀ of f₀!
  rcases exists_other_end (hH_sub f₀ hf₀H).1 hf₀_u with ⟨w₀, hw₀ne, hf₀_ends⟩
  -- Helper to combine an ear path P from C.vtx i_a to C.vtx i_b (edges disjoint from C.edgeSet)
  -- into a balanced perturbation!
  have ear_gives_bal : ∀ (p : ℕ) (hp : 1 ≤ p) (vp : Fin (p + 1) → α) (ep : Fin p → β),
      Function.Injective ep →
      (∀ t, ep t ∈ H ∧ ep t ∉ C.edgeSet) →
      (∀ t, G.ends (ep t) = {vp t.castSucc, vp t.succ}) →
      vp 0 = C.vtx i₀ →
      ∀ i₁ : Fin C.len, vp (Fin.last p) = C.vtx i₁ →
      ∃ d : β → ℝ, (∀ b, x b = 0 → d b = 0) ∧ (∃ b ∈ G.edges, d b ≠ 0) ∧
        ∀ u ∈ G.verts, (∑ b ∈ G.edges, if u ∈ G.ends b then d b else 0) = 0 := by
    intro p hp vp ep hep_inj hep_H hep_ends hvp0 i₁ hvpL
    -- Rotated cycle edges starting at i₀: eC t := C.edge ((i₀ + t) % L)
    let L := C.len
    have hL3 : 3 ≤ L := C.len_ge3
    let vC : Fin (L + 1) → α := fun t => C.vtx ⟨(i₀.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
    let eC : Fin L → β := fun t => C.edge ⟨(i₀.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
    have heC_inj : Function.Injective eC := by
      intro t₁ t₂ heq
      have h1 := congrArg Fin.val (C.edge_inj heq)
      simp only at h1
      have ht1 := t₁.isLt; have ht2 := t₂.isLt; have hi0 := i₀.isLt
      ext
      by_cases a1 : i₀.val + t₁.val < L <;> by_cases a2 : i₀.val + t₂.val < L
      · rw [Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt a2] at h1; omega
      · rw [Nat.mod_eq_of_lt a1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt a2] at h1; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
    have heC_ends : ∀ t : Fin L, G.ends (eC t) = {vC t.castSucc, vC t.succ} := by
      intro t
      simp only [eC, vC]
      rw [C.edge_ends]
      congr 1; congr 1; congr 1; ext
      simp only [Fin.val_succ]
      rw [Nat.mod_add_mod, Nat.add_assoc]
    -- Case 1: i₁ = i₀ (closed loop back to i₀ of length p)
    by_cases hi10 : i₁ = i₀
    · subst hi10
      by_cases hpeven : Even p
      · -- Even closed walk ep -> balanced!
        refine ⟨walkWeight 1 ep, ?_, ?_, ?_⟩
        · intro b hxb
          exact walkWeight_eq_zero_of_not_mem 1 ep fun t ht => by
            have := (hH_sub (ep t) (hep_H t).1).2; rw [ht, hxb] at this; linarith
        · refine ⟨ep ⟨0, by omega⟩, (hH_sub _ (hep_H _).1).1, ?_⟩
          rw [walkWeight_apply_of_inj 1 hep_inj ⟨0, by omega⟩]; simp
        · intro u _
          rw [sum_walkWeight_at_vertex 1 hp vp ep (fun t => (hH_sub _ (hep_H t).1).1) hep_ends u]
          have hodd : ¬ Even (p - 1) := by rcases hpeven with ⟨m, hm⟩; intro ⟨n, hn⟩; omega
          rw [hvp0, hvpL, if_neg hodd]
          by_cases hu : u = C.vtx i₁ <;> simp [hu]
      · -- Odd closed walk ep sharing vertex C.vtx i₀ with odd cycle C!
        have hp_odd : Even (p - 1) := by
          rcases Nat.even_or_odd (p - 1) with he | ho
          · exact he
          · exfalso; apply hpeven; rcases ho with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
        have hL_even : Even (L - 1) := by
          rcases C.odd_len with ⟨m, hm⟩; exact ⟨m, by omega⟩
        refine ⟨fun b => walkWeight 1 eC b + walkWeight (-1) ep b, ?_, ?_, ?_⟩
        · intro b hxb
          dsimp only
          have h1 := walkWeight_eq_zero_of_not_mem 1 eC fun t ht => by
            have := (hH_sub (eC t) (hC_H _)).2; rw [ht, hxb] at this; linarith
          have h2 := walkWeight_eq_zero_of_not_mem (-1) ep fun t ht => by
            have := (hH_sub (ep t) (hep_H t).1).2; rw [ht, hxb] at this; linarith
          rw [h1, h2]; ring
        · refine ⟨ep ⟨0, by omega⟩, (hH_sub _ (hep_H _).1).1, ?_⟩
          dsimp only
          have h1 : walkWeight 1 eC (ep ⟨0, by omega⟩) = 0 :=
            walkWeight_eq_zero_of_not_mem 1 eC fun t ht =>
              (hep_H ⟨0, by omega⟩).2 (by rw [← ht]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
          rw [h1, walkWeight_apply_of_inj (-1) hep_inj ⟨0, by omega⟩]
          norm_num
        · intro u _
          have hsum_add : (∑ b ∈ G.edges, if u ∈ G.ends b then
                (walkWeight 1 eC b + walkWeight (-1) ep b) else 0) =
              (∑ b ∈ G.edges, if u ∈ G.ends b then walkWeight 1 eC b else 0) +
              (∑ b ∈ G.edges, if u ∈ G.ends b then walkWeight (-1) ep b else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
          dsimp only
          rw [hsum_add,
            sum_walkWeight_at_vertex 1 (by omega) vC eC (fun t => C.edge_mem _) heC_ends u,
            sum_walkWeight_at_vertex (-1) hp vp ep (fun t => (hH_sub _ (hep_H t).1).1) hep_ends u]
          have hvC0 : vC 0 = C.vtx i₁ := by simp [vC, L, Nat.mod_eq_of_lt i₁.isLt]
          have hvCL : vC (Fin.last L) = C.vtx i₁ := by
            simp [vC, L, Nat.add_mod_right, Nat.mod_eq_of_lt i₁.isLt]
          rw [hvC0, hvCL, hvp0, hvpL, if_pos hL_even, if_pos hp_odd]
          by_cases hu : u = C.vtx i₁ <;> simp [hu] <;> ring
    · -- Case 2: i₁ ≠ i₀! Let d_arc := (i₁ + L - i₀) % L ∈ {1, ..., L - 1}.
      -- Forward arc from i₀ to i₁ has length d_arc; backward arc from i₁ to i₀ has length L - d_arc.
      -- Since L is odd, one of d_arc and L - d_arc has the SAME parity as p!
      set d_arc := (i₁.val + L - i₀.val) % L
      have hd_pos : 1 ≤ d_arc := by
        have hne_val : i₁.val ≠ i₀.val := Fin.val_ne_of_ne hi10
        have hi0 := i₀.isLt; have hi1 := i₁.isLt
        by_cases hlt : i₀.val < i₁.val
        · have : d_arc = i₁.val - i₀.val := by
            simp only [d_arc]
            have : i₁.val + L - i₀.val = (i₁.val - i₀.val) + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have : d_arc = i₁.val + L - i₀.val := Nat.mod_eq_of_lt (by omega)
          omega
      have hd_lt : d_arc < L := Nat.mod_lt _ (by omega)
      have hvC_d : vC ⟨d_arc, by omega⟩ = C.vtx i₁ := by
        simp only [vC]; congr 1; ext; dsimp only
        have hi0 := i₀.isLt; have hi1 := i₁.isLt
        by_cases hlt : i₀.val < i₁.val
        · have hd_eq : d_arc = i₁.val - i₀.val := by
            simp only [d_arc]
            have : i₁.val + L - i₀.val = (i₁.val - i₀.val) + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hd_eq, Nat.add_sub_of_le (by omega), Nat.mod_eq_of_lt hi1]
        · have hd_eq : d_arc = i₁.val + L - i₀.val := Nat.mod_eq_of_lt (by omega)
          rw [hd_eq]
          have : i₀.val + (i₁.val + L - i₀.val) = i₁.val + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi1]
      have hvC0 : vC 0 = C.vtx i₀ := by simp [vC, L, Nat.mod_eq_of_lt i₀.isLt]
      have hvCL : vC (Fin.last L) = C.vtx i₀ := by
        simp [vC, L, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.isLt]
      by_cases hsame : Even d_arc ↔ Even p
      · let vA : Fin (d_arc + 1) → α := fun t => vC ⟨t.val, by omega⟩
        let eA : Fin d_arc → β := fun t => eC ⟨t.val, by omega⟩
        have heA_ends : ∀ t : Fin d_arc, G.ends (eA t) = {vA t.castSucc, vA t.succ} :=
          fun t => heC_ends ⟨t.val, by omega⟩
        refine ⟨fun b => walkWeight 1 ep b + walkWeight (-1) eA b, ?_, ?_, ?_⟩
        · intro b hxb
          dsimp only
          have h1 := walkWeight_eq_zero_of_not_mem 1 ep fun t ht => by
            have := (hH_sub (ep t) (hep_H t).1).2; rw [ht, hxb] at this; linarith
          have h2 := walkWeight_eq_zero_of_not_mem (-1) eA fun t ht => by
            have := (hH_sub (eA t) (hC_H _)).2; rw [ht, hxb] at this; linarith
          rw [h1, h2]; ring
        · refine ⟨ep ⟨0, by omega⟩, (hH_sub _ (hep_H _).1).1, ?_⟩
          dsimp only
          have h2 : walkWeight (-1) eA (ep ⟨0, by omega⟩) = 0 :=
            walkWeight_eq_zero_of_not_mem (-1) eA fun t ht =>
              (hep_H ⟨0, by omega⟩).2 (by rw [← ht]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
          rw [h2, walkWeight_apply_of_inj 1 hep_inj ⟨0, by omega⟩]; norm_num
        · intro u _
          have hsum_add : (∑ b ∈ G.edges, if u ∈ G.ends b then
                walkWeight 1 ep b + walkWeight (-1) eA b else 0) =
              (∑ b ∈ G.edges, if u ∈ G.ends b then walkWeight 1 ep b else 0) +
              (∑ b ∈ G.edges, if u ∈ G.ends b then walkWeight (-1) eA b else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
          rw [hsum_add,
            sum_walkWeight_at_vertex 1 hp vp ep (fun t => (hH_sub _ (hep_H t).1).1) hep_ends u,
            sum_walkWeight_at_vertex (-1) hd_pos vA eA (fun t => C.edge_mem _) heA_ends u]
          have hvA0 : vA 0 = C.vtx i₀ := hvC0
          have hvAL : vA (Fin.last d_arc) = C.vtx i₁ := hvC_d
          have hpar_eq : Even (d_arc - 1) ↔ Even (p - 1) := by
            have h1 : Even d_arc ↔ ¬ Even (d_arc - 1) := by
              have : d_arc = (d_arc - 1) + 1 := by omega
              conv_lhs => rw [this]
              exact Nat.even_add_one
            have h2 : Even p ↔ ¬ Even (p - 1) := by
              have : p = (p - 1) + 1 := by omega
              conv_lhs => rw [this]
              exact Nat.even_add_one
            tauto
          rw [hvp0, hvpL, hvA0, hvAL]
          by_cases hp1 : Even (p - 1)
          · have hd1 : Even (d_arc - 1) := hpar_eq.mpr hp1
            rw [if_pos hp1, if_pos hd1]
            by_cases h1 : u = C.vtx i₀ <;> by_cases h2 : u = C.vtx i₁ <;> simp [h1, h2] <;> split_ifs <;> ring
          · have hd1 : ¬ Even (d_arc - 1) := fun h => hp1 (hpar_eq.mp h)
            rw [if_neg hp1, if_neg hd1]
            by_cases h1 : u = C.vtx i₀ <;> by_cases h2 : u = C.vtx i₁ <;> simp [h1, h2] <;> split_ifs <;> ring
      · set b_arc := L - d_arc
        have hb_pos : 1 ≤ b_arc := by omega
        let vB : Fin (b_arc + 1) → α := fun t => vC ⟨d_arc + t.val, by omega⟩
        let eB : Fin b_arc → β := fun t => eC ⟨d_arc + t.val, by omega⟩
        have heB_ends : ∀ t : Fin b_arc, G.ends (eB t) = {vB t.castSucc, vB t.succ} := by
          intro t
          have h := heC_ends ⟨d_arc + t.val, by omega⟩
          rw [show eB t = eC ⟨d_arc + t.val, by omega⟩ from rfl, h]
          simp only [vB, Fin.castSucc_mk, Fin.succ_mk, Fin.val_castSucc, Fin.val_succ, Nat.add_assoc]
        let sB : ℝ := if Even (p - 1) then -1 else 1
        refine ⟨fun b => walkWeight 1 ep b + walkWeight sB eB b, ?_, ?_, ?_⟩
        · intro b hxb
          dsimp only
          have h1 := walkWeight_eq_zero_of_not_mem 1 ep fun t ht => by
            have := (hH_sub (ep t) (hep_H t).1).2; rw [ht, hxb] at this; linarith
          have h2 := walkWeight_eq_zero_of_not_mem sB eB fun t ht => by
            have := (hH_sub (eB t) (hC_H _)).2; rw [ht, hxb] at this; linarith
          rw [h1, h2]; ring
        · refine ⟨ep ⟨0, by omega⟩, (hH_sub _ (hep_H _).1).1, ?_⟩
          dsimp only
          have h2 : walkWeight sB eB (ep ⟨0, by omega⟩) = 0 :=
            walkWeight_eq_zero_of_not_mem sB eB fun t ht =>
              (hep_H ⟨0, by omega⟩).2 (by rw [← ht]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
          rw [h2, walkWeight_apply_of_inj 1 hep_inj ⟨0, by omega⟩]; norm_num
        · intro u _
          have hsum_add : (∑ b ∈ G.edges, if u ∈ G.ends b then
                walkWeight 1 ep b + walkWeight sB eB b else 0) =
              (∑ b ∈ G.edges, if u ∈ G.ends b then walkWeight 1 ep b else 0) +
              (∑ b ∈ G.edges, if u ∈ G.ends b then walkWeight sB eB b else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
          rw [hsum_add,
            sum_walkWeight_at_vertex 1 hp vp ep (fun t => (hH_sub _ (hep_H t).1).1) hep_ends u,
            sum_walkWeight_at_vertex sB hb_pos vB eB (fun t => C.edge_mem _) heB_ends u]
          have hvB0 : vB 0 = C.vtx i₁ := by simpa [vB] using hvC_d
          have hvBL : vB (Fin.last b_arc) = C.vtx i₀ := by
            have : (⟨d_arc + b_arc, by omega⟩ : Fin (L + 1)) = Fin.last L := by ext; simp; omega
            simp only [vB, Fin.val_last, this, hvCL]
          have hb_par : Even (b_arc - 1) ↔ Even (p - 1) := by
            rcases C.odd_len with ⟨m, hm⟩
            have : Even d_arc ↔ ¬ Even b_arc := by
              constructor
              · rintro ⟨a, ha⟩ ⟨b, hb⟩; omega
              · intro hnb
                rcases Nat.even_or_odd d_arc with hd | ⟨a, ha⟩
                · exact hd
                · exfalso; apply hnb; exact ⟨m - a, by omega⟩
            have h1 : Even b_arc ↔ ¬ Even (b_arc - 1) := by
              have hbe : b_arc = (b_arc - 1) + 1 := by omega
              rw [hbe]; exact Nat.even_add_one
            have h2 : Even p ↔ ¬ Even (p - 1) := by
              have hpe : p = (p - 1) + 1 := by omega
              rw [hpe]; exact Nat.even_add_one
            tauto
          rw [hvp0, hvpL, hvB0, hvBL]
          by_cases hp1 : Even (p - 1)
          · have hb1 : Even (b_arc - 1) := hb_par.mpr hp1
            dsimp only [sB]; rw [if_pos hp1, if_pos hb1]
            by_cases h1 : u = C.vtx i₀ <;> by_cases h2 : u = C.vtx i₁ <;> simp [h1, h2] <;> split_ifs <;> ring
          · have hb1 : ¬ Even (b_arc - 1) := fun h => hp1 (hb_par.mp h)
            dsimp only [sB]; rw [if_neg hp1, if_neg hb1]
            by_cases h1 : u = C.vtx i₀ <;> by_cases h2 : u = C.vtx i₁ <;> simp [h1, h2] <;> split_ifs <;> ring
  -- Now if w₀ ∈ C.vertSet, f₀ itself is a length-1 ear!
  by_cases hw₀C : w₀ ∈ C.vertSet
  · rcases Finset.mem_image.mp hw₀C with ⟨i₁, _, hi₁⟩
    exact ear_gives_bal 1 (by omega)
      (fun t => if t.val = 0 then C.vtx i₀ else w₀) (fun _ => f₀)
      (fun a b _ => Subsingleton.elim a b)
      (fun _ => ⟨hf₀H, hf₀_nC⟩)
      (fun t => by fin_cases t; exact hf₀_ends)
      rfl i₁ (by simp [hi₁])
  -- Otherwise w₀ ∉ C.vertSet: extend a maximal simple path outside C.vertSet!
  let OutPath (k : ℕ) : Prop :=
    1 ≤ k ∧ ∃ (vp : Fin (k + 1) → α) (ep : Fin k → β),
      Function.Injective vp ∧
      vp 0 = C.vtx i₀ ∧
      (∀ t : Fin k, vp t.succ ∈ G.verts ∧ vp t.succ ∉ C.vertSet) ∧
      (∀ t : Fin k, ep t ∈ H ∧ ep t ∉ C.edgeSet) ∧
      (∀ t : Fin k, G.ends (ep t) = {vp t.castSucc, vp t.succ})
  have hout1 : OutPath 1 := by
    refine ⟨le_refl 1, fun t => if t.val = 0 then C.vtx i₀ else w₀, fun _ => f₀, ?_, rfl, ?_,
      fun _ => ⟨hf₀H, hf₀_nC⟩, fun t => by fin_cases t; exact hf₀_ends⟩
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [hw₀ne.symm]
    · intro t; fin_cases t
      exact ⟨G.ends_sub f₀ (hH_sub f₀ hf₀H).1 (hf₀_ends ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
        hw₀C⟩
  have hbdd : ∀ k, OutPath k → k ≤ G.verts.card := by
    rintro k ⟨_, vp, _, hvp_inj, hvp0, hvp_out, _, _⟩
    have hsub : Finset.univ.image vp ⊆ G.verts := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
      refine Fin.cases ?_ (fun t' => (hvp_out t').1) t
      rw [hvp0]; exact C.vtx_mem i₀
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hvp_inj, Finset.card_fin] at hle
    omega
  let ks := (Finset.range (G.verts.card + 1)).filter (fun k => OutPath k)
  have hks_ne : ks.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
    have := hbdd 1 hout1; omega), hout1⟩⟩
  let k := ks.max' hks_ne
  have hk_out : OutPath k := (Finset.mem_filter.mp (Finset.max'_mem ks hks_ne)).2
  have hk_max : ¬ OutPath (k + 1) := by
    intro hkp1
    have hmem : k + 1 ∈ ks := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := hbdd (k + 1) hkp1; omega), hkp1⟩
    have := Finset.le_max' ks (k + 1) hmem; omega
  rcases hk_out with ⟨hk1, vp, ep, hvp_inj, hvp0, hvp_out, hep_H, hep_ends⟩
  -- Note: ep is automatically injective because vp is injective!
  have hep_inj : Function.Injective ep := by
    intro a b hab
    have hend : G.ends (ep a) = G.ends (ep b) := congrArg G.ends hab
    rw [hep_ends a, hep_ends b] at hend
    have h1 : vp a.castSucc ∈ ({vp b.castSucc, vp b.succ} : Finset α) := by
      rw [← hend]; exact Finset.mem_insert_self _ _
    have h2 : vp a.succ ∈ ({vp b.castSucc, vp b.succ} : Finset α) := by
      rw [← hend]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h | h
    · exact Fin.castSucc_inj.mp (hvp_inj h)
    · have ha : a.val = b.val + 1 := congrArg Fin.val (hvp_inj h)
      rcases h2 with h' | h'
      · have : a.val + 1 = b.val := congrArg Fin.val (hvp_inj h'); omega
      · have : a.val + 1 = b.val + 1 := congrArg Fin.val (hvp_inj h'); omega
  -- At v_last := vp (Fin.last k) ∉ C.vertSet, pick an edge f ∈ H \ {ep (k-1)}
  let elast := ep ⟨k - 1, by omega⟩
  have hlast_out : vp (Fin.last k) ∈ G.verts ∧ vp (Fin.last k) ∉ C.vertSet := by
    have hsucc : (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k := by ext; simp; omega
    simpa [hsucc] using hvp_out ⟨k - 1, by omega⟩
  have hlast_in_elast : vp (Fin.last k) ∈ G.ends elast := by
    have heq := hep_ends ⟨k - 1, by omega⟩
    have hsucc : (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k := by ext; simp; omega
    rw [heq, hsucc]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hdeg := hdeg2 (vp (Fin.last k)) hlast_out.1 ⟨elast, (hep_H _).1, hlast_in_elast⟩
  have hex_f : ∃ f ∈ H, vp (Fin.last k) ∈ G.ends f ∧ f ≠ elast := by
    have hne_er : ((H.filter (fun f => vp (Fin.last k) ∈ G.ends f)).erase elast).Nonempty := by
      refine Finset.card_pos.mp ?_
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨(hep_H _).1, hlast_in_elast⟩)]
      omega
    rcases hne_er with ⟨f, hf⟩
    rcases Finset.mem_erase.mp hf with ⟨hfne, hff⟩
    rcases Finset.mem_filter.mp hff with ⟨hfH, hfv⟩
    exact ⟨f, hfH, hfv, hfne⟩
  rcases hex_f with ⟨f, hfH, hfv, hfne⟩
  have hf_nC : f ∉ C.edgeSet := by
    intro hfC
    rcases Finset.mem_image.mp hfC with ⟨j, _, rfl⟩
    rw [C.edge_ends j] at hfv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hfv
    rcases hfv with h | h
    · exact hlast_out.2 (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · exact hlast_out.2 (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hf_nep : ∀ t : Fin k, f ≠ ep t := by
    intro t heq
    by_cases ht : t.val = k - 1
    · have : ep t = elast := by congr 1; ext; exact ht
      exact hfne (heq.trans this)
    · have hmem : vp (Fin.last k) ∈ G.ends (ep t) := heq ▸ hfv
      rw [hep_ends t] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · have := congrArg Fin.val (hvp_inj h); simp at this; omega
      · have := congrArg Fin.val (hvp_inj h); simp at this; omega
  rcases exists_other_end (hH_sub f hfH).1 hfv with ⟨w, hwne, hf_ends⟩
  -- Case A: w ∈ C.vertSet → ear of length k + 1!
  by_cases hwC : w ∈ C.vertSet
  · rcases Finset.mem_image.mp hwC with ⟨i₁, _, hi₁⟩
    have hsnoc_inj : Function.Injective (Fin.snoc ep f) := by
      intro a b
      refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
      · intro _; rfl
      · intro hab; simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab; exact False.elim (hf_nep b' hab)
      · intro hab; simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab; exact False.elim (hf_nep a' hab.symm)
      · intro hab; simp only [Fin.snoc_castSucc] at hab; exact congrArg Fin.castSucc (hep_inj hab)
    refine ear_gives_bal (k + 1) (by omega) (Fin.snoc vp w) (Fin.snoc ep f) hsnoc_inj ?_ ?_
      (by simp [Fin.snoc_castSucc, hvp0]) i₁ (by simp [Fin.snoc_last, hi₁])
    · intro t; refine Fin.lastCases ?_ (fun t' => ?_) t
      · simp only [Fin.snoc_last]; exact ⟨hfH, hf_nC⟩
      · simp only [Fin.snoc_castSucc]; exact hep_H t'
    · intro t; refine Fin.lastCases ?_ (fun t' => ?_) t
      · simp only [Fin.snoc_last]
        have h2 : (Fin.last k).succ = Fin.last (k + 1) := rfl
        rw [Fin.snoc_castSucc, h2, Fin.snoc_last, hf_ends]
      · simp only [Fin.snoc_castSucc]
        rw [← Fin.castSucc_succ, Fin.snoc_castSucc]
        exact hep_ends t'
  -- Case B: w ∉ C.vertSet → by maximality of k, w = vp j for some 1 ≤ j < k!
  · have hw_in : ∃ j : Fin (k + 1), vp j = w := by
      by_contra h; push Not at h
      apply hk_max
      refine ⟨by omega, Fin.snoc vp w, Fin.snoc ep f, ?_, by simp [Fin.snoc_castSucc, hvp0], ?_, ?_, ?_⟩
      · intro a b
        refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
        · intro _; rfl
        · intro hab; simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab; exact False.elim (h b' hab.symm)
        · intro hab; simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab; exact False.elim (h a' hab)
        · intro hab; simp only [Fin.snoc_castSucc] at hab; exact congrArg Fin.castSucc (hvp_inj hab)
      · intro t; refine Fin.lastCases ?_ (fun t' => ?_) t
        · have h2 : (Fin.last k).succ = Fin.last (k + 1) := rfl
          rw [h2, Fin.snoc_last]
          exact ⟨G.ends_sub f (hH_sub f hfH).1 (hf_ends ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
            hwC⟩
        · rw [← Fin.castSucc_succ, Fin.snoc_castSucc]; exact hvp_out t'
      · intro t; refine Fin.lastCases ?_ (fun t' => ?_) t
        · simp only [Fin.snoc_last]; exact ⟨hfH, hf_nC⟩
        · simp only [Fin.snoc_castSucc]; exact hep_H t'
      · intro t; refine Fin.lastCases ?_ (fun t' => ?_) t
        · simp only [Fin.snoc_last]
          have h2 : (Fin.last k).succ = Fin.last (k + 1) := rfl
          rw [Fin.snoc_castSucc, h2, Fin.snoc_last, hf_ends]
        · simp only [Fin.snoc_castSucc]
          rw [← Fin.castSucc_succ, Fin.snoc_castSucc]
          exact hep_ends t'
    rcases hw_in with ⟨j, hjw⟩
    have hj_pos : 1 ≤ j.val := by
      by_contra h0
      have hj0 : j = 0 := Fin.ext (by show j.val = 0; omega)
      rw [hj0, hvp0] at hjw
      exact hwC (hjw ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hj_lt : j.val < k := by
      have hjne : j ≠ Fin.last k := fun heq => hwne (by rw [← hjw, heq])
      have := j.isLt; have := Fin.val_ne_of_ne hjne; simp at this; omega
    set L₂ := k - j.val + 1
    have hL₂2 : 2 ≤ L₂ := by omega
    let v2 : Fin (L₂ + 1) → α := fun t =>
      if ht : t.val < L₂ then vp ⟨j.val + t.val, by omega⟩ else w
    let e2 : Fin L₂ → β := fun t =>
      if ht : t.val < k - j.val then ep ⟨j.val + t.val, by omega⟩ else f
    have he2_inj : Function.Injective e2 := by
      intro a b hab
      by_cases ha : a.val < k - j.val <;> by_cases hb : b.val < k - j.val
      · simp only [e2, dif_pos ha, dif_pos hb] at hab
        have hv := congrArg Fin.val (hep_inj hab); simp only at hv; ext; omega
      · simp only [e2, dif_pos ha, dif_neg hb] at hab
        exact False.elim (hf_nep _ hab.symm)
      · simp only [e2, dif_neg ha, dif_pos hb] at hab
        exact False.elim (hf_nep _ hab)
      · ext; have := a.isLt; have := b.isLt; omega
    have he2_H : ∀ t : Fin L₂, e2 t ∈ H ∧ e2 t ∉ C.edgeSet := by
      intro t; simp only [e2]; split_ifs
      · exact hep_H _
      · exact ⟨hfH, hf_nC⟩
    have he2_ends : ∀ t : Fin L₂, G.ends (e2 t) = {v2 t.castSucc, v2 t.succ} := by
      intro t
      simp only [e2]
      by_cases ht : t.val < k - j.val
      · rw [dif_pos ht, hep_ends ⟨j.val + t.val, by omega⟩]
        simp only [v2, Fin.val_castSucc, Fin.val_succ, dif_pos (by omega : t.val < L₂),
          dif_pos (by omega : t.val + 1 < L₂), Fin.castSucc_mk, Fin.succ_mk, Nat.add_assoc]
      · rw [dif_neg ht]
        have htval : t.val = k - j.val := by have := t.isLt; omega
        have h1 : v2 t.castSucc = vp (Fin.last k) := by
          simp only [v2, Fin.val_castSucc, dif_pos t.isLt]; congr 1; ext; simp; omega
        have h2 : v2 t.succ = w := by
          simp only [v2, Fin.val_succ, dif_neg (by omega : ¬ t.val + 1 < L₂)]
        rw [h1, h2, hf_ends]
    -- If L₂ is even, walkWeight 1 e2 is ALREADY balanced!
    by_cases hL₂even : Even L₂
    · refine ⟨walkWeight 1 e2, ?_, ?_, ?_⟩
      · intro b hxb
        exact walkWeight_eq_zero_of_not_mem 1 e2 fun t ht => by
          have := (hH_sub (e2 t) (he2_H t).1).2; rw [ht, hxb] at this; linarith
      · refine ⟨e2 ⟨0, by omega⟩, (hH_sub _ (he2_H _).1).1, ?_⟩
        rw [walkWeight_apply_of_inj 1 he2_inj ⟨0, by omega⟩]; simp
      · intro u _
        rw [sum_walkWeight_at_vertex 1 (by omega) v2 e2 (fun t => (hH_sub _ (he2_H t).1).1) he2_ends u]
        have hv20 : v2 0 = w := by simp [v2, (by omega : 0 < L₂), hjw]
        have hv2L : v2 (Fin.last L₂) = w := by simp [v2]
        have hodd : ¬ Even (L₂ - 1) := by rcases hL₂even with ⟨m, hm⟩; intro ⟨n, hn⟩; omega
        rw [hv20, hv2L, if_neg hodd]; split_ifs <;> ring
    -- Otherwise L₂ is odd! Dumbbell: C (weight 1) + bridge P = ep[0..j-1] (weight -2) + O₂ (weight s₂)!
    · set p := j.val
      have hp1 : 1 ≤ p := hj_pos
      let vP : Fin (p + 1) → α := fun t => vp ⟨t.val, by omega⟩
      let eP : Fin p → β := fun t => ep ⟨t.val, by omega⟩
      have heP_ends : ∀ t : Fin p, G.ends (eP t) = {vP t.castSucc, vP t.succ} :=
        fun t => hep_ends ⟨t.val, by omega⟩
      let L := C.len
      have hL3 : 3 ≤ L := C.len_ge3
      let vC : Fin (L + 1) → α := fun t => C.vtx ⟨(i₀.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
      let eC : Fin L → β := fun t => C.edge ⟨(i₀.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
      have heC_ends : ∀ t : Fin L, G.ends (eC t) = {vC t.castSucc, vC t.succ} := by
        intro t; simp only [eC, vC]; rw [C.edge_ends]; congr 1; congr 1; congr 1; ext
        simp only [Fin.val_succ]; rw [Nat.mod_add_mod, Nat.add_assoc]
      let s₂ : ℝ := if Even (p - 1) then 1 else -1
      let d : β → ℝ := fun b => walkWeight 1 eC b + walkWeight (-2) eP b + walkWeight s₂ e2 b
      refine ⟨d, ?_, ?_, ?_⟩
      · intro b hxb
        have h1 := walkWeight_eq_zero_of_not_mem 1 eC fun t ht => by
          have := (hH_sub (eC t) (hC_H _)).2; rw [ht, hxb] at this; linarith
        have h2 := walkWeight_eq_zero_of_not_mem (-2) eP fun t ht => by
          have := (hH_sub (eP t) (hep_H _).1).2; rw [ht, hxb] at this; linarith
        have h3 := walkWeight_eq_zero_of_not_mem s₂ e2 fun t ht => by
          have := (hH_sub (e2 t) (he2_H t).1).2; rw [ht, hxb] at this; linarith
        simp only [d, h1, h2, h3]; ring
      · -- At b = f (= e2 (Fin.last (k - j.val))), walkWeight 1 eC f = 0, walkWeight (-2) eP f = 0, walkWeight s₂ e2 f = ±s₂ ≠ 0!
        refine ⟨f, (hH_sub f hfH).1, ?_⟩
        have h1 : walkWeight 1 eC f = 0 :=
          walkWeight_eq_zero_of_not_mem 1 eC fun t ht =>
            hf_nC (ht ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have h2 : walkWeight (-2) eP f = 0 :=
          walkWeight_eq_zero_of_not_mem (-2) eP fun t ht => hf_nep _ ht.symm
        have hf_eq : e2 ⟨k - j.val, by omega⟩ = f := by simp [e2]
        have h3 : walkWeight s₂ e2 f = if Even (k - j.val) then s₂ else -s₂ := by
          rw [← hf_eq, walkWeight_apply_of_inj s₂ he2_inj ⟨k - j.val, by omega⟩]
        simp only [d, h1, h2, h3, s₂]
        split_ifs <;> norm_num
      · intro u _
        have hsum_add : (∑ b ∈ G.edges, if u ∈ G.ends b then d b else 0) =
            (∑ b ∈ G.edges, if u ∈ G.ends b then walkWeight 1 eC b else 0) +
            (∑ b ∈ G.edges, if u ∈ G.ends b then walkWeight (-2) eP b else 0) +
            (∑ b ∈ G.edges, if u ∈ G.ends b then walkWeight s₂ e2 b else 0) := by
          simp only [d, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
        rw [hsum_add,
          sum_walkWeight_at_vertex 1 (by omega) vC eC (fun t => C.edge_mem _) heC_ends u,
          sum_walkWeight_at_vertex (-2) hp1 vP eP (fun t => (hH_sub _ (hep_H _).1).1) heP_ends u,
          sum_walkWeight_at_vertex s₂ (by omega) v2 e2 (fun t => (hH_sub _ (he2_H t).1).1) he2_ends u]
        have hvC0 : vC 0 = C.vtx i₀ := by simp [vC, L, Nat.mod_eq_of_lt i₀.isLt]
        have hvCL : vC (Fin.last L) = C.vtx i₀ := by
          simp [vC, L, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.isLt]
        have hvP0 : vP 0 = C.vtx i₀ := by
          have : (⟨(0 : Fin (p + 1)).val, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext rfl
          simpa [vP, this] using hvp0
        have hvPL : vP (Fin.last p) = w := by
          have : (⟨(Fin.last p).val, by omega⟩ : Fin (k + 1)) = j := Fin.ext rfl
          simpa [vP, this] using hjw
        have hv20 : v2 0 = w := by simp [v2, (by omega : 0 < L₂), hjw]
        have hv2L : v2 (Fin.last L₂) = w := by simp [v2]
        have hLe : Even (L - 1) := by rcases C.odd_len with ⟨m, hm⟩; exact ⟨m, by omega⟩
        have hL₂e : Even (L₂ - 1) := by
          rcases Nat.even_or_odd (L₂ - 1) with he | ⟨m, hm⟩
          · exact he
          · exfalso; apply hL₂even; exact ⟨m + 1, by omega⟩
        rw [hvC0, hvCL, hvP0, hvPL, hv20, hv2L, if_pos hLe, if_pos hL₂e]
        simp only [s₂]
        by_cases hp1e : Even (p - 1)
        · simp only [hp1e, ↓reduceIte]; split_ifs <;> ring
        · simp only [hp1e, ↓reduceIte]; split_ifs <;> ring

/-- If a fractional perfect matching `x` admits NO nonzero balanced perturbation supported on
`supp x`, then `x` is a half-integral extreme point (`IsHalfIntegralExtreme G x`). -/
private lemma isHalfIntegralExtreme_of_no_perturbation {G : Multigraph α β} {x : β → ℝ}
    (hx : IsFracPM G x)
    (hno : ¬ ∃ d : β → ℝ, (∀ b, x b = 0 → d b = 0) ∧ (∃ b ∈ G.edges, d b ≠ 0) ∧
      ∀ u ∈ G.verts, (∑ b ∈ G.edges, if u ∈ G.ends b then d b else 0) = 0) :
    IsHalfIntegralExtreme G x := by
  -- Every edge e ∈ G.edges satisfies x e ≤ 1
  have hx_le1 : ∀ e ∈ G.edges, x e ≤ 1 := by
    intro e he
    have hne : (G.ends e).Nonempty := Finset.card_pos.mp (by rw [G.ends_card e he]; omega)
    rcases hne with ⟨v, hv⟩
    have hsum := hx.2.2 v (G.ends_sub e he hv)
    have hle : (if v ∈ G.ends e then x e else 0) ≤
        ∑ f ∈ G.edges, if v ∈ G.ends f then x f else 0 :=
      Finset.single_le_sum (f := fun f => if v ∈ G.ends f then x f else 0)
        (fun f hf => by by_cases hvf : v ∈ G.ends f <;> simp [hvf, hx.1 f hf]) he
    simp only [hv, ↓reduceIte] at hle
    linarith
  let k2 := G.edges.filter (fun e => x e = 1)
  let H := G.edges.filter (fun e => 0 < x e ∧ x e < 1)
  -- For any e ∈ k2 and v ∈ G.ends e, e is the ONLY edge of G with x > 0 at v
  have hk2_isol : ∀ e ∈ k2, ∀ v ∈ G.ends e, ∀ f ∈ G.edges, v ∈ G.ends f → f ≠ e → x f = 0 := by
    intro e he v hv f hf hvf hfe
    have heE : e ∈ G.edges := (Finset.mem_filter.mp he).1
    have hxe : x e = 1 := (Finset.mem_filter.mp he).2
    have hsum := hx.2.2 v (G.ends_sub e heE hv)
    have hsp := Finset.add_sum_erase G.edges (fun g => if v ∈ G.ends g then x g else 0) heE
    simp only [hv, hxe, ↓reduceIte] at hsp
    have hrest0 : ∑ g ∈ G.edges.erase e, (if v ∈ G.ends g then x g else 0) = 0 := by linarith
    have hnn : ∀ g ∈ G.edges.erase e, 0 ≤ if v ∈ G.ends g then x g else 0 := fun g hg => by
      split_ifs
      · exact hx.1 g (Finset.mem_of_mem_erase hg)
      · exact le_refl 0
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hrest0 f
      (Finset.mem_erase.mpr ⟨hfe, hf⟩)
    simpa [hvf] using hzero
  -- Every vertex incident to H has degree ≥ 2 in H and total H-weight 1
  have hH_sum : ∀ v ∈ G.verts, (∃ e ∈ H, v ∈ G.ends e) →
      (∑ e ∈ H, if v ∈ G.ends e then x e else 0) = 1 ∧
      2 ≤ (H.filter (fun e => v ∈ G.ends e)).card := by
    intro v hv ⟨e₀, he₀H, hve₀⟩
    have hve_k2 : ∀ f ∈ k2, v ∉ G.ends f := by
      intro f hf hvf
      have hne : e₀ ≠ f := fun heq => by
        have hlt := (Finset.mem_filter.mp he₀H).2.2
        have h1 := (Finset.mem_filter.mp hf).2
        rw [heq, h1] at hlt; linarith
      have hx0 := hk2_isol f hf v hvf e₀ (Finset.mem_filter.mp he₀H).1 hve₀ hne
      have hpos := (Finset.mem_filter.mp he₀H).2.1
      linarith
    have hsum_eq : (∑ e ∈ H, if v ∈ G.ends e then x e else 0) =
        ∑ e ∈ G.edges, if v ∈ G.ends e then x e else 0 := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro e heE he_nH
      by_cases hve : v ∈ G.ends e
      · rw [if_pos hve]
        by_contra hne0
        have hpos : 0 < x e := lt_of_le_of_ne (hx.1 e heE) (Ne.symm hne0)
        have hlt1 : x e < 1 := lt_of_le_of_ne (hx_le1 e heE) (fun h1 =>
          hve_k2 e (Finset.mem_filter.mpr ⟨heE, h1⟩) hve)
        exact he_nH (Finset.mem_filter.mpr ⟨heE, hpos, hlt1⟩)
      · exact if_neg hve
    rw [hsum_eq, hx.2.2 v hv]
    refine ⟨rfl, ?_⟩
    by_contra hlt2
    have hge1 : 1 ≤ (H.filter (fun e => v ∈ G.ends e)).card :=
      Finset.one_le_card.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀H, hve₀⟩⟩
    have hc1 : (H.filter (fun e => v ∈ G.ends e)).card = 1 := by omega
    rcases Finset.card_eq_one.mp hc1 with ⟨e₁, he₁⟩
    have hsum1 : ∑ e ∈ H, (if v ∈ G.ends e then x e else 0) = x e₁ := by
      rw [← Finset.sum_filter, he₁, Finset.sum_singleton]
    have he₁H : e₁ ∈ H := (Finset.mem_filter.mp (he₁ ▸ Finset.mem_singleton_self e₁)).1
    have hlt := (Finset.mem_filter.mp he₁H).2.2
    have hsum_v : ∑ e ∈ H, (if v ∈ G.ends e then x e else 0) = 1 := by rw [hsum_eq, hx.2.2 v hv]
    linarith
  -- Decompose H by strong induction on H.card into vertex-disjoint simple odd cycles of weight 1/2!
  suffices hdecomp : ∀ (H' : Finset β),
      H' ⊆ H →
      (∀ v ∈ G.verts, (∃ e ∈ H', v ∈ G.ends e) →
        (∑ e ∈ H', if v ∈ G.ends e then x e else 0) = 1 ∧
        2 ≤ (H'.filter (fun e => v ∈ G.ends e)).card) →
      ∃ cycles : List (OddCycle G),
        (∀ C ∈ cycles, ∀ e ∈ C.edgeSet, e ∈ H' ∧ x e = 1 / 2) ∧
        (∀ e ∈ H', ∃ C ∈ cycles, e ∈ C.edgeSet) ∧
        cycles.Pairwise (fun C₁ C₂ => Disjoint C₁.vertSet C₂.vertSet) by
    rcases hdecomp H (Finset.Subset.refl H) hH_sum with ⟨cycles, hC_half, hH_cov, hC_disj⟩
    have hx_vals : ∀ e ∈ G.edges, x e = 0 ∨ x e = 1 / 2 ∨ x e = 1 := by
      intro e he
      by_cases h0 : x e = 0
      · exact Or.inl h0
      · by_cases h1 : x e = 1
        · exact Or.inr (Or.inr h1)
        · have heH : e ∈ H := Finset.mem_filter.mpr
            ⟨he, lt_of_le_of_ne (hx.1 e he) (Ne.symm h0), lt_of_le_of_ne (hx_le1 e he) h1⟩
          rcases hH_cov e heH with ⟨C, hC, heC⟩
          exact Or.inr (Or.inl (hC_half C hC e heC).2)
    refine ⟨hx, hx_vals, k2, cycles, Finset.filter_subset _ _,
      fun e he => (Finset.mem_filter.mp he).2,
      fun e he h1 => Finset.mem_filter.mpr ⟨he, h1⟩, ?_,
      fun C hC e heC => (hC_half C hC e heC).2, ?_, hC_disj, ?_, ?_⟩
    · intro e₁ he₁ e₂ he₂ hne
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      have hx0 := hk2_isol e₁ he₁ v hv₁ e₂ (Finset.mem_filter.mp he₂).1 hv₂ hne.symm
      have hx1 := (Finset.mem_filter.mp he₂).2
      linarith
    · intro e he hhalf
      have heH : e ∈ H := Finset.mem_filter.mpr ⟨he, by linarith, by linarith⟩
      exact hH_cov e heH
    · intro e he C hC
      rw [Finset.disjoint_left]
      intro v hve hvC
      rcases Finset.mem_image.mp hvC with ⟨i, _, rfl⟩
      have hei_mem : C.edge i ∈ C.edgeSet := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hei_half := (hC_half C hC (C.edge i) hei_mem).2
      have hne : C.edge i ≠ e := fun h => by
        have h1 := (Finset.mem_filter.mp he).2; rw [h, h1] at hei_half; linarith
      have hv_in : C.vtx i ∈ G.ends (C.edge i) := by
        rw [C.edge_ends i]; exact Finset.mem_insert_self _ _
      have hx0 := hk2_isol e he (C.vtx i) hve (C.edge i) (C.edge_mem i) hv_in hne
      linarith
    · intro v hv
      have hsum := hx.2.2 v hv
      have hex_pos : ∃ e ∈ G.edges, v ∈ G.ends e ∧ 0 < x e := by
        by_contra h; push Not at h
        have h0 : ∑ e ∈ G.edges, (if v ∈ G.ends e then x e else 0) = 0 :=
          Finset.sum_eq_zero fun e he => by
            split_ifs with hve
            · exact le_antisymm (h e he hve) (hx.1 e he)
            · rfl
        linarith
      rcases hex_pos with ⟨e, heE, hve, hxpos⟩
      rcases hx_vals e heE with h0 | hhalf | h1
      · linarith
      · right
        have heH : e ∈ H := Finset.mem_filter.mpr ⟨heE, by linarith, by linarith⟩
        rcases hH_cov e heH with ⟨C, hC, heC⟩
        rcases Finset.mem_image.mp heC with ⟨i, _, rfl⟩
        rw [C.edge_ends i] at hve
        simp only [Finset.mem_insert, Finset.mem_singleton] at hve
        rcases hve with rfl | rfl
        · exact ⟨C, hC, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        · exact ⟨C, hC, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      · left; exact ⟨e, Finset.mem_filter.mpr ⟨heE, h1⟩, hve⟩
  -- Prove hdecomp by strong induction on H'.card
  intro H'
  induction hn : H'.card using Nat.strong_induction_on generalizing H' with
  | h n ih =>
    intro hH'sub hH'sum
    by_cases hempty : H' = ∅
    · subst hempty
      exact ⟨[], by simp, by simp, List.Pairwise.nil⟩
    · have hH'ne : H'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      have hH'_G : H' ⊆ G.edges := Finset.Subset.trans hH'sub (Finset.filter_subset _ _)
      have hH'_supp : ∀ e ∈ H', e ∈ G.edges ∧ 0 < x e := fun e he =>
        ⟨(Finset.mem_filter.mp (hH'sub he)).1, (Finset.mem_filter.mp (hH'sub he)).2.1⟩
      rcases exists_simple_cycle hH'_G hH'ne (fun v hv hex => (hH'sum v hv hex).2) with
        ⟨L, hL2, vc, ec, hvc_inj, hec_inj, hvc_mem, hec_H', hec_ends⟩
      have hLodd : Odd L := by
        rcases Nat.even_or_odd L with hLe | hLo
        · exact False.elim (hno (balanced_of_even_cycle hL2 hLe vc ec hec_inj
            (fun i => hH'_supp (ec i) (hec_H' i)) hec_ends))
        · exact hLo
      have hL3 : 3 ≤ L := by rcases hLodd with ⟨m, hm⟩; omega
      let C : OddCycle G := {
        len := L, odd_len := hLodd, len_ge3 := hL3,
        vtx := vc, edge := ec, vtx_mem := hvc_mem, vtx_inj := hvc_inj,
        edge_mem := fun i => hH'_G (hec_H' i), edge_ends := hec_ends
      }
      -- No edge of H' \ C.edgeSet can meet C.vertSet!
      have hC_isolated : ∀ f ∈ H', f ∉ C.edgeSet → Disjoint (G.ends f) C.vertSet := by
        intro f hfH' hf_nC
        rw [Finset.disjoint_left]
        intro v hvf hvC
        rcases Finset.mem_image.mp hvC with ⟨i₀, _, rfl⟩
        exact hno (balanced_of_cycle_plus_extra hH'_supp (fun v hv hex => (hH'sum v hv hex).2)
          C hec_H' hfH' hf_nC hvf)
      -- Therefore every vertex v ∈ C.vertSet has ONLY the two cycle edges incident in H'!
      -- Hence x (ec i) + x (ec (i + 1)) = 1 for all i, forcing x (ec i) = 1 / 2!
      have hC_half : ∀ i : Fin L, x (ec i) = 1 / 2 := by
        have hpair_sum : ∀ i : Fin L,
            x (ec i) + x (ec ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = 1 := by
          intro i
          set i1 : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩
          have hv_mem : vc i1 ∈ G.verts := hvc_mem i1
          have hv_in_i : vc i1 ∈ G.ends (ec i) := by
            rw [hec_ends i]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have hv_in_i1 : vc i1 ∈ G.ends (ec i1) := by
            rw [hec_ends i1]; exact Finset.mem_insert_self _ _
          have hsum1 := (hH'sum (vc i1) hv_mem ⟨ec i, hec_H' i, hv_in_i⟩).1
          have hfilt : H'.filter (fun f => vc i1 ∈ G.ends f) = {ec i, ec i1} := by
            ext f
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hfH', hfv⟩
              by_cases hfC : f ∈ C.edgeSet
              · rcases Finset.mem_image.mp hfC with ⟨j, _, rfl⟩
                rw [hec_ends j] at hfv
                simp only [Finset.mem_insert, Finset.mem_singleton] at hfv
                rcases hfv with h | h
                · right; exact congrArg ec (hvc_inj h).symm
                · left
                  have hj1 : (j.val + 1) % L = (i.val + 1) % L := congrArg Fin.val (hvc_inj h).symm
                  have hjeq : j = i := by
                    ext
                    have hj : j.val < L := j.isLt; have hi : i.val < L := i.isLt
                    by_cases c1 : j.val + 1 < L <;> by_cases c2 : i.val + 1 < L
                    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hj1; omega
                    · have hiL : i.val + 1 = L := by omega
                      have hL3' : 3 ≤ L := hL3
                      rw [Nat.mod_eq_of_lt c1, hiL, Nat.mod_self] at hj1
                      omega
                    · have hjL : j.val + 1 = L := by omega
                      have hL3' : 3 ≤ L := hL3
                      rw [hjL, Nat.mod_self, Nat.mod_eq_of_lt c2] at hj1
                      omega
                    · omega
                  rw [hjeq]
              · exact False.elim (Finset.disjoint_left.mp (hC_isolated f hfH' hfC) hfv
                  (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
            · rintro (rfl | rfl)
              · exact ⟨hec_H' i, hv_in_i⟩
              · exact ⟨hec_H' i1, hv_in_i1⟩
          have hne_i : ec i ≠ ec i1 := fun h => by
            have hval := congrArg Fin.val (hec_inj h)
            have hi := i.isLt
            by_cases hc : i.val + 1 < L
            · simp only [i1, Nat.mod_eq_of_lt hc] at hval; omega
            · have hiL : i.val + 1 = L := by omega
              have hL3' : 3 ≤ L := hL3
              simp only [i1, hiL, Nat.mod_self] at hval; omega
          rw [← Finset.sum_filter, hfilt, Finset.sum_pair hne_i] at hsum1
          exact hsum1
        -- Alternating sum around odd cycle forces x (ec i) = 1 / 2
        have hstep2 : ∀ i : Fin L,
            x (ec ⟨(i.val + 2) % L, Nat.mod_lt _ (by omega)⟩) = x (ec i) := by
          intro i
          have h1 := hpair_sum i
          have h2 := hpair_sum ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩
          have hmod : ((i.val + 1) % L + 1) % L = (i.val + 2) % L := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have heq_idx : (⟨((i.val + 1) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
              ⟨(i.val + 2) % L, Nat.mod_lt _ (by omega)⟩ := by ext; exact hmod
          rw [heq_idx] at h2
          linarith
        have hstep2k : ∀ t : ℕ, ∀ i : Fin L,
            x (ec ⟨(i.val + 2 * t) % L, Nat.mod_lt _ (by omega)⟩) = x (ec i) := by
          intro t
          induction t with
          | zero =>
            intro i; simp [Nat.mod_eq_of_lt i.isLt]
          | succ t ih =>
            intro i
            have h1 := hstep2 ⟨(i.val + 2 * t) % L, Nat.mod_lt _ (by omega)⟩
            have hmod : ((i.val + 2 * t) % L + 2) % L = (i.val + 2 * (t + 1)) % L := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; ring_nf
            have heq_idx : (⟨((i.val + 2 * t) % L + 2) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                ⟨(i.val + 2 * (t + 1)) % L, Nat.mod_lt _ (by omega)⟩ := by ext; exact hmod
            rw [heq_idx] at h1
            rw [h1, ih i]
        intro i
        rcases hLodd with ⟨m, hm⟩
        have h1 := hstep2k (m + 1) i
        have hmod : (i.val + 2 * (m + 1)) % L = (i.val + 1) % L := by
          have : i.val + 2 * (m + 1) = (i.val + 1) + L := by omega
          rw [this, Nat.add_mod_right]
        have heq_idx : (⟨(i.val + 2 * (m + 1)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := by ext; exact hmod
        rw [heq_idx] at h1
        have h2 := hpair_sum i
        linarith
      -- Recurse on H'' := H' \ C.edgeSet
      let H'' := H' \ C.edgeSet
      have hC_sub : C.edgeSet ⊆ H' := by
        intro e he; rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩; exact hec_H' i
      have hC_ne : C.edgeSet.Nonempty := ⟨ec ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      have hcard_lt : H''.card < n := by
        rw [← hn]
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.sdiff_subset, fun heq => ?_⟩
        rcases hC_ne with ⟨e₀, he₀⟩
        have : e₀ ∈ H'' := heq.symm ▸ hC_sub he₀
        exact (Finset.mem_sdiff.mp this).2 he₀
      have hH''sum : ∀ v ∈ G.verts, (∃ e ∈ H'', v ∈ G.ends e) →
          (∑ e ∈ H'', if v ∈ G.ends e then x e else 0) = 1 ∧
          2 ≤ (H''.filter (fun e => v ∈ G.ends e)).card := by
        intro v hv ⟨e₀, he₀, hve₀⟩
        have hv_nC : v ∉ C.vertSet :=
          Finset.disjoint_left.mp (hC_isolated e₀ (Finset.mem_sdiff.mp he₀).1 (Finset.mem_sdiff.mp he₀).2) hve₀
        have hfilt_eq : H''.filter (fun e => v ∈ G.ends e) = H'.filter (fun e => v ∈ G.ends e) := by
          ext e
          simp only [Finset.mem_filter, H'', Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨heH', _⟩, hve⟩; exact ⟨heH', hve⟩
          · rintro ⟨heH', hve⟩
            refine ⟨⟨heH', ?_⟩, hve⟩
            intro heC
            rcases Finset.mem_image.mp heC with ⟨i, _, rfl⟩
            rw [hec_ends i] at hve
            simp only [Finset.mem_insert, Finset.mem_singleton] at hve
            rcases hve with rfl | rfl
            · exact hv_nC (Finset.mem_image_of_mem _ (Finset.mem_univ _))
            · exact hv_nC (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have hbase := hH'sum v hv ⟨e₀, (Finset.mem_sdiff.mp he₀).1, hve₀⟩
        have hsum_eq : (∑ e ∈ H'', if v ∈ G.ends e then x e else 0) =
            ∑ e ∈ H', if v ∈ G.ends e then x e else 0 := by
          rw [← Finset.sum_filter, hfilt_eq, Finset.sum_filter]
        exact ⟨hsum_eq.trans hbase.1, by rw [hfilt_eq]; exact hbase.2⟩
      rcases ih H''.card hcard_lt (H' := H'') rfl (Finset.Subset.trans Finset.sdiff_subset hH'sub) hH''sum with
        ⟨rest, hrest_half, hrest_cov, hrest_disj⟩
      refine ⟨C :: rest, ?_, ?_, ?_⟩
      · intro C' hC' e heC'
        rcases List.mem_cons.mp hC' with rfl | hC'rest
        · rcases Finset.mem_image.mp heC' with ⟨i, _, rfl⟩
          exact ⟨hec_H' i, hC_half i⟩
        · have h := hrest_half C' hC'rest e heC'
          exact ⟨Finset.sdiff_subset h.1, h.2⟩
      · intro e heH'
        by_cases heC : e ∈ C.edgeSet
        · exact ⟨C, List.mem_cons_self, heC⟩
        · rcases hrest_cov e (Finset.mem_sdiff.mpr ⟨heH', heC⟩) with ⟨C', hC'rest, heC'⟩
          exact ⟨C', List.mem_cons_of_mem C hC'rest, heC'⟩
      · refine List.pairwise_cons.mpr ⟨?_, hrest_disj⟩
        intro C' hC'rest
        rw [Finset.disjoint_left]
        intro v hvC hvC'
        rcases Finset.mem_image.mp hvC' with ⟨i, _, rfl⟩
        have he_mem : C'.edge i ∈ H'' := (hrest_half C' hC'rest (C'.edge i)
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))).1
        have hv_in : C'.vtx i ∈ G.ends (C'.edge i) := by
          rw [C'.edge_ends i]; exact Finset.mem_insert_self _ _
        exact Finset.disjoint_left.mp
          (hC_isolated (C'.edge i) (Finset.mem_sdiff.mp he_mem).1 (Finset.mem_sdiff.mp he_mem).2)
          hv_in hvC

/-! ### Main Theorem: Balinski's Convex Decomposition -/

/-- **Balinski's Theorem:** Every fractional perfect matching `x` on a finite loopless multigraph `G`
is a finite positive convex combination of half-integral extreme points (`IsHalfIntegralExtreme G`). -/
theorem balinski_decomposition (G : Multigraph α β) (x : β → ℝ) (hx : IsFracPM G x) :
    ∃ (m : ℕ) (αw : Fin m → ℝ) (xs : Fin m → β → ℝ),
      (∀ i, 0 < αw i) ∧
      (∑ i : Fin m, αw i = 1) ∧
      (∀ i, IsHalfIntegralExtreme G (xs i)) ∧
      (∀ e, x e = ∑ i : Fin m, αw i * xs i e) := by
  induction hn : (G.edges.filter (fun e => 0 < x e)).card using Nat.strong_induction_on
      generalizing x with
  | h n ih =>
    by_cases hpert : ∃ d : β → ℝ, (∀ b, x b = 0 → d b = 0) ∧ (∃ b ∈ G.edges, d b ≠ 0) ∧
        ∀ u ∈ G.verts, (∑ b ∈ G.edges, if u ∈ G.ends b then d b else 0) = 0
    · rcases hpert with ⟨d, hsupp, hne, hbal⟩
      rcases support_split hx hsupp hne hbal with
        ⟨tpos, tneg, htpos, htneg, hx1, hx2, hlt1, hlt2, hcomb⟩
      set x1 := fun e => x e + tpos * d e
      set x2 := fun e => x e - tneg * d e
      rcases ih _ (hn ▸ hlt1) x1 hx1 rfl with ⟨m1, a1, xs1, ha1, hsum1, hext1, hrep1⟩
      rcases ih _ (hn ▸ hlt2) x2 hx2 rfl with ⟨m2, a2, xs2, ha2, hsum2, hext2, hrep2⟩
      set w1 := tneg / (tpos + tneg)
      set w2 := tpos / (tpos + tneg)
      have hw1 : 0 < w1 := div_pos htneg (by linarith)
      have hw2 : 0 < w2 := div_pos htpos (by linarith)
      have hw12 : w1 + w2 = 1 := by
        simp only [w1, w2]; have hsum_ne : tpos + tneg ≠ 0 := by linarith
        rw [← add_div, add_comm, div_self hsum_ne]
      refine ⟨m1 + m2,
        Fin.addCases (fun i => w1 * a1 i) (fun j => w2 * a2 j),
        Fin.addCases xs1 xs2, ?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i
        · simp only [Fin.addCases_left]; exact mul_pos hw1 (ha1 i1)
        · simp only [Fin.addCases_right]; exact mul_pos hw2 (ha2 i2)
      · rw [Fin.sum_univ_add]
        simp only [Fin.addCases_left, Fin.addCases_right, ← Finset.mul_sum, hsum1, hsum2]
        linarith
      · intro i
        refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i
        · simp only [Fin.addCases_left]; exact hext1 i1
        · simp only [Fin.addCases_right]; exact hext2 i2
      · intro e
        rw [Fin.sum_univ_add]
        simp only [Fin.addCases_left, Fin.addCases_right, mul_assoc, ← Finset.mul_sum,
          ← hrep1 e, ← hrep2 e]
        exact hcomb e
    · have hext := isHalfIntegralExtreme_of_no_perturbation hx hpert
      refine ⟨1, fun _ => 1, fun _ => x, fun _ => by norm_num, by simp, fun _ => hext, fun e => by simp⟩

end Balinski

end DingClutter
