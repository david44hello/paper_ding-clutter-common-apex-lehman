/-
Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import DingClutter.Defs.Constructions
public import DingClutter.Proofs.Basic

/-!
# Peeling Certificates for the Four 1-Vertex Minors of `N_3*`

Pure-kernel (`decide`) 1-cover peeling certificates proving that
`N_3* \ {0}`, `N_3* / {0}`, `N_3* / {1}`, and `N_3* \ {1}` are all `2`-ideal and `3`-ideal.
Each certificate tree splits on coordinate bounds `y v ≤ k` vs `y v ≥ k + 1`, propagates edge
lower bounds from `∑_{u ∈ e} y u ≥ r`, and at every leaf exhibits an explicit cover `B` of the
minor such that `y - 1_B` is an `(r - 1)`-cover.
-/

@[expose] public section

open scoped BigOperators

namespace DingClutter

namespace NStarCerts

/-- Flat 14-coordinate vector of natural numbers for O(1) kernel access on `Finset.range 14`. -/
structure Vec14 where
  v0 : ℕ
  v1 : ℕ
  v2 : ℕ
  v3 : ℕ
  v4 : ℕ
  v5 : ℕ
  v6 : ℕ
  v7 : ℕ
  v8 : ℕ
  v9 : ℕ
  v10 : ℕ
  v11 : ℕ
  v12 : ℕ
  v13 : ℕ

def Vec14.get (a : Vec14) : ℕ → ℕ
  | 0 => a.v0
  | 1 => a.v1
  | 2 => a.v2
  | 3 => a.v3
  | 4 => a.v4
  | 5 => a.v5
  | 6 => a.v6
  | 7 => a.v7
  | 8 => a.v8
  | 9 => a.v9
  | 10 => a.v10
  | 11 => a.v11
  | 12 => a.v12
  | 13 => a.v13
  | _ => 0

def Vec14.set (a : Vec14) (i x : ℕ) : Vec14 :=
  match i with
  | 0 => { a with v0 := x }
  | 1 => { a with v1 := x }
  | 2 => { a with v2 := x }
  | 3 => { a with v3 := x }
  | 4 => { a with v4 := x }
  | 5 => { a with v5 := x }
  | 6 => { a with v6 := x }
  | 7 => { a with v7 := x }
  | 8 => { a with v8 := x }
  | 9 => { a with v9 := x }
  | 10 => { a with v10 := x }
  | 11 => { a with v11 := x }
  | 12 => { a with v12 := x }
  | 13 => { a with v13 := x }
  | _ => a

def Vec14.zero : Vec14 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def Vec14.ofFn (f : ℕ → ℕ) : Vec14 :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13⟩

lemma Vec14.get_zero (i : ℕ) : Vec14.zero.get i = 0 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => rfl
  | n + 14 => rfl

lemma Vec14.get_ofFn (f : ℕ → ℕ) {i : ℕ} (hi : i < 14) : (Vec14.ofFn f).get i = f i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => rfl
  | n + 14 => omega

lemma Vec14.get_set_eq (a : Vec14) {i : ℕ} (hi : i < 14) (x : ℕ) :
    (a.set i x).get i = x := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => rfl
  | n + 14 => omega

lemma Vec14.get_set_ne (a : Vec14) {i j : ℕ} (hij : i ≠ j) (x : ℕ) :
    (a.set i x).get j = a.get j := by
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 | 7, 7 | 8, 8 | 9, 9
  | 10, 10 | 11, 11 | 12, 12 | 13, 13 => exact absurd rfl hij
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7 | 0, 8 | 0, 9 | 0, 10 | 0, 11 | 0, 12 | 0, 13 | 0, _ + 14
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7 | 1, 8 | 1, 9 | 1, 10 | 1, 11 | 1, 12 | 1, 13 | 1, _ + 14
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, 6 | 2, 7 | 2, 8 | 2, 9 | 2, 10 | 2, 11 | 2, 12 | 2, 13 | 2, _ + 14
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5 | 3, 6 | 3, 7 | 3, 8 | 3, 9 | 3, 10 | 3, 11 | 3, 12 | 3, 13 | 3, _ + 14
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, 6 | 4, 7 | 4, 8 | 4, 9 | 4, 10 | 4, 11 | 4, 12 | 4, 13 | 4, _ + 14
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 6 | 5, 7 | 5, 8 | 5, 9 | 5, 10 | 5, 11 | 5, 12 | 5, 13 | 5, _ + 14
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 7 | 6, 8 | 6, 9 | 6, 10 | 6, 11 | 6, 12 | 6, 13 | 6, _ + 14
  | 7, 0 | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 7, 5 | 7, 6 | 7, 8 | 7, 9 | 7, 10 | 7, 11 | 7, 12 | 7, 13 | 7, _ + 14
  | 8, 0 | 8, 1 | 8, 2 | 8, 3 | 8, 4 | 8, 5 | 8, 6 | 8, 7 | 8, 9 | 8, 10 | 8, 11 | 8, 12 | 8, 13 | 8, _ + 14
  | 9, 0 | 9, 1 | 9, 2 | 9, 3 | 9, 4 | 9, 5 | 9, 6 | 9, 7 | 9, 8 | 9, 10 | 9, 11 | 9, 12 | 9, 13 | 9, _ + 14
  | 10, 0 | 10, 1 | 10, 2 | 10, 3 | 10, 4 | 10, 5 | 10, 6 | 10, 7 | 10, 8 | 10, 9 | 10, 11 | 10, 12 | 10, 13 | 10, _ + 14
  | 11, 0 | 11, 1 | 11, 2 | 11, 3 | 11, 4 | 11, 5 | 11, 6 | 11, 7 | 11, 8 | 11, 9 | 11, 10 | 11, 12 | 11, 13 | 11, _ + 14
  | 12, 0 | 12, 1 | 12, 2 | 12, 3 | 12, 4 | 12, 5 | 12, 6 | 12, 7 | 12, 8 | 12, 9 | 12, 10 | 12, 11 | 12, 13 | 12, _ + 14
  | 13, 0 | 13, 1 | 13, 2 | 13, 3 | 13, 4 | 13, 5 | 13, 6 | 13, 7 | 13, 8 | 13, 9 | 13, 10 | 13, 11 | 13, 12 | 13, _ + 14
  | _ + 14, _ => rfl

/-- Sum of `f` over a list of vertex indices. -/
def sumList (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | v :: vs => f v + sumList f vs

/-- Count how many elements of `e` belong to `B`. -/
def countIn (B : List ℕ) : List ℕ → ℕ
  | [] => 0
  | v :: vs => (if B.contains v then 1 else 0) + countIn B vs

/-- Certificate tree proving every `r`-cover admits a `1`-cover `B` leaving an `(r - 1)`-cover. -/
inductive PeelTree where
  | l (covIdx : ℕ) : PeelTree
  | p (eIdx v : ℕ) (next : PeelTree) : PeelTree
  | b (v k : ℕ) (lo hi : PeelTree) : PeelTree

/-- Boolean verifier for a `PeelTree`. -/
def PeelTree.check (edges covers : List (List ℕ)) (r : ℕ) (lb ub : Vec14) : PeelTree → Bool
  | .l covIdx =>
    match covers[covIdx]? with
    | none => false
    | some B =>
      B.all (fun v => decide (1 ≤ lb.get v)) &&
      edges.all (fun e =>
        let c := countIn B e
        decide (c ≤ 1) || decide ((r - 1) + c ≤ sumList lb.get e))
  | .p eIdx v next =>
    match edges[eIdx]? with
    | none => false
    | some e =>
      decide (v < 14) && e.contains v &&
      let need := r - (sumList ub.get e - ub.get v)
      PeelTree.check edges covers r (lb.set v (max (lb.get v) need)) ub next
  | .b v k lo hi =>
    decide (v < 14) &&
    PeelTree.check edges covers r lb (ub.set v (min (ub.get v) k)) lo &&
    PeelTree.check edges covers r (lb.set v (max (lb.get v) (k + 1))) ub hi

private lemma sumList_le_sumList {f g : ℕ → ℕ} (l : List ℕ) (h : ∀ v ∈ l, f v ≤ g v) :
    sumList f l ≤ sumList g l := by
  induction l with
  | nil => exact le_rfl
  | cons v vs ih =>
    exact Nat.add_le_add (h v (List.mem_cons_self ..))
      (ih (fun u hu => h u (List.mem_cons_of_mem v hu)))

private lemma sumList_sub_countIn (y : ℕ → ℕ) (B e : List ℕ)
    (hB : ∀ v ∈ B, 1 ≤ y v) :
    sumList (fun v => y v - if v ∈ B then 1 else 0) e + countIn B e = sumList y e := by
  induction e with
  | nil => rfl
  | cons v vs ih =>
    simp only [sumList, countIn]
    by_cases hv : v ∈ B
    · have h1 : 1 ≤ y v := hB v hv
      have hc : B.contains v = true := List.contains_iff_mem.mpr hv
      simp only [hv, ↓reduceIte, hc]
      omega
    · have hc : B.contains v = false := by
        cases h : B.contains v
        · rfl
        · exact absurd (List.contains_iff_mem.mp h) hv
      simp only [hv, ↓reduceIte, hc, Bool.false_eq_true, Nat.sub_zero]
      omega

private lemma prop_lower_bound {y : ℕ → ℕ} {ub : Vec14} {e : List ℕ} {v r : ℕ}
    (hnd : e.Nodup) (hv : v ∈ e) (hy : r ≤ sumList y e)
    (hub : ∀ u ∈ e, y u ≤ ub.get u) :
    r - (sumList ub.get e - ub.get v) ≤ y v := by
  -- Show `sumList y e + ub.get v ≤ y v + sumList ub.get e` by induction on `e`.
  have hkey : sumList y e + ub.get v ≤ y v + sumList ub.get e := by
    clear hy
    induction e with
    | nil => cases hv
    | cons a as ih =>
      rcases List.nodup_cons.mp hnd with ⟨_, has_nd⟩
      simp only [sumList]
      rcases List.mem_cons.mp hv with rfl | hvas
      · have hrest : sumList y as ≤ sumList ub.get as :=
          sumList_le_sumList as (fun u hu => hub u (List.mem_cons_of_mem v hu))
        omega
      · have ha_le : y a ≤ ub.get a := hub a (List.mem_cons_self ..)
        have hih := ih has_nd hvas (fun u hu => hub u (List.mem_cons_of_mem a hu))
        omega
  omega

/-- Soundness of `PeelTree.check`. -/
lemma PeelTree.sound (edges covers : List (List ℕ)) (r : ℕ)
    (hnd : ∀ e ∈ edges, e.Nodup ∧ ∀ v ∈ e, v < 14)
    (y : ℕ → ℕ) (hy : ∀ e ∈ edges, r ≤ sumList y e)
    (lb ub : Vec14) (hbound : ∀ v < 14, lb.get v ≤ y v ∧ y v ≤ ub.get v)
    (t : PeelTree) (hcheck : PeelTree.check edges covers r lb ub t = true) :
    ∃ B ∈ covers, (∀ v ∈ B, 1 ≤ y v) ∧
      ∀ e ∈ edges, r - 1 ≤ sumList (fun v => y v - if v ∈ B then 1 else 0) e := by
  induction t generalizing lb ub with
  | l covIdx =>
    simp only [PeelTree.check] at hcheck
    cases hget : covers[covIdx]? with
    | none => simp [hget] at hcheck
    | some B =>
      simp only [hget, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcheck
      rcases hcheck with ⟨hB_lb, hE_chk⟩
      have hBmem : B ∈ covers := List.mem_of_getElem? hget
      have hBy : ∀ v ∈ B, 1 ≤ y v := by
        intro v hv
        have h1 : 1 ≤ lb.get v := hB_lb v hv
        have hv14 : v < 14 := by
          by_contra hge
          have h0 : lb.get v = 0 := by
            match v with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => omega
            | _ + 14 => rfl
          omega
        exact h1.trans (hbound v hv14).1
      refine ⟨B, hBmem, hBy, ?_⟩
      intro e he
      have hsum := sumList_sub_countIn y B e hBy
      have hye : r ≤ sumList y e := hy e he
      have hchk := hE_chk e he
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with hc1 | hge
      · omega
      · have hlble : sumList lb.get e ≤ sumList y e :=
          sumList_le_sumList e (fun u hu => (hbound u ((hnd e he).2 u hu)).1)
        omega
  | p eIdx v next ih =>
    simp only [PeelTree.check] at hcheck
    cases hget : edges[eIdx]? with
    | none => simp [hget] at hcheck
    | some e =>
      simp only [hget, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hcheck
      rcases hcheck with ⟨⟨hv14, hve⟩, hnext⟩
      have hem : e ∈ edges := List.mem_of_getElem? hget
      have hneed : r - (sumList ub.get e - ub.get v) ≤ y v :=
        prop_lower_bound (hnd e hem).1 hve (hy e hem)
          (fun u hu => (hbound u ((hnd e hem).2 u hu)).2)
      refine ih (lb.set v (max (lb.get v) (r - (sumList ub.get e - ub.get v)))) ub ?_ hnext
      intro u hu
      by_cases huv : v = u
      · subst huv
        rw [Vec14.get_set_eq lb hu]
        exact ⟨max_le (hbound v hu).1 hneed, (hbound v hu).2⟩
      · rw [Vec14.get_set_ne lb huv]
        exact hbound u hu
  | b v k lo hi ihlo ihhi =>
    simp only [PeelTree.check, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨⟨hv14, hlo⟩, hhi⟩
    rcases le_or_gt (y v) k with hle | hgt
    · refine ihlo lb (ub.set v (min (ub.get v) k)) ?_ hlo
      intro u hu
      by_cases huv : v = u
      · subst huv
        rw [Vec14.get_set_eq ub hu]
        exact ⟨(hbound v hu).1, le_min (hbound v hu).2 hle⟩
      · rw [Vec14.get_set_ne ub huv]
        exact hbound u hu
    · refine ihhi (lb.set v (max (lb.get v) (k + 1))) ub ?_ hhi
      intro u hu
      by_cases huv : v = u
      · subst huv
        rw [Vec14.get_set_eq lb hu]
        exact ⟨max_le (hbound v hu).1 hgt, (hbound v hu).2⟩
      · rw [Vec14.get_set_ne lb huv]
        exact hbound u hu

private lemma sumList_eq_finset_sum (f : ℕ → ℕ) (e : List ℕ) (hnd : e.Nodup) :
    sumList f e = ∑ v ∈ e.toFinset, f v := by
  induction e with
  | nil => simp [sumList]
  | cons v vs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hv_not, hvs_nd⟩
    have hv_not' : v ∉ vs.toFinset := by simpa using hv_not
    simp only [sumList, List.toFinset_cons, Finset.sum_insert hv_not', ih hvs_nd]

private lemma isRCover_clamp {M : Clutter ℕ} {r : ℕ} {y : ℕ → ℕ} (hy : M.IsRCover r y) :
    M.IsRCover r (fun v => min (y v) r) := by
  intro e he
  by_cases hex : ∃ u ∈ e, r ≤ y u
  · rcases hex with ⟨u, hue, hur⟩
    have h1 : r ≤ min (y u) r := le_min hur le_rfl
    have h2 : min (y u) r ≤ ∑ v ∈ e, min (y v) r :=
      Finset.single_le_sum (f := fun v => min (y v) r) (fun _ _ => Nat.zero_le _) hue
    exact h1.trans h2
  · push Not at hex
    have hsum : ∑ v ∈ e, min (y v) r = ∑ v ∈ e, y v := by
      apply Finset.sum_congr rfl
      intro v hv
      exact Nat.min_eq_left (Nat.le_of_lt (hex v hv))
    rw [hsum]
    exact hy e he

/-- Master bridge: if `M` has ground subset of `range 14`, edges equal to `edges.map toFinset`,
all `covers` are covers of `M`, and `tree2` / `tree3` pass `PeelTree.check`, then `M` is both
`2`-ideal and `3`-ideal. -/
lemma isRIdeal_two_and_three_of_certs (M : Clutter ℕ) (vDel : ℕ)
    (hG : M.ground = (Finset.range 14).erase vDel)
    (edges covers : List (List ℕ))
    (hEeq : M.edges = (edges.map List.toFinset).toFinset)
    (hnd : ∀ e ∈ edges, e.Nodup ∧ ∀ v ∈ e, v < 14)
    (hno_empty : ∀ e ∈ edges, e ≠ [])
    (hcovs : ∀ B ∈ covers, M.IsCover B.toFinset)
    (tree2 tree3 : PeelTree)
    (hchk2 : PeelTree.check edges covers 2 Vec14.zero
      (Vec14.ofFn (fun i => if i = vDel then 0 else 2)) tree2 = true)
    (hchk3 : PeelTree.check edges covers 3 Vec14.zero
      (Vec14.ofFn (fun i => if i = vDel then 0 else 3)) tree3 = true) :
    M.IsRIdeal 2 ∧ M.IsRIdeal 3 := by
  have hempty : ∅ ∉ M.edges := by
    rw [hEeq]
    simp only [List.mem_toFinset, List.mem_map]
    rintro ⟨e, he, h0⟩
    have : e = [] := by
      cases e with
      | nil => rfl
      | cons x xs =>
        have hx : x ∈ (x :: xs).toFinset := List.mem_toFinset.mpr (List.mem_cons_self ..)
        rw [h0] at hx
        exact absurd hx (Finset.notMem_empty x)
    exact hno_empty e he this
  have hpeel : ∀ (r : ℕ) (tree : PeelTree),
      PeelTree.check edges covers r Vec14.zero
        (Vec14.ofFn (fun i => if i = vDel then 0 else r)) tree = true →
      ∀ y : ℕ → ℕ, M.IsRCover r y →
      ∃ B : Finset ℕ, M.IsCover B ∧ (∀ v ∈ B, 1 ≤ y v) ∧
        M.IsRCover (r - 1) (fun v => y v - if v ∈ B then 1 else 0) := by
    intro r tree hchk y hy
    let y' : ℕ → ℕ := fun v => if v = vDel then 0 else min (y v) r
    have hy'cov : M.IsRCover r y' := by
      have hcl := isRCover_clamp hy
      intro f hf
      have hnotv : vDel ∉ f := fun hv => by
        have hvG := M.subset_ground f hf hv
        rw [hG] at hvG
        exact (Finset.mem_erase.mp hvG).1 rfl
      have hsum : ∑ v ∈ f, y' v = ∑ v ∈ f, min (y v) r := by
        apply Finset.sum_congr rfl
        intro v hv
        have hne : v ≠ vDel := fun h => hnotv (h ▸ hv)
        simp [y', hne]
      rw [hsum]
      exact hcl f hf
    have hy'list : ∀ e ∈ edges, r ≤ sumList y' e := by
      intro e he
      rw [sumList_eq_finset_sum y' e (hnd e he).1]
      exact hy'cov e.toFinset (hEeq ▸ List.mem_toFinset.mpr (List.mem_map_of_mem he))
    have hbound : ∀ v < 14, Vec14.zero.get v ≤ y' v ∧
        y' v ≤ (Vec14.ofFn (fun i => if i = vDel then 0 else r)).get v := by
      intro v hv
      rw [Vec14.get_zero, Vec14.get_ofFn _ hv]
      refine ⟨Nat.zero_le _, ?_⟩
      dsimp only [y']
      split_ifs
      · exact le_rfl
      · exact Nat.min_le_right _ _
    rcases PeelTree.sound edges covers r hnd y' hy'list _ _ hbound tree hchk with
      ⟨B, hBmem, hBy', hErem⟩
    have hyle : ∀ v, y' v ≤ y v := fun v => by
      dsimp only [y']; split_ifs
      · exact Nat.zero_le _
      · exact Nat.min_le_left _ _
    refine ⟨B.toFinset, hcovs B hBmem, ?_, ?_⟩
    · intro v hv
      exact (hBy' v (List.mem_toFinset.mp hv)).trans (hyle v)
    · intro f hf
      rw [hEeq] at hf
      rcases List.mem_map.mp (List.mem_toFinset.mp hf) with ⟨e, he, rfl⟩
      have h1 := hErem e he
      rw [sumList_eq_finset_sum _ e (hnd e he).1] at h1
      refine h1.trans (Finset.sum_le_sum fun v _ => ?_)
      simp only [List.mem_toFinset]
      have := hyle v
      split_ifs <;> omega
  -- Prove 2-idealness
  have hid2 : M.IsRIdeal 2 := by
    rw [Clutter.isRIdeal_iff_tauRW hempty]
    intro w
    apply le_antisymm
    · have hle := Clutter.tauWeighted_le_mul_tauWeighted_one M 2 w
      rw [Clutter.tauWeighted_eq_cast_tauRW hempty, Clutter.tauWeighted_eq_cast_tauRW hempty] at hle
      exact_mod_cast hle
    · rcases Clutter.exists_optimal_isRCover_nat hempty w (r := 2) with ⟨y, hy, hcost⟩
      rw [hcost]
      rcases hpeel 2 tree2 hchk2 y hy with ⟨B₁, hB₁cov, hB₁le, hy₂⟩
      let y₂ : ℕ → ℕ := fun v => y v - if v ∈ B₁ then 1 else 0
      have hB₂cov : M.IsCover (M.ground.filter (fun v => 1 ≤ y₂ v)) :=
        Clutter.isRCover_one_iff_support_cover hy₂
      have h1 : M.tauW w ≤ ∑ v ∈ B₁, w v := Clutter.tauW_le_of_isCover hB₁cov
      have h2 : M.tauW w ≤ ∑ v ∈ M.ground.filter (fun v => 1 ≤ y₂ v), w v :=
        Clutter.tauW_le_of_isCover hB₂cov
      have hsum1 : ∑ v ∈ B₁, w v = ∑ v ∈ M.ground, if v ∈ B₁ then w v else 0 := by
        rw [← Finset.sum_filter]
        have hfil : M.ground.filter (· ∈ B₁) = B₁ := by
          ext v; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hB₁cov.1 h, h⟩⟩
        rw [hfil]
      have hsum2 : ∑ v ∈ M.ground.filter (fun v => 1 ≤ y₂ v), w v =
          ∑ v ∈ M.ground, if 1 ≤ y₂ v then w v else 0 := Finset.sum_filter _ _
      have hcomb : (∑ v ∈ B₁, w v) + (∑ v ∈ M.ground.filter (fun v => 1 ≤ y₂ v), w v) ≤
          ∑ v ∈ M.ground, w v * y v := by
        rw [hsum1, hsum2, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun v _ => ?_
        by_cases hvB : v ∈ B₁
        · have hv1 : 1 ≤ y v := hB₁le v hvB
          simp only [hvB, ↓reduceIte, y₂]
          split_ifs with hv2
          · have hv2' : 2 ≤ y v := by omega
            calc w v + w v = w v * 2 := by ring
              _ ≤ w v * y v := Nat.mul_le_mul_left _ hv2'
          · calc w v + 0 = w v * 1 := by ring
              _ ≤ w v * y v := Nat.mul_le_mul_left _ hv1
        · simp only [hvB, ↓reduceIte, zero_add, y₂, Nat.sub_zero]
          split_ifs with hv2
          · calc w v = w v * 1 := by ring
              _ ≤ w v * y v := Nat.mul_le_mul_left _ hv2
          · exact Nat.zero_le _
      omega
  -- Prove 3-idealness using tree3 + hid2
  have hid3 : M.IsRIdeal 3 := by
    rw [Clutter.isRIdeal_iff_tauRW hempty]
    intro w
    apply le_antisymm
    · have hle := Clutter.tauWeighted_le_mul_tauWeighted_one M 3 w
      rw [Clutter.tauWeighted_eq_cast_tauRW hempty, Clutter.tauWeighted_eq_cast_tauRW hempty] at hle
      exact_mod_cast hle
    · rcases Clutter.exists_optimal_isRCover_nat hempty w (r := 3) with ⟨y, hy, hcost⟩
      rw [hcost]
      rcases hpeel 3 tree3 hchk3 y hy with ⟨B₁, hB₁cov, hB₁le, hy₂⟩
      let y₂ : ℕ → ℕ := fun v => y v - if v ∈ B₁ then 1 else 0
      have h1 : M.tauW w ≤ ∑ v ∈ B₁, w v := Clutter.tauW_le_of_isCover hB₁cov
      have h2_eq : M.tauRW 2 w = 2 * M.tauW w :=
        (Clutter.isRIdeal_iff_tauRW hempty).mp hid2 w
      have h2 : 2 * M.tauW w ≤ ∑ v ∈ M.ground, w v * y₂ v :=
        h2_eq ▸ Clutter.tauRW_le_of_isRCover hempty hy₂
      have hsum1 : ∑ v ∈ B₁, w v = ∑ v ∈ M.ground, if v ∈ B₁ then w v else 0 := by
        rw [← Finset.sum_filter]
        have hfil : M.ground.filter (· ∈ B₁) = B₁ := by
          ext v; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hB₁cov.1 h, h⟩⟩
        rw [hfil]
      have hcomb : (∑ v ∈ B₁, w v) + (∑ v ∈ M.ground, w v * y₂ v) ≤
          ∑ v ∈ M.ground, w v * y v := by
        rw [hsum1, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun v _ => ?_
        by_cases hvB : v ∈ B₁
        · have hv1 : 1 ≤ y v := hB₁le v hvB
          simp only [hvB, ↓reduceIte, y₂]
          have hmul : w v + w v * (y v - 1) = w v * y v := by
            cases hy_eq : y v with
            | zero => omega
            | succ k => simp [Nat.mul_succ, add_comm]
          exact le_of_eq hmul
        · simp only [hvB, ↓reduceIte, zero_add, y₂, Nat.sub_zero, le_rfl]
      omega
  exact ⟨hid2, hid3⟩

/-! ## Certificates for `del0` (vDel = 0) -/

def del0Edges : List (List ℕ) :=
  [[1, 2, 3], [2, 3, 4], [3, 4, 5], [4, 5, 6], [5, 6, 7], [6, 7, 8], [7, 8, 9], [8, 9, 10], [9, 10, 11], [10, 11, 12], [11, 12, 13], [2, 4, 6, 8], [4, 6, 8, 10], [6, 8, 10, 12]]

def del0Covers : List (List ℕ) :=
  [[2, 5, 8, 11], [3, 5, 8, 11], [3, 6, 8, 11], [3, 6, 9, 11], [3, 6, 9, 12], [1, 4, 5, 8, 11], [1, 4, 6, 8, 11], [1, 4, 6, 9, 11], [1, 4, 6, 9, 12], [1, 4, 7, 8, 11], [1, 4, 7, 9, 12], [1, 4, 7, 10, 11], [1, 4, 7, 10, 12], [1, 4, 7, 10, 13], [2, 4, 6, 8, 11], [2, 4, 6, 9, 11], [2, 4, 6, 9, 12], [2, 4, 7, 8, 11], [2, 4, 7, 9, 12], [2, 4, 7, 10, 11], [2, 4, 7, 10, 12], [2, 4, 7, 10, 13], [2, 5, 6, 9, 11], [2, 5, 6, 9, 12], [2, 5, 7, 10, 11], [2, 5, 7, 10, 12], [2, 5, 7, 10, 13], [2, 5, 8, 9, 12], [2, 5, 8, 10, 12], [2, 5, 8, 10, 13], [3, 4, 7, 8, 11], [3, 4, 7, 9, 12], [3, 4, 7, 10, 11], [3, 4, 7, 10, 12], [3, 4, 7, 10, 13], [3, 5, 8, 9, 12], [3, 5, 8, 10, 12], [3, 5, 8, 10, 13], [3, 6, 7, 10, 11], [3, 6, 7, 10, 12], [3, 6, 7, 10, 13], [3, 6, 8, 10, 12], [3, 6, 8, 10, 13], [3, 6, 9, 10, 13], [1, 4, 5, 8, 9, 12], [1, 4, 5, 8, 10, 12], [1, 4, 5, 8, 10, 13], [1, 4, 6, 8, 10, 12], [1, 4, 6, 8, 10, 13], [1, 4, 6, 9, 10, 13], [2, 4, 6, 8, 10, 12], [2, 4, 6, 8, 10, 13], [2, 4, 6, 9, 10, 13], [2, 5, 6, 9, 10, 13]]

def del0Tree2 : PeelTree :=
  (.b 8 0 (.b 6 0 (.p 5 7 (.b 4 0 (.p 3 5 (.p 11 2 (.p 12 10 (.b 13 0 (.b 11 0 (.p 10 12 (.l 25))
  (.l 24)) (.l 26))))) (.b 9 0 (.p 7 10 (.b 1 0 (.b 2 0 (.p 0 3 (.p 11 4 (.b 13 0 (.b 11 0 (.p 10 12
  (.l 33)) (.l 32)) (.l 34)))) (.b 13 0 (.b 11 0 (.p 10 12 (.b 4 1 (.p 3 5 (.l 25)) (.l 20))) (.b 4
  1 (.p 3 5 (.l 24)) (.l 19))) (.b 4 1 (.p 3 5 (.l 26)) (.l 21)))) (.b 13 0 (.b 11 0 (.p 10 12 (.l
  12)) (.l 11)) (.l 13)))) (.b 12 0 (.p 13 10 (.b 1 0 (.b 2 0 (.p 0 3 (.p 11 4 (.b 13 0 (.p 10 11
  (.l 32)) (.l 34)))) (.b 13 0 (.p 10 11 (.b 4 1 (.p 3 5 (.l 24)) (.l 19))) (.b 4 1 (.p 3 5 (.l 26))
  (.l 21)))) (.b 13 0 (.p 10 11 (.l 11)) (.l 13)))) (.b 1 0 (.b 2 0 (.p 0 3 (.p 11 4 (.l 31))) (.b 4
  1 (.p 3 5 (.p 12 10 (.b 13 0 (.b 2 1 (.p 0 3 (.l 31)) (.l 18)) (.l 26)))) (.l 18))) (.l 10))))))
  (.b 3 0 (.b 4 0 (.p 1 2 (.p 2 5 (.b 10 0 (.p 7 9 (.p 12 6 (.b 11 0 (.p 9 12 (.l 23)) (.l 22))))
  (.b 7 0 (.p 5 6 (.p 6 9 (.b 11 0 (.b 12 0 (.p 9 10 (.p 10 13 (.l 53))) (.l 23)) (.l 22)))) (.b 13
  0 (.b 9 0 (.p 6 7 (.p 7 10 (.b 12 0 (.p 10 11 (.l 24)) (.l 25)))) (.b 11 0 (.p 10 12 (.l 23)) (.l
  22))) (.l 26)))))) (.b 10 0 (.p 7 9 (.b 7 0 (.p 5 6 (.b 11 0 (.p 9 12 (.b 1 0 (.p 0 2 (.l 16)) (.l
  8))) (.b 1 0 (.p 0 2 (.l 15)) (.l 7)))) (.b 12 0 (.p 9 11 (.p 13 6 (.b 1 0 (.p 0 2 (.l 15)) (.l
  7)))) (.b 1 0 (.p 0 2 (.l 18)) (.l 10))))) (.b 7 0 (.p 5 6 (.p 6 9 (.b 11 0 (.b 12 0 (.p 9 10 (.p
  10 13 (.b 1 0 (.p 0 2 (.l 52)) (.l 49)))) (.b 1 0 (.p 0 2 (.l 16)) (.l 8))) (.b 1 0 (.p 0 2 (.l
  15)) (.l 7))))) (.b 1 0 (.p 0 2 (.b 13 0 (.b 9 0 (.p 6 7 (.p 7 10 (.b 12 0 (.p 10 11 (.l 19)) (.l
  20)))) (.b 12 0 (.p 10 11 (.l 19)) (.b 6 1 (.b 4 1 (.p 2 5 (.l 16)) (.l 16)) (.l 16)))) (.l 21)))
  (.b 13 0 (.b 9 0 (.p 6 7 (.p 7 10 (.b 12 0 (.p 10 11 (.l 11)) (.l 12)))) (.b 12 0 (.p 10 11 (.l
  11)) (.b 7 1 (.b 9 1 (.b 10 1 (.b 11 0 (.p 10 12 (.l 12)) (.l 11)) (.l 12)) (.l 10)) (.l 10))))
  (.l 13)))))) (.b 9 0 (.p 6 7 (.p 7 10 (.b 13 0 (.b 11 0 (.p 10 12 (.l 39)) (.l 38)) (.l 40)))) (.b
  11 0 (.b 12 0 (.p 9 10 (.p 10 13 (.l 43))) (.b 6 1 (.p 5 7 (.b 10 0 (.p 7 9 (.p 9 12 (.p 12 4 (.l
  4)))) (.l 4))) (.l 4))) (.b 10 0 (.p 7 9 (.l 3)) (.l 3)))))) (.b 2 0 (.b 3 0 (.p 0 1 (.p 1 4 (.b
  10 0 (.b 5 0 (.b 7 0 (.p 4 6 (.b 11 0 (.p 8 9 (.p 9 12 (.l 8))) (.l 6))) (.b 11 0 (.p 8 9 (.p 9 12
  (.l 10))) (.b 6 0 (.p 4 7 (.l 9)) (.b 6 1 (.b 8 1 (.p 7 9 (.l 9)) (.l 6)) (.l 6))))) (.b 11 0 (.p
  8 9 (.p 9 12 (.l 44))) (.l 5))) (.b 7 0 (.b 5 0 (.p 4 6 (.b 11 0 (.b 9 0 (.p 6 8 (.p 8 10 (.b 13 0
  (.p 10 12 (.l 47)) (.l 48)))) (.b 12 0 (.p 9 10 (.p 10 13 (.l 48))) (.l 8))) (.l 6))) (.b 11 0 (.b
  13 0 (.p 10 12 (.b 8 1 (.p 5 6 (.p 6 9 (.l 8))) (.l 45))) (.b 8 1 (.p 5 6 (.p 6 9 (.l 46))) (.l
  46))) (.l 5))) (.b 13 0 (.b 11 0 (.p 10 12 (.l 12)) (.b 6 0 (.b 8 1 (.b 7 1 (.p 4 5 (.l 5)) (.l
  9)) (.l 9)) (.l 6))) (.l 13)))))) (.b 5 0 (.b 6 0 (.p 3 4 (.p 4 7 (.b 11 0 (.b 9 0 (.p 8 10 (.b 13
  0 (.p 10 12 (.l 33)) (.l 34))) (.b 12 0 (.p 9 10 (.p 10 13 (.l 34))) (.l 31))) (.l 30)))) (.b 9 0
  (.b 11 0 (.p 8 10 (.b 13 0 (.p 10 12 (.b 6 1 (.p 3 4 (.p 4 7 (.l 41))) (.l 41))) (.b 6 1 (.p 3 4
  (.p 4 7 (.l 42))) (.l 42)))) (.b 6 1 (.p 3 4 (.p 4 7 (.b 8 1 (.p 7 10 (.l 2)) (.l 2)))) (.l 2)))
  (.b 12 0 (.b 11 0 (.p 9 10 (.p 10 13 (.l 43))) (.b 10 0 (.p 9 11 (.l 3)) (.l 3))) (.l 4)))) (.b 11
  0 (.b 6 0 (.b 4 0 (.p 1 3 (.p 3 5 (.p 11 8 (.b 9 0 (.p 8 10 (.b 13 0 (.p 10 12 (.l 36)) (.l 37)))
  (.b 12 0 (.p 9 10 (.p 10 13 (.l 37))) (.l 35)))))) (.b 10 0 (.p 8 9 (.p 9 12 (.l 35))) (.b 7 0 (.p
  4 5 (.p 5 8 (.b 13 0 (.p 10 12 (.l 36)) (.l 37)))) (.b 1 0 (.p 0 3 (.b 13 0 (.p 10 12 (.l 33)) (.l
  34))) (.b 13 0 (.p 10 12 (.l 12)) (.l 13)))))) (.b 9 0 (.p 8 10 (.b 13 0 (.p 10 12 (.b 4 0 (.p 1 3
  (.l 36)) (.l 36))) (.b 4 0 (.p 1 3 (.l 37)) (.l 37)))) (.b 12 0 (.p 9 10 (.p 10 13 (.l 43))) (.l
  4)))) (.b 4 0 (.p 1 3 (.l 1)) (.l 1))))) (.b 5 0 (.b 6 0 (.p 3 4 (.p 4 7 (.b 11 0 (.b 9 0 (.p 8 10
  (.b 13 0 (.p 10 12 (.l 20)) (.l 21))) (.b 12 0 (.p 9 10 (.p 10 13 (.l 21))) (.l 18))) (.l 17))))
  (.b 3 0 (.p 2 4 (.b 11 0 (.b 9 0 (.p 8 10 (.b 7 0 (.p 4 6 (.p 6 8 (.b 13 0 (.p 10 12 (.l 50)) (.l
  51)))) (.b 13 0 (.p 10 12 (.l 20)) (.l 21)))) (.b 12 0 (.p 9 10 (.p 10 13 (.l 52))) (.l 16))) (.b
  6 1 (.p 4 7 (.b 8 1 (.b 10 0 (.p 7 9 (.l 17)) (.l 14)) (.l 14))) (.l 14)))) (.b 9 0 (.b 11 0 (.p 8
  10 (.b 13 0 (.p 10 12 (.b 6 1 (.p 3 4 (.p 4 7 (.l 20))) (.l 41))) (.b 6 1 (.p 3 4 (.p 4 7 (.l
  21))) (.l 42)))) (.b 6 1 (.p 3 4 (.p 4 7 (.b 8 1 (.p 7 10 (.l 2)) (.l 2)))) (.l 2))) (.b 12 0 (.b
  11 0 (.p 9 10 (.p 10 13 (.l 43))) (.b 10 0 (.p 9 11 (.l 3)) (.l 3))) (.l 4))))) (.b 11 0 (.b 10 0
  (.p 8 9 (.p 9 12 (.b 6 0 (.b 8 1 (.p 5 7 (.p 12 4 (.l 27))) (.l 27)) (.l 27)))) (.b 7 0 (.b 6 0
  (.p 4 5 (.p 5 8 (.b 13 0 (.p 10 12 (.l 28)) (.l 29)))) (.b 13 0 (.p 10 12 (.b 8 1 (.p 6 9 (.l 28))
  (.l 28))) (.b 8 1 (.p 6 9 (.l 29)) (.l 29)))) (.b 13 0 (.p 10 12 (.b 6 0 (.b 5 1 (.p 3 4 (.b 1 0
  (.b 4 1 (.b 2 1 (.p 0 3 (.l 20)) (.l 20)) (.l 20)) (.l 12))) (.l 25)) (.l 25))) (.b 6 0 (.b 5 1
  (.p 3 4 (.b 1 0 (.b 4 1 (.b 2 1 (.p 0 3 (.l 21)) (.l 21)) (.l 21)) (.l 13))) (.l 26)) (.l 26)))))
  (.b 6 0 (.b 8 1 (.p 5 7 (.b 4 0 (.p 3 5 (.p 12 10 (.b 2 1 (.p 1 3 (.l 1)) (.l 0)))) (.l 0))) (.l
  0)) (.l 0))))))

def del0Tree3 : PeelTree :=
  (.b 8 0 (.b 6 0 (.p 5 7 (.b 4 0 (.p 3 5 (.p 11 2 (.p 12 10 (.b 13 0 (.b 11 0 (.p 10 12 (.l 25))
  (.l 24)) (.l 26))))) (.b 9 0 (.p 7 10 (.b 1 0 (.b 2 0 (.p 0 3 (.p 11 4 (.b 13 0 (.b 11 0 (.p 10 12
  (.l 33)) (.l 32)) (.l 34)))) (.b 5 0 (.p 3 4 (.b 13 0 (.b 11 0 (.p 10 12 (.l 20)) (.l 19)) (.l
  21))) (.b 13 0 (.b 11 0 (.p 10 12 (.l 25)) (.l 24)) (.l 26)))) (.b 13 0 (.b 11 0 (.p 10 12 (.l
  12)) (.l 11)) (.l 13)))) (.b 12 0 (.p 13 10 (.b 1 0 (.b 2 0 (.p 0 3 (.p 11 4 (.b 13 0 (.p 10 11
  (.l 32)) (.l 34)))) (.b 5 0 (.p 3 4 (.b 13 0 (.p 10 11 (.l 19)) (.l 21))) (.b 13 0 (.p 10 11 (.l
  24)) (.l 26)))) (.b 13 0 (.p 10 11 (.l 11)) (.l 13)))) (.b 1 0 (.b 10 0 (.p 7 9 (.p 12 4 (.p 13 12
  (.b 2 0 (.p 0 3 (.l 31)) (.l 18))))) (.b 2 0 (.p 0 3 (.p 11 4 (.l 31))) (.b 5 0 (.p 3 4 (.l 18))
  (.b 13 0 (.b 4 1 (.p 3 5 (.p 11 2 (.p 12 10 (.b 2 2 (.p 0 3 (.l 31)) (.l 18))))) (.b 4 2 (.b 2 1
  (.p 0 3 (.l 31)) (.l 18)) (.l 18))) (.l 26))))) (.l 10)))))) (.b 3 0 (.b 4 0 (.p 1 2 (.p 2 5 (.b
  10 0 (.p 7 9 (.p 12 6 (.b 11 0 (.p 9 12 (.l 23)) (.l 22)))) (.b 7 0 (.p 5 6 (.p 6 9 (.b 11 0 (.b
  12 0 (.p 9 10 (.p 10 13 (.l 53))) (.l 23)) (.l 22)))) (.b 13 0 (.b 9 0 (.p 6 7 (.p 7 10 (.b 12 0
  (.p 10 11 (.l 24)) (.l 25)))) (.b 11 0 (.p 10 12 (.l 23)) (.b 10 1 (.p 7 9 (.p 12 6 (.l 22))) (.l
  22)))) (.l 26)))))) (.b 10 0 (.p 7 9 (.b 7 0 (.p 5 6 (.b 11 0 (.p 9 12 (.b 1 0 (.p 0 2 (.l 16))
  (.l 8))) (.b 1 0 (.p 0 2 (.l 15)) (.l 7)))) (.b 12 0 (.p 9 11 (.p 13 6 (.b 1 0 (.p 0 2 (.l 15))
  (.l 7)))) (.b 1 0 (.p 0 2 (.l 18)) (.l 10))))) (.b 7 0 (.p 5 6 (.p 6 9 (.b 11 0 (.b 12 0 (.p 9 10
  (.p 10 13 (.b 1 0 (.p 0 2 (.l 52)) (.l 49)))) (.b 1 0 (.p 0 2 (.l 16)) (.l 8))) (.b 1 0 (.p 0 2
  (.l 15)) (.l 7))))) (.b 1 0 (.p 0 2 (.b 13 0 (.b 9 0 (.p 6 7 (.p 7 10 (.b 12 0 (.p 10 11 (.l 19))
  (.l 20)))) (.b 12 0 (.p 10 11 (.b 6 1 (.p 5 7 (.p 13 10 (.l 19))) (.l 19))) (.b 7 1 (.p 5 6 (.p 6
  9 (.b 6 2 (.b 4 1 (.p 2 5 (.l 16)) (.l 16)) (.l 16)))) (.b 7 2 (.b 9 1 (.p 7 10 (.b 10 2 (.b 11 0
  (.p 10 12 (.l 20)) (.l 19)) (.l 20))) (.l 18)) (.l 18))))) (.b 6 1 (.p 5 7 (.b 4 1 (.p 2 5 (.l
  26)) (.l 21))) (.l 21)))) (.b 13 0 (.b 9 0 (.p 6 7 (.p 7 10 (.b 12 0 (.p 10 11 (.l 11)) (.l 12))))
  (.b 12 0 (.p 10 11 (.b 6 1 (.p 5 7 (.p 13 10 (.l 11))) (.l 11))) (.b 7 1 (.p 5 6 (.p 6 9 (.b 9 2
  (.b 6 2 (.b 4 1 (.p 1 2 (.p 2 5 (.l 8))) (.l 8)) (.l 8)) (.l 10)))) (.b 7 2 (.b 9 1 (.p 7 10 (.b
  10 2 (.b 11 0 (.p 10 12 (.l 12)) (.l 11)) (.l 12))) (.l 10)) (.l 10))))) (.b 6 1 (.p 5 7 (.b 4 1
  (.p 1 2 (.p 2 5 (.l 26))) (.l 13))) (.l 13))))))) (.b 9 0 (.p 6 7 (.p 7 10 (.b 13 0 (.b 11 0 (.p
  10 12 (.l 39)) (.l 38)) (.l 40)))) (.b 11 0 (.b 12 0 (.p 9 10 (.p 10 13 (.l 43))) (.b 6 1 (.p 5 7
  (.b 10 0 (.p 7 9 (.p 9 12 (.p 12 4 (.l 4)))) (.b 10 1 (.p 7 9 (.p 9 12 (.p 12 4 (.l 4)))) (.l
  4)))) (.b 6 2 (.p 5 7 (.b 10 0 (.p 7 9 (.p 9 12 (.p 12 4 (.l 4)))) (.l 4))) (.l 4)))) (.b 10 0 (.p
  7 9 (.l 3)) (.b 10 1 (.p 7 9 (.l 3)) (.l 3))))))) (.b 2 0 (.b 3 0 (.p 0 1 (.p 1 4 (.b 10 0 (.b 5 0
  (.b 7 0 (.p 4 6 (.b 11 0 (.p 8 9 (.p 9 12 (.l 8))) (.l 6))) (.b 9 0 (.p 7 8 (.p 8 11 (.l 9))) (.b
  12 0 (.p 9 11 (.b 6 0 (.p 4 7 (.p 13 8 (.l 9))) (.l 7))) (.b 8 1 (.p 7 9 (.l 10)) (.l 10))))) (.b
  11 0 (.p 8 9 (.p 9 12 (.l 44))) (.l 5))) (.b 7 0 (.b 5 0 (.p 4 6 (.b 11 0 (.b 9 0 (.p 6 8 (.p 8 10
  (.b 13 0 (.p 10 12 (.l 47)) (.l 48)))) (.b 12 0 (.p 9 10 (.p 10 13 (.l 48))) (.l 8))) (.l 6))) (.b
  11 0 (.b 6 0 (.p 4 5 (.p 5 8 (.b 13 0 (.p 10 12 (.l 45)) (.l 46)))) (.b 9 0 (.p 6 8 (.p 8 10 (.b
  13 0 (.p 10 12 (.l 45)) (.l 46)))) (.b 12 0 (.p 9 10 (.p 10 13 (.l 46))) (.l 8)))) (.l 5))) (.b 13
  0 (.b 5 0 (.b 9 0 (.b 11 0 (.p 8 10 (.p 10 12 (.l 12))) (.b 6 0 (.p 4 7 (.l 9)) (.b 6 1 (.p 4 7
  (.b 8 1 (.p 7 10 (.l 6)) (.l 6))) (.l 6)))) (.b 12 0 (.p 10 11 (.l 11)) (.b 8 1 (.b 7 1 (.p 4 6
  (.l 8)) (.l 10)) (.l 10)))) (.b 11 0 (.p 10 12 (.l 12)) (.l 5))) (.l 13)))))) (.b 5 0 (.b 6 0 (.p
  3 4 (.p 4 7 (.b 11 0 (.b 9 0 (.p 8 10 (.b 13 0 (.p 10 12 (.l 33)) (.l 34))) (.b 12 0 (.p 9 10 (.p
  10 13 (.l 34))) (.l 31))) (.l 30)))) (.b 9 0 (.b 4 0 (.p 1 3 (.p 3 6 (.b 11 0 (.p 8 10 (.b 13 0
  (.p 10 12 (.l 41)) (.l 42))) (.l 2)))) (.b 10 0 (.p 7 8 (.p 8 11 (.l 2))) (.b 7 0 (.p 4 6 (.p 6 8
  (.b 11 0 (.p 8 10 (.b 13 0 (.p 10 12 (.l 41)) (.l 42))) (.l 2)))) (.b 1 0 (.p 0 3 (.b 13 0 (.b 11
  0 (.p 8 10 (.p 10 12 (.l 33))) (.b 6 1 (.p 3 4 (.p 4 7 (.b 8 1 (.p 7 10 (.l 2)) (.l 2)))) (.l 2)))
  (.l 34))) (.b 13 0 (.b 11 0 (.p 8 10 (.p 10 12 (.l 12))) (.b 6 1 (.p 3 4 (.p 4 7 (.b 8 1 (.p 7 10
  (.l 2)) (.l 2)))) (.l 2))) (.l 13)))))) (.b 12 0 (.b 11 0 (.p 9 10 (.p 10 13 (.l 43))) (.b 10 0
  (.p 9 11 (.l 3)) (.b 10 1 (.p 9 11 (.l 3)) (.l 3)))) (.b 6 1 (.p 3 4 (.p 4 7 (.b 8 1 (.b 10 0 (.p
  7 9 (.b 12 1 (.p 9 11 (.l 3)) (.l 4))) (.l 4)) (.l 4)))) (.l 4))))) (.b 11 0 (.b 6 0 (.b 4 0 (.p 1
  3 (.p 3 5 (.p 11 8 (.b 9 0 (.p 8 10 (.b 13 0 (.p 10 12 (.l 36)) (.l 37))) (.b 12 0 (.p 9 10 (.p 10
  13 (.l 37))) (.l 35)))))) (.b 10 0 (.p 8 9 (.p 9 12 (.b 4 1 (.p 1 3 (.p 3 5 (.p 11 8 (.l 35))))
  (.l 35)))) (.b 7 0 (.p 4 5 (.p 5 8 (.b 13 0 (.p 10 12 (.l 36)) (.l 37)))) (.b 1 0 (.p 0 3 (.b 13 0
  (.p 10 12 (.b 8 1 (.p 5 7 (.p 11 4 (.l 33))) (.l 33))) (.b 8 1 (.p 5 7 (.p 11 4 (.l 34))) (.l
  34)))) (.b 13 0 (.p 10 12 (.b 8 1 (.p 5 7 (.p 11 4 (.l 12))) (.l 12))) (.b 8 1 (.p 5 7 (.p 11 4
  (.l 13))) (.l 13))))))) (.b 9 0 (.p 8 10 (.b 13 0 (.p 10 12 (.b 4 0 (.p 1 3 (.l 36)) (.b 4 1 (.p 1
  3 (.l 36)) (.l 36)))) (.b 4 0 (.p 1 3 (.l 37)) (.b 4 1 (.p 1 3 (.l 37)) (.l 37))))) (.b 12 0 (.p 9
  10 (.p 10 13 (.l 43))) (.b 6 1 (.b 8 1 (.p 5 7 (.p 11 4 (.b 10 0 (.p 7 9 (.p 8 9 (.p 9 12 (.l
  4)))) (.l 4)))) (.l 4)) (.l 4))))) (.b 4 0 (.p 1 3 (.l 1)) (.b 4 1 (.p 1 3 (.l 1)) (.l 1)))))) (.b
  5 0 (.b 6 0 (.p 3 4 (.p 4 7 (.b 11 0 (.b 9 0 (.p 8 10 (.b 13 0 (.p 10 12 (.l 20)) (.l 21))) (.b 12
  0 (.p 9 10 (.p 10 13 (.l 21))) (.l 18))) (.l 17)))) (.b 3 0 (.p 2 4 (.b 10 0 (.b 9 0 (.p 7 8 (.p 8
  11 (.l 14))) (.b 12 0 (.p 9 11 (.l 15)) (.b 6 1 (.p 4 7 (.l 18)) (.l 16)))) (.b 7 0 (.p 4 6 (.b 11
  0 (.b 9 0 (.p 6 8 (.p 8 10 (.b 13 0 (.p 10 12 (.l 50)) (.l 51)))) (.b 12 0 (.p 9 10 (.p 10 13 (.l
  51))) (.l 16))) (.l 14))) (.b 13 0 (.b 11 0 (.p 10 12 (.l 20)) (.b 6 1 (.p 4 7 (.b 8 1 (.b 10 1
  (.p 7 9 (.l 17)) (.l 14)) (.l 14))) (.l 14))) (.l 21))))) (.b 9 0 (.b 4 0 (.p 2 3 (.p 3 6 (.b 11 0
  (.p 8 10 (.b 13 0 (.p 10 12 (.l 41)) (.l 42))) (.l 2)))) (.b 10 0 (.p 7 8 (.p 8 11 (.l 2))) (.b 7
  0 (.p 4 6 (.p 6 8 (.b 11 0 (.p 8 10 (.b 13 0 (.p 10 12 (.l 41)) (.l 42))) (.l 2)))) (.b 1 0 (.b 13
  0 (.b 11 0 (.p 8 10 (.p 10 12 (.b 4 1 (.p 2 3 (.p 3 6 (.l 20))) (.l 20)))) (.b 6 1 (.p 3 4 (.p 4 7
  (.b 8 1 (.p 7 10 (.l 2)) (.l 2)))) (.l 2))) (.b 4 1 (.p 2 3 (.p 3 6 (.l 21))) (.l 21))) (.b 13 0
  (.b 11 0 (.p 8 10 (.p 10 12 (.l 12))) (.b 6 1 (.p 3 4 (.p 4 7 (.b 8 1 (.p 7 10 (.l 2)) (.l 2))))
  (.l 2))) (.l 13)))))) (.b 12 0 (.b 11 0 (.p 9 10 (.p 10 13 (.l 43))) (.b 10 0 (.p 9 11 (.l 3)) (.b
  10 1 (.p 9 11 (.l 3)) (.l 3)))) (.b 6 1 (.p 3 4 (.p 4 7 (.l 18))) (.l 4)))))) (.b 11 0 (.b 10 0
  (.p 8 9 (.p 9 12 (.b 6 0 (.b 8 1 (.p 5 7 (.p 12 4 (.l 27))) (.b 8 2 (.p 5 7 (.p 12 4 (.l 27))) (.l
  27))) (.b 3 0 (.b 6 1 (.b 8 1 (.p 5 7 (.p 12 4 (.l 27))) (.l 27)) (.l 27)) (.l 4))))) (.b 7 0 (.b
  6 0 (.p 4 5 (.p 5 8 (.b 13 0 (.p 10 12 (.l 28)) (.l 29)))) (.b 3 0 (.b 13 0 (.p 10 12 (.b 8 1 (.p
  5 6 (.p 6 9 (.l 28))) (.b 8 2 (.p 6 9 (.l 28)) (.l 28)))) (.b 8 1 (.p 5 6 (.p 6 9 (.l 29))) (.b 8
  2 (.p 6 9 (.l 29)) (.l 29)))) (.b 9 0 (.p 6 8 (.p 8 10 (.b 13 0 (.p 10 12 (.l 28)) (.l 29)))) (.b
  12 0 (.p 9 10 (.p 10 13 (.l 43))) (.l 4))))) (.b 13 0 (.p 10 12 (.b 6 0 (.b 5 1 (.p 3 4 (.p 4 7
  (.b 1 0 (.b 4 2 (.b 2 1 (.p 0 3 (.l 20)) (.l 20)) (.l 20)) (.l 12)))) (.b 5 2 (.p 3 4 (.b 7 1 (.p
  5 8 (.b 1 0 (.b 8 2 (.b 10 1 (.p 8 9 (.l 27)) (.l 28)) (.l 28)) (.l 12))) (.l 25))) (.l 25))) (.b
  6 1 (.b 5 1 (.p 3 4 (.b 1 0 (.b 7 1 (.b 3 0 (.p 0 2 (.p 2 4 (.l 20))) (.b 9 0 (.p 6 8 (.p 8 10 (.l
  28))) (.l 4))) (.l 25)) (.l 12))) (.l 25)) (.l 25)))) (.b 6 0 (.b 5 1 (.p 3 4 (.p 4 7 (.b 1 0 (.b
  4 2 (.b 2 1 (.p 0 3 (.l 21)) (.l 21)) (.l 21)) (.l 13)))) (.b 5 2 (.p 3 4 (.b 7 1 (.p 5 8 (.b 1 0
  (.b 4 1 (.b 2 1 (.p 0 3 (.l 21)) (.b 2 2 (.p 0 3 (.l 21)) (.l 21))) (.b 4 2 (.b 2 1 (.p 0 3 (.l
  21)) (.l 21)) (.l 21))) (.l 13))) (.l 26))) (.l 26))) (.b 6 1 (.b 5 1 (.p 3 4 (.b 1 0 (.b 7 1 (.b
  4 1 (.p 2 3 (.b 2 1 (.p 0 3 (.l 21)) (.l 21))) (.b 4 2 (.b 2 1 (.p 0 3 (.l 21)) (.l 21)) (.l 21)))
  (.l 26)) (.l 13))) (.l 26)) (.l 26)))))) (.b 6 0 (.b 8 1 (.p 5 7 (.b 4 0 (.p 3 5 (.p 11 2 (.p 12
  10 (.b 2 2 (.p 1 3 (.l 1)) (.l 0))))) (.b 4 1 (.p 3 5 (.p 12 10 (.b 2 1 (.p 1 3 (.l 1)) (.l 0))))
  (.l 0)))) (.b 8 2 (.p 5 7 (.b 4 0 (.p 3 5 (.p 12 10 (.b 2 1 (.p 1 3 (.l 1)) (.l 0)))) (.l 0))) (.l
  0))) (.b 6 1 (.b 8 1 (.p 5 7 (.b 4 0 (.p 3 5 (.p 12 10 (.b 2 1 (.p 1 3 (.l 1)) (.l 0)))) (.l 0)))
  (.l 0)) (.l 0)))))))

theorem del0_tree2_ok :
    PeelTree.check del0Edges del0Covers 2 Vec14.zero
      (Vec14.ofFn (fun i => if i = 0 then 0 else 2)) del0Tree2 = true := by
  decide

theorem del0_tree3_ok :
    PeelTree.check del0Edges del0Covers 3 Vec14.zero
      (Vec14.ofFn (fun i => if i = 0 then 0 else 3)) del0Tree3 = true := by
  decide

/-! ## Certificates for `con0` (vDel = 0) -/

def con0Edges : List (List ℕ) :=
  [[1, 2], [1, 13], [12, 13], [2, 3, 4], [2, 4, 6], [2, 4, 12], [2, 10, 12], [3, 4, 5], [4, 5, 6], [5, 6, 7], [6, 7, 8], [7, 8, 9], [8, 9, 10], [8, 10, 12], [9, 10, 11], [10, 11, 12], [4, 6, 8, 10]]

def con0Covers : List (List ℕ) :=
  [[1, 3, 6, 9, 12], [1, 4, 6, 9, 12], [1, 4, 7, 9, 12], [1, 4, 7, 10, 12], [1, 4, 7, 10, 13], [2, 4, 7, 10, 13], [2, 5, 7, 10, 13], [2, 5, 8, 10, 13], [2, 5, 8, 11, 13], [1, 2, 5, 6, 9, 12], [1, 2, 5, 7, 10, 12], [1, 2, 5, 8, 9, 12], [1, 2, 5, 8, 10, 12], [1, 2, 5, 8, 11, 12], [1, 3, 6, 7, 10, 12], [1, 3, 6, 8, 10, 12], [1, 3, 6, 8, 11, 12], [1, 4, 5, 8, 9, 12], [1, 4, 5, 8, 10, 12], [1, 4, 5, 8, 10, 13], [1, 4, 5, 8, 11, 12], [1, 4, 6, 8, 10, 12], [1, 4, 6, 8, 10, 13], [1, 4, 6, 8, 11, 12], [1, 4, 6, 9, 10, 13], [1, 4, 7, 8, 11, 12], [2, 3, 6, 7, 10, 13], [2, 3, 6, 8, 10, 13], [2, 3, 6, 8, 11, 13], [2, 3, 6, 9, 10, 13], [2, 3, 6, 9, 12, 13], [2, 4, 6, 8, 10, 13], [2, 4, 6, 8, 11, 13], [2, 4, 6, 9, 10, 13], [2, 4, 6, 9, 12, 13], [2, 4, 7, 8, 11, 13], [2, 4, 7, 9, 12, 13], [2, 5, 6, 9, 10, 13], [2, 5, 6, 9, 12, 13], [2, 5, 8, 9, 12, 13]]

def con0Tree2 : PeelTree :=
  (.b 6 0 (.b 2 0 (.p 0 1 (.p 4 4 (.b 10 0 (.p 6 12 (.b 7 0 (.p 9 5 (.p 10 8 (.b 11 0 (.p 14 9 (.l
  17)) (.l 20)))) (.b 9 0 (.p 12 8 (.p 14 11 (.l 25))) (.b 8 0 (.p 10 7 (.p 12 9 (.l 2))) (.l 2)))))
  (.b 7 0 (.p 9 5 (.p 10 8 (.b 13 0 (.p 2 12 (.l 18)) (.l 19)))) (.b 13 0 (.p 2 12 (.l 3)) (.l
  4)))))) (.b 8 0 (.p 10 7 (.b 10 0 (.p 12 9 (.p 13 12 (.p 16 4 (.b 1 0 (.p 0 2 (.p 1 13 (.l 36)))
  (.l 2))))) (.b 5 0 (.p 8 4 (.b 13 0 (.p 1 1 (.p 2 12 (.l 3))) (.b 10 1 (.p 12 9 (.p 13 12 (.l 5)))
  (.l 5)))) (.b 13 0 (.p 1 1 (.p 2 12 (.l 10))) (.b 10 1 (.p 12 9 (.p 13 12 (.p 16 4 (.l 6)))) (.l
  6)))))) (.b 5 0 (.p 8 4 (.p 9 7 (.b 11 0 (.b 12 0 (.p 2 13 (.p 15 10 (.l 5))) (.b 9 0 (.p 14 10
  (.b 1 0 (.p 0 2 (.p 1 13 (.l 5))) (.l 3))) (.b 1 0 (.p 0 2 (.p 1 13 (.l 36))) (.l 2)))) (.b 13 0
  (.p 1 1 (.p 2 12 (.l 25))) (.l 35))))) (.b 11 0 (.b 10 0 (.p 14 9 (.p 15 12 (.b 13 0 (.p 1 1 (.l
  11)) (.l 39)))) (.b 7 0 (.p 9 5 (.p 10 8 (.b 13 0 (.p 1 1 (.p 2 12 (.l 12))) (.b 10 1 (.p 14 9 (.p
  15 12 (.l 7))) (.l 7))))) (.b 13 0 (.p 1 1 (.p 2 12 (.b 5 1 (.p 8 4 (.l 3)) (.l 10)))) (.b 10 1
  (.p 14 9 (.p 15 12 (.b 5 1 (.p 8 4 (.l 7)) (.l 6)))) (.l 7))))) (.b 13 0 (.p 1 1 (.p 2 12 (.l
  13))) (.l 8)))))) (.b 12 0 (.p 2 13 (.b 2 0 (.p 0 1 (.p 5 4 (.p 6 10 (.b 7 0 (.b 9 0 (.p 11 8 (.l
  22)) (.l 24)) (.l 4))))) (.b 8 0 (.p 13 10 (.b 4 0 (.p 5 2 (.b 5 0 (.p 7 3 (.p 8 6 (.b 7 0 (.p 11
  9 (.l 29)) (.l 26)))) (.b 7 0 (.p 10 6 (.p 11 9 (.l 37))) (.l 6)))) (.b 7 0 (.p 10 6 (.p 11 9 (.b
  1 0 (.p 0 2 (.l 33)) (.l 24)))) (.b 1 0 (.p 0 2 (.l 5)) (.l 4))))) (.b 5 0 (.b 4 0 (.p 5 2 (.p 7 3
  (.p 8 6 (.b 11 0 (.p 15 10 (.l 27)) (.l 28))))) (.b 10 0 (.p 6 2 (.p 13 8 (.p 15 11 (.b 3 0 (.p 7
  4 (.l 32)) (.l 28))))) (.b 7 0 (.p 9 6 (.b 3 0 (.p 7 4 (.b 11 0 (.p 15 10 (.l 31)) (.l 32))) (.b
  11 0 (.p 15 10 (.l 27)) (.l 28)))) (.b 1 0 (.p 0 2 (.l 5)) (.l 4))))) (.b 11 0 (.p 15 10 (.l 7))
  (.l 8)))))) (.b 9 0 (.b 2 0 (.p 0 1 (.b 4 0 (.p 3 3 (.p 4 6 (.p 5 12 (.b 8 0 (.p 11 7 (.p 12 10
  (.l 14))) (.b 11 0 (.p 14 10 (.l 15)) (.l 16)))))) (.b 10 0 (.p 6 12 (.p 12 8 (.p 14 11 (.b 3 0
  (.p 3 4 (.l 23)) (.l 16))))) (.b 7 0 (.p 11 8 (.b 3 0 (.p 3 4 (.b 10 1 (.p 14 11 (.l 23)) (.l
  21))) (.b 10 1 (.p 14 11 (.l 16)) (.l 15)))) (.b 13 0 (.p 2 12 (.l 3)) (.l 4)))))) (.b 8 0 (.p 11
  7 (.p 12 10 (.b 5 0 (.b 1 0 (.p 0 2 (.p 1 13 (.b 4 0 (.p 7 3 (.p 8 6 (.l 26))) (.l 5)))) (.b 3 0
  (.p 7 4 (.l 3)) (.l 14))) (.b 13 0 (.p 1 1 (.p 2 12 (.l 10))) (.l 6))))) (.b 5 0 (.b 1 0 (.p 0 2
  (.p 1 13 (.b 4 0 (.p 7 3 (.p 8 6 (.b 11 0 (.p 14 10 (.l 27)) (.l 28)))) (.b 10 0 (.p 12 8 (.p 14
  11 (.b 3 0 (.p 7 4 (.l 32)) (.l 28)))) (.b 7 0 (.p 9 6 (.p 11 8 (.l 31))) (.l 5)))))) (.b 4 0 (.p
  7 3 (.p 8 6 (.b 11 0 (.p 14 10 (.l 15)) (.b 13 0 (.p 1 1 (.p 2 12 (.l 16))) (.l 28))))) (.b 10 0
  (.p 12 8 (.p 14 11 (.b 3 0 (.p 7 4 (.l 23)) (.l 16)))) (.b 7 0 (.p 9 6 (.p 11 8 (.b 10 1 (.p 14 11
  (.l 21)) (.l 21)))) (.b 10 1 (.p 14 11 (.l 3)) (.l 3)))))) (.b 11 0 (.p 14 10 (.b 13 0 (.p 1 1 (.p
  2 12 (.l 12))) (.l 7))) (.b 13 0 (.p 1 1 (.p 2 12 (.l 13))) (.l 8)))))) (.b 1 0 (.p 0 2 (.p 1 13
  (.b 3 0 (.b 8 0 (.b 10 0 (.p 12 9 (.p 13 12 (.b 4 0 (.p 7 5 (.p 16 6 (.l 38))) (.b 4 1 (.p 7 5 (.b
  6 1 (.p 10 7 (.l 36)) (.l 34))) (.l 34))))) (.b 4 0 (.p 7 5 (.l 38)) (.b 7 0 (.p 10 6 (.p 11 9 (.l
  33))) (.l 5)))) (.b 5 0 (.p 7 4 (.l 34)) (.b 11 0 (.b 4 0 (.p 7 5 (.l 38)) (.l 34)) (.l 8)))) (.l
  30)))) (.b 3 0 (.b 2 0 (.p 0 1 (.p 3 4 (.l 1))) (.b 8 0 (.b 4 0 (.p 3 2 (.p 7 5 (.l 9))) (.b 4 1
  (.p 7 5 (.b 10 0 (.p 12 9 (.p 13 12 (.b 6 1 (.p 10 7 (.l 2)) (.l 1)))) (.l 1))) (.l 1))) (.b 5 0
  (.p 7 4 (.l 1)) (.b 11 0 (.b 4 0 (.p 3 2 (.p 7 5 (.l 9))) (.l 1)) (.b 13 0 (.p 1 1 (.p 2 12 (.l
  13))) (.l 8)))))) (.l 0))))))

def con0Tree3 : PeelTree :=
  (.b 6 0 (.b 2 0 (.p 0 1 (.p 4 4 (.b 10 0 (.p 6 12 (.b 7 0 (.p 9 5 (.p 10 8 (.b 11 0 (.p 14 9 (.l
  17)) (.l 20)))) (.b 9 0 (.p 12 8 (.p 14 11 (.l 25))) (.b 8 0 (.p 10 7 (.p 12 9 (.l 2))) (.b 8 1
  (.p 10 7 (.p 12 9 (.l 2))) (.l 2)))))) (.b 7 0 (.p 9 5 (.p 10 8 (.b 13 0 (.p 2 12 (.l 18)) (.l
  19)))) (.b 13 0 (.p 2 12 (.l 3)) (.l 4)))))) (.b 8 0 (.p 10 7 (.b 10 0 (.p 12 9 (.p 13 12 (.p 16 4
  (.b 1 0 (.p 0 2 (.p 1 13 (.l 36))) (.l 2))))) (.b 5 0 (.p 8 4 (.b 13 0 (.p 1 1 (.p 2 12 (.l 3)))
  (.b 10 1 (.p 12 9 (.p 13 12 (.l 5))) (.b 10 2 (.p 12 9 (.p 13 12 (.l 5))) (.l 5))))) (.b 13 0 (.p
  1 1 (.p 2 12 (.l 10))) (.b 10 1 (.p 12 9 (.p 13 12 (.p 16 4 (.l 6)))) (.b 10 2 (.p 12 9 (.p 13 12
  (.p 16 4 (.l 6)))) (.l 6))))))) (.b 5 0 (.p 8 4 (.p 9 7 (.b 11 0 (.b 12 0 (.p 2 13 (.p 15 10 (.l
  5))) (.b 9 0 (.p 14 10 (.b 1 0 (.p 0 2 (.p 1 13 (.l 5))) (.l 3))) (.b 1 0 (.p 0 2 (.p 1 13 (.l
  36))) (.l 2)))) (.b 13 0 (.p 1 1 (.p 2 12 (.l 25))) (.l 35))))) (.b 11 0 (.b 10 0 (.p 14 9 (.p 15
  12 (.b 13 0 (.p 1 1 (.l 11)) (.l 39)))) (.b 7 0 (.p 9 5 (.p 10 8 (.b 13 0 (.p 1 1 (.p 2 12 (.l
  12))) (.b 10 1 (.p 14 9 (.p 15 12 (.l 7))) (.b 10 2 (.p 14 9 (.p 15 12 (.l 7))) (.l 7)))))) (.b 13
  0 (.p 1 1 (.p 2 12 (.b 5 1 (.p 8 4 (.p 9 7 (.l 3))) (.b 5 2 (.p 8 4 (.b 4 1 (.p 4 2 (.b 10 1 (.p
  14 9 (.l 2)) (.l 3))) (.l 3))) (.l 10))))) (.b 10 1 (.p 14 9 (.p 15 12 (.b 5 1 (.p 8 4 (.p 9 7 (.l
  7))) (.b 5 2 (.p 8 4 (.b 1 0 (.p 0 2 (.p 1 13 (.l 36))) (.l 2))) (.l 6))))) (.b 10 2 (.p 14 9 (.p
  15 12 (.b 4 0 (.p 4 2 (.p 8 5 (.l 6))) (.l 7)))) (.l 7)))))) (.b 13 0 (.p 1 1 (.p 2 12 (.l 13)))
  (.l 8)))))) (.b 12 0 (.p 2 13 (.b 2 0 (.p 0 1 (.p 5 4 (.p 6 10 (.b 7 0 (.b 9 0 (.p 11 8 (.l 22))
  (.l 24)) (.l 4))))) (.b 8 0 (.p 13 10 (.b 4 0 (.p 5 2 (.b 5 0 (.p 7 3 (.p 8 6 (.b 7 0 (.p 11 9 (.l
  29)) (.l 26)))) (.b 7 0 (.p 10 6 (.p 11 9 (.l 37))) (.b 6 1 (.p 8 5 (.p 10 7 (.l 6))) (.l 6)))))
  (.b 7 0 (.p 10 6 (.p 11 9 (.b 1 0 (.p 0 2 (.l 33)) (.l 24)))) (.b 1 0 (.p 0 2 (.l 5)) (.l 4)))))
  (.b 5 0 (.b 4 0 (.p 5 2 (.p 7 3 (.p 8 6 (.b 11 0 (.p 15 10 (.l 27)) (.l 28))))) (.b 10 0 (.p 6 2
  (.p 13 8 (.p 15 11 (.b 3 0 (.p 7 4 (.l 32)) (.l 28))))) (.b 7 0 (.p 9 6 (.b 3 0 (.p 7 4 (.b 11 0
  (.p 15 10 (.l 31)) (.l 32))) (.b 11 0 (.p 15 10 (.b 4 1 (.p 5 2 (.p 7 3 (.l 27))) (.l 27))) (.b 4
  1 (.p 5 2 (.p 7 3 (.l 28))) (.l 28))))) (.b 1 0 (.p 0 2 (.l 5)) (.l 4))))) (.b 11 0 (.p 15 10 (.l
  7)) (.l 8)))))) (.b 9 0 (.b 2 0 (.p 0 1 (.b 4 0 (.p 3 3 (.p 4 6 (.p 5 12 (.b 8 0 (.p 11 7 (.p 12
  10 (.l 14))) (.b 11 0 (.p 14 10 (.l 15)) (.l 16)))))) (.b 10 0 (.p 6 12 (.p 12 8 (.p 14 11 (.b 3 0
  (.p 3 4 (.l 23)) (.l 16))))) (.b 7 0 (.p 11 8 (.b 3 0 (.p 3 4 (.b 13 0 (.p 2 12 (.l 21)) (.l 22)))
  (.b 11 0 (.p 14 10 (.l 15)) (.b 10 1 (.p 6 12 (.p 14 11 (.l 16))) (.l 16))))) (.b 13 0 (.p 2 12
  (.b 4 1 (.p 3 3 (.p 4 6 (.l 3))) (.l 3))) (.b 4 1 (.p 3 3 (.p 4 6 (.p 5 12 (.l 4)))) (.l 4)))))))
  (.b 8 0 (.p 11 7 (.p 12 10 (.b 5 0 (.b 1 0 (.p 0 2 (.p 1 13 (.b 4 0 (.p 7 3 (.p 8 6 (.l 26))) (.l
  5)))) (.b 3 0 (.p 7 4 (.l 3)) (.l 14))) (.b 13 0 (.p 1 1 (.p 2 12 (.l 10))) (.l 6))))) (.b 5 0 (.b
  4 0 (.p 7 3 (.p 8 6 (.b 11 0 (.p 14 10 (.b 1 0 (.p 0 2 (.p 1 13 (.l 27))) (.l 15))) (.b 13 0 (.p 1
  1 (.p 2 12 (.l 16))) (.l 28))))) (.b 10 0 (.p 12 8 (.p 14 11 (.b 1 0 (.p 0 2 (.p 1 13 (.b 3 0 (.p
  7 4 (.l 32)) (.l 28)))) (.b 3 0 (.p 7 4 (.l 23)) (.l 16))))) (.b 7 0 (.p 9 6 (.p 11 8 (.b 1 0 (.p
  0 2 (.p 1 13 (.l 31))) (.b 3 0 (.p 7 4 (.b 13 0 (.p 1 1 (.p 2 12 (.l 21))) (.b 10 1 (.p 14 11 (.l
  23)) (.l 31)))) (.b 10 1 (.p 14 11 (.l 16)) (.b 10 2 (.p 14 11 (.l 15)) (.l 15))))))) (.b 1 0 (.p
  0 2 (.p 1 13 (.l 5))) (.b 13 0 (.p 1 1 (.p 2 12 (.l 3))) (.b 1 1 (.p 0 2 (.p 1 13 (.b 13 2 (.b 4 1
  (.p 7 3 (.p 8 6 (.l 5))) (.l 5)) (.l 4)))) (.b 1 2 (.b 13 1 (.p 2 12 (.b 10 1 (.p 12 8 (.p 14 11
  (.l 3))) (.l 3))) (.l 4)) (.l 4)))))))) (.b 11 0 (.p 14 10 (.b 13 0 (.p 1 1 (.p 2 12 (.l 12))) (.l
  7))) (.b 13 0 (.p 1 1 (.p 2 12 (.l 13))) (.l 8)))))) (.b 1 0 (.p 0 2 (.p 1 13 (.b 3 0 (.b 8 0 (.b
  10 0 (.p 12 9 (.p 13 12 (.b 4 0 (.p 7 5 (.p 16 6 (.l 38))) (.b 7 0 (.p 10 6 (.l 34)) (.l 36)))))
  (.b 4 0 (.p 7 5 (.l 38)) (.b 7 0 (.p 10 6 (.p 11 9 (.l 33))) (.b 4 1 (.p 7 5 (.l 6)) (.l 5)))))
  (.b 5 0 (.p 7 4 (.l 34)) (.b 11 0 (.b 10 0 (.p 14 9 (.p 15 12 (.l 39))) (.b 7 0 (.b 10 1 (.p 14 9
  (.p 15 12 (.b 4 0 (.p 7 5 (.l 38)) (.l 7)))) (.l 7)) (.b 6 1 (.b 5 1 (.p 7 4 (.l 5)) (.l 6)) (.l
  6)))) (.l 8)))) (.l 30)))) (.b 3 0 (.b 2 0 (.p 0 1 (.p 3 4 (.l 1))) (.b 8 0 (.b 4 0 (.p 3 2 (.p 7
  5 (.l 9))) (.b 7 0 (.p 10 6 (.p 11 9 (.b 4 1 (.p 3 2 (.p 7 5 (.l 1))) (.l 1)))) (.b 4 1 (.p 3 2
  (.p 7 5 (.b 10 0 (.p 12 9 (.p 13 12 (.p 16 6 (.l 2)))) (.b 10 1 (.p 12 9 (.p 13 12 (.b 6 1 (.p 10
  7 (.l 2)) (.l 1)))) (.l 1))))) (.b 4 2 (.p 7 5 (.b 10 0 (.p 12 9 (.p 13 12 (.l 2))) (.l 1))) (.l
  1))))) (.b 5 0 (.p 7 4 (.l 1)) (.b 11 0 (.b 4 0 (.p 3 2 (.p 7 5 (.l 9))) (.b 4 1 (.p 3 2 (.p 7 5
  (.b 10 0 (.p 14 9 (.p 15 12 (.b 6 1 (.b 8 1 (.p 10 7 (.l 2)) (.l 1)) (.l 1)))) (.l 1)))) (.l 1)))
  (.b 13 0 (.p 1 1 (.p 2 12 (.l 13))) (.l 8)))))) (.l 0))))))

theorem con0_tree2_ok :
    PeelTree.check con0Edges con0Covers 2 Vec14.zero
      (Vec14.ofFn (fun i => if i = 0 then 0 else 2)) con0Tree2 = true := by
  decide

theorem con0_tree3_ok :
    PeelTree.check con0Edges con0Covers 3 Vec14.zero
      (Vec14.ofFn (fun i => if i = 0 then 0 else 3)) con0Tree3 = true := by
  decide

/-! ## Certificates for `con1` (vDel = 1) -/

def con1Edges : List (List ℕ) :=
  [[0, 2], [0, 13], [2, 3], [3, 4, 5], [4, 5, 6], [5, 6, 7], [6, 7, 8], [7, 8, 9], [8, 9, 10], [9, 10, 11], [10, 11, 12], [11, 12, 13], [0, 8, 10, 12], [2, 4, 6, 8], [4, 6, 8, 10], [6, 8, 10, 12]]

def con1Covers : List (List ℕ) :=
  [[0, 2, 5, 8, 11], [0, 3, 5, 8, 11], [0, 3, 6, 8, 11], [0, 3, 6, 9, 11], [0, 3, 6, 9, 12], [2, 4, 7, 10, 13], [2, 5, 7, 10, 13], [2, 5, 8, 10, 13], [2, 5, 8, 11, 13], [0, 2, 4, 6, 8, 11], [0, 2, 4, 6, 9, 11], [0, 2, 4, 6, 9, 12], [0, 2, 4, 7, 8, 11], [0, 2, 4, 7, 9, 12], [0, 2, 4, 7, 10, 11], [0, 2, 4, 7, 10, 12], [0, 2, 5, 6, 9, 11], [0, 2, 5, 6, 9, 12], [0, 2, 5, 7, 10, 11], [0, 2, 5, 7, 10, 12], [0, 2, 5, 8, 9, 12], [0, 2, 5, 8, 10, 12], [0, 3, 4, 7, 8, 11], [0, 3, 4, 7, 9, 12], [0, 3, 4, 7, 10, 11], [0, 3, 4, 7, 10, 12], [0, 3, 4, 7, 10, 13], [0, 3, 5, 8, 9, 12], [0, 3, 5, 8, 10, 12], [0, 3, 5, 8, 10, 13], [0, 3, 6, 7, 10, 11], [0, 3, 6, 7, 10, 12], [0, 3, 6, 7, 10, 13], [0, 3, 6, 8, 10, 12], [0, 3, 6, 8, 10, 13], [0, 3, 6, 9, 10, 13], [2, 3, 6, 7, 10, 13], [2, 3, 6, 8, 10, 13], [2, 3, 6, 8, 11, 13], [2, 3, 6, 9, 10, 13], [2, 3, 6, 9, 12, 13], [2, 4, 6, 8, 10, 13], [2, 4, 6, 8, 11, 13], [2, 4, 6, 9, 10, 13], [2, 4, 6, 9, 12, 13], [2, 4, 7, 8, 11, 13], [2, 4, 7, 9, 12, 13], [2, 5, 6, 9, 10, 13], [2, 5, 6, 9, 12, 13], [2, 5, 8, 9, 12, 13], [0, 2, 4, 6, 8, 10, 12]]

def con1Tree2 : PeelTree :=
  (.b 6 0 (.b 10 0 (.b 8 0 (.p 6 7 (.p 8 9 (.p 14 4 (.p 15 12 (.b 0 0 (.p 0 2 (.p 1 13 (.l 46))) (.b
  3 0 (.p 2 2 (.l 13)) (.l 23))))))) (.b 0 0 (.p 0 2 (.p 1 13 (.b 5 0 (.p 4 4 (.p 5 7 (.b 11 0 (.p 9
  9 (.p 10 12 (.l 46))) (.l 45)))) (.b 11 0 (.p 9 9 (.p 10 12 (.l 49))) (.l 8))))) (.b 5 0 (.p 4 4
  (.p 5 7 (.b 11 0 (.p 9 9 (.p 10 12 (.b 3 0 (.p 2 2 (.l 13)) (.l 23)))) (.b 3 0 (.p 2 2 (.b 8 1 (.p
  8 9 (.p 15 12 (.l 12))) (.l 12))) (.b 8 1 (.p 8 9 (.p 15 12 (.l 22))) (.l 22)))))) (.b 11 0 (.p 9
  9 (.p 10 12 (.b 3 0 (.p 2 2 (.l 20)) (.b 4 0 (.p 4 5 (.p 14 8 (.l 27))) (.l 27))))) (.b 3 0 (.p 2
  2 (.b 8 1 (.p 6 7 (.p 8 9 (.p 14 4 (.p 15 12 (.l 0))))) (.l 0))) (.b 4 0 (.p 4 5 (.p 14 8 (.l 1)))
  (.b 8 1 (.p 6 7 (.p 8 9 (.p 15 12 (.l 1)))) (.l 1)))))))) (.b 2 0 (.p 0 0 (.p 2 3 (.b 8 0 (.p 6 7
  (.p 13 4 (.b 13 0 (.b 12 0 (.p 11 11 (.p 15 10 (.l 24))) (.b 9 0 (.p 8 10 (.l 25)) (.l 23))) (.l
  26)))) (.b 5 0 (.p 4 4 (.p 5 7 (.b 11 0 (.b 12 0 (.p 10 10 (.p 11 13 (.l 26))) (.b 9 0 (.p 9 10
  (.l 25)) (.l 23))) (.l 22)))) (.b 11 0 (.b 4 0 (.p 4 5 (.p 13 8 (.b 13 0 (.p 11 12 (.l 28)) (.l
  29)))) (.b 7 0 (.p 5 5 (.p 6 8 (.b 13 0 (.p 11 12 (.l 28)) (.l 29)))) (.b 13 0 (.p 11 12 (.l 25))
  (.l 26)))) (.l 1)))))) (.b 5 0 (.p 4 4 (.p 5 7 (.b 13 0 (.p 1 0 (.b 12 0 (.p 11 11 (.l 14)) (.b 9
  0 (.b 10 1 (.p 8 8 (.p 9 11 (.l 12))) (.l 15)) (.l 13)))) (.l 5)))) (.b 7 0 (.p 5 5 (.p 6 8 (.b 13
  0 (.p 1 0 (.b 11 0 (.p 11 12 (.l 21)) (.l 0))) (.l 7)))) (.b 13 0 (.p 1 0 (.b 8 0 (.p 6 7 (.b 11 0
  (.p 11 12 (.l 19)) (.b 10 1 (.p 8 9 (.p 14 4 (.p 15 12 (.l 18)))) (.l 18)))) (.b 11 0 (.p 11 12
  (.b 5 1 (.p 4 4 (.l 15)) (.l 19))) (.b 8 1 (.b 4 0 (.p 4 5 (.b 2 1 (.p 2 3 (.l 1)) (.l 0))) (.l
  0)) (.l 0))))) (.b 5 1 (.p 4 4 (.b 7 1 (.p 6 8 (.l 5)) (.l 6))) (.l 6))))))) (.b 0 0 (.p 0 2 (.p 1
  13 (.b 8 0 (.b 10 0 (.p 8 9 (.p 12 12 (.b 3 0 (.b 4 0 (.p 3 5 (.p 14 6 (.l 48))) (.b 6 1 (.p 6 7
  (.l 46)) (.l 44))) (.l 40)))) (.b 4 0 (.b 5 0 (.p 3 3 (.p 4 6 (.b 7 0 (.p 7 9 (.l 39)) (.l 36))))
  (.b 7 0 (.p 6 6 (.p 7 9 (.l 47))) (.l 6))) (.b 7 0 (.p 6 6 (.p 7 9 (.l 43))) (.l 5)))) (.b 5 0 (.b
  10 0 (.b 12 0 (.p 10 11 (.p 12 8 (.b 3 0 (.p 3 4 (.l 42)) (.l 38)))) (.b 9 0 (.p 8 8 (.p 9 11 (.b
  3 0 (.p 3 4 (.l 42)) (.l 38)))) (.b 3 0 (.p 3 4 (.l 44)) (.l 40)))) (.b 4 0 (.p 3 3 (.p 4 6 (.b 7
  0 (.b 8 1 (.p 7 9 (.b 10 1 (.b 12 0 (.p 10 11 (.l 38)) (.l 37)) (.l 37))) (.l 37)) (.l 36)))) (.b
  7 0 (.p 5 6 (.b 8 1 (.p 7 9 (.b 10 1 (.b 12 0 (.p 10 11 (.l 42)) (.l 41)) (.l 41))) (.l 41))) (.l
  5)))) (.b 11 0 (.b 10 0 (.p 9 9 (.p 10 12 (.l 49))) (.b 4 0 (.b 7 0 (.b 8 1 (.p 7 9 (.b 10 1 (.p
  10 12 (.l 7)) (.l 7))) (.l 7)) (.l 6)) (.b 7 0 (.b 8 1 (.p 7 9 (.b 10 1 (.p 10 12 (.l 7)) (.l 7)))
  (.l 7)) (.l 5)))) (.l 8)))))) (.b 9 0 (.b 10 0 (.p 8 8 (.p 9 11 (.b 3 0 (.p 2 2 (.b 5 0 (.p 3 4
  (.l 9)) (.l 0))) (.l 2)))) (.b 2 0 (.p 0 0 (.p 2 3 (.b 8 0 (.p 7 7 (.p 8 10 (.b 13 0 (.b 11 0 (.p
  11 12 (.l 31)) (.l 30)) (.l 32)))) (.b 5 0 (.b 11 0 (.p 9 10 (.b 13 0 (.p 11 12 (.b 8 1 (.p 7 7
  (.b 6 1 (.p 4 4 (.l 25)) (.l 31))) (.l 33))) (.b 8 1 (.p 7 7 (.b 6 1 (.p 4 4 (.l 26)) (.l 32)))
  (.l 34)))) (.b 8 1 (.p 7 7 (.b 6 1 (.p 4 4 (.l 2)) (.l 2))) (.l 2))) (.b 11 0 (.p 9 10 (.b 12 0
  (.p 11 13 (.l 29)) (.l 28))) (.l 1)))))) (.b 4 0 (.b 5 0 (.p 3 3 (.p 4 6 (.b 8 0 (.p 7 7 (.p 8 10
  (.b 13 0 (.p 1 0 (.b 12 0 (.p 11 11 (.l 30)) (.l 31))) (.l 36)))) (.b 11 0 (.p 9 10 (.b 13 0 (.p 1
  0 (.p 11 12 (.l 33))) (.l 37))) (.l 2))))) (.b 7 0 (.p 7 8 (.b 13 0 (.p 1 0 (.b 11 0 (.p 9 10 (.p
  11 12 (.l 21))) (.l 0))) (.l 7))) (.b 13 0 (.p 1 0 (.b 8 0 (.p 7 7 (.p 8 10 (.b 12 0 (.p 11 11 (.l
  18)) (.l 19)))) (.b 11 0 (.p 9 10 (.p 11 12 (.l 19))) (.l 0)))) (.l 6)))) (.b 7 0 (.p 7 8 (.b 11 0
  (.p 9 10 (.b 5 0 (.p 5 6 (.b 13 0 (.p 1 0 (.p 11 12 (.l 50))) (.l 41))) (.b 13 0 (.p 1 0 (.p 11 12
  (.l 21))) (.l 7)))) (.b 3 0 (.p 2 2 (.b 5 0 (.p 3 4 (.p 5 6 (.l 9))) (.l 0))) (.l 2)))) (.b 13 0
  (.p 1 0 (.b 8 0 (.p 7 7 (.p 8 10 (.b 12 0 (.p 11 11 (.l 14)) (.l 15)))) (.b 5 0 (.b 11 0 (.p 9 10
  (.p 11 12 (.l 15))) (.b 3 0 (.p 2 2 (.p 3 4 (.l 9))) (.l 2))) (.b 11 0 (.p 9 10 (.p 11 12 (.l
  15))) (.l 0))))) (.l 5)))))) (.b 11 0 (.b 12 0 (.p 10 10 (.p 11 13 (.b 3 0 (.p 2 2 (.b 4 0 (.p 3 5
  (.l 47)) (.b 7 0 (.b 6 1 (.p 5 5 (.p 6 8 (.l 7))) (.l 43)) (.l 5)))) (.l 35)))) (.b 3 0 (.p 2 2
  (.b 4 0 (.p 3 5 (.b 8 0 (.b 10 0 (.p 8 9 (.p 10 12 (.p 14 6 (.l 17)))) (.l 17)) (.l 17))) (.b 10 0
  (.p 9 9 (.p 10 12 (.b 6 1 (.b 4 1 (.p 3 5 (.b 8 0 (.p 6 7 (.l 13)) (.l 11))) (.l 11)) (.l 11))))
  (.b 6 1 (.b 4 1 (.p 3 5 (.l 11)) (.l 11)) (.l 11))))) (.b 8 0 (.b 10 0 (.p 8 9 (.p 10 12 (.l 4)))
  (.l 4)) (.l 4)))) (.b 3 0 (.p 2 2 (.b 8 0 (.b 10 0 (.p 8 9 (.b 5 0 (.p 3 4 (.l 10)) (.b 6 1 (.p 6
  7 (.p 14 4 (.p 15 12 (.l 16)))) (.l 16)))) (.b 4 0 (.p 3 5 (.l 16)) (.b 6 1 (.p 6 7 (.b 13 0 (.p 1
  0 (.b 4 1 (.p 3 5 (.l 10)) (.l 10))) (.l 5))) (.l 10)))) (.b 5 0 (.p 3 4 (.b 10 0 (.b 9 1 (.b 11 1
  (.p 10 12 (.l 11)) (.l 10)) (.l 10)) (.l 10))) (.b 8 1 (.b 10 0 (.b 12 0 (.p 10 11 (.b 0 1 (.p 1
  13 (.l 8)) (.l 0))) (.l 0)) (.l 0)) (.l 0))))) (.b 10 0 (.b 9 1 (.p 8 8 (.b 11 1 (.p 10 12 (.l 4))
  (.l 3))) (.l 3)) (.l 3)))))))

def con1Tree3 : PeelTree :=
  (.b 6 0 (.b 10 0 (.b 8 0 (.p 6 7 (.p 8 9 (.p 14 4 (.p 15 12 (.b 0 0 (.p 0 2 (.p 1 13 (.l 46))) (.b
  3 0 (.p 2 2 (.l 13)) (.l 23))))))) (.b 0 0 (.p 0 2 (.p 1 13 (.b 5 0 (.p 4 4 (.p 5 7 (.b 11 0 (.p 9
  9 (.p 10 12 (.l 46))) (.l 45)))) (.b 11 0 (.p 9 9 (.p 10 12 (.l 49))) (.l 8))))) (.b 5 0 (.p 4 4
  (.p 5 7 (.b 11 0 (.p 9 9 (.p 10 12 (.b 3 0 (.p 2 2 (.l 13)) (.l 23)))) (.b 3 0 (.p 2 2 (.b 8 1 (.p
  8 9 (.p 15 12 (.l 12))) (.b 8 2 (.p 8 9 (.p 15 12 (.l 12))) (.l 12)))) (.b 8 1 (.p 8 9 (.p 15 12
  (.l 22))) (.b 8 2 (.p 8 9 (.p 15 12 (.l 22))) (.l 22))))))) (.b 11 0 (.p 9 9 (.p 10 12 (.b 3 0 (.p
  2 2 (.l 20)) (.b 4 0 (.p 4 5 (.p 14 8 (.l 27))) (.b 4 1 (.p 4 5 (.p 14 8 (.l 27))) (.l 27))))))
  (.b 3 0 (.p 2 2 (.b 8 1 (.p 6 7 (.p 8 9 (.p 14 4 (.p 15 12 (.l 0))))) (.b 8 2 (.p 6 7 (.p 8 9 (.p
  14 4 (.p 15 12 (.l 0))))) (.l 0)))) (.b 4 0 (.p 4 5 (.p 14 8 (.l 1))) (.b 4 1 (.p 4 5 (.p 14 8 (.b
  8 2 (.p 6 7 (.p 8 9 (.p 15 12 (.l 1)))) (.l 1)))) (.b 8 1 (.p 6 7 (.p 8 9 (.p 15 12 (.l 1)))) (.b
  8 2 (.p 6 7 (.p 8 9 (.p 15 12 (.l 1)))) (.l 1)))))))))) (.b 2 0 (.p 0 0 (.p 2 3 (.b 8 0 (.p 6 7
  (.p 13 4 (.b 13 0 (.b 12 0 (.p 11 11 (.p 15 10 (.l 24))) (.b 9 0 (.p 8 10 (.l 25)) (.l 23))) (.l
  26)))) (.b 5 0 (.p 4 4 (.p 5 7 (.b 11 0 (.b 12 0 (.p 10 10 (.p 11 13 (.l 26))) (.b 9 0 (.p 9 10
  (.l 25)) (.l 23))) (.l 22)))) (.b 11 0 (.b 4 0 (.p 4 5 (.p 13 8 (.b 13 0 (.p 11 12 (.l 28)) (.l
  29)))) (.b 7 0 (.p 5 5 (.p 6 8 (.b 13 0 (.p 11 12 (.l 28)) (.l 29)))) (.b 13 0 (.p 11 12 (.b 8 1
  (.p 6 7 (.p 13 4 (.l 25))) (.l 25))) (.b 8 1 (.p 6 7 (.p 13 4 (.l 26))) (.l 26))))) (.l 1))))))
  (.b 5 0 (.p 4 4 (.p 5 7 (.b 13 0 (.p 1 0 (.b 12 0 (.p 11 11 (.l 14)) (.b 9 0 (.b 10 1 (.p 8 8 (.p
  9 11 (.l 12))) (.b 10 2 (.p 8 8 (.p 9 11 (.l 12))) (.l 15))) (.l 13)))) (.l 5)))) (.b 7 0 (.p 5 5
  (.p 6 8 (.b 13 0 (.p 1 0 (.b 11 0 (.p 11 12 (.l 21)) (.l 0))) (.l 7)))) (.b 13 0 (.p 1 0 (.b 8 0
  (.p 6 7 (.b 4 0 (.p 4 5 (.p 13 2 (.p 14 10 (.b 11 0 (.p 11 12 (.l 19)) (.l 18))))) (.b 12 0 (.p 11
  11 (.p 15 10 (.l 18))) (.b 9 0 (.p 8 10 (.l 19)) (.b 4 1 (.p 4 5 (.p 13 2 (.p 14 10 (.b 2 2 (.p 2
  3 (.l 23)) (.l 13))))) (.b 4 2 (.b 2 1 (.p 2 3 (.l 23)) (.l 13)) (.l 13))))))) (.b 11 0 (.p 11 12
  (.b 5 1 (.p 4 4 (.p 5 7 (.l 15))) (.b 5 2 (.p 4 4 (.b 7 1 (.p 6 8 (.l 15)) (.l 19))) (.l 19))))
  (.b 8 1 (.p 6 7 (.b 4 0 (.p 4 5 (.p 13 2 (.p 14 10 (.b 2 2 (.p 2 3 (.l 1)) (.l 0))))) (.b 4 1 (.p
  4 5 (.b 2 1 (.p 2 3 (.l 1)) (.l 0))) (.l 0)))) (.b 8 2 (.b 4 0 (.p 4 5 (.b 2 1 (.p 2 3 (.l 1)) (.l
  0))) (.l 0)) (.l 0)))))) (.b 5 1 (.p 4 4 (.p 5 7 (.b 7 2 (.p 6 8 (.l 5)) (.l 6)))) (.b 5 2 (.p 4 4
  (.b 7 1 (.p 6 8 (.l 5)) (.l 6))) (.l 6)))))))) (.b 0 0 (.p 0 2 (.p 1 13 (.b 8 0 (.b 10 0 (.p 8 9
  (.p 12 12 (.b 3 0 (.b 4 0 (.p 3 5 (.p 14 6 (.l 48))) (.b 7 0 (.p 6 6 (.l 44)) (.l 46))) (.l 40))))
  (.b 4 0 (.b 5 0 (.p 3 3 (.p 4 6 (.b 7 0 (.p 7 9 (.l 39)) (.l 36)))) (.b 7 0 (.p 6 6 (.p 7 9 (.l
  47))) (.b 6 1 (.p 4 5 (.p 6 7 (.p 14 10 (.l 6)))) (.l 6)))) (.b 7 0 (.p 6 6 (.p 7 9 (.l 43))) (.b
  6 1 (.p 6 7 (.b 10 1 (.p 8 9 (.p 12 12 (.l 46))) (.l 5))) (.l 5))))) (.b 5 0 (.b 10 0 (.b 12 0 (.p
  10 11 (.p 12 8 (.b 3 0 (.p 3 4 (.l 42)) (.l 38)))) (.b 9 0 (.p 8 8 (.p 9 11 (.b 3 0 (.p 3 4 (.l
  42)) (.l 38)))) (.b 3 0 (.p 3 4 (.b 8 1 (.p 8 9 (.p 12 12 (.l 44))) (.l 44))) (.b 8 1 (.p 8 9 (.p
  12 12 (.l 40))) (.l 40))))) (.b 4 0 (.p 3 3 (.p 4 6 (.b 7 0 (.b 11 0 (.b 12 0 (.p 10 10 (.l 37))
  (.b 9 0 (.p 7 8 (.p 9 10 (.l 37))) (.l 40))) (.l 38)) (.l 36)))) (.b 7 0 (.p 5 6 (.b 11 0 (.b 12 0
  (.p 10 10 (.l 41)) (.b 9 0 (.p 7 8 (.p 9 10 (.l 41))) (.l 44))) (.l 42))) (.l 5)))) (.b 11 0 (.b
  10 0 (.p 9 9 (.p 10 12 (.l 49))) (.b 4 0 (.b 7 0 (.b 8 1 (.p 6 6 (.p 7 9 (.b 10 1 (.p 10 12 (.l
  7)) (.b 10 2 (.p 10 12 (.l 7)) (.l 7))))) (.b 8 2 (.p 7 9 (.b 10 1 (.p 9 9 (.p 10 12 (.l 7))) (.l
  7))) (.l 7))) (.b 6 1 (.p 4 5 (.l 6)) (.l 6))) (.b 7 0 (.b 8 1 (.p 6 6 (.p 7 9 (.b 10 1 (.p 10 12
  (.l 7)) (.l 43)))) (.b 8 2 (.p 7 9 (.b 10 1 (.p 9 9 (.p 10 12 (.l 7))) (.l 7))) (.l 7))) (.l 5))))
  (.l 8)))))) (.b 9 0 (.b 10 0 (.p 8 8 (.p 9 11 (.b 3 0 (.p 2 2 (.b 5 0 (.p 3 4 (.l 9)) (.l 0))) (.l
  2)))) (.b 2 0 (.p 0 0 (.p 2 3 (.b 8 0 (.p 7 7 (.p 8 10 (.b 13 0 (.b 11 0 (.p 11 12 (.l 31)) (.l
  30)) (.l 32)))) (.b 5 0 (.b 4 0 (.p 4 6 (.b 11 0 (.p 9 10 (.b 12 0 (.p 11 13 (.l 34)) (.l 33)))
  (.l 2))) (.b 7 0 (.p 5 6 (.p 7 8 (.b 11 0 (.p 9 10 (.b 12 0 (.p 11 13 (.l 34)) (.l 33))) (.l 2))))
  (.b 13 0 (.b 11 0 (.p 9 10 (.p 11 12 (.l 25))) (.b 8 1 (.p 7 7 (.p 8 10 (.b 6 1 (.p 4 4 (.l 2))
  (.l 2)))) (.l 2))) (.l 26)))) (.b 11 0 (.p 9 10 (.b 12 0 (.p 11 13 (.l 29)) (.l 28))) (.l 1))))))
  (.b 5 0 (.b 4 0 (.p 3 3 (.p 4 6 (.b 7 0 (.p 7 8 (.b 11 0 (.p 9 10 (.b 13 0 (.p 1 0 (.p 11 12 (.l
  33))) (.l 37))) (.l 2))) (.b 13 0 (.p 1 0 (.b 8 0 (.p 7 7 (.p 8 10 (.b 12 0 (.p 11 11 (.l 30)) (.l
  31)))) (.b 11 0 (.p 9 10 (.p 11 12 (.l 31))) (.l 2)))) (.l 36))))) (.b 7 0 (.p 5 6 (.p 7 8 (.b 13
  0 (.p 1 0 (.b 11 0 (.p 9 10 (.p 11 12 (.l 50))) (.l 9))) (.l 41)))) (.b 13 0 (.p 1 0 (.b 8 0 (.p 7
  7 (.p 8 10 (.b 12 0 (.p 11 11 (.b 6 1 (.p 4 4 (.l 14)) (.l 14))) (.b 6 1 (.p 4 4 (.l 15)) (.l
  15))))) (.b 11 0 (.p 9 10 (.p 11 12 (.l 15))) (.b 3 0 (.p 2 2 (.p 3 4 (.b 8 1 (.p 7 7 (.p 8 10 (.l
  9))) (.l 9)))) (.b 8 1 (.p 7 7 (.p 8 10 (.l 2))) (.l 2)))))) (.b 8 0 (.p 7 7 (.p 8 10 (.b 6 1 (.p
  4 4 (.l 5)) (.l 5)))) (.l 5))))) (.b 7 0 (.p 7 8 (.b 13 0 (.p 1 0 (.b 11 0 (.p 9 10 (.p 11 12 (.l
  21))) (.l 0))) (.l 7))) (.b 13 0 (.p 1 0 (.b 8 0 (.p 7 7 (.p 8 10 (.b 12 0 (.p 11 11 (.l 18)) (.l
  19)))) (.b 11 0 (.p 9 10 (.p 11 12 (.b 6 1 (.b 5 1 (.p 4 4 (.l 15)) (.l 19)) (.l 19)))) (.b 8 1
  (.p 7 7 (.p 8 10 (.b 6 1 (.b 4 0 (.p 4 5 (.b 2 1 (.p 2 3 (.l 1)) (.l 0))) (.l 0)) (.l 0)))) (.l
  0))))) (.b 6 1 (.b 5 1 (.p 4 4 (.b 7 1 (.p 6 8 (.p 7 8 (.l 5))) (.l 6))) (.l 6)) (.l 6))))))) (.b
  11 0 (.b 12 0 (.p 10 10 (.p 11 13 (.b 3 0 (.p 2 2 (.b 4 0 (.p 3 5 (.l 47)) (.b 7 0 (.b 8 0 (.p 6 6
  (.p 7 9 (.l 43))) (.b 5 0 (.p 3 4 (.p 5 6 (.l 41))) (.l 7))) (.l 5)))) (.l 35)))) (.b 3 0 (.p 2 2
  (.b 10 0 (.p 9 9 (.p 10 12 (.b 4 0 (.p 3 5 (.l 17)) (.b 7 0 (.b 6 1 (.p 5 5 (.p 6 8 (.l 11))) (.b
  6 2 (.p 5 5 (.p 6 8 (.l 11))) (.l 11))) (.l 13))))) (.b 4 0 (.p 3 5 (.b 7 0 (.b 8 0 (.p 6 6 (.p 7
  9 (.b 10 1 (.p 10 12 (.l 17)) (.l 17)))) (.l 17)) (.b 13 0 (.p 1 0 (.p 11 12 (.l 17))) (.l 6))))
  (.b 7 0 (.b 6 1 (.p 5 5 (.p 6 8 (.l 11))) (.b 6 2 (.p 5 5 (.p 6 8 (.l 11))) (.b 8 0 (.p 7 9 (.b 10
  1 (.p 10 12 (.l 11)) (.l 11))) (.l 11)))) (.b 13 0 (.p 1 0 (.p 11 12 (.b 8 0 (.b 6 1 (.p 6 7 (.b 7
  2 (.b 9 1 (.p 8 10 (.l 15)) (.l 13)) (.l 13))) (.l 15)) (.l 15)))) (.b 8 0 (.b 6 1 (.p 6 7 (.b 10
  1 (.p 8 9 (.p 10 12 (.l 13))) (.l 5))) (.l 5)) (.l 5))))))) (.b 8 0 (.b 10 0 (.p 8 9 (.p 10 12 (.l
  4))) (.b 10 1 (.p 8 9 (.p 10 12 (.l 4))) (.l 4))) (.b 8 1 (.b 10 0 (.p 8 9 (.p 9 9 (.p 10 12 (.l
  4)))) (.l 4)) (.l 4))))) (.b 3 0 (.p 2 2 (.b 8 0 (.b 10 0 (.p 8 9 (.b 4 0 (.p 3 5 (.p 14 6 (.l
  16))) (.b 6 1 (.p 6 7 (.p 14 4 (.p 15 12 (.b 12 2 (.b 0 1 (.p 1 13 (.l 46)) (.l 13)) (.l 13)))))
  (.b 6 2 (.p 6 7 (.p 15 12 (.b 4 1 (.p 3 5 (.l 16)) (.l 10)))) (.l 10))))) (.b 4 0 (.p 3 5 (.b 10 1
  (.p 8 9 (.p 14 6 (.l 16))) (.l 16))) (.b 7 0 (.p 6 6 (.p 7 9 (.l 10))) (.b 13 0 (.p 1 0 (.b 12 0
  (.p 11 11 (.b 6 1 (.p 6 7 (.p 15 10 (.l 14))) (.l 14))) (.b 7 1 (.p 6 6 (.p 7 9 (.b 6 2 (.b 4 1
  (.p 3 5 (.l 10)) (.l 10)) (.l 10)))) (.b 7 2 (.b 9 1 (.p 8 10 (.l 14)) (.l 13)) (.l 13))))) (.b 6
  1 (.p 6 7 (.b 10 1 (.p 8 9 (.p 15 12 (.b 4 1 (.p 3 5 (.l 6)) (.l 5)))) (.l 5))) (.l 5)))))) (.b 5
  0 (.p 3 4 (.b 10 0 (.b 9 1 (.p 8 8 (.p 9 11 (.b 11 2 (.p 10 12 (.l 11)) (.l 10)))) (.b 9 2 (.b 11
  1 (.p 10 12 (.l 11)) (.l 10)) (.l 10))) (.b 10 1 (.b 9 1 (.b 11 1 (.p 10 12 (.l 11)) (.l 10)) (.l
  10)) (.l 10)))) (.b 8 1 (.b 10 0 (.p 8 9 (.b 12 0 (.p 10 11 (.p 12 0 (.p 15 6 (.b 0 2 (.p 1 13 (.l
  8)) (.l 0))))) (.b 12 1 (.p 10 11 (.b 0 1 (.p 1 13 (.l 8)) (.l 0))) (.l 0)))) (.b 10 1 (.b 12 0
  (.p 10 11 (.b 0 1 (.p 1 13 (.l 8)) (.l 0))) (.l 0)) (.l 0))) (.b 8 2 (.b 10 0 (.b 12 0 (.p 10 11
  (.b 0 1 (.p 1 13 (.l 8)) (.l 0))) (.l 0)) (.l 0)) (.l 0)))))) (.b 10 0 (.b 9 1 (.p 8 8 (.p 9 11
  (.b 11 2 (.p 10 12 (.l 4)) (.l 3)))) (.b 9 2 (.p 8 8 (.b 11 1 (.p 10 12 (.l 4)) (.l 3))) (.l 3)))
  (.b 10 1 (.b 9 1 (.p 8 8 (.b 11 1 (.p 10 12 (.l 4)) (.l 3))) (.l 3)) (.l 3))))))))

theorem con1_tree2_ok :
    PeelTree.check con1Edges con1Covers 2 Vec14.zero
      (Vec14.ofFn (fun i => if i = 1 then 0 else 2)) con1Tree2 = true := by
  decide

theorem con1_tree3_ok :
    PeelTree.check con1Edges con1Covers 3 Vec14.zero
      (Vec14.ofFn (fun i => if i = 1 then 0 else 3)) con1Tree3 = true := by
  decide

/-! ## Certificates for `del1` (vDel = 1) -/

def del1Edges : List (List ℕ) :=
  [[0, 12, 13], [2, 3, 4], [3, 4, 5], [4, 5, 6], [5, 6, 7], [6, 7, 8], [7, 8, 9], [8, 9, 10], [9, 10, 11], [10, 11, 12], [11, 12, 13], [0, 2, 4, 6], [0, 2, 4, 12], [0, 2, 10, 12], [0, 8, 10, 12], [2, 4, 6, 8], [4, 6, 8, 10], [6, 8, 10, 12]]

def del1Covers : List (List ℕ) :=
  [[3, 6, 9, 12], [4, 6, 9, 12], [4, 7, 9, 12], [4, 7, 10, 12], [4, 7, 10, 13], [0, 2, 5, 8, 11], [0, 3, 5, 8, 11], [0, 3, 6, 8, 11], [0, 3, 6, 9, 11], [0, 4, 5, 8, 11], [0, 4, 6, 8, 11], [0, 4, 6, 9, 11], [0, 4, 7, 8, 11], [0, 4, 7, 10, 11], [2, 5, 6, 9, 12], [2, 5, 7, 10, 12], [2, 5, 7, 10, 13], [2, 5, 8, 9, 12], [2, 5, 8, 10, 12], [2, 5, 8, 10, 13], [2, 5, 8, 11, 12], [2, 5, 8, 11, 13], [3, 6, 7, 10, 12], [3, 6, 8, 10, 12], [3, 6, 8, 11, 12], [4, 5, 8, 9, 12], [4, 5, 8, 10, 12], [4, 5, 8, 10, 13], [4, 5, 8, 11, 12], [4, 6, 8, 10, 12], [4, 6, 8, 10, 13], [4, 6, 8, 11, 12], [4, 6, 9, 10, 13], [4, 7, 8, 11, 12], [0, 2, 5, 6, 9, 11], [0, 2, 5, 7, 10, 11], [0, 3, 5, 8, 9, 12], [0, 3, 5, 8, 10, 12], [0, 3, 5, 8, 10, 13], [0, 3, 6, 7, 10, 11], [0, 3, 6, 7, 10, 13], [0, 3, 6, 8, 10, 13], [0, 3, 6, 9, 10, 13], [2, 3, 6, 7, 10, 13], [2, 3, 6, 8, 10, 13], [2, 3, 6, 8, 11, 13], [2, 3, 6, 9, 10, 13], [2, 4, 6, 8, 11, 13], [2, 4, 7, 8, 11, 13], [2, 5, 6, 9, 10, 13]]

def del1Tree2 : PeelTree :=
  (.b 6 0 (.b 4 0 (.p 3 5 (.b 8 0 (.p 5 7 (.p 15 2 (.p 16 10 (.b 13 0 (.b 12 0 (.p 0 0 (.p 10 11 (.l
  35))) (.l 15)) (.l 16))))) (.b 0 0 (.p 11 2 (.b 10 0 (.p 16 8 (.b 11 0 (.p 8 9 (.p 9 12 (.l 17)))
  (.b 13 0 (.p 0 12 (.l 20)) (.b 12 0 (.p 0 13 (.p 9 11 (.l 21))) (.l 21))))) (.b 7 0 (.p 5 8 (.b 13
  0 (.p 0 12 (.l 18)) (.l 19))) (.b 13 0 (.p 0 12 (.l 15)) (.l 16))))) (.b 11 0 (.b 10 0 (.p 8 9 (.p
  9 12 (.p 16 8 (.b 2 0 (.p 1 3 (.p 11 0 (.l 36))) (.l 17))))) (.b 2 0 (.p 1 3 (.p 11 0 (.p 15 8 (.b
  13 0 (.p 10 12 (.l 37)) (.l 38))))) (.b 7 0 (.p 5 8 (.b 13 0 (.p 10 12 (.l 18)) (.l 19))) (.b 13 0
  (.p 10 12 (.l 15)) (.l 16))))) (.b 3 0 (.p 1 2 (.b 8 1 (.p 5 7 (.p 16 10 (.l 5))) (.l 5))) (.b 8 1
  (.p 5 7 (.p 15 2 (.p 16 10 (.l 6)))) (.l 6))))))) (.b 10 0 (.b 12 0 (.p 9 11 (.p 17 8 (.b 2 0 (.p
  13 0 (.b 7 0 (.p 4 5 (.l 9)) (.l 12))) (.b 5 0 (.p 3 4 (.p 4 7 (.b 0 0 (.p 0 13 (.p 13 2 (.l 48)))
  (.l 12)))) (.b 13 0 (.p 0 0 (.l 5)) (.l 21)))))) (.b 7 0 (.p 4 5 (.p 5 8 (.b 0 0 (.b 9 0 (.p 8 11
  (.b 4 1 (.p 11 2 (.l 28)) (.l 28))) (.b 4 1 (.p 11 2 (.l 25)) (.l 25))) (.b 11 0 (.p 8 9 (.p 9 12
  (.l 25))) (.b 3 0 (.b 4 1 (.p 1 2 (.l 5)) (.l 9)) (.l 6)))))) (.b 9 0 (.p 7 8 (.p 8 11 (.b 4 1 (.p
  3 5 (.b 12 1 (.b 0 0 (.p 0 13 (.p 11 2 (.l 21))) (.l 33)) (.l 33))) (.l 33)))) (.b 8 0 (.p 5 7 (.p
  7 9 (.p 16 4 (.p 17 12 (.l 2))))) (.b 4 1 (.p 3 5 (.b 12 1 (.p 9 11 (.b 0 0 (.p 0 13 (.p 11 2 (.l
  2))) (.l 2))) (.l 2))) (.l 2)))))) (.b 7 0 (.p 4 5 (.p 5 8 (.b 13 0 (.b 0 0 (.p 0 12 (.l 26)) (.b
  11 0 (.p 10 12 (.l 26)) (.b 3 0 (.b 4 1 (.p 1 2 (.l 5)) (.l 9)) (.l 6)))) (.l 27)))) (.b 13 0 (.b
  12 0 (.p 0 0 (.p 10 11 (.b 4 1 (.p 3 5 (.b 8 0 (.p 5 7 (.p 15 2 (.p 17 10 (.l 13)))) (.l 13))) (.l
  13)))) (.b 9 0 (.b 10 1 (.p 7 8 (.p 8 11 (.b 4 1 (.p 3 5 (.b 12 1 (.p 0 0 (.l 3)) (.l 3))) (.b 12
  1 (.p 0 0 (.l 3)) (.l 3))))) (.b 4 1 (.p 3 5 (.b 12 1 (.p 0 0 (.p 10 11 (.l 3))) (.l 3))) (.l 3)))
  (.b 8 0 (.p 5 7 (.b 4 1 (.p 3 5 (.p 15 2 (.l 2))) (.l 2))) (.b 4 1 (.p 3 5 (.b 12 1 (.p 0 0 (.p 10
  11 (.l 2))) (.l 2))) (.l 2))))) (.b 4 1 (.p 3 5 (.b 8 0 (.p 5 7 (.p 15 2 (.b 10 1 (.p 7 9 (.p 17
  12 (.l 2))) (.l 4)))) (.l 4))) (.l 4)))))) (.b 12 0 (.b 4 0 (.b 0 0 (.p 0 13 (.p 12 2 (.b 8 0 (.p
  14 10 (.b 5 0 (.p 2 3 (.p 3 6 (.b 7 0 (.p 6 9 (.l 46)) (.l 43)))) (.b 7 0 (.p 5 6 (.p 6 9 (.l
  49))) (.l 16)))) (.b 5 0 (.p 2 3 (.p 3 6 (.b 11 0 (.p 9 10 (.l 44)) (.l 45)))) (.b 11 0 (.p 9 10
  (.l 19)) (.l 21)))))) (.b 9 0 (.b 8 0 (.p 6 7 (.p 7 10 (.b 2 0 (.p 1 3 (.p 12 0 (.p 15 6 (.b 13 0
  (.p 10 11 (.l 39)) (.l 40))))) (.b 5 0 (.p 2 3 (.p 3 6 (.b 13 0 (.p 0 0 (.p 10 11 (.l 39))) (.l
  43)))) (.b 13 0 (.p 0 0 (.p 10 11 (.l 35))) (.l 16)))))) (.b 5 0 (.p 2 3 (.p 3 6 (.b 11 0 (.p 8 10
  (.p 10 13 (.l 41))) (.b 8 1 (.p 6 7 (.p 7 10 (.l 7))) (.l 7))))) (.b 11 0 (.p 8 10 (.p 10 13 (.b 2
  0 (.p 1 3 (.p 12 0 (.l 38))) (.l 19)))) (.b 3 0 (.p 1 2 (.p 2 5 (.b 8 1 (.p 6 7 (.p 7 10 (.l 5)))
  (.l 5)))) (.b 5 1 (.b 3 1 (.p 1 2 (.b 0 1 (.p 0 13 (.b 11 1 (.p 8 10 (.b 2 1 (.b 6 1 (.b 8 1 (.p 6
  7 (.l 7)) (.l 7)) (.l 7)) (.l 5))) (.l 21))) (.l 5))) (.b 8 1 (.p 6 7 (.p 7 10 (.l 6))) (.l 6)))
  (.b 8 1 (.p 6 7 (.p 7 10 (.l 6))) (.l 6))))))) (.b 11 0 (.p 9 10 (.p 10 13 (.b 3 0 (.p 1 2 (.p 2 5
  (.l 49))) (.b 6 1 (.p 3 5 (.b 0 1 (.p 12 2 (.l 42)) (.l 42))) (.l 42))))) (.b 3 0 (.p 1 2 (.p 2 5
  (.b 10 0 (.p 9 11 (.l 34)) (.l 34)))) (.b 10 0 (.p 9 11 (.b 6 1 (.p 3 5 (.p 16 8 (.b 0 1 (.p 0 13
  (.p 12 2 (.l 8))) (.l 8)))) (.l 8))) (.b 6 1 (.p 3 5 (.b 0 1 (.p 0 13 (.p 12 2 (.l 8))) (.l 8)))
  (.l 8))))))) (.b 10 0 (.p 9 11 (.b 0 0 (.p 0 13 (.p 13 2 (.p 14 8 (.b 5 0 (.b 3 0 (.p 2 4 (.l 47))
  (.l 45)) (.l 21))))) (.b 9 0 (.p 7 8 (.b 3 0 (.b 4 1 (.p 1 2 (.p 2 5 (.l 10))) (.l 10)) (.l 7)))
  (.b 3 0 (.b 4 1 (.p 1 2 (.p 2 5 (.b 6 1 (.p 17 8 (.l 11)) (.l 11)))) (.l 11)) (.l 8))))) (.b 7 0
  (.b 0 0 (.p 0 13 (.b 8 0 (.p 5 6 (.p 6 9 (.p 14 10 (.l 32)))) (.b 2 0 (.p 12 4 (.p 13 10 (.b 6 1
  (.p 4 5 (.l 27)) (.l 30)))) (.b 5 0 (.p 4 6 (.b 8 1 (.p 6 9 (.b 10 1 (.p 9 11 (.l 32)) (.l 30)))
  (.l 30))) (.b 11 0 (.p 9 10 (.l 19)) (.l 21)))))) (.b 9 0 (.p 6 8 (.b 11 0 (.p 8 10 (.p 10 13 (.b
  4 1 (.b 6 1 (.p 4 5 (.l 30)) (.l 30)) (.l 30)))) (.b 3 0 (.b 13 0 (.p 0 0 (.p 10 11 (.b 4 1 (.p 1
  2 (.p 2 5 (.l 5))) (.l 10)))) (.b 4 1 (.p 1 2 (.p 2 5 (.l 5))) (.l 10))) (.l 7)))) (.b 11 0 (.p 9
  10 (.p 10 13 (.b 3 0 (.b 4 1 (.p 1 2 (.p 2 5 (.l 32))) (.l 32)) (.l 42)))) (.b 3 0 (.b 4 1 (.p 1 2
  (.p 2 5 (.l 11))) (.l 11)) (.l 8))))) (.b 13 0 (.p 0 0 (.p 10 11 (.l 13))) (.l 4))))) (.b 9 0 (.b
  4 0 (.b 10 0 (.p 7 8 (.p 8 11 (.b 3 0 (.p 1 2 (.p 2 5 (.l 20))) (.l 24)))) (.b 2 0 (.p 1 3 (.b 8 0
  (.p 6 7 (.p 7 10 (.p 15 6 (.l 22)))) (.b 0 0 (.p 11 6 (.p 12 12 (.b 8 1 (.p 6 7 (.l 22)) (.l
  23)))) (.b 5 0 (.p 3 6 (.b 11 0 (.p 8 10 (.l 23)) (.l 7))) (.b 11 0 (.p 8 10 (.b 6 1 (.b 8 1 (.p 6
  7 (.l 22)) (.l 23)) (.l 23))) (.l 6)))))) (.b 5 0 (.p 2 3 (.p 3 6 (.b 7 0 (.p 6 8 (.b 10 1 (.p 8
  11 (.l 23)) (.l 23))) (.b 13 0 (.b 10 1 (.p 7 8 (.p 8 11 (.l 22))) (.l 22)) (.l 43))))) (.b 7 0
  (.p 6 8 (.b 13 0 (.b 3 0 (.p 1 2 (.p 2 5 (.b 10 1 (.p 8 11 (.l 18)) (.l 18)))) (.b 10 1 (.p 8 11
  (.l 23)) (.l 23))) (.l 19))) (.b 13 0 (.b 10 1 (.p 7 8 (.p 8 11 (.b 3 0 (.p 1 2 (.p 2 5 (.l 15)))
  (.l 22)))) (.b 12 1 (.p 0 0 (.p 10 11 (.l 15))) (.l 15))) (.l 16)))))) (.b 10 0 (.p 7 8 (.p 8 11
  (.b 3 0 (.b 2 0 (.p 1 4 (.l 31)) (.b 4 1 (.p 2 5 (.l 31)) (.l 31))) (.l 24)))) (.b 7 0 (.p 6 8 (.b
  3 0 (.b 13 0 (.b 4 1 (.p 1 2 (.p 2 5 (.b 10 1 (.p 8 11 (.l 29)) (.l 18)))) (.b 10 1 (.p 8 11 (.b
  12 1 (.p 0 0 (.l 10)) (.l 29))) (.l 29))) (.b 4 1 (.p 1 2 (.p 2 5 (.l 19))) (.l 30))) (.b 10 1 (.p
  8 11 (.b 12 1 (.b 0 0 (.p 0 13 (.l 24)) (.l 7)) (.l 23))) (.l 23)))) (.b 13 0 (.b 10 1 (.p 7 8 (.p
  8 11 (.b 4 1 (.b 12 1 (.p 0 0 (.l 3)) (.l 3)) (.b 12 1 (.p 0 0 (.l 3)) (.l 3))))) (.b 4 1 (.b 12 1
  (.p 0 0 (.p 10 11 (.l 3))) (.l 3)) (.l 3))) (.l 4))))) (.b 3 0 (.b 4 0 (.p 1 2 (.p 2 5 (.b 6 1 (.b
  8 0 (.p 5 7 (.p 16 10 (.l 14))) (.l 14)) (.l 14)))) (.b 7 0 (.b 4 1 (.p 1 2 (.p 2 5 (.b 6 1 (.p 5
  8 (.l 1)) (.l 1)))) (.b 6 1 (.p 4 5 (.p 5 8 (.l 1))) (.l 1))) (.b 8 0 (.b 7 1 (.b 9 1 (.p 7 10 (.b
  13 0 (.b 4 1 (.p 1 2 (.p 2 5 (.l 1))) (.l 1)) (.l 4))) (.b 4 1 (.p 1 2 (.p 2 5 (.l 2))) (.l 2)))
  (.b 4 1 (.p 1 2 (.p 2 5 (.l 2))) (.l 2))) (.b 4 1 (.p 1 2 (.p 2 5 (.l 1))) (.l 1))))) (.b 6 1 (.b
  8 0 (.p 5 7 (.b 10 0 (.p 7 9 (.p 16 4 (.b 12 1 (.p 9 11 (.p 14 0 (.l 2))) (.l 0)))) (.l 0))) (.l
  0)) (.l 0))))))

def del1Tree3 : PeelTree :=
  (.b 6 0 (.b 4 0 (.p 3 5 (.b 8 0 (.p 5 7 (.p 15 2 (.p 16 10 (.b 13 0 (.b 12 0 (.p 0 0 (.p 10 11 (.l
  35))) (.l 15)) (.l 16))))) (.b 0 0 (.p 11 2 (.b 10 0 (.p 16 8 (.b 11 0 (.p 8 9 (.p 9 12 (.l 17)))
  (.b 13 0 (.p 0 12 (.l 20)) (.b 12 0 (.p 0 13 (.p 9 11 (.l 21))) (.b 12 1 (.p 0 13 (.p 9 11 (.l
  21))) (.l 21)))))) (.b 7 0 (.p 5 8 (.b 13 0 (.p 0 12 (.l 18)) (.l 19))) (.b 13 0 (.p 0 12 (.l 15))
  (.l 16))))) (.b 11 0 (.b 10 0 (.p 8 9 (.p 9 12 (.p 16 8 (.b 2 0 (.p 1 3 (.p 11 0 (.l 36))) (.l
  17))))) (.b 2 0 (.p 1 3 (.p 11 0 (.p 15 8 (.b 13 0 (.p 10 12 (.l 37)) (.l 38))))) (.b 7 0 (.p 5 8
  (.b 13 0 (.p 10 12 (.l 18)) (.b 10 1 (.p 8 9 (.p 9 12 (.l 17))) (.l 19)))) (.b 13 0 (.p 10 12 (.l
  15)) (.b 10 1 (.p 8 9 (.p 9 12 (.p 16 8 (.l 16)))) (.l 16)))))) (.b 3 0 (.p 1 2 (.b 8 1 (.p 5 7
  (.p 16 10 (.l 5))) (.b 8 2 (.p 5 7 (.p 16 10 (.l 5))) (.l 5)))) (.b 8 1 (.p 5 7 (.p 15 2 (.p 16 10
  (.l 6)))) (.b 8 2 (.p 5 7 (.p 15 2 (.p 16 10 (.l 6)))) (.l 6)))))))) (.b 10 0 (.b 12 0 (.p 9 11
  (.p 17 8 (.b 2 0 (.p 13 0 (.b 7 0 (.p 4 5 (.l 9)) (.l 12))) (.b 5 0 (.p 3 4 (.p 4 7 (.b 0 0 (.p 0
  13 (.p 13 2 (.l 48))) (.l 12)))) (.b 13 0 (.p 0 0 (.l 5)) (.l 21)))))) (.b 7 0 (.p 4 5 (.p 5 8 (.b
  0 0 (.b 9 0 (.p 8 11 (.b 2 0 (.p 11 4 (.p 13 12 (.l 28))) (.b 13 0 (.p 0 12 (.l 20)) (.l 21))))
  (.b 4 1 (.p 11 2 (.l 25)) (.b 4 2 (.p 11 2 (.l 25)) (.l 25)))) (.b 11 0 (.p 8 9 (.p 9 12 (.l 25)))
  (.b 3 0 (.b 4 1 (.p 1 2 (.l 5)) (.b 4 2 (.p 1 2 (.l 9)) (.l 9))) (.l 6)))))) (.b 9 0 (.p 7 8 (.p 8
  11 (.b 4 1 (.p 3 5 (.b 2 0 (.p 1 3 (.p 11 0 (.l 6))) (.b 13 0 (.b 12 1 (.p 0 0 (.l 5)) (.l 33))
  (.l 21)))) (.b 4 2 (.p 3 5 (.b 12 1 (.b 0 0 (.p 0 13 (.p 11 2 (.p 13 2 (.l 21)))) (.l 33)) (.l
  33))) (.l 33))))) (.b 8 0 (.p 5 7 (.p 7 9 (.p 16 4 (.p 17 12 (.l 2))))) (.b 8 1 (.p 5 7 (.p 7 9
  (.p 16 4 (.p 17 12 (.l 2))))) (.b 4 1 (.p 3 5 (.b 12 1 (.p 9 11 (.b 0 0 (.p 0 13 (.p 11 2 (.l 2)))
  (.b 0 1 (.p 0 13 (.p 11 2 (.l 2))) (.l 2)))) (.b 12 2 (.p 9 11 (.b 0 0 (.p 0 13 (.p 11 2 (.l 2)))
  (.l 2))) (.l 2)))) (.b 4 2 (.p 3 5 (.b 12 1 (.p 9 11 (.b 0 0 (.p 0 13 (.p 11 2 (.p 13 2 (.l 2))))
  (.l 2))) (.l 2))) (.l 2)))))))) (.b 7 0 (.p 4 5 (.p 5 8 (.b 13 0 (.b 0 0 (.p 0 12 (.l 26)) (.b 11
  0 (.p 10 12 (.l 26)) (.b 3 0 (.b 4 1 (.p 1 2 (.l 5)) (.b 4 2 (.p 1 2 (.l 9)) (.l 9))) (.l 6))))
  (.l 27)))) (.b 13 0 (.b 12 0 (.p 0 0 (.p 10 11 (.b 4 1 (.p 3 5 (.b 8 0 (.p 5 7 (.p 15 2 (.p 16 10
  (.p 17 10 (.l 13))))) (.b 8 1 (.p 5 7 (.p 15 2 (.p 17 10 (.l 13)))) (.l 13)))) (.b 4 2 (.p 3 5 (.b
  8 0 (.p 5 7 (.p 15 2 (.p 17 10 (.l 13)))) (.l 13))) (.l 13))))) (.b 9 0 (.b 8 0 (.p 5 7 (.p 7 10
  (.b 4 1 (.p 3 5 (.p 15 2 (.l 3))) (.b 4 2 (.p 3 5 (.p 15 2 (.l 3))) (.l 3))))) (.b 0 0 (.p 0 12
  (.b 4 1 (.p 3 5 (.p 11 2 (.b 8 1 (.p 5 7 (.p 7 10 (.l 3))) (.l 3)))) (.l 3))) (.b 10 1 (.p 7 8 (.p
  8 11 (.b 4 1 (.p 3 5 (.b 12 1 (.p 0 0 (.l 3)) (.l 3))) (.b 12 1 (.p 0 0 (.l 3)) (.l 3))))) (.b 10
  2 (.p 8 11 (.b 4 1 (.p 3 5 (.b 12 1 (.p 0 0 (.p 10 11 (.l 3))) (.l 3))) (.l 3))) (.b 4 1 (.p 3 5
  (.b 12 1 (.p 0 0 (.p 10 11 (.l 3))) (.l 3))) (.l 3)))))) (.b 8 0 (.p 5 7 (.b 4 1 (.p 3 5 (.p 15 2
  (.p 16 10 (.l 2)))) (.b 4 2 (.p 3 5 (.p 15 2 (.l 2))) (.l 2)))) (.b 8 1 (.p 5 7 (.b 4 1 (.p 3 5
  (.p 15 2 (.b 12 1 (.p 0 0 (.p 10 11 (.l 2))) (.l 2)))) (.b 4 2 (.p 3 5 (.b 12 1 (.p 0 0 (.p 10 11
  (.l 2))) (.l 2))) (.l 2)))) (.b 4 1 (.p 3 5 (.b 12 1 (.p 0 0 (.p 10 11 (.l 2))) (.b 12 2 (.p 0 0
  (.p 10 11 (.l 2))) (.l 2)))) (.b 4 2 (.p 3 5 (.b 12 1 (.p 0 0 (.p 10 11 (.l 2))) (.l 2))) (.l
  2))))))) (.b 4 1 (.p 3 5 (.b 8 0 (.p 5 7 (.p 15 2 (.p 16 10 (.l 16)))) (.b 8 1 (.p 5 7 (.p 15 2
  (.b 10 1 (.p 7 9 (.p 17 12 (.b 12 1 (.p 9 11 (.b 0 0 (.p 0 13 (.p 11 2 (.l 2))) (.l 2))) (.l 2))))
  (.l 4)))) (.l 4)))) (.b 4 2 (.p 3 5 (.b 8 0 (.p 5 7 (.p 15 2 (.b 10 1 (.p 7 9 (.p 17 12 (.l 2)))
  (.l 4)))) (.l 4))) (.l 4))))))) (.b 12 0 (.b 4 0 (.b 0 0 (.p 0 13 (.p 12 2 (.b 8 0 (.p 14 10 (.b 5
  0 (.p 2 3 (.p 3 6 (.b 7 0 (.p 6 9 (.l 46)) (.l 43)))) (.b 7 0 (.p 5 6 (.p 6 9 (.l 49))) (.b 6 1
  (.p 3 5 (.p 5 7 (.l 16))) (.l 16))))) (.b 5 0 (.p 2 3 (.p 3 6 (.b 11 0 (.p 9 10 (.l 44)) (.l
  45)))) (.b 11 0 (.p 9 10 (.l 19)) (.l 21)))))) (.b 9 0 (.b 8 0 (.p 6 7 (.p 7 10 (.b 2 0 (.p 1 3
  (.p 12 0 (.p 15 6 (.b 13 0 (.p 10 11 (.l 39)) (.l 40))))) (.b 5 0 (.p 2 3 (.p 3 6 (.b 13 0 (.p 0 0
  (.p 10 11 (.l 39))) (.l 43)))) (.b 13 0 (.p 0 0 (.p 10 11 (.l 35))) (.l 16)))))) (.b 5 0 (.p 2 3
  (.p 3 6 (.b 11 0 (.p 8 10 (.p 10 13 (.l 41))) (.b 8 1 (.p 6 7 (.p 7 10 (.l 7))) (.b 8 2 (.p 6 7
  (.p 7 10 (.l 7))) (.l 7)))))) (.b 11 0 (.p 8 10 (.p 10 13 (.b 2 0 (.p 1 3 (.p 12 0 (.l 38))) (.b 6
  1 (.p 3 5 (.b 8 1 (.p 5 7 (.p 6 7 (.l 16))) (.l 19))) (.l 19))))) (.b 3 0 (.p 1 2 (.p 2 5 (.b 8 1
  (.p 6 7 (.p 7 10 (.l 5))) (.b 8 2 (.p 6 7 (.p 7 10 (.l 5))) (.l 5))))) (.b 5 1 (.p 2 3 (.p 3 6 (.b
  3 2 (.p 1 2 (.b 13 0 (.p 0 0 (.p 10 11 (.l 5))) (.b 11 1 (.p 8 10 (.p 10 13 (.b 6 2 (.b 8 1 (.p 6
  7 (.l 7)) (.l 7)) (.l 7)))) (.b 11 2 (.p 8 10 (.b 13 1 (.p 0 0 (.b 0 2 (.b 2 1 (.b 6 2 (.b 8 1 (.p
  6 7 (.p 7 10 (.l 7))) (.l 7)) (.l 7)) (.l 5)) (.l 5))) (.l 21))) (.l 21))))) (.b 8 1 (.p 6 7 (.p 7
  10 (.l 6))) (.b 8 2 (.p 6 7 (.p 7 10 (.l 6))) (.l 6)))))) (.b 5 2 (.b 3 1 (.p 1 2 (.b 0 1 (.p 0 13
  (.b 11 1 (.p 8 10 (.b 2 2 (.b 8 1 (.p 6 7 (.l 7)) (.l 19)) (.l 5))) (.l 21))) (.b 8 1 (.p 6 7 (.p
  7 10 (.l 5))) (.l 5)))) (.b 8 1 (.p 6 7 (.p 7 10 (.l 6))) (.b 8 2 (.p 6 7 (.p 7 10 (.l 6))) (.l
  6)))) (.b 8 1 (.p 6 7 (.p 7 10 (.l 6))) (.b 8 2 (.p 6 7 (.p 7 10 (.l 6))) (.l 6))))))))) (.b 11 0
  (.p 9 10 (.p 10 13 (.b 3 0 (.p 1 2 (.p 2 5 (.l 49))) (.b 6 1 (.p 3 5 (.b 0 1 (.p 11 2 (.p 12 2 (.l
  42))) (.b 0 2 (.p 12 2 (.l 42)) (.l 42)))) (.b 6 2 (.p 3 5 (.b 0 1 (.p 12 2 (.l 42)) (.l 42))) (.l
  42)))))) (.b 3 0 (.p 1 2 (.p 2 5 (.b 10 0 (.p 9 11 (.l 34)) (.b 10 1 (.p 9 11 (.l 34)) (.l 34)))))
  (.b 10 0 (.p 9 11 (.b 6 1 (.p 3 5 (.p 16 8 (.b 5 2 (.b 3 1 (.p 1 2 (.l 8)) (.b 8 2 (.b 0 1 (.p 0
  13 (.p 11 2 (.p 12 2 (.l 8)))) (.l 6)) (.l 6))) (.b 8 2 (.b 0 1 (.p 0 13 (.p 11 2 (.p 12 2 (.l
  8)))) (.l 6)) (.l 6))))) (.b 6 2 (.p 3 5 (.p 16 8 (.b 0 1 (.p 0 13 (.p 12 2 (.p 14 8 (.l 8)))) (.l
  8)))) (.l 8)))) (.b 10 1 (.p 9 11 (.b 6 1 (.p 3 5 (.p 16 8 (.b 5 2 (.b 3 1 (.p 1 2 (.l 8)) (.b 8 1
  (.p 5 7 (.p 15 2 (.b 0 1 (.p 0 13 (.p 12 2 (.l 8))) (.l 6)))) (.l 6))) (.b 8 1 (.p 5 7 (.p 15 2
  (.b 0 1 (.p 0 13 (.p 12 2 (.l 8))) (.l 6)))) (.l 6))))) (.b 6 2 (.p 3 5 (.b 0 1 (.p 0 13 (.p 12 2
  (.p 14 8 (.l 8)))) (.l 8))) (.l 8)))) (.b 6 1 (.p 3 5 (.b 0 1 (.p 0 13 (.p 11 2 (.p 12 2 (.l 8))))
  (.b 0 2 (.p 0 13 (.p 12 2 (.l 8))) (.l 8)))) (.b 6 2 (.p 3 5 (.b 0 1 (.p 0 13 (.p 12 2 (.l 8)))
  (.l 8))) (.l 8))))))))) (.b 10 0 (.p 9 11 (.b 0 0 (.p 0 13 (.p 13 2 (.p 14 8 (.b 5 0 (.b 3 0 (.p 2
  4 (.l 47)) (.l 45)) (.l 21))))) (.b 9 0 (.p 7 8 (.b 3 0 (.b 2 0 (.p 1 4 (.p 13 0 (.l 10))) (.b 7 0
  (.b 5 0 (.p 2 4 (.p 4 6 (.l 10))) (.b 13 0 (.p 0 0 (.l 5)) (.l 21))) (.b 4 1 (.p 1 2 (.p 2 5 (.l
  10))) (.l 12)))) (.b 4 1 (.b 6 1 (.p 3 5 (.b 5 1 (.p 4 7 (.b 3 1 (.p 1 2 (.l 7)) (.l 6))) (.l 6)))
  (.l 7)) (.l 7)))) (.b 3 0 (.b 8 0 (.p 7 9 (.p 14 0 (.p 17 6 (.l 11)))) (.b 2 0 (.p 1 4 (.p 13 0
  (.l 11))) (.b 5 0 (.p 2 4 (.l 11)) (.b 13 0 (.p 0 0 (.l 5)) (.l 21))))) (.b 4 1 (.b 6 1 (.p 3 5
  (.p 16 8 (.p 17 8 (.b 0 1 (.p 0 13 (.p 12 2 (.p 13 2 (.l 8)))) (.l 8))))) (.l 8)) (.l 8)))))) (.b
  7 0 (.b 0 0 (.p 0 13 (.b 8 0 (.p 5 6 (.p 6 9 (.p 14 10 (.l 32)))) (.b 2 0 (.p 12 4 (.p 13 10 (.b 5
  0 (.p 4 6 (.l 30)) (.l 27)))) (.b 5 0 (.p 4 6 (.b 8 1 (.p 6 9 (.p 14 10 (.l 32))) (.b 8 2 (.p 6 9
  (.b 10 1 (.p 9 11 (.p 13 2 (.l 32))) (.l 30))) (.l 30)))) (.b 11 0 (.p 9 10 (.l 19)) (.l 21))))))
  (.b 9 0 (.p 6 8 (.b 11 0 (.p 8 10 (.p 10 13 (.b 2 0 (.b 3 0 (.p 1 4 (.l 30)) (.b 4 1 (.p 1 3 (.p
  12 0 (.l 41))) (.l 41))) (.b 5 0 (.p 4 6 (.l 30)) (.l 19))))) (.b 3 0 (.b 13 0 (.p 0 0 (.p 10 11
  (.b 2 0 (.p 1 4 (.l 10)) (.b 5 0 (.p 2 4 (.p 4 6 (.l 10))) (.l 5))))) (.b 4 1 (.p 1 2 (.p 2 5 (.l
  5))) (.b 4 2 (.p 1 2 (.p 2 5 (.l 10))) (.l 10)))) (.b 4 1 (.b 6 1 (.p 3 5 (.p 4 5 (.l 6))) (.l 7))
  (.l 7))))) (.b 11 0 (.p 9 10 (.p 10 13 (.b 3 0 (.b 8 0 (.p 5 6 (.p 6 9 (.l 32))) (.b 2 0 (.p 1 4
  (.l 32)) (.b 5 0 (.p 2 4 (.p 4 6 (.l 30))) (.l 19)))) (.b 4 1 (.b 6 1 (.p 3 5 (.p 4 5 (.p 5 8 (.l
  27)))) (.l 42)) (.l 42))))) (.b 3 0 (.b 8 0 (.p 5 6 (.p 6 9 (.b 13 0 (.p 0 0 (.p 10 11 (.l 11)))
  (.l 32)))) (.b 2 0 (.p 1 4 (.b 10 1 (.p 9 11 (.p 13 0 (.l 11))) (.l 11))) (.b 5 0 (.p 2 4 (.p 4 6
  (.b 8 1 (.p 6 9 (.l 11)) (.l 10)))) (.b 4 1 (.p 1 2 (.p 2 5 (.b 8 1 (.p 5 6 (.p 6 9 (.l 11))) (.l
  5)))) (.b 10 1 (.p 9 11 (.l 11)) (.l 5)))))) (.b 10 1 (.p 9 11 (.b 4 1 (.b 6 1 (.p 3 5 (.p 4 5 (.p
  5 8 (.l 6)))) (.l 8)) (.l 8))) (.b 4 1 (.b 6 1 (.p 3 5 (.p 4 5 (.p 5 8 (.l 6)))) (.l 8)) (.l
  8))))))) (.b 13 0 (.p 0 0 (.p 10 11 (.b 4 1 (.b 6 1 (.p 3 5 (.b 8 0 (.p 5 7 (.p 15 2 (.p 17 10 (.l
  13)))) (.l 13))) (.l 13)) (.l 13)))) (.b 4 1 (.b 6 1 (.p 3 5 (.b 8 0 (.p 5 7 (.p 15 2 (.p 17 10
  (.l 4)))) (.l 4))) (.l 4)) (.l 4)))))) (.b 9 0 (.b 4 0 (.b 10 0 (.p 7 8 (.p 8 11 (.b 3 0 (.p 1 2
  (.p 2 5 (.l 20))) (.l 24)))) (.b 2 0 (.p 1 3 (.b 8 0 (.p 6 7 (.p 7 10 (.p 15 6 (.l 22)))) (.b 0 0
  (.p 11 6 (.p 12 12 (.b 7 0 (.p 6 8 (.l 23)) (.l 22)))) (.b 5 0 (.p 3 6 (.b 11 0 (.p 8 10 (.l 23))
  (.l 7))) (.b 11 0 (.p 8 10 (.b 13 0 (.p 10 12 (.l 37)) (.b 12 1 (.p 10 13 (.p 12 0 (.l 38))) (.l
  38)))) (.l 6)))))) (.b 5 0 (.p 2 3 (.p 3 6 (.b 7 0 (.p 6 8 (.b 0 0 (.b 13 0 (.p 0 12 (.l 23)) (.b
  10 1 (.p 8 11 (.l 24)) (.l 44))) (.b 11 0 (.p 8 10 (.l 23)) (.l 7)))) (.b 13 0 (.b 8 0 (.p 6 7 (.p
  7 10 (.l 22))) (.b 0 0 (.p 0 12 (.l 22)) (.b 11 0 (.p 8 10 (.p 10 12 (.l 22))) (.l 7)))) (.b 10 1
  (.p 7 8 (.p 8 11 (.l 24))) (.l 43)))))) (.b 7 0 (.p 6 8 (.b 13 0 (.b 3 0 (.p 1 2 (.p 2 5 (.b 0 0
  (.p 0 12 (.l 18)) (.b 11 0 (.p 8 10 (.p 10 12 (.l 18))) (.l 5))))) (.b 10 1 (.p 8 11 (.b 12 1 (.p
  0 0 (.l 5)) (.l 23))) (.b 10 2 (.p 8 11 (.l 23)) (.l 23)))) (.b 10 1 (.p 8 11 (.l 21)) (.l 19))))
  (.b 13 0 (.b 8 0 (.p 6 7 (.p 7 10 (.b 3 0 (.p 1 2 (.p 2 5 (.l 15))) (.l 22)))) (.b 0 0 (.p 0 12
  (.b 6 1 (.p 3 5 (.p 11 2 (.l 15))) (.l 15))) (.b 11 0 (.p 8 10 (.p 10 12 (.b 6 1 (.p 3 5 (.l 15))
  (.l 15)))) (.b 6 1 (.p 3 5 (.b 0 1 (.p 0 12 (.l 15)) (.b 8 1 (.p 6 7 (.p 7 10 (.l 15))) (.l 5))))
  (.b 12 1 (.p 0 0 (.p 10 11 (.l 5))) (.l 5)))))) (.b 6 1 (.p 3 5 (.b 10 1 (.p 7 8 (.p 8 11 (.l
  21))) (.l 16))) (.b 10 1 (.p 7 8 (.p 8 11 (.l 21))) (.l 16)))))))) (.b 10 0 (.p 7 8 (.p 8 11 (.b 3
  0 (.b 2 0 (.p 1 4 (.l 31)) (.b 5 0 (.p 2 4 (.l 31)) (.b 13 0 (.b 4 1 (.p 1 2 (.p 2 5 (.l 31))) (.l
  31)) (.l 21)))) (.l 24)))) (.b 7 0 (.p 6 8 (.b 0 0 (.b 2 0 (.b 3 0 (.p 1 4 (.b 13 0 (.p 0 12 (.l
  29)) (.l 30))) (.b 10 1 (.p 8 11 (.p 13 12 (.l 24))) (.b 10 2 (.p 8 11 (.b 12 1 (.p 0 13 (.p 12 4
  (.l 24))) (.l 23))) (.l 23)))) (.b 5 0 (.p 4 6 (.b 13 0 (.p 0 12 (.l 29)) (.l 30))) (.b 13 0 (.p 0
  12 (.l 18)) (.b 10 1 (.p 8 11 (.l 21)) (.l 19))))) (.b 11 0 (.p 8 10 (.b 3 0 (.b 2 0 (.p 1 4 (.l
  29)) (.b 5 0 (.p 2 4 (.p 4 6 (.l 29))) (.l 18))) (.l 23))) (.b 3 0 (.b 2 0 (.p 1 4 (.l 10)) (.b 5
  0 (.p 2 4 (.p 4 6 (.l 10))) (.l 5))) (.b 4 1 (.b 6 1 (.p 3 5 (.p 4 5 (.l 6))) (.l 7)) (.l 7))))))
  (.b 13 0 (.b 10 1 (.p 7 8 (.p 8 11 (.b 3 0 (.b 4 1 (.p 1 2 (.p 2 5 (.l 3))) (.b 4 2 (.p 1 2 (.p 2
  5 (.b 12 1 (.p 0 0 (.l 3)) (.l 3)))) (.b 12 1 (.p 0 0 (.l 3)) (.l 31)))) (.b 12 1 (.p 0 0 (.l 3))
  (.l 24))))) (.b 10 2 (.p 7 8 (.p 8 11 (.b 4 1 (.b 12 1 (.p 0 0 (.p 10 11 (.l 3))) (.b 12 2 (.p 0 0
  (.l 3)) (.l 3))) (.b 4 2 (.b 12 1 (.p 0 0 (.p 10 11 (.l 3))) (.l 3)) (.b 12 1 (.p 0 0 (.p 10 11
  (.l 3))) (.l 3)))))) (.b 4 1 (.b 12 1 (.p 0 0 (.p 10 11 (.l 3))) (.b 12 2 (.p 0 0 (.p 10 11 (.l
  3))) (.l 3))) (.b 4 2 (.b 12 1 (.p 0 0 (.p 10 11 (.l 3))) (.l 3)) (.l 3))))) (.b 4 1 (.b 6 1 (.p 3
  5 (.b 8 0 (.p 5 7 (.p 6 7 (.p 7 10 (.p 15 2 (.l 4))))) (.l 4))) (.l 4)) (.l 4)))))) (.b 3 0 (.b 4
  0 (.p 1 2 (.p 2 5 (.b 6 1 (.b 8 0 (.p 5 7 (.p 16 10 (.l 14))) (.b 8 1 (.p 5 7 (.p 16 10 (.l 14)))
  (.l 14))) (.b 6 2 (.b 8 0 (.p 5 7 (.p 16 10 (.l 14))) (.l 14)) (.l 14))))) (.b 10 0 (.b 7 0 (.b 8
  0 (.p 5 6 (.p 6 9 (.b 4 1 (.p 1 2 (.p 2 5 (.l 1))) (.b 4 2 (.p 1 2 (.p 2 5 (.l 1))) (.l 1))))) (.b
  2 0 (.p 1 4 (.b 6 1 (.p 4 5 (.p 5 8 (.l 1))) (.l 1))) (.b 4 1 (.p 1 2 (.p 2 5 (.b 6 1 (.p 5 8 (.l
  1)) (.l 1)))) (.b 4 2 (.p 2 5 (.b 6 1 (.p 4 5 (.p 5 8 (.l 1))) (.l 1))) (.b 6 1 (.p 4 5 (.p 5 8
  (.l 1))) (.l 1)))))) (.b 8 0 (.p 7 9 (.b 4 1 (.p 1 2 (.p 2 5 (.p 16 6 (.l 2)))) (.b 4 2 (.p 1 2
  (.p 2 5 (.l 2))) (.l 2)))) (.b 8 1 (.p 7 9 (.b 4 1 (.p 1 2 (.p 2 5 (.l 2))) (.b 4 2 (.p 1 2 (.p 2
  5 (.l 2))) (.l 2)))) (.b 4 1 (.p 1 2 (.p 2 5 (.l 1))) (.b 4 2 (.p 1 2 (.p 2 5 (.l 1))) (.l 1))))))
  (.b 7 0 (.b 4 1 (.p 1 2 (.p 2 5 (.b 6 1 (.p 5 8 (.l 1)) (.l 1)))) (.b 4 2 (.p 1 2 (.p 2 5 (.b 6 1
  (.p 4 5 (.p 5 8 (.l 1))) (.l 1)))) (.b 6 1 (.p 4 5 (.p 5 8 (.l 1))) (.l 1)))) (.b 13 0 (.b 8 0 (.b
  7 1 (.p 5 6 (.p 6 9 (.b 9 2 (.b 4 1 (.p 1 2 (.p 2 5 (.l 1))) (.b 4 2 (.p 1 2 (.p 2 5 (.l 1))) (.l
  1))) (.b 4 1 (.p 1 2 (.p 2 5 (.l 1))) (.b 4 2 (.p 1 2 (.p 2 5 (.l 1))) (.l 1)))))) (.b 7 2 (.b 9 1
  (.p 7 10 (.b 10 2 (.b 12 1 (.p 0 0 (.p 10 11 (.l 3))) (.b 4 1 (.p 1 2 (.p 2 5 (.l 1))) (.l 3)))
  (.b 4 1 (.p 1 2 (.p 2 5 (.l 1))) (.b 4 2 (.p 1 2 (.p 2 5 (.l 1))) (.l 1))))) (.b 4 1 (.p 1 2 (.p 2
  5 (.l 2))) (.b 4 2 (.p 1 2 (.p 2 5 (.l 2))) (.l 2)))) (.b 4 1 (.p 1 2 (.p 2 5 (.l 2))) (.b 4 2 (.p
  1 2 (.p 2 5 (.l 2))) (.l 2))))) (.b 8 1 (.b 7 1 (.b 9 1 (.b 4 1 (.p 1 2 (.p 2 5 (.l 1))) (.b 4 2
  (.p 1 2 (.p 2 5 (.l 1))) (.l 1))) (.b 4 1 (.p 1 2 (.p 2 5 (.l 1))) (.b 4 2 (.p 1 2 (.p 2 5 (.l
  1))) (.l 1)))) (.b 4 1 (.p 1 2 (.p 2 5 (.l 1))) (.b 4 2 (.p 1 2 (.p 2 5 (.l 1))) (.l 1)))) (.b 4 1
  (.p 1 2 (.p 2 5 (.l 1))) (.b 4 2 (.p 1 2 (.p 2 5 (.l 1))) (.l 1))))) (.b 4 1 (.p 1 2 (.p 2 5 (.l
  16))) (.l 4)))))) (.b 6 1 (.b 8 0 (.p 5 7 (.b 10 0 (.p 7 9 (.p 16 4 (.p 17 12 (.l 2)))) (.b 10 1
  (.p 7 9 (.p 16 4 (.b 12 1 (.p 9 11 (.p 14 0 (.b 4 1 (.p 3 5 (.p 15 2 (.l 2))) (.l 2)))) (.l 0))))
  (.l 0)))) (.b 8 1 (.p 5 7 (.b 10 0 (.p 7 9 (.p 16 4 (.b 12 1 (.p 9 11 (.p 14 0 (.b 4 1 (.p 3 5 (.b
  0 1 (.p 0 13 (.p 13 2 (.l 2))) (.l 2))) (.l 2)))) (.l 0)))) (.l 0))) (.l 0))) (.b 6 2 (.b 8 0 (.p
  5 7 (.b 10 0 (.p 7 9 (.p 16 4 (.b 12 1 (.p 9 11 (.p 14 0 (.l 2))) (.l 0)))) (.l 0))) (.l 0)) (.l
  0)))))))

theorem del1_tree2_ok :
    PeelTree.check del1Edges del1Covers 2 Vec14.zero
      (Vec14.ofFn (fun i => if i = 1 then 0 else 2)) del1Tree2 = true := by
  decide

theorem del1_tree3_ok :
    PeelTree.check del1Edges del1Covers 3 Vec14.zero
      (Vec14.ofFn (fun i => if i = 1 then 0 else 3)) del1Tree3 = true := by
  decide

end NStarCerts

end DingClutter
