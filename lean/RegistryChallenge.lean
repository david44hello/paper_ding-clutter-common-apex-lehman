/-
Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Function

/-!
# Flagship Statements for Ding's (1993) Clutter Conjecture Exclusions

Self-contained Mathlib-only Palomar challenge defining finite clutters, minors, weighted `r`-cover
numbers, `r`-idealness, Lehman cores, explicit families (`J_k`, `C_m^k`, `N_r*`), common-apex
parameters, and Lehman-minor private traces, and stating all 11 flagship theorems, propositions,
and headline corollaries (Theorems 3.2, 3.3, 3.5, 4.1, 4.3, 4.5, 5.2, 5.4, 5.5; Proposition 3.4;
Corollary 4.6).
-/

@[expose] public section

open scoped BigOperators

namespace DingClutter

/-! ## Core Combinatorial Clutter Definitions -/

/-- A finite clutter `H = (V, E)` over an ambient vertex type `α`: a finite ground set
`ground : Finset α` and a family `edges` of pairwise incomparable subsets of `ground`. -/
structure Clutter (α : Type*) [DecidableEq α] where
  ground : Finset α
  edges : Finset (Finset α)
  subset_ground : ∀ e ∈ edges, e ⊆ ground
  antichain : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, e₁ ⊆ e₂ → e₁ = e₂

namespace Clutter

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Inclusion-minimal elements of a finite family of finite sets. -/
def minimalize (S : Finset (Finset α)) : Finset (Finset α) :=
  S.filter (fun e => ∀ e' ∈ S, e' ⊆ e → e' = e)

/-- Build a clutter from a ground set and a raw family of subsets by taking inclusion-minimal
members after restricting each edge to `ground`. -/
def ofMinimal (V : Finset α) (S : Finset (Finset α)) : Clutter α where
  ground := V
  edges := minimalize (S.image (fun e => e ∩ V))
  subset_ground := fun _ he =>
    let ⟨_, _, hfe⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
    hfe ▸ Finset.inter_subset_right
  antichain := fun e₁ he₁ _ he₂ hsub =>
    (Finset.mem_filter.mp he₂).2 e₁ (Finset.mem_filter.mp he₁).1 hsub

/-- A cover (transversal) of `H`: a subset `B ⊆ H.ground` meeting every edge of `H`. -/
def IsCover (H : Clutter α) (B : Finset α) : Prop :=
  B ⊆ H.ground ∧ ∀ e ∈ H.edges, (B ∩ e).Nonempty

instance instDecidableIsCover (H : Clutter α) (B : Finset α) : Decidable (H.IsCover B) := by
  unfold IsCover
  infer_instance

/-- An inclusion-minimal cover of `H`. -/
def IsMinCover (H : Clutter α) (B : Finset α) : Prop :=
  H.IsCover B ∧ ∀ B' ∈ H.ground.powerset, H.IsCover B' → B' ⊆ B → B' = B

instance instDecidableIsMinCover (H : Clutter α) (B : Finset α) : Decidable (H.IsMinCover B) := by
  unfold IsMinCover
  infer_instance

/-- The finite set of all inclusion-minimal covers of `H`. -/
def minCovers (H : Clutter α) : Finset (Finset α) :=
  H.ground.powerset.filter (fun B => H.IsMinCover B)

/-- The blocker `b(H)` of `H`, whose edges are the inclusion-minimal covers of `H`. -/
def blocker (H : Clutter α) : Clutter α where
  ground := H.ground
  edges := H.minCovers
  subset_ground := fun _ hB =>
    Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
  antichain := fun B₁ hB₁ _ hB₂ hsub =>
    (Finset.mem_filter.mp hB₂).2.2 B₁ (Finset.mem_filter.mp hB₁).1 (Finset.mem_filter.mp hB₁).2.1 hsub

/-- Deletion minor `H \ D`: ground set `H.ground \ D`, keeping edges disjoint from `D`. -/
def delete (H : Clutter α) (D : Finset α) : Clutter α where
  ground := H.ground \ D
  edges := H.edges.filter (fun e => Disjoint e D)
  subset_ground := fun e he =>
    Finset.subset_sdiff.mpr ⟨H.subset_ground e (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩
  antichain := fun e₁ he₁ e₂ he₂ hsub =>
    H.antichain e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1 hsub

/-- Contraction minor `H / C`: ground set `H.ground \ C`, retaining inclusion-minimal members of
`{e \ C : e ∈ H.edges}`. -/
def contract (H : Clutter α) (C : Finset α) : Clutter α where
  ground := H.ground \ C
  edges := minimalize (H.edges.image (fun e => e \ C))
  subset_ground := fun _ he =>
    let ⟨f, hf, hfe⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
    hfe ▸ Finset.sdiff_subset_sdiff (H.subset_ground f hf) (Finset.Subset.refl C)
  antichain := fun e₁ he₁ _ he₂ hsub =>
    (Finset.mem_filter.mp he₂).2 e₁ (Finset.mem_filter.mp he₁).1 hsub

/-- Minor `H \ D / C` for subsets `D, C ⊆ H.ground` (commutes when `Disjoint D C`). -/
def minor (H : Clutter α) (D C : Finset α) : Clutter α :=
  (H.delete D).contract C

/-- Clutter isomorphism: a bijection between ground sets mapping `H₁.edges` onto `H₂.edges`. -/
def IsIso (H₁ : Clutter α) (H₂ : Clutter β) : Prop :=
  ∃ f : α → β,
    Set.BijOn f (H₁.ground : Set α) (H₂.ground : Set β) ∧
    H₂.edges = H₁.edges.image (fun e => e.image f)

/-- `H` contains `K` as a minor (`H \ D / C ≅ K` for some disjoint `D, C ⊆ H.ground`). -/
def HasMinor (H : Clutter α) (K : Clutter β) : Prop :=
  ∃ D C : Finset α, D ⊆ H.ground ∧ C ⊆ H.ground ∧ Disjoint D C ∧ IsIso (H.minor D C) K

/-- An `r`-cover of `H`: `y : α → ℕ` such that `∑ v ∈ e, y v ≥ r` for every `e ∈ H.edges`. -/
def IsRCover (H : Clutter α) (r : ℕ) (y : α → ℕ) : Prop :=
  ∀ e ∈ H.edges, r ≤ ∑ v ∈ e, y v

/-- Extended-natural weighted `r`-cover number `τ_r^{(w)}(H) ∈ ℕ∞`. -/
noncomputable def tauWeighted (H : Clutter α) (r : ℕ) (w : α → ℕ) : ENat :=
  ⨅ (y : α → ℕ) (_ : H.IsRCover r y), ((∑ v ∈ H.ground, w v * y v : ℕ) : ENat)

/-- Natural-valued weighted `r`-cover number `τ_r^{(w)}(H)` (exact when `∅ ∉ H.edges`). -/
noncomputable def tauRW (H : Clutter α) (r : ℕ) (w : α → ℕ) : ℕ :=
  (H.tauWeighted r w).toNat

/-- Unweighted `r`-cover number `τ_r(H)`. -/
noncomputable def tauR (H : Clutter α) (r : ℕ) : ℕ :=
  H.tauRW r (fun _ => 1)

/-- Unweighted covering number `τ(H) = τ_1(H)`. -/
noncomputable def tau (H : Clutter α) : ℕ :=
  H.tauR 1

/-- `r`-idealness: `τ_r^{(w)}(H) = r * τ^{(w)}(H)` in `ℕ∞` for all `w : α → ℕ`. -/
def IsRIdeal (H : Clutter α) (r : ℕ) : Prop :=
  ∀ w : α → ℕ, H.tauWeighted r w = (r : ENat) * H.tauWeighted 1 w

/-- Idealness: `r`-ideal for every integer `r ≥ 1`. -/
def IsIdeal (H : Clutter α) : Prop :=
  ∀ r : ℕ, 1 ≤ r → H.IsRIdeal r

/-- Minor-minimal non-`r`-ideal clutter. -/
def IsMinorMinimalNonRIdeal (H : Clutter α) (r : ℕ) : Prop :=
  ¬ H.IsRIdeal r ∧
  ∀ D C : Finset α, D ⊆ H.ground → C ⊆ H.ground → Disjoint D C → (D ∪ C).Nonempty →
    (H.minor D C).IsRIdeal r

/-- Minimally non-ideal (`mni`) clutter. -/
def IsMNI (H : Clutter α) : Prop :=
  ¬ H.IsIdeal ∧
  ∀ D C : Finset α, D ⊆ H.ground → C ⊆ H.ground → Disjoint D C → (D ∪ C).Nonempty →
    (H.minor D C).IsIdeal

/-- Minor-minimal unweighted `τ_r < r τ` clutter (for Ding's 1993 conjecture). -/
def IsMinorMinimalTauRGap (H : Clutter α) (r : ℕ) : Prop :=
  H.tauWeighted r (fun _ => 1) < (r : ENat) * H.tauWeighted 1 (fun _ => 1) ∧
  ∀ D C : Finset α, D ⊆ H.ground → C ⊆ H.ground → Disjoint D C → (D ∪ C).Nonempty →
    (H.minor D C).tauWeighted r (fun _ => 1) =
      (r : ENat) * (H.minor D C).tauWeighted 1 (fun _ => 1)

/-- Minimum edge size `min_{e ∈ E(H)} |e|` (returns `0` if `H.edges = ∅`). -/
noncomputable def minEdgeSize (H : Clutter α) : ℕ :=
  if h : H.edges.Nonempty then (H.edges.image Finset.card).min' (h.image Finset.card) else 0

/-- The family of minimum-size edges of `H`. -/
noncomputable def minEdges (H : Clutter α) : Finset (Finset α) :=
  H.edges.filter (fun e => e.card = H.minEdgeSize)

/-- The sub-clutter `H_r` of minimum-size edges of `H` on the same ground set `H.ground`. -/
noncomputable def minEdgesClutter (H : Clutter α) : Clutter α where
  ground := H.ground
  edges := H.minEdges
  subset_ground := fun e he => H.subset_ground e (Finset.mem_filter.mp he).1
  antichain := fun e₁ he₁ e₂ he₂ hsub =>
    H.antichain e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1 hsub

/-- The family of minimum-size covers of `H`. -/
noncomputable def minSizeCovers (H : Clutter α) : Finset (Finset α) :=
  H.minCovers.filter (fun B => B.card = H.tau)

/-- Lehman's core property: `Ā B̄ᵀ = J_n + (r₀ s₀ - n) I_n` with `r₀ ≥ 2`, `s₀ = τ(H) ≥ 2`,
`r₀ s₀ > n = |V|`, and `n` minimum-size edges / `n` minimum-size covers. -/
def HasLehmanCore (H : Clutter α) : Prop :=
  let n := H.ground.card
  let r₀ := H.minEdgeSize
  let s₀ := H.tau
  H.edges.Nonempty ∧ 2 ≤ r₀ ∧ 2 ≤ s₀ ∧ n < r₀ * s₀ ∧
  H.minEdges.card = n ∧ H.minSizeCovers.card = n ∧
  ∃ (A B : Fin n → Finset α),
    (∀ i, A i ∈ H.minEdges) ∧ Function.Injective A ∧
    (∀ j, B j ∈ H.minSizeCovers) ∧ Function.Injective B ∧
    ∀ i j : Fin n, (A i ∩ B j).card = 1 + if i = j then r₀ * s₀ - n else 0

/-- The `(r - 1)`-uniform link clutter `L_s = {h \ {s} : s ∈ h ∈ N_r}` on `V \ {s}`. -/
noncomputable def linkClutter (H : Clutter α) (s : α) : Clutter α where
  ground := H.ground.erase s
  edges := (H.minEdges.filter (fun h => s ∈ h)).image (fun h => h.erase s)
  subset_ground := fun _ he =>
    let ⟨h, hh, hhe⟩ := Finset.mem_image.mp he
    hhe ▸ Finset.erase_subset_erase s
      (H.subset_ground h (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).1)
  antichain := fun _ he₁ _ he₂ hsub =>
    let ⟨h₁, hh₁, hhe₁⟩ := Finset.mem_image.mp he₁
    let ⟨h₂, hh₂, hhe₂⟩ := Finset.mem_image.mp he₂
    let h₁₂ : h₁ ⊆ h₂ := fun x hx =>
      if hxs : x = s then hxs ▸ (Finset.mem_filter.mp hh₂).2
      else Finset.mem_of_mem_erase (hhe₂ ▸ hsub (hhe₁ ▸ Finset.mem_erase.mpr ⟨hxs, hx⟩))
    let heq := H.antichain h₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hh₁).1).1
      h₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hh₂).1).1 h₁₂
    hhe₁ ▸ hhe₂ ▸ congrArg (fun h => h.erase s) heq

/-- Next smallest edge size `r_next = min_{h ∈ E(H) \ H_r} |h|` (returns `0` if none exist). -/
noncomputable def nextEdgeSize (H : Clutter α) : ℕ :=
  let larger := H.edges.filter (fun e => H.minEdgeSize < e.card)
  if h : larger.Nonempty then (larger.image Finset.card).min' (h.image Finset.card) else 0

/-- Common intersection `U₁ = ⋂_{e ∈ E(N \ {d₀})} e` of all apex-free edges (inside `V \ {d₀}`). -/
def commonApexU1 (N : Clutter α) (d₀ : α) : Finset α :=
  (N.ground.erase d₀).filter (fun w => ∀ e ∈ (N.delete {d₀}).edges, w ∈ e)

/-- Link star `H(x) = {f ∈ E(L_{d₀}) : x ∈ f}` in the common-apex link hypergraph. -/
noncomputable def linkStar (N : Clutter α) (d₀ x : α) : Finset (Finset α) :=
  (N.linkClutter d₀).edges.filter (fun f => x ∈ f)

/-- Multi-sink set `Σ(v) = {u ∈ U₁ : H(u) ⊆ H(v)}` for `v ∈ W \ U₁`. -/
noncomputable def sinkSet (N : Clutter α) (d₀ v : α) : Finset α :=
  (N.commonApexU1 d₀).filter (fun u => N.linkStar d₀ u ⊆ N.linkStar d₀ v)

/-- Reverse sink neighborhood `N_G(u) = {v ∈ W \ U₁ : u ∈ Σ(v)}` for `u ∈ U₁`. -/
noncomputable def sinkNeighbors (N : Clutter α) (d₀ u : α) : Finset α :=
  ((N.ground.erase d₀) \ N.commonApexU1 d₀).filter (fun v => u ∈ N.sinkSet d₀ v)

/-- `u`-private edges of `N` relative to root set `D`: edges `e ∈ E(N)` with `e ∩ D = {u}`. -/
def privateEdges (N : Clutter α) (D : Finset α) (u : α) : Finset (Finset α) :=
  N.edges.filter (fun e => e ∩ D = {u})

/-- `u`-private minimum edges of `N` relative to root set `D`. -/
noncomputable def privateMinEdges (N : Clutter α) (D : Finset α) (u : α) : Finset (Finset α) :=
  N.minEdges.filter (fun e => e ∩ D = {u})

/-- A root `u ∈ D` is active if it lies in a `u`-private minimum-size edge. -/
def IsActiveRoot (N : Clutter α) (D : Finset α) (u : α) : Prop :=
  u ∈ D ∧ (N.privateMinEdges D u).Nonempty

/-- Ordinary traces `e ∩ W` of `u`-private edges on `W = V \ (D ∪ C)`. -/
def privateOrdinaryTraces (N : Clutter α) (D C : Finset α) (u : α) : Finset (Finset α) :=
  let W := N.ground \ (D ∪ C)
  (N.privateEdges D u).image (fun e => e ∩ W)

/-- Minimum size `h` of a `u`-private ordinary trace on `W = V \ (D ∪ C)`. -/
noncomputable def minPrivateTraceSize (N : Clutter α) (D C : Finset α) (u : α) : ℕ :=
  let T := N.privateOrdinaryTraces D C u
  if h : T.Nonempty then (T.image Finset.card).min' (h.image Finset.card) else 0

/-- A minimum cover `B` of `M = N \ D / C` is good at `u` if it meets every `u`-private ordinary
trace (including traces of edges larger than `r`). -/
def IsGoodCoverAt (N : Clutter α) (D C : Finset α) (u : α) (B : Finset α) : Prop :=
  ∀ S ∈ N.privateOrdinaryTraces D C u, (B ∩ S).Nonempty

instance instDecidableIsGoodCoverAt (N : Clutter α) (D C : Finset α) (u : α) (B : Finset α) :
    Decidable (N.IsGoodCoverAt D C u B) := by
  unfold IsGoodCoverAt
  infer_instance

end Clutter

/-! ## Explicit Clutter Constructions (`J_k`, Circulants `C_m^k`, and `N_r*`) -/

/-- Raw edge family of the degenerate projective plane `J_k` on `{0, 1, ..., k}`. -/
def JkEdges (k : ℕ) : Finset (Finset ℕ) :=
  let leaves := (Finset.range (k + 1)).erase 0
  insert leaves (leaves.image (fun i => ({0, i} : Finset ℕ)))

/-- The degenerate projective plane `J_k` on `{0, 1, ..., k}`. -/
def Jk (k : ℕ) : Clutter ℕ :=
  Clutter.ofMinimal (Finset.range (k + 1)) (JkEdges k)

/-- Raw edge family of the circulant clutter `C_m^k` on `{0, ..., m - 1}`. -/
def circulantEdges (m k : ℕ) : Finset (Finset ℕ) :=
  (Finset.range m).image (fun i => (Finset.range k).image (fun t => (i + t) % m))

/-- The circulant clutter `C_m^k` on `Finset.range m`. -/
def circulant (m k : ℕ) : Clutter ℕ :=
  Clutter.ofMinimal (Finset.range m) (circulantEdges m k)

/-- The order `n(r) = (r - 1)(2r + 1) = 2r² - r - 1` of `N_r*`. -/
def nStarOrder (r : ℕ) : ℕ :=
  (r - 1) * (2 * r + 1)

/-- The `(2r + 1)`-element arithmetic progression `W_{2r+1} = {(r - 1) j : 0 ≤ j < 2r + 1}`. -/
def nStarW (r : ℕ) : Finset ℕ :=
  (Finset.range (2 * r + 1)).image (fun j => (r - 1) * j)

/-- The `2r + 1` cyclic `(r + 1)`-intervals on `W_{2r+1}`. -/
def nStarWEdges (r : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (2 * r + 1)).image (fun j =>
    (Finset.range (r + 1)).image (fun t => (r - 1) * ((j + t) % (2 * r + 1))))

/-- Raw edge family `C_n^r ∪ C_{2r+1}^{r+1}(W_{2r+1})` of `N_r*`. -/
def NStarEdges (r : ℕ) : Finset (Finset ℕ) :=
  circulantEdges (nStarOrder r) r ∪ nStarWEdges r

/-- The all-`r` non-mni Lehman-core clutter `N_r*` on `Finset.range ((r - 1)(2r + 1))`. -/
def NStar (r : ℕ) : Clutter ℕ :=
  Clutter.ofMinimal (Finset.range (nStarOrder r)) (NStarEdges r)

/-- The kept subset `K(r) = [1 - L, 1 + L] ∪ {2L, 3L, ..., rL} ⊂ ℤ_n` (`L = r - 1`) exposing the
`C_3^2` triangle minor of `N_r*` for `r ≥ 4`. -/
def nStarTriangleK (r : ℕ) : Finset ℕ :=
  let n := nStarOrder r
  let L := r - 1
  let arc := (Finset.range (2 * L + 1)).image (fun t => (n + 1 - L + t) % n)
  let tail := (Finset.range (r - 1)).image (fun t => (t + 2) * L)
  arc ∪ tail

/-! ## Flagship Theorems (11 Substantive Main Results) -/

variable {α : Type*} [DecidableEq α]

/-- Theorem 3.2: Exact polyhedral equivalence of Ding's unweighted conjecture at rank `r` and
weighted `r`-idealness characterization, for all `r ≥ 2`. -/
theorem theorem_3_2_weighted_equivalence (r : ℕ) (hr : 2 ≤ r) :
    (∀ H : Clutter ℕ,
      (∀ k : ℕ, 2 ≤ k → ¬ H.HasMinor (Jk k)) →
      H.IsMinorMinimalTauRGap r →
      H.HasLehmanCore) ↔
    (∀ N : Clutter ℕ,
      N.IsMinorMinimalNonRIdeal r →
      (∃ k : ℕ, 2 ≤ k ∧ Clutter.IsIso N (Jk k)) ∨
      (N.HasLehmanCore ∧ N.minEdgeSize ≤ r)) := by
  sorry

/-- Theorem 3.3: All-`r` (`r ≥ 3`) non-mni Lehman-core family `N_r*` and `r ≥ 4` explicit
`C_3^2 ≅ J_2` triangle-minor collapse. -/
theorem theorem_3_3_NStar_family (r : ℕ) (hr : 3 ≤ r) :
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
  sorry

/-- Proposition 3.4: At `r = 3, n = 14`, `N_3*` (`21` edges) is `2`-ideal and minor-minimal
non-`3`-ideal, yet not minimally non-ideal. -/
theorem proposition_3_4_N3star_minor_minimal :
    (NStar 3).ground.card = 14 ∧
    (NStar 3).edges.card = 21 ∧
    (NStar 3).IsRIdeal 2 ∧
    (NStar 3).IsMinorMinimalNonRIdeal 3 ∧
    ¬ (NStar 3).IsMNI ∧
    Clutter.IsIso ((NStar 3).delete (Finset.range 14 \ nStarW 3)) (circulant 7 4) ∧
    Clutter.IsIso (circulant 7 4) (circulant 7 2).blocker := by
  sorry

/-- Theorem 3.5: All-`r` (`r ≥ 3`) scalar gap bound `r τ(N) ≤ n + k - 2`. -/
theorem theorem_3_5_scalar_gap_bound (r : ℕ) (hr : 3 ≤ r) (N : Clutter α)
    (hmin : N.minEdgeSize = r)
    (hprop : ∀ D C : Finset α, D ⊆ N.ground → C ⊆ N.ground → Disjoint D C → (D ∪ C).Nonempty →
      (N.minor D C).IsRIdeal r)
    (S : Finset α) (hS : N.minEdgesClutter.IsCover S) (hk : 2 ≤ S.card)
    (e : Finset α) (he : e ∈ N.edges) (hdisj : Disjoint e S) :
    r * N.tau ≤ N.ground.card + S.card - 2 ∧
    (N.tauR r < r * N.tau →
      N.tauR r = N.ground.card ∧ r * N.tau - N.tauR r ≤ S.card - 2) := by
  sorry

/-- Theorem 4.1: Universal all-`r` common-apex theory — exact-transversal packing, universal
`τ(N_0) = 1`, multi-sink descent, quadratic rank floor `r ≥ (Δ + 1)² + 2 ≥ 6`, and sharpened
order ceiling `n ≤ (r - 1) ⌊r / 2⌋ + 1`. -/
theorem theorem_4_1_common_apex_structure (r : ℕ) (hr : 3 ≤ r) (N : Clutter α)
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
  sorry

/-- Theorem 4.3: Boundary exclusion (`Δ = 1, n = 3r - 2, |U₁| = r - 1`) for `r ∈ {6, 7, 8, 9}`
and complete common-apex closure for `r ∈ {3, 4, 5, 6, 7}`. -/
theorem theorem_4_3_boundary_exclusion_r6789 :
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
  sorry

/-- Theorem 4.5: Exclusion of `|U₁| = 6` for all `r ≥ 8` (forcing `|U₁| ≥ 7`) and complete
exclusion of `r = 8, |U₁| = 7`. -/
theorem theorem_4_5_U1_6_and_r8_exclusion :
    (∀ (r : ℕ) (N : Clutter α) (d₀ : α),
      8 ≤ r → N.IsMinorMinimalNonRIdeal r → N.minEdgeSize = r →
      d₀ ∈ N.ground → (∀ h ∈ N.minEdges, d₀ ∈ h) →
      (N.commonApexU1 d₀).card ≠ 6 ∧ 7 ≤ (N.commonApexU1 d₀).card) ∧
    (∀ (N : Clutter α) (d₀ : α),
      N.IsMinorMinimalNonRIdeal 8 → N.minEdgeSize = 8 →
      d₀ ∈ N.ground → (∀ h ∈ N.minEdges, d₀ ∈ h) →
      (N.commonApexU1 d₀).card = 7 → False) := by
  sorry

/-- Corollary 4.6: Complete common-apex exclusion `τ(N_r) ≥ 2` across all six consecutive ranks
`r = 3, 4, 5, 6, 7, 8`. -/
theorem corollary_4_6_common_apex_exclusion_r3_to_r8 (r : ℕ)
    (hr : r ∈ ({3, 4, 5, 6, 7, 8} : Finset ℕ)) (N : Clutter α)
    (hmm : N.IsMinorMinimalNonRIdeal r) (hmin : N.minEdgeSize = r) :
    2 ≤ N.minEdgesClutter.tau := by
  sorry

/-- Theorem 5.2: All-`r ≥ 3` sharp-order pure-deletion exclusions (`s ≤ 3`, `|D| ≥ 3`, and at
`s = 3`: containment, `|S| ≠ 2`, `|D|(r - 1) ≥ 3r + 1`, and `|D| ≥ 7` at `r = 3`). -/
theorem theorem_5_2_sharp_pure_deletion (r : ℕ) (hr : 3 ≤ r) (N : Clutter α)
    (hmm : N.IsMinorMinimalNonRIdeal r) (hmin : N.minEdgeSize = r)
    (D : Finset α) (hDmin : N.minEdgesClutter.IsMinCover D) (hD2 : 2 ≤ D.card)
    (hMleh : (N.delete D).HasLehmanCore)
    (hMq : r + 1 ≤ (N.delete D).minEdgeSize)
    (hsharp : (N.delete D).ground.card = r * (N.delete D).tau + 1) :
    let M := N.delete D
    let s := M.tau
    let W := M.ground
    s ≤ 3 ∧
    3 ≤ D.card ∧
    (s = 3 →
      (∀ u ∈ D, ∃! Pu : Finset α, Pu.card = r - 1 ∧
        (∀ e ∈ N.privateMinEdges D u, e ∩ W = Pu) ∧ (N.privateMinEdges D u).Nonempty) ∧
      (∀ f ∈ N.minEdges,
        (f ∩ W ⊆ (f ∩ D).biUnion (fun u =>
          ((N.privateMinEdges D u).biUnion (fun e => e ∩ W)))) ∧
        (f ∩ D).card ≠ 2) ∧
      3 * r + 1 ≤ D.card * (r - 1) ∧
      D.card ≠ 3 ∧
      (r ∈ ({3, 4} : Finset ℕ) → D.card ≠ 4) ∧
      (r = 3 → 7 ≤ D.card)) := by
  sorry

/-- Theorem 5.4: All-rank sharp-order `(2, 1)` noncycle and `(2, 2)` exclusions for all
`r ≥ 4`. -/
theorem theorem_5_4_sharp_dc_exclusions (r : ℕ) (hr : 4 ≤ r) (N : Clutter α)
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
  sorry

/-- Theorem 5.5: All-rank nonsharp excess bound, repeated-label avoidance/exactness theorem,
thin three-cover odd-cycle avoidance, and wider odd-cycle even-run parity / unique shortest
trace theorem. -/
theorem theorem_5_5_nonsharp_excess_and_parity (r : ℕ) (hr : 3 ≤ r) (N : Clutter α)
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
  sorry

end DingClutter
