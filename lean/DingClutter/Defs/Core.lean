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
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Function
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Core Combinatorial & Polyhedral Clutter Definitions

Intrinsic definitions matching Section 2 (and setup of Sections 3–5) of
*Exclusions for Ding's (1993) Clutter Conjecture: Common-Apex (Ranks 3–8)
and Infinite Lehman-Minor Families*:
- `Clutter`: finite ground set `ground : Finset α` and pairwise incomparable `edges`,
- covers, minimal covers, blocker `b(H)`, deletion `H \ D`, contraction `H / C`, minor `H \ D / C`,
- clutter isomorphism `Clutter.IsIso`, `HasMinor`, `HasProperMinor`,
- weighted and unweighted `r`-cover numbers `tauWeighted` (`ℕ∞`), `tauW`, `tauRW`, `tau`, `tauR`,
- `IsRIdeal`, `IsIdeal`, `IsMinorMinimalNonRIdeal`, `IsMNI`,
- covering polyhedron `Q(H)` and integer hull `Q_int(H)`,
- `HasLehmanCore` (`Ā B̄ᵀ = J_n + (r₀ s₀ - n) I_n`),
- common-apex quantities (`U₁`, `X`, link hypergraph, sink sets `Σ(v)`), and
- Lehman-minor private traces, goodness, excess, and odd-cycle maximal runs.
-/

@[expose] public section

open scoped BigOperators

namespace DingClutter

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

/-- The finite set of all covers of `H`. -/
def covers (H : Clutter α) : Finset (Finset α) :=
  H.ground.powerset.filter (fun B => H.IsCover B)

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

/-- `H` contains `K` as a proper minor (`(D ∪ C).Nonempty`). -/
def HasProperMinor (H : Clutter α) (K : Clutter β) : Prop :=
  ∃ D C : Finset α, D ⊆ H.ground ∧ C ⊆ H.ground ∧ Disjoint D C ∧ (D ∪ C).Nonempty ∧
    IsIso (H.minor D C) K

/-- An `r`-cover of `H`: `y : α → ℕ` such that `∑ v ∈ e, y v ≥ r` for every `e ∈ H.edges`. -/
def IsRCover (H : Clutter α) (r : ℕ) (y : α → ℕ) : Prop :=
  ∀ e ∈ H.edges, r ≤ ∑ v ∈ e, y v

/-- Extended-natural weighted `r`-cover number `τ_r^{(w)}(H) ∈ ℕ∞`.
On degenerate minors: `H.edges = ∅` gives `0`, and `∅ ∈ H.edges` (for `r ≥ 1`) gives `⊤`. -/
noncomputable def tauWeighted (H : Clutter α) (r : ℕ) (w : α → ℕ) : ENat :=
  ⨅ (y : α → ℕ) (_ : H.IsRCover r y), ((∑ v ∈ H.ground, w v * y v : ℕ) : ENat)

/-- Natural-valued weighted `r`-cover number `τ_r^{(w)}(H)` (exact when `∅ ∉ H.edges`). -/
noncomputable def tauRW (H : Clutter α) (r : ℕ) (w : α → ℕ) : ℕ :=
  (H.tauWeighted r w).toNat

/-- Natural-valued weighted `1`-cover number `τ^{(w)}(H)` (exact when `∅ ∉ H.edges`). -/
noncomputable def tauW (H : Clutter α) (w : α → ℕ) : ℕ :=
  H.tauRW 1 w

/-- Unweighted `r`-cover number `τ_r(H)`. -/
noncomputable def tauR (H : Clutter α) (r : ℕ) : ℕ :=
  H.tauRW r (fun _ => 1)

/-- Unweighted covering number `τ(H) = τ_1(H)`. -/
noncomputable def tau (H : Clutter α) : ℕ :=
  H.tauR 1

/-- `r`-idealness (Definition 2.1): `τ_r^{(w)}(H) = r * τ^{(w)}(H)` in `ℕ∞` for all `w : α → ℕ`. -/
def IsRIdeal (H : Clutter α) (r : ℕ) : Prop :=
  ∀ w : α → ℕ, H.tauWeighted r w = (r : ENat) * H.tauWeighted 1 w

/-- Idealness (Definition 2.1): `r`-ideal for every integer `r ≥ 1`. -/
def IsIdeal (H : Clutter α) : Prop :=
  ∀ r : ℕ, 1 ≤ r → H.IsRIdeal r

/-- Minor-minimal non-`r`-ideal clutter (Definition 2.1). -/
def IsMinorMinimalNonRIdeal (H : Clutter α) (r : ℕ) : Prop :=
  ¬ H.IsRIdeal r ∧
  ∀ D C : Finset α, D ⊆ H.ground → C ⊆ H.ground → Disjoint D C → (D ∪ C).Nonempty →
    (H.minor D C).IsRIdeal r

/-- Minimally non-ideal (`mni`) clutter (Definition 2.1). -/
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

/-- The covering polyhedron `Q(H) ⊆ ℝ^V` (zero outside `H.ground`). -/
def coveringPolyhedron (H : Clutter α) : Set (α → ℝ) :=
  { x | (∀ v ∈ H.ground, 0 ≤ x v) ∧ (∀ v, v ∉ H.ground → x v = 0) ∧
        ∀ e ∈ H.edges, (1 : ℝ) ≤ ∑ v ∈ e, x v }

/-- The integer hull `Q_int(H) = conv{1_B : B ∈ b(H)} + ℝ_{≥ 0}^V` (zero outside `H.ground`). -/
def intCoveringPolyhedron (H : Clutter α) : Set (α → ℝ) :=
  { x | (∀ v, v ∉ H.ground → x v = 0) ∧
        ∃ (t : Finset (Finset α)) (μ : Finset α → ℝ),
          (∀ B ∈ t, H.IsMinCover B ∧ 0 < μ B) ∧
          (∑ B ∈ t, μ B = 1) ∧
          ∀ v ∈ H.ground, (∑ B ∈ t, if v ∈ B then μ B else 0) ≤ x v }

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

/-- Lehman's core property (equation (1)): `Ā B̄ᵀ = J_n + (r₀ s₀ - n) I_n` with `r₀ ≥ 2`,
`s₀ = τ(H) ≥ 2`, `r₀ s₀ > n = |V|`, and `n` minimum-size edges / `n` minimum-size covers. -/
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

/-- Minimum-edge star `E_r(u) = {h ∈ N_r : u ∈ h}`. -/
noncomputable def minEdgeStar (N : Clutter α) (u : α) : Finset (Finset α) :=
  N.minEdges.filter (fun h => u ∈ h)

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

end DingClutter
