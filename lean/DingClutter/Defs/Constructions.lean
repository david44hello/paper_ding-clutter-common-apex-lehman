/-
Copyright (c) 2026 Dave Goel. Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import DingClutter.Defs.Core

/-!
# Explicit Clutter Constructions (`J_k`, `H_5`, Circulants `C_m^k`, and `N_r*`)

All explicit constructions live cleanly in `Clutter ℕ` on `Finset.range n` with zero
proof-carrying arguments in their types:
- `Jk k`: degenerate projective plane on `{0, 1, ..., k}` (`k ≥ 2`),
- `H5`: the 5-vertex clutter of Example 3.1,
- `circulant m k`: cyclic `k`-intervals on `ℤ_m`,
- `NStar r`: the all-`r` non-mni Lehman-core clutter `C_n^r ∪ C_{2r+1}^{r+1}(W_{2r+1})` (`r ≥ 3`).
-/

@[expose] public section

namespace DingClutter

/-- Raw edge family of the degenerate projective plane `J_k` on `{0, 1, ..., k}`:
`{0, 1}, ..., {0, k}` together with `{1, ..., k}`. -/
def JkEdges (k : ℕ) : Finset (Finset ℕ) :=
  let leaves := (Finset.range (k + 1)).erase 0
  insert leaves (leaves.image (fun i => ({0, i} : Finset ℕ)))

/-- The degenerate projective plane `J_k` on `{0, 1, ..., k}` (for `k ≥ 2`, `edges = JkEdges k`). -/
def Jk (k : ℕ) : Clutter ℕ :=
  Clutter.ofMinimal (Finset.range (k + 1)) (JkEdges k)

/-- Raw edge family of the 5-vertex clutter `H_5` of Example 3.1 on `{0, 1, 2, 3, 4}`,
identifying `a = 0, b = 1` and `{1, 2, 3}` with `{2, 3, 4}`:
edges `{0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3, 4}`. -/
def H5Edges : Finset (Finset ℕ) :=
  {{0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3, 4}}

/-- The 5-vertex clutter `H_5` of Example 3.1. -/
def H5 : Clutter ℕ :=
  Clutter.ofMinimal (Finset.range 5) H5Edges

/-- Raw edge family of the circulant clutter `C_m^k` on `{0, ..., m - 1}`:
all cyclic `k`-intervals `{(i + t) % m : 0 ≤ t < k}` (`0 ≤ i < m`). -/
def circulantEdges (m k : ℕ) : Finset (Finset ℕ) :=
  (Finset.range m).image (fun i => (Finset.range k).image (fun t => (i + t) % m))

/-- The circulant clutter `C_m^k` on `Finset.range m`. -/
def circulant (m k : ℕ) : Clutter ℕ :=
  Clutter.ofMinimal (Finset.range m) (circulantEdges m k)

/-- The order `n(r) = (r - 1)(2r + 1) = 2r² - r - 1` of `N_r*`. -/
def nStarOrder (r : ℕ) : ℕ :=
  (r - 1) * (2 * r + 1)

/-- The `(2r + 1)`-element arithmetic progression `W_{2r+1} = {(r - 1) j : 0 ≤ j < 2r + 1}`
inside `Finset.range (nStarOrder r)`. -/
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

/-- The kept subset `K(r) = [1 - L, 1 + L] ∪ {2L, 3L, ..., rL} ⊂ ℤ_n` (`L = r - 1`) of
Theorem 3.3(4) exposing the `C_3^2` triangle minor for `r ≥ 4`. -/
def nStarTriangleK (r : ℕ) : Finset ℕ :=
  let n := nStarOrder r
  let L := r - 1
  let arc := (Finset.range (2 * L + 1)).image (fun t => (n + 1 - L + t) % n)
  let tail := (Finset.range (r - 1)).image (fun t => (t + 2) * L)
  arc ∪ tail

end DingClutter
