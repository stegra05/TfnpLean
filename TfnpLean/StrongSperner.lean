/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import Mathlib.Data.Fintype.Pi

/-!
# StrongSperner

The StrongSperner problem of Deligkas, Fearnley, Hollender and Melissourgos
[DFHM24, Section 3.1, Definition 2, p. 10]: a labelling `λ : [M]^N → {-1,+1}^N` such
that for every `i`, `x_i = 1` implies `[λ(x)]_i = +1` and `x_i = M` implies
`[λ(x)]_i = -1`; find points `x^(1), ..., x^(N)` that are pairwise within `ℓ∞`-distance
`1` and whose labels cover all labels: for all `i` and all signs `ℓ` some `x^(j)` has
`[λ(x^(j))]_i = ℓ`.

## Main definitions

* `StrongSperner.Point`, `StrongSperner.Label`, `StrongSperner.Labelling`: the grid
  `[M]^N`, the labels `{-1,+1}^N` and the labellings.
* `StrongSperner.BoundaryLow`, `StrongSperner.BoundaryHigh`: the two boundary conditions.
* `StrongSperner.Candidate`: `N` points of the grid.
* `StrongSperner.Close`, `StrongSperner.Cover`: the two conditions on a solution.
* `StrongSperner.Instance`: a labelling with both boundary conditions.
* `StrongSperner.Instance.IsSolution`: the solution condition of an instance.

## Implementation notes

Coordinate values are `0, ..., M - 1` where the paper has `1, ..., M`, coordinates and
points are numbered from `0`, and the signs `+1`, `-1` are `true`, `false`
(`docs/DESIGN.md`, D23). The labelling of an instance is a function. The paper gives it
by a Boolean circuit and leaves open how a point is encoded in bits; that encoding
separates the problem with `N = 2` and large `M` from the problem with large `N` and
small `M` [DFHM24, Remark 3, p. 11], so it is added with the layer that defines input
size, not here (D23). The boundary conditions are proof fields of the instance, as the
condition on `0^n` is for End-of-Line (D18).

## References

* [A. Deligkas, J. Fearnley, A. Hollender, T. Melissourgos, *Pure-Circuit: Tight
  Inapproximability for PPAD*, J. ACM 71(5), 2024, Section 3.1, Definition 2 and
  Remark 3][DFHM24]; page numbers from arXiv:2209.15149.
-/

@[expose] public section

namespace TfnpLean.StrongSperner

/-- A point of the grid `[M]^N` [DFHM24, Definition 2, p. 10]: `N` coordinates, each one of
`M` values. The paper counts the values `1, ..., M`; here they are `0, ..., M - 1`, so the
paper's `x_i = 1` is `x i = 0` and the paper's `x_i = M` is `x i = M - 1`. -/
abbrev Point (N M : ℕ) := Fin N → Fin M

/-- A label, an element of `{-1,+1}^N` [DFHM24, Definition 2, p. 10]: one sign per
coordinate. The sign `+1` is `true` and the sign `-1` is `false`. The paper's `[ℓ]_i`,
the `i`-th sign of the label `ℓ`, is `ℓ i`. -/
abbrev Label (N : ℕ) := Fin N → Bool

/-- A labelling `λ : [M]^N → {-1,+1}^N` [DFHM24, Definition 2, p. 10]: a label for every
point of the grid. The paper's `[λ(x)]_i` is `lam x i`. -/
abbrev Labelling (N M : ℕ) := Point N M → Label N

/-- The first boundary condition [DFHM24, Definition 2, p. 10]: for every `i`, if
`x_i = 1` then `[λ(x)]_i = +1`. With values counted from `0`, the paper's `x_i = 1` is
`x i = 0`. -/
def BoundaryLow (lam : Labelling N M) : Prop :=
  ∀ (x : Point N M) (i : Fin N), (x i).val = 0 → lam x i = true

instance (lam : Labelling N M) : Decidable (BoundaryLow lam) :=
  inferInstanceAs (Decidable (∀ _ _, _ → _))

/-- The second boundary condition [DFHM24, Definition 2, p. 10]: for every `i`, if
`x_i = M` then `[λ(x)]_i = -1`. With values counted from `0`, the paper's `x_i = M` is
`x i = M - 1`. -/
def BoundaryHigh (lam : Labelling N M) : Prop :=
  ∀ (x : Point N M) (i : Fin N), (x i).val = M - 1 → lam x i = false

instance (lam : Labelling N M) : Decidable (BoundaryHigh lam) :=
  inferInstanceAs (Decidable (∀ _ _, _ → _))

/-- A candidate solution [DFHM24, Definition 2, p. 10]: the paper's points
`x^(1), ..., x^(N) ∈ [M]^N`, as many points as there are coordinates. The points need not
be distinct ("there is no requirement on them being distinct", p. 10). The paper's
`x^(j)` is `xs j`, with `j` counted from `0`. -/
abbrev Candidate (N M : ℕ) := Fin N → Point N M

/-- The points of a candidate are pairwise within `ℓ∞`-distance `1`
[DFHM24, Definition 2, p. 10]: `‖x^(j) - x^(k)‖∞ ≤ 1` for all `j`, `k`. The maximum norm
is at most `1` exactly when every coordinate differs by at most `1`. Because `j` and `k`
range over all pairs in both orders, the one inequality `a ≤ b + 1` states `|a - b| ≤ 1`
without subtraction. -/
def Close (xs : Candidate N M) : Prop :=
  ∀ (j k : Fin N) (i : Fin N), (xs j i).val ≤ (xs k i).val + 1

instance (xs : Candidate N M) : Decidable (Close xs) :=
  inferInstanceAs (Decidable (∀ _ _ _, _ ≤ _))

/-- The labels of the points of a candidate cover all labels [DFHM24, Definition 2,
p. 10]: for all `i` and all signs `ℓ` there is `j` with `[λ(x^(j))]_i = ℓ`. This is a
condition per coordinate and sign, not the demand that all `2^N` labels occur. -/
def Cover (lam : Labelling N M) (xs : Candidate N M) : Prop :=
  ∀ (i : Fin N) (l : Bool), ∃ j, lam (xs j) i = l

instance (lam : Labelling N M) (xs : Candidate N M) : Decidable (Cover lam xs) :=
  inferInstanceAs (Decidable (∀ _ _, ∃ _, _))

/-- A StrongSperner instance [DFHM24, Definition 2, p. 10]: a labelling
`λ : [M]^N → {-1,+1}^N` satisfying both boundary conditions. The labelling is a function
here; the circuit that computes it is added with the layer that defines input size
(`docs/DESIGN.md`, D23). -/
structure Instance (N M : ℕ) where
  /-- The labelling `λ`. -/
  lam : Labelling N M
  /-- For every `i`: if `x_i = 1` then `[λ(x)]_i = +1`. -/
  low : BoundaryLow lam
  /-- For every `i`: if `x_i = M` then `[λ(x)]_i = -1`. -/
  high : BoundaryHigh lam

/-- `xs` is a solution of the instance [DFHM24, Definition 2, p. 10]: its points are
pairwise within `ℓ∞`-distance `1` and their labels cover all labels. -/
def Instance.IsSolution (I : Instance N M) (xs : Candidate N M) : Prop :=
  Close xs ∧ Cover I.lam xs

instance (I : Instance N M) (xs : Candidate N M) : Decidable (I.IsSolution xs) :=
  inferInstanceAs (Decidable (_ ∧ _))

end TfnpLean.StrongSperner
