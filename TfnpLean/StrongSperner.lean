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
[DFHM24, Section 3.1, Definition 2, p. 10].

Draft in progress: the clauses of the definition are added one by one.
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

end TfnpLean.StrongSperner
