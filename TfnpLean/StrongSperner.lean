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

end TfnpLean.StrongSperner
