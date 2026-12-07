/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

/-!
# Search problems

A search problem in the sense of Daskalakis, Goldberg and Papadimitriou
[DGP09, Section 3.1, p. 201]: a set of inputs `I_S` and, for each input `x`, a set of
solutions `S_x`.

## Main definitions

* `TfnpLean.SearchProblem`: the inputs, for each input its candidates for a solution, and
  the relation `y ∈ S_x`.
* `TfnpLean.SearchProblem.IsTotal`: every input has a solution.

## Implementation notes

The paper's inputs and solutions are strings over an alphabet. Here they are types, so
that a problem is stated on its own objects (a vertex, a candidate of grid points); the
strings enter with the layer that defines running time, as encodings of these types. The
two cost conditions of the paper (solutions of length `|x|^k`, membership in `S_x`
decidable in polynomial time) belong to that layer as well and are not part of this
structure (`docs/DESIGN.md`, D24).

The candidates depend on the input: `Solution x` is the type of candidates for the input
`x`. In the paper all solutions are strings and a string of the wrong length is not in
`S_x`. Here a problem with inputs of every size (End-of-Line on `n` bits for every `n`)
gives an input on `n` bits the `n`-bit vertices as candidates, and a candidate of another
size cannot be written down (`docs/DESIGN.md`, D25).

## References

* [C. Daskalakis, P. W. Goldberg, C. H. Papadimitriou, *The complexity of computing a Nash
  equilibrium*, SIAM J. Comput. 39(1), 2009, Section 3.1][DGP09]
-/

@[expose] public section

namespace TfnpLean

/-- A search problem [DGP09, Section 3.1, p. 201]: "a set of inputs `I_S` [...] such that
for each `x ∈ I_S` there is an associated set of solutions `S_x`". -/
structure SearchProblem where
  /-- The inputs `I_S`. -/
  Instance : Type
  /-- The candidates for a solution of the input `x`. The paper's candidates are strings;
  `S_x` is the set of those that solve `x`. Here the type of candidates may depend on the
  input (D25). -/
  Solution : Instance → Type
  /-- `IsSolution x y` is the paper's `y ∈ S_x`: the candidate `y` solves the input `x`. -/
  IsSolution : (x : Instance) → Solution x → Prop

/-- A search problem is total [DGP09, Section 3.1, p. 201]: "if `S_x ≠ ∅` for all
`x ∈ I_S`". Every input has at least one solution; different inputs may have different
ones. -/
def SearchProblem.IsTotal (A : SearchProblem) : Prop :=
  ∀ x, ∃ y, A.IsSolution x y

end TfnpLean
