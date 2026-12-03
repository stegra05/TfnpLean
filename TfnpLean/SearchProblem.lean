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

* `TfnpLean.SearchProblem`: the inputs, the candidates for a solution, and the relation
  `y ∈ S_x`.

## Implementation notes

The paper's inputs and solutions are strings over an alphabet. Here they are types, so
that a problem is stated on its own objects (a vertex, a candidate of grid points); the
strings enter with the layer that defines running time, as encodings of these types. The
two cost conditions of the paper (solutions of length `|x|^k`, membership in `S_x`
decidable in polynomial time) belong to that layer as well and are not part of this
structure (`docs/DESIGN.md`, D24).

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
  /-- The candidates for a solution. The paper's candidates are strings; `S_x` is the set of
  those that solve `x`. -/
  Solution : Type
  /-- `IsSolution x y` is the paper's `y ∈ S_x`: the candidate `y` solves the input `x`. -/
  IsSolution : Instance → Solution → Prop

end TfnpLean
