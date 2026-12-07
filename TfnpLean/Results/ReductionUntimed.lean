/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.Reduction

/-!
# Result: without a bound on the maps, every total problem reduces to every problem

`TfnpLean.Reduction` carries the pair `f`, `g` and its correctness condition, and no
running time (`docs/DESIGN.md`, D24). This file states what that leaves open: if `A` is
total and `B` has at least one input, a reduction from `A` to `B` exists. The statement
"there is a reduction from `A` to `B`" therefore compares nothing as long as the maps may
be arbitrary functions; the comparison of [DGP09, Section 3.1, p. 202] comes from asking
that `f` and `g` are polynomial-time computable.

## Main statements

* `Reduction.nonempty_of_isTotal`: a total problem reduces to every problem with an input.

## Implementation notes

The forward map sends every input to one fixed input of `B`. The back-map ignores the
solution it is handed and returns a solution of the original input, which exists because
`A` is total. No solution of `B` is used, so `B` need not be total: where the translated
input has no solution, the correctness condition asks for nothing.

The back-map is where the work is hidden: it solves `A` by itself. It is obtained by
choice from the existence statement and is not a computable function.

## References

* [C. Daskalakis, P. W. Goldberg, C. H. Papadimitriou, *The complexity of computing a Nash
  equilibrium*, SIAM J. Comput. 39(1), 2009, Section 3.1][DGP09]
-/

@[expose] public section

namespace TfnpLean.Reduction

variable {A B : SearchProblem}

/-- If `A` is total and `B` has at least one input, there is a reduction from `A` to `B`:
`f` is constant and `g x y` is a solution of `x` chosen without looking at `y`. With
arbitrary maps, reducibility between total problems says nothing. -/
theorem nonempty_of_isTotal (hA : A.IsTotal) [Nonempty B.Instance] :
    Nonempty (Reduction A B) :=
  ⟨{ f := fun _ => Classical.ofNonempty
     g := fun x _ => (hA x).choose
     correct := fun x _ _ => (hA x).choose_spec }⟩

end TfnpLean.Reduction
