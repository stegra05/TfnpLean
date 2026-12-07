/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.SearchProblem

/-!
# Reductions between search problems

A reduction from a search problem `A` to a search problem `B` in the sense of Daskalakis,
Goldberg and Papadimitriou [DGP09, Section 3.1, pp. 201 to 202]: a pair of maps `f`, `g`,
where `f` turns an input of `A` into an input of `B` and `g` turns a solution of the
translated input back into a solution of the original input.

## Main definitions

* `TfnpLean.Reduction`: the pair `f`, `g` with its correctness condition.
* `TfnpLean.Reduction.refl`: the identity reduction from a problem to itself.
* `TfnpLean.Reduction.trans`: the composite of a reduction from `A` to `B` and a reduction
  from `B` to `C`.

## Implementation notes

The back-map `g` receives the original input next to the solution, as in Papadimitriou's
definition [Pap94, Section 2] ("`g (x, y)` is a legal output of problem `A` on input `x`")
and in Johnson, Papadimitriou and Yannakakis [JPY88] ("`g` maps (solution of `f(x)`, `x`)
pairs to solutions of `x`"). In [DGP09] it receives the solution only, `g(y)`; that form
is the special case of a back-map that ignores its first argument (`docs/DESIGN.md`, D24).

The paper's reduction is between total problems and its maps are polynomial-time
computable. Neither is part of this structure: totality is a property of the problems
(`TfnpLean.SearchProblem.IsTotal`), and running time is a layer on top (D24).

## References

* [C. Daskalakis, P. W. Goldberg, C. H. Papadimitriou, *The complexity of computing a Nash
  equilibrium*, SIAM J. Comput. 39(1), 2009, Section 3.1][DGP09]
* [C. H. Papadimitriou, *On the complexity of the parity argument and other inefficient
  proofs of existence*, JCSS 48(3), 1994, Section 2][Pap94]
* [D. S. Johnson, C. H. Papadimitriou, M. Yannakakis, *How easy is local search?*, JCSS
  37(1), 1988][JPY88]
-/

@[expose] public section

namespace TfnpLean

/-- A reduction from `A` to `B` [DGP09, Section 3.1, pp. 201 to 202]: "a pair `f`, `g`
of [...] functions such that, for every input `x` of `S`, `f(x)` is an input of `T`, and
furthermore for every `y ∈ T_f(x)`, `g(y) ∈ S_x`". -/
structure Reduction (A B : SearchProblem) where
  /-- The forward map: an input of `A` becomes an input of `B`. -/
  f : A.Instance → B.Instance
  /-- The back-map: the original input `x` and a candidate for the translated input `f x`
  give a candidate for `x`. It sees the input, as in [Pap94, Section 2]; [DGP09] writes
  `g(y)`. Because candidates depend on the input (D25), the type of `y` names `f x`. -/
  g : (x : A.Instance) → B.Solution (f x) → A.Solution x
  /-- Correctness [DGP09, Section 3.1, p. 202]: "for every `y ∈ T_f(x)`, `g(y) ∈ S_x`".
  Every solution of the translated input is mapped back to a solution of the original
  input: every input, and every solution of `f x`, not one chosen solution. -/
  correct : ∀ x y, B.IsSolution (f x) y → A.IsSolution x (g x y)

namespace Reduction

variable {A B C : SearchProblem}

/-- The identity reduction from `A` to itself: `f x = x` and `g x y = y`. The input is
handed on unchanged and the solution that comes back is returned unchanged. -/
protected def refl (A : SearchProblem) : Reduction A A where
  f x := x
  g _ y := y
  correct _ _ h := h

/-- The composite of a reduction `r` from `A` to `B` and a reduction `s` from `B` to `C`:
a reduction from `A` to `C`.

* Forward: `f x = s.f (r.f x)`, first `r`, then `s`.
* Back: `g x z = r.g x (s.g (r.f x) z)`, first `s`, then `r`. The solution `z` solves the
  input `s.f (r.f x)` of `C`. The back-map of `s` turns it into a solution of the input
  `r.f x` of `B`, and for that it is given `r.f x`, the input of `B` that `r` produced.
  The back-map of `r` turns the result into a solution of `x` and is given `x`.

Correctness is the two correctness conditions one after the other. -/
protected def trans (r : Reduction A B) (s : Reduction B C) : Reduction A C where
  f x := s.f (r.f x)
  g x z := r.g x (s.g (r.f x) z)
  correct x z h := r.correct x (s.g (r.f x) z) (s.correct (r.f x) z h)

/-- Totality travels backwards along a reduction: if `A` reduces to `B` and `B` is total,
then `A` is total. A solution of `x` is the back-map applied to a solution of `f x`. -/
theorem isTotal (r : Reduction A B) (hB : B.IsTotal) : A.IsTotal := fun x =>
  let ⟨y, hy⟩ := hB (r.f x)
  ⟨r.g x y, r.correct x y hy⟩

end Reduction

end TfnpLean
