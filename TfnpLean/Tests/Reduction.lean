/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.Reduction
public import TfnpLean.Results.ReductionUntimed

/-!
# Tests: reductions, a must-fail case for the correctness clause, identity and composition

A pair of maps that works with one solver only, worked by hand and checked by `decide`,
following `docs/CHECKING.md`. Two toy problems on lists of natural numbers, with positions
counted from `1` as in the hand calculation:

* `maxIndex`: a solution is any position of a maximum.
* `firstMax`: the solution is the first position of a maximum.

The pair is `f x = x`, `g x y = y`: hand the list on unchanged and return the position
that comes back. On the input `[3, 7, 7]` the translated input has the two solutions `2`
and `3`; `g` maps `2` to a solution of the original input and `3` to a non-solution.

* **M1, must fail:** no `Reduction firstMax maxIndex` has these maps. The correctness
  clause asks for every solution of `f x`, and `y = 3` is one that is mapped to a
  non-solution.
* **M1, the mutation:** with "there is a solution `y` of `f x`" in place of "every
  solution `y` of `f x`", the same pair passes on this input, by `y = 2`. The mutated
  clause would accept a pair that fails with a solver returning `3`.

## References

* [DGP09, Section 3.1, pp. 201 to 202].
-/

public section

namespace TfnpLean.Reduction.Tests

/-- The entry of the list `x` at position `i`, positions counted from `1`. -/
abbrev entry (x : List Nat) (i : Nat) : Nat := x.getD (i - 1) 0

/-- `i` is a position of a maximum of `x`: a position of the list whose entry is at least
every entry. -/
abbrev IsMaxPosition (x : List Nat) (i : Nat) : Prop :=
  1 ≤ i ∧ i ≤ x.length ∧ ∀ j, j ≤ x.length → 1 ≤ j → entry x j ≤ entry x i

/-- `i` is the first position of a maximum of `x`: a position of a maximum with every
earlier entry strictly smaller. -/
abbrev IsFirstMaxPosition (x : List Nat) (i : Nat) : Prop :=
  IsMaxPosition x i ∧ ∀ j, j < i → 1 ≤ j → entry x j < entry x i

/-- MAXINDEX: given a list, find any position of a maximum. -/
abbrev maxIndex : SearchProblem where
  Instance := List Nat
  Solution _ := Nat
  IsSolution := IsMaxPosition

/-- FIRSTMAX: given a list, find the first position of a maximum. -/
abbrev firstMax : SearchProblem where
  Instance := List Nat
  Solution _ := Nat
  IsSolution := IsFirstMaxPosition

/-! ### The input `[3, 7, 7]` by hand -/

/-- Position `2` solves MAXINDEX on `[3, 7, 7]`. -/
example : maxIndex.IsSolution [3, 7, 7] 2 := by decide

/-- Position `3` solves MAXINDEX on `[3, 7, 7]` as well. -/
example : maxIndex.IsSolution [3, 7, 7] 3 := by decide

/-- Position `1` does not: `3 < 7`. -/
example : ¬ maxIndex.IsSolution [3, 7, 7] 1 := by decide

/-- Position `2` solves FIRSTMAX on `[3, 7, 7]`. -/
example : firstMax.IsSolution [3, 7, 7] 2 := by decide

/-- Position `3` does not solve FIRSTMAX on `[3, 7, 7]`: position `2` is earlier and holds
the same value. -/
example : ¬ firstMax.IsSolution [3, 7, 7] 3 := by decide

/-! ### M1: the pair that trusts one solver -/

/-- **M1, must fail.** No reduction from FIRSTMAX to MAXINDEX has the maps `f x = x` and
`g x y = y`. Witness: `x = [3, 7, 7]` and `y = 3`. Here `y` solves `f x`, and `g x y = 3`
does not solve `x`. One such `y` is enough, because `correct` speaks about every solution
of `f x`. -/
theorem no_reduction_with_identity_maps :
    ¬ ∃ r : Reduction firstMax maxIndex, r.f = id ∧ r.g = fun _ y => y := by
  rintro ⟨⟨f, g, correct⟩, hf, hg⟩
  subst hf
  have h1 : maxIndex.IsSolution [3, 7, 7] 3 := by decide
  have h2 : ¬ firstMax.IsSolution [3, 7, 7] 3 := by decide
  have h := correct [3, 7, 7] 3 h1
  have hg3 : g [3, 7, 7] 3 = 3 := congrFun (congrFun hg [3, 7, 7]) 3
  rw [hg3] at h
  exact h2 h

/-- **M1, the mutation.** With "there is a solution `y` of `f x`" in place of "every
solution `y` of `f x`", the same pair passes on `x = [3, 7, 7]`, by `y = 2`. The mutated
clause does not see the solution `3`. -/
theorem identity_maps_pass_existential_clause :
    ∃ y, maxIndex.IsSolution (id [3, 7, 7]) y ∧ firstMax.IsSolution [3, 7, 7] y :=
  ⟨2, by decide, by decide⟩

/-! ### Identity and composition

The maps of `Reduction.refl` and `Reduction.trans` are the ones written by hand, and a
small composite is run on `[3, 7, 7]`. -/

/-- The identity reduction hands the input on and returns the solution unchanged. -/
example : (Reduction.refl maxIndex).f [3, 7, 7] = [3, 7, 7] ∧
    (Reduction.refl maxIndex).g [3, 7, 7] 2 = 2 := ⟨rfl, rfl⟩

/-- MAXINDEX reduces to FIRSTMAX with `f x = x` and `g x y = y`: the first position of a
maximum is a position of a maximum. This is the direction opposite to M1. -/
def maxIndexToFirstMax : Reduction maxIndex firstMax where
  f x := x
  g _ y := y
  correct _ _ h := h.1

/-- The maps of a composite are the formulas written by hand: forward first `r`, then
`s`; back first `s`, given the input `r.f x`, then `r`, given the input `x`. -/
example {A B C : SearchProblem} (r : Reduction A B) (s : Reduction B C) (x : A.Instance)
    (z : C.Solution (s.f (r.f x))) :
    (r.trans s).f x = s.f (r.f x) ∧ (r.trans s).g x z = r.g x (s.g (r.f x) z) :=
  ⟨rfl, rfl⟩

/-- The identity on MAXINDEX followed by `maxIndexToFirstMax`, run on `[3, 7, 7]`: the
translated input is `[3, 7, 7]`, its only FIRSTMAX solution `2` comes back as `2`, and `2`
solves MAXINDEX on `[3, 7, 7]`. -/
example :
    let c := (Reduction.refl maxIndex).trans maxIndexToFirstMax
    c.f [3, 7, 7] = [3, 7, 7] ∧ c.g [3, 7, 7] 2 = 2 ∧
      firstMax.IsSolution (c.f [3, 7, 7]) 2 ∧ maxIndex.IsSolution [3, 7, 7] (c.g [3, 7, 7] 2) :=
  ⟨rfl, rfl, by decide, by decide⟩

/-! ### Without a bound on the maps

`Reduction.nonempty_of_isTotal` on the most extreme target: a problem with one input and
no solution at all. -/

/-- A problem with one input and no candidates, so no solution. -/
abbrev noSolution : SearchProblem where
  Instance := Unit
  Solution _ := Empty
  IsSolution _ _ := False

/-- Every total problem reduces to `noSolution`. The translated input never has a
solution, so the correctness condition asks for nothing. -/
example (A : SearchProblem) (hA : A.IsTotal) : Nonempty (Reduction A noSolution) :=
  Reduction.nonempty_of_isTotal hA

end TfnpLean.Reduction.Tests
