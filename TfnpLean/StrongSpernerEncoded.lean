/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.PolyTime
public import TfnpLean.Problems
public import Mathlib.Data.Nat.Log
public import Mathlib.Logic.Equiv.Fin.Basic
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# StrongSperner as an encoded problem

StrongSperner with its labelling given by a Boolean circuit, as in the paper ("Input: A
Boolean circuit computing a labeling", [DFHM24, Definition 2, p. 10]), and written down as
a bit string in two ways (`docs/DESIGN.md`, D23, D27, D29).

`TfnpLean.StrongSperner.Instance` has the labelling as a function. A function on the grid
`[M]^N` can only be written down as a table with `M ^ N` rows. The input that is written
down is therefore a circuit, and the labelling is what the circuit computes on the bits of
a point.

The two ways of writing `M` down are two problems [DFHM24, Theorem 3.1 and Remark 3,
pp. 10 to 11]: with `M` in binary the grid may be exponentially large in the input
(`N = 2` with large `M`, the target of the reduction from End-of-Line); with `M` in unary
it is polynomially large (the source of the reduction to Pure-Circuit, Section 3.2).

## Main definitions

* `StrongSperner.width M`, `StrongSperner.pointBits`: a point as bits.
* `StrongSperner.CircuitInstance N M`: a circuit whose labelling satisfies the boundary
  conditions.
* `StrongSperner.circuitProblem`: StrongSperner on these inputs, as a search problem.
* `StrongSperner.encodedBinary`, `StrongSperner.encodedUnary`: the same with `M` and the
  coordinates of a candidate written in binary, and in unary.

## Main statements

* `StrongSperner.pointBits_injective`: different points are written differently, so every
  labelling of the grid is the labelling of some function on bits.
* `StrongSperner.circuitToFunction`: the problem on circuits reduces to the problem on
  functions, with the identity as back-map.

## Implementation notes

A coordinate, a number below `M`, takes `width M` bits, the least number `b` with
`M ≤ 2 ^ b`. A point is the bits of its coordinates, coordinate `0` first, each lowest bit
first: bit `j` of coordinate `i` is input `i * width M + j` of the circuit. The circuit is
asked only at the bits of points; what it computes on other inputs plays no role.

The boundary conditions are part of an input, as "`P(0^n) = 0^n ≠ S(0^n)`" is part of an
End-of-Line input (D18): the paper says "satisfying the following boundary conditions".

`N` is in unary in both problems: the circuit has `N` outputs, so its code is at least
`N` long anyway.

## References

* [A. Deligkas, J. Fearnley, A. Hollender, T. Melissourgos, *Pure-Circuit: Tight
  Inapproximability for PPAD*, J. ACM 71(5), 2024, Definition 2, Theorem 3.1,
  Remark 3][DFHM24]
-/

@[expose] public section

namespace TfnpLean.StrongSperner

open Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity (CircuitCode)
open Turing.MultiTapeTM (encPair encUnary encNat encList)

variable {N M : ℕ}

/-! ### Points as bits -/

/-- The number of bits of a coordinate: the least `b` with `M ≤ 2 ^ b`. -/
def width (M : ℕ) : ℕ := Nat.clog 2 M

theorem le_two_pow_width (M : ℕ) : M ≤ 2 ^ width M := Nat.le_pow_clog one_lt_two M

/-- A point as bits: input `i * width M + j` is bit `j`, lowest first, of coordinate `i`. -/
def pointBits (x : Point N M) : Fin (N * width M) → Bool := fun k =>
  (x (finProdFinEquiv.symm k).1).val.testBit (finProdFinEquiv.symm k).2

/-- Different points are written differently. -/
theorem pointBits_injective : Function.Injective (pointBits (N := N) (M := M)) := by
  intro x y h
  funext i
  refine Fin.ext (Nat.eq_of_testBit_eq fun j => ?_)
  by_cases hj : j < width M
  · have := congrFun h (finProdFinEquiv (i, ⟨j, hj⟩))
    simpa only [pointBits, Equiv.symm_apply_apply] using this
  · have hpow : M ≤ 2 ^ j :=
      (le_two_pow_width M).trans (Nat.pow_le_pow_right two_pos (Nat.le_of_not_lt hj))
    rw [Nat.testBit_lt_two_pow ((x i).isLt.trans_le hpow),
      Nat.testBit_lt_two_pow ((y i).isLt.trans_le hpow)]

/-! ### Inputs as circuits -/

/-- A circuit for a labelling of `[M]^N`: its inputs are the bits of a point, its `N`
outputs are the signs of the label. -/
abbrev LabelCircuit (N M : ℕ) := Circuit Boolean.signature (N * width M) N

/-- The labelling a circuit computes: the label of a point is the output of the circuit on
the bits of the point. -/
def labelling (C : LabelCircuit N M) : Labelling N M := fun x =>
  C.eval Boolean.interpretation (pointBits x)

/-- A StrongSperner instance as it is written down [DFHM24, Definition 2, p. 10]: "a
Boolean circuit computing a labeling `λ : [M]^N → {-1,+1}^N` satisfying the following
boundary conditions". -/
structure CircuitInstance (N M : ℕ) where
  /-- The circuit. -/
  circuit : LabelCircuit N M
  /-- For every `i`: if `x_i = 1` then `[λ(x)]_i = +1`. -/
  low : BoundaryLow (labelling circuit)
  /-- For every `i`: if `x_i = M` then `[λ(x)]_i = -1`. -/
  high : BoundaryHigh (labelling circuit)

/-- The instance a circuit stands for: the labelling it computes. -/
def CircuitInstance.toInstance (I : CircuitInstance N M) : Instance N M :=
  ⟨labelling I.circuit, I.low, I.high⟩

/-- StrongSperner on inputs given by circuits [DFHM24, Definition 2, p. 10]: an input is a
dimension `N`, a side length `M` and a circuit, a candidate is `N` points of the grid, and
it is a solution if it is one for the labelling the circuit computes. -/
def circuitProblem : SearchProblem where
  Instance := Σ N M, CircuitInstance N M
  Solution x := Candidate x.1 x.2.1
  IsSolution x xs := x.2.2.toInstance.IsSolution xs

/-- From circuits to functions: forget the circuit, keep its labelling. -/
def circuitToFunction : Reduction circuitProblem problem where
  f x := ⟨x.1, x.2.1, x.2.2.toInstance⟩
  g _ xs := xs
  correct _ _ h := h

/-! ### Inputs and candidates as numbers and codes -/

/-- An input as numbers and a code: `N`, `M` and the code of the circuit. -/
def toCode (x : Σ N M, CircuitInstance N M) : ℕ × ℕ × CircuitCode :=
  (x.1, x.2.1, x.2.2.circuit.code)

theorem toCode_injective : Function.Injective toCode := by
  rintro ⟨N, M, C, h₁, h₂⟩ ⟨N', M', C', h₁', h₂'⟩ h
  simp only [toCode, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, hC⟩ := h
  obtain rfl := Circuit.code_injective hC
  rfl

/-- A candidate as numbers: the list of its `N` points, each the list of its `N`
coordinates. -/
def coords (xs : Candidate N M) : List (List ℕ) :=
  List.ofFn fun j => List.ofFn fun i => (xs j i).val

theorem coords_injective : Function.Injective (coords (N := N) (M := M)) := by
  intro xs ys h
  funext j i
  exact Fin.ext (congrFun (List.ofFn_injective (congrFun (List.ofFn_injective h) j)) i)

/-! ### The two encoded problems -/

/-- StrongSperner with `M` in binary: an input is written down as `N` in unary, `M` in
binary and the code of the circuit; a candidate as its coordinates in binary. The grid may
be exponentially large in the length of the input. -/
def encodedBinary : EncodedProblem where
  toSearchProblem := circuitProblem
  encInstance :=
    (⟨toCode, toCode_injective⟩ : (Σ N M, CircuitInstance N M) ↪ ℕ × ℕ × CircuitCode).trans
      (encPair encUnary (encPair encNat Boolean.encCode))
  encSolution _ :=
    (⟨coords, coords_injective⟩ : _ ↪ List (List ℕ)).trans (encList (encList encNat))

/-- StrongSperner with `M` in unary [DFHM24, Theorem 3.1, p. 10]: an input is written down
as `N` and `M` in unary and the code of the circuit; a candidate as its coordinates in
unary. The grid side is at most the length of the input. -/
def encodedUnary : EncodedProblem where
  toSearchProblem := circuitProblem
  encInstance :=
    (⟨toCode, toCode_injective⟩ : (Σ N M, CircuitInstance N M) ↪ ℕ × ℕ × CircuitCode).trans
      (encPair encUnary (encPair encUnary Boolean.encCode))
  encSolution _ :=
    (⟨coords, coords_injective⟩ : _ ↪ List (List ℕ)).trans (encList (encList encUnary))

end TfnpLean.StrongSperner
