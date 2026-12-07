/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.PolyTime
public import TfnpLean.Problems
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime

/-!
# Lines on a grid as an encoded problem

Lines on a grid (`TfnpLean.GridLines`) with its inputs and candidates written down as bit
strings, the way End-of-Line is written down (`TfnpLean.PPAD`, D27).

## Main definitions

* `GridLines.encoded`: lines on a grid with its encoding.

## Implementation notes

An input, a number of bits `m` per coordinate with the circuits `S'` and `P'`, is written
down as `m` in unary and the codes of the two circuits, `P'` first. A candidate, a point
of the grid of side `2^m`, is written down as its `m + m` bits
(`GridLines.pointBits`): the bits of the first coordinate, lowest first, then the bits of
the second coordinate.
-/

@[expose] public section

namespace TfnpLean.GridLines

open Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity (CircuitCode)
open Turing.MultiTapeTM (encPair encUnary)

/-- An input as numbers and codes: the number of bits per coordinate, the code of the
predecessor circuit, the code of the successor circuit. -/
def toCode (x : Σ m, Instance m) : ℕ × CircuitCode × CircuitCode :=
  (x.1, x.2.P.code, x.2.S.code)

theorem toCode_injective : Function.Injective toCode := by
  rintro ⟨m, S, P, h⟩ ⟨m', S', P', h'⟩ heq
  simp only [toCode, Prod.mk.injEq] at heq
  obtain ⟨rfl, hP, hS⟩ := heq
  obtain rfl := Circuit.code_injective hP
  obtain rfl := Circuit.code_injective hS
  rfl

/-- The encoding of an input as numbers and codes: `m` in unary, then the two circuit
codes. -/
abbrev encCode : (ℕ × CircuitCode × CircuitCode) ↪ List Bool :=
  encPair encUnary (encPair Boolean.encCode Boolean.encCode)

/-- Lines on a grid with its encoding: an input is encoded through its code, a point as
the list of its bits. -/
def encoded : EncodedProblem where
  toSearchProblem := GridLines.problem
  encInstance :=
    (⟨toCode, toCode_injective⟩ : (Σ m, Instance m) ↪ ℕ × CircuitCode × CircuitCode).trans
      encCode
  encSolution _ :=
    ⟨fun u => List.ofFn (pointBits u), fun _ _ h => pointBits_injective (List.ofFn_injective h)⟩

end TfnpLean.GridLines
