/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.TFNP
public import TfnpLean.Problems
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime

/-!
# PPAD

"Formally, we shall define PPAD as the class of all total search problems polynomial-time
reducible to" End-of-Line [DGP09, Section 3.1, p. 202]. The class is `classOf` applied to
the library's own End-of-Line (`docs/DESIGN.md`, D14), with its inputs written down as bit
strings.

## Main definitions

* `EndOfLine.encoded`: End-of-Line with its encoding.
* `TfnpLean.PPAD`: the total search problems that reduce to it.

## Main statements

* `EndOfLine.complete_PPAD`: End-of-Line is PPAD-complete, given that it is in `TFNP`.
* `PPAD_subset_TFNP`.

Not yet stated as a theorem: End-of-Line with this encoding is in `TFNP`. Totality is
`EndOfLine.problem_isTotal`; open are the two cost conditions (a vertex is short; the
solution condition is checked by evaluating the two circuits in polynomial time).

## Implementation notes

An input, a number of bits `n` with the circuits `S` and `P`, is written down as `n` in
unary and the codes of the two circuits, `P` first (`EndOfLine.encCode`). The code of a
circuit and its encoding are cslib-frontier's (`Cslib.Complexity.CircuitCode`); from
there the library takes polynomial time and how a circuit is written down, and none of
its problems or classes (D27). A candidate, a vertex on `n` bits, is written down as its
list of `n` bits.

## References

* [C. Daskalakis, P. W. Goldberg, C. H. Papadimitriou, *The complexity of computing a Nash
  equilibrium*, SIAM J. Comput. 39(1), 2009, Section 3.1, p. 202][DGP09]
* [C. H. Papadimitriou, *On the complexity of the parity argument and other inefficient
  proofs of existence*, JCSS 48(3), 1994, Section 2][Pap94]
-/

@[expose] public section

namespace TfnpLean

open Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity (CircuitCode)
open Turing.MultiTapeTM (encPair encUnary)

namespace EndOfLine

/-- An input as numbers and codes: the number of bits, the code of the predecessor
circuit, the code of the successor circuit. -/
def toCode (x : Σ n, Instance n) : ℕ × CircuitCode × CircuitCode :=
  (x.1, x.2.P.code, x.2.S.code)

theorem toCode_injective : Function.Injective toCode := by
  rintro ⟨n, S, P, h⟩ ⟨n', S', P', h'⟩ heq
  simp only [toCode, Prod.mk.injEq] at heq
  obtain ⟨rfl, hP, hS⟩ := heq
  obtain rfl := Circuit.code_injective hP
  obtain rfl := Circuit.code_injective hS
  rfl

/-- The encoding of an input as numbers and codes: `n` in unary, then the two circuit
codes. -/
abbrev encCode : (ℕ × CircuitCode × CircuitCode) ↪ List Bool :=
  encPair encUnary (encPair Boolean.encCode Boolean.encCode)

/-- End-of-Line with its encoding: an input is encoded through its code, a vertex as the
list of its bits. -/
def encoded : EncodedProblem where
  toSearchProblem := EndOfLine.problem
  encInstance :=
    (⟨toCode, toCode_injective⟩ : (Σ n, Instance n) ↪ ℕ × CircuitCode × CircuitCode).trans
      encCode
  encSolution _ := ⟨List.ofFn, List.ofFn_injective⟩

end EndOfLine

/-- PPAD [DGP09, Section 3.1, p. 202]: "the class of all total search problems
polynomial-time reducible to" End-of-Line. -/
def PPAD : Set EncodedProblem := classOf EndOfLine.encoded

theorem PPAD_subset_TFNP : PPAD ⊆ TFNP := classOf_subset_TFNP _

/-- End-of-Line is PPAD-complete, given the two cost conditions: its solutions are short
and can be checked in polynomial time. Totality is `EndOfLine.problem_isTotal`. -/
theorem EndOfLine.complete_PPAD (h : EndOfLine.encoded ∈ FNP) :
    Complete PPAD EndOfLine.encoded :=
  complete_classOf_self ⟨h, EndOfLine.problem_isTotal⟩

end TfnpLean
