/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.SearchProblem
public import TfnpLean.EndOfLine
public import TfnpLean.StrongSperner
public import TfnpLean.PureCircuit
public import TfnpLean.GridLines
public import TfnpLean.BimatrixNash
public import TfnpLean.Results.EndOfLineTotal

/-!
# The problems as search problems

Each problem of the library is defined in its own module on its own objects, for a fixed
size: `EndOfLine.Instance n`, `StrongSperner.Instance N M`, `PureCircuit.Instance S n`,
`GridLines.Instance m`.
This module brings each into the shape `TfnpLean.SearchProblem`, the shape reductions are
stated in. An input of the search problem is a size together with an instance of that
size, and its candidates are the candidates of that size (`docs/DESIGN.md`, D25).

## Main definitions

* `EndOfLine.problem`: End-of-Line, inputs on `n` bits for every `n`.
* `StrongSperner.problem`: StrongSperner, inputs on the grid `[M]^N` for every `N ≥ 2`,
  `M ≥ 2`.
* `PureCircuit.problem S`: Pure-Circuit with gate set `S`, inputs on `n` nodes for every
  `n`.
* `GridLines.problem`: lines on a grid, inputs on the grid of side `2^m` for every `m`.

## Main statements

* `EndOfLine.problem_isTotal`: End-of-Line is a total search problem.

## Implementation notes

`N` and `M` are both part of a StrongSperner input. The two regimes of [DFHM24, Remark 3,
p. 11] (`N = 2` with `M` large, `N` large with `M` small) are the same search problem
here; they differ in how the size of an input is counted, which belongs to the layer that
defines running time.

A StrongSperner input has `N ≥ 2` and `M ≥ 2` (D32). With `M = 0` the grid is empty and
there is no candidate, with `N = 1` one point cannot show both signs, and a problem with
such inputs reduces to no total problem.
-/

@[expose] public section

namespace TfnpLean

/-- End-of-Line as a search problem [DGP09, Section 3.1, p. 202]: an input is a number of
bits `n` with an instance on `n` bits, a candidate is a vertex on `n` bits. -/
def EndOfLine.problem : SearchProblem where
  Instance := Σ n, EndOfLine.Instance n
  Solution x := EndOfLine.Vertex x.1
  IsSolution x v := x.2.IsSolution v

/-- End-of-Line is total [DGP09, Section 3.1, p. 202]: every input has a solution. -/
theorem EndOfLine.problem_isTotal : EndOfLine.problem.IsTotal :=
  fun x => x.2.exists_isSolution

/-- StrongSperner as a search problem [DFHM24, Definition 2, p. 10]: an input is a
dimension `N ≥ 2` and a side length `M ≥ 2` with an instance on the grid `[M]^N`, a
candidate is `N` points of that grid. The paper states no range for `N` and `M`; the
smaller sizes are left out because they are trivial or have inputs without a solution
(`docs/DESIGN.md`, D32). -/
def StrongSperner.problem : SearchProblem where
  Instance := {x : Σ N M, StrongSperner.Instance N M // 2 ≤ x.1 ∧ 2 ≤ x.2.1}
  Solution x := StrongSperner.Candidate x.1.1 x.1.2.1
  IsSolution x xs := x.1.2.2.IsSolution xs

/-- Pure-Circuit with gate set `S` as a search problem [DFHM24, Definition 1 and
Corollary 2.2]: an input is a number of nodes `n` with an instance on `n` nodes, a
candidate is an assignment of a value to each node. -/
def PureCircuit.problem (S : Finset PureCircuit.GateType) : SearchProblem where
  Instance := Σ n, PureCircuit.Instance S n
  Solution x := Fin x.1 → PureCircuit.Value
  IsSolution x a := x.2.IsSolution a

/-- Lines on a grid as a search problem (`docs/DESIGN.md`, D33): an input is a number of
bits `m` per coordinate with an instance on the grid of side `2^m`, a candidate is a point
of that grid. -/
def GridLines.problem : SearchProblem where
  Instance := Σ m, GridLines.Instance m
  Solution x := GridLines.Point x.1
  IsSolution x u := x.2.IsSolution u

/-- Bimatrix Nash as a search problem [Pap94, Theorem 8, p. 516]: an input is nonempty
dimensions `m, n > 0` with rational payoff matrices `(A, B)`, a candidate is a pair of
rational strategies `(x, y)` of lengths `m` and `n`, and it is a solution iff it is an exact
mixed Nash equilibrium. -/
def BimatrixNash.problem : SearchProblem where
  Instance := Σ m n, BimatrixNash.Instance m n
  Solution x := BimatrixNash.Candidate x.1 x.2.1
  IsSolution x s := x.2.2.IsSolution s

end TfnpLean
