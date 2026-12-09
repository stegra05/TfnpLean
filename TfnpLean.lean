/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.PureCircuit
public import TfnpLean.EndOfLine
public import TfnpLean.StrongSperner
public import TfnpLean.GridLines
public import TfnpLean.SearchProblem
public import TfnpLean.Reduction
public import TfnpLean.Problems
public import TfnpLean.PolyTime
public import TfnpLean.TFNP
public import TfnpLean.PPAD
public import TfnpLean.PureCircuitEncoded
public import TfnpLean.StrongSpernerEncoded
public import TfnpLean.GridLinesEncoded
public import TfnpLean.Results.EndOfLineTotal
public import TfnpLean.Results.ReductionUntimed
public import TfnpLean.Results.PureCircuitVariants
public import TfnpLean.Results.PureCircuitVariantsPolyTime
public import TfnpLean.Results.GridDrawing
public import TfnpLean.Results.GridLinesDegree
public import TfnpLean.Results.EndOfLineToGridLines
public import TfnpLean.Results.EndOfLineToGridLinesPolyTime
public import TfnpLean.Results.ThreeLaneLabelling
public import TfnpLean.Results.GridLinesToStrongSperner
public import TfnpLean.Results.GridLinesToStrongSpernerPolyTime
public import TfnpLean.Tests.PureCircuit
public import TfnpLean.Tests.EndOfLine
public import TfnpLean.Tests.StrongSperner
public import TfnpLean.Tests.Reduction
public import TfnpLean.Tests.Problems
public import TfnpLean.Tests.PureCircuitVariants
public import TfnpLean.Tests.PureCircuitEncoded
public import TfnpLean.Tests.StrongSpernerEncoded
public import TfnpLean.Tests.GridLines
public import TfnpLean.Tests.EndOfLineToGridLines
public import TfnpLean.Tests.GridLinesToStrongSperner

/-!
# TfnpLean

A Lean 4 library of verified definitions and theorem statements for total search
problems: TFNP, PPAD, PLS and their canonical problems Pure-Circuit, End-of-Line and
Localopt, built on CSLib and Mathlib.

The library is built in layers. Written so far:

* Problems: `TfnpLean.PureCircuit` (Pure-Circuit and the gates of its variants),
  `TfnpLean.EndOfLine`, `TfnpLean.StrongSperner` and `TfnpLean.GridLines` (lines on a
  grid, the problem between End-of-Line and StrongSperner in two dimensions, D33). A
  problem module depends on Mathlib and CSLib only, not on the frame below.
* Frame: `TfnpLean.SearchProblem`, the shape every problem is brought into for reductions,
  `TfnpLean.Reduction` (D24), and `TfnpLean.Problems`, the problems in that shape
  (D25). In progress.
* Running time: `TfnpLean.PolyTime` (problems with an encoding, polynomial-time
  reductions, D27), `TfnpLean.TFNP` (FNP, TFNP, the class of a problem, hard and
  complete), `TfnpLean.PPAD` (PPAD from the encoded End-of-Line, D14) and
  `TfnpLean.PureCircuitEncoded` (Pure-Circuit written down as a list of gates, D28) and
  `TfnpLean.StrongSpernerEncoded` (StrongSperner given by a circuit, with `M` in binary
  and in unary, D29) and `TfnpLean.GridLinesEncoded` (lines on a grid written down, D33).
  Polynomial time and the encoders are cslib-frontier's (D5).
* Results: `TfnpLean.Results.EndOfLineTotal`, the statements that test the End-of-Line
  definition (its graph reading, totality), and `TfnpLean.Results.ReductionUntimed`
  (without a bound on the maps, every total problem reduces to every problem), and
  `TfnpLean.Results.PureCircuitVariants` (NOR replaced by OR and NOT, the first case of
  [DFHM24, Corollary 2.2], as a reduction), and
  `TfnpLean.Results.PureCircuitVariantsPolyTime` (the same reduction in polynomial time),
  and the reduction from End-of-Line to lines on a grid [DFHM24, Remark 3; CD06]:
  `TfnpLean.Results.GridDrawing` (the drawing of a graph on the grid),
  `TfnpLean.Results.GridLinesDegree` (a leaf has exactly one of its two edges),
  `TfnpLean.Results.EndOfLineToGridLines` (correctness) and
  `TfnpLean.Results.EndOfLineToGridLinesPolyTime` (circuits and polynomial time), and the
  reduction from lines on a grid to StrongSperner with `N = 2` [DFHM24, Remark 3; CD06]:
  `TfnpLean.Results.ThreeLaneLabelling` (the three-lane painting and window/corner checks),
  `TfnpLean.Results.GridLinesToStrongSperner` (correctness) and
  `TfnpLean.Results.GridLinesToStrongSpernerPolyTime` (circuit compilation and polynomial
  time).
* Tests: `TfnpLean.Tests`, the examples and must-fail cases from `docs/CHECKING.md`.

Planned (`docs/PLANNED.md`): End-of-Line in FNP; the remaining
reductions between the problems; PLS from Localopt. A module is created when its first
declaration exists.
-/
