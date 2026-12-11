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
public import TfnpLean.BimatrixNash
public import TfnpLean.BimatrixNashEncoded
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
public import TfnpLean.Results.SnakeEmbedding
public import TfnpLean.Results.SnakeEmbeddingPolyTime
public import TfnpLean.Results.PureCircuitRichToNor
public import TfnpLean.Results.StrongSpernerToPureCircuit
public import TfnpLean.Results.StrongSpernerToPureCircuitPolyTime
public import TfnpLean.Results.PureCircuitPPADHard
public import TfnpLean.Results.EndOfLineFNP
public import TfnpLean.Results.PureCircuitFNP
public import TfnpLean.Results.BimatrixNashFNP
public import TfnpLean.Results.PureCircuitToBimatrix
public import TfnpLean.Results.PureCircuitToBimatrixPolyTime
public import TfnpLean.Results.LemkeHowsonGraph
public import TfnpLean.Results.ShapleyOrientation
public import TfnpLean.Results.LemkeHowsonPolytope
public import TfnpLean.Results.BimatrixNashToEndOfLinePolyTime
public import TfnpLean.Results.PureCircuitInPPAD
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
public import TfnpLean.Tests.SnakeEmbedding
public import TfnpLean.Tests.StrongSpernerToPureCircuit
public import TfnpLean.Tests.BimatrixNash
public import TfnpLean.Tests.PureCircuitToBimatrix
public import TfnpLean.Tests.LemkeHowson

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
  time), and the snake embedding from StrongSperner with `N = 2` and `M` in binary to
  StrongSperner with `M = 6` in unary [DFHM24, Remark 3; CDT09, §7; DFHM22a, §4.2]:
  `TfnpLean.Results.SnakeEmbedding` (0-indexed fold map, schedule, square property,
  1-dimensional fold chain and back-map correctness) and
  `TfnpLean.Results.SnakeEmbeddingPolyTime` (circuit compilation and polynomial time), and
  the reduction from StrongSperner with `M` in unary to Pure-Circuit [DFHM24, Section 3.2]:
  `TfnpLean.Results.PureCircuitRichToNor` (`{PURIFY, COPY, NOT, OR, AND}` to
  `{NOR, PURIFY}` in polynomial time), `TfnpLean.Results.StrongSpernerToPureCircuit`
  (8-block construction, Lemmas 3.2 to 3.6 and thinning back-map),
  `TfnpLean.Results.StrongSpernerToPureCircuitPolyTime` (computable forward and back-map
  in polynomial time), `TfnpLean.Results.PureCircuitPPADHard` (composing arrows a to d
  to prove PPAD-hardness of StrongSperner and Pure-Circuit), `TfnpLean.BimatrixNash`,
  `TfnpLean.BimatrixNashEncoded`, `TfnpLean.Results.BimatrixNashFNP` (Bimatrix-Nash in FNP),
  `TfnpLean.Results.PureCircuitToBimatrix` and `TfnpLean.Results.PureCircuitToBimatrixPolyTime`
  (Pure-Circuit to Bimatrix-Nash reduction and PPAD-hardness of Bimatrix-Nash),
  `TfnpLean.Results.LemkeHowsonGraph`, `TfnpLean.Results.ShapleyOrientation`,
  `TfnpLean.Results.LemkeHowsonPolytope`, and `TfnpLean.Results.BimatrixNashToEndOfLinePolyTime`
  (oriented Lemke-Howson reduction from Bimatrix-Nash to End-of-Line), and
  `TfnpLean.Results.PureCircuitInPPAD` (`BimatrixNash.complete_PPAD` and
  `PureCircuit.complete_PPAD`).
* Tests: `TfnpLean.Tests`, the examples and must-fail cases from `docs/CHECKING.md`.

Planned (`docs/PLANNED.md`): the remaining reductions between the problems; PLS from
Localopt. A module is created when its first declaration exists.
-/
