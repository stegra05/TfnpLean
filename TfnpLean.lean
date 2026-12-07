/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.PureCircuit
public import TfnpLean.EndOfLine
public import TfnpLean.StrongSperner
public import TfnpLean.SearchProblem
public import TfnpLean.Reduction
public import TfnpLean.Problems
public import TfnpLean.PolyTime
public import TfnpLean.TFNP
public import TfnpLean.PPAD
public import TfnpLean.Results.EndOfLineTotal
public import TfnpLean.Results.ReductionUntimed
public import TfnpLean.Results.PureCircuitVariants
public import TfnpLean.Tests.PureCircuit
public import TfnpLean.Tests.EndOfLine
public import TfnpLean.Tests.StrongSperner
public import TfnpLean.Tests.Reduction
public import TfnpLean.Tests.Problems
public import TfnpLean.Tests.PureCircuitVariants

/-!
# TfnpLean

A Lean 4 library of verified definitions and theorem statements for total search
problems: TFNP, PPAD, PLS and their canonical problems Pure-Circuit, End-of-Line and
Localopt, built on CSLib and Mathlib.

The library is built in layers. Written so far:

* Problems: `TfnpLean.PureCircuit` (Pure-Circuit and the gates of its variants),
  `TfnpLean.EndOfLine` and `TfnpLean.StrongSperner`. A problem module depends on Mathlib
  and CSLib only, not on the frame below.
* Frame: `TfnpLean.SearchProblem`, the shape every problem is brought into for reductions,
  `TfnpLean.Reduction` (D24), and `TfnpLean.Problems`, the three problems in that shape
  (D25). In progress.
* Results: `TfnpLean.Results.EndOfLineTotal`, the statements that test the End-of-Line
  definition (its graph reading, totality), and `TfnpLean.Results.ReductionUntimed`
  (without a bound on the maps, every total problem reduces to every problem), and
  `TfnpLean.Results.PureCircuitVariants` (NOR replaced by OR and NOT, the first case of
  [DFHM24, Corollary 2.2], as a reduction).
* Tests: `TfnpLean.Tests`, the examples and must-fail cases from `docs/CHECKING.md`.

Planned, in this order (`docs/PLANNED.md`): polynomial time behind an interface (D5); the
frame of search problems, TFNP and reductions; the classes, with PPAD as the reduction
closure of End-of-Line (D14) and PLS from Localopt; then the reductions between the
problems. A module is created when its first declaration exists.
-/
