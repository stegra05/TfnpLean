/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.Results.EndOfLineToGridLines
public import Mathlib.Data.Fin.VecNotation

/-!
# Tests: the drawing of an End-of-Line graph on a grid

Two graphs on the four vertices `0, 1, 2, 3` (`n = 2`), drawn on the grid of side `16`
and checked by `decide`, following `docs/CHECKING.md`. The vertex `z` sits at
`(4z + 1, 4z + 1)`: the vertices are at `(1,1)`, `(5,5)`, `(9,9)` and `(13,13)`.

* **Example 1, no crossing:** the line `0 → 1 → 3 → 2`. The drawing is one line of `34`
  steps from the origin to `(9,9)`, the place of the sink `2`. The origin and `(9,9)` are
  the only points with exactly one edge.
* **Example 2, one crossing:** the line `0 → 2 → 1 → 3`. The row of the edge `1 → 3` and
  the column of the edge `0 → 2` cross at `(9,5)`. The drawing joins each entrance to the
  exit of the other run: the line from the origin turns at the crossing and ends after
  `26` steps at `(13,13)`, the place of the sink `3`, and what is left is a cycle through
  the places of `1` and `2`. The origin and `(13,13)` are the only points with exactly one
  edge.
* **D1, must fail:** the centre of a crossing has no edge. A drawing without the rule for
  crossings has four edges there.
* **D2, must fail:** the place of a vertex that is not an end of its line is not a leaf
  (example 1, the vertex `1` at `(5,5)`).
* **D3, control:** in both examples the two tables describe the same edges: the
  predecessor candidate of the successor candidate of a point with an outgoing edge is
  the point.
* **Back-map:** the leaf `(9,9)` is mapped back to the vertex `2`, the leaf `(13,13)` to
  the vertex `3`.
* **On the grid:** the two candidates of example 1 as maps on the grid of side `16` have
  exactly the solution `(9,9)`, by the leaf condition of
  `TfnpLean.GridLines.isLeaf_iff`.
* **From the tables of End-of-Line:** example 1 of `TfnpLean.Tests.EndOfLine`, the line
  `00 → 01 → 11 → 10` on bit strings. A vertex is read as a number with its lowest bit
  first, and `v a b` has `a` at index `0`, so on numbers this is the line `0 → 2 → 3 → 1`
  and not the line of example 1 above. Its drawing has the leaf `(5,5)`, the place of the
  vertex `1`, and the back-map returns `10`, the solution of the instance.
-/

public section

namespace TfnpLean.GridDrawing.Tests

open TfnpLean.GridDrawing TfnpLean.GridLines

/-! ### Example 1: the line `0 → 1 → 3 → 2` -/

/-- Where the line of example 1 leaves a vertex: `0 ↦ 1`, `1 ↦ 3`, `3 ↦ 2`, and `2` has no
outgoing edge. -/
def out₁ : ℕ → ℕ := fun z => if z = 0 then 1 else if z = 1 then 3 else if z = 3 then 2 else z

/-- Where the line of example 1 enters a vertex from: `1 ↦ 0`, `3 ↦ 1`, `2 ↦ 3`, and `0`
has no incoming edge. -/
def inn₁ : ℕ → ℕ := fun z => if z = 1 then 0 else if z = 3 then 1 else if z = 2 then 3 else z

/-- The feeder: from the origin east, then north into the place of the vertex `0`. -/
example : succ out₁ inn₁ (0, 0) = (1, 0) ∧ succ out₁ inn₁ (1, 0) = (1, 1) := by decide

/-- The edge `0 → 1` leaves `(1,1)` to the east, turns north at `(5,1)` and enters
`(5,5)` from the south. -/
example : outDir out₁ inn₁ (1, 1) = some .east ∧ outDir out₁ inn₁ (5, 1) = some .north ∧
    inDir out₁ inn₁ (5, 5) = some .north := by decide

set_option maxRecDepth 4000 in
/-- The line from the origin ends after `34` steps at `(9,9)`, the place of the sink
`2`, and has no edge that leaves it there. -/
example : (succ out₁ inn₁)^[34] (0, 0) = (9, 9) ∧ outDir out₁ inn₁ (9, 9) = none := by
  decide

/-- The origin and `(9,9)` are the only points with exactly one edge. -/
example : ∀ i < 16, ∀ j < 16,
    ((outDir out₁ inn₁ (i, j)).isSome ≠ (inDir out₁ inn₁ (i, j)).isSome ↔
      (i, j) = (0, 0) ∨ (i, j) = (9, 9)) := by decide

/-- D2: the place of the vertex `1` has both edges. -/
example : (outDir out₁ inn₁ (5, 5)).isSome = true ∧ (inDir out₁ inn₁ (5, 5)).isSome = true := by
  decide

/-- D3: the two tables describe the same edges. -/
example : ∀ i < 16, ∀ j < 16, (outDir out₁ inn₁ (i, j)).isSome = true →
    pred out₁ inn₁ (succ out₁ inn₁ (i, j)) = (i, j) := by decide

/-! ### Example 2: the line `0 → 2 → 1 → 3`, with one crossing -/

/-- Where the line of example 2 leaves a vertex: `0 ↦ 2`, `2 ↦ 1`, `1 ↦ 3`, and `3` has no
outgoing edge. -/
def out₂ : ℕ → ℕ := fun z => if z = 0 then 2 else if z = 2 then 1 else if z = 1 then 3 else z

/-- Where the line of example 2 enters a vertex from: `2 ↦ 0`, `1 ↦ 2`, `3 ↦ 1`, and `0`
has no incoming edge. -/
def inn₂ : ℕ → ℕ := fun z => if z = 2 then 0 else if z = 1 then 2 else if z = 3 then 1 else z

/-- D1: the centre `(9,5)` of the crossing has no edge. -/
example : outDir out₂ inn₂ (9, 5) = none ∧ inDir out₂ inn₂ (9, 5) = none := by decide

/-- At the crossing the column from the south turns east around the corner `(10,4)` and
leaves on the row, and the row from the west turns north around the corner `(8,6)` and
leaves on the column. -/
example : succ out₂ inn₂ (9, 4) = (10, 4) ∧ succ out₂ inn₂ (10, 4) = (10, 5) ∧
    succ out₂ inn₂ (10, 5) = (11, 5) ∧ succ out₂ inn₂ (8, 5) = (8, 6) ∧
    succ out₂ inn₂ (8, 6) = (9, 6) ∧ succ out₂ inn₂ (9, 6) = (9, 7) := by decide

set_option maxRecDepth 4000 in
/-- The line from the origin ends after `26` steps at `(13,13)`, the place of the sink
`3`. -/
example : (succ out₂ inn₂)^[26] (0, 0) = (13, 13) ∧ outDir out₂ inn₂ (13, 13) = none := by
  decide

set_option maxRecDepth 4000 in
/-- What is left is a cycle of `16` steps through the places of the vertices `1` and
`2`. -/
example : (succ out₂ inn₂)^[16] (5, 5) = (5, 5) ∧ (succ out₂ inn₂)^[8] (5, 5) = (9, 9) := by
  decide

/-- The origin and `(13,13)` are the only points with exactly one edge. -/
example : ∀ i < 16, ∀ j < 16,
    ((outDir out₂ inn₂ (i, j)).isSome ≠ (inDir out₂ inn₂ (i, j)).isSome ↔
      (i, j) = (0, 0) ∨ (i, j) = (13, 13)) := by decide

/-- D3: the two tables describe the same edges. -/
example : ∀ i < 16, ∀ j < 16, (outDir out₂ inn₂ (i, j)).isSome = true →
    pred out₂ inn₂ (succ out₂ inn₂ (i, j)) = (i, j) := by decide

/-! ### Example 1 on the grid of side `16` -/

/-- The successor candidate of example 1 as a map on the grid. -/
def S'₁ : Point 4 → Point 4 := fun u =>
  (Fin.ofNat (2 ^ 4) (succ out₁ inn₁ (coords u)).1, Fin.ofNat (2 ^ 4) (succ out₁ inn₁ (coords u)).2)

/-- The predecessor candidate of example 1 as a map on the grid. -/
def P'₁ : Point 4 → Point 4 := fun u =>
  (Fin.ofNat (2 ^ 4) (pred out₁ inn₁ (coords u)).1, Fin.ofNat (2 ^ 4) (pred out₁ inn₁ (coords u)).2)

set_option maxRecDepth 100000 in
/-- The two maps compute the candidates of the drawing. -/
example : (∀ u, coords (S'₁ u) = succ out₁ inn₁ (coords u)) ∧
    ∀ u, coords (P'₁ u) = pred out₁ inn₁ (coords u) := by decide

/-- The three equations at the origin hold. -/
example : P'₁ origin = origin ∧ S'₁ origin = (1, 0) ∧ P'₁ (S'₁ origin) = origin := by decide

set_option maxRecDepth 100000 in
/-- The only point other than the origin with exactly one of its two possible edges is
`(9,9)`: by `TfnpLean.GridLines.isLeaf_iff` it is the only solution. -/
example : ∀ u, (u ≠ origin ∧ (Edge S'₁ P'₁ u (S'₁ u) ↔ ¬ Edge S'₁ P'₁ (P'₁ u) u)) ↔
    u = (9, 9) := by decide

/-! ### The back-map -/

/-- The leaf `(9,9)` is mapped back to the vertex `2 = 01` (lowest bit first), the leaf
`(13,13)` to the vertex `3 = 11`. -/
example : EndOfLine.back (n := 2) (9, 9) = ![false, true] ∧
    EndOfLine.back (n := 2) (13, 13) = ![true, true] := by decide

/-! ### From the tables of End-of-Line -/

section EndOfLineExample

open EndOfLine (Vertex outLine innLine)

/-- The vertex `ab`, with `a` at index `0`, as in `TfnpLean.Tests.EndOfLine`. -/
def v (a b : Bool) : Vertex 2 := ![a, b]

/-- Successor table of example 1 of `TfnpLean.Tests.EndOfLine`, copied:
`00 ↦ 01 ↦ 11 ↦ 10 ↦ 00`. -/
def S₁ : Vertex 2 → Vertex 2 := fun x =>
  if x = v false false then v false true else
  if x = v false true then v true true else
  if x = v true true then v true false else v false false

/-- Predecessor table of example 1 of `TfnpLean.Tests.EndOfLine`, copied:
`01 ↦ 00`, `11 ↦ 01`, `10 ↦ 11`, `00 ↦ 00`. -/
def P₁ : Vertex 2 → Vertex 2 := fun x =>
  if x = v false false then v false false else
  if x = v false true then v false false else
  if x = v true true then v false true else v true true

/-- The lines of example 1 on numbers: `0 → 2 → 3 → 1`. The vertex `1` has no outgoing
edge and the vertex `0` no incoming edge. -/
example : (outLine S₁ P₁ 0 = 2 ∧ outLine S₁ P₁ 2 = 3 ∧ outLine S₁ P₁ 3 = 1 ∧
      outLine S₁ P₁ 1 = 1) ∧
    (innLine S₁ P₁ 0 = 0 ∧ innLine S₁ P₁ 2 = 0 ∧ innLine S₁ P₁ 3 = 2 ∧
      innLine S₁ P₁ 1 = 3) := by decide

set_option maxRecDepth 100000 in
/-- In its drawing the origin and `(5,5)`, the place of the vertex `1`, are the only
points with exactly one edge. -/
example : ∀ i < 16, ∀ j < 16,
    ((outDir (outLine S₁ P₁) (innLine S₁ P₁) (i, j)).isSome ≠
        (inDir (outLine S₁ P₁) (innLine S₁ P₁) (i, j)).isSome ↔
      (i, j) = (0, 0) ∨ (i, j) = (5, 5)) := by decide

/-- The back-map sends `(5,5)` to `10`, and `10` is the only solution of example 1. -/
example : EndOfLine.back (n := 2) (5, 5) = v true false ∧
    ∀ x, EndOfLine.IsSolution S₁ P₁ x ↔ x = v true false := by decide

end EndOfLineExample

end TfnpLean.GridDrawing.Tests
