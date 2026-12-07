/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.GridLines
public import TfnpLean.Results.GridLinesDegree
public import Mathlib.Data.Fin.VecNotation

/-!
# Tests: lines on a grid, examples and must-fail cases

Small instances on the grid `{0, 1}²` (`m = 1`), checked by `decide`, following
`docs/CHECKING.md`. A point is written `pt x y`. The solution condition is checked on the
function layer (`GridLines.IsSolution` on tables `S`, `P : Point 1 → Point 1`) and on one
instance built from CSLib circuits.

* **Example 1, one line:** `(0,0) → (1,0) → (1,1)`, and `(0,1)` with no edge. The only
  solution is `(1,1)`.
* **G1, must fail:** the origin is a leaf and not a solution.
* **G2, must fail:** a point without an edge is not a solution; a point with two edges is
  not a solution.
* **G3, must fail:** (E2) a diagonal step is not an edge. Example 2 proposes
  `(1,0) → (0,1)`; the edge is not there and `(1,0)` is a solution.
* **G4, must fail:** (E3) two neighbours that propose each other in both directions have
  no edge. In example 3 the points `(1,1)` and `(0,1)` do so, and `(1,0)` is a solution.
* **Instance:** `S'(x, y) = (1, y)`, `P'(x, y) = (0, y)` on one bit per coordinate is an
  instance, with the edges `(0,0) → (1,0)` and `(0,1) → (1,1)`; the solutions are the
  three points other than the origin.
* **Must fail on circuits:** `S' = P' = id` is not an instance.
-/

public section

namespace TfnpLean.GridLines.Tests

open TfnpLean.GridLines Cslib.Circuits
open EndOfLine (BoolCircuit)

/-- The point `(x, y)` of the grid `{0, 1}²`. -/
def pt (x y : Fin 2) : Point 1 := (x, y)

/-! ### Example 1: the line `(0,0) → (1,0) → (1,1)` -/

/-- Successor table of example 1: `(0,0) ↦ (1,0)`, `(1,0) ↦ (1,1)`, the others to
themselves. -/
def S₁ : Point 1 → Point 1 := fun u =>
  if u = pt 0 0 then pt 1 0 else if u = pt 1 0 then pt 1 1 else u

/-- Predecessor table of example 1: `(1,0) ↦ (0,0)`, `(1,1) ↦ (1,0)`, the others to
themselves. -/
def P₁ : Point 1 → Point 1 := fun u =>
  if u = pt 1 0 then pt 0 0 else if u = pt 1 1 then pt 1 0 else u

/-- The edges of example 1. -/
example : ∀ u v, Edge S₁ P₁ u v ↔
    (u = pt 0 0 ∧ v = pt 1 0) ∨ (u = pt 1 0 ∧ v = pt 1 1) := by decide

/-- `(1,1)` is the only solution of example 1. -/
example : ∀ u, IsSolution S₁ P₁ u ↔ u = pt 1 1 := by decide

/-- G1: the origin is a leaf, and it is not a solution. -/
example : IsLeaf S₁ P₁ (pt 0 0) ∧ ¬ IsSolution S₁ P₁ (pt 0 0) := by decide

/-- G2: `(0,1)` has no edge and `(1,0)` has two; neither is a solution. -/
example : inDegree S₁ P₁ (pt 0 1) + outDegree S₁ P₁ (pt 0 1) = 0 ∧
    inDegree S₁ P₁ (pt 1 0) + outDegree S₁ P₁ (pt 1 0) = 2 ∧
    ¬ IsSolution S₁ P₁ (pt 0 1) ∧ ¬ IsSolution S₁ P₁ (pt 1 0) := by decide

/-- The degrees of example 1 as the degree lemmas give them. -/
example : ∀ u, IsLeaf S₁ P₁ u ↔ (Edge S₁ P₁ u (S₁ u) ↔ ¬ Edge S₁ P₁ (P₁ u) u) := by decide

/-! ### Example 2: a diagonal proposal -/

/-- Successor table of example 2: `(0,0) ↦ (1,0)`, `(1,0) ↦ (0,1)`. -/
def S₂ : Point 1 → Point 1 := fun u =>
  if u = pt 0 0 then pt 1 0 else if u = pt 1 0 then pt 0 1 else u

/-- Predecessor table of example 2: `(1,0) ↦ (0,0)`, `(0,1) ↦ (1,0)`. -/
def P₂ : Point 1 → Point 1 := fun u =>
  if u = pt 1 0 then pt 0 0 else if u = pt 0 1 then pt 1 0 else u

/-- G3: (E1) holds for `(1,0) → (0,1)`, the step is diagonal, and there is no edge. -/
example : (S₂ (pt 1 0) = pt 0 1 ∧ P₂ (pt 0 1) = pt 1 0) ∧ ¬ IsStep (pt 1 0) (pt 0 1) ∧
    ¬ Edge S₂ P₂ (pt 1 0) (pt 0 1) := by decide

/-- The only edge of example 2 is `(0,0) → (1,0)`, and `(1,0)` is the only solution. -/
example : (∀ u v, Edge S₂ P₂ u v ↔ (u = pt 0 0 ∧ v = pt 1 0)) ∧
    ∀ u, IsSolution S₂ P₂ u ↔ u = pt 1 0 := by decide

/-! ### Example 3: two neighbours that propose each other in both directions -/

/-- Successor table of example 3: `(0,0) ↦ (1,0)`, `(1,1) ↦ (0,1)`, `(0,1) ↦ (1,1)`. -/
def S₃ : Point 1 → Point 1 := fun u =>
  if u = pt 0 0 then pt 1 0 else if u = pt 1 1 then pt 0 1 else if u = pt 0 1 then pt 1 1
  else u

/-- Predecessor table of example 3: `(1,0) ↦ (0,0)`, `(0,1) ↦ (1,1)`, `(1,1) ↦ (0,1)`. -/
def P₃ : Point 1 → Point 1 := fun u =>
  if u = pt 1 0 then pt 0 0 else if u = pt 0 1 then pt 1 1 else if u = pt 1 1 then pt 0 1
  else u

/-- G4: (E1) and (E2) hold for `(1,1) → (0,1)` and for `(0,1) → (1,1)`; by (E3) neither is
an edge. -/
example : (S₃ (pt 1 1) = pt 0 1 ∧ P₃ (pt 0 1) = pt 1 1) ∧ IsStep (pt 1 1) (pt 0 1) ∧
    ¬ Edge S₃ P₃ (pt 1 1) (pt 0 1) ∧ ¬ Edge S₃ P₃ (pt 0 1) (pt 1 1) := by decide

/-- The only edge of example 3 is `(0,0) → (1,0)`, and `(1,0)` is the only solution. -/
example : (∀ u v, Edge S₃ P₃ u v ↔ (u = pt 0 0 ∧ v = pt 1 0)) ∧
    ∀ u, IsSolution S₃ P₃ u ↔ u = pt 1 0 := by decide

/-! ### Points as bits -/

/-- The bits of a point: first coordinate, then second coordinate. -/
example : pointBits (pt 1 0) = ![true, false] ∧ pointBits (pt 0 1) = ![false, true] := by
  decide

example : ∀ u : Point 1, bitsPoint (pointBits u) = u := by decide

/-! ### An instance built from CSLib circuits -/

/-- The circuit `(x, y) ↦ (1, y)`: one constant-`1` gate. -/
def succCircuit : BoolCircuit (1 + 1) where
  program := .gate .empty ⟨.const true, fun i => i.elim0⟩
  outputs := ![.gate 0, .input 1]

/-- The circuit `(x, y) ↦ (0, y)`: one constant-`0` gate. -/
def predCircuit : BoolCircuit (1 + 1) where
  program := .gate .empty ⟨.const false, fun i => i.elim0⟩
  outputs := ![.gate 0, .input 1]

example : ∀ u : Point 1, pointFn succCircuit u = (1, u.2) ∧ pointFn predCircuit u = (0, u.2) := by
  decide

/-- The instance with the edges `(0,0) → (1,0)` and `(0,1) → (1,1)`. -/
def twoEdges : Instance 1 where
  S := succCircuit
  P := predCircuit
  start := by decide

/-- Its solutions are the three points other than the origin. -/
example : ∀ u, twoEdges.IsSolution u ↔ u ≠ origin := by decide

/-- Must fail: with `S' = P' = id` the three equations at the origin do not hold. -/
example : ¬ (pointFn (Circuit.id Boolean.signature (1 + 1)) (origin : Point 1) = origin ∧
    (((pointFn (Circuit.id Boolean.signature (1 + 1)) (origin : Point 1)).1 : ℕ) = 1 ∧
      ((pointFn (Circuit.id Boolean.signature (1 + 1)) (origin : Point 1)).2 : ℕ) = 0) ∧
    pointFn (Circuit.id Boolean.signature (1 + 1))
      (pointFn (Circuit.id Boolean.signature (1 + 1)) (origin : Point 1)) = origin) := by
  decide

end TfnpLean.GridLines.Tests
