/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.Results.GridLinesToStrongSperner
public import Mathlib.Data.Fin.VecNotation

/-!
# Tests: three-lane labelling from lines on a grid to StrongSperner (`N = 2`)

Worked examples and must-fail mutations for the three-lane painting
(`TfnpLean.Results.ThreeLaneLabelling`, `TfnpLean.Results.GridLinesToStrongSperner`),
checked by `decide`, following `docs/CHECKING.md`.

* **Example 1 (`m = 1`, `M = 10`):** the single bent path `(0, 0) → (1, 0) → (1, 1)` on
  the `2 × 2` vertex grid, painted onto `{0, …, 9}²`. The origin `(0, 0)` and the corner
  `(1, 0)` carry no solutions; the unique leaf `(1, 1)` sits at `φ(1, 1) = (7, 7)` and
  carries exactly three unordered solution pairs (`(7, 7)` paired with `(6, 8)`, `(7, 8)`,
  `(8, 8)`). Both boundary conditions hold, lanes are disjoint, and `backStrongSperner` maps
  every solution (in either order) back to `(1, 1)`.
* **Example 2 (`m = 2`, `M = 18`):** the three-edge graph `(0, 0) → (1, 0) → (1, 1)` and
  `(2, 1) → (2, 0)` (two parallel vertical segments, three leaves: `(1, 1)` end, `(2, 1)`
  start, `(2, 0)` end). Both boundary conditions hold, lanes are disjoint, and the opposite
  adjacent pairs sit exclusively at `φ(1, 1) = (7, 7)`, `φ(2, 1) = (11, 7)` and
  `φ(2, 0) = (11, 3)`, three pairs at each leaf.
* **Example 3 (`m = 2`, `M = 18`, opposing lanes):** `(0, 0) → (1, 0) → (1, 1)` alongside a
  parallel segment `(2, 0) → (2, 1)` going the same direction, so the right lane of the first
  road (`x = 8`, label `δ`) faces the left lane of the second road (`x = 10`, label `β`)
  across the open-land column `x = 9` (`γ`). No `{β, δ}` solution arises (why scale `4`
  suffices).
* **M1 (must fail, drop outer corner of a turn):** without the third diagonal term in
  `isLeftOffset`/`isRightOffset`, the right turn `(east → south)` leaves its outer corner
  labelled `γ` next to the turn point `α`, producing a spurious solution at a non-leaf
  vertex.
* **M2 (must fail, drop left-wall rule):** without the wall fallback `p₁ = 0 → β`, point
  `(0, 5)` gets `γ = (false, false)`, violating `BoundaryLow`.
-/

public section

namespace TfnpLean.GridLinesToStrongSperner.Tests

open TfnpLean.GridLines TfnpLean.ThreeLane

/-! ### Example 1: `(0, 0) → (1, 0) → (1, 1)` on the `2 × 2` grid (`m = 1`, `M = 10`) -/

/-- Successor map of example 1: `(0, 0) ↦ (1, 0) ↦ (1, 1)`. -/
def S₁ : Point 1 → Point 1
  | (0, 0) => (1, 0)
  | (1, 0) => (1, 1)
  | u => u

/-- Predecessor map of example 1: `(1, 1) ↦ (1, 0) ↦ (0, 0)`. -/
def P₁ : Point 1 → Point 1
  | (1, 1) => (1, 0)
  | (1, 0) => (0, 0)
  | u => u

/-- Example 1 satisfies the `GridLines` origin condition. -/
example : P₁ origin = origin ∧
    (((S₁ origin).1 : ℕ) = 1 ∧ ((S₁ origin).2 : ℕ) = 0) ∧
    P₁ (S₁ origin) = origin := by
  decide

/-- The unique `GridLines` solution of example 1 is `(1, 1)`. -/
example : ∀ u : Point 1, GridLines.IsSolution S₁ P₁ u ↔ u = (1, 1) := by
  decide

/-- Both StrongSperner boundary conditions hold on `{0, …, 9}²`. -/
example : StrongSperner.BoundaryLow (threeLaneLabelling S₁ P₁) ∧
    StrongSperner.BoundaryHigh (threeLaneLabelling S₁ P₁) := by
  decide

/-- Left and right lanes are disjoint everywhere on `{0, …, 9}²`. -/
example : ∀ x < 10, ∀ y < 10,
    ¬ (inLeft (inDirG S₁ P₁) (outDirG S₁ P₁) (x, y) = true ∧
       inRight (inDirG S₁ P₁) (outDirG S₁ P₁) (x, y) = true) := by
  decide

/-- The StrongSperner solutions of example 1 are precisely the three unordered pairs at
`φ(1, 1) = (7, 7)`: paired with `(6, 8)`, `(7, 8)` and `(8, 8)`. -/
example : ∀ x₁ y₁ x₂ y₂ : Fin 10,
    (x₁.val < x₂.val ∨ (x₁.val = x₂.val ∧ y₁.val < y₂.val)) →
    x₁.val ≤ x₂.val + 1 → x₂.val ≤ x₁.val + 1 →
    y₁.val ≤ y₂.val + 1 → y₂.val ≤ y₁.val + 1 →
    (isOpposite (label (inDirG S₁ P₁) (outDirG S₁ P₁) (x₁.val, y₁.val))
        (label (inDirG S₁ P₁) (outDirG S₁ P₁) (x₂.val, y₂.val)) = true ↔
      ((x₁.val, y₁.val) = (6, 8) ∧ (x₂.val, y₂.val) = (7, 7)) ∨
      ((x₁.val, y₁.val) = (7, 7) ∧ (x₂.val, y₂.val) = (7, 8)) ∨
      ((x₁.val, y₁.val) = (7, 7) ∧ (x₂.val, y₂.val) = (8, 8))) := by
  decide

/-- The back-map sends every one of the three solution pairs (in both point orders) to
`(1, 1)`. -/
example :
    backStrongSperner 1 ![![(7 : Fin 10), 7], ![(7 : Fin 10), 8]] = (1, 1) ∧
    backStrongSperner 1 ![![(7 : Fin 10), 8], ![(7 : Fin 10), 7]] = (1, 1) ∧
    backStrongSperner 1 ![![(6 : Fin 10), 8], ![(7 : Fin 10), 7]] = (1, 1) ∧
    backStrongSperner 1 ![![(8 : Fin 10), 8], ![(7 : Fin 10), 7]] = (1, 1) := by
  decide

/-! ### Example 2: Figure 1 graph `(0,0)→(1,0)→(1,1)` and `(2,1)→(2,0)` (`m = 2`, `M = 18`) -/

/-- Successor map of example 2 on the `4 × 4` grid. -/
def S₂ : Point 2 → Point 2
  | (0, 0) => (1, 0)
  | (1, 0) => (1, 1)
  | (2, 1) => (2, 0)
  | u => u

/-- Predecessor map of example 2 on the `4 × 4` grid. -/
def P₂ : Point 2 → Point 2
  | (1, 0) => (0, 0)
  | (1, 1) => (1, 0)
  | (2, 0) => (2, 1)
  | u => u

/-- Example 2 has the three leaves `(1, 1)`, `(2, 1)` and `(2, 0)`. -/
example : ∀ u : Point 2,
    GridLines.IsSolution S₂ P₂ u ↔ u = (1, 1) ∨ u = (2, 1) ∨ u = (2, 0) := by
  decide

set_option maxRecDepth 200000 in
/-- Both StrongSperner boundary conditions hold on `{0, …, 17}²`. -/
example : StrongSperner.BoundaryLow (threeLaneLabelling S₂ P₂) ∧
    StrongSperner.BoundaryHigh (threeLaneLabelling S₂ P₂) := by
  decide

/-- Direct edge-direction tables for example 2 (fast to evaluate in `18 × 18` grid scans). -/
def out₂ : ℕ × ℕ → Option Dir
  | (0, 0) => some .east
  | (1, 0) => some .north
  | (2, 1) => some .south
  | _ => none

def in₂ : ℕ × ℕ → Option Dir
  | (1, 0) => some .east
  | (1, 1) => some .north
  | (2, 0) => some .south
  | _ => none

/-- The direct tables agree with `inDirG S₂ P₂` and `outDirG S₂ P₂` on the `4 × 4` vertex
grid. -/
example : ∀ u : Point 2,
    inDirG S₂ P₂ (u.1, u.2) = in₂ (u.1, u.2) ∧ outDirG S₂ P₂ (u.1, u.2) = out₂ (u.1, u.2) := by
  decide

/-- Every adjacent opposite-label pair on `{0, …, 17}²` has one point at `φ(1, 1) = (7, 7)`,
`φ(2, 1) = (11, 7)` or `φ(2, 0) = (11, 3)` (and is an `{α, γ}` pair, never `{β, δ}`), and
there are exactly `9` unordered solution pairs (`3` per leaf). -/
example : ∀ x₁ y₁ : Fin 18, ∀ dx dy : Fin 3,
    let x₂ := x₁.val + dx.val - 1
    let y₂ := y₁.val + dy.val - 1
    (1 ≤ x₁.val + dx.val ∧ x₂ < 18 ∧ 1 ≤ y₁.val + dy.val ∧ y₂ < 18) →
    isOpposite (label in₂ out₂ (x₁.val, y₁.val)) (label in₂ out₂ (x₂, y₂)) = true →
    ((x₁.val, y₁.val) = (7, 7) ∨ (x₁.val, y₁.val) = (11, 7) ∨ (x₁.val, y₁.val) = (11, 3) ∨
     (x₂, y₂) = (7, 7) ∨ (x₂, y₂) = (11, 7) ∨ (x₂, y₂) = (11, 3)) := by
  decide

/-- At every one of the three leaves `(1, 1)`, `(2, 1)` and `(2, 0)`, the three points beyond
the end have label `γ = (false, false)` next to the leaf's `α = (true, true)`. -/
example :
    label in₂ out₂ (7, 7) = (true, true) ∧ label in₂ out₂ (6, 8) = (false, false) ∧
    label in₂ out₂ (7, 8) = (false, false) ∧ label in₂ out₂ (8, 8) = (false, false) ∧
    label in₂ out₂ (11, 7) = (true, true) ∧ label in₂ out₂ (10, 8) = (false, false) ∧
    label in₂ out₂ (11, 8) = (false, false) ∧ label in₂ out₂ (12, 8) = (false, false) ∧
    label in₂ out₂ (11, 3) = (true, true) ∧ label in₂ out₂ (10, 2) = (false, false) ∧
    label in₂ out₂ (11, 2) = (false, false) ∧ label in₂ out₂ (12, 2) = (false, false) := by
  decide

/-- The three leaves `(1, 1)`, `(2, 1)` (start of a road) and `(2, 0)` (end of a road) each
produce a StrongSperner solution that `backStrongSperner` sends back to the leaf. -/
example :
    backStrongSperner 2 ![![(7 : Fin 18), 7], ![(7 : Fin 18), 8]] = (1, 1) ∧
    backStrongSperner 2 ![![(11 : Fin 18), 8], ![(11 : Fin 18), 7]] = (2, 1) ∧
    backStrongSperner 2 ![![(11 : Fin 18), 3], ![(11 : Fin 18), 2]] = (2, 0) := by
  decide

/-! ### Example 3: Parallel roads facing each other (`δ` at `x = 8` vs `β` at `x = 10`) -/

/-- Successor map with parallel north segments `(1, 0) → (1, 1)` and `(2, 0) → (2, 1)`. -/
def S₃ : Point 2 → Point 2
  | (0, 0) => (1, 0)
  | (1, 0) => (1, 1)
  | (2, 0) => (2, 1)
  | u => u

/-- Predecessor map for example 3. -/
def P₃ : Point 2 → Point 2
  | (1, 0) => (0, 0)
  | (1, 1) => (1, 0)
  | (2, 1) => (2, 0)
  | u => u

/-- Between the two parallel north roads at `x = 7` and `x = 11`, column `x = 8` has right
lane `δ`, column `x = 9` has open land `γ`, and column `x = 10` has left lane `β`, so `β`
and `δ` stay at distance `2`. -/
example :
    label (inDirG S₃ P₃) (outDirG S₃ P₃) (7, 5) = (true, true) ∧
    label (inDirG S₃ P₃) (outDirG S₃ P₃) (8, 5) = (false, true) ∧
    label (inDirG S₃ P₃) (outDirG S₃ P₃) (9, 5) = (false, false) ∧
    label (inDirG S₃ P₃) (outDirG S₃ P₃) (10, 5) = (true, false) ∧
    label (inDirG S₃ P₃) (outDirG S₃ P₃) (11, 5) = (true, true) := by
  decide

/-! ### Must-fail mutations -/

/-- M1 (mutation): dropping the outer diagonal corner point from `isLeftOffset` and
`isRightOffset`. -/
def isLeftNoCorner (info : Option Dir × Option Dir) (dx dy : ℤ) : Bool :=
  (match info.1 with | some d => d.left.vec == (dx, dy) | none => false) ||
  (match info.2 with | some d => d.left.vec == (dx, dy) | none => false)

def isRightNoCorner (info : Option Dir × Option Dir) (dx dy : ℤ) : Bool :=
  (match info.1 with | some d => d.right.vec == (dx, dy) | none => false) ||
  (match info.2 with | some d => d.right.vec == (dx, dy) | none => false)

def windowLabelNoCorner (din dout : Option Dir) (a b : ℤ) : Bool × Bool :=
  if (windowRoad din dout a b).isSome then (true, true)
  else if windowHasSide din dout isLeftNoCorner a b then (true, false)
  else if windowHasSide din dout isRightNoCorner a b then (false, true)
  else (false, false)

/-- M1: without the outer corner rule, a right turn `(east → south)` leaves `(1, 1)` labelled
`γ` king-adjacent to the turn point `(0, 0)` labelled `α`, creating a false solution at a
non-leaf vertex. With the true `windowLabel`, `(1, 1)` is `β` (left lane) and harmless. -/
example :
    isOpposite (windowLabelNoCorner (some .east) (some .south) 0 0)
      (windowLabelNoCorner (some .east) (some .south) 1 1) = true ∧
    isOpposite (windowLabel (some .east) (some .south) 0 0)
      (windowLabel (some .east) (some .south) 1 1) = false := by
  decide

/-- M2 (mutation): dropping the left-wall fallback rule `p₁ = 0 → β`. -/
def labelNoLeftWall (inG outG : ℕ × ℕ → Option Dir) (p : ℕ × ℕ) : Bool × Bool :=
  if (road inG outG p).isSome then (true, true)
  else if hasSideNbr (road inG outG) isLeftOffset p then (true, false)
  else if hasSideNbr (road inG outG) isRightOffset p then (false, true)
  else if p.2 = 0 then (false, true)
  else (false, false)

/-- M2: without the left-wall rule, point `(0, 5)` on the left boundary gets `γ = (false,
false)` (violating `BoundaryLow`), whereas the true `label` gives `β = (true, false)`. -/
example :
    (labelNoLeftWall (inDirG S₁ P₁) (outDirG S₁ P₁) (0, 5)).1 = false ∧
    (label (inDirG S₁ P₁) (outDirG S₁ P₁) (0, 5)).1 = true := by
  decide

end TfnpLean.GridLinesToStrongSperner.Tests
