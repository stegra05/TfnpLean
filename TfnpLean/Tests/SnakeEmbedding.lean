/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.Results.SnakeEmbedding
public import Mathlib.Data.Fin.VecNotation

/-!
# Tests: snake embedding for StrongSperner

Worked examples and must-fail mutations for the snake embedding
(`TfnpLean.Results.SnakeEmbedding`), checked by `decide`, following `docs/CHECKING.md`.

* **Schedule controls:** `foldSteps`, `targetDim` and `scheduleList` on `M = 2, 5, 6, 7, 10,
  11, 100` (e.g. `100 → 36 → 15 → 8 → 6`, `k = 4`, `N' = 10`).
* **Example 1 (worked fold `a = 5, r = 7`):** full `6 × 5` tables of `phi0 5 7` and
  `sigma0 5`, square property across all mixed squares, and the `7 × 2` worked instance
  folded to `5 × 2 × 6` with the 3-point turn solution `(2, 0, 1), (2, 1, 2), (3, 0, 1)`
  mapped back to `((2, 0), (3, 1))`.
* **Example 2 (padding `M = 2` and `M = 5`):** `k = 0`, `N' = 2`, grid `[6]^2`, boundary
  conditions and `backSnake` checked by `decide`.
* **Example 3 (full fold `M = 7`, `N' = 4`, grid `[6]^4`):** both StrongSperner boundary
  conditions checked across all `1296` points of `[6]^4`, plus a concrete 4-point solution
  at a turn carried back by `backSnake` to a valid 2-point solution on `[7]^2`.
* **SE1 (must fail, no waiting column at the first turn):** using `2 * a - 4 - x` in rows
  `2, 3` removes the waiting column at `x = a - 3`, breaking the square property on
  `Q_{2, 1}` (values `2, 3, 4, 3`) and making the 3-point solution of example 1 map back to
  `((2, 0), (4, 1))` at distance `2`.
* **SE2 (must fail, width-1 cap at the left turn):** switching rows `3, 4` at `x ≥ 1`
  instead of `x ≥ 2` puts the left wall `x = 0` (`phi0 = 0`) in a mixed square next to
  `x = 1` (`phi0 = 4`), distance `4`.
* **SE3 (must fail, drop right-wall decree):** removing `x = a - 1 → r - 1` maps `(4, 0)`
  to `4` instead of `6`, breaking `BoundaryHigh`.
-/

public section

namespace TfnpLean.SnakeEmbedding.Tests

open TfnpLean.StrongSperner TfnpLean.StrongSperner.Snake

/-! ### Schedule controls -/

/-- Schedule counts and side sequences for `M = 2, 5, 6, 7, 10, 11, 100`. -/
example :
    foldSteps 2 = 0 ∧ targetDim 2 = 2 ∧ scheduleList 2 = [] ∧
    foldSteps 5 = 0 ∧ targetDim 5 = 2 ∧ scheduleList 5 = [] ∧
    foldSteps 6 = 0 ∧ targetDim 6 = 2 ∧ scheduleList 6 = [] ∧
    foldSteps 7 = 1 ∧ targetDim 7 = 4 ∧ scheduleList 7 = [(6, 7)] ∧
    foldSteps 10 = 1 ∧ targetDim 10 = 4 ∧ scheduleList 10 = [(6, 10)] ∧
    foldSteps 11 = 2 ∧ targetDim 11 = 6 ∧ scheduleList 11 = [(6, 7), (7, 11)] ∧
    foldSteps 100 = 4 ∧ targetDim 100 = 10 ∧
      scheduleList 100 = [(6, 8), (8, 15), (15, 36), (36, 100)] := by
  decide

/-! ### Example 1: one fold with `a = 5, r = 7` (0-indexed) -/

/-- Exact `6 × 5` table of `phi0 5 7 x y` (rows `y = 0 .. 5`, columns `x = 0 .. 4`). -/
example :
    (List.ofFn fun y : Fin 6 => List.ofFn fun x : Fin 5 => phi0 5 7 x.val y.val) =
      [[0, 1, 2, 3, 6],
       [0, 1, 2, 3, 6],
       [0, 4, 3, 3, 6],
       [0, 4, 3, 3, 6],
       [0, 4, 4, 5, 6],
       [0, 4, 4, 5, 6]] := by
  decide

/-- Exact `6 × 5` table of `sigma0 5 x y` (rows `y = 0 .. 5`, columns `x = 0 .. 4`). -/
example :
    (List.ofFn fun y : Fin 6 => List.ofFn fun x : Fin 5 => sigma0 5 x.val y.val) =
      [[true,  true,  true,  true,  true],
       [false, false, false, true,  true],
       [false, false, false, true,  true],
       [false, false, true,  true,  true],
       [false, false, true,  true,  true],
       [false, false, false, false, false]] := by
  decide

/-- The `7 × 2` labelling from the worked example (0-indexed: `s ∈ {0..6}`, `x₂ ∈ {0, 1}`). -/
def lamEx (s x₂ : ℕ) : Bool × Bool :=
  let s1 :=
    if x₂ = 0 then [true, true, false, true, true, false, false].getD s false
    else [true, false, false, true, true, true, false].getD s false
  (s1, x₂ == 0)

/-- The `7 × 2` labelling satisfies both boundary conditions. -/
example :
    (∀ x₂ : Fin 2, (lamEx 0 x₂.val).1 = true ∧ (lamEx 6 x₂.val).1 = false) ∧
    (∀ s : Fin 7, (lamEx s.val 0).2 = true ∧ (lamEx s.val 1).2 = false) := by
  decide

/-- The 3-point turn solution `(2, 0, 1), (2, 1, 2), (3, 0, 1)` on the `5 × 2 × 6` box:
pairwise close, covers all 3 coordinates, and `pickOpposite` sends its `phi0`-images to
`((2, 0), (3, 1))`, which is a valid solution of `lamEx`. -/
example :
    let pts : List (ℕ × ℕ × ℕ) := [(2, 0, 1), (2, 1, 2), (3, 0, 1)]
    let imgs : List ((ℕ × ℕ) × (Bool × Bool)) :=
      pts.map fun p =>
        let s := phi0 5 7 p.1 p.2.2
        ((s, p.2.1), lamEx s p.2.1)
    -- Bank signs cover both `true` and `false`
    (sigma0 5 2 1 = false ∧ sigma0 5 2 2 = false ∧ sigma0 5 3 1 = true) ∧
    -- Images and labels match the hand calculation
    imgs = [((2, 0), (false, true)), ((3, 1), (true, false)), ((3, 0), (true, true))] ∧
    -- `pickOpposite` extracts `((2, 0), (3, 1))`, a close opposite-labelled pair
    pickOpposite (0, 0) imgs = ((2, 0), (3, 1)) := by
  decide

/-! ### Example 2: padding for `M = 2` and `M = 5` (`k = 0`, `N' = 2`, grid `[6]^2`) -/

/-- Unique valid labelling on `[2]^2`: forced by the boundary conditions. -/
def lam2 : Labelling 2 2 := fun x i => decide ((x i).val = 0)

/-- Valid labelling on `[5]^2`: `+1` for coordinates `0, 1`, `-1` for `2, 3, 4`. -/
def lam5 : Labelling 2 5 := fun x i => decide ((x i).val < 2)

/-- For `M = 2` and `M = 5`, `snakeLabelling` satisfies both boundary conditions on `[6]^2`. -/
example :
    BoundaryLow (snakeLabelling 2 (by decide) lam2) ∧
    BoundaryHigh (snakeLabelling 2 (by decide) lam2) ∧
    BoundaryLow (snakeLabelling 5 (by decide) lam5) ∧
    BoundaryHigh (snakeLabelling 5 (by decide) lam5) := by
  decide

/-- Concrete 2-point candidate on `[6]^2` for `M = 5`. -/
def xs5 : Candidate (targetDim 5) 6 := ![
  ![(1 : Fin 6), (1 : Fin 6)],
  ![(2 : Fin 6), (2 : Fin 6)]
]

/-- On `M = 5`, `xs5 = ((1, 1), (2, 2))` solves `snakeLabelling 5 _ lam5` and maps back via
`backSnake` to a valid solution of `lam5`. -/
example :
    Close xs5 ∧ Cover (snakeLabelling 5 (by decide) lam5) xs5 ∧
    Close (backSnake 5 (by decide) lam5 xs5) ∧
    Cover lam5 (backSnake 5 (by decide) lam5 xs5) := by
  decide

/-! ### Example 3: full fold `M = 7` (`k = 1`, `N' = 4`, grid `[6]^4`) -/

/-- Valid labelling on `[7]^2`: `+1` below `3`, `-1` from `3` upwards. -/
def lam7 : Labelling 2 7 := fun x i => decide ((x i).val < 3)

/-- `lam7` satisfies both boundary conditions on `[7]^2`. -/
example : BoundaryLow lam7 ∧ BoundaryHigh lam7 := by
  decide

set_option maxRecDepth 200000 in
/-- Both StrongSperner boundary conditions hold for `snakeLabelling 7 _ lam7` on all `1296`
points of `[6]^4`. -/
example :
    BoundaryLow (snakeLabelling 7 (by decide) lam7) ∧
    BoundaryHigh (snakeLabelling 7 (by decide) lam7) := by
  decide

/-- Concrete 4-point candidate on `[6]^4` for `M = 7`, sitting across the first stretch of
both rivers. -/
def xs7 : Candidate (targetDim 7) 6 := ![
  ![(2 : Fin 6), (2 : Fin 6), (0 : Fin 6), (0 : Fin 6)],
  ![(3 : Fin 6), (3 : Fin 6), (1 : Fin 6), (1 : Fin 6)],
  ![(2 : Fin 6), (3 : Fin 6), (1 : Fin 6), (0 : Fin 6)],
  ![(3 : Fin 6), (2 : Fin 6), (0 : Fin 6), (1 : Fin 6)]
]

/-- `xs7` solves `snakeLabelling 7 _ lam7` on `[6]^4`, and `backSnake` carries it back to
a valid 2-point solution on `[7]^2`. -/
example :
    Close xs7 ∧ Cover (snakeLabelling 7 (by decide) lam7) xs7 ∧
    Close (backSnake 7 (by decide) lam7 xs7) ∧
    Cover lam7 (backSnake 7 (by decide) lam7 xs7) := by
  decide

/-! ### Must-fail mutations (SE1 to SE3) -/

/-- SE1 (mutation): drop the waiting column at the first turn (`2 * a - 4 - x` in rows
`2, 3`, so column `x = a - 2` carries `a - 2` and column `x = a - 3` immediately jumps to
`a - 1` instead of waiting at `a - 2`). -/
def tauNoWait (a x y : ℕ) : ℕ :=
  if y ≤ 1 then x
  else if y ≤ 3 then 2 * a - 4 - x
  else 2 * a - 8 + max x 2

def phiNoWait (a r x y : ℕ) : ℕ :=
  if x = 0 then 0
  else if x = a - 1 then r - 1
  else min (r - 1) (tauNoWait a x y)

/-- SE1: without the waiting column, the mixed square `Q_{2, 1}` (at `a = 5, r = 7`) carries
values `2, 3, 4, 3` (spread `2`, violating the square property), and the 3-point turn
solution `(2, 0, 1), (2, 1, 2), (3, 0, 1)` is still a valid solution of the mutated fold
yet maps back to `((2, 0), (4, 1))`, whose first coordinates are at distance `2`. -/
example :
    -- Square `Q_{2, 1}` is mixed and has spread `2` under `phiNoWait`
    (sigma0 5 2 1 = false ∧ sigma0 5 3 1 = true) ∧
    (phiNoWait 5 7 2 1 = 2 ∧ phiNoWait 5 7 2 2 = 4) ∧
    -- The same 3 points map to `(2, 0), (4, 1), (3, 0)` with the exact same labels
    let pts : List (ℕ × ℕ × ℕ) := [(2, 0, 1), (2, 1, 2), (3, 0, 1)]
    let imgs : List ((ℕ × ℕ) × (Bool × Bool)) :=
      pts.map fun p =>
        let s := phiNoWait 5 7 p.1 p.2.2
        ((s, p.2.1), lamEx s p.2.1)
    imgs = [((2, 0), (false, true)), ((4, 1), (true, false)), ((3, 0), (true, true))] ∧
    -- `pickOpposite` returns `((2, 0), (4, 1))` (not close: `4 > 2 + 1`)
    pickOpposite (0, 0) imgs = ((2, 0), (4, 1)) := by
  decide

/-- SE2 (mutation): width-1 cap at the left turn (`1 ≤ x` instead of `2 ≤ x` in rows
`3, 4`). -/
def sigmaThinCap (a x y : ℕ) : Bool :=
  if y = 0 then true
  else if y ≤ 2 then decide (a - 2 ≤ x)
  else if y ≤ 4 then decide (1 ≤ x)
  else false

/-- SE2: with a width-1 cap, square `Q_{0, 3}` (against the left wall `x = 0`) becomes
mixed under `sigmaThinCap`, while `phi0 5 7` jumps from `0` at `(0, 3)` to `4` at `(1, 3)`
(distance `4`). With the true `sigma0`, `Q_{0, 3}` is all `false` (not mixed). -/
example :
    (sigmaThinCap 5 0 3 = false ∧ sigmaThinCap 5 1 3 = true) ∧
    (phi0 5 7 0 3 = 0 ∧ phi0 5 7 1 3 = 4) ∧
    (sigma0 5 0 3 = false ∧ sigma0 5 1 3 = false ∧
     sigma0 5 0 4 = false ∧ sigma0 5 1 4 = false) := by
  decide

/-- SE3 (mutation): drop the right-wall decree (`x = a - 1 → r - 1`) from `phi0`. -/
def phiNoRightWall (a r x y : ℕ) : ℕ :=
  if x = 0 then 0
  else min (r - 1) (tau0 a x y)

/-- SE3: without the right-wall decree, `(4, 0)` on the right face `x = a - 1` of `a = 5,
r = 7` maps to `4` instead of `6`, where `lamEx` has first sign `+1` (`true`), violating
`BoundaryHigh`. The true `phi0` maps `(4, 0)` to `6`, where `lamEx` has first sign `-1`. -/
example :
    phiNoRightWall 5 7 4 0 = 4 ∧ (lamEx 4 0).1 = true ∧
    phi0 5 7 4 0 = 6 ∧ (lamEx 6 0).1 = false := by
  decide

end TfnpLean.SnakeEmbedding.Tests
