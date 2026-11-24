/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.StrongSperner
public import Mathlib.Data.Fin.VecNotation

/-!
# Tests: StrongSperner examples and must-fail cases

Small instances worked by hand and checked by `decide`, following `docs/CHECKING.md`.
A point is written `![a, b]`: coordinate `0` first. The paper's coordinate values
`1, ..., M` are `0, ..., M - 1` here.

* **Grid size:** `[3]^2` has `9` points and `[2]^3` has `8`.
* **Labels:** there are `4` labels for `N = 2` and `8` for `N = 3`.
* **Low boundary:** on `[3]^2`, the label `(+1, -1)` at the point `(1, 3)` is allowed,
  the label `(-1, -1)` at the point `(3, 1)` is not.
* **High boundary:** `lamLowOk` satisfies both boundary conditions.
* **Must fail, a boundary condition that forces the whole label:** if `x_i = 1` forced
  every sign to `+1`, no labelling of `[3]^2` could satisfy both conditions: at the
  corner `(1, 3)` the second sign would have to be `+1` and `-1`.
* **Candidates:** two equal points are a candidate for `N = 2`.
* **Distance:** on `[3]^2`, the points `(1,1)` and `(2,2)` are close (a diagonal step),
  a point is close to itself, and `(1,1)` and `(3,1)` are not close. The pair that
  catches the last case is `j = 1`, `k = 0`, `i = 0`: `2 ≤ 0 + 1` is false.
* **Cover:** with `lamLowOk` on `[3]^2`, the candidates `(2,2), (3,3)` and
  `(2,3), (3,2)` cover all labels; `(2,2), (3,2)` does not, because no point has `-1` as
  its second sign.
* **Must fail, cover read as "all `2^N` labels occur":** two points have at most two
  labels and there are four, so under that reading nothing would be a solution for
  `N = 2`.
* **Example 1, an instance on `[3]^2`:** `lamLowOk` with both boundary conditions. Its
  solutions are the pairs `(2,2), (3,3)` and `(2,3), (3,2)`; as ordered candidates that
  is four.
* **Example 1, `[3]^2`:** the instance `ex1` with the labelling `lamLowOk`. Its
  solutions are the pairs `(2,2), (3,3)` and `(2,3), (3,2)`, each in both orders: four
  candidates.
* **Example 2, `[2]^3`:** with `M = 2` every coordinate lies on a wall, so the boundary
  conditions fix the whole labelling: there is exactly one instance, `ex2`. All points
  are pairwise close. `(1,1,1), (2,2,2), (1,1,1)` is a solution with a repeated point;
  `(1,1,1), (1,1,2), (1,2,1)` is not, because no point has `-1` as its first sign.
* **Must fail, no boundary rule:** the labelling that gives every point `(+1, +1)`
  violates the high boundary condition (at `(3,3)`, among others), so it is not an
  instance; as a bare labelling it has no covering candidate, because `-1` never occurs.
  Without the boundary conditions the problem would not be total.
* **Must fail, far corners:** in example 1 the corners `(1,1)` and `(3,3)` cover all
  labels but are at distance `2`, so they are not a solution. Without the distance
  condition every instance would have this trivial solution.
* **Pitfall, numerals wrap:** the type `Fin 3` has no value `3`, but the numeral `3`
  written at type `Fin 3` means `3 mod 3 = 0`. A test must only use coordinate values
  below `M`, or it silently talks about a different point.
-/

public section

namespace TfnpLean.StrongSperner.Tests

/-- The grid `[3]^2` has `3^2 = 9` points. -/
example : Fintype.card (Point 2 3) = 9 := by decide

/-- The grid `[2]^3` has `2^3 = 8` points. -/
example : Fintype.card (Point 3 2) = 8 := by decide

/-- For `N = 2` there are `2^2 = 4` labels. -/
example : Fintype.card (Label 2) = 4 := by decide

/-- For `N = 3` there are `2^3 = 8` labels. -/
example : Fintype.card (Label 3) = 8 := by decide

/-- A labelling of `[3]^2` whose `i`-th sign is `+1` exactly when coordinate `i` is not
the highest value. It gives the point `![0, 2]` the label `![true, false]`. -/
def lamLowOk : Labelling 2 3 := fun x i => decide ((x i).val < 2)

example : lamLowOk ![0, 2] = ![true, false] := by decide

/-- `lamLowOk` satisfies the low boundary condition: the sign that is `-1` at `![0, 2]`
belongs to coordinate `1`, whose value is not `0`. -/
example : BoundaryLow lamLowOk := by decide

/-- A labelling of `[3]^2` that looks only at coordinate `0`. It gives the point
`![2, 0]` the label `![false, false]`. -/
def lamLowBad : Labelling 2 3 := fun x _ => decide ((x 0).val = 0)

example : lamLowBad ![2, 0] = ![false, false] := by decide

/-- Must fail: `lamLowBad` violates the low boundary condition, because coordinate `1` of
`![2, 0]` is `0` and sign `1` of its label is `-1`. -/
example : ¬ BoundaryLow lamLowBad := by decide

/-- `lamLowOk` satisfies both boundary conditions. -/
example : BoundaryLow lamLowOk ∧ BoundaryHigh lamLowOk := by decide

/-- Must fail: a low boundary condition that forces the whole label is too strong. At the
corner `![0, 2]` it wants sign `1` to be `+1`, and the high boundary condition wants it to
be `-1`, so no labelling satisfies both. -/
example : ¬ ∃ lam : Labelling 2 3,
    (∀ (x : Point 2 3) (i : Fin 2), (x i).val = 0 → ∀ j, lam x j = true) ∧
      BoundaryHigh lam := by
  rintro ⟨lam, hlow, hhigh⟩
  have hTrue := hlow ![0, 2] 0 rfl 1
  have hFalse := hhigh ![0, 2] 1 rfl
  rw [hTrue] at hFalse
  exact absurd hFalse (by decide)

/-- Two equal points form a candidate for `N = 2`: distinctness is not required. -/
example : Candidate 2 3 := ![![0, 1], ![0, 1]]

/-- Pitfall: at type `Fin 3` the numeral `3` is `0`, so `![0, 3]` is the point `![0, 0]`. -/
example : (![0, 3] : Point 2 3) = ![0, 0] := by decide

/-- A diagonal step is within distance `1`. -/
example : Close (![![0, 0], ![1, 1]] : Candidate 2 3) := by decide

/-- A point is within distance `1` of itself. -/
example : Close (![![1, 1], ![1, 1]] : Candidate 2 3) := by decide

/-- Must fail: two points whose first coordinates differ by `2` are not close. -/
example : ¬ Close (![![0, 0], ![2, 0]] : Candidate 2 3) := by decide

/-- The inequality that fails for the last candidate: `j = 1`, `k = 0`, `i = 0`. With
`j = 0`, `k = 1` the inequality `0 ≤ 2 + 1` holds, so both orders are needed. -/
example : ¬ ((![![0, 0], ![2, 0]] : Candidate 2 3) 1 0).val ≤
    ((![![0, 0], ![2, 0]] : Candidate 2 3) 0 0).val + 1 := by decide

/-- The labels `(+1, +1)` and `(-1, -1)` cover all labels. -/
example : Cover lamLowOk ![![1, 1], ![2, 2]] := by decide

/-- The labels `(+1, -1)` and `(-1, +1)` cover all labels. -/
example : Cover lamLowOk ![![1, 2], ![2, 1]] := by decide

/-- Must fail: the labels `(+1, +1)` and `(-1, +1)` do not cover all labels, the sign `-1`
is missing in coordinate `1`. -/
example : ¬ Cover lamLowOk ![![1, 1], ![2, 1]] := by decide

/-- Must fail: reading "cover all labels" as "every label occurs" is too strong. For
`N = 2` no two labels are all four labels. -/
example : ¬ ∃ ls : Fin 2 → Label 2, ∀ l : Label 2, ∃ j, ls j = l := by decide

/-- Example 1: `lamLowOk` is an instance on `[3]^2`, both boundary conditions hold. -/
def inst1 : Instance 2 3 := ⟨lamLowOk, by decide, by decide⟩

/-- The points `![1, 1]` and `![2, 2]`, labels `(+1, +1)` and `(-1, -1)`, are a solution. -/
example : inst1.IsSolution ![![1, 1], ![2, 2]] := by decide

/-- The points `![1, 2]` and `![2, 1]`, labels `(+1, -1)` and `(-1, +1)`, are a solution. -/
example : inst1.IsSolution ![![1, 2], ![2, 1]] := by decide

set_option maxRecDepth 100000 in
/-- These are all: the two pairs, each in two orders, are the four solutions among the
`81` candidates. -/
example : (Finset.univ.filter fun xs : Candidate 2 3 => inst1.IsSolution xs).card = 4 := by
  decide

/-- Example 1: the instance on `[3]^2` with the labelling `lamLowOk`. Both boundary
conditions hold by `decide`. -/
def ex1 : Instance 2 3 := ⟨lamLowOk, by decide, by decide⟩

/-- The points `![1, 1]` and `![2, 2]` are a solution of example 1: a diagonal step, with
labels `(+1, +1)` and `(-1, -1)`. -/
example : ex1.IsSolution ![![1, 1], ![2, 2]] := by decide

/-- The points `![1, 2]` and `![2, 1]` are a solution of example 1: a diagonal step, with
labels `(+1, -1)` and `(-1, +1)`. -/
example : ex1.IsSolution ![![1, 2], ![2, 1]] := by decide

/-- Example 1 has exactly four solutions: the two pairs above, each in both orders. -/
example : (Finset.univ.filter fun xs : Candidate 2 3 => ex1.IsSolution xs).card = 4 := by
  decide

/-- The labelling of `[2]^3` forced by the boundary conditions: sign `i` is `+1` exactly
when coordinate `i` is the low value. -/
def lamCube : Labelling 3 2 := fun x i => decide ((x i).val = 0)

/-- Example 2: the instance on `[2]^3`. -/
def ex2 : Instance 3 2 := ⟨lamCube, by decide, by decide⟩

/-- On `[2]^3` the boundary conditions leave no choice: every labelling that satisfies
both is `lamCube`. -/
example : ∀ lam : Labelling 3 2, BoundaryLow lam → BoundaryHigh lam → lam = lamCube := by
  intro lam hlow hhigh
  funext x i
  have hx := (x i).isLt
  by_cases h : (x i).val = 0
  · simp [lamCube, h, hlow x i h]
  · have h1 : (x i).val = 2 - 1 := by omega
    simp [lamCube, h, hhigh x i h1]

example : lamCube ![0, 1, 0] = ![true, false, true] := by decide

/-- Opposite corners of the cube are close: every coordinate differs by `1`. -/
example : Close (![![0, 0, 0], ![1, 1, 1], ![0, 0, 0]] : Candidate 3 2) := by decide

/-- A solution of example 2 with a repeated point: the labels `(+1,+1,+1)` and
`(-1,-1,-1)` already cover all labels. -/
example : ex2.IsSolution ![![0, 0, 0], ![1, 1, 1], ![0, 0, 0]] := by decide

/-- Must fail: the labels `(+1,+1,+1)`, `(+1,+1,-1)`, `(+1,-1,+1)` do not cover all
labels, the sign `-1` is missing in coordinate `0`. -/
example : ¬ ex2.IsSolution ![![0, 0, 0], ![0, 0, 1], ![0, 1, 0]] := by decide

/-- The labelling of `[3]^2` that gives every point the label `(+1, +1)`. -/
def lamAllPlus : Labelling 2 3 := fun _ _ => true

/-- Control: `lamAllPlus` satisfies the low boundary condition. -/
example : BoundaryLow lamAllPlus := by decide

/-- Must fail: `lamAllPlus` violates the high boundary condition, so no `Instance` has it
as its labelling. -/
example : ¬ BoundaryHigh lamAllPlus := by decide

/-- One place where it breaks: coordinate `0` of `![2, 2]` is the high value and sign `0`
is `+1`. -/
example : ((![2, 2] : Point 2 3) 0).val = 3 - 1 ∧ lamAllPlus ![2, 2] 0 = true := by decide

/-- Must fail: without the boundary conditions there need not be a solution. No candidate
covers all labels under `lamAllPlus`, because the sign `-1` never occurs. -/
example : ¬ ∃ xs : Candidate 2 3, Cover lamAllPlus xs := by decide

/-- The far corners of example 1 cover all labels: `(+1, +1)` and `(-1, -1)`. -/
example : Cover ex1.lam ![![0, 0], ![2, 2]] := by decide

/-- Must fail: the far corners are not close. -/
example : ¬ Close (![![0, 0], ![2, 2]] : Candidate 2 3) := by decide

/-- Must fail: the far corners are not a solution of example 1. -/
example : ¬ ex1.IsSolution ![![0, 0], ![2, 2]] := by decide

end TfnpLean.StrongSperner.Tests
