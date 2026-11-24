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

end TfnpLean.StrongSperner.Tests
