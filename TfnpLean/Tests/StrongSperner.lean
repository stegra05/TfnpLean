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
-/

public section

namespace TfnpLean.StrongSperner.Tests

/-- The grid `[3]^2` has `3^2 = 9` points. -/
example : Fintype.card (Point 2 3) = 9 := by decide

/-- The grid `[2]^3` has `2^3 = 8` points. -/
example : Fintype.card (Point 3 2) = 8 := by decide

end TfnpLean.StrongSperner.Tests
