/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.StrongSpernerEncoded
public import Mathlib.Data.Fin.VecNotation

/-!
# Tests: StrongSperner written down

Points as bits and a labelling computed by a circuit, worked by hand and checked by
`decide`, following `docs/CHECKING.md`.

By hand: a coordinate below `M` takes `0, 1, 2, 2, 3` bits for `M = 1, 2, 3, 4, 5`. In
`[3]^2` a coordinate takes two bits, lowest first, so the point `(2, 1)` is `01 10`. On
the cube `[2]^3` a coordinate is one bit and the boundary conditions force sign `i` to be
`+1` exactly when coordinate `i` is `0` (example 2 of `TfnpLean.Tests.StrongSperner`): the
circuit is three NOT gates, one per input.

* **Example:** the widths above; the bits of `(2, 1)`.
* **Example:** the circuit of three NOT gates computes the labelling of the cube, is an
  instance, and has the solution of example 2.
* **Example:** a candidate as numbers.
* **Example:** the square `[2]^2` with two NOT gates as an input of the two-dimensional
  problem; the reduction to the problem with `M` in binary writes `N = 2` in front.
* **Example:** the cube is an input of the problem on circuits; the sizes `N = 1`, `M = 2`
  are not the sizes of an input (D32).
* **Must fail:** the circuit that copies its inputs breaks the first boundary condition.
* **Mutation:** with one bit per coordinate for `M = 3` the coordinates `0` and `2` are
  written the same.

## References

* [DFHM24, Definition 2, p. 10].
-/

public section

namespace TfnpLean.StrongSperner.Tests.Encoded

open Cslib.Circuits

/-- A coordinate takes `0, 1, 2, 2, 3` bits for `M = 1, 2, 3, 4, 5`. -/
example : width 1 = 0 ∧ width 2 = 1 ∧ width 3 = 2 ∧ width 4 = 2 ∧ width 5 = 3 := by decide

/-- In `[3]^2` the point `(2, 1)` is `01 10`: each coordinate lowest bit first. -/
example : List.ofFn (pointBits (![2, 1] : Point 2 3)) = [false, true, true, false] := by decide

/-- Three NOT gates, gate `i` on input `i`, output `i` from gate `i`. -/
def notCircuit : Circuit Boolean.signature 3 3 where
  program := .gate (.gate (.gate .empty ⟨.not, fun _ => .input 0⟩) ⟨.not, fun _ => .input 1⟩)
    ⟨.not, fun _ => .input 2⟩
  outputs := fun i => .gate i

/-- The same circuit as a circuit for a labelling of the cube `[2]^3`: three coordinates of
one bit each. -/
def cubeCircuit : LabelCircuit 3 2 := notCircuit

/-- It computes the labelling of the cube: sign `i` is `+1` exactly when coordinate `i`
is `0`. -/
example : ∀ (x : Point 3 2) (i : Fin 3), labelling cubeCircuit x i = decide ((x i).val = 0) := by
  decide

/-- The cube as an instance given by a circuit. -/
def cube : CircuitInstance 3 2 := ⟨cubeCircuit, by decide, by decide⟩

/-- The solution of example 2: opposite corners, one of them twice. -/
example : cube.toInstance.IsSolution ![![0, 0, 0], ![1, 1, 1], ![0, 0, 0]] := by decide

/-- That candidate as numbers. -/
example : coords (![![0, 0, 0], ![1, 1, 1], ![0, 0, 0]] : Candidate 3 2) =
    [[0, 0, 0], [1, 1, 1], [0, 0, 0]] := by decide

/-- The input as numbers: `N = 3`, `M = 2`, then the code of the circuit. -/
example : (toCode ⟨3, 2, cube⟩).1 = 3 ∧ (toCode ⟨3, 2, cube⟩).2.1 = 2 := ⟨rfl, rfl⟩

/-- The circuit that copies its three inputs. -/
def copyCircuit : LabelCircuit 3 2 := Circuit.id Boolean.signature 3

/-- **Must fail.** Copying the inputs gives sign `-1` where a coordinate is `0`: the first
boundary condition fails, so this circuit is no instance. -/
example : ¬ BoundaryLow (labelling copyCircuit) := by decide

/-- **Mutation.** One bit per coordinate is too few for `M = 3`: the coordinates `0` and
`2` have the same lowest bit. With `width 3 = 2` bits they differ. -/
example : (0 : ℕ).testBit 0 = (2 : ℕ).testBit 0 ∧
    pointBits (![0, 0] : Point 2 3) ≠ pointBits (![2, 0] : Point 2 3) := by decide

/-! ### Two dimensions -/

/-- Two NOT gates, gate `i` on input `i`. -/
def notCircuit₂ : Circuit Boolean.signature 2 2 where
  program := .gate (.gate .empty ⟨.not, fun _ => .input 0⟩) ⟨.not, fun _ => .input 1⟩
  outputs := fun i => .gate i

/-- The square `[2]^2`: sign `i` is `+1` exactly when coordinate `i` is `0`. -/
def square : CircuitInstance 2 2 := ⟨(notCircuit₂ : LabelCircuit 2 2), by decide, by decide⟩

/-- Opposite corners solve the square: labels `(+1,+1)` and `(-1,-1)`. Two neighbouring
corners do not: one sign is missing in one coordinate. -/
example : square.toInstance.IsSolution ![![0, 0], ![1, 1]] ∧
    ¬ square.toInstance.IsSolution ![![0, 0], ![1, 0]] := by decide

/-- As an input of the problem with `M` in binary it is `N = 2`, `M = 2` and the same
circuit, so it has the same solutions. An input carries the proof that its sizes are at
least `2`. -/
example : twoDimToBinary.f ⟨⟨2, square⟩, le_rfl⟩ = ⟨⟨2, 2, square⟩, le_rfl, le_rfl⟩ :=
  rfl

/-- The cube is an input of the problem on circuits: `N = 3` and `M = 2` are at least `2`,
and the problem accepts what the instance accepts. -/
example : ∀ xs : Candidate 3 2, circuitProblem.IsSolution ⟨⟨3, 2, cube⟩, by decide⟩ xs ↔
    cube.toInstance.IsSolution xs :=
  fun _ => Iff.rfl

/-- **Must fail.** The sizes `N = 1`, `M = 2` are not the sizes of an input. -/
example : ¬ ((2 : ℕ) ≤ 1 ∧ 2 ≤ 2) := by decide

end TfnpLean.StrongSperner.Tests.Encoded
