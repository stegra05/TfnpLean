/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.Problems
public import TfnpLean.Tests.EndOfLine
public import TfnpLean.Tests.StrongSperner
public import TfnpLean.Tests.PureCircuit

/-!
# Tests: the problems as search problems

For each problem, one instance from its own test file is wrapped as an input of the
search problem, and the search problem accepts and rejects the same candidates as the
instance does. The wrapping adds the size and nothing else; for StrongSperner it also adds
the proof that the sizes are at least `2`, and the cases below show what the smaller sizes
would let in (`docs/DESIGN.md`, D32).
-/

public section

namespace TfnpLean.Tests

open PureCircuit PureCircuit.Tests in
/-- Pure-Circuit: on the three-node instance the search problem accepts exactly what the
instance accepts. -/
example : ∀ a : Fin 3 → Value, (problem norPurify).IsSolution ⟨3, threeNode⟩ a ↔
    threeNode.IsSolution a :=
  fun _ => Iff.rfl

open EndOfLine EndOfLine.Tests in
/-- End-of-Line: on the two-bit example the search problem agrees with the instance. -/
example : ∀ x : Vertex 2, problem.IsSolution ⟨2, example₁⟩ x ↔ example₁.IsSolution x :=
  fun _ => Iff.rfl

open StrongSperner StrongSperner.Tests in
/-- StrongSperner: on example 1 the search problem agrees with the instance. Its input
carries `N = 2`, `M = 3` and the proof that both are at least `2`. -/
example : ∀ xs : Candidate 2 3,
    problem.IsSolution ⟨⟨2, 3, ex1⟩, by decide⟩ xs ↔ ex1.IsSolution xs :=
  fun _ => Iff.rfl

/-! ### Why a StrongSperner input has `N ≥ 2` and `M ≥ 2` -/

section Sizes

open StrongSperner

/-- **Must fail, `M = 0`.** The grid `[0]^1` has no point, so every labelling satisfies
both boundary conditions and there is an instance, but there is no candidate at all. -/
example : Nonempty (Instance 1 0) ∧ IsEmpty (Candidate 1 0) :=
  ⟨⟨⟨fun _ _ => true, fun x i => (x i).elim0, fun x i => (x i).elim0⟩⟩,
    ⟨fun xs => (xs 0 0).elim0⟩⟩

/-- **Must fail, `N = 1`.** A candidate is one point, and one point shows one sign: no
instance on a line `[M]^1` has a solution. -/
example {M : ℕ} (I : Instance 1 M) (xs : Candidate 1 M) : ¬ I.IsSolution xs := by
  rintro ⟨-, h⟩
  obtain ⟨j, hj⟩ := h 0 true
  obtain ⟨k, hk⟩ := h 0 false
  rw [Subsingleton.elim j k] at hj
  simp [hj] at hk

/-- The line `[2]^1` has an instance, so the case above is not empty. -/
example : Nonempty (Instance 1 2) :=
  ⟨⟨fun x i => decide ((x i).val = 0), by decide, by decide⟩⟩

/-- **`M = 1`.** With one coordinate value the two boundary conditions ask for both signs
at the same point: there is no instance, so leaving `M = 1` out loses nothing. -/
example {N : ℕ} : IsEmpty (Instance (N + 1) 1) :=
  ⟨fun I => by
    have h₁ := I.low (fun _ => 0) 0 rfl
    have h₂ := I.high (fun _ => 0) 0 rfl
    simp [h₁] at h₂⟩

/-- **`N = 0`.** The empty candidate solves the one instance: trivial, and left out. -/
example (I : Instance 0 2) : I.IsSolution (fun i => i.elim0) :=
  ⟨fun j => j.elim0, fun i => i.elim0⟩

end Sizes

end TfnpLean.Tests
