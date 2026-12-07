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
instance does. The wrapping adds the size and nothing else.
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
carries both `N = 2` and `M = 3`. -/
example : ∀ xs : Candidate 2 3, problem.IsSolution ⟨2, 3, ex1⟩ xs ↔ ex1.IsSolution xs :=
  fun _ => Iff.rfl

end TfnpLean.Tests
