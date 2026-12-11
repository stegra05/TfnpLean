/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.Results.PureCircuitToBimatrixPolyTime
public import Mathlib.Data.Fin.VecNotation

/-!
# Tests: PureCircuit to BimatrixNash reduction

Concrete end-to-end check on a 3-node Pure-Circuit instance (`PURIFY(0 -> 1, 2)`,
`NOR(1, 2 -> 0)`), together with a must-fail counterexample showing that replacing `M = 10n`
with `M = 1` violates both the mass lower bound and Pure-Circuit soundness.
-/

public section

namespace TfnpLean.PureCircuit.Tests

open TfnpLean.BimatrixNash

/-- A 3-node Pure-Circuit instance over `{NOR, PURIFY}` with no pure solution:
`PURIFY(0 -> 1, 2)` and `NOR(1, 2 -> 0)`. -/
def cycleInstance : Instance norPurify 3 where
  gates := {.purify 0 1 2, .nor 1 2 0}
  allowed := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> decide
  distinct := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> decide
  output_unique := by
    intro i
    fin_cases i
    · refine ⟨.nor 1 2 0, by simp [Gate.outputs], ?_⟩
      rintro g ⟨hg, hout⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl <;> simp [Gate.outputs] at hout ⊢
    · refine ⟨.purify 0 1 2, by simp [Gate.outputs], ?_⟩
      rintro g ⟨hg, hout⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl <;> simp [Gate.outputs] at hout ⊢
    · refine ⟨.purify 0 1 2, by simp [Gate.outputs], ?_⟩
      rintro g ⟨hg, hout⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl <;> simp [Gate.outputs] at hout ⊢

/-- Target dimensions of `toBimatrixInstance ⟨3, cycleInstance⟩` are `6 × 6`. -/
example : (toBimatrixInstance ⟨3, cycleInstance⟩).1 = 6 ∧
    (toBimatrixInstance ⟨3, cycleInstance⟩).2.1 = 6 := ⟨rfl, rfl⟩

/-- Concrete rational Nash equilibrium `(xEq, yEq)` for `toBimatrixInstance ⟨3, cycleInstance⟩`. -/
def xEq : Strategy 6 := ![29 / 175, 29 / 175, 29 / 175, 29 / 175, 59 / 175, 0]

/-- Column equilibrium strategy for `toBimatrixInstance ⟨3, cycleInstance⟩`. -/
def yEq : Strategy 6 := ![1 / 4, 1 / 12, 7 / 40, 1 / 6, 13 / 40, 0]

private theorem gateOfNode_cycle_0 : gateOfNode cycleInstance 0 = .nor 1 2 0 :=
  (eq_gateOfNode cycleInstance 0 (by simp [cycleInstance]) (by simp [Gate.outputs])).symm

private theorem gateOfNode_cycle_1 : gateOfNode cycleInstance 1 = .purify 0 1 2 :=
  (eq_gateOfNode cycleInstance 1 (by simp [cycleInstance]) (by simp [Gate.outputs])).symm

private theorem gateOfNode_cycle_2 : gateOfNode cycleInstance 2 = .purify 0 1 2 :=
  (eq_gateOfNode cycleInstance 2 (by simp [cycleInstance]) (by simp [Gate.outputs])).symm

/-- `(xEq, yEq)` is an exact mixed Nash equilibrium of the target `6 × 6` game. -/
example : (toBimatrixInstance ⟨3, cycleInstance⟩).2.2.IsSolution (xEq, yEq) := by
  dsimp only [toBimatrixInstance, BimatrixNash.Instance.IsSolution, IsMixedStrategy]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [xEq]
  · simp [Fin.sum_univ_six, xEq]; norm_num
  · intro j; fin_cases j <;> norm_num [yEq]
  · simp [Fin.sum_univ_six, yEq]; norm_num
  · intro i
    fin_cases i <;>
      simp [BimatrixNash.Instance.rowPayoff, BimatrixNash.Instance.rowPurePayoff,
        Fin.sum_univ_six, bimatrixA, gateOfNode_cycle_0, gateOfNode_cycle_1,
        gateOfNode_cycle_2, gatePolyPayoff, xEq, yEq] <;>
      norm_num
  · intro j
    fin_cases j <;>
      simp [BimatrixNash.Instance.colPayoff, BimatrixNash.Instance.colPurePayoff,
        Fin.sum_univ_six, bimatrixB, xEq, yEq] <;>
      norm_num

/-- Decoding `xEq` produces `(⊥, ⊥, 0)`, which satisfies every gate in `cycleInstance`. -/
example : cycleInstance.IsSolution (backPureCircuit ⟨3, cycleInstance⟩ (xEq, yEq)) := by
  intro g hg
  simp only [cycleInstance, Finset.mem_insert, Finset.mem_singleton] at hg
  have hdec0 : backPureCircuit ⟨3, cycleInstance⟩ (xEq, yEq) 0 = .bot := by
    simp [backPureCircuit, decodePureCircuit, nodeIdx, xEq]
  have hdec1 : backPureCircuit ⟨3, cycleInstance⟩ (xEq, yEq) 1 = .bot := by
    simp [backPureCircuit, decodePureCircuit, nodeIdx, xEq]
  have hdec2 : backPureCircuit ⟨3, cycleInstance⟩ (xEq, yEq) 2 = .zero := by
    simp [backPureCircuit, decodePureCircuit, nodeIdx, xEq]
  rcases hg with rfl | rfl
  · simp [Gate.Satisfied, Value.IsPure, hdec0, hdec1, hdec2]
  · simp [Gate.Satisfied, hdec0, hdec1, hdec2]

/-- Must-fail (PCBM): replacing the shift `M = 10n` by `M = 1` admits a Nash equilibrium
whose decoded assignment violates `cycleInstance`. -/
noncomputable def weakShiftGame : BimatrixNash.Instance 6 6 where
  A r c :=
    let i : Fin 3 := ⟨r.val / 2, by omega⟩
    let s : Fin 2 := ⟨r.val % 2, by omega⟩
    let j : Fin 3 := ⟨c.val / 2, by omega⟩
    let t : Fin 2 := ⟨c.val % 2, by omega⟩
    gatePolyPayoff (gateOfNode cycleInstance i) i j s t + if i = j then 1 else 0
  B r c :=
    let i : Fin 3 := ⟨r.val / 2, by omega⟩
    let s : Fin 2 := ⟨r.val % 2, by omega⟩
    let j : Fin 3 := ⟨c.val / 2, by omega⟩
    let t : Fin 2 := ⟨c.val % 2, by omega⟩
    (if i = j ∧ s = t then 1 else 0) + if i ≠ j then 1 else 0
  hm := by decide
  hn := by decide

example :
    let xBad : Strategy 6 := ![0, 1, 0, 0, 0, 0]
    let yBad : Strategy 6 := ![0, 0, 0, 0, 1, 0]
    weakShiftGame.IsSolution (xBad, yBad) ∧
      ¬ cycleInstance.IsSolution (decodePureCircuit (n := 3) xBad) := by
  intro xBad yBad
  refine ⟨?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num [xBad]
    · simp [Fin.sum_univ_six, xBad]
    · intro j; fin_cases j <;> norm_num [yBad]
    · simp [Fin.sum_univ_six, yBad]
    · intro i
      fin_cases i <;>
        simp [BimatrixNash.Instance.rowPayoff, BimatrixNash.Instance.rowPurePayoff,
          Fin.sum_univ_six, weakShiftGame, gateOfNode_cycle_0, gateOfNode_cycle_1,
          gateOfNode_cycle_2, gatePolyPayoff, xBad, yBad]
    · intro j
      fin_cases j <;>
        simp [BimatrixNash.Instance.colPayoff, BimatrixNash.Instance.colPurePayoff,
          Fin.sum_univ_six, weakShiftGame, xBad, yBad]
  · intro hsol
    have hnor := hsol (.nor 1 2 0) (by simp [cycleInstance])
    have h0 : decodePureCircuit (n := 3) xBad 0 = .one := by
      simp [decodePureCircuit, nodeIdx, xBad]
    have h1 : decodePureCircuit (n := 3) xBad 1 = .one := by
      simp [decodePureCircuit, nodeIdx, xBad]
    have heq := hnor.2 (Or.inl h1)
    rw [h0] at heq
    simp at heq

end TfnpLean.PureCircuit.Tests
