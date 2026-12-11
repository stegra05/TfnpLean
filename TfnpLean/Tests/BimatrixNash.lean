/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.BimatrixNash
public import TfnpLean.Problems
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Tests: BimatrixNash examples and must-fail cases

Small bimatrix games worked by hand and checked by `norm_num`, following `docs/CHECKING.md`.

* **Example 1 (Matching Pennies):** `2 × 2` zero-sum game; `(![1/2, 1/2], ![1/2, 1/2])` is a
  solution, and it is the unique solution.
* **Example 2 (Prisoner's Dilemma):** pure Nash equilibrium `(![1, 0], ![1, 0])` (defect/defect)
  is a solution; cooperate/cooperate `(![0, 1], ![0, 1])` is not.
* **Example 3 (Battle of the Sexes):** admits two pure equilibria `(![1, 0], ![1, 0])` and
  `(![0, 1], ![0, 1])`, plus the mixed equilibrium `(![2/3, 1/3], ![1/3, 2/3])`.
* **Example 4 (Degenerate all-zeros game):** every mixed strategy pair is a solution.
* **BM1 (must fail):** non-best-response strategy is rejected.
* **BM2 (must fail):** negative probability is rejected.
* **BM3 (must fail):** probabilities not summing to `1` are rejected.
* **BM4 (must fail):** strictly dominated pure action cannot carry positive weight.
-/

public section

namespace TfnpLean.BimatrixNash.Tests

/-- Matching Pennies: row wins on matching sides, column wins on mismatching sides. -/
def matchingPennies : Instance 2 2 where
  A := ![![1, -1], ![-1, 1]]
  B := ![![-1, 1], ![1, -1]]
  hm := by decide
  hn := by decide

/-- `(1/2, 1/2), (1/2, 1/2)` is a Nash equilibrium of Matching Pennies. -/
example : matchingPennies.IsSolution (![1 / 2, 1 / 2], ![1 / 2, 1 / 2]) := by
  simp only [Instance.IsSolution, IsMixedStrategy, Instance.rowPurePayoff,
    Instance.colPurePayoff, Instance.rowPayoff, Instance.colPayoff, matchingPennies,
    Fin.forall_fin_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  norm_num

/-- BM1 (must fail): `(! [1, 0], ![1, 0])` is not a Nash equilibrium of Matching Pennies because
column action `1` gives payoff `1 > -1`. -/
example : ¬ matchingPennies.IsSolution (![1, 0], ![1, 0]) := by
  simp only [Instance.IsSolution, IsMixedStrategy, Instance.rowPurePayoff,
    Instance.colPurePayoff, Instance.rowPayoff, Instance.colPayoff, matchingPennies,
    Fin.forall_fin_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  norm_num

/-- BM2 (must fail): negative probability `(-1/2, 3/2)` is rejected even though entries sum to
`1`. -/
example : ¬ IsMixedStrategy (![-1 / 2, 3 / 2] : Strategy 2) := by
  simp only [IsMixedStrategy, Fin.forall_fin_two, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- BM3 (must fail): probabilities `(1/3, 1/3)` summing to `2/3 ≠ 1` are rejected. -/
example : ¬ IsMixedStrategy (![1 / 3, 1 / 3] : Strategy 2) := by
  simp only [IsMixedStrategy, Fin.forall_fin_two, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- Matching Pennies has a unique Nash equilibrium `(1/2, 1/2), (1/2, 1/2)`. -/
theorem matchingPennies_unique (s : Candidate 2 2) (hs : matchingPennies.IsSolution s) :
    s.1 = ![1 / 2, 1 / 2] ∧ s.2 = ![1 / 2, 1 / 2] := by
  rcases s with ⟨x, y⟩
  have hx0 : 0 ≤ x 0 := hs.1.1 0
  have hx1 : 0 ≤ x 1 := hs.1.1 1
  have hxsum : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hs.1.2
  have hy0 : 0 ≤ y 0 := hs.2.1.1 0
  have hy1 : 0 ≤ y 1 := hs.2.1.1 1
  have hysum : y 0 + y 1 = 1 := by simpa [Fin.sum_univ_two] using hs.2.1.2
  have hcol0 := hs.2.2.2 0
  have hcol1 := hs.2.2.2 1
  have hrow0 := hs.2.2.1 0
  have hrow1 := hs.2.2.1 1
  simp only [matchingPennies, Instance.rowPurePayoff, Instance.colPurePayoff,
    Instance.rowPayoff, Instance.colPayoff, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hrow0 hrow1 hcol0 hcol1
  have hxe : x 0 = 1 / 2 ∧ x 1 = 1 / 2 := by
    by_cases hlt : x 0 < x 1
    · have hy0z : y 0 = 0 := by nlinarith
      rw [hy0z] at hysum
      have hy1o : y 1 = 1 := by linarith
      rw [hy0z, hy1o] at hrow0 hrow1
      nlinarith
    · by_cases hgt : x 1 < x 0
      · have hy1z : y 1 = 0 := by nlinarith
        rw [hy1z] at hysum
        have hy0o : y 0 = 1 := by linarith
        rw [hy0o, hy1z] at hrow0 hrow1
        nlinarith
      · constructor <;> linarith
  have hye : y 0 = 1 / 2 ∧ y 1 = 1 / 2 := by
    rw [hxe.1, hxe.2] at hrow0 hrow1
    by_cases hlt : y 0 < y 1
    · have hx1z : x 1 = 0 := by nlinarith
      linarith [hxe.2]
    · by_cases hgt : y 1 < y 0
      · have hx0z : x 0 = 0 := by nlinarith
        linarith [hxe.1]
      · constructor <;> linarith
  constructor <;> funext i <;> fin_cases i <;> simp [hxe.1, hxe.2, hye.1, hye.2]

/-- Prisoner's Dilemma: action `0` is Defect (dominant), action `1` is Cooperate. -/
def prisonersDilemma : Instance 2 2 where
  A := ![![1, 4], ![0, 3]]
  B := ![![1, 0], ![4, 3]]
  hm := by decide
  hn := by decide

/-- `(Defect, Defect)` is a Nash equilibrium of Prisoner's Dilemma. -/
example : prisonersDilemma.IsSolution (![1, 0], ![1, 0]) := by
  simp only [Instance.IsSolution, IsMixedStrategy, Instance.rowPurePayoff,
    Instance.colPurePayoff, Instance.rowPayoff, Instance.colPayoff, prisonersDilemma,
    Fin.forall_fin_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  norm_num

/-- BM4 (must fail): Cooperate is strictly dominated by Defect, so any equilibrium must
assign zero weight to action `1`. -/
theorem prisonersDilemma_dominated (s : Candidate 2 2) (hs : prisonersDilemma.IsSolution s) :
    s.1 1 = 0 ∧ s.2 1 = 0 := by
  have hy0 : 0 ≤ s.2 0 := hs.2.1.1 0
  have hy1 : 0 ≤ s.2 1 := hs.2.1.1 1
  have hys : s.2 0 + s.2 1 = 1 := by simpa [Fin.sum_univ_two] using hs.2.1.2
  have hx0 : 0 ≤ s.1 0 := hs.1.1 0
  have hx1 : 0 ≤ s.1 1 := hs.1.1 1
  have hxs : s.1 0 + s.1 1 = 1 := by simpa [Fin.sum_univ_two] using hs.1.2
  refine ⟨?_, ?_⟩
  · refine rowPurePayoff_lt_implies_zero prisonersDilemma hs (i := 1) (i' := 0) ?_
    simp only [prisonersDilemma, Instance.rowPurePayoff, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  · refine colPurePayoff_lt_implies_zero prisonersDilemma hs (j := 1) (j' := 0) ?_
    simp only [prisonersDilemma, Instance.colPurePayoff, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith

/-- Battle of the Sexes: two pure equilibria and one mixed equilibrium `(2/3, 1/3), (1/3, 2/3)`. -/
def battleOfSexes : Instance 2 2 where
  A := ![![2, 0], ![0, 1]]
  B := ![![1, 0], ![0, 2]]
  hm := by decide
  hn := by decide

example : battleOfSexes.IsSolution (![1, 0], ![1, 0]) := by
  simp only [Instance.IsSolution, IsMixedStrategy, Instance.rowPurePayoff,
    Instance.colPurePayoff, Instance.rowPayoff, Instance.colPayoff, battleOfSexes,
    Fin.forall_fin_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  norm_num

example : battleOfSexes.IsSolution (![0, 1], ![0, 1]) := by
  simp only [Instance.IsSolution, IsMixedStrategy, Instance.rowPurePayoff,
    Instance.colPurePayoff, Instance.rowPayoff, Instance.colPayoff, battleOfSexes,
    Fin.forall_fin_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  norm_num

example : battleOfSexes.IsSolution (![2 / 3, 1 / 3], ![1 / 3, 2 / 3]) := by
  simp only [Instance.IsSolution, IsMixedStrategy, Instance.rowPurePayoff,
    Instance.colPurePayoff, Instance.rowPayoff, Instance.colPayoff, battleOfSexes,
    Fin.forall_fin_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  norm_num

/-- Degenerate all-zeros `2 × 2` game: arbitrary rational mixed strategies are solutions. -/
def zeroGame : Instance 2 2 where
  A := ![![0, 0], ![0, 0]]
  B := ![![0, 0], ![0, 0]]
  hm := by decide
  hn := by decide

example : zeroGame.IsSolution (![1 / 7, 6 / 7], ![2 / 5, 3 / 5]) := by
  simp only [Instance.IsSolution, IsMixedStrategy, Instance.rowPurePayoff,
    Instance.colPurePayoff, Instance.rowPayoff, Instance.colPayoff, zeroGame,
    Fin.forall_fin_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  norm_num

end TfnpLean.BimatrixNash.Tests
