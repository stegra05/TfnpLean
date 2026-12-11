/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.Results.BimatrixNashToEndOfLinePolyTime
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.NormNum

/-!
# Tests: Self-contained oriented Lemke-Howson walk and extraction

Tests the raw Lemke-Howson path functions (`rawPredBits`, `rawSuccBits`, `rawExtractNash`) and
typed reduction declarations on three concrete `2 × 2` bimatrix games:

1. **Matching Pennies**: unique mixed Nash equilibrium `(1/2, 1/2), (1/2, 1/2)`.
2. **Battle of the Sexes**: path starting at origin (dropping label `0`) finds a pure Nash
   equilibrium (`(![0, 1], ![0, 1])` or `(![1, 0], ![1, 0])`).
3. **Degenerate constant game (`[[1, 1], [1, 1]]`)**: lexicographic perturbation breaks ties cleanly
   at every vertex and terminates at a valid Nash equilibrium.
-/

public section

namespace TfnpLean.LemkeHowson.Tests

open TfnpLean.BimatrixNash

/-- Eight zero bits encoding the canonical origin `(originB₁, originB₂)` of a `2 × 2` game. -/
def originBits22 : List Bool := List.replicate 8 false

/-- Follow the raw Lemke-Howson successor map for up to `fuel` steps, stopping at a fixed
point. -/
def followLH (raw : RawBimatrix) : ℕ → List Bool → List Bool
  | 0, w => w
  | k + 1, w =>
    let w' := rawSuccBits (raw, w)
    if w' == w then w else followLH raw k w'

/-- Matching Pennies (`2 × 2` zero-sum game). -/
def rawMP : RawBimatrix :=
  ([[1, -1], [-1, 1]], [[-1, 1], [1, -1]])

def instMP : BimatrixNash.Instance 2 2 where
  A := ![![1, -1], ![-1, 1]]
  B := ![![-1, 1], ![1, -1]]
  hm := by decide
  hn := by decide

/-- Battle of the Sexes (`2 × 2` coordination game). -/
def rawBoS : RawBimatrix :=
  ([[2, 0], [0, 1]], [[1, 0], [0, 2]])

def instBoS : BimatrixNash.Instance 2 2 where
  A := ![![2, 0], ![0, 1]]
  B := ![![1, 0], ![0, 2]]
  hm := by decide
  hn := by decide

/-- Degenerate constant game (`[[1, 1], [1, 1]]`) for both players. -/
def rawDeg : RawBimatrix :=
  ([[1, 1], [1, 1]], [[1, 1], [1, 1]])

def instDeg : BimatrixNash.Instance 2 2 where
  A := ![![1, 1], ![1, 1]]
  B := ![![1, 1], ![1, 1]]
  hm := by decide
  hn := by decide

/-- Helper converting a raw `2 × 2` equilibrium `(xs, ys)` to `Candidate 2 2`. -/
def candOfRaw22 (c : RawCandidate) : BimatrixNash.Candidate 2 2 :=
  (![c.1.getD 0 0, c.1.getD 1 0], ![c.2.getD 0 0, c.2.getD 1 0])

/-! ### Matching Pennies checks -/

example : rawPredBits (rawMP, originBits22) = originBits22 := by decide

example : rawSuccBits (rawMP, originBits22) ≠ originBits22 := by decide

example :
    let w := followLH rawMP 12 originBits22
    let half : ℚ := Rat.divInt 1 2
    w ≠ originBits22 ∧ rawSuccBits (rawMP, w) = w ∧
      rawExtractNash (rawMP, w) = ([half, half], [half, half]) := by
  decide

example :
    instMP.IsSolution (candOfRaw22 (rawExtractNash (rawMP, followLH rawMP 12 originBits22))) := by
  have h : rawExtractNash (rawMP, followLH rawMP 12 originBits22) =
      ([Rat.divInt 1 2, Rat.divInt 1 2], [Rat.divInt 1 2, Rat.divInt 1 2]) := by decide
  simp only [Rat.divInt_eq_div] at h
  rw [h]
  simp only [candOfRaw22, List.getD_cons_zero, List.getD_cons_succ,
    BimatrixNash.Instance.IsSolution, BimatrixNash.IsMixedStrategy,
    BimatrixNash.Instance.rowPurePayoff, BimatrixNash.Instance.colPurePayoff,
    BimatrixNash.Instance.rowPayoff, BimatrixNash.Instance.colPayoff, instMP,
    Fin.forall_fin_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  norm_num

/-! ### Battle of the Sexes checks -/

example : rawPredBits (rawBoS, originBits22) = originBits22 := by decide

example : rawSuccBits (rawBoS, originBits22) ≠ originBits22 := by decide

example :
    let w := followLH rawBoS 12 originBits22
    w ≠ originBits22 ∧ rawSuccBits (rawBoS, w) = w := by
  decide

example :
    instBoS.IsSolution
      (candOfRaw22 (rawExtractNash (rawBoS, followLH rawBoS 12 originBits22))) := by
  have h : rawExtractNash (rawBoS, followLH rawBoS 12 originBits22) = ([0, 1], [0, 1]) ∨
      rawExtractNash (rawBoS, followLH rawBoS 12 originBits22) = ([1, 0], [1, 0]) := by
    decide
  rcases h with h | h <;> rw [h] <;>
    simp only [candOfRaw22, List.getD_cons_zero, List.getD_cons_succ,
      BimatrixNash.Instance.IsSolution, BimatrixNash.IsMixedStrategy,
      BimatrixNash.Instance.rowPurePayoff, BimatrixNash.Instance.colPurePayoff,
      BimatrixNash.Instance.rowPayoff, BimatrixNash.Instance.colPayoff, instBoS,
      Fin.forall_fin_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;>
    norm_num

/-! ### Degenerate all-ones game checks -/

example : rawPredBits (rawDeg, originBits22) = originBits22 := by decide

example : rawSuccBits (rawDeg, originBits22) ≠ originBits22 := by decide

example :
    let w := followLH rawDeg 12 originBits22
    w ≠ originBits22 ∧ rawSuccBits (rawDeg, w) = w := by
  decide

example :
    instDeg.IsSolution
      (candOfRaw22 (rawExtractNash (rawDeg, followLH rawDeg 12 originBits22))) := by
  have h : rawExtractNash (rawDeg, followLH rawDeg 12 originBits22) = ([0, 1], [0, 1]) := by
    decide
  rw [h]
  simp only [candOfRaw22, List.getD_cons_zero, List.getD_cons_succ,
    BimatrixNash.Instance.IsSolution, BimatrixNash.IsMixedStrategy,
    BimatrixNash.Instance.rowPurePayoff, BimatrixNash.Instance.colPurePayoff,
    BimatrixNash.Instance.rowPayoff, BimatrixNash.Instance.colPayoff, instDeg,
    Fin.forall_fin_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  norm_num

/-! ### Declaration surface checks -/

example : ReducesTo BimatrixNash.encoded EndOfLine.encoded :=
  BimatrixNash.reducesTo_endOfLine

example {m n : ℕ} (I : BimatrixNash.Instance m n) :
    lhPred (lhSetup I) (origin (lhSetup I)) = origin (lhSetup I) :=
  lhPred_origin (lhSetup I)

example {m n : ℕ} (I : BimatrixNash.Instance m n) :
    lhSucc (lhSetup I) (origin (lhSetup I)) ≠ origin (lhSetup I) :=
  lhSucc_origin_ne (lhSetup I)

end TfnpLean.LemkeHowson.Tests
