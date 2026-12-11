/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.BimatrixNashEncoded
public import TfnpLean.Results.ShapleyOrientation
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Nat.Factorial.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-!
# Epsilon-perturbed Lemke-Howson polytopes, lexicographic test, and Nash extraction

Constructs the normalized positive integer payoff matrices `(A', B')`, the `ε`-perturbed
best-response polyhedra `(P₁, P₂)` with `ε = 1 / pertK`, proves boundedness and
nondegeneracy to instantiate `LHSetup m n ℚ`, derives an exact integer lexicographic
determinant test `isValidBasis₁_iff_lex` / `isValidBasis₂_iff_lex`, and extracts exact
rational Nash equilibria satisfying `BimatrixNash.witnessBound`.

## Main definitions

* `LemkeHowson.posA`, `LemkeHowson.posB`: positive integer normalization of `(I.A, I.B)`.
* `LemkeHowson.P₁`, `LemkeHowson.P₂`, `LemkeHowson.lhSetup`: `ε`-perturbed best-response
  polyhedra and bundled `LHSetup m n ℚ`.
* `LemkeHowson.evalPoly`, `LemkeHowson.lexNonneg`, `LemkeHowson.slackTuple₁`,
  `LemkeHowson.slackTuple₂`: Horner polynomial evaluation and integer lexicographic test.
* `LemkeHowson.extractCandidate`: unperturbed Cramer equilibrium extractor.

## Main statements

* `LemkeHowson.isBounded_P₁`, `LemkeHowson.isBounded_P₂`: boundedness of `P₁` and `P₂`.
* `LemkeHowson.isNonDegenerate_P₁`, `LemkeHowson.isNonDegenerate_P₂`: nondegeneracy via
  integer Cramer linear dependence and `pertK` divisibility.
* `LemkeHowson.isValidBasis₁_iff_lex`, `LemkeHowson.isValidBasis₂_iff_lex`: integer
  lexicographic characterization of valid bases.
* `LemkeHowson.isSolution_extractCandidate`: non-origin CL vertices yield Nash equilibria.
* `LemkeHowson.extractCandidate_length_le_witnessBound`: cubic witness-length bound.
-/

@[expose] public section

namespace TfnpLean.LemkeHowson

open scoped BigOperators
open Turing.MultiTapeTM

section Normalization

variable {m n : ℕ} (I : BimatrixNash.Instance m n)

/-- Product of all denominators in matrix `A`. -/
def DA : ℕ :=
  ((List.ofFn fun i : Fin m => List.ofFn fun j : Fin n => (I.A i j).den).flatten).prod

/-- Product of all denominators in matrix `B`. -/
def DB : ℕ :=
  ((List.ofFn fun i : Fin m => List.ofFn fun j : Fin n => (I.B i j).den).flatten).prod

theorem DA_pos : 0 < DA I := by
  unfold DA
  refine List.prod_pos ?_
  intro d hd
  simp only [List.mem_flatten, List.mem_ofFn] at hd
  rcases hd with ⟨row, ⟨i, rfl⟩, hd'⟩
  rcases List.mem_ofFn.mp hd' with ⟨j, rfl⟩
  exact (I.A i j).den_nz |> Nat.pos_of_ne_zero

theorem DB_pos : 0 < DB I := by
  unfold DB
  refine List.prod_pos ?_
  intro d hd
  simp only [List.mem_flatten, List.mem_ofFn] at hd
  rcases hd with ⟨row, ⟨i, rfl⟩, hd'⟩
  rcases List.mem_ofFn.mp hd' with ⟨j, rfl⟩
  exact (I.B i j).den_nz |> Nat.pos_of_ne_zero

theorem den_dvd_DA (i : Fin m) (j : Fin n) : (I.A i j).den ∣ DA I := by
  unfold DA
  refine List.dvd_prod ?_
  simp only [List.mem_flatten, List.mem_ofFn]
  exact ⟨_, ⟨i, rfl⟩, List.mem_ofFn.mpr ⟨j, rfl⟩⟩

theorem den_dvd_DB (i : Fin m) (j : Fin n) : (I.B i j).den ∣ DB I := by
  unfold DB
  refine List.dvd_prod ?_
  simp only [List.mem_flatten, List.mem_ofFn]
  exact ⟨_, ⟨i, rfl⟩, List.mem_ofFn.mpr ⟨j, rfl⟩⟩

/-- Integer-scaled entry `DA * A_{i,j}`. -/
def intEntryA (i : Fin m) (j : Fin n) : ℤ :=
  (I.A i j).num * ((DA I / (I.A i j).den : ℕ) : ℤ)

/-- Integer-scaled entry `DB * B_{i,j}`. -/
def intEntryB (i : Fin m) (j : Fin n) : ℤ :=
  (I.B i j).num * ((DB I / (I.B i j).den : ℕ) : ℤ)

theorem intEntryA_cast (i : Fin m) (j : Fin n) :
    (intEntryA I i j : ℚ) = (DA I : ℚ) * I.A i j := by
  have hdvd : (I.A i j).den ∣ DA I := den_dvd_DA I i j
  have hden0 : ((I.A i j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (I.A i j).den_nz
  have hDA : ((DA I / (I.A i j).den : ℕ) : ℚ) * ((I.A i j).den : ℚ) = (DA I : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  rw [← Rat.num_div_den (I.A i j), ← hDA]
  simp only [intEntryA, Int.cast_mul, Int.cast_natCast]
  field_simp [hden0]

theorem intEntryB_cast (i : Fin m) (j : Fin n) :
    (intEntryB I i j : ℚ) = (DB I : ℚ) * I.B i j := by
  have hdvd : (I.B i j).den ∣ DB I := den_dvd_DB I i j
  have hden0 : ((I.B i j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (I.B i j).den_nz
  have hDB : ((DB I / (I.B i j).den : ℕ) : ℚ) * ((I.B i j).den : ℚ) = (DB I : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  rw [← Rat.num_div_den (I.B i j), ← hDB]
  simp only [intEntryB, Int.cast_mul, Int.cast_natCast]
  field_simp [hden0]

/-- Positive integer additive shift making `A'` strictly positive. -/
def shiftA : ℤ :=
  1 + ((List.ofFn fun i : Fin m =>
    List.ofFn fun j : Fin n => ((intEntryA I i j).natAbs : ℤ)).flatten).sum

/-- Positive integer additive shift making `B'` strictly positive. -/
def shiftB : ℤ :=
  1 + ((List.ofFn fun i : Fin m =>
    List.ofFn fun j : Fin n => ((intEntryB I i j).natAbs : ℤ)).flatten).sum

private theorem int_mem_le_sum {z : ℤ} :
    ∀ {l : List ℤ}, z ∈ l → (∀ y ∈ l, 0 ≤ y) → z ≤ l.sum
  | [], hz, _ => by simp at hz
  | a :: as, hz, hpos => by
    have ha : 0 ≤ a := hpos a List.mem_cons_self
    have has : 0 ≤ as.sum := List.sum_nonneg fun y hy => hpos y (List.mem_cons_of_mem a hy)
    rcases List.mem_cons.mp hz with rfl | hz'
    · simp only [List.sum_cons]; linarith
    · have ih := int_mem_le_sum hz' fun y hy => hpos y (List.mem_cons_of_mem a hy)
      simp only [List.sum_cons]; linarith

theorem intEntryA_natAbs_le_sum (i : Fin m) (j : Fin n) :
    ((intEntryA I i j).natAbs : ℤ) ≤
      ((List.ofFn fun r : Fin m =>
        List.ofFn fun c : Fin n => ((intEntryA I r c).natAbs : ℤ)).flatten).sum := by
  have hmem : ((intEntryA I i j).natAbs : ℤ) ∈
      (List.ofFn fun r : Fin m =>
        List.ofFn fun c : Fin n => ((intEntryA I r c).natAbs : ℤ)).flatten := by
    rw [List.mem_flatten]
    exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, List.mem_ofFn.mpr ⟨j, rfl⟩⟩
  refine int_mem_le_sum hmem fun z hz => ?_
  rw [List.mem_flatten] at hz
  rcases hz with ⟨row, hr, hz'⟩
  rcases List.mem_ofFn.mp hr with ⟨r, rfl⟩
  rcases List.mem_ofFn.mp hz' with ⟨c, rfl⟩
  exact Int.natCast_nonneg _

theorem intEntryB_natAbs_le_sum (i : Fin m) (j : Fin n) :
    ((intEntryB I i j).natAbs : ℤ) ≤
      ((List.ofFn fun r : Fin m =>
        List.ofFn fun c : Fin n => ((intEntryB I r c).natAbs : ℤ)).flatten).sum := by
  have hmem : ((intEntryB I i j).natAbs : ℤ) ∈
      (List.ofFn fun r : Fin m =>
        List.ofFn fun c : Fin n => ((intEntryB I r c).natAbs : ℤ)).flatten := by
    rw [List.mem_flatten]
    exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, List.mem_ofFn.mpr ⟨j, rfl⟩⟩
  refine int_mem_le_sum hmem fun z hz => ?_
  rw [List.mem_flatten] at hz
  rcases hz with ⟨row, hr, hz'⟩
  rcases List.mem_ofFn.mp hr with ⟨r, rfl⟩
  rcases List.mem_ofFn.mp hz' with ⟨c, rfl⟩
  exact Int.natCast_nonneg _

theorem shiftA_pos : 0 < shiftA I := by
  have h0 : 0 ≤ ((List.ofFn fun r : Fin m =>
      List.ofFn fun c : Fin n => ((intEntryA I r c).natAbs : ℤ)).flatten).sum := by
    refine List.sum_nonneg fun z hz => ?_
    rw [List.mem_flatten] at hz
    rcases hz with ⟨row, hr, hz'⟩
    rcases List.mem_ofFn.mp hr with ⟨r, rfl⟩
    rcases List.mem_ofFn.mp hz' with ⟨c, rfl⟩
    exact Int.natCast_nonneg _
  dsimp only [shiftA]; omega

theorem shiftB_pos : 0 < shiftB I := by
  have h0 : 0 ≤ ((List.ofFn fun r : Fin m =>
      List.ofFn fun c : Fin n => ((intEntryB I r c).natAbs : ℤ)).flatten).sum := by
    refine List.sum_nonneg fun z hz => ?_
    rw [List.mem_flatten] at hz
    rcases hz with ⟨row, hr, hz'⟩
    rcases List.mem_ofFn.mp hr with ⟨r, rfl⟩
    rcases List.mem_ofFn.mp hz' with ⟨c, rfl⟩
    exact Int.natCast_nonneg _
  dsimp only [shiftB]; omega

/-- Normalized strictly positive integer payoff matrix `A'`. -/
def posA (i : Fin m) (j : Fin n) : ℤ :=
  intEntryA I i j + shiftA I

/-- Normalized strictly positive integer payoff matrix `B'`. -/
def posB (i : Fin m) (j : Fin n) : ℤ :=
  intEntryB I i j + shiftB I

theorem one_le_posA (i : Fin m) (j : Fin n) : 1 ≤ posA I i j := by
  have h := intEntryA_natAbs_le_sum I i j
  have hneg : -((intEntryA I i j).natAbs : ℤ) ≤ intEntryA I i j := by omega
  dsimp only [posA, shiftA]
  omega

theorem one_le_posB (i : Fin m) (j : Fin n) : 1 ≤ posB I i j := by
  have h := intEntryB_natAbs_le_sum I i j
  have hneg : -((intEntryB I i j).natAbs : ℤ) ≤ intEntryB I i j := by omega
  dsimp only [posB, shiftB]
  omega

theorem posA_cast (i : Fin m) (j : Fin n) :
    (posA I i j : ℚ) = (DA I : ℚ) * I.A i j + (shiftA I : ℚ) := by
  simp [posA, intEntryA_cast]

theorem posB_cast (i : Fin m) (j : Fin n) :
    (posB I i j : ℚ) = (DB I : ℚ) * I.B i j + (shiftB I : ℚ) := by
  simp [posB, intEntryB_cast]

/-- Uniform bound on magnitudes of entries of `M₁Int` and `M₂Int`. -/
def entryBound : ℕ :=
  (2 * max (shiftA I) (shiftB I)).natAbs

theorem one_le_entryBound : 1 ≤ entryBound I := by
  have h1 := shiftA_pos I
  have h2 := shiftB_pos I
  dsimp only [entryBound]
  omega

theorem posA_natAbs_le (i : Fin m) (j : Fin n) :
    (posA I i j).natAbs ≤ entryBound I := by
  have h1 := one_le_posA I i j
  have h2 := intEntryA_natAbs_le_sum I i j
  have hpos : posA I i j < 2 * shiftA I := by
    dsimp only [posA, shiftA]
    omega
  dsimp only [entryBound]
  omega

theorem posB_natAbs_le (i : Fin m) (j : Fin n) :
    (posB I i j).natAbs ≤ entryBound I := by
  have h1 := one_le_posB I i j
  have h2 := intEntryB_natAbs_le_sum I i j
  have hpos : posB I i j < 2 * shiftB I := by
    dsimp only [posB, shiftB]
    omega
  dsimp only [entryBound]
  omega

end Normalization

section MatricesAndBounds

variable {m n : ℕ} (I : BimatrixNash.Instance m n)

/-- Integer constraint matrix `M₁Int` for row player's best-response polyhedron `P₁`:
rows `< m` enforce `-x_r ≤ 0`, rows `m + s` enforce `∑_r B'_{r,s} x_r ≤ 1 + ε^{s+1}`. -/
def M₁Int : Matrix (Fin (m + n)) (Fin m) ℤ :=
  fun k c =>
    if h : k.val < m then
      if k.val = c.val then -1 else 0
    else
      posB I c ⟨k.val - m, by omega⟩

/-- Integer constraint matrix `M₂Int` for column player's best-response polyhedron `P₂`:
rows `< m` enforce `∑_s A'_{r,s} y_s ≤ 1 + ε^{r+1}`, rows `m + s` enforce `-y_s ≤ 0`. -/
def M₂Int : Matrix (Fin (m + n)) (Fin n) ℤ :=
  fun k c =>
    if h : k.val < m then
      posA I ⟨k.val, h⟩ c
    else
      if k.val = m + c.val then -1 else 0

theorem M₁Int_castAdd (r c : Fin m) :
    M₁Int I (Fin.castAdd n r) c = if r = c then -1 else 0 := by
  simp [M₁Int, Fin.ext_iff]

theorem M₁Int_natAdd (s : Fin n) (c : Fin m) :
    M₁Int I (Fin.natAdd m s) c = posB I c s := by
  have h : ¬ m + s.val < m := by omega
  simp [M₁Int, h]

theorem M₂Int_castAdd (r : Fin m) (c : Fin n) :
    M₂Int I (Fin.castAdd n r) c = posA I r c := by
  simp [M₂Int]

theorem M₂Int_natAdd (s c : Fin n) :
    M₂Int I (Fin.natAdd m s) c = if s = c then -1 else 0 := by
  have h : ¬ m + s.val < m := by omega
  simp [M₂Int, h, Fin.ext_iff]

theorem M₁Int_natAbs_le (k : Fin (m + n)) (c : Fin m) :
    (M₁Int I k c).natAbs ≤ entryBound I := by
  have hb := one_le_entryBound I
  dsimp only [M₁Int]
  split_ifs
  · simpa using hb
  · simp
  · exact posB_natAbs_le I c _

theorem M₂Int_natAbs_le (k : Fin (m + n)) (c : Fin n) :
    (M₂Int I k c).natAbs ≤ entryBound I := by
  have hb := one_le_entryBound I
  dsimp only [M₂Int]
  split_ifs
  · exact posA_natAbs_le I _ c
  · simpa using hb
  · simp

/-- Hadamard-free factorial determinant bound for `r × r` integer matrices. -/
theorem det_abs_le {r : ℕ} (X : Matrix (Fin r) (Fin r) ℤ) (H : ℕ)
    (hX : ∀ i j, (X i j).natAbs ≤ H) :
    X.det.natAbs ≤ r.factorial * H ^ r := by
  rw [Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin r),
      (((Equiv.Perm.sign σ : ℤ) * ∏ i : Fin r, X (σ i) i)).natAbs ≤ H ^ r := by
    intro σ
    rw [Int.natAbs_mul]
    have hs : ((Equiv.Perm.sign σ : ℤ)).natAbs = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs, one_mul]
    have hprod : (∏ i : Fin r, X (σ i) i).natAbs = ∏ i : Fin r, (X (σ i) i).natAbs := by
      clear hs hX
      induction (Finset.univ : Finset (Fin r)) using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]
    rw [hprod]
    calc ∏ i : Fin r, (X (σ i) i).natAbs
        ≤ ∏ _i : Fin r, H := Finset.prod_le_prod fun i _ => hX (σ i) i
      _ = H ^ r := by simp
  calc (∑ σ : Equiv.Perm (Fin r), (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin r, X (σ i) i).natAbs
      ≤ ∑ σ : Equiv.Perm (Fin r),
          (((Equiv.Perm.sign σ : ℤ) * ∏ i : Fin r, X (σ i) i)).natAbs := by
        exact Int.natAbs_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin r), H ^ r := Finset.sum_le_sum fun σ _ => hterm σ
    _ = r.factorial * H ^ r := by simp [Fintype.card_perm]

/-- Upper bound `D_max` on any minor of size `≤ max m n` of `M₁Int` or `M₂Int`. -/
def Dmax : ℕ :=
  (max m n).factorial * (entryBound I) ^ (max m n)

theorem Dmax_pos : 0 < Dmax I := by
  unfold Dmax
  exact Nat.mul_pos (Nat.factorial_pos _) (pow_pos (one_le_entryBound I) _)

theorem det_minor_le_Dmax {r : ℕ} (hr : r ≤ max m n) (X : Matrix (Fin r) (Fin r) ℤ)
    (hX : ∀ i j, (X i j).natAbs ≤ entryBound I) :
    X.det.natAbs ≤ Dmax I := by
  refine (det_abs_le X (entryBound I) hX).trans ?_
  unfold Dmax
  exact Nat.mul_le_mul (Nat.factorial_le hr) (Nat.pow_le_pow_right (one_le_entryBound I) hr)

/-- Perturbation denominator `K = 2 * (max m n + 1) * Dmax + 1`. -/
def pertK : ℕ :=
  2 * (max m n + 1) * Dmax I + 1

theorem pertK_pos : 0 < pertK I := by
  unfold pertK; omega

theorem Dmax_lt_pertK : Dmax I < pertK I := by
  have hD := Dmax_pos I
  unfold pertK
  have h1 : Dmax I ≤ 1 * Dmax I := by simp
  have h2 : 1 ≤ 2 * (max m n + 1) := by omega
  nlinarith

/-- Perturbation parameter `ε = 1 / pertK`. -/
def pertEps : ℚ :=
  1 / (pertK I : ℚ)

theorem pertEps_pos : 0 < pertEps I := by
  unfold pertEps
  exact div_pos zero_lt_one (Nat.cast_pos.mpr (pertK_pos I))

theorem pertEps_lt_one : pertEps I < 1 := by
  have hK : (1 : ℚ) < (pertK I : ℚ) := by
    have hD := Dmax_pos I
    have hge : 2 ≤ pertK I := by
      unfold pertK
      have h1 : 1 ≤ 2 * (max m n + 1) := by omega
      nlinarith
    exact_mod_cast hge
  unfold pertEps
  rw [div_lt_one (by positivity)]
  exact hK

/-- Integer basis matrix of `P₁` for basis `B`. -/
def basisMatrixInt₁ (B : Finset (Fin (m + n))) (hB : B.card = m) :
    Matrix (Fin m) (Fin m) ℤ :=
  fun r c => M₁Int I (Polyhedron.sortedBasis B hB r) c

/-- Integer basis matrix of `P₂` for basis `B`. -/
def basisMatrixInt₂ (B : Finset (Fin (m + n))) (hB : B.card = n) :
    Matrix (Fin n) (Fin n) ℤ :=
  fun r c => M₂Int I (Polyhedron.sortedBasis B hB r) c

theorem basisMatrixInt₁_det_le (B : Finset (Fin (m + n))) (hB : B.card = m) :
    (basisMatrixInt₁ I B hB).det.natAbs ≤ Dmax I :=
  det_minor_le_Dmax I (le_max_left m n) _ fun _r c => M₁Int_natAbs_le I _ c

theorem basisMatrixInt₂_det_le (B : Finset (Fin (m + n))) (hB : B.card = n) :
    (basisMatrixInt₂ I B hB).det.natAbs ≤ Dmax I :=
  det_minor_le_Dmax I (le_max_right m n) _ fun _r c => M₂Int_natAbs_le I _ c

end MatricesAndBounds

section PerturbedPolyhedra

variable {m n : ℕ} (I : BimatrixNash.Instance m n)

/-- RHS vector `b₁` for `P₁`: `0` on rows `< m`, `1 + ε^{s+1}` on rows `m + s`. -/
def b₁ (k : Fin (m + n)) : ℚ :=
  if m ≤ k.val then 1 + (pertEps I) ^ (k.val - m + 1) else 0

/-- RHS vector `b₂` for `P₂`: `1 + ε^{r+1}` on rows `r < m`, `0` on rows `≥ m`. -/
def b₂ (k : Fin (m + n)) : ℚ :=
  if k.val < m then 1 + (pertEps I) ^ (k.val + 1) else 0

/-- Perturbed best-response polyhedron `P₁` for the row player in `ℚ^m`. -/
def P₁ : Polyhedron (m + n) m ℚ where
  M := (M₁Int I).map Int.cast
  b := b₁ I

/-- Perturbed best-response polyhedron `P₂` for the column player in `ℚ^n`. -/
def P₂ : Polyhedron (m + n) n ℚ where
  M := (M₂Int I).map Int.cast
  b := b₂ I

theorem basisMatrix_eq_cast₁ (B : Finset (Fin (m + n))) (hB : B.card = m) :
    (P₁ I).basisMatrix B hB = (basisMatrixInt₁ I B hB).map Int.cast := by
  ext r c; rfl

theorem basisMatrix_eq_cast₂ (B : Finset (Fin (m + n))) (hB : B.card = n) :
    (P₂ I).basisMatrix B hB = (basisMatrixInt₂ I B hB).map Int.cast := by
  ext r c; rfl

theorem isBounded_P₁ : (P₁ I).IsBounded := by
  intro u hu
  have hu_nonneg : ∀ i : Fin m, 0 ≤ u i := by
    intro i
    have hrow := hu (Fin.castAdd n i)
    have hmul : (P₁ I).M.mulVec u (Fin.castAdd n i) = -u i := by
      simp only [P₁, Matrix.mulVec, dotProduct, Matrix.map_apply, M₁Int_castAdd]
      rw [Finset.sum_eq_single i]
      · simp
      · intro c _ hci
        simp [Ne.symm hci]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    linarith
  have hj : (⟨0, I.hn⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
  have hsum := hu (Fin.natAdd m ⟨0, I.hn⟩)
  have hmul : (P₁ I).M.mulVec u (Fin.natAdd m ⟨0, I.hn⟩) =
      ∑ i : Fin m, (posB I i ⟨0, I.hn⟩ : ℚ) * u i := by
    simp only [P₁, Matrix.mulVec, dotProduct, Matrix.map_apply, M₁Int_natAdd]
  rw [hmul] at hsum
  have hterm_nonneg : ∀ i : Fin m, 0 ≤ (posB I i ⟨0, I.hn⟩ : ℚ) * u i := fun i =>
    mul_nonneg (by exact_mod_cast (one_le_posB I i _).trans' (by decide)) (hu_nonneg i)
  ext i
  have hle0 : (posB I i ⟨0, I.hn⟩ : ℚ) * u i ≤ 0 := by
    calc (posB I i ⟨0, I.hn⟩ : ℚ) * u i
        ≤ ∑ r : Fin m, (posB I r ⟨0, I.hn⟩ : ℚ) * u r :=
          Finset.single_le_sum (fun r _ => hterm_nonneg r) (Finset.mem_univ i)
      _ ≤ 0 := hsum
  have heq0 : (posB I i ⟨0, I.hn⟩ : ℚ) * u i = 0 := le_antisymm hle0 (hterm_nonneg i)
  have hposB : (posB I i ⟨0, I.hn⟩ : ℚ) ≠ 0 := by
    have := one_le_posB I i ⟨0, I.hn⟩
    exact_mod_cast (by omega : posB I i ⟨0, I.hn⟩ ≠ 0)
  exact (mul_eq_zero.mp heq0).resolve_left hposB

theorem isBounded_P₂ : (P₂ I).IsBounded := by
  intro u hu
  have hu_nonneg : ∀ j : Fin n, 0 ≤ u j := by
    intro j
    have hrow := hu (Fin.natAdd m j)
    have hmul : (P₂ I).M.mulVec u (Fin.natAdd m j) = -u j := by
      simp only [P₂, Matrix.mulVec, dotProduct, Matrix.map_apply, M₂Int_natAdd]
      rw [Finset.sum_eq_single j]
      · simp
      · intro c _ hcj
        simp [Ne.symm hcj]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    linarith
  have hsum := hu (Fin.castAdd n ⟨0, I.hm⟩)
  have hmul : (P₂ I).M.mulVec u (Fin.castAdd n ⟨0, I.hm⟩) =
      ∑ j : Fin n, (posA I ⟨0, I.hm⟩ j : ℚ) * u j := by
    simp only [P₂, Matrix.mulVec, dotProduct, Matrix.map_apply, M₂Int_castAdd]
  rw [hmul] at hsum
  have hterm_nonneg : ∀ j : Fin n, 0 ≤ (posA I ⟨0, I.hm⟩ j : ℚ) * u j := fun j =>
    mul_nonneg (by exact_mod_cast (one_le_posA I _ j).trans' (by decide)) (hu_nonneg j)
  ext j
  have hle0 : (posA I ⟨0, I.hm⟩ j : ℚ) * u j ≤ 0 := by
    calc (posA I ⟨0, I.hm⟩ j : ℚ) * u j
        ≤ ∑ c : Fin n, (posA I ⟨0, I.hm⟩ c : ℚ) * u c :=
          Finset.single_le_sum (fun c _ => hterm_nonneg c) (Finset.mem_univ j)
      _ ≤ 0 := hsum
  have heq0 : (posA I ⟨0, I.hm⟩ j : ℚ) * u j = 0 := le_antisymm hle0 (hterm_nonneg j)
  have hposA : (posA I ⟨0, I.hm⟩ j : ℚ) ≠ 0 := by
    have := one_le_posA I ⟨0, I.hm⟩ j
    exact_mod_cast (by omega : posA I ⟨0, I.hm⟩ j ≠ 0)
  exact (mul_eq_zero.mp heq0).resolve_left hposA

theorem valid_origin₁ : (P₁ I).IsValidBasis (originB₁ m n) := by
  refine ⟨card_originB₁ m n, ?_, ?_⟩
  · have hmat : (P₁ I).basisMatrix (originB₁ m n) (card_originB₁ m n) =
        (-1 : Matrix (Fin m) (Fin m) ℚ) := by
      ext r c
      simp only [Polyhedron.basisMatrix, sortedBasis_originB₁, P₁, Matrix.map_apply,
        M₁Int_castAdd, Matrix.neg_apply, Matrix.one_apply]
      split_ifs <;> norm_num
    rw [hmat, Matrix.det_neg, Matrix.det_one]
    simp
  · intro k
    have hpt : (P₁ I).basisPoint (originB₁ m n) (card_originB₁ m n) = 0 := by
      have hrhs : (P₁ I).basisRhs (originB₁ m n) (card_originB₁ m n) = 0 := by
        ext r
        simp only [Polyhedron.basisRhs, sortedBasis_originB₁, P₁, b₁, Pi.zero_apply]
        rw [Fin.val_castAdd, ite_eq_right_iff]
        intro hlt
        exact absurd hlt (Nat.not_le.mpr r.isLt)
      simp [Polyhedron.basisPoint, hrhs]
    rw [hpt, Matrix.mulVec_zero]
    dsimp only [P₁, b₁]
    split_ifs
    · have hpos := pertEps_pos I
      positivity
    · exact le_rfl

theorem det_origin₁ (h₁ : (originB₁ m n).card = m) :
    ((P₁ I).basisMatrix (originB₁ m n) h₁).det = (-1 : ℚ) ^ m := by
  have hmat : (P₁ I).basisMatrix (originB₁ m n) h₁ = (-1 : Matrix (Fin m) (Fin m) ℚ) := by
    ext r c
    have hsb := sortedBasis_originB₁ m n r
    by_cases hrc : r = c
    · subst hrc
      simp [Polyhedron.basisMatrix, hsb, P₁, M₁Int_castAdd]
    · simp [Polyhedron.basisMatrix, hsb, P₁, M₁Int_castAdd, hrc]
  rw [hmat, Matrix.det_neg, Matrix.det_one, mul_one, Fintype.card_fin]

theorem valid_origin₂ : (P₂ I).IsValidBasis (originB₂ m n) := by
  refine ⟨card_originB₂ m n, ?_, ?_⟩
  · have hmat : (P₂ I).basisMatrix (originB₂ m n) (card_originB₂ m n) =
        (-1 : Matrix (Fin n) (Fin n) ℚ) := by
      ext r c
      simp only [Polyhedron.basisMatrix, sortedBasis_originB₂, P₂, Matrix.map_apply,
        M₂Int_natAdd, Matrix.neg_apply, Matrix.one_apply]
      split_ifs <;> norm_num
    rw [hmat, Matrix.det_neg, Matrix.det_one]
    simp
  · intro k
    have hpt : (P₂ I).basisPoint (originB₂ m n) (card_originB₂ m n) = 0 := by
      have hrhs : (P₂ I).basisRhs (originB₂ m n) (card_originB₂ m n) = 0 := by
        ext r
        simp only [Polyhedron.basisRhs, sortedBasis_originB₂, P₂, b₂, Pi.zero_apply]
        rw [Fin.val_natAdd, ite_eq_right_iff]
        intro hlt
        exact absurd hlt (Nat.not_lt.mpr (Nat.le_add_right m r.val))
      simp [Polyhedron.basisPoint, hrhs]
    rw [hpt, Matrix.mulVec_zero]
    dsimp only [P₂, b₂]
    split_ifs
    · have hpos := pertEps_pos I
      positivity
    · exact le_rfl

theorem det_origin₂ (h₂ : (originB₂ m n).card = n) :
    ((P₂ I).basisMatrix (originB₂ m n) h₂).det = (-1 : ℚ) ^ n := by
  have hmat : (P₂ I).basisMatrix (originB₂ m n) h₂ = (-1 : Matrix (Fin n) (Fin n) ℚ) := by
    ext r c
    have hsb := sortedBasis_originB₂ m n r
    by_cases hrc : r = c
    · subst hrc
      simp [Polyhedron.basisMatrix, hsb, P₂, M₂Int_natAdd]
    · simp [Polyhedron.basisMatrix, hsb, P₂, M₂Int_natAdd, hrc]
  rw [hmat, Matrix.det_neg, Matrix.det_one, mul_one, Fintype.card_fin]

end PerturbedPolyhedra

section NonDegeneracy

open Classical in
private theorem exists_int_dependence {N d : ℕ} (MInt : Matrix (Fin N) (Fin d) ℤ)
    (H D : ℕ) (hM : ∀ k c, (MInt k c).natAbs ≤ H)
    (hD : ∀ r ≤ d, r.factorial * H ^ r ≤ D)
    {J : Finset (Fin N)} (hJ : d + 1 ≤ J.card) :
    ∃ coeff : Fin N → ℤ, coeff ≠ 0 ∧ (∀ k, k ∉ J → coeff k = 0) ∧
      (∀ k, (coeff k).natAbs ≤ D) ∧
      (∑ k : Fin N, (coeff k : ℚ) • (MInt.map (Int.cast : ℤ → ℚ)) k) = 0 := by
  let M : Matrix (Fin N) (Fin d) ℚ := MInt.map (Int.cast : ℤ → ℚ)
  let indepSet := J.powerset.filter fun (S : Finset (Fin N)) =>
    LinearIndependent ℚ fun k : S => M k.1
  have hempty : ∅ ∈ indepSet := by
    simp only [indepSet, Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset, true_and]
    exact linearIndependent_empty_type
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image indepSet Finset.card ⟨∅, hempty⟩
  simp only [indepSet, Finset.mem_filter, Finset.mem_powerset] at hS_mem
  obtain ⟨hSJ, hS_indep⟩ := hS_mem
  have hS_le_d : S.card ≤ d := by
    have h := hS_indep.fintype_card_le_finrank
    simpa [Module.finrank_fintype_fun_eq_card] using h
  have hk₀_exists : ∃ k₀, k₀ ∈ J \ S := by
    by_contra hnot
    simp only [not_exists, Finset.mem_sdiff] at hnot
    have hsub : J ⊆ S := fun x hx => by by_contra hxS; exact hnot x ⟨hx, hxS⟩
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨k₀, hk₀⟩ := hk₀_exists
  obtain ⟨hk₀J, hk₀S⟩ := Finset.mem_sdiff.mp hk₀
  have hk₀_span : M k₀ ∈ Submodule.span ℚ (Set.range fun k : S => M k.1) := by
    by_contra hnot
    have hS'_mem : insert k₀ S ∈ indepSet := by
      simp only [indepSet, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset_iff.mpr ⟨hk₀J, hSJ⟩, ?_⟩
      rw [Fintype.linearIndependent_iff]
      intro f hf x
      have hf0 : f ⟨k₀, Finset.mem_insert_self k₀ S⟩ = 0 := by
        by_contra hnz
        have hsum : M k₀ = ∑ k : S,
            (-(f ⟨k.1, Finset.mem_insert_of_mem k.2⟩ /
                f ⟨k₀, Finset.mem_insert_self k₀ S⟩)) • M k.1 := by
          have hsp : ∑ y : ↥(insert k₀ S), f y • M y.1 =
              f ⟨k₀, Finset.mem_insert_self k₀ S⟩ • M k₀ +
                ∑ k : S, f ⟨k.1, Finset.mem_insert_of_mem k.2⟩ • M k.1 := by
            let g : Option S ≃ ↥(insert k₀ S) :=
              { toFun := fun o => o.elim ⟨k₀, Finset.mem_insert_self k₀ S⟩ fun k =>
                  ⟨k.1, Finset.mem_insert_of_mem k.2⟩
                invFun := fun y =>
                  if hy : y.1 = k₀ then none
                  else some ⟨y.1, (Finset.mem_insert.mp y.2).resolve_left hy⟩
                left_inv := fun o => by
                  cases o with
                  | none => simp
                  | some k =>
                    have hne : k.1 ≠ k₀ := fun he => hk₀S (he ▸ k.2)
                    simp [hne]
                right_inv := fun y => by
                  by_cases hy : y.1 = k₀
                  · ext; simp [hy]
                  · ext; simp [hy] }
            rw [← g.sum_comp]
            simp [g, Fintype.sum_option]
          rw [hsp] at hf
          have hneg : f ⟨k₀, Finset.mem_insert_self k₀ S⟩ • M k₀ =
              -(∑ k : S, f ⟨k.1, Finset.mem_insert_of_mem k.2⟩ • M k.1) :=
            eq_neg_of_add_eq_zero_left hf
          have hinv := congrArg
            (fun v => (f ⟨k₀, Finset.mem_insert_self k₀ S⟩)⁻¹ • v) hneg
          simp only [smul_smul, inv_mul_cancel₀ hnz, one_smul, ← Finset.sum_neg_distrib,
            Finset.smul_sum] at hinv
          rw [hinv]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [smul_neg, smul_smul, neg_smul]
          congr 2
          rw [div_eq_inv_mul]
        exact hnot (hsum ▸ Submodule.sum_mem _ fun k _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k)))
      have hfS : ∑ k : S, f ⟨k.1, Finset.mem_insert_of_mem k.2⟩ • M k.1 = 0 := by
        let g : Option S ≃ ↥(insert k₀ S) :=
          { toFun := fun o => o.elim ⟨k₀, Finset.mem_insert_self k₀ S⟩ fun k =>
              ⟨k.1, Finset.mem_insert_of_mem k.2⟩
            invFun := fun y =>
              if hy : y.1 = k₀ then none
              else some ⟨y.1, (Finset.mem_insert.mp y.2).resolve_left hy⟩
            left_inv := fun o => by
              cases o with
              | none => simp
              | some k =>
                have hne : k.1 ≠ k₀ := fun he => hk₀S (he ▸ k.2)
                simp [hne]
            right_inv := fun y => by
              by_cases hy : y.1 = k₀
              · ext; simp [hy]
              · ext; simp [hy] }
        rw [← g.sum_comp] at hf
        simpa [g, Fintype.sum_option, hf0] using hf
      have hf' := (Fintype.linearIndependent_iff.mp hS_indep)
        (fun k => f ⟨k.1, Finset.mem_insert_of_mem k.2⟩) hfS
      by_cases hx0 : x.1 = k₀
      · have heq : x = ⟨k₀, Finset.mem_insert_self k₀ S⟩ := Subtype.ext hx0
        rw [heq, hf0]
      · have hxS : x.1 ∈ S := (Finset.mem_insert.mp x.2).resolve_left hx0
        exact hf' ⟨x.1, hxS⟩
    have hle := hS_max (insert k₀ S) hS'_mem
    rw [Finset.card_insert_of_notMem hk₀S] at hle
    omega
  set r := S.card
  let A_S : Matrix S (Fin d) ℚ := fun k c => M k.1 c
  have hA_S_indep : LinearIndependent ℚ A_S.row := hS_indep
  have hrank : A_S.rank = r := by simpa [r] using LinearIndependent.rank_matrix hA_S_indep
  let colIndepSet := (Finset.univ : Finset (Fin d)).powerset.filter fun (C : Finset (Fin d)) =>
    LinearIndependent ℚ fun j : C => A_S.col j.1
  have hC_empty : ∅ ∈ colIndepSet := by
    simp only [colIndepSet, Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset,
      true_and]
    exact linearIndependent_empty_type
  obtain ⟨C, hC_mem, hC_max⟩ :=
    Finset.exists_max_image colIndepSet Finset.card ⟨∅, hC_empty⟩
  simp only [colIndepSet, Finset.mem_filter, Finset.mem_powerset] at hC_mem
  obtain ⟨_, hC_li⟩ := hC_mem
  have hC_span : ∀ j : Fin d,
      A_S.col j ∈ Submodule.span ℚ (Set.range fun i : C => A_S.col i.1) := by
    intro j
    by_cases hjC : j ∈ C
    · exact Submodule.subset_span ⟨⟨j, hjC⟩, rfl⟩
    · by_contra hnot
      have hC'_mem : insert j C ∈ colIndepSet := by
        simp only [colIndepSet, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
          true_and]
        rw [Fintype.linearIndependent_iff]
        intro f hf y
        have hf0 : f ⟨j, Finset.mem_insert_self j C⟩ = 0 := by
          by_contra hnz
          let g : Option C ≃ ↥(insert j C) :=
            { toFun := fun o => o.elim ⟨j, Finset.mem_insert_self j C⟩ fun i =>
                ⟨i.1, Finset.mem_insert_of_mem i.2⟩
              invFun := fun u =>
                if hu : u.1 = j then none
                else some ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left hu⟩
              left_inv := fun o => by
                cases o with
                | none => simp
                | some i =>
                  have hne : i.1 ≠ j := fun he => hjC (he ▸ i.2)
                  simp [hne]
              right_inv := fun u => by
                by_cases hu : u.1 = j
                · ext; simp [hu]
                · ext; simp [hu] }
          rw [← g.sum_comp] at hf
          simp only [g, Fintype.sum_option, Equiv.coe_fn_mk, Option.elim_none,
            Option.elim_some] at hf
          have hneg : f ⟨j, Finset.mem_insert_self j C⟩ • A_S.col j =
              -(∑ i : C, f ⟨i.1, Finset.mem_insert_of_mem i.2⟩ • A_S.col i.1) :=
            eq_neg_of_add_eq_zero_left hf
          have hinv := congrArg (fun v => (f ⟨j, Finset.mem_insert_self j C⟩)⁻¹ • v) hneg
          simp only [smul_smul, inv_mul_cancel₀ hnz, one_smul, ← Finset.sum_neg_distrib,
            Finset.smul_sum] at hinv
          have hmem : A_S.col j ∈ Submodule.span ℚ (Set.range fun i : C => A_S.col i.1) := by
            rw [hinv]
            refine Submodule.sum_mem _ fun i _ => ?_
            rw [smul_neg, smul_smul]
            exact Submodule.neg_mem _ (Submodule.smul_mem _ _
              (Submodule.subset_span (Set.mem_range_self i)))
          exact hnot hmem
        let g : Option C ≃ ↥(insert j C) :=
          { toFun := fun o => o.elim ⟨j, Finset.mem_insert_self j C⟩ fun i =>
              ⟨i.1, Finset.mem_insert_of_mem i.2⟩
            invFun := fun u =>
              if hu : u.1 = j then none
              else some ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left hu⟩
            left_inv := fun o => by
              cases o with
              | none => simp
              | some i =>
                have hne : i.1 ≠ j := fun he => hjC (he ▸ i.2)
                simp [hne]
            right_inv := fun u => by
              by_cases hu : u.1 = j
              · ext; simp [hu]
              · ext; simp [hu] }
        rw [← g.sum_comp] at hf
        simp only [g, Fintype.sum_option, Equiv.coe_fn_mk, Option.elim_none, Option.elim_some,
          hf0, zero_smul, zero_add] at hf
        have hf' := (Fintype.linearIndependent_iff.mp hC_li)
          (fun i => f ⟨i.1, Finset.mem_insert_of_mem i.2⟩) hf
        by_cases hy0 : y.1 = j
        · have hyj : y = ⟨j, Finset.mem_insert_self j C⟩ := Subtype.ext hy0
          rw [hyj, hf0]
        · exact hf' ⟨y.1, (Finset.mem_insert.mp y.2).resolve_left hy0⟩
      have hle := hC_max (insert j C) hC'_mem
      rw [Finset.card_insert_of_notMem hjC] at hle
      omega
  have hC_card : C.card = r := by
    have hspan : Submodule.span ℚ (Set.range fun j : C => A_S.col j.1) =
        Submodule.span ℚ (Set.range A_S.col) := by
      refine le_antisymm ?_ ?_
      · exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.1, rfl⟩)
      · exact Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hC_span j)
    have hrank_cols := A_S.rank_eq_finrank_span_cols
    rw [← hspan] at hrank_cols
    have hcard : (Fintype.card C : ℕ) = A_S.rank := by
      rw [hrank_cols]
      simpa [Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hC_li)
    simpa [r, hrank] using hcard
  let eS : Fin r ≃ S := (Fintype.equivFinOfCardEq (by simp [r])).symm
  let eC : Fin r ≃ C := (Fintype.equivFinOfCardEq (by simp [hC_card])).symm
  let BInt : Matrix (Fin r) (Fin r) ℤ := fun i j => MInt (eS i).1 (eC j).1
  let B : Matrix (Fin r) (Fin r) ℚ := BInt.map Int.cast
  have hB_col : LinearIndependent ℚ B.col := by
    have hli : LinearIndependent ℚ fun j : Fin r => A_S.col (eC j).1 :=
      hC_li.comp (fun j => eC j) eC.injective
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hcomb : ∑ k : Fin r, g k • A_S.col (eC k).1 = 0 := by
      ext s
      have hrow := congrFun hg (eS.symm s)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hrow ⊢
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) hrow
      change g k * (MInt s.1 (eC k).1 : ℚ) = g k * (MInt (eS (eS.symm s)).1 (eC k).1 : ℚ)
      rw [eS.apply_symm_apply]
    exact (Fintype.linearIndependent_iff.mp hli) g hcomb j
  have hB_det : B.det ≠ 0 := by
    by_cases hr0 : r = 0
    · have : IsEmpty (Fin r) := by rw [hr0]; infer_instance
      simp [Matrix.det_isEmpty]
    · obtain ⟨u, hu⟩ := Matrix.linearIndependent_col_iff_isUnit.mp hB_col
      intro h0
      have hdet := congrArg Matrix.det u.mul_inv
      rw [Matrix.det_mul, hu, h0, zero_mul, Matrix.det_one] at hdet
      exact one_ne_zero hdet.symm
  have hBInt_det : BInt.det ≠ 0 := by
    intro h0
    apply hB_det
    have heq : B.det = (BInt.det : ℚ) := by simp [B, Int.cast_det]
    rw [heq, h0, Int.cast_zero]
  let vInt : Fin r → ℤ := fun j => MInt k₀ (eC j).1
  let c : Fin r → ℤ := BInt.transpose.cramer vInt
  let coeff : Fin N → ℤ := fun k =>
    if k = k₀ then -BInt.det
    else if hk : k ∈ S then c (eS.symm ⟨k, hk⟩)
    else 0
  refine ⟨coeff, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hk := congrFun h0 k₀
    simp only [coeff, ↓reduceIte, Pi.zero_apply, neg_eq_zero] at hk
    exact hBInt_det hk
  · intro k hkJ
    have hk_ne : k ≠ k₀ := fun h => hkJ (h ▸ hk₀J)
    have hk_notS : k ∉ S := fun h => hkJ (hSJ h)
    simp [coeff, hk_ne, hk_notS]
  · intro k
    by_cases hk : k = k₀
    · simp only [coeff, hk, ↓reduceIte, Int.natAbs_neg]
      exact (det_abs_le BInt H fun i j => hM _ _).trans (hD r hS_le_d)
    · by_cases hkS : k ∈ S
      · simp only [coeff, hk, ↓reduceIte, hkS, c, Matrix.cramer_apply]
        refine (det_abs_le _ H fun i j => ?_).trans (hD r hS_le_d)
        by_cases hj : j = eS.symm ⟨k, hkS⟩
        · subst hj; simp [Matrix.updateCol_self, vInt, hM]
        · simp only [Matrix.updateCol_ne hj, BInt]
          exact hM _ _
      · simp [coeff, hk, hkS]
  · rw [Submodule.mem_span_range_iff_exists_fun] at hk₀_span
    obtain ⟨α, hα⟩ := hk₀_span
    let α' : Fin r → ℚ := fun i => α (eS i)
    have hα_col : B.transpose.mulVec α' = fun j => M k₀ (eC j).1 := by
      ext j
      have hj := congrFun hα (eC j).1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
      rw [← hj, ← eS.sum_comp]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, B, BInt, M, α',
        Matrix.map_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hc_col :
        B.transpose.mulVec (fun i => (c i : ℚ)) = B.det • fun j => M k₀ (eC j).1 := by
      have hcInt := Matrix.mulVec_cramer BInt.transpose vInt
      ext j
      have hcQ := congrArg (Int.cast : ℤ → ℚ) (congrFun hcInt j)
      have hBdet : (BInt.det : ℚ) = B.det := by simp [B, Int.cast_det]
      have hdot : (B.transpose.mulVec fun i => (c i : ℚ)) j =
          ((BInt.transpose.mulVec c j : ℤ) : ℚ) := by
        simp only [B, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
          Int.cast_sum, Int.cast_mul]
      rw [hdot, hcQ]
      simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Matrix.det_transpose, hBdet]
      rfl
    have hdiv : B.transpose.mulVec (fun i => (c i : ℚ) / (BInt.det : ℚ)) =
        fun j => M k₀ (eC j).1 := by
      ext j
      have hj := congrFun hc_col j
      have hd0 : (BInt.det : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hBInt_det
      have hBdet : B.det = (BInt.det : ℚ) := by simp [B, Int.cast_det]
      rw [hBdet] at hj
      calc (B.transpose.mulVec fun i => (c i : ℚ) / (BInt.det : ℚ)) j
          = (B.transpose.mulVec fun i => (c i : ℚ)) j / (BInt.det : ℚ) := by
            simp [Matrix.mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
        _ = ((BInt.det : ℚ) * M k₀ (eC j).1) / (BInt.det : ℚ) := by rw [hj]; rfl
        _ = M k₀ (eC j).1 := mul_div_cancel_left₀ _ hd0
    have hα_eq : α' = fun i => (c i : ℚ) / (BInt.det : ℚ) := by
      have hunit : IsUnit B.transpose.det := by
        rw [Matrix.det_transpose]
        exact isUnit_iff_ne_zero.mpr hB_det
      have hm := congrArg (fun u => B.transpose⁻¹.mulVec u) (hα_col.trans hdiv.symm)
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit] using hm
    have hsum_S : (∑ k ∈ S, (coeff k : ℚ) • M k) = (BInt.det : ℚ) • M k₀ := by
      have h1 :
          (∑ k ∈ S, (coeff k : ℚ) • M k) = ∑ i : Fin r, (c i : ℚ) • M (eS i).1 := by
        calc (∑ k ∈ S, (coeff k : ℚ) • M k)
            = ∑ k : S, (coeff k.1 : ℚ) • M k.1 := (Finset.sum_coe_sort S _).symm
          _ = ∑ i : Fin r, (coeff (eS i).1 : ℚ) • M (eS i).1 := (eS.sum_comp _).symm
          _ = ∑ i : Fin r, (c i : ℚ) • M (eS i).1 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hne : (eS i).1 ≠ k₀ := fun he => hk₀S (he ▸ (eS i).2)
            simp [coeff, hne, (eS i).2]
      rw [h1, ← hα]
      have hsum_α : ∑ i : S, α i • M i.1 = ∑ i : Fin r, α' i • M (eS i).1 := by
        simpa [α'] using (eS.sum_comp fun i : S => α i • M i.1).symm
      rw [hsum_α, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := congrFun hα_eq i
      dsimp only [α'] at hi
      change (c i : ℚ) • M (eS i).1 = (BInt.det : ℚ) • (α (eS i)) • M (eS i).1
      rw [hi, smul_smul, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hBInt_det)]
    have hsplit : (∑ k : Fin N, (coeff k : ℚ) • M k) =
        (coeff k₀ : ℚ) • M k₀ + ∑ k ∈ S, (coeff k : ℚ) • M k := by
      have hsub : insert k₀ S ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub (fun k _ hk_not => by
        have hne : k ≠ k₀ := fun he => hk_not (he ▸ Finset.mem_insert_self k₀ S)
        have hnS : k ∉ S := fun hs => hk_not (Finset.mem_insert_of_mem hs)
        simp [coeff, hne, hnS])]
      exact Finset.sum_insert hk₀S
    rw [hsplit, hsum_S]
    simp [coeff]

private theorem isNonDegenerate_perturbed {N d : ℕ}
    (MInt : Matrix (Fin N) (Fin d) ℤ) (H D K : ℕ) (_hH : 1 ≤ H)
    (hD : ∀ r ≤ d, r.factorial * H ^ r ≤ D)
    (hK : D < K) (hKpos : 0 < K)
    (Prows : Finset (Fin N)) (idx : Fin N → ℕ)
    (hidx_pos : ∀ k ∈ Prows, 1 ≤ idx k)
    (hidx_inj : Set.InjOn idx Prows)
    (hvanish : ∀ coeff : Fin N → ℤ,
      (∀ k ∈ Prows, coeff k = 0) →
      (∑ k : Fin N, (coeff k : ℚ) • (MInt.map (Int.cast : ℤ → ℚ)) k) = 0 →
      coeff = 0)
    (hM : ∀ k c, (MInt k c).natAbs ≤ H) :
    let P : Polyhedron N d ℚ :=
      { M := MInt.map (Int.cast : ℤ → ℚ)
        b := fun k => if k ∈ Prows then 1 + (1 / (K : ℚ)) ^ (idx k) else 0 }
    P.IsNonDegenerate := by
  intro P z hz
  by_contra hlt
  have hJ : d + 1 ≤ (P.tightRows z).card := by omega
  obtain ⟨coeff, hne, hsupp, hbound, hsum⟩ := exists_int_dependence MInt H D hM hD hJ
  have hdot : (∑ k : Fin N, (coeff k : ℚ) * P.b k) = 0 := by
    have hz_sum : (∑ k : Fin N, (coeff k : ℚ) * P.M.mulVec z k) = 0 := by
      have hz0 := congrArg (fun w : Fin d → ℚ => ∑ c : Fin d, w c * z c) hsum
      have hz1 : ∑ c : Fin d, (∑ k : Fin N, (coeff k : ℚ) * P.M k c) * z c = 0 := by
        simpa [P, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hz0
      calc (∑ k : Fin N, (coeff k : ℚ) * P.M.mulVec z k)
          = ∑ k : Fin N, ∑ c : Fin d, (coeff k : ℚ) * (P.M k c * z c) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
        _ = ∑ c : Fin d, ∑ k : Fin N, ((coeff k : ℚ) * P.M k c) * z c := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ c : Fin d, (∑ k : Fin N, (coeff k : ℚ) * P.M k c) * z c := by
            refine Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm
        _ = 0 := hz1
    rw [← hz_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : coeff k = 0
    · simp [hk]
    · have hkJ : k ∈ P.tightRows z := by
        by_contra hnot
        exact hk (hsupp k hnot)
      have htight := (Finset.mem_filter.mp hkJ).2
      rw [htight]
  let act := Prows.filter fun k => coeff k ≠ 0
  have hact_nonempty : act.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    have hall : ∀ k ∈ Prows, coeff k = 0 := fun k hk => by
      by_contra hnz; exact hemp hk hnz
    exact hne (hvanish coeff hall hsum)
  obtain ⟨kstar, hkstar_act, hkstar_max⟩ := Finset.exists_max_image act idx hact_nonempty
  obtain ⟨hkstar_P, hkstar_nz⟩ := Finset.mem_filter.mp hkstar_act
  have hkstar_pos : 1 ≤ idx kstar := hidx_pos kstar hkstar_P
  have hProws_sum : (∑ k ∈ Prows, (coeff k : ℚ) * (1 + (1 / (K : ℚ)) ^ (idx k))) = 0 := by
    rw [← hdot]
    calc (∑ k ∈ Prows, (coeff k : ℚ) * (1 + (1 / (K : ℚ)) ^ (idx k)))
        = ∑ k ∈ Prows, (coeff k : ℚ) * P.b k := by
          refine Finset.sum_congr rfl fun k hk => by simp [P, hk]
      _ = ∑ k : Fin N, (coeff k : ℚ) * P.b k := by
          refine (Finset.sum_subset (Finset.subset_univ Prows) fun k _ hk => ?_)
          simp [P, hk]
  have hKmul := congrArg (fun q : ℚ => q * (K : ℚ) ^ (idx kstar)) hProws_sum
  simp only [zero_mul, Finset.sum_mul] at hKmul
  have hterm_int : ∀ k ∈ Prows, ∃ t : ℤ,
      (coeff k : ℚ) * (1 + (1 / (K : ℚ)) ^ (idx k)) * (K : ℚ) ^ (idx kstar) =
        ((if k = kstar then coeff kstar + (K : ℤ) * t else (K : ℤ) * t : ℤ) : ℚ) := by
    intro k hk
    have hK0 : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hKpos.ne'
    have h1 : (coeff k : ℚ) * ((K : ℚ) ^ (idx kstar)) =
        ((coeff k * (K : ℤ) ^ (idx kstar - 1) * (K : ℤ) : ℤ) : ℚ) := by
      have hexp : idx kstar = (idx kstar - 1) + 1 := (Nat.sub_add_cancel hkstar_pos).symm
      rw [hexp, pow_succ]
      push_cast
      ring
    by_cases hkz : coeff k = 0
    · have hne : k ≠ kstar := fun h => hkstar_nz (h ▸ hkz)
      exact ⟨0, by simp [hkz, hne]⟩
    · have hk_act : k ∈ act := Finset.mem_filter.mpr ⟨hk, hkz⟩
      have hidx_le : idx k ≤ idx kstar := hkstar_max k hk_act
      by_cases heq : k = kstar
      · subst heq
        refine ⟨coeff k * (K : ℤ) ^ (idx k - 1), ?_⟩
        simp only [↓reduceIte]
        calc (coeff k : ℚ) * (1 + (1 / (K : ℚ)) ^ (idx k)) * (K : ℚ) ^ (idx k)
            = (coeff k : ℚ) * (K : ℚ) ^ (idx k) +
                (coeff k : ℚ) * ((1 / (K : ℚ)) ^ (idx k) * (K : ℚ) ^ (idx k)) := by ring
          _ = ((coeff k * (K : ℤ) ^ (idx k - 1) * (K : ℤ) : ℤ) : ℚ) + (coeff k : ℚ) := by
              rw [h1, ← mul_pow, one_div_mul_cancel hK0, one_pow, mul_one]
          _ = ((coeff k + (K : ℤ) * (coeff k * (K : ℤ) ^ (idx k - 1)) : ℤ) : ℚ) := by
              push_cast; ring
      · have hidx_lt : idx k < idx kstar := by
          refine lt_of_le_of_ne hidx_le ?_
          intro heqi
          exact heq (hidx_inj hk hkstar_P heqi)
        have hd : 1 ≤ idx kstar - idx k := by omega
        refine ⟨coeff k * (K : ℤ) ^ (idx kstar - 1) +
          coeff k * (K : ℤ) ^ (idx kstar - idx k - 1), ?_⟩
        simp only [heq, ↓reduceIte]
        have hexp2 : idx kstar = idx k + ((idx kstar - idx k - 1) + 1) := by omega
        have h2 : (coeff k : ℚ) * ((1 / (K : ℚ)) ^ (idx k) * (K : ℚ) ^ (idx kstar)) =
            ((K : ℤ) * (coeff k * (K : ℤ) ^ (idx kstar - idx k - 1)) : ℤ) := by
          have hpow_split : (K : ℚ) ^ (idx kstar) =
              (K : ℚ) ^ (idx k) * ((K : ℚ) ^ (idx kstar - idx k - 1) * (K : ℚ)) := by
            rw [← pow_succ, ← pow_add, ← hexp2]
          have hinv : (1 / (K : ℚ)) ^ (idx k) * (K : ℚ) ^ (idx k) = 1 := by
            rw [← mul_pow, one_div_mul_cancel hK0, one_pow]
          calc (coeff k : ℚ) * ((1 / (K : ℚ)) ^ (idx k) * (K : ℚ) ^ (idx kstar))
              = (coeff k : ℚ) * ((1 / (K : ℚ)) ^ (idx k) *
                  ((K : ℚ) ^ (idx k) * ((K : ℚ) ^ (idx kstar - idx k - 1) * (K : ℚ)))) := by
                rw [hpow_split]
            _ = (coeff k : ℚ) * (((1 / (K : ℚ)) ^ (idx k) * (K : ℚ) ^ (idx k)) *
                  ((K : ℚ) ^ (idx kstar - idx k - 1) * (K : ℚ))) := by ring
            _ = (coeff k : ℚ) * ((K : ℚ) ^ (idx kstar - idx k - 1) * (K : ℚ)) := by
                rw [hinv, one_mul]
            _ = _ := by push_cast; ring
        calc (coeff k : ℚ) * (1 + (1 / (K : ℚ)) ^ (idx k)) * (K : ℚ) ^ (idx kstar)
            = (coeff k : ℚ) * (K : ℚ) ^ (idx kstar) +
                (coeff k : ℚ) * ((1 / (K : ℚ)) ^ (idx k) * (K : ℚ) ^ (idx kstar)) := by ring
          _ = ((coeff k * (K : ℤ) ^ (idx kstar - 1) * (K : ℤ) : ℤ) : ℚ) +
                ((K : ℤ) * (coeff k * (K : ℤ) ^ (idx kstar - idx k - 1)) : ℤ) := by
              rw [h1, h2]
          _ = _ := by push_cast; ring
  let t' : Fin N → ℤ := fun k => if hk : k ∈ Prows then (hterm_int k hk).choose else 0
  have hsum_int : (∑ k ∈ Prows,
      (if k = kstar then coeff kstar + (K : ℤ) * t' k else (K : ℤ) * t' k)) = 0 := by
    have hq : ((∑ k ∈ Prows,
        (if k = kstar then coeff kstar + (K : ℤ) * t' k else (K : ℤ) * t' k) : ℤ) : ℚ) =
        0 := by
      push_cast
      rw [← hKmul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hspec := (hterm_int k hk).choose_spec
      simp only [t', hk, ↓reduceDIte]
      split_ifs with heq <;> simpa [heq] using hspec.symm
    exact_mod_cast hq
  have hdvd : (K : ℤ) ∣ coeff kstar := by
    have hsplit : (∑ k ∈ Prows,
        (if k = kstar then coeff kstar + (K : ℤ) * t' k else (K : ℤ) * t' k)) =
        coeff kstar + (K : ℤ) * (∑ k ∈ Prows, t' k) := by
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hkstar_P]
      have hrest : (∑ k ∈ Prows.erase kstar,
          (if k = kstar then coeff kstar + (K : ℤ) * t' k else (K : ℤ) * t' k)) =
          ∑ k ∈ Prows.erase kstar, (K : ℤ) * t' k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp [(Finset.mem_erase.mp hk).1]
      simp only [hrest, ↓reduceIte]
      rw [← Finset.add_sum_erase _ (fun k => (K : ℤ) * t' k) hkstar_P]
      ring
    rw [hsplit] at hsum_int
    refine ⟨-(∑ k ∈ Prows, t' k), ?_⟩
    linarith
  have hle_abs : K ≤ (coeff kstar).natAbs := by
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hkstar_nz) (Int.ofNat_dvd_left.mp hdvd)
  have hbound_k := (hbound kstar).trans_lt hK
  omega

variable {m n : ℕ} (I : BimatrixNash.Instance m n)

theorem isNonDegenerate_P₁ : (P₁ I).IsNonDegenerate := by
  let Prows : Finset (Fin (m + n)) := Finset.univ.filter fun k => m ≤ k.val
  let idx : Fin (m + n) → ℕ := fun k => k.val - m + 1
  have hP := isNonDegenerate_perturbed (M₁Int I) (entryBound I) (Dmax I) (pertK I)
    (one_le_entryBound I)
    (fun r hr => by
      unfold Dmax
      exact Nat.mul_le_mul (Nat.factorial_le (hr.trans (le_max_left m n)))
        (Nat.pow_le_pow_right (one_le_entryBound I) (hr.trans (le_max_left m n))))
    (Dmax_lt_pertK I) (pertK_pos I) Prows idx
    (fun k _ => by simp [idx])
    (fun k₁ hk₁ k₂ hk₂ h => by
      have h1 : m ≤ k₁.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hk₁)).2
      have h2 : m ≤ k₂.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hk₂)).2
      dsimp [idx] at h
      ext; omega)
    (fun coeff hzero hsum => by
      ext k
      by_cases hk : m ≤ k.val
      · exact hzero k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
      · have hk_lt : k.val < m := by omega
        let r : Fin m := ⟨k.val, hk_lt⟩
        have hrow := congrFun hsum r
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hrow
        have honly :
            (∑ j : Fin (m + n), (coeff j : ℚ) * (M₁Int I j r : ℚ)) = -(coeff k : ℚ) := by
          rw [Finset.sum_eq_single k]
          · simp [M₁Int, hk_lt, r]
          · intro j _ hjk
            by_cases hj : m ≤ j.val
            · simp [hzero j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)]
            · have hj_lt : j.val < m := by omega
              have hne : j.val ≠ r.val := fun h => hjk (Fin.ext h)
              simp [M₁Int, hj_lt, hne]
          · intro hk_univ; exact absurd (Finset.mem_univ k) hk_univ
        have hq0 : (coeff k : ℚ) = 0 := by
          have hrow' : (∑ j : Fin (m + n), (coeff j : ℚ) * (M₁Int I j r : ℚ)) = 0 := by
            simpa using hrow
          linarith
        exact_mod_cast hq0)
    (M₁Int_natAbs_le I)
  have hPeq : P₁ I =
      { M := (M₁Int I).map (Int.cast : ℤ → ℚ)
        b := fun k => if k ∈ Prows then 1 + (1 / (pertK I : ℚ)) ^ (idx k) else 0 } := by
    refine congrArg (Polyhedron.mk ((M₁Int I).map (Int.cast : ℤ → ℚ))) (funext fun k => ?_)
    simp [b₁, Prows, idx, pertEps]
  rw [hPeq]
  exact hP

theorem isNonDegenerate_P₂ : (P₂ I).IsNonDegenerate := by
  let Prows : Finset (Fin (m + n)) := Finset.univ.filter fun k => k.val < m
  let idx : Fin (m + n) → ℕ := fun k => k.val + 1
  have hP := isNonDegenerate_perturbed (M₂Int I) (entryBound I) (Dmax I) (pertK I)
    (one_le_entryBound I)
    (fun r hr => by
      unfold Dmax
      exact Nat.mul_le_mul (Nat.factorial_le (hr.trans (le_max_right m n)))
        (Nat.pow_le_pow_right (one_le_entryBound I) (hr.trans (le_max_right m n))))
    (Dmax_lt_pertK I) (pertK_pos I) Prows idx
    (fun k _ => by simp [idx])
    (fun k₁ _ k₂ _ h => by ext; simp [idx] at h; omega)
    (fun coeff hzero hsum => by
      ext k
      by_cases hk : k.val < m
      · exact hzero k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
      · have hk_ge : m ≤ k.val := by omega
        let s : Fin n := ⟨k.val - m, by omega⟩
        have hrow := congrFun hsum s
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hrow
        have honly :
            (∑ j : Fin (m + n), (coeff j : ℚ) * (M₂Int I j s : ℚ)) = -(coeff k : ℚ) := by
          rw [Finset.sum_eq_single k]
          · simp [M₂Int, hk, s]; omega
          · intro j _ hjk
            by_cases hj : j.val < m
            · simp [hzero j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)]
            · have hne : j.val ≠ m + s.val := fun h => hjk (Fin.ext (by dsimp [s] at h; omega))
              simp [M₂Int, hj, hne]
          · intro hk_univ; exact absurd (Finset.mem_univ k) hk_univ
        have hq0 : (coeff k : ℚ) = 0 := by
          have hrow' : (∑ j : Fin (m + n), (coeff j : ℚ) * (M₂Int I j s : ℚ)) = 0 := by
            simpa using hrow
          linarith
        exact_mod_cast hq0)
    (M₂Int_natAbs_le I)
  have hPeq : P₂ I =
      { M := (M₂Int I).map (Int.cast : ℤ → ℚ)
        b := fun k => if k ∈ Prows then 1 + (1 / (pertK I : ℚ)) ^ (idx k) else 0 } := by
    refine congrArg (Polyhedron.mk ((M₂Int I).map (Int.cast : ℤ → ℚ))) (funext fun k => ?_)
    simp [b₂, Prows, idx, pertEps]
  rw [hPeq]
  exact hP

/-- Bundled Lemke-Howson setup for any `BimatrixNash.Instance m n`. -/
noncomputable def lhSetup : LHSetup m n ℚ where
  hm := I.hm
  hn := I.hn
  P₁ := P₁ I
  P₂ := P₂ I
  nd₁ := isNonDegenerate_P₁ I
  nd₂ := isNonDegenerate_P₂ I
  bnd₁ := isBounded_P₁ I
  bnd₂ := isBounded_P₂ I
  valid_origin₁ := valid_origin₁ I
  valid_origin₂ := valid_origin₂ I
  det_origin₁ := det_origin₁ I
  det_origin₂ := det_origin₂ I

end NonDegeneracy

section LexicographicTest

variable {m n : ℕ} (I : BimatrixNash.Instance m n)

/-- Sign of an integer in `{-1, 0, +1}`. -/
def signInt (z : ℤ) : ℤ :=
  if 0 < z then 1 else if z < 0 then -1 else 0

private theorem signInt_ne_zero {z : ℤ} (hz : z ≠ 0) : signInt z = 1 ∨ signInt z = -1 := by
  dsimp only [signInt]
  rcases Int.lt_or_lt_of_ne hz with hneg | hpos
  · right; have hnot : ¬ 0 < z := by omega
    simp [hnot, hneg]
  · left; simp [hpos]

private theorem signInt_mul_abs (z : ℤ) (hz : z ≠ 0) :
    (signInt z : ℚ) * (z : ℚ) = |(z : ℚ)| := by
  by_cases hpos : 0 < z
  · have hq : (0 : ℚ) < (z : ℚ) := Int.cast_pos.mpr hpos
    simp [signInt, hpos, abs_of_pos hq]
  · have hneg : z < 0 := lt_of_le_of_ne (not_lt.mp hpos) hz
    have hq : (z : ℚ) < 0 := Int.cast_lt_zero.mpr hneg
    simp [signInt, hpos, hneg, abs_of_neg hq]

/-- Horner evaluation of an integer coefficient list at `ε`. -/
def evalPoly : List ℤ → ℚ → ℚ
  | [], _ => 0
  | a :: rest, eps => (a : ℚ) + eps * evalPoly rest eps

/-- Lexicographic nonnegativity: first nonzero integer in `l` (if any) is positive. -/
def lexNonneg (l : List ℤ) : Bool :=
  (l.find? fun z => decide (z ≠ 0)).elim true fun z => decide (0 < z)

theorem poly_eval_abs_lt_one (l : List ℤ) (C K : ℕ) (hC : ∀ z ∈ l, z.natAbs ≤ C)
    (hK : C + 1 ≤ K) (hKpos : 0 < K) :
    |((1 / (K : ℚ)) * evalPoly l (1 / (K : ℚ)))| < 1 := by
  induction l with
  | nil => simp [evalPoly]
  | cons a rest ih =>
    have ha : |(a : ℚ)| ≤ C := by
      have h1 := hC a List.mem_cons_self
      have h2 : -(C : ℚ) ≤ (a : ℚ) ∧ (a : ℚ) ≤ C := by
        exact_mod_cast (by omega : -(C : ℤ) ≤ a ∧ a ≤ C)
      exact abs_le.mpr h2
    have hrest := ih fun z hz => hC z (List.mem_cons_of_mem a hz)
    have hK0 : (0 : ℚ) < K := Nat.cast_pos.mpr hKpos
    have hCK : (C : ℚ) + 1 ≤ K := by exact_mod_cast hK
    have htri : |evalPoly (a :: rest) (1 / (K : ℚ))| < (K : ℚ) := by
      dsimp only [evalPoly]
      calc |(a : ℚ) + (1 / (K : ℚ)) * evalPoly rest (1 / (K : ℚ))|
          ≤ |(a : ℚ)| + |(1 / (K : ℚ)) * evalPoly rest (1 / (K : ℚ))| := abs_add_le _ _
        _ < (C : ℚ) + 1 := add_lt_add_of_le_of_lt ha hrest
        _ ≤ (K : ℚ) := hCK
    calc |(1 / (K : ℚ)) * ((a : ℚ) + (1 / (K : ℚ)) * evalPoly rest (1 / (K : ℚ)))|
        = (1 / (K : ℚ)) * |evalPoly (a :: rest) (1 / (K : ℚ))| := by
          rw [abs_mul, abs_of_pos (one_div_pos.mpr hK0)]; rfl
      _ < (1 / (K : ℚ)) * (K : ℚ) := mul_lt_mul_of_pos_left htri (one_div_pos.mpr hK0)
      _ = 1 := one_div_mul_cancel hK0.ne'

theorem poly_eval_nonneg_iff_lexNonneg (l : List ℤ) (C K : ℕ) (hC : ∀ z ∈ l, z.natAbs ≤ C)
    (hK : C + 1 ≤ K) (hKpos : 0 < K) :
    0 ≤ evalPoly l (1 / (K : ℚ)) ↔ lexNonneg l = true := by
  induction l with
  | nil => simp [evalPoly, lexNonneg]
  | cons a rest ih =>
    have hrest := ih fun z hz => hC z (List.mem_cons_of_mem a hz)
    have htail := poly_eval_abs_lt_one rest C K (fun z hz => hC z (List.mem_cons_of_mem a hz))
      hK hKpos
    obtain ⟨htl, htu⟩ := abs_lt.mp htail
    by_cases ha0 : a = 0
    · subst ha0
      have hfind : (0 :: rest).find? (fun z : ℤ => decide (z ≠ 0)) =
          rest.find? (fun z : ℤ => decide (z ≠ 0)) := by
        simp
      have hKpos_q : (0 : ℚ) < 1 / (K : ℚ) := one_div_pos.mpr (Nat.cast_pos.mpr hKpos)
      dsimp only [evalPoly, lexNonneg]
      rw [hfind, Int.cast_zero, zero_add, mul_nonneg_iff_of_pos_left hKpos_q]
      exact hrest
    · have ha_neg_or_pos : a < 0 ∨ 0 < a := Int.lt_or_lt_of_ne ha0
      have hfind : (a :: rest).find? (fun z : ℤ => decide (z ≠ 0)) = some a := by
        simp [ha0]
      dsimp only [evalPoly, lexNonneg]
      rw [hfind, Option.elim_some]
      rcases ha_neg_or_pos with hneg | hpos
      · have hq : (a : ℚ) ≤ -1 := by exact_mod_cast (by omega : a ≤ -1)
        have hlt0 : (a : ℚ) + (1 / (K : ℚ)) * evalPoly rest (1 / (K : ℚ)) < 0 := by linarith
        constructor
        · intro h; exact absurd h (not_le.mpr hlt0)
        · intro h
          rw [decide_eq_true_eq] at h
          omega
      · have hq : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast (by omega : 1 ≤ a)
        have hge0 : 0 ≤ (a : ℚ) + (1 / (K : ℚ)) * evalPoly rest (1 / (K : ℚ)) := by linarith
        constructor
        · intro _; exact decide_eq_true hpos
        · intro _; exact hge0

/-- Integer polynomial coefficient list for `d₀ * (b₁ k - (M₁ * z_B)_k)` at `ε`. -/
def slackTuple₁ (B : Finset (Fin (m + n))) (hB : B.card = m) (k : Fin (m + n)) : List ℤ :=
  let M_B := basisMatrixInt₁ I B hB
  let d₀ := M_B.det
  let Δ : Fin m → ℤ := fun r => (M_B.updateRow r (M₁Int I k)).det
  let c₀ : ℤ := (if m ≤ k.val then d₀ else 0) -
    ∑ r : Fin m, if m ≤ (Polyhedron.sortedBasis B hB r).val then Δ r else 0
  let tail : List ℤ := List.ofFn fun s : Fin n =>
    (if k.val = m + s.val then d₀ else 0) -
      ∑ r : Fin m, if (Polyhedron.sortedBasis B hB r).val = m + s.val then Δ r else 0
  c₀ :: tail

/-- Integer polynomial coefficient list for `d₀ * (b₂ k - (M₂ * z_B)_k)` at `ε`. -/
def slackTuple₂ (B : Finset (Fin (m + n))) (hB : B.card = n) (k : Fin (m + n)) : List ℤ :=
  let M_B := basisMatrixInt₂ I B hB
  let d₀ := M_B.det
  let Δ : Fin n → ℤ := fun s => (M_B.updateRow s (M₂Int I k)).det
  let c₀ : ℤ := (if k.val < m then d₀ else 0) -
    ∑ s : Fin n, if (Polyhedron.sortedBasis B hB s).val < m then Δ s else 0
  let tail : List ℤ := List.ofFn fun r : Fin m =>
    (if k.val = r.val then d₀ else 0) -
      ∑ s : Fin n, if (Polyhedron.sortedBasis B hB s).val = r.val then Δ s else 0
  c₀ :: tail

theorem slackTuple₁_natAbs_le (B : Finset (Fin (m + n))) (hB : B.card = m) (k : Fin (m + n))
    {z : ℤ} (hz : z ∈ slackTuple₁ I B hB k) :
    z.natAbs ≤ (max m n + 1) * Dmax I := by
  let M_B := basisMatrixInt₁ I B hB
  have hd₀ : M_B.det.natAbs ≤ Dmax I := basisMatrixInt₁_det_le I B hB
  have hΔ : ∀ r : Fin m, ((M_B.updateRow r (M₁Int I k)).det).natAbs ≤ Dmax I := by
    intro r
    refine det_minor_le_Dmax I (le_max_left m n) _ fun i j => ?_
    by_cases hi : i = r
    · subst hi; simp [Matrix.updateRow_self, M₁Int_natAbs_le]
    · simp [Matrix.updateRow_ne hi, M_B, basisMatrixInt₁, M₁Int_natAbs_le]
  have hsum_le : ∀ (cond : Fin m → Prop) [DecidablePred cond],
      (∑ r : Fin m, if cond r then (M_B.updateRow r (M₁Int I k)).det else 0).natAbs ≤
        m * Dmax I := by
    intro cond _
    calc (∑ r : Fin m, if cond r then (M_B.updateRow r (M₁Int I k)).det else 0).natAbs
        ≤ ∑ r : Fin m, (if cond r then (M_B.updateRow r (M₁Int I k)).det else 0).natAbs :=
          Int.natAbs_sum_le _ _
      _ ≤ ∑ _r : Fin m, Dmax I := by
          refine Finset.sum_le_sum fun r _ => ?_
          by_cases hcond : cond r <;> simp [hcond, hΔ r]
      _ = m * Dmax I := by simp
  have hsub_le : ∀ a b : ℤ, a.natAbs ≤ Dmax I → b.natAbs ≤ m * Dmax I →
      (a - b).natAbs ≤ (max m n + 1) * Dmax I := by
    intro a b ha hb
    have htri : (a - b).natAbs ≤ a.natAbs + b.natAbs := Int.natAbs_sub_le a b
    have hm : m ≤ max m n := le_max_left m n
    nlinarith
  simp only [slackTuple₁, List.mem_cons, List.mem_ofFn] at hz
  rcases hz with rfl | ⟨s, rfl⟩
  · refine hsub_le _ _ ?_ (hsum_le fun r => m ≤ (Polyhedron.sortedBasis B hB r).val)
    by_cases hk : m ≤ k.val
    · simp only [hk, ↓reduceIte]; exact hd₀
    · simp [hk]
  · refine hsub_le _ _ ?_ (hsum_le fun r => (Polyhedron.sortedBasis B hB r).val = m + s.val)
    by_cases hk : k.val = m + s.val
    · simp only [hk, ↓reduceIte]; exact hd₀
    · simp [hk]

theorem slackTuple₂_natAbs_le (B : Finset (Fin (m + n))) (hB : B.card = n) (k : Fin (m + n))
    {z : ℤ} (hz : z ∈ slackTuple₂ I B hB k) :
    z.natAbs ≤ (max m n + 1) * Dmax I := by
  let M_B := basisMatrixInt₂ I B hB
  have hd₀ : M_B.det.natAbs ≤ Dmax I := basisMatrixInt₂_det_le I B hB
  have hΔ : ∀ s : Fin n, ((M_B.updateRow s (M₂Int I k)).det).natAbs ≤ Dmax I := by
    intro s
    refine det_minor_le_Dmax I (le_max_right m n) _ fun i j => ?_
    by_cases hi : i = s
    · subst hi; simp [Matrix.updateRow_self, M₂Int_natAbs_le]
    · simp [Matrix.updateRow_ne hi, M_B, basisMatrixInt₂, M₂Int_natAbs_le]
  have hsum_le : ∀ (cond : Fin n → Prop) [DecidablePred cond],
      (∑ s : Fin n, if cond s then (M_B.updateRow s (M₂Int I k)).det else 0).natAbs ≤
        n * Dmax I := by
    intro cond _
    calc (∑ s : Fin n, if cond s then (M_B.updateRow s (M₂Int I k)).det else 0).natAbs
        ≤ ∑ s : Fin n, (if cond s then (M_B.updateRow s (M₂Int I k)).det else 0).natAbs :=
          Int.natAbs_sum_le _ _
      _ ≤ ∑ _s : Fin n, Dmax I := by
          refine Finset.sum_le_sum fun s _ => ?_
          by_cases hcond : cond s <;> simp [hcond, hΔ s]
      _ = n * Dmax I := by simp
  have hsub_le : ∀ a b : ℤ, a.natAbs ≤ Dmax I → b.natAbs ≤ n * Dmax I →
      (a - b).natAbs ≤ (max m n + 1) * Dmax I := by
    intro a b ha hb
    have htri : (a - b).natAbs ≤ a.natAbs + b.natAbs := Int.natAbs_sub_le a b
    have hn : n ≤ max m n := le_max_right m n
    nlinarith
  simp only [slackTuple₂, List.mem_cons, List.mem_ofFn] at hz
  rcases hz with rfl | ⟨r, rfl⟩
  · refine hsub_le _ _ ?_ (hsum_le fun s => (Polyhedron.sortedBasis B hB s).val < m)
    by_cases hk : k.val < m
    · simp only [hk, ↓reduceIte]; exact hd₀
    · simp [hk]
  · refine hsub_le _ _ ?_ (hsum_le fun s => (Polyhedron.sortedBasis B hB s).val = r.val)
    by_cases hk : k.val = r.val
    · simp only [hk, ↓reduceIte]; exact hd₀
    · simp [hk]

private theorem evalPoly_ofFn (n : ℕ) (f : Fin n → ℤ) (eps : ℚ) :
    evalPoly (List.ofFn f) eps = ∑ s : Fin n, (f s : ℚ) * eps ^ s.val := by
  induction n with
  | zero => simp [evalPoly]
  | @succ n ih =>
    rw [List.ofFn_succ, evalPoly, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, ih (fun s => f s.succ)]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [pow_succ']
    ring

private theorem mul_dot_basis_inv {N d : ℕ} (P : Polyhedron N d ℚ)
    {B : Finset (Fin N)} (hB : B.card = d)
    (hdet : (P.basisMatrix B hB).det ≠ 0)
    (v : Fin d → ℚ) (k : Fin N) :
    (P.basisMatrix B hB).det * P.M.mulVec ((P.basisMatrix B hB)⁻¹.mulVec v) k =
      ∑ r : Fin d, ((P.basisMatrix B hB).updateRow r (P.M k)).det * v r := by
  have h : ∑ r : Fin d, ((P.basisMatrix B hB).updateRow r (P.M k)).det * v r =
      (P.basisMatrix B hB).det *
        ∑ r : Fin d, (∑ c : Fin d, P.M k c * (P.basisMatrix B hB)⁻¹ c r) * v r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [det_updateRow_mulVec (P.basisMatrix B hB) hdet r (P.M k)]
    ring
  rw [h]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => by ring

theorem evalPoly_slackTuple₁ (B : Finset (Fin (m + n))) (hB : B.card = m)
    (hdet : (basisMatrixInt₁ I B hB).det ≠ 0) (k : Fin (m + n)) :
    evalPoly (slackTuple₁ I B hB k) (pertEps I) =
      ((basisMatrixInt₁ I B hB).det : ℚ) *
        ((P₁ I).b k - (P₁ I).M.mulVec ((P₁ I).basisPoint B hB) k) := by
  have hdetQ : ((P₁ I).basisMatrix B hB).det ≠ 0 := by
    rw [basisMatrix_eq_cast₁, ← Int.cast_det]
    exact Int.cast_ne_zero.mpr hdet
  have hΔ_cast : ∀ r : Fin m,
      ((((basisMatrixInt₁ I B hB).updateRow r (M₁Int I k)).det : ℤ) : ℚ) =
        (((P₁ I).basisMatrix B hB).updateRow r ((P₁ I).M k)).det := by
    intro r
    trans (((basisMatrixInt₁ I B hB).updateRow r (M₁Int I k)).map (Int.cast : ℤ → ℚ)).det
    · exact Int.cast_det _
    · rw [basisMatrix_eq_cast₁]
      congr 1
      ext i j
      by_cases hi : i = r
      · subst hi; simp [P₁]
      · simp [Matrix.updateRow_ne hi, basisMatrixInt₁]
  have hd_cast : ((basisMatrixInt₁ I B hB).det : ℚ) = ((P₁ I).basisMatrix B hB).det := by
    rw [basisMatrix_eq_cast₁, Int.cast_det]
  have hmul : ((basisMatrixInt₁ I B hB).det : ℚ) *
        (P₁ I).M.mulVec ((P₁ I).basisPoint B hB) k =
      ∑ r : Fin m, ((((basisMatrixInt₁ I B hB).updateRow r (M₁Int I k)).det : ℤ) : ℚ) *
        (P₁ I).b (Polyhedron.sortedBasis B hB r) := by
    rw [hd_cast, Polyhedron.basisPoint, mul_dot_basis_inv (P₁ I) hB hdetQ]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hΔ_cast r]
    rfl
  have hb_eq : ∀ q : Fin (m + n), (P₁ I).b q =
      (if m ≤ q.val then (1 : ℚ) else 0) +
        (pertEps I) * ∑ s : Fin n, (if q.val = m + s.val then (1 : ℚ) else 0) *
          (pertEps I) ^ s.val := by
    intro q
    dsimp only [P₁, b₁]
    by_cases hq : m ≤ q.val
    · simp only [hq, ↓reduceIte]
      let s₀ : Fin n := ⟨q.val - m, by omega⟩
      have huniq :
          (∑ s : Fin n, (if q.val = m + s.val then (1 : ℚ) else 0) * (pertEps I) ^ s.val) =
          (pertEps I) ^ (q.val - m) := by
        rw [Finset.sum_eq_single s₀]
        · simp [s₀, Nat.add_sub_of_le hq]
        · intro s _ hne
          have hv : q.val ≠ m + s.val := fun h => hne (Fin.ext (by dsimp [s₀]; omega))
          simp [hv]
        · intro hs; exact absurd (Finset.mem_univ s₀) hs
      rw [huniq, pow_succ']
    · simp only [hq, ↓reduceIte]
      have h0 :
          (∑ s : Fin n, (if q.val = m + s.val then (1 : ℚ) else 0) * (pertEps I) ^ s.val) =
          0 := by
        refine Finset.sum_eq_zero fun s _ => ?_
        have hne : q.val ≠ m + s.val := by omega
        simp [hne]
      rw [h0, mul_zero, add_zero]
  rw [mul_sub, hmul]
  dsimp only [slackTuple₁, evalPoly]
  rw [evalPoly_ofFn, hb_eq k]
  simp_rw [hb_eq (Polyhedron.sortedBasis B hB _)]
  simp only [Int.cast_sub, Int.cast_ite, Int.cast_zero, Int.cast_sum]
  have h1 : (if m ≤ k.val then ((basisMatrixInt₁ I B hB).det : ℚ) else 0) =
      ((basisMatrixInt₁ I B hB).det : ℚ) * (if m ≤ k.val then 1 else 0) := by
    split_ifs <;> ring
  have h2 : (∑ r : Fin m, if m ≤ (Polyhedron.sortedBasis B hB r).val then
        (((basisMatrixInt₁ I B hB).updateRow r (M₁Int I k)).det : ℚ) else 0) =
      ∑ r : Fin m, (((basisMatrixInt₁ I B hB).updateRow r (M₁Int I k)).det : ℚ) *
        (if m ≤ (Polyhedron.sortedBasis B hB r).val then 1 else 0) := by
    refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
  have h3 : pertEps I * ∑ s : Fin n, ((if k.val = m + s.val then
        ((basisMatrixInt₁ I B hB).det : ℚ) else 0) -
        ∑ r : Fin m, if (Polyhedron.sortedBasis B hB r).val = m + s.val then
          (((basisMatrixInt₁ I B hB).updateRow r (M₁Int I k)).det : ℚ) else 0) *
        (pertEps I) ^ s.val =
      ((basisMatrixInt₁ I B hB).det : ℚ) * (pertEps I * ∑ s : Fin n,
        (if k.val = m + s.val then (1 : ℚ) else 0) * (pertEps I) ^ s.val) -
      ∑ r : Fin m, (((basisMatrixInt₁ I B hB).updateRow r (M₁Int I k)).det : ℚ) *
        (pertEps I * ∑ s : Fin n,
          (if (Polyhedron.sortedBasis B hB r).val = m + s.val then (1 : ℚ) else 0) *
            (pertEps I) ^ s.val) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub]
    congr 1
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs <;> ring
    · rw [Finset.mul_sum]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      split_ifs <;> ring
  have h4 : ∑ r : Fin m, (((basisMatrixInt₁ I B hB).updateRow r (M₁Int I k)).det : ℚ) *
      ((if m ≤ (Polyhedron.sortedBasis B hB r).val then (1 : ℚ) else 0) +
        pertEps I * ∑ s : Fin n, (if (Polyhedron.sortedBasis B hB r).val = m + s.val then
          (1 : ℚ) else 0) * (pertEps I) ^ s.val) =
      (∑ r : Fin m, (((basisMatrixInt₁ I B hB).updateRow r (M₁Int I k)).det : ℚ) *
        (if m ≤ (Polyhedron.sortedBasis B hB r).val then 1 else 0)) +
      (∑ r : Fin m, (((basisMatrixInt₁ I B hB).updateRow r (M₁Int I k)).det : ℚ) *
        (pertEps I * ∑ s : Fin n, (if (Polyhedron.sortedBasis B hB r).val = m + s.val then
          (1 : ℚ) else 0) * (pertEps I) ^ s.val)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [h1, h2, h4, mul_add]
  linarith

theorem evalPoly_slackTuple₂ (B : Finset (Fin (m + n))) (hB : B.card = n)
    (hdet : (basisMatrixInt₂ I B hB).det ≠ 0) (k : Fin (m + n)) :
    evalPoly (slackTuple₂ I B hB k) (pertEps I) =
      ((basisMatrixInt₂ I B hB).det : ℚ) *
        ((P₂ I).b k - (P₂ I).M.mulVec ((P₂ I).basisPoint B hB) k) := by
  have hdetQ : ((P₂ I).basisMatrix B hB).det ≠ 0 := by
    rw [basisMatrix_eq_cast₂, ← Int.cast_det]
    exact Int.cast_ne_zero.mpr hdet
  have hΔ_cast : ∀ r : Fin n,
      ((((basisMatrixInt₂ I B hB).updateRow r (M₂Int I k)).det : ℤ) : ℚ) =
        (((P₂ I).basisMatrix B hB).updateRow r ((P₂ I).M k)).det := by
    intro r
    trans (((basisMatrixInt₂ I B hB).updateRow r (M₂Int I k)).map (Int.cast : ℤ → ℚ)).det
    · exact Int.cast_det _
    · rw [basisMatrix_eq_cast₂]
      congr 1
      ext i j
      by_cases hi : i = r
      · subst hi; simp [P₂]
      · simp [Matrix.updateRow_ne hi, basisMatrixInt₂]
  have hd_cast : ((basisMatrixInt₂ I B hB).det : ℚ) = ((P₂ I).basisMatrix B hB).det := by
    rw [basisMatrix_eq_cast₂, Int.cast_det]
  have hmul : ((basisMatrixInt₂ I B hB).det : ℚ) *
        (P₂ I).M.mulVec ((P₂ I).basisPoint B hB) k =
      ∑ r : Fin n, ((((basisMatrixInt₂ I B hB).updateRow r (M₂Int I k)).det : ℤ) : ℚ) *
        (P₂ I).b (Polyhedron.sortedBasis B hB r) := by
    rw [hd_cast, Polyhedron.basisPoint, mul_dot_basis_inv (P₂ I) hB hdetQ]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hΔ_cast r]
    rfl
  have hb_eq : ∀ q : Fin (m + n), (P₂ I).b q =
      (if q.val < m then (1 : ℚ) else 0) +
        (pertEps I) * ∑ r : Fin m, (if q.val = r.val then (1 : ℚ) else 0) *
          (pertEps I) ^ r.val := by
    intro q
    dsimp only [P₂, b₂]
    by_cases hq : q.val < m
    · simp only [hq, ↓reduceIte]
      let r₀ : Fin m := ⟨q.val, hq⟩
      have huniq : (∑ r : Fin m, (if q.val = r.val then (1 : ℚ) else 0) * (pertEps I) ^ r.val) =
          (pertEps I) ^ q.val := by
        rw [Finset.sum_eq_single r₀]
        · simp [r₀]
        · intro r _ hne
          have hv : q.val ≠ r.val := fun h => hne (Fin.ext (by dsimp [r₀]; omega))
          simp [hv]
        · intro hr; exact absurd (Finset.mem_univ r₀) hr
      rw [huniq, pow_succ']
    · simp only [hq, ↓reduceIte]
      have h0 : (∑ r : Fin m, (if q.val = r.val then (1 : ℚ) else 0) * (pertEps I) ^ r.val) =
          0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        have hne : q.val ≠ r.val := by omega
        simp [hne]
      rw [h0, mul_zero, add_zero]
  rw [mul_sub, hmul]
  dsimp only [slackTuple₂, evalPoly]
  rw [evalPoly_ofFn, hb_eq k]
  simp_rw [hb_eq (Polyhedron.sortedBasis B hB _)]
  simp only [Int.cast_sub, Int.cast_ite, Int.cast_zero, Int.cast_sum]
  have h1 : (if k.val < m then ((basisMatrixInt₂ I B hB).det : ℚ) else 0) =
      ((basisMatrixInt₂ I B hB).det : ℚ) * (if k.val < m then 1 else 0) := by
    split_ifs <;> ring
  have h2 : (∑ r : Fin n, if (Polyhedron.sortedBasis B hB r).val < m then
        (((basisMatrixInt₂ I B hB).updateRow r (M₂Int I k)).det : ℚ) else 0) =
      ∑ r : Fin n, (((basisMatrixInt₂ I B hB).updateRow r (M₂Int I k)).det : ℚ) *
        (if (Polyhedron.sortedBasis B hB r).val < m then 1 else 0) := by
    refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
  have h3 : pertEps I * ∑ s : Fin m, ((if k.val = s.val then
        ((basisMatrixInt₂ I B hB).det : ℚ) else 0) -
        ∑ r : Fin n, if (Polyhedron.sortedBasis B hB r).val = s.val then
          (((basisMatrixInt₂ I B hB).updateRow r (M₂Int I k)).det : ℚ) else 0) *
        (pertEps I) ^ s.val =
      ((basisMatrixInt₂ I B hB).det : ℚ) * (pertEps I * ∑ s : Fin m,
        (if k.val = s.val then (1 : ℚ) else 0) * (pertEps I) ^ s.val) -
      ∑ r : Fin n, (((basisMatrixInt₂ I B hB).updateRow r (M₂Int I k)).det : ℚ) *
        (pertEps I * ∑ s : Fin m,
          (if (Polyhedron.sortedBasis B hB r).val = s.val then (1 : ℚ) else 0) *
            (pertEps I) ^ s.val) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub]
    congr 1
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs <;> ring
    · rw [Finset.mul_sum]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      split_ifs <;> ring
  have h4 : ∑ r : Fin n, (((basisMatrixInt₂ I B hB).updateRow r (M₂Int I k)).det : ℚ) *
      ((if (Polyhedron.sortedBasis B hB r).val < m then (1 : ℚ) else 0) +
        pertEps I * ∑ s : Fin m, (if (Polyhedron.sortedBasis B hB r).val = s.val then
          (1 : ℚ) else 0) * (pertEps I) ^ s.val) =
      (∑ r : Fin n, (((basisMatrixInt₂ I B hB).updateRow r (M₂Int I k)).det : ℚ) *
        (if (Polyhedron.sortedBasis B hB r).val < m then 1 else 0)) +
      (∑ r : Fin n, (((basisMatrixInt₂ I B hB).updateRow r (M₂Int I k)).det : ℚ) *
        (pertEps I * ∑ s : Fin m, (if (Polyhedron.sortedBasis B hB r).val = s.val then
          (1 : ℚ) else 0) * (pertEps I) ^ s.val)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [h1, h2, h4, mul_add]
  linarith

private theorem evalPoly_map_smul (s : ℤ) (l : List ℤ) (eps : ℚ) :
    evalPoly (l.map (s * ·)) eps = (s : ℚ) * evalPoly l eps := by
  induction l with
  | nil => simp [evalPoly]
  | cons a rest ih => simp [evalPoly, ih]; ring

private theorem pertK_ge_bound : (max m n + 1) * Dmax I + 1 ≤ pertK I := by
  unfold pertK
  set X := (max m n + 1) * Dmax I
  have h2 : 2 * (max m n + 1) * Dmax I = 2 * X := by dsimp [X]; ring
  omega

theorem isValidBasis₁_iff_lex (B : Finset (Fin (m + n))) :
    (P₁ I).IsValidBasis B ↔
      ∃ hB : B.card = m,
        let d₀ := (basisMatrixInt₁ I B hB).det
        d₀ ≠ 0 ∧ ∀ k : Fin (m + n),
          lexNonneg ((slackTuple₁ I B hB k).map (signInt d₀ * ·)) = true := by
  constructor
  · rintro ⟨hB, hdetQ, hfeas⟩
    have hd0 : (basisMatrixInt₁ I B hB).det ≠ 0 := by
      intro h0; apply hdetQ; rw [basisMatrix_eq_cast₁, ← Int.cast_det, h0, Int.cast_zero]
    refine ⟨hB, hd0, fun k => ?_⟩
    set d₀ := (basisMatrixInt₁ I B hB).det
    have hsgn : (signInt d₀ : ℚ) * (d₀ : ℚ) = |(d₀ : ℚ)| := signInt_mul_abs d₀ hd0
    have hev : evalPoly ((slackTuple₁ I B hB k).map (signInt d₀ * ·)) (1 / (pertK I : ℚ)) =
        |(d₀ : ℚ)| * ((P₁ I).b k - (P₁ I).M.mulVec ((P₁ I).basisPoint B hB) k) := by
      rw [evalPoly_map_smul, show (1 / (pertK I : ℚ)) = pertEps I from rfl,
        evalPoly_slackTuple₁ I B hB hd0 k, ← mul_assoc, hsgn]
    have hge :
        0 ≤ evalPoly ((slackTuple₁ I B hB k).map (signInt d₀ * ·))
          (1 / (pertK I : ℚ)) := by
      rw [hev]
      exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (hfeas k))
    refine (poly_eval_nonneg_iff_lexNonneg _ ((max m n + 1) * Dmax I) (pertK I) ?_
      (pertK_ge_bound I) (pertK_pos I)).mp hge
    intro z hz
    rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
    rw [Int.natAbs_mul]
    have hsabs : (signInt d₀).natAbs ≤ 1 := by
      rcases signInt_ne_zero hd0 with h | h <;> simp [h]
    exact (Nat.mul_le_mul hsabs (slackTuple₁_natAbs_le I B hB k hw)).trans (by simp)
  · rintro ⟨hB, hd0, hlex⟩
    have hdetQ : ((P₁ I).basisMatrix B hB).det ≠ 0 := by
      rw [basisMatrix_eq_cast₁, ← Int.cast_det]
      exact Int.cast_ne_zero.mpr hd0
    refine ⟨hB, hdetQ, fun k => ?_⟩
    set d₀ := (basisMatrixInt₁ I B hB).det
    have hev_nonneg :
        0 ≤ evalPoly ((slackTuple₁ I B hB k).map (signInt d₀ * ·))
          (1 / (pertK I : ℚ)) := by
      refine (poly_eval_nonneg_iff_lexNonneg _ ((max m n + 1) * Dmax I) (pertK I) ?_
        (pertK_ge_bound I) (pertK_pos I)).mpr (hlex k)
      intro z hz
      rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
      rw [Int.natAbs_mul]
      have hsabs : (signInt d₀).natAbs ≤ 1 := by
        rcases signInt_ne_zero hd0 with h | h <;> simp [h]
      exact (Nat.mul_le_mul hsabs (slackTuple₁_natAbs_le I B hB k hw)).trans (by simp)
    have hsgn : (signInt d₀ : ℚ) * (d₀ : ℚ) = |(d₀ : ℚ)| := signInt_mul_abs d₀ hd0
    have hev : evalPoly ((slackTuple₁ I B hB k).map (signInt d₀ * ·)) (1 / (pertK I : ℚ)) =
        |(d₀ : ℚ)| * ((P₁ I).b k - (P₁ I).M.mulVec ((P₁ I).basisPoint B hB) k) := by
      rw [evalPoly_map_smul, show (1 / (pertK I : ℚ)) = pertEps I from rfl,
        evalPoly_slackTuple₁ I B hB hd0 k, ← mul_assoc, hsgn]
    rw [hev] at hev_nonneg
    have hpos_abs : (0 : ℚ) < |(d₀ : ℚ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hd0)
    have hsub : 0 ≤ (P₁ I).b k - (P₁ I).M.mulVec ((P₁ I).basisPoint B hB) k :=
      (mul_nonneg_iff_of_pos_left hpos_abs).mp hev_nonneg
    linarith

theorem isValidBasis₂_iff_lex (B : Finset (Fin (m + n))) :
    (P₂ I).IsValidBasis B ↔
      ∃ hB : B.card = n,
        let d₀ := (basisMatrixInt₂ I B hB).det
        d₀ ≠ 0 ∧ ∀ k : Fin (m + n),
          lexNonneg ((slackTuple₂ I B hB k).map (signInt d₀ * ·)) = true := by
  constructor
  · rintro ⟨hB, hdetQ, hfeas⟩
    have hd0 : (basisMatrixInt₂ I B hB).det ≠ 0 := by
      intro h0; apply hdetQ; rw [basisMatrix_eq_cast₂, ← Int.cast_det, h0, Int.cast_zero]
    refine ⟨hB, hd0, fun k => ?_⟩
    set d₀ := (basisMatrixInt₂ I B hB).det
    have hsgn : (signInt d₀ : ℚ) * (d₀ : ℚ) = |(d₀ : ℚ)| := signInt_mul_abs d₀ hd0
    have hev : evalPoly ((slackTuple₂ I B hB k).map (signInt d₀ * ·)) (1 / (pertK I : ℚ)) =
        |(d₀ : ℚ)| * ((P₂ I).b k - (P₂ I).M.mulVec ((P₂ I).basisPoint B hB) k) := by
      rw [evalPoly_map_smul, show (1 / (pertK I : ℚ)) = pertEps I from rfl,
        evalPoly_slackTuple₂ I B hB hd0 k, ← mul_assoc, hsgn]
    have hge :
        0 ≤ evalPoly ((slackTuple₂ I B hB k).map (signInt d₀ * ·))
          (1 / (pertK I : ℚ)) := by
      rw [hev]
      exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (hfeas k))
    refine (poly_eval_nonneg_iff_lexNonneg _ ((max m n + 1) * Dmax I) (pertK I) ?_
      (pertK_ge_bound I) (pertK_pos I)).mp hge
    intro z hz
    rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
    rw [Int.natAbs_mul]
    have hsabs : (signInt d₀).natAbs ≤ 1 := by
      rcases signInt_ne_zero hd0 with h | h <;> simp [h]
    exact (Nat.mul_le_mul hsabs (slackTuple₂_natAbs_le I B hB k hw)).trans (by simp)
  · rintro ⟨hB, hd0, hlex⟩
    have hdetQ : ((P₂ I).basisMatrix B hB).det ≠ 0 := by
      rw [basisMatrix_eq_cast₂, ← Int.cast_det]
      exact Int.cast_ne_zero.mpr hd0
    refine ⟨hB, hdetQ, fun k => ?_⟩
    set d₀ := (basisMatrixInt₂ I B hB).det
    have hev_nonneg :
        0 ≤ evalPoly ((slackTuple₂ I B hB k).map (signInt d₀ * ·))
          (1 / (pertK I : ℚ)) := by
      refine (poly_eval_nonneg_iff_lexNonneg _ ((max m n + 1) * Dmax I) (pertK I) ?_
        (pertK_ge_bound I) (pertK_pos I)).mpr (hlex k)
      intro z hz
      rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
      rw [Int.natAbs_mul]
      have hsabs : (signInt d₀).natAbs ≤ 1 := by
        rcases signInt_ne_zero hd0 with h | h <;> simp [h]
      exact (Nat.mul_le_mul hsabs (slackTuple₂_natAbs_le I B hB k hw)).trans (by simp)
    have hsgn : (signInt d₀ : ℚ) * (d₀ : ℚ) = |(d₀ : ℚ)| := signInt_mul_abs d₀ hd0
    have hev : evalPoly ((slackTuple₂ I B hB k).map (signInt d₀ * ·)) (1 / (pertK I : ℚ)) =
        |(d₀ : ℚ)| * ((P₂ I).b k - (P₂ I).M.mulVec ((P₂ I).basisPoint B hB) k) := by
      rw [evalPoly_map_smul, show (1 / (pertK I : ℚ)) = pertEps I from rfl,
        evalPoly_slackTuple₂ I B hB hd0 k, ← mul_assoc, hsgn]
    rw [hev] at hev_nonneg
    have hpos_abs : (0 : ℚ) < |(d₀ : ℚ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hd0)
    have hsub : 0 ≤ (P₂ I).b k - (P₂ I).M.mulVec ((P₂ I).basisPoint B hB) k :=
      (mul_nonneg_iff_of_pos_left hpos_abs).mp hev_nonneg
    linarith

end LexicographicTest

section ExtractionAndBounds

variable {m n : ℕ} (I : BimatrixNash.Instance m n)

/-- Integer Cramer numerators for the row strategy from basis `B₁`. -/
def cramerNum₁ (B₁ : Finset (Fin (m + n))) (hB₁ : B₁.card = m) (i : Fin m) : ℤ :=
  ((basisMatrixInt₁ I B₁ hB₁).updateCol i
    (fun r => if m ≤ (Polyhedron.sortedBasis B₁ hB₁ r).val then 1 else 0)).det

/-- Integer Cramer numerators for the column strategy from basis `B₂`. -/
def cramerNum₂ (B₂ : Finset (Fin (m + n))) (hB₂ : B₂.card = n) (j : Fin n) : ℤ :=
  ((basisMatrixInt₂ I B₂ hB₂).updateCol j
    (fun s => if (Polyhedron.sortedBasis B₂ hB₂ s).val < m then 1 else 0)).det

/-- Unperturbed rational Nash equilibrium extractor from a basis pair `(B₁, B₂)`. -/
def extractCandidate (B₁ B₂ : Finset (Fin (m + n))) : BimatrixNash.Candidate m n :=
  let x : BimatrixNash.Strategy m :=
    if hB₁ : B₁.card = m then
      let den₁ := ∑ i : Fin m, cramerNum₁ I B₁ hB₁ i
      fun i => Rat.divInt (cramerNum₁ I B₁ hB₁ i) den₁
    else fun _ => 0
  let y : BimatrixNash.Strategy n :=
    if hB₂ : B₂.card = n then
      let den₂ := ∑ j : Fin n, cramerNum₂ I B₂ hB₂ j
      fun j => Rat.divInt (cramerNum₂ I B₂ hB₂ j) den₂
    else fun _ => 0
  (x, y)

theorem cramerNum₁_natAbs_le (B₁ : Finset (Fin (m + n))) (hB₁ : B₁.card = m) (i : Fin m) :
    (cramerNum₁ I B₁ hB₁ i).natAbs ≤ Dmax I := by
  refine det_minor_le_Dmax I (le_max_left m n) _ fun r c => ?_
  by_cases hc : c = i
  · subst hc
    have hb := one_le_entryBound I
    simp only [Matrix.updateCol_self]
    split_ifs <;> simp [hb]
  · simp [Matrix.updateCol_ne hc, basisMatrixInt₁, M₁Int_natAbs_le]

theorem cramerNum₂_natAbs_le (B₂ : Finset (Fin (m + n))) (hB₂ : B₂.card = n) (j : Fin n) :
    (cramerNum₂ I B₂ hB₂ j).natAbs ≤ Dmax I := by
  refine det_minor_le_Dmax I (le_max_right m n) _ fun s c => ?_
  by_cases hc : c = j
  · subst hc
    have hb := one_le_entryBound I
    simp only [Matrix.updateCol_self]
    split_ifs <;> simp [hb]
  · simp [Matrix.updateCol_ne hc, basisMatrixInt₂, M₂Int_natAbs_le]

private theorem head_nonneg_of_lexNonneg {l : List ℤ} (h : lexNonneg l = true) (a : ℤ)
    (rest : List ℤ) (hl : l = a :: rest) : 0 ≤ a := by
  subst hl
  by_cases ha0 : a = 0
  · simp [ha0]
  · simp [lexNonneg, ha0] at h
    exact h.le

theorem isSolution_extractCandidate {B₁ B₂ : Finset (Fin (m + n))}
    (hCL : IsCL (lhSetup I) (B₁, B₂)) (hne : (B₁, B₂) ≠ origin (lhSetup I)) :
    I.IsSolution (extractCandidate I B₁ B₂) := by
  classical
  have hV₁ : (P₁ I).IsValidBasis B₁ := hCL.1
  have hV₂ : (P₂ I).IsValidBasis B₂ := hCL.2.1
  have hcov : B₁ ∪ B₂ = Finset.univ := hCL.2.2
  have hdisj : Disjoint B₁ B₂ := isCL_disjoint (lhSetup I) hCL
  obtain ⟨hB₁, hd₀₁, hlex₁⟩ := (isValidBasis₁_iff_lex I B₁).mp hV₁
  obtain ⟨hB₂, hd₀₂, hlex₂⟩ := (isValidBasis₂_iff_lex I B₂).mp hV₂
  let d₀₁ := (basisMatrixInt₁ I B₁ hB₁).det
  let d₀₂ := (basisMatrixInt₂ I B₂ hB₂).det
  let rhs₁ : Fin m → ℤ :=
    fun r => if m ≤ (Polyhedron.sortedBasis B₁ hB₁ r).val then 1 else 0
  let rhs₂ : Fin n → ℤ :=
    fun s => if (Polyhedron.sortedBasis B₂ hB₂ s).val < m then 1 else 0
  let x0 : Fin m → ℚ := fun i => (cramerNum₁ I B₁ hB₁ i : ℚ) / (d₀₁ : ℚ)
  let y0 : Fin n → ℚ := fun j => (cramerNum₂ I B₂ hB₂ j : ℚ) / (d₀₂ : ℚ)
  have hd₁_q : (d₀₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd₀₁
  have hd₂_q : (d₀₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd₀₂
  have hx0_eq : ((P₁ I).basisMatrix B₁ hB₁).mulVec x0 = fun r => (rhs₁ r : ℚ) := by
    have hcr := Matrix.mulVec_cramer (basisMatrixInt₁ I B₁ hB₁) rhs₁
    ext r
    have hcr_r := congrArg (Int.cast : ℤ → ℚ) (congrFun hcr r)
    rw [basisMatrix_eq_cast₁]
    have hmul : (((basisMatrixInt₁ I B₁ hB₁).map Int.cast).mulVec x0) r =
        (((basisMatrixInt₁ I B₁ hB₁).mulVec
          ((basisMatrixInt₁ I B₁ hB₁).cramer rhs₁) r : ℤ) : ℚ) / (d₀₁ : ℚ) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, x0, Int.cast_sum, Int.cast_mul,
        Matrix.cramer_apply, cramerNum₁]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hmul, hcr_r]
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]
    exact mul_div_cancel_left₀ _ hd₁_q
  have hy0_eq : ((P₂ I).basisMatrix B₂ hB₂).mulVec y0 = fun s => (rhs₂ s : ℚ) := by
    have hcr := Matrix.mulVec_cramer (basisMatrixInt₂ I B₂ hB₂) rhs₂
    ext s
    have hcr_s := congrArg (Int.cast : ℤ → ℚ) (congrFun hcr s)
    rw [basisMatrix_eq_cast₂]
    have hmul : (((basisMatrixInt₂ I B₂ hB₂).map Int.cast).mulVec y0) s =
        (((basisMatrixInt₂ I B₂ hB₂).mulVec
          ((basisMatrixInt₂ I B₂ hB₂).cramer rhs₂) s : ℤ) : ℚ) / (d₀₂ : ℚ) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, y0, Int.cast_sum, Int.cast_mul,
        Matrix.cramer_apply, cramerNum₂]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hmul, hcr_s]
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]
    exact mul_div_cancel_left₀ _ hd₂_q
  have hM₁_feas : ∀ k : Fin (m + n),
      (P₁ I).M.mulVec x0 k ≤ if m ≤ k.val then (1 : ℚ) else 0 := by
    intro k
    have hlex_k := hlex₁ k
    have hhead := head_nonneg_of_lexNonneg hlex_k _ _ (by
      simp only [slackTuple₁, List.map_cons]; rfl)
    have hhead_q : (0 : ℚ) ≤ (signInt d₀₁ : ℚ) *
        (((if m ≤ k.val then d₀₁ else 0) -
          ∑ r : Fin m, if m ≤ (Polyhedron.sortedBasis B₁ hB₁ r).val then
            ((basisMatrixInt₁ I B₁ hB₁).updateRow r (M₁Int I k)).det
          else 0 : ℤ) : ℚ) := by
      exact_mod_cast hhead
    have hdetQ : ((P₁ I).basisMatrix B₁ hB₁).det ≠ 0 := by
      rw [basisMatrix_eq_cast₁, ← Int.cast_det]; exact hd₁_q
    have hx0_det :
        (d₀₁ : ℚ) * ((if m ≤ k.val then (1 : ℚ) else 0) - (P₁ I).M.mulVec x0 k) =
        (((if m ≤ k.val then d₀₁ else 0) -
          ∑ r : Fin m, if m ≤ (Polyhedron.sortedBasis B₁ hB₁ r).val then
            ((basisMatrixInt₁ I B₁ hB₁).updateRow r (M₁Int I k)).det
          else 0 : ℤ) : ℚ) := by
      have hunit := isUnit_iff_ne_zero.mpr hdetQ
      have hxb :
          x0 = ((P₁ I).basisMatrix B₁ hB₁)⁻¹.mulVec (fun r => (rhs₁ r : ℚ)) := by
        simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit] using
          congrArg (fun v => ((P₁ I).basisMatrix B₁ hB₁)⁻¹.mulVec v) hx0_eq
      have hd_cast : (d₀₁ : ℚ) = ((P₁ I).basisMatrix B₁ hB₁).det := by
        rw [basisMatrix_eq_cast₁, Int.cast_det]
      have hΔ_cast : ∀ r : Fin m,
          ((((basisMatrixInt₁ I B₁ hB₁).updateRow r (M₁Int I k)).det : ℤ) : ℚ) =
            (((P₁ I).basisMatrix B₁ hB₁).updateRow r ((P₁ I).M k)).det := by
        intro r
        trans (((basisMatrixInt₁ I B₁ hB₁).updateRow r (M₁Int I k)).map
          (Int.cast : ℤ → ℚ)).det
        · exact Int.cast_det _
        · rw [basisMatrix_eq_cast₁]
          congr 1; ext i j
          by_cases hi : i = r
          · subst hi; simp [P₁]
          · simp [Matrix.updateRow_ne hi, basisMatrixInt₁]
      have hmul_k : (d₀₁ : ℚ) * (P₁ I).M.mulVec x0 k =
          ∑ r : Fin m,
            ((((basisMatrixInt₁ I B₁ hB₁).updateRow r (M₁Int I k)).det : ℤ) : ℚ) *
            (rhs₁ r : ℚ) := by
        rw [hxb, hd_cast, mul_dot_basis_inv (P₁ I) hB₁ hdetQ]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hΔ_cast r]
      rw [mul_sub, hmul_k]
      simp only [Int.cast_sub, Int.cast_ite, Int.cast_zero, Int.cast_sum]
      congr 1
      · split_ifs <;> ring
      · refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only [rhs₁]
        split_ifs <;> simp
    have hsgn : (signInt d₀₁ : ℚ) * (d₀₁ : ℚ) = |(d₀₁ : ℚ)| :=
      signInt_mul_abs d₀₁ hd₀₁
    rw [← hx0_det, ← mul_assoc, hsgn] at hhead_q
    have hpos_abs : (0 : ℚ) < |(d₀₁ : ℚ)| := abs_pos.mpr hd₁_q
    linarith [(mul_nonneg_iff_of_pos_left hpos_abs).mp hhead_q]
  have hM₂_feas : ∀ k : Fin (m + n),
      (P₂ I).M.mulVec y0 k ≤ if k.val < m then (1 : ℚ) else 0 := by
    intro k
    have hlex_k := hlex₂ k
    have hhead := head_nonneg_of_lexNonneg hlex_k _ _ (by
      simp only [slackTuple₂, List.map_cons]; rfl)
    have hhead_q : (0 : ℚ) ≤ (signInt d₀₂ : ℚ) *
        (((if k.val < m then d₀₂ else 0) -
          ∑ s : Fin n, if (Polyhedron.sortedBasis B₂ hB₂ s).val < m then
            ((basisMatrixInt₂ I B₂ hB₂).updateRow s (M₂Int I k)).det
          else 0 : ℤ) : ℚ) := by
      exact_mod_cast hhead
    have hdetQ : ((P₂ I).basisMatrix B₂ hB₂).det ≠ 0 := by
      rw [basisMatrix_eq_cast₂, ← Int.cast_det]; exact hd₂_q
    have hy0_det :
        (d₀₂ : ℚ) * ((if k.val < m then (1 : ℚ) else 0) - (P₂ I).M.mulVec y0 k) =
        (((if k.val < m then d₀₂ else 0) -
          ∑ s : Fin n, if (Polyhedron.sortedBasis B₂ hB₂ s).val < m then
            ((basisMatrixInt₂ I B₂ hB₂).updateRow s (M₂Int I k)).det
          else 0 : ℤ) : ℚ) := by
      have hunit := isUnit_iff_ne_zero.mpr hdetQ
      have hyb :
          y0 = ((P₂ I).basisMatrix B₂ hB₂)⁻¹.mulVec (fun s => (rhs₂ s : ℚ)) := by
        simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit] using
          congrArg (fun v => ((P₂ I).basisMatrix B₂ hB₂)⁻¹.mulVec v) hy0_eq
      have hd_cast : (d₀₂ : ℚ) = ((P₂ I).basisMatrix B₂ hB₂).det := by
        rw [basisMatrix_eq_cast₂, Int.cast_det]
      have hΔ_cast : ∀ s : Fin n,
          ((((basisMatrixInt₂ I B₂ hB₂).updateRow s (M₂Int I k)).det : ℤ) : ℚ) =
            (((P₂ I).basisMatrix B₂ hB₂).updateRow s ((P₂ I).M k)).det := by
        intro s
        trans (((basisMatrixInt₂ I B₂ hB₂).updateRow s (M₂Int I k)).map
          (Int.cast : ℤ → ℚ)).det
        · exact Int.cast_det _
        · rw [basisMatrix_eq_cast₂]
          congr 1; ext i j
          by_cases hi : i = s
          · subst hi; simp [P₂]
          · simp [Matrix.updateRow_ne hi, basisMatrixInt₂]
      have hmul_k : (d₀₂ : ℚ) * (P₂ I).M.mulVec y0 k =
          ∑ s : Fin n,
            ((((basisMatrixInt₂ I B₂ hB₂).updateRow s (M₂Int I k)).det : ℤ) : ℚ) *
            (rhs₂ s : ℚ) := by
        rw [hyb, hd_cast, mul_dot_basis_inv (P₂ I) hB₂ hdetQ]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hΔ_cast s]
      rw [mul_sub, hmul_k]
      simp only [Int.cast_sub, Int.cast_ite, Int.cast_zero, Int.cast_sum]
      congr 1
      · split_ifs <;> ring
      · refine Finset.sum_congr rfl fun s _ => ?_
        dsimp only [rhs₂]
        split_ifs <;> simp
    have hsgn : (signInt d₀₂ : ℚ) * (d₀₂ : ℚ) = |(d₀₂ : ℚ)| :=
      signInt_mul_abs d₀₂ hd₀₂
    rw [← hy0_det, ← mul_assoc, hsgn] at hhead_q
    have hpos_abs : (0 : ℚ) < |(d₀₂ : ℚ)| := abs_pos.mpr hd₂_q
    linarith [(mul_nonneg_iff_of_pos_left hpos_abs).mp hhead_q]
  have hx0_nonneg : ∀ i : Fin m, 0 ≤ x0 i := fun i => by
    have h := hM₁_feas (Fin.castAdd n i)
    have hlt : (Fin.castAdd n i).val < m := i.isLt
    have hmul : (P₁ I).M.mulVec x0 (Fin.castAdd n i) = -x0 i := by
      simp only [P₁, Matrix.mulVec, dotProduct, Matrix.map_apply, M₁Int_castAdd]
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp only [hmul, Nat.not_le.mpr hlt, ↓reduceIte] at h
    linarith
  have hy0_nonneg : ∀ j : Fin n, 0 ≤ y0 j := fun j => by
    have h := hM₂_feas (Fin.natAdd m j)
    have hge : m ≤ (Fin.natAdd m j).val := Nat.le_add_right m j.val
    have hmul : (P₂ I).M.mulVec y0 (Fin.natAdd m j) = -y0 j := by
      simp only [P₂, Matrix.mulVec, dotProduct, Matrix.map_apply, M₂Int_natAdd]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simp only [hmul, Nat.not_lt.mpr hge, ↓reduceIte] at h
    linarith
  have hx0_tight :
      ∀ k ∈ B₁, (P₁ I).M.mulVec x0 k = if m ≤ k.val then (1 : ℚ) else 0 := by
    intro k hk
    obtain ⟨r, hr⟩ := (Polyhedron.mem_iff_exists_sortedBasis B₁ hB₁ k).mp hk
    have h := congrFun hx0_eq r
    dsimp only [rhs₁] at h
    have hmul_eq : ((P₁ I).basisMatrix B₁ hB₁).mulVec x0 r =
        (P₁ I).M.mulVec x0 (Polyhedron.sortedBasis B₁ hB₁ r) := rfl
    rw [hmul_eq, hr] at h
    simpa using h
  have hy0_tight : ∀ k ∈ B₂, (P₂ I).M.mulVec y0 k = if k.val < m then (1 : ℚ) else 0 := by
    intro k hk
    obtain ⟨s, hs⟩ := (Polyhedron.mem_iff_exists_sortedBasis B₂ hB₂ k).mp hk
    have h := congrFun hy0_eq s
    dsimp only [rhs₂] at h
    have hmul_eq : ((P₂ I).basisMatrix B₂ hB₂).mulVec y0 s =
        (P₂ I).M.mulVec y0 (Polyhedron.sortedBasis B₂ hB₂ s) := rfl
    rw [hmul_eq, hs] at h
    simpa using h
  have hx0_ne0 : x0 ≠ 0 := by
    intro hx0
    have hB₁_sub : B₁ ⊆ originB₁ m n := by
      intro k hk
      simp only [originB₁, Finset.mem_filter, Finset.mem_univ, true_and]
      have ht := hx0_tight k hk
      rw [hx0, Matrix.mulVec_zero] at ht
      by_contra hge
      simp only [not_lt.mp hge, ↓reduceIte] at ht
      norm_num at ht
    have hB₁_eq : B₁ = originB₁ m n :=
      Finset.eq_of_subset_of_card_le hB₁_sub (by rw [hB₁, card_originB₁])
    have hB₂_eq : B₂ = originB₂ m n := by
      ext k
      have huniv : k ∈ B₁ ∪ B₂ := by rw [hcov]; exact Finset.mem_univ k
      simp only [originB₂, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hk₂
        by_contra hge
        have hk₁ : k ∈ originB₁ m n :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, not_le.mp hge⟩
        rw [← hB₁_eq] at hk₁
        exact Finset.disjoint_left.mp hdisj hk₁ hk₂
      · intro hge
        rcases Finset.mem_union.mp huniv with hk₁ | hk₂
        · rw [hB₁_eq] at hk₁
          exact absurd (Finset.mem_filter.mp hk₁).2 (not_lt.mpr hge)
        · exact hk₂
    exact hne (Prod.ext hB₁_eq hB₂_eq)
  have hy0_ne0 : y0 ≠ 0 := by
    intro hy0
    have hB₂_sub : B₂ ⊆ originB₂ m n := by
      intro k hk
      simp only [originB₂, Finset.mem_filter, Finset.mem_univ, true_and]
      have ht := hy0_tight k hk
      rw [hy0, Matrix.mulVec_zero] at ht
      by_contra hlt
      simp only [not_le.mp hlt, ↓reduceIte] at ht
      norm_num at ht
    have hB₂_eq : B₂ = originB₂ m n :=
      Finset.eq_of_subset_of_card_le hB₂_sub (by rw [hB₂, card_originB₂])
    have hB₁_eq : B₁ = originB₁ m n := by
      ext k
      have huniv : k ∈ B₁ ∪ B₂ := by rw [hcov]; exact Finset.mem_univ k
      simp only [originB₁, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hk₁
        by_contra hge
        have hk₂ : k ∈ originB₂ m n :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, not_lt.mp hge⟩
        rw [← hB₂_eq] at hk₂
        exact Finset.disjoint_left.mp hdisj hk₁ hk₂
      · intro hlt
        rcases Finset.mem_union.mp huniv with hk₁ | hk₂
        · exact hk₁
        · rw [hB₂_eq] at hk₂
          exact absurd (Finset.mem_filter.mp hk₂).2 (not_le.mpr hlt)
    exact hne (Prod.ext hB₁_eq hB₂_eq)
  have hx0_sum_pos : 0 < ∑ i : Fin m, x0 i := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, x0 i₀ ≠ 0 := Function.ne_iff.mp hx0_ne0
    have hpos_i : 0 < x0 i₀ := lt_of_le_of_ne (hx0_nonneg i₀) hi₀.symm
    exact lt_of_lt_of_le hpos_i
      (Finset.single_le_sum (fun i _ => hx0_nonneg i) (Finset.mem_univ i₀))
  have hy0_sum_pos : 0 < ∑ j : Fin n, y0 j := by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, y0 j₀ ≠ 0 := Function.ne_iff.mp hy0_ne0
    have hpos_j : 0 < y0 j₀ := lt_of_le_of_ne (hy0_nonneg j₀) hj₀.symm
    exact lt_of_lt_of_le hpos_j
      (Finset.single_le_sum (fun j _ => hy0_nonneg j) (Finset.mem_univ j₀))
  let x : BimatrixNash.Strategy m := fun i => x0 i / ∑ r : Fin m, x0 r
  let y : BimatrixNash.Strategy n := fun j => y0 j / ∑ s : Fin n, y0 s
  have hext_eq : extractCandidate I B₁ B₂ = (x, y) := by
    dsimp only [extractCandidate]
    simp only [hB₁, ↓reduceDIte, hB₂]
    ext i
    · simp only [Rat.divInt_eq_div, x, x0, Int.cast_sum, ← Finset.sum_div]
      exact (div_div_div_cancel_right₀ hd₁_q _ _).symm
    · simp only [Rat.divInt_eq_div, y, y0, Int.cast_sum, ← Finset.sum_div]
      exact (div_div_div_cancel_right₀ hd₂_q _ _).symm
  rw [hext_eq]
  let I' : BimatrixNash.Instance m n :=
    { A := fun i j => (DA I : ℚ) * I.A i j + (shiftA I : ℚ)
      B := fun i j => (DB I : ℚ) * I.B i j + (shiftB I : ℚ)
      hm := I.hm
      hn := I.hn }
  refine (BimatrixNash.isSolution_affine I (Nat.cast_pos.mpr (DA_pos I))
    (Nat.cast_pos.mpr (DB_pos I)) (shiftA I : ℚ) (shiftB I : ℚ) (x, y)).mp ?_
  refine (BimatrixNash.isSolution_iff_bestResponse I').mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i; exact div_nonneg (hx0_nonneg i) hx0_sum_pos.le
  · rw [← Finset.sum_div, div_self hx0_sum_pos.ne']
  · intro j; exact div_nonneg (hy0_nonneg j) hy0_sum_pos.le
  · rw [← Finset.sum_div, div_self hy0_sum_pos.ne']
  · intro i hi i'
    have hxi_ne : x0 i ≠ 0 := fun h0 => by simp [x, h0] at hi
    have hnot₁ : Fin.castAdd n i ∉ B₁ := by
      intro hk
      have ht := hx0_tight _ hk
      have hlt : (Fin.castAdd n i).val < m := i.isLt
      have hmul : (P₁ I).M.mulVec x0 (Fin.castAdd n i) = -x0 i := by
        simp only [P₁, Matrix.mulVec, dotProduct, Matrix.map_apply, M₁Int_castAdd]
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp only [hmul, Nat.not_le.mpr hlt, ↓reduceIte] at ht
      exact hxi_ne (by linarith)
    have hi_B₂ : Fin.castAdd n i ∈ B₂ := by
      have huniv : Fin.castAdd n i ∈ B₁ ∪ B₂ := by rw [hcov]; exact Finset.mem_univ _
      exact (Finset.mem_union.mp huniv).resolve_left hnot₁
    have ht := hy0_tight _ hi_B₂
    have hlt : (Fin.castAdd n i).val < m := i.isLt
    have hrow_i : I'.rowPurePayoff i y0 = 1 := by
      simp only [hlt, ↓reduceIte] at ht
      simpa [I', BimatrixNash.Instance.rowPurePayoff, P₂, Matrix.mulVec, dotProduct,
        M₂Int_castAdd, posA_cast, mul_comm] using ht
    have hfeas_i' := hM₂_feas (Fin.castAdd n i')
    have hlt' : (Fin.castAdd n i').val < m := i'.isLt
    have hrow_i' : I'.rowPurePayoff i' y0 ≤ 1 := by
      simp only [hlt', ↓reduceIte] at hfeas_i'
      simpa [I', BimatrixNash.Instance.rowPurePayoff, P₂, Matrix.mulVec, dotProduct,
        M₂Int_castAdd, posA_cast, mul_comm] using hfeas_i'
    have hscale : ∀ r : Fin m, I'.rowPurePayoff r y =
        I'.rowPurePayoff r y0 / ∑ s : Fin n, y0 s := by
      intro r
      simp [BimatrixNash.Instance.rowPurePayoff, y, mul_div_assoc', Finset.sum_div]
    rw [hscale i, hscale i', hrow_i]
    exact div_le_div_of_nonneg_right hrow_i' hy0_sum_pos.le
  · intro j hj j'
    have hyj_ne : y0 j ≠ 0 := fun h0 => by simp [y, h0] at hj
    have hnot₂ : Fin.natAdd m j ∉ B₂ := by
      intro hk
      have ht := hy0_tight _ hk
      have hge : m ≤ (Fin.natAdd m j).val := Nat.le_add_right m j.val
      have hmul : (P₂ I).M.mulVec y0 (Fin.natAdd m j) = -y0 j := by
        simp only [P₂, Matrix.mulVec, dotProduct, Matrix.map_apply, M₂Int_natAdd]
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      simp only [hmul, Nat.not_lt.mpr hge, ↓reduceIte] at ht
      exact hyj_ne (by linarith)
    have hj_B₁ : Fin.natAdd m j ∈ B₁ := by
      have huniv : Fin.natAdd m j ∈ B₁ ∪ B₂ := by rw [hcov]; exact Finset.mem_univ _
      exact (Finset.mem_union.mp huniv).resolve_right hnot₂
    have ht := hx0_tight _ hj_B₁
    have hge : m ≤ (Fin.natAdd m j).val := Nat.le_add_right m j.val
    have hcol_j : I'.colPurePayoff x0 j = 1 := by
      simp only [hge, ↓reduceIte] at ht
      simpa [I', BimatrixNash.Instance.colPurePayoff, P₁, Matrix.mulVec, dotProduct,
        M₁Int_natAdd, posB_cast, mul_comm] using ht
    have hfeas_j' := hM₁_feas (Fin.natAdd m j')
    have hge' : m ≤ (Fin.natAdd m j').val := Nat.le_add_right m j'.val
    have hcol_j' : I'.colPurePayoff x0 j' ≤ 1 := by
      simp only [hge', ↓reduceIte] at hfeas_j'
      simpa [I', BimatrixNash.Instance.colPurePayoff, P₁, Matrix.mulVec, dotProduct,
        M₁Int_natAdd, posB_cast, mul_comm] using hfeas_j'
    have hscale : ∀ c : Fin n, I'.colPurePayoff x c =
        I'.colPurePayoff x0 c / ∑ r : Fin m, x0 r := by
      intro c
      simp [BimatrixNash.Instance.colPurePayoff, x, div_mul_eq_mul_div, Finset.sum_div]
    rw [hscale j, hscale j', hcol_j]
    exact div_le_div_of_nonneg_right hcol_j' hx0_sum_pos.le

private theorem list_int_sum_le_len_mul (l : List ℤ) (b : ℤ) (hb : ∀ z ∈ l, z ≤ b) :
    l.sum ≤ (l.length : ℤ) * b := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith [hb x (by simp), ih fun z hz => hb z (by simp [hz])]

theorem extractCandidate_length_le_witnessBound {B₁ B₂ : Finset (Fin (m + n))}
    (_hCL : IsCL (lhSetup I) (B₁, B₂)) (_hne : (B₁, B₂) ≠ origin (lhSetup I)) :
    (BimatrixNash.encRawCandidate (BimatrixNash.rawCandidate
      (extractCandidate I B₁ B₂))).length ≤
      BimatrixNash.witnessBound (BimatrixNash.encRawBimatrix
        (BimatrixNash.rawInstance ⟨m, n, I⟩)).length := by
  set L := (BimatrixNash.encRawBimatrix (BimatrixNash.rawInstance ⟨m, n, I⟩)).length
  obtain ⟨hmL, hnL, hmnL, _, hL1, hDA, hDB, hAL, hBL⟩ :=
    BimatrixNash.instance_size_bounds ⟨m, n, I⟩
  change m ≤ L at hmL
  change n ≤ L at hnL
  change m * n ≤ L at hmnL
  change 1 ≤ L at hL1
  change ((BimatrixNash.rawInstance ⟨m, n, I⟩).1.flatten.map Rat.den).prod < 2 ^ L at hDA
  change ((BimatrixNash.rawInstance ⟨m, n, I⟩).2.flatten.map Rat.den).prod < 2 ^ L at hDB
  have hDA_eq : ((BimatrixNash.rawInstance ⟨m, n, I⟩).1.flatten.map Rat.den).prod = DA I := by
    simp [BimatrixNash.rawInstance, DA, List.map_flatten, List.map_ofFn, Function.comp_def]
  have hDB_eq : ((BimatrixNash.rawInstance ⟨m, n, I⟩).2.flatten.map Rat.den).prod = DB I := by
    simp [BimatrixNash.rawInstance, DB, List.map_flatten, List.map_ofFn, Function.comp_def]
  rw [hDA_eq] at hDA
  rw [hDB_eq] at hDB
  have hL_le_pow : L ≤ 2 ^ L := Nat.lt_two_pow_self.le
  have hshiftA : shiftA I ≤ 2 ^ (3 * L) := by
    have h_entry :
        ∀ i j, ((intEntryA I i j).natAbs : ℤ) ≤ ((2 ^ (2 * L) - 1 : ℕ) : ℤ) := by
      intro i j
      have hAL_ij : (encRat (I.A i j)).length ≤ L := hAL i j
      have hnum : (I.A i j).num.natAbs ≤ 2 ^ L - 1 :=
        Nat.le_sub_one_of_lt ((natAbs_num_lt_two_pow_length_encRat (I.A i j)).trans_le
          (Nat.pow_le_pow_right (by omega) hAL_ij))
      have hden_div : DA I / (I.A i j).den ≤ DA I := Nat.div_le_self _ _
      have hmul : (intEntryA I i j).natAbs ≤ (2 ^ L - 1) * (2 ^ L - 1) := by
        rw [intEntryA, Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.mul_le_mul hnum (hden_div.trans (Nat.le_sub_one_of_lt hDA))
      have h2L : (2 ^ L - 1) * (2 ^ L - 1) ≤ 2 ^ (2 * L) - 1 := by
        have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
        have h2 : 1 ≤ 2 ^ (2 * L) := Nat.one_le_two_pow
        have hpow : 2 ^ L * 2 ^ L = 2 ^ (2 * L) := by rw [← pow_add, two_mul]
        zify [h1, h2]
        nlinarith [hpow]
      exact_mod_cast (hmul.trans h2L)
    have hsum : ((List.ofFn fun i : Fin m =>
        List.ofFn fun j : Fin n => ((intEntryA I i j).natAbs : ℤ)).flatten).sum ≤
        ((m * n * (2 ^ (2 * L) - 1) : ℕ) : ℤ) := by
      have hlen : (List.ofFn fun i : Fin m =>
          List.ofFn fun j : Fin n => ((intEntryA I i j).natAbs : ℤ)).flatten.length = m * n := by
        simp [List.length_flatten, Function.comp_def]
      have hle := list_int_sum_le_len_mul
        (List.ofFn fun i : Fin m =>
          List.ofFn fun j : Fin n => ((intEntryA I i j).natAbs : ℤ)).flatten
        ((2 ^ (2 * L) - 1 : ℕ) : ℤ)
        (fun z hz => by
          rw [List.mem_flatten] at hz
          rcases hz with ⟨row, hr, hz'⟩
          rcases List.mem_ofFn.mp hr with ⟨i, rfl⟩
          rcases List.mem_ofFn.mp hz' with ⟨j, rfl⟩
          exact h_entry i j)
      rw [hlen] at hle
      simpa [Nat.cast_mul, mul_assoc] using hle
    have hmn_bound : 1 + (m * n * (2 ^ (2 * L) - 1)) ≤ 2 ^ (3 * L) := by
      have h1 : 1 ≤ 2 ^ (2 * L) := Nat.one_le_two_pow
      have h2 : m * n * (2 ^ (2 * L) - 1) + 1 ≤ m * n * 2 ^ (2 * L) := by
        have hmn1 : 1 ≤ m * n := Nat.mul_pos I.hm I.hn
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        have hge : m * n ≤ m * n * 2 ^ (2 * L) := Nat.le_mul_of_pos_right _ h1
        omega
      calc 1 + m * n * (2 ^ (2 * L) - 1)
          = m * n * (2 ^ (2 * L) - 1) + 1 := Nat.add_comm _ _
        _ ≤ m * n * 2 ^ (2 * L) := h2
        _ ≤ 2 ^ L * 2 ^ (2 * L) := Nat.mul_le_mul_right _ (hmnL.trans hL_le_pow)
        _ = 2 ^ (3 * L) := by rw [← pow_add]; ring_nf
    dsimp only [shiftA]
    have hmn_z : (1 : ℤ) + ((m * n * (2 ^ (2 * L) - 1) : ℕ) : ℤ) ≤ 2 ^ (3 * L) := by
      exact_mod_cast hmn_bound
    linarith [hsum, hmn_z]
  have hshiftB : shiftB I ≤ 2 ^ (3 * L) := by
    have h_entry :
        ∀ i j, ((intEntryB I i j).natAbs : ℤ) ≤ ((2 ^ (2 * L) - 1 : ℕ) : ℤ) := by
      intro i j
      have hBL_ij : (encRat (I.B i j)).length ≤ L := hBL i j
      have hnum : (I.B i j).num.natAbs ≤ 2 ^ L - 1 :=
        Nat.le_sub_one_of_lt ((natAbs_num_lt_two_pow_length_encRat (I.B i j)).trans_le
          (Nat.pow_le_pow_right (by omega) hBL_ij))
      have hden_div : DB I / (I.B i j).den ≤ DB I := Nat.div_le_self _ _
      have hmul : (intEntryB I i j).natAbs ≤ (2 ^ L - 1) * (2 ^ L - 1) := by
        rw [intEntryB, Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.mul_le_mul hnum (hden_div.trans (Nat.le_sub_one_of_lt hDB))
      have h2L : (2 ^ L - 1) * (2 ^ L - 1) ≤ 2 ^ (2 * L) - 1 := by
        have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
        have h2 : 1 ≤ 2 ^ (2 * L) := Nat.one_le_two_pow
        have hpow : 2 ^ L * 2 ^ L = 2 ^ (2 * L) := by rw [← pow_add, two_mul]
        zify [h1, h2]
        nlinarith [hpow]
      exact_mod_cast (hmul.trans h2L)
    have hsum : ((List.ofFn fun i : Fin m =>
        List.ofFn fun j : Fin n => ((intEntryB I i j).natAbs : ℤ)).flatten).sum ≤
        ((m * n * (2 ^ (2 * L) - 1) : ℕ) : ℤ) := by
      have hlen : (List.ofFn fun i : Fin m =>
          List.ofFn fun j : Fin n => ((intEntryB I i j).natAbs : ℤ)).flatten.length = m * n := by
        simp [List.length_flatten, Function.comp_def]
      have hle := list_int_sum_le_len_mul
        (List.ofFn fun i : Fin m =>
          List.ofFn fun j : Fin n => ((intEntryB I i j).natAbs : ℤ)).flatten
        ((2 ^ (2 * L) - 1 : ℕ) : ℤ)
        (fun z hz => by
          rw [List.mem_flatten] at hz
          rcases hz with ⟨row, hr, hz'⟩
          rcases List.mem_ofFn.mp hr with ⟨i, rfl⟩
          rcases List.mem_ofFn.mp hz' with ⟨j, rfl⟩
          exact h_entry i j)
      rw [hlen] at hle
      simpa [Nat.cast_mul, mul_assoc] using hle
    have hmn_bound : 1 + (m * n * (2 ^ (2 * L) - 1)) ≤ 2 ^ (3 * L) := by
      have h1 : 1 ≤ 2 ^ (2 * L) := Nat.one_le_two_pow
      have h2 : m * n * (2 ^ (2 * L) - 1) + 1 ≤ m * n * 2 ^ (2 * L) := by
        have hmn1 : 1 ≤ m * n := Nat.mul_pos I.hm I.hn
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        have hge : m * n ≤ m * n * 2 ^ (2 * L) := Nat.le_mul_of_pos_right _ h1
        omega
      calc 1 + m * n * (2 ^ (2 * L) - 1)
          = m * n * (2 ^ (2 * L) - 1) + 1 := Nat.add_comm _ _
        _ ≤ m * n * 2 ^ (2 * L) := h2
        _ ≤ 2 ^ L * 2 ^ (2 * L) := Nat.mul_le_mul_right _ (hmnL.trans hL_le_pow)
        _ = 2 ^ (3 * L) := by rw [← pow_add]; ring_nf
    dsimp only [shiftB]
    have hmn_z : (1 : ℤ) + ((m * n * (2 ^ (2 * L) - 1) : ℕ) : ℤ) ≤ 2 ^ (3 * L) := by
      exact_mod_cast hmn_bound
    linarith [hsum, hmn_z]
  have hentry : entryBound I ≤ 2 ^ (3 * L + 1) := by
    have hmax : max (shiftA I) (shiftB I) ≤ 2 ^ (3 * L) := max_le hshiftA hshiftB
    have hpos : 0 ≤ 2 * max (shiftA I) (shiftB I) :=
      mul_nonneg (by decide) (le_max_of_le_left (shiftA_pos I).le)
    have hle : (2 * max (shiftA I) (shiftB I)).natAbs ≤ 2 * 2 ^ (3 * L) := by
      have hz :
          ((2 * max (shiftA I) (shiftB I)).natAbs : ℤ) ≤ ((2 * 2 ^ (3 * L) : ℕ) : ℤ) := by
        rw [Int.natAbs_of_nonneg hpos]
        push_cast
        linarith
      exact_mod_cast hz
    simpa [entryBound, pow_succ'] using hle
  have hDmax_bound : Dmax I ≤ 2 ^ (5 * L ^ 2) := by
    set k := max m n
    have hkL : k ≤ L := max_le hmL hnL
    have hfac : k.factorial ≤ 2 ^ (L ^ 2) := by
      calc k.factorial ≤ k ^ k := Nat.factorial_le_pow k
        _ ≤ L ^ L := (Nat.pow_le_pow_right (lt_of_lt_of_le I.hm (le_max_left m n)) hkL).trans
            (Nat.pow_le_pow_left hkL L)
        _ ≤ (2 ^ L) ^ L := Nat.pow_le_pow_left hL_le_pow L
        _ = 2 ^ (L * L) := (pow_mul 2 L L).symm
        _ = 2 ^ (L ^ 2) := by rw [sq]
    have hpow : (entryBound I) ^ k ≤ 2 ^ (4 * L ^ 2) := by
      calc (entryBound I) ^ k ≤ (2 ^ (3 * L + 1)) ^ k := Nat.pow_le_pow_left hentry k
        _ ≤ (2 ^ (3 * L + 1)) ^ L := Nat.pow_le_pow_right (by positivity) hkL
        _ = 2 ^ ((3 * L + 1) * L) := (pow_mul 2 (3 * L + 1) L).symm
        _ ≤ 2 ^ (4 * L ^ 2) := by
          refine Nat.pow_le_pow_right (by omega) ?_
          nlinarith [show L ≤ L ^ 2 from Nat.le_self_pow (by omega) L]
    calc Dmax I = k.factorial * (entryBound I) ^ k := rfl
      _ ≤ 2 ^ (L ^ 2) * 2 ^ (4 * L ^ 2) := Nat.mul_le_mul hfac hpow
      _ = 2 ^ (5 * L ^ 2) := by rw [← pow_add]; ring_nf
  have hx_bound : ∀ i : Fin m, (encRat ((extractCandidate I B₁ B₂).1 i)).length ≤
      18 * L ^ 2 + 7 := by
    intro i
    dsimp only [extractCandidate]
    by_cases hB₁ : B₁.card = m
    · simp only [hB₁, ↓reduceDIte]
      refine (length_encRat_divInt_le _ _).trans ?_
      have ha : (cramerNum₁ I B₁ hB₁ i).natAbs ≤ 2 ^ (5 * L ^ 2) :=
        (cramerNum₁_natAbs_le I B₁ hB₁ i).trans hDmax_bound
      have hb : (∑ r : Fin m, cramerNum₁ I B₁ hB₁ r).natAbs ≤ 2 ^ (6 * L ^ 2) := by
        calc (∑ r : Fin m, cramerNum₁ I B₁ hB₁ r).natAbs
            ≤ ∑ r : Fin m, (cramerNum₁ I B₁ hB₁ r).natAbs := Int.natAbs_sum_le _ _
          _ ≤ ∑ _r : Fin m, 2 ^ (5 * L ^ 2) :=
              Finset.sum_le_sum fun r _ => (cramerNum₁_natAbs_le I B₁ hB₁ r).trans hDmax_bound
          _ = m * 2 ^ (5 * L ^ 2) := by simp
          _ ≤ 2 ^ L * 2 ^ (5 * L ^ 2) := Nat.mul_le_mul_right _ (hmL.trans hL_le_pow)
          _ = 2 ^ (5 * L ^ 2 + L) := by rw [← pow_add]; ring_nf
          _ ≤ 2 ^ (6 * L ^ 2) := by
            refine Nat.pow_le_pow_right (by omega) ?_
            nlinarith [show L ≤ L ^ 2 from Nat.le_self_pow (by omega) L]
      have h1 : (encIntBin (cramerNum₁ I B₁ hB₁ i)).length ≤ 5 * L ^ 2 + 2 := by
        rw [length_encIntBin]
        have hsz := Nat.size_le.mpr
          (ha.trans_lt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)))
        omega
      have h2 :
          (encIntBin (∑ r : Fin m, cramerNum₁ I B₁ hB₁ r)).length ≤ 6 * L ^ 2 + 2 := by
        rw [length_encIntBin]
        have hsz := Nat.size_le.mpr
          (hb.trans_lt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)))
        omega
      omega
    · simp [hB₁]
  have hy_bound : ∀ j : Fin n, (encRat ((extractCandidate I B₁ B₂).2 j)).length ≤
      18 * L ^ 2 + 7 := by
    intro j
    dsimp only [extractCandidate]
    by_cases hB₂ : B₂.card = n
    · simp only [hB₂, ↓reduceDIte]
      refine (length_encRat_divInt_le _ _).trans ?_
      have ha : (cramerNum₂ I B₂ hB₂ j).natAbs ≤ 2 ^ (5 * L ^ 2) :=
        (cramerNum₂_natAbs_le I B₂ hB₂ j).trans hDmax_bound
      have hb : (∑ s : Fin n, cramerNum₂ I B₂ hB₂ s).natAbs ≤ 2 ^ (6 * L ^ 2) := by
        calc (∑ s : Fin n, cramerNum₂ I B₂ hB₂ s).natAbs
            ≤ ∑ s : Fin n, (cramerNum₂ I B₂ hB₂ s).natAbs := Int.natAbs_sum_le _ _
          _ ≤ ∑ _s : Fin n, 2 ^ (5 * L ^ 2) :=
              Finset.sum_le_sum fun s _ => (cramerNum₂_natAbs_le I B₂ hB₂ s).trans hDmax_bound
          _ = n * 2 ^ (5 * L ^ 2) := by simp
          _ ≤ 2 ^ L * 2 ^ (5 * L ^ 2) := Nat.mul_le_mul_right _ (hnL.trans hL_le_pow)
          _ = 2 ^ (5 * L ^ 2 + L) := by rw [← pow_add]; ring_nf
          _ ≤ 2 ^ (6 * L ^ 2) := by
            refine Nat.pow_le_pow_right (by omega) ?_
            nlinarith [show L ≤ L ^ 2 from Nat.le_self_pow (by omega) L]
      have h1 : (encIntBin (cramerNum₂ I B₂ hB₂ j)).length ≤ 5 * L ^ 2 + 2 := by
        rw [length_encIntBin]
        have hsz := Nat.size_le.mpr
          (ha.trans_lt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)))
        omega
      have h2 :
          (encIntBin (∑ s : Fin n, cramerNum₂ I B₂ hB₂ s)).length ≤ 6 * L ^ 2 + 2 := by
        rw [length_encIntBin]
        have hsz := Nat.size_le.mpr
          (hb.trans_lt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)))
        omega
      omega
    · simp [hB₂]
  have hl₁ : (encList encRat (List.ofFn (extractCandidate I B₁ B₂).1)).length ≤
      L * (2 * (18 * L ^ 2 + 7) + 1) := by
    refine (length_encList_le (b := 18 * L ^ 2 + 7) encRat _ fun q hq => ?_).trans ?_
    · rcases List.mem_ofFn.mp hq with ⟨i, rfl⟩
      exact hx_bound i
    · rw [List.length_ofFn]
      exact Nat.mul_le_mul_right _ hmL
  have hl₂ : (encList encRat (List.ofFn (extractCandidate I B₁ B₂).2)).length ≤
      L * (2 * (18 * L ^ 2 + 7) + 1) := by
    refine (length_encList_le (b := 18 * L ^ 2 + 7) encRat _ fun q hq => ?_).trans ?_
    · rcases List.mem_ofFn.mp hq with ⟨j, rfl⟩
      exact hy_bound j
    · rw [List.length_ofFn]
      exact Nat.mul_le_mul_right _ hnL
  change (BimatrixNash.encRawCandidate
      (List.ofFn (extractCandidate I B₁ B₂).1,
       List.ofFn (extractCandidate I B₁ B₂).2)).length ≤
    BimatrixNash.witnessBound L
  rw [length_encPair]
  simp only [BimatrixNash.witnessBound]
  have h1 : L ≤ L ^ 3 := Nat.le_self_pow (by omega) L
  nlinarith

end ExtractionAndBounds

end TfnpLean.LemkeHowson
