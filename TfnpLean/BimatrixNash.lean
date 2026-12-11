/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Bimatrix Nash equilibrium

Two-player finite normal-form games with rational payoffs `(A, B) ∈ ℚ^{m × n}`, mixed
strategies over finite action sets `Fin m` and `Fin n` with `0 < m` and `0 < n`, and
exact rational mixed Nash equilibria.

## Main definitions

* `BimatrixNash.Strategy`: mixed strategy vector `Fin k → ℚ`.
* `BimatrixNash.IsMixedStrategy`: nonnegativity and unit probability sum.
* `BimatrixNash.Candidate`: strategy pair `(x, y)` for the row and column players.
* `BimatrixNash.Instance`: rational payoff matrices `(A, B)` of nonempty dimensions `m × n`.
* `BimatrixNash.Instance.rowPurePayoff`, `colPurePayoff`, `rowPayoff`, `colPayoff`: pure
  and expected payoffs.
* `BimatrixNash.Instance.IsSolution`: exact mixed Nash equilibrium condition.

## Main statements

* `BimatrixNash.isSolution_iff_bestResponse`: Nash equilibrium iff every played pure
  strategy attains maximum payoff against the opponent's mixed strategy.
* `BimatrixNash.rowPurePayoff_lt_implies_zero`, `colPurePayoff_lt_implies_zero`: strictly
  suboptimal pure strategies receive zero probability in equilibrium.
* `BimatrixNash.isSolution_affine`: positive affine payoff transformations (positive scale
  and constant shift per player) preserve the set of Nash equilibria.

## References

* [C. H. Papadimitriou, *On the complexity of the parity argument and other inefficient
  proofs of existence*, JCSS 48(3), 1994, Theorem 8][Pap94]
* [B. von Stengel, *Equilibrium computation for two-player games in strategic and extensive
  form*, Algorithmic Game Theory, Ch. 3, 2007][vonStengel2007]
-/

@[expose] public section

namespace TfnpLean.BimatrixNash

/-- A mixed strategy over `k` pure actions, represented as a vector of rationals. -/
abbrev Strategy (k : ℕ) := Fin k → ℚ

/-- A strategy `x : Fin k → ℚ` is a valid mixed strategy if every entry is nonnegative and
the entries sum to `1`. -/
def IsMixedStrategy {k : ℕ} (x : Strategy k) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1

instance {k : ℕ} (x : Strategy k) : Decidable (IsMixedStrategy x) :=
  inferInstanceAs (Decidable ((∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1))

/-- A candidate solution for an `m × n` bimatrix game: a pair of mixed strategies `(x, y)`. -/
abbrev Candidate (m n : ℕ) := Strategy m × Strategy n

/-- A two-player rational bimatrix game `(A, B)` with nonempty action sets `0 < m` and
`0 < n`. -/
structure Instance (m n : ℕ) where
  /-- Payoff matrix for the row player. -/
  A : Fin m → Fin n → ℚ
  /-- Payoff matrix for the column player. -/
  B : Fin m → Fin n → ℚ
  /-- The row player has at least one pure strategy. -/
  hm : 0 < m
  /-- The column player has at least one pure strategy. -/
  hn : 0 < n

namespace Instance

variable {m n : ℕ} (I : Instance m n)

/-- Row player's expected payoff from playing pure action `i` against `y`. -/
def rowPurePayoff (i : Fin m) (y : Strategy n) : ℚ :=
  ∑ j, I.A i j * y j

/-- Column player's expected payoff from playing pure action `j` against `x`. -/
def colPurePayoff (x : Strategy m) (j : Fin n) : ℚ :=
  ∑ i, x i * I.B i j

/-- Row player's expected payoff under mixed strategy pair `(x, y)`. -/
def rowPayoff (x : Strategy m) (y : Strategy n) : ℚ :=
  ∑ i, x i * I.rowPurePayoff i y

/-- Column player's expected payoff under mixed strategy pair `(x, y)`. -/
def colPayoff (x : Strategy m) (y : Strategy n) : ℚ :=
  ∑ j, I.colPurePayoff x j * y j

/-- `(x, y)` is an exact mixed Nash equilibrium of `I` when both are mixed strategies and no
unilateral pure-strategy deviation strictly improves either player's expected payoff. -/
def IsSolution (s : Candidate m n) : Prop :=
  IsMixedStrategy s.1 ∧ IsMixedStrategy s.2 ∧
    (∀ i, I.rowPurePayoff i s.2 ≤ I.rowPayoff s.1 s.2) ∧
    (∀ j, I.colPurePayoff s.1 j ≤ I.colPayoff s.1 s.2)

instance (s : Candidate m n) : Decidable (I.IsSolution s) :=
  inferInstanceAs (Decidable
    (IsMixedStrategy s.1 ∧ IsMixedStrategy s.2 ∧
      (∀ i, I.rowPurePayoff i s.2 ≤ I.rowPayoff s.1 s.2) ∧
      (∀ j, I.colPurePayoff s.1 j ≤ I.colPayoff s.1 s.2)))

end Instance

section Sanity

variable {m n : ℕ} (I : Instance m n)

private lemma sum_mul_eq_const_of_le {k : ℕ} {w v : Fin k → ℚ} {c : ℚ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hv : ∀ i, v i ≤ c)
    (hsum : c ≤ ∑ i, w i * v i) : ∀ i, 0 < w i → v i = c := by
  have hdiff_nonneg : ∀ i, 0 ≤ w i * (c - v i) := fun i =>
    mul_nonneg (hw0 i) (sub_nonneg.mpr (hv i))
  have hsum_zero : ∑ i, w i * (c - v i) = 0 := by
    have hexp : ∑ i, w i * (c - v i) = c - ∑ i, w i * v i := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
    rw [hexp]
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => hdiff_nonneg i)]
  intro i hi
  have hi_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hdiff_nonneg j)).mp
    hsum_zero i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hi_zero with hwi | hci
  · linarith
  · linarith

private lemma weighted_le_of_bestResponse {k : ℕ} {w v : Fin k → ℚ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hbr : ∀ i, 0 < w i → ∀ i', v i' ≤ v i) : ∀ i', v i' ≤ ∑ i, w i * v i := by
  intro i'
  have hterm : ∀ i, w i * v i' ≤ w i * v i := by
    intro i
    rcases eq_or_lt_of_le (hw0 i) with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hbr i hpos i') (hw0 i)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
  rw [← Finset.sum_mul, hw1, one_mul] at hsum
  exact hsum

/-- Characterization of Nash equilibrium by best-response support: `(x, y)` is a solution iff
both are mixed strategies and every pure action played with positive probability achieves
maximum payoff against the opponent's mixed strategy. -/
theorem isSolution_iff_bestResponse {x : Strategy m} {y : Strategy n} :
    I.IsSolution (x, y) ↔
      IsMixedStrategy x ∧ IsMixedStrategy y ∧
        (∀ i, 0 < x i → ∀ i', I.rowPurePayoff i' y ≤ I.rowPurePayoff i y) ∧
        (∀ j, 0 < y j → ∀ j', I.colPurePayoff x j' ≤ I.colPurePayoff x j) := by
  constructor
  · rintro ⟨hx, hy, hrow, hcol⟩
    refine ⟨hx, hy, ?_, ?_⟩
    · intro i hi i'
      have heq := sum_mul_eq_const_of_le hx.1 hx.2 hrow le_rfl i hi
      rw [heq]
      exact hrow i'
    · intro j hj j'
      have heq := sum_mul_eq_const_of_le hy.1 hy.2 hcol
        (by simp_rw [mul_comm (y _) (I.colPurePayoff x _)]; exact le_rfl) j hj
      · rw [heq]
        exact hcol j'
  · rintro ⟨hx, hy, hrow, hcol⟩
    refine ⟨hx, hy, ?_, ?_⟩
    · exact weighted_le_of_bestResponse hx.1 hx.2 hrow
    · simp_rw [Instance.colPayoff, mul_comm (I.colPurePayoff x _) (y _)]
      exact weighted_le_of_bestResponse hy.1 hy.2 hcol

/-- If a pure row action yields strictly lower payoff than another against `y`, it receives
zero probability in any equilibrium `(x, y)`. -/
theorem rowPurePayoff_lt_implies_zero {x : Strategy m} {y : Strategy n}
    (hsol : I.IsSolution (x, y)) {i i' : Fin m}
    (hlt : I.rowPurePayoff i y < I.rowPurePayoff i' y) : x i = 0 := by
  have hbr := ((isSolution_iff_bestResponse I).mp hsol).2.2.1
  by_contra hne
  have hpos : 0 < x i := lt_of_le_of_ne (hsol.1.1 i) (Ne.symm hne)
  linarith [hbr i hpos i']

/-- If a pure column action yields strictly lower payoff than another against `x`, it receives
zero probability in any equilibrium `(x, y)`. -/
theorem colPurePayoff_lt_implies_zero {x : Strategy m} {y : Strategy n}
    (hsol : I.IsSolution (x, y)) {j j' : Fin n}
    (hlt : I.colPurePayoff x j < I.colPurePayoff x j') : y j = 0 := by
  have hbr := ((isSolution_iff_bestResponse I).mp hsol).2.2.2
  by_contra hne
  have hpos : 0 < y j := lt_of_le_of_ne (hsol.2.1.1 j) (Ne.symm hne)
  linarith [hbr j hpos j']

/-- Positive affine transformations of each player's payoff matrix preserve Nash equilibria. -/
theorem isSolution_affine {m n : ℕ} (I : Instance m n) {α β : ℚ} (hα : 0 < α) (hβ : 0 < β)
    (cA cB : ℚ) (s : Candidate m n) :
    let I' : Instance m n :=
      { A := fun i j => α * I.A i j + cA
        B := fun i j => β * I.B i j + cB
        hm := I.hm
        hn := I.hn }
    I'.IsSolution s ↔ I.IsSolution s := by
  intro I'
  rcases s with ⟨x, y⟩
  have hrow_pure : ∀ (hy : IsMixedStrategy y) i,
      I'.rowPurePayoff i y = α * I.rowPurePayoff i y + cA := by
    intro hy i
    simp only [Instance.rowPurePayoff, I']
    calc ∑ j, (α * I.A i j + cA) * y j
        = ∑ j, (α * (I.A i j * y j) + cA * y j) := by
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = α * (∑ j, I.A i j * y j) + cA * (∑ j, y j) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = α * I.rowPurePayoff i y + cA := by rw [hy.2, mul_one]; rfl
  have hcol_pure : ∀ (hx : IsMixedStrategy x) j,
      I'.colPurePayoff x j = β * I.colPurePayoff x j + cB := by
    intro hx j
    simp only [Instance.colPurePayoff, I']
    calc ∑ i, x i * (β * I.B i j + cB)
        = ∑ i, (β * (x i * I.B i j) + cB * x i) := by
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = β * (∑ i, x i * I.B i j) + cB * (∑ i, x i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = β * I.colPurePayoff x j + cB := by rw [hx.2, mul_one]; rfl
  constructor
  · intro hsol
    rcases ((isSolution_iff_bestResponse I').mp hsol) with ⟨hx, hy, hrow, hcol⟩
    refine (isSolution_iff_bestResponse I).mpr ⟨hx, hy, ?_, ?_⟩
    · intro i hi i'
      have h1 := hrow i hi i'
      rw [hrow_pure hy i', hrow_pure hy i] at h1
      nlinarith
    · intro j hj j'
      have h1 := hcol j hj j'
      rw [hcol_pure hx j', hcol_pure hx j] at h1
      nlinarith
  · intro hsol
    rcases ((isSolution_iff_bestResponse I).mp hsol) with ⟨hx, hy, hrow, hcol⟩
    refine (isSolution_iff_bestResponse I').mpr ⟨hx, hy, ?_, ?_⟩
    · intro i hi i'
      rw [hrow_pure hy i', hrow_pure hy i]
      nlinarith [hrow i hi i']
    · intro j hj j'
      rw [hcol_pure hx j', hcol_pure hx j]
      nlinarith [hcol j hj j']

end Sanity

end TfnpLean.BimatrixNash
