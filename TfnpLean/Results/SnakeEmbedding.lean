/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.StrongSperner
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.IntervalCases

/-!
# Snake embedding for StrongSperner: correctness

The third step of the hardness chain from End-of-Line to Pure-Circuit [DFHM24, Remark 3,
p. 11]: reducing StrongSperner with `N = 2` and large side length `M` to StrongSperner with
side length `6` and dimension `N' = 2 + 2k`, where `k ≤ ⌈log_3 (M - 5)⌉ ≤ ⌈log_2 M⌉`.

One fold shortens a coordinate of side `r` to side `a` (with `a ≥ 5` and `2 ≤ r ≤ 3a - 8`)
at the cost of a new coordinate of side `6`. The long coordinate winds through `[a] × [6]`
in three stretches (rows `0..1` eastwards, `2..3` westwards, `4..5` eastwards, in
0-indexed coordinates). Every point `(x, y)` gets a position `phi0 a r x y < r` on the old
coordinate and a bank sign `sigma0 a x y : Bool`.

Repeating this fold independently on each of the two coordinates along the schedule
`r_0 = max M 6`, `r_{j+1} = max 6 ((r_j + 10) / 3)` until `r_k = 6` produces a labelling on
`[6]^(2 + 2k)` whose boundary conditions follow coordinate by coordinate from the wall
properties of `phi0` and `sigma0`.

For the back-map, a StrongSperner solution on `[6]^(2 + 2k)` covers both bank signs at every
fold level, so each fold's square property (`phi0_close_of_mixed`) keeps the unfolded points
pairwise within `ℓ∞`-distance `1`. After unfolding both coordinates and cutting at `M - 1`
(undoing the initial padding when `M < 6`), the `2 + 2k` image points form a covering list
in `[M]^2`, from which `pickOpposite` extracts two points with opposite labels in both
coordinates.

This file proves the mathematical correctness on plain labellings. Circuits and
polynomial-time bounds are in `TfnpLean.Results.SnakeEmbeddingPolyTime`.

## Main definitions

* `StrongSperner.Snake.tau0`, `phi0`, `sigma0`: 0-indexed fold map and bank sign on
  `{0, …, a - 1} × {0, …, 5}`.
* `StrongSperner.Snake.nextSide`, `side`, `foldSteps`, `scheduleList`: the side-length
  schedule shrinking `max M 6` to `6`.
* `StrongSperner.Snake.unfoldStep`, `unfoldList`: iterating a sequence of folds on one
  coordinate while collecting the bank signs.
* `StrongSperner.Snake.psi`, `snakeLabelling`: the coordinate map `[6]^(2 + 2k) → [M]^2`
  and the folded labelling on `[6]^(2 + 2k)`.
* `StrongSperner.Snake.pickOpposite`, `backSnake`: extracting a 2-point StrongSperner
  solution on `[M]^2` from a solution on `[6]^(2 + 2k)`.

## Main statements

* `StrongSperner.Snake.phi0_close_of_mixed`: on any mixed `2 × 2` square, `phi0` takes
  values within distance `1`.
* `StrongSperner.Snake.side_foldSteps_eq_six`, `foldSteps_le_clog`: the schedule terminates
  at `6` in at most `Nat.clog 2 M` steps.
* `StrongSperner.Snake.boundaryLow_snakeLabelling`, `boundaryHigh_snakeLabelling`: the
  folded labelling satisfies both StrongSperner boundary conditions.
* `StrongSperner.Snake.isSolution_backSnake`: every solution of `snakeLabelling` maps back
  to a solution of the original 2-dimensional StrongSperner instance.

## Implementation notes

All coordinates are 0-indexed to match frozen `TfnpLean.StrongSperner`: the working note's
`x ∈ {1, …, a}` is `x < a`, `y ∈ {1, …, 6}` is `y < 6`, and `s ∈ {1, …, r}` is `s < r`.
Because the two coordinates are folded independently, the correctness proof works directly
on the 1-dimensional fold chain (`unfoldList`) rather than introducing a separate
unequal-side box problem.

## References

* [A. Deligkas, J. Fearnley, A. Hollender, T. Melissourgos, *Pure-Circuit: Tight
  Inapproximability for PPAD*, J. ACM 71(5), 2024, Definition 2 and Remark 3][DFHM24]
* [X. Chen, X. Deng, S.-H. Teng, *Settling the complexity of computing two-player Nash
  equilibria*, J. ACM 56(3), 2009, Section 7][CDT09]
* [A. Deligkas, J. Fearnley, A. Hollender, T. Melissourgos, *Constant inapproximability
  for PPA*, STOC 2022, Section 4.2][DFHM22a]
-/

@[expose] public section

namespace TfnpLean.StrongSperner.Snake

/-! ### One fold step (0-indexed) -/

/-- Uncut position along the folded coordinate (0-indexed): rows `0, 1` move east, rows
`2, 3` move west with a waiting column at `a - 3` and `a - 2`, rows `4, 5` move east with a
waiting column at `1` and `2`. -/
def tau0 (a x y : ℕ) : ℕ :=
  if y ≤ 1 then x
  else if y ≤ 3 then 2 * a - 5 - min x (a - 3)
  else 2 * a - 8 + max x 2

/-- Fold map `φ₀(a, r, x, y)` mapping `{0, …, a - 1} × {0, …, 5}` into `{0, …, r - 1}`,
with decreed wall values `0` at `x = 0` and `r - 1` at `x = a - 1`. -/
def phi0 (a r x y : ℕ) : ℕ :=
  if x = 0 then 0
  else if x = a - 1 then r - 1
  else min (r - 1) (tau0 a x y)

/-- Bank sign `σ₀(a, x, y)` for the new coordinate of side `6` (`true` = `+1`, `false` = `-1`):
row `0` is all `+1`, row `5` is all `-1`, rows `1, 2` switch at `x ≥ a - 2`, and rows `3, 4`
switch at `x ≥ 2`. -/
def sigma0 (a x y : ℕ) : Bool :=
  if y = 0 then true
  else if y ≤ 2 then decide (a - 2 ≤ x)
  else if y ≤ 4 then decide (2 ≤ x)
  else false

theorem phi0_zero (a r y : ℕ) : phi0 a r 0 y = 0 := by
  simp [phi0]

theorem phi0_high {a r y : ℕ} (ha : 5 ≤ a) : phi0 a r (a - 1) y = r - 1 := by
  have hne : a - 1 ≠ 0 := by omega
  simp [phi0, hne]

theorem phi0_lt {a r x y : ℕ} (hr : 2 ≤ r) : phi0 a r x y < r := by
  unfold phi0
  split_ifs <;> omega

theorem phi0_le_sub_one (a r x y : ℕ) : phi0 a r x y ≤ r - 1 := by
  unfold phi0
  split_ifs <;> omega

theorem sigma0_zero (a x : ℕ) : sigma0 a x 0 = true := by
  simp [sigma0]

theorem sigma0_five (a x : ℕ) : sigma0 a x 5 = false := by
  simp [sigma0]

/-! ### Square property -/

/-- On a `2 × 2` square `{u, u + 1} × {v, v + 1}` inside `{0, …, a - 1} × {0, …, 5}`,
if `sigma0 a` takes both signs then `(u, v)` satisfies one of the five river-crossing
conditions. -/
theorem mixed_square_bounds {a u v x₁ y₁ x₂ y₂ : ℕ} (ha : 5 ≤ a) (hu : u + 1 < a) (hv : v + 1 < 6)
    (hx₁ : x₁ = u ∨ x₁ = u + 1) (hy₁ : y₁ = v ∨ y₁ = v + 1)
    (hx₂ : x₂ = u ∨ x₂ = u + 1) (hy₂ : y₂ = v ∨ y₂ = v + 1)
    (ht : sigma0 a x₁ y₁ = true) (hf : sigma0 a x₂ y₂ = false) :
    (v = 0 ∧ u ≤ a - 3) ∨
    (v = 1 ∧ u = a - 3) ∨
    (v = 2 ∧ 1 ≤ u ∧ u ≤ a - 3) ∨
    (v = 3 ∧ u = 1) ∨
    (v = 4 ∧ 1 ≤ u ∧ u ≤ a - 2) := by
  have hv5 : v < 5 := by omega
  interval_cases v
  · left
    refine ⟨rfl, ?_⟩
    rcases hy₂ with rfl | rfl
    · simp [sigma0] at hf
    · simp only [sigma0, show ¬ (1 = 0) by omega, show (1 : ℕ) ≤ 2 by omega, ↓reduceIte,
        decide_eq_false_iff_not, not_le] at hf
      omega
  · right; left
    refine ⟨rfl, ?_⟩
    have ht' : a - 2 ≤ x₁ := by
      rcases hy₁ with rfl | rfl <;>
        simpa [sigma0] using ht
    have hf' : x₂ + 2 < a := by
      rcases hy₂ with rfl | rfl <;>
        simpa [sigma0] using hf
    omega
  · right; right; left
    refine ⟨rfl, ?_, ?_⟩
    · rcases hy₁ with rfl | rfl
      · simp only [sigma0, show ¬ (2 = 0) by omega, show (2 : ℕ) ≤ 2 by omega, ↓reduceIte,
          decide_eq_true_eq] at ht
        omega
      · simp only [sigma0, show ¬ (3 = 0) by omega, show ¬ ((3 : ℕ) ≤ 2) by omega,
          show (3 : ℕ) ≤ 4 by omega, ↓reduceIte, decide_eq_true_eq] at ht
        omega
    · rcases hy₂ with rfl | rfl
      · simp only [sigma0, show ¬ (2 = 0) by omega, show (2 : ℕ) ≤ 2 by omega, ↓reduceIte,
          decide_eq_false_iff_not, not_le] at hf
        omega
      · simp only [sigma0, show ¬ (3 = 0) by omega, show ¬ ((3 : ℕ) ≤ 2) by omega,
          show (3 : ℕ) ≤ 4 by omega, ↓reduceIte, decide_eq_false_iff_not, not_le] at hf
        omega
  · right; right; right; left
    refine ⟨rfl, ?_⟩
    have ht' : 2 ≤ x₁ := by
      rcases hy₁ with rfl | rfl <;>
        simpa [sigma0] using ht
    have hf' : x₂ < 2 := by
      rcases hy₂ with rfl | rfl <;>
        simpa [sigma0] using hf
    omega
  · right; right; right; right
    refine ⟨rfl, ?_, by omega⟩
    rcases hy₁ with rfl | rfl
    · simp only [sigma0, show ¬ (4 = 0) by omega, show ¬ ((4 : ℕ) ≤ 2) by omega,
        show (4 : ℕ) ≤ 4 by omega, ↓reduceIte, decide_eq_true_eq] at ht
      omega
    · simp [sigma0] at ht

/-- On any of the five mixed-square regions, `phi0 a r x y = min (r - 1) (tau0 a x y)`:
the left wall `x = 0` occurs only for `v = 0` (where `tau0 = 0`), and the right wall
`x = a - 1` occurs only for `v = 4` (where `tau0 = 3a - 9 ≥ r - 1`). -/
theorem phi0_eq_min_tau0_on_mixed {a r u v x y : ℕ} (ha : 5 ≤ a) (hr : 2 ≤ r)
    (hra : r ≤ 3 * a - 8)
    (hm : (v = 0 ∧ u ≤ a - 3) ∨
          (v = 1 ∧ u = a - 3) ∨
          (v = 2 ∧ 1 ≤ u ∧ u ≤ a - 3) ∨
          (v = 3 ∧ u = 1) ∨
          (v = 4 ∧ 1 ≤ u ∧ u ≤ a - 2))
    (hx : x = u ∨ x = u + 1) (hy : y = v ∨ y = v + 1) :
    phi0 a r x y = min (r - 1) (tau0 a x y) := by
  unfold phi0
  split_ifs with hx0 hxa
  · rcases hm with ⟨rfl, hu⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hu1, hu2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hu1, hu2⟩
    · have htau : tau0 a x y = 0 := by
        unfold tau0
        rcases hy with rfl | rfl <;> simp [hx0]
      rw [htau, Nat.min_zero]
    · omega
    · omega
    · omega
    · omega
  · rcases hm with ⟨rfl, hu⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hu1, hu2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hu1, hu2⟩
    · omega
    · omega
    · omega
    · omega
    · have htau : r - 1 ≤ tau0 a x y := by
        unfold tau0
        have hy1 : ¬ (y ≤ 1) := by omega
        have hy3 : ¬ (y ≤ 3) := by omega
        simp only [hy1, hy3, ↓reduceIte]
        have : max x 2 = a - 1 := by omega
        omega
      exact (Nat.min_eq_left htau).symm
  · rfl

/-- On any of the five mixed-square regions, `tau0 a` takes values in `{s, s + 1}` for some
`s : ℕ`. -/
theorem tau0_range_on_mixed {a u v : ℕ} (ha : 5 ≤ a)
    (hm : (v = 0 ∧ u ≤ a - 3) ∨
          (v = 1 ∧ u = a - 3) ∨
          (v = 2 ∧ 1 ≤ u ∧ u ≤ a - 3) ∨
          (v = 3 ∧ u = 1) ∨
          (v = 4 ∧ 1 ≤ u ∧ u ≤ a - 2)) :
    ∃ s : ℕ, ∀ x y, (x = u ∨ x = u + 1) → (y = v ∨ y = v + 1) →
      s ≤ tau0 a x y ∧ tau0 a x y ≤ s + 1 := by
  rcases hm with ⟨rfl, hu⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hu1, hu2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hu1, hu2⟩
  · refine ⟨u, fun x y hx hy => ?_⟩
    have hy1 : y ≤ 1 := by omega
    simp only [tau0, hy1, ↓reduceIte]
    omega
  · refine ⟨a - 3, fun x y hx hy => ?_⟩
    rcases hy with rfl | rfl
    · simp only [tau0, show (1 : ℕ) ≤ 1 by omega, ↓reduceIte]; omega
    · simp only [tau0, show ¬ ((2 : ℕ) ≤ 1) by omega, show (2 : ℕ) ≤ 3 by omega, ↓reduceIte]
      have hmin : min x (a - 3) = a - 3 := by omega
      rw [hmin]; omega
  · refine ⟨2 * a - 6 - u, fun x y hx hy => ?_⟩
    have hy1 : ¬ (y ≤ 1) := by omega
    have hy3 : y ≤ 3 := by omega
    simp only [tau0, hy1, hy3, ↓reduceIte]
    rcases hx with hx0 | hx1
    · have hmin : min x (a - 3) = u := by omega
      rw [hmin]; omega
    · by_cases hlt : u + 1 ≤ a - 3
      · have hmin : min x (a - 3) = u + 1 := by omega
        rw [hmin]; omega
      · have hmin : min x (a - 3) = a - 3 := by omega
        rw [hmin]; omega
  · refine ⟨2 * a - 7, fun x y hx hy => ?_⟩
    rcases hy with rfl | rfl
    · simp only [tau0, show ¬ ((3 : ℕ) ≤ 1) by omega, show (3 : ℕ) ≤ 3 by omega, ↓reduceIte]
      have hmin : min x (a - 3) = x := by omega
      rw [hmin]; omega
    · simp only [tau0, show ¬ ((4 : ℕ) ≤ 1) by omega, show ¬ ((4 : ℕ) ≤ 3) by omega, ↓reduceIte]
      have hmax : max x 2 = 2 := by omega
      rw [hmax]; omega
  · refine ⟨2 * a - 8 + max u 2, fun x y hx hy => ?_⟩
    have hy1 : ¬ (y ≤ 1) := by omega
    have hy3 : ¬ (y ≤ 3) := by omega
    simp only [tau0, hy1, hy3, ↓reduceIte]
    by_cases hu2' : u ≤ 1
    · have h1 : max u 2 = 2 := by omega
      have h2 : max x 2 = 2 := by omega
      rw [h1, h2]; omega
    · have h1 : max u 2 = u := by omega
      have h2 : max x 2 = x := by omega
      rw [h1, h2]; omega

/-- On any of the five mixed-square regions, there is an integer `s` such that every corner
of `{u, u + 1} × {v, v + 1}` maps under `phi0 a r` into
`[min (r - 1) s, min (r - 1) (s + 1)]`. -/
theorem phi0_range_on_mixed {a r u v : ℕ} (ha : 5 ≤ a) (hr : 2 ≤ r) (hra : r ≤ 3 * a - 8)
    (hm : (v = 0 ∧ u ≤ a - 3) ∨
          (v = 1 ∧ u = a - 3) ∨
          (v = 2 ∧ 1 ≤ u ∧ u ≤ a - 3) ∨
          (v = 3 ∧ u = 1) ∨
          (v = 4 ∧ 1 ≤ u ∧ u ≤ a - 2)) :
    ∃ s : ℕ, ∀ x y, (x = u ∨ x = u + 1) → (y = v ∨ y = v + 1) →
      min (r - 1) s ≤ phi0 a r x y ∧ phi0 a r x y ≤ min (r - 1) (s + 1) := by
  obtain ⟨s, hs⟩ := tau0_range_on_mixed ha hm
  refine ⟨s, fun x y hx hy => ?_⟩
  rw [phi0_eq_min_tau0_on_mixed ha hr hra hm hx hy]
  obtain ⟨hlo, hhi⟩ := hs x y hx hy
  exact ⟨min_le_min_left (r - 1) hlo, min_le_min_left (r - 1) hhi⟩

/-- **Square property**: if `sigma0 a` takes both signs on `{u, u + 1} × {v, v + 1}`, then
any two points of that square map under `phi0 a r` to values differing by at most `1`. -/
theorem phi0_close_of_mixed {a r u v x₁ y₁ x₂ y₂ x y x' y' : ℕ}
    (ha : 5 ≤ a) (hr : 2 ≤ r) (hra : r ≤ 3 * a - 8)
    (hu : u + 1 < a) (hv : v + 1 < 6)
    (hx₁ : x₁ = u ∨ x₁ = u + 1) (hy₁ : y₁ = v ∨ y₁ = v + 1)
    (hx₂ : x₂ = u ∨ x₂ = u + 1) (hy₂ : y₂ = v ∨ y₂ = v + 1)
    (ht : sigma0 a x₁ y₁ = true) (hf : sigma0 a x₂ y₂ = false)
    (hx : x = u ∨ x = u + 1) (hy : y = v ∨ y = v + 1)
    (hx' : x' = u ∨ x' = u + 1) (hy' : y' = v ∨ y' = v + 1) :
    phi0 a r x y ≤ phi0 a r x' y' + 1 := by
  have hm := mixed_square_bounds ha hu hv hx₁ hy₁ hx₂ hy₂ ht hf
  obtain ⟨s, hs⟩ := phi0_range_on_mixed ha hr hra hm
  have h1 := hs x y hx hy
  have h2 := hs x' y' hx' hy'
  omega

/-! ### Side-length schedule -/

/-- One schedule step: shrink a side length `r` to `max 6 ⌈(r + 8) / 3⌉ = max 6 ((r + 10) / 3)`. -/
def nextSide (r : ℕ) : ℕ := max 6 ((r + 10) / 3)

/-- The `j`-th side length starting from `r₀`. -/
def side (r₀ j : ℕ) : ℕ := nextSide^[j] r₀

theorem side_zero (r₀ : ℕ) : side r₀ 0 = r₀ := rfl

theorem side_succ (r₀ j : ℕ) : side r₀ (j + 1) = nextSide (side r₀ j) :=
  Function.iterate_succ_apply' nextSide j r₀

theorem six_le_nextSide (r : ℕ) : 6 ≤ nextSide r := le_max_left _ _

theorem nextSide_le_self {r : ℕ} (hr : 6 ≤ r) : nextSide r ≤ r := by
  unfold nextSide
  omega

theorem nextSide_eq_six_of_le {r : ℕ} (hr : r ≤ 10) : nextSide r = 6 := by
  unfold nextSide
  omega

theorem le_three_mul_nextSide_sub_eight (r : ℕ) : r ≤ 3 * nextSide r - 8 := by
  unfold nextSide
  omega

theorem six_le_side {r₀ : ℕ} (h0 : 6 ≤ r₀) (j : ℕ) : 6 ≤ side r₀ j := by
  cases j with
  | zero => exact h0
  | succ j => rw [side_succ]; exact six_le_nextSide _

theorem side_le_start {r₀ : ℕ} (h0 : 6 ≤ r₀) (j : ℕ) : side r₀ j ≤ r₀ := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [side_succ]
    exact (nextSide_le_self (six_le_side h0 j)).trans ih

theorem side_le_three_mul_succ {r₀ : ℕ} (j : ℕ) :
    side r₀ j ≤ 3 * side r₀ (j + 1) - 8 := by
  rw [side_succ]
  exact le_three_mul_nextSide_sub_eight (side r₀ j)

theorem side_sub_five_le {r₀ : ℕ} (h0 : 6 ≤ r₀) (j : ℕ) :
    side r₀ j - 5 ≤ max 1 ((r₀ - 5) / 3 ^ j) := by
  induction j with
  | zero =>
    simp only [side_zero, pow_zero, Nat.div_one]
    exact le_max_right _ _
  | succ j ih =>
    rw [side_succ]
    have hstep : nextSide (side r₀ j) - 5 = max 1 ((side r₀ j - 5) / 3) := by
      have hj := six_le_side h0 j
      unfold nextSide
      omega
    rw [hstep]
    have hdiv : (side r₀ j - 5) / 3 ≤ max 1 ((r₀ - 5) / 3 ^ j) / 3 :=
      Nat.div_le_div_right ih
    have hmaxdiv : max 1 ((r₀ - 5) / 3 ^ j) / 3 ≤ max 1 ((r₀ - 5) / 3 ^ (j + 1)) := by
      rcases le_total 1 ((r₀ - 5) / 3 ^ j) with h | h
      · rw [max_eq_right h, Nat.div_div_eq_div_mul, ← pow_succ]
        exact le_max_right _ _
      · rw [max_eq_left h]
        omega
    exact max_le (le_max_left _ _) (hdiv.trans hmaxdiv)

/-- After `Nat.clog 2 M` steps, `side (max M 6)` has reached `6`. -/
theorem side_clog_eq_six (M : ℕ) : side (max M 6) (Nat.clog 2 M) = 6 := by
  have h0 : 6 ≤ max M 6 := le_max_right _ _
  have hge := six_le_side h0 (Nat.clog 2 M)
  have hsub := side_sub_five_le h0 (Nat.clog 2 M)
  have hdiv : (max M 6 - 5) / 3 ^ Nat.clog 2 M ≤ 1 := by
    by_cases hM : M ≤ 6
    · have : max M 6 = 6 := max_eq_right hM
      rw [this]
      exact Nat.div_le_self 1 _
    · have hlt : max M 6 - 5 < 3 ^ Nat.clog 2 M := by
        have h2 : M ≤ 2 ^ Nat.clog 2 M := Nat.le_pow_clog (by decide : 1 < 2) M
        have h23 : 2 ^ Nat.clog 2 M ≤ 3 ^ Nat.clog 2 M :=
          Nat.pow_le_pow_left (by decide : 2 ≤ 3) _
        omega
      rw [Nat.div_eq_of_lt hlt]
      exact Nat.zero_le 1
  omega

/-- State step computing the exact number of folds until `r = 6`. -/
def foldStepsStep (s : ℕ × ℕ) : ℕ × ℕ :=
  if s.1 ≤ 6 then s else (nextSide s.1, s.2 + 1)

/-- Number of folds needed to shrink `max M 6` to `6`. Defined as an iteration of
`Nat.clog 2 M` steps so that the polynomial-time certificate uses `iterate` directly. -/
def foldSteps (M : ℕ) : ℕ :=
  (foldStepsStep^[Nat.clog 2 M] (max M 6, 0)).2

private theorem foldStepsStep_inv {r₀ : ℕ} (h0 : 6 ≤ r₀) (i : ℕ) :
    let s := foldStepsStep^[i] (r₀, 0)
    s.1 = side r₀ s.2 ∧ s.2 ≤ i ∧ (s.1 = 6 ∨ s.2 = i) := by
  induction i with
  | zero =>
    simp [side_zero]
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    set s := foldStepsStep^[i] (r₀, 0)
    obtain ⟨h1, h2, h3⟩ := ih
    dsimp only [foldStepsStep]
    split_ifs with hle
    · have hs6 : s.1 = 6 := le_antisymm hle (h1 ▸ six_le_side h0 s.2)
      exact ⟨h1, by omega, Or.inl hs6⟩
    · have hsi : s.2 = i := by
        rcases h3 with h6 | hi
        · omega
        · exact hi
      refine ⟨?_, by omega, Or.inr (by omega)⟩
      dsimp only
      rw [side_succ, ← h1]

theorem foldSteps_le_clog (M : ℕ) : foldSteps M ≤ Nat.clog 2 M :=
  (foldStepsStep_inv (le_max_right M 6) (Nat.clog 2 M)).2.1

theorem side_foldSteps_eq_six (M : ℕ) : side (max M 6) (foldSteps M) = 6 := by
  have hinv := foldStepsStep_inv (le_max_right M 6) (Nat.clog 2 M)
  unfold foldSteps
  rcases hinv.2.2 with h6 | hfull
  · rw [← hinv.1, h6]
  · rw [hfull]
    exact side_clog_eq_six M

theorem foldSteps_eq_zero_of_le_six {M : ℕ} (hM : M ≤ 6) : foldSteps M = 0 := by
  have hmax : max M 6 = 6 := max_eq_right hM
  have hfix : ∀ i, foldStepsStep^[i] (6, 0) = (6, 0) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [foldStepsStep]
  unfold foldSteps
  rw [hmax, hfix]

/-- State step building the reverse schedule `[(r_k, r_{k-1}), …, (r_1, r_0)]`. -/
def scheduleStep (s : ℕ × List (ℕ × ℕ)) : ℕ × List (ℕ × ℕ) :=
  (nextSide s.1, (nextSide s.1, s.1) :: s.2)

/-- The `k`-step schedule from `r₀` in fold-unfolding order:
`[(side r₀ k, side r₀ (k - 1)), …, (side r₀ 1, side r₀ 0)]`. -/
def scheduleListFrom (r₀ k : ℕ) : List (ℕ × ℕ) :=
  (scheduleStep^[k] (r₀, [])).2

/-- The schedule of side-length pairs for side `M`, from the outermost fold `(6, r_{k-1})`
down to the innermost `(r_1, max M 6)`. -/
def scheduleList (M : ℕ) : List (ℕ × ℕ) :=
  scheduleListFrom (max M 6) (foldSteps M)

theorem scheduleStep_fst (r₀ k : ℕ) :
    (scheduleStep^[k] (r₀, [])).1 = side r₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', side_succ, ← ih]
    rfl

theorem scheduleListFrom_zero (r₀ : ℕ) : scheduleListFrom r₀ 0 = [] := rfl

theorem scheduleListFrom_succ (r₀ k : ℕ) :
    scheduleListFrom r₀ (k + 1) = (side r₀ (k + 1), side r₀ k) :: scheduleListFrom r₀ k := by
  unfold scheduleListFrom
  rw [Function.iterate_succ_apply']
  dsimp only [scheduleStep]
  rw [scheduleStep_fst, side_succ]

theorem scheduleListFrom_length (r₀ k : ℕ) : (scheduleListFrom r₀ k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [scheduleListFrom_succ, List.length_cons, ih]

theorem scheduleList_length (M : ℕ) : (scheduleList M).length = foldSteps M :=
  scheduleListFrom_length (max M 6) (foldSteps M)

theorem scheduleListFrom_mem_le {r₀ k : ℕ} (h0 : 6 ≤ r₀) {p : ℕ × ℕ}
    (hp : p ∈ scheduleListFrom r₀ k) : p.1 ≤ r₀ ∧ p.2 ≤ r₀ := by
  induction k with
  | zero => simp [scheduleListFrom_zero] at hp
  | succ k ih =>
    rw [scheduleListFrom_succ, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨side_le_start h0 (k + 1), side_le_start h0 k⟩
    · exact ih hp

/-! ### 1-dimensional fold chain -/

/-- One step of unfolding a coordinate while collecting bank signs (prepended in reverse
traversal order so the final list is in forward index order `0, …, k - 1`). -/
def unfoldStep (state : ℕ × List Bool) (entry : (ℕ × ℕ) × ℕ) : ℕ × List Bool :=
  (phi0 entry.1.1 entry.1.2 state.1 entry.2, sigma0 entry.1.1 state.1 entry.2 :: state.2)

/-- Unfold one coordinate along a schedule `sched` and auxiliary coordinates `ysRev`
(ordered outermost fold first), returning `(unfoldedValue, bankSigns)`. -/
def unfoldList (sched : List (ℕ × ℕ)) (u : ℕ) (ysRev : List ℕ) : ℕ × List Bool :=
  (sched.zip ysRev).foldl unfoldStep (u, [])

theorem foldl_unfoldStep_acc (l : List ((ℕ × ℕ) × ℕ)) (u : ℕ) (acc : List Bool) :
    l.foldl unfoldStep (u, acc) =
      ((l.foldl unfoldStep (u, [])).1, (l.foldl unfoldStep (u, [])).2 ++ acc) := by
  induction l generalizing u acc with
  | nil => simp
  | cons e rest ih =>
    simp only [List.foldl_cons, unfoldStep]
    rw [ih (phi0 e.1.1 e.1.2 u e.2) (sigma0 e.1.1 u e.2 :: acc),
        ih (phi0 e.1.1 e.1.2 u e.2) [sigma0 e.1.1 u e.2]]
    simp [List.append_assoc]

theorem unfoldList_nil (u : ℕ) (ysRev : List ℕ) : unfoldList [] u ysRev = (u, []) := rfl

theorem unfoldList_cons (a r u y : ℕ) (sched : List (ℕ × ℕ)) (ysRev : List ℕ) :
    unfoldList ((a, r) :: sched) u (y :: ysRev) =
      ((unfoldList sched (phi0 a r u y) ysRev).1,
       (unfoldList sched (phi0 a r u y) ysRev).2 ++ [sigma0 a u y]) := by
  unfold unfoldList
  simp only [List.zip_cons_cons, List.foldl_cons, unfoldStep]
  exact foldl_unfoldStep_acc _ _ _

theorem unfoldList_length (sched : List (ℕ × ℕ)) (u : ℕ) (ysRev : List ℕ)
    (hlen : sched.length = ysRev.length) :
    (unfoldList sched u ysRev).2.length = sched.length := by
  induction sched generalizing u ysRev with
  | nil => simp [unfoldList_nil]
  | cons p sched ih =>
    rcases ysRev with _ | ⟨y, ysRev⟩
    · simp at hlen
    · rw [unfoldList_cons, List.length_append, List.length_singleton, List.length_cons]
      have := ih (phi0 p.1 p.2 u y) ysRev (by simpa using hlen)
      omega

theorem unfoldList_val_lt {r₀ k u : ℕ} {ysRev : List ℕ}
    (h0 : 6 ≤ r₀) (hu : u < side r₀ k) (hlen : ysRev.length = k) :
    (unfoldList (scheduleListFrom r₀ k) u ysRev).1 < r₀ := by
  induction k generalizing u ysRev with
  | zero =>
    rw [scheduleListFrom_zero, unfoldList_nil]
    simpa [side_zero] using hu
  | succ k ih =>
    rcases ysRev with _ | ⟨y, ysRev⟩
    · simp at hlen
    · rw [scheduleListFrom_succ, unfoldList_cons]
      have hr : 2 ≤ side r₀ k := by have := six_le_side h0 k; omega
      exact ih (phi0_lt hr) (by simpa using hlen)

theorem unfoldList_val_zero {r₀ k : ℕ} {ysRev : List ℕ}
    (hlen : ysRev.length = k) :
    (unfoldList (scheduleListFrom r₀ k) 0 ysRev).1 = 0 := by
  induction k generalizing ysRev with
  | zero => rw [scheduleListFrom_zero, unfoldList_nil]
  | succ k ih =>
    rcases ysRev with _ | ⟨y, ysRev⟩
    · simp at hlen
    · rw [scheduleListFrom_succ, unfoldList_cons, phi0_zero]
      exact ih (by simpa using hlen)

theorem unfoldList_val_high {r₀ k : ℕ} {ysRev : List ℕ}
    (h0 : 6 ≤ r₀) (hlen : ysRev.length = k) :
    (unfoldList (scheduleListFrom r₀ k) (side r₀ k - 1) ysRev).1 = r₀ - 1 := by
  induction k generalizing ysRev with
  | zero => rw [scheduleListFrom_zero, unfoldList_nil, side_zero]
  | succ k ih =>
    rcases ysRev with _ | ⟨y, ysRev⟩
    · simp at hlen
    · rw [scheduleListFrom_succ, unfoldList_cons]
      have ha : 5 ≤ side r₀ (k + 1) := by have := six_le_side h0 (k + 1); omega
      rw [phi0_high ha]
      exact ih (by simpa using hlen)

private theorem getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem unfoldList_bank_zero {r₀ k u j : ℕ} {ys : List ℕ}
    (hlen : ys.length = k) (hj : j < k) (hzero : ys[j]'(hlen ▸ hj) = 0) :
    (unfoldList (scheduleListFrom r₀ k) u ys.reverse).2.getD j false = true := by
  induction k generalizing u ys with
  | zero => omega
  | succ k ih =>
    have hne : ys ≠ [] := by intro h; simp [h] at hlen
    have hsplit : ys = ys.dropLast ++ [ys.getLast hne] := (List.dropLast_append_getLast hne).symm
    have hlen' : ys.dropLast.length = k := by simp [List.length_dropLast, hlen]
    have hrev : ys.reverse = ys.getLast hne :: ys.dropLast.reverse := by
      conv_lhs => rw [hsplit]
      simp
    rw [scheduleListFrom_succ, hrev, unfoldList_cons]
    have hslen : (unfoldList (scheduleListFrom r₀ k)
        (phi0 (side r₀ (k + 1)) (side r₀ k) u (ys.getLast hne)) ys.dropLast.reverse).2.length = k :=
      (unfoldList_length _ _ _ (by rw [scheduleListFrom_length, List.length_reverse, hlen'])).trans
        (scheduleListFrom_length _ _)
    by_cases hjk : j < k
    · rw [getD_eq_getElem _ _ _ (by rw [List.length_append, hslen]; omega),
          List.getElem_append_left (by omega)]
      have hget : ys.dropLast[j]'(hlen' ▸ hjk) = 0 := by
        rw [List.getElem_dropLast]
        exact hzero
      have hres := ih (u := phi0 (side r₀ (k + 1)) (side r₀ k) u (ys.getLast hne)) hlen' hjk hget
      rwa [getD_eq_getElem _ _ _ (by omega)] at hres
    · have hj_eq : j = k := by omega
      subst hj_eq
      rw [getD_eq_getElem _ _ _ (by rw [List.length_append, hslen]; omega),
          List.getElem_append_right (by omega)]
      simp only [hslen, Nat.sub_self, List.getElem_singleton]
      have hlast : ys.getLast hne = 0 := by
        rw [List.getLast_eq_getElem]
        simpa [hlen] using hzero
      rw [hlast, sigma0_zero]

theorem unfoldList_bank_five {r₀ k u j : ℕ} {ys : List ℕ}
    (hlen : ys.length = k) (hj : j < k) (hfive : ys[j]'(hlen ▸ hj) = 5) :
    (unfoldList (scheduleListFrom r₀ k) u ys.reverse).2.getD j true = false := by
  induction k generalizing u ys with
  | zero => omega
  | succ k ih =>
    have hne : ys ≠ [] := by intro h; simp [h] at hlen
    have hsplit : ys = ys.dropLast ++ [ys.getLast hne] := (List.dropLast_append_getLast hne).symm
    have hlen' : ys.dropLast.length = k := by simp [List.length_dropLast, hlen]
    have hrev : ys.reverse = ys.getLast hne :: ys.dropLast.reverse := by
      conv_lhs => rw [hsplit]
      simp
    rw [scheduleListFrom_succ, hrev, unfoldList_cons]
    have hslen : (unfoldList (scheduleListFrom r₀ k)
        (phi0 (side r₀ (k + 1)) (side r₀ k) u (ys.getLast hne)) ys.dropLast.reverse).2.length = k :=
      (unfoldList_length _ _ _ (by rw [scheduleListFrom_length, List.length_reverse, hlen'])).trans
        (scheduleListFrom_length _ _)
    by_cases hjk : j < k
    · rw [getD_eq_getElem _ _ _ (by rw [List.length_append, hslen]; omega),
          List.getElem_append_left (by omega)]
      have hget : ys.dropLast[j]'(hlen' ▸ hjk) = 5 := by
        rw [List.getElem_dropLast]
        exact hfive
      have hres := ih (u := phi0 (side r₀ (k + 1)) (side r₀ k) u (ys.getLast hne)) hlen' hjk hget
      rwa [getD_eq_getElem _ _ _ (by omega)] at hres
    · have hj_eq : j = k := by omega
      subst hj_eq
      rw [getD_eq_getElem _ _ _ (by rw [List.length_append, hslen]; omega),
          List.getElem_append_right (by omega)]
      simp only [hslen, Nat.sub_self, List.getElem_singleton]
      have hlast : ys.getLast hne = 5 := by
        rw [List.getLast_eq_getElem]
        simpa [hlen] using hfive
      rw [hlast, sigma0_five]

/-- A nonempty family of naturals below `B` (`2 ≤ B`) that are pairwise within distance `1`
fits inside `{m, m + 1}` for some `m` with `m + 1 < B`. -/
private theorem exists_pair_window {S : Type*} [Nonempty S] {B : ℕ} (hB : 2 ≤ B)
    (f : S → ℕ) (hlt : ∀ s, f s < B) (hclose : ∀ s₁ s₂, f s₁ ≤ f s₂ + 1) :
    ∃ m : ℕ, m + 1 < B ∧ ∀ s, f s = m ∨ f s = m + 1 := by
  classical
  have hex : ∃ n, ∃ s, f s = n := let ⟨s⟩ := ‹Nonempty S›; ⟨f s, s, rfl⟩
  let m := Nat.find hex
  obtain ⟨s₀, hs₀⟩ := Nat.find_spec hex
  have hle : ∀ s, m ≤ f s := fun s => Nat.find_min' hex ⟨s, rfl⟩
  have hup : ∀ s, f s ≤ m + 1 := fun s => by dsimp only [m]; rw [← hs₀]; exact hclose s s₀
  by_cases hm : m + 1 < B
  · exact ⟨m, hm, fun s => by have := hle s; have := hup s; omega⟩
  · have hm_eq : m = B - 1 := by have := hlt s₀; omega
    refine ⟨B - 2, by omega, fun s => ?_⟩
    have := hle s
    have := hlt s
    omega

/-- **Closeness across the entire 1D fold chain**: if a family of points has pairwise-close
coordinates and covers both bank signs at every fold level `j < k`, then the unfolded
coordinates are pairwise within distance `1`. -/
theorem unfoldList_val_close {S : Type*} {r₀ k : ℕ} (h0 : 6 ≤ r₀)
    (u : S → ℕ) (ys : S → List ℕ)
    (hu_lt : ∀ s, u s < side r₀ k)
    (hu_close : ∀ s₁ s₂, u s₁ ≤ u s₂ + 1)
    (hys_len : ∀ s, (ys s).length = k)
    (hys_lt : ∀ s (j : ℕ) (hj : j < k), (ys s)[j]'(hys_len s ▸ hj) < 6)
    (hys_close : ∀ s₁ s₂ (j : ℕ) (hj : j < k),
      (ys s₁)[j]'(hys_len s₁ ▸ hj) ≤ (ys s₂)[j]'(hys_len s₂ ▸ hj) + 1)
    (hcover : ∀ j < k, ∀ b : Bool,
      ∃ s, (unfoldList (scheduleListFrom r₀ k) (u s) (ys s).reverse).2.getD j false = b) :
    ∀ s₁ s₂,
      (unfoldList (scheduleListFrom r₀ k) (u s₁) (ys s₁).reverse).1 ≤
      (unfoldList (scheduleListFrom r₀ k) (u s₂) (ys s₂).reverse).1 + 1 := by
  induction k generalizing u ys with
  | zero =>
    intro s₁ s₂
    rw [scheduleListFrom_zero, unfoldList_nil, unfoldList_nil]
    exact hu_close s₁ s₂
  | succ k ih =>
    have hne : ∀ s, ys s ≠ [] := fun s h => by have := hys_len s; simp [h] at this
    let ylast : S → ℕ := fun s => (ys s).getLast (hne s)
    let ys' : S → List ℕ := fun s => (ys s).dropLast
    let a := side r₀ (k + 1)
    let r := side r₀ k
    let u' : S → ℕ := fun s => phi0 a r (u s) (ylast s)
    have hys'_len : ∀ s, (ys' s).length = k := fun s => by
      simp [ys', List.length_dropLast, hys_len s]
    have hrev : ∀ s, (ys s).reverse = ylast s :: (ys' s).reverse := fun s => by
      have hsplit : ys s = ys' s ++ [ylast s] := (List.dropLast_append_getLast (hne s)).symm
      conv_lhs => rw [hsplit]
      simp
    have hstep_eq : ∀ s,
        unfoldList (scheduleListFrom r₀ (k + 1)) (u s) (ys s).reverse =
          ((unfoldList (scheduleListFrom r₀ k) (u' s) (ys' s).reverse).1,
           (unfoldList (scheduleListFrom r₀ k) (u' s) (ys' s).reverse).2 ++
             [sigma0 a (u s) (ylast s)]) := fun s => by
      rw [scheduleListFrom_succ, hrev s, unfoldList_cons]
    have hslen : ∀ s, (unfoldList (scheduleListFrom r₀ k) (u' s) (ys' s).reverse).2.length = k :=
      fun s =>
        (unfoldList_length _ _ _
          (by rw [scheduleListFrom_length, List.length_reverse, hys'_len s])).trans
          (scheduleListFrom_length _ _)
    obtain ⟨st, hst⟩ := hcover k (Nat.lt_succ_self k) true
    obtain ⟨sf, hsf⟩ := hcover k (Nat.lt_succ_self k) false
    have : Nonempty S := ⟨st⟩
    have ha6 : 6 ≤ a := six_le_side h0 (k + 1)
    have hr6 : 6 ≤ r := six_le_side h0 k
    have hra : r ≤ 3 * a - 8 := side_le_three_mul_succ k
    have hylast_eq : ∀ s, ylast s = (ys s)[k]'(by rw [hys_len s]; omega) := fun s => by
      simp [ylast, List.getLast_eq_getElem, hys_len s]
    have hst' : sigma0 a (u st) (ylast st) = true := by
      have hlen_st := hslen st
      rw [hstep_eq st] at hst
      rw [getD_eq_getElem _ _ _ (by rw [List.length_append, hlen_st]; simp),
          List.getElem_append_right (by omega)] at hst
      simpa [hlen_st] using hst
    have hsf' : sigma0 a (u sf) (ylast sf) = false := by
      have hlen_sf := hslen sf
      rw [hstep_eq sf] at hsf
      rw [getD_eq_getElem _ _ _ (by rw [List.length_append, hlen_sf]; simp),
          List.getElem_append_right (by omega)] at hsf
      simpa [hlen_sf] using hsf
    obtain ⟨um, hum, hu_win⟩ := exists_pair_window (by omega : 2 ≤ a) u hu_lt hu_close
    obtain ⟨vm, hvm, hv_win⟩ := exists_pair_window (by omega : 2 ≤ 6) ylast
      (fun s => hylast_eq s ▸ hys_lt s k (Nat.lt_succ_self k))
      (fun s₁ s₂ => by
        rw [hylast_eq s₁, hylast_eq s₂]
        exact hys_close s₁ s₂ k (Nat.lt_succ_self k))
    have hu'_close : ∀ s₁ s₂, u' s₁ ≤ u' s₂ + 1 := fun s₁ s₂ =>
      phi0_close_of_mixed (by omega) (by omega) hra hum hvm
        (hu_win st) (hv_win st) (hu_win sf) (hv_win sf) hst' hsf'
        (hu_win s₁) (hv_win s₁) (hu_win s₂) (hv_win s₂)
    have hcover' : ∀ j < k, ∀ b : Bool,
        ∃ s, (unfoldList (scheduleListFrom r₀ k) (u' s) (ys' s).reverse).2.getD j false = b := by
      intro j hj b
      obtain ⟨s, hs⟩ := hcover j (Nat.lt_succ_of_lt hj) b
      have hlen_s := hslen s
      refine ⟨s, ?_⟩
      rw [hstep_eq s] at hs
      rw [getD_eq_getElem _ _ _ (by rw [List.length_append, hlen_s]; omega),
          List.getElem_append_left (by omega)] at hs
      rwa [getD_eq_getElem _ _ _ (by omega)]
    have hih := ih u' ys'
      (fun s => phi0_lt (by omega : 2 ≤ r))
      hu'_close
      hys'_len
      (fun s j hj => by
        have := hys_lt s j (Nat.lt_succ_of_lt hj)
        simpa [ys', List.getElem_dropLast] using this)
      (fun s₁ s₂ j hj => by
        have := hys_close s₁ s₂ j (Nat.lt_succ_of_lt hj)
        simpa [ys', List.getElem_dropLast] using this)
      hcover'
    intro s₁ s₂
    rw [hstep_eq s₁, hstep_eq s₂]
    exact hih s₁ s₂

/-! ### Full embedding from `[M]^2` to `[6]^(2 + 2 * foldSteps M)` -/

/-- Target dimension `N' = 2 + 2 * foldSteps M`. -/
def targetDim (M : ℕ) : ℕ := 2 + 2 * foldSteps M

/-- Auxiliary coordinates `y_0, …, y_{k-1}` for the first coordinate of `p`. -/
def firstAux (M : ℕ) (p : Point (targetDim M) 6) : List ℕ :=
  List.ofFn fun j : Fin (foldSteps M) => (p ⟨2 + j.val, by dsimp [targetDim]; omega⟩).val

/-- Auxiliary coordinates `y'_0, …, y'_{k-1}` for the second coordinate of `p`. -/
def secondAux (M : ℕ) (p : Point (targetDim M) 6) : List ℕ :=
  List.ofFn fun j : Fin (foldSteps M) =>
    (p ⟨2 + foldSteps M + j.val, by dsimp [targetDim]; omega⟩).val

/-- Coordinate map `Ψ : [6]^(2 + 2k) → [M]^2`: unfold both coordinates through the schedule
and cut at `M - 1` (undoing padding when `M < 6`). -/
def psi (M : ℕ) (hM : 2 ≤ M) (p : Point (targetDim M) 6) : Point 2 M :=
  let u0 := (unfoldList (scheduleList M) (p ⟨0, by dsimp [targetDim]; omega⟩).val
    (firstAux M p).reverse).1
  let v0 := (unfoldList (scheduleList M) (p ⟨1, by dsimp [targetDim]; omega⟩).val
    (secondAux M p).reverse).1
  fun i =>
    if i.val = 0 then ⟨min u0 (M - 1), by omega⟩
    else ⟨min v0 (M - 1), by omega⟩

/-- The folded labelling on `[6]^(2 + 2k)`: coordinates `0, 1` carry `lam (psi p)`,
coordinates `2 .. 2 + k - 1` carry the bank signs of the first coordinate's folds, and
coordinates `2 + k .. 2 + 2k - 1` carry the bank signs of the second coordinate's folds. -/
def snakeLabelling (M : ℕ) (hM : 2 ≤ M) (lam : Labelling 2 M) :
    Labelling (targetDim M) 6 := fun p i =>
  let r1 := unfoldList (scheduleList M) (p ⟨0, by dsimp [targetDim]; omega⟩).val
    (firstAux M p).reverse
  let r2 := unfoldList (scheduleList M) (p ⟨1, by dsimp [targetDim]; omega⟩).val
    (secondAux M p).reverse
  if i.val = 0 then lam (psi M hM p) 0
  else if i.val = 1 then lam (psi M hM p) 1
  else if i.val < 2 + foldSteps M then r1.2.getD (i.val - 2) false
  else r2.2.getD (i.val - (2 + foldSteps M)) false

theorem boundaryLow_snakeLabelling {M : ℕ} (hM : 2 ≤ M) {lam : Labelling 2 M}
    (hlow : BoundaryLow lam) :
    BoundaryLow (snakeLabelling M hM lam) := by
  intro p i hi
  unfold snakeLabelling
  split_ifs with h0 h1 hk
  · apply hlow (psi M hM p) 0
    have hp0 : (p ⟨0, by dsimp [targetDim]; omega⟩).val = 0 := by
      have : i = ⟨0, by dsimp [targetDim]; omega⟩ := Fin.ext h0
      rwa [← this]
    simp only [psi, Fin.val_zero, ↓reduceIte, hp0]
    have hval : (unfoldList (scheduleList M) 0 (firstAux M p).reverse).1 = 0 :=
      unfoldList_val_zero (by simp [firstAux])
    rw [hval]
    exact Nat.min_eq_left (Nat.zero_le _)
  · apply hlow (psi M hM p) 1
    have hp1 : (p ⟨1, by dsimp [targetDim]; omega⟩).val = 0 := by
      have : i = ⟨1, by dsimp [targetDim]; omega⟩ := Fin.ext h1
      rwa [← this]
    simp only [psi, Fin.val_one, show ¬ ((1 : ℕ) = 0) by omega, ↓reduceIte, hp1]
    have hval : (unfoldList (scheduleList M) 0 (secondAux M p).reverse).1 = 0 :=
      unfoldList_val_zero (by simp [secondAux])
    rw [hval]
    exact Nat.min_eq_left (Nat.zero_le _)
  · have hj : i.val - 2 < foldSteps M := by omega
    have hget : (firstAux M p)[i.val - 2]'(by
        simp only [firstAux, List.length_ofFn]; exact hj) = 0 := by
      simp only [firstAux, List.getElem_ofFn]
      have : (⟨2 + (i.val - 2), by dsimp [targetDim]; omega⟩ : Fin (targetDim M)) = i :=
        Fin.ext (by dsimp; omega)
      rwa [this]
    exact unfoldList_bank_zero (by simp [firstAux]) hj hget
  · have hj : i.val - (2 + foldSteps M) < foldSteps M := by
      have := i.isLt; dsimp [targetDim] at this; omega
    have hget : (secondAux M p)[i.val - (2 + foldSteps M)]'(by
        simp only [secondAux, List.length_ofFn]; exact hj) = 0 := by
      simp only [secondAux, List.getElem_ofFn]
      have : (⟨2 + foldSteps M + (i.val - (2 + foldSteps M)),
          by dsimp [targetDim]; omega⟩ : Fin (targetDim M)) = i :=
        Fin.ext (by dsimp; omega)
      rwa [this]
    exact unfoldList_bank_zero (by simp [secondAux]) hj hget

theorem boundaryHigh_snakeLabelling {M : ℕ} (hM : 2 ≤ M) {lam : Labelling 2 M}
    (hhigh : BoundaryHigh lam) :
    BoundaryHigh (snakeLabelling M hM lam) := by
  intro p i hi
  unfold snakeLabelling
  have h5 : (p i).val = 5 := hi
  split_ifs with h0 h1 hk
  · apply hhigh (psi M hM p) 0
    have hp0 : (p ⟨0, by dsimp [targetDim]; omega⟩).val = 5 := by
      have : i = ⟨0, by dsimp [targetDim]; omega⟩ := Fin.ext h0
      rwa [← this]
    simp only [psi, Fin.val_zero, ↓reduceIte, hp0]
    have hside : side (max M 6) (foldSteps M) - 1 = 5 := by
      rw [side_foldSteps_eq_six M]
    have hval : (unfoldList (scheduleList M) 5 (firstAux M p).reverse).1 = max M 6 - 1 := by
      rw [← hside]
      exact unfoldList_val_high (le_max_right M 6) (by simp [firstAux])
    rw [hval]
    omega
  · apply hhigh (psi M hM p) 1
    have hp1 : (p ⟨1, by dsimp [targetDim]; omega⟩).val = 5 := by
      have : i = ⟨1, by dsimp [targetDim]; omega⟩ := Fin.ext h1
      rwa [← this]
    simp only [psi, Fin.val_one, show ¬ ((1 : ℕ) = 0) by omega, ↓reduceIte, hp1]
    have hside : side (max M 6) (foldSteps M) - 1 = 5 := by
      rw [side_foldSteps_eq_six M]
    have hval : (unfoldList (scheduleList M) 5 (secondAux M p).reverse).1 = max M 6 - 1 := by
      rw [← hside]
      exact unfoldList_val_high (le_max_right M 6) (by simp [secondAux])
    rw [hval]
    omega
  · have hj : i.val - 2 < foldSteps M := by omega
    have hget : (firstAux M p)[i.val - 2]'(by
        simp only [firstAux, List.length_ofFn]; exact hj) = 5 := by
      simp only [firstAux, List.getElem_ofFn]
      have : (⟨2 + (i.val - 2), by dsimp [targetDim]; omega⟩ : Fin (targetDim M)) = i :=
        Fin.ext (by dsimp; omega)
      rwa [this]
    have hres := unfoldList_bank_five (r₀ := max M 6)
      (u := (p ⟨0, by dsimp [targetDim]; omega⟩).val) (by simp [firstAux]) hj hget
    have hslen : (unfoldList (scheduleListFrom (max M 6) (foldSteps M))
        (p ⟨0, by dsimp [targetDim]; omega⟩).val (firstAux M p).reverse).2.length =
        foldSteps M :=
      (unfoldList_length _ _ _ (by simp [scheduleListFrom_length, firstAux])).trans
        (scheduleListFrom_length _ _)
    dsimp only [scheduleList]
    rw [getD_eq_getElem _ _ _ (by omega)] at hres ⊢
    exact hres
  · have hj : i.val - (2 + foldSteps M) < foldSteps M := by
      have := i.isLt; dsimp [targetDim] at this; omega
    have hget : (secondAux M p)[i.val - (2 + foldSteps M)]'(by
        simp only [secondAux, List.length_ofFn]; exact hj) = 5 := by
      simp only [secondAux, List.getElem_ofFn]
      have : (⟨2 + foldSteps M + (i.val - (2 + foldSteps M)),
          by dsimp [targetDim]; omega⟩ : Fin (targetDim M)) = i :=
        Fin.ext (by dsimp; omega)
      rwa [this]
    have hres := unfoldList_bank_five (r₀ := max M 6)
      (u := (p ⟨1, by dsimp [targetDim]; omega⟩).val) (by simp [secondAux]) hj hget
    have hslen : (unfoldList (scheduleListFrom (max M 6) (foldSteps M))
        (p ⟨1, by dsimp [targetDim]; omega⟩).val (secondAux M p).reverse).2.length =
        foldSteps M :=
      (unfoldList_length _ _ _ (by simp [scheduleListFrom_length, secondAux])).trans
        (scheduleListFrom_length _ _)
    dsimp only [scheduleList]
    rw [getD_eq_getElem _ _ _ (by omega)] at hres ⊢
    exact hres

/-! ### Thinning in two dimensions and the back-map -/

/-- Given a list of `(point, (sign₀, sign₁))` pairs covering both signs in both coordinates,
select two points whose labels differ in both coordinates (two single-pass `find?` scans). -/
def pickOpposite {α : Type*} (fallback : α) (l : List (α × (Bool × Bool))) : α × α :=
  let e0 := l.headD (fallback, (false, false))
  let e1 := (l.find? (fun e => e.2.1 != e0.2.1)).getD e0
  let e2 := (l.find? (fun e => e.2.2 != e0.2.2)).getD e0
  if e1.2.2 != e0.2.2 then (e0.1, e1.1)
  else if e2.2.1 == e0.2.1 then (e1.1, e2.1)
  else (e0.1, e2.1)

theorem pickOpposite_map {α β : Type*} (f : α → β) (fallback : α)
    (l : List (α × (Bool × Bool))) :
    pickOpposite (f fallback) (l.map fun e => (f e.1, e.2)) =
      (f (pickOpposite fallback l).1, f (pickOpposite fallback l).2) := by
  dsimp only [pickOpposite]
  have hhead : (l.map fun e => (f e.1, e.2)).headD (f fallback, (false, false)) =
      (f (l.headD (fallback, (false, false))).1, (l.headD (fallback, (false, false))).2) := by
    cases l <;> rfl
  rw [hhead]
  set e0 := l.headD (fallback, (false, false))
  have hfind1 :
      ((l.map fun e => (f e.1, e.2)).find? (fun e => e.2.1 != e0.2.1)).getD (f e0.1, e0.2) =
      (f ((l.find? (fun e => e.2.1 != e0.2.1)).getD e0).1,
        ((l.find? (fun e => e.2.1 != e0.2.1)).getD e0).2) := by
    rw [List.find?_map]
    change (Option.map (fun e => (f e.1, e.2))
      (l.find? (fun e => e.2.1 != e0.2.1))).getD (f e0.1, e0.2) = _
    cases l.find? (fun e => e.2.1 != e0.2.1) <;> rfl
  have hfind2 :
      ((l.map fun e => (f e.1, e.2)).find? (fun e => e.2.2 != e0.2.2)).getD (f e0.1, e0.2) =
      (f ((l.find? (fun e => e.2.2 != e0.2.2)).getD e0).1,
        ((l.find? (fun e => e.2.2 != e0.2.2)).getD e0).2) := by
    rw [List.find?_map]
    change (Option.map (fun e => (f e.1, e.2))
      (l.find? (fun e => e.2.2 != e0.2.2))).getD (f e0.1, e0.2) = _
    cases l.find? (fun e => e.2.2 != e0.2.2) <;> rfl
  rw [hfind1, hfind2]
  split_ifs <;> rfl

/-- If `l` is nonempty and covers both signs in both coordinates, `pickOpposite` returns two
elements from `l` whose labels differ in both coordinates. -/
theorem pickOpposite_spec {α : Type*} (fallback : α) (l : List (α × (Bool × Bool)))
    (hne : l ≠ [])
    (hc0 : ∀ b : Bool, ∃ e ∈ l, e.2.1 = b)
    (hc1 : ∀ b : Bool, ∃ e ∈ l, e.2.2 = b) :
    ∃ a b : α × (Bool × Bool), a ∈ l ∧ b ∈ l ∧
      pickOpposite fallback l = (a.1, b.1) ∧
      a.2.1 ≠ b.2.1 ∧ a.2.2 ≠ b.2.2 := by
  dsimp only [pickOpposite]
  set e0 := l.headD (fallback, (false, false))
  have he0_mem : e0 ∈ l := by
    cases l with
    | nil => exact absurd rfl hne
    | cons x xs => exact List.mem_cons_self
  obtain ⟨w1, hw1_mem, hw1_eq⟩ := hc0 (!e0.2.1)
  have hfind1_some : (l.find? (fun e => e.2.1 != e0.2.1)).isSome = true := by
    rw [List.find?_isSome]
    exact ⟨w1, hw1_mem, by rw [hw1_eq]; cases e0.2.1 <;> rfl⟩
  obtain ⟨e1, he1_eq⟩ := Option.isSome_iff_exists.1 hfind1_some
  have he1_mem : e1 ∈ l := List.mem_of_find?_eq_some he1_eq
  have he1_pred : (e1.2.1 != e0.2.1) = true :=
    List.find?_some (p := fun e : α × (Bool × Bool) => e.2.1 != e0.2.1) he1_eq
  obtain ⟨w2, hw2_mem, hw2_eq⟩ := hc1 (!e0.2.2)
  have hfind2_some : (l.find? (fun e => e.2.2 != e0.2.2)).isSome = true := by
    rw [List.find?_isSome]
    exact ⟨w2, hw2_mem, by rw [hw2_eq]; cases e0.2.2 <;> rfl⟩
  obtain ⟨e2, he2_eq⟩ := Option.isSome_iff_exists.1 hfind2_some
  have he2_mem : e2 ∈ l := List.mem_of_find?_eq_some he2_eq
  have he2_pred : (e2.2.2 != e0.2.2) = true :=
    List.find?_some (p := fun e : α × (Bool × Bool) => e.2.2 != e0.2.2) he2_eq
  rw [he1_eq, he2_eq]
  simp only [Option.getD_some]
  split_ifs with h12 h21
  · refine ⟨e0, e1, he0_mem, he1_mem, rfl, ?_, ?_⟩
    · revert he1_pred; cases e0.2.1 <;> cases e1.2.1 <;> decide
    · revert h12; cases e0.2.2 <;> cases e1.2.2 <;> decide
  · refine ⟨e1, e2, he1_mem, he2_mem, rfl, ?_, ?_⟩
    · revert he1_pred h21; cases e0.2.1 <;> cases e1.2.1 <;> cases e2.2.1 <;> decide
    · revert h12 he2_pred; cases e0.2.2 <;> cases e1.2.2 <;> cases e2.2.2 <;> decide
  · refine ⟨e0, e2, he0_mem, he2_mem, rfl, ?_, ?_⟩
    · revert h21; cases e0.2.1 <;> cases e2.2.1 <;> decide
    · revert he2_pred; cases e0.2.2 <;> cases e2.2.2 <;> decide

/-- The back-map on candidates: map all `N'` points through `psi`, read their labels under
`lam`, and extract two opposite-labelled points with `pickOpposite`. -/
def backSnake (M : ℕ) (hM : 2 ≤ M) (lam : Labelling 2 M)
    (xs : Candidate (targetDim M) 6) : Candidate 2 M :=
  let zeroPt : Point 2 M := fun _ => ⟨0, by omega⟩
  let entries : List (Point 2 M × (Bool × Bool)) :=
    List.ofFn fun s : Fin (targetDim M) =>
      let q := psi M hM (xs s)
      (q, (lam q 0, lam q 1))
  let pair := pickOpposite zeroPt entries
  fun j => if j.val = 0 then pair.1 else pair.2

/-- **Main correctness theorem**: every StrongSperner solution of `snakeLabelling M hM lam`
is mapped by `backSnake` to a StrongSperner solution of `lam`. -/
theorem isSolution_backSnake {M : ℕ} (hM : 2 ≤ M) {lam : Labelling 2 M}
    {xs : Candidate (targetDim M) 6}
    (hclose : Close xs) (hcover : Cover (snakeLabelling M hM lam) xs) :
    Close (backSnake M hM lam xs) ∧ Cover lam (backSnake M hM lam xs) := by
  let k := foldSteps M
  have hside : side (max M 6) k = 6 := side_foldSteps_eq_six M
  -- Closeness of the unfolded first coordinates
  have hu_close : ∀ s₁ s₂ : Fin (targetDim M),
      (unfoldList (scheduleList M) (xs s₁ ⟨0, by dsimp [targetDim]; omega⟩).val
        (firstAux M (xs s₁)).reverse).1 ≤
      (unfoldList (scheduleList M) (xs s₂ ⟨0, by dsimp [targetDim]; omega⟩).val
        (firstAux M (xs s₂)).reverse).1 + 1 :=
    unfoldList_val_close (le_max_right M 6)
      (fun s => (xs s ⟨0, by dsimp [targetDim]; omega⟩).val)
      (fun s => firstAux M (xs s))
      (fun s => by rw [hside]; exact (xs s _).isLt)
      (fun s₁ s₂ => hclose s₁ s₂ ⟨0, by dsimp [targetDim]; omega⟩)
      (fun s => by simp [firstAux])
      (fun s j hj => by simp only [firstAux, List.getElem_ofFn]; exact (xs s _).isLt)
      (fun s₁ s₂ j hj => by
        simp only [firstAux, List.getElem_ofFn]
        exact hclose s₁ s₂ ⟨2 + j, by dsimp [targetDim]; omega⟩)
      (fun j hj b => by
        obtain ⟨s, hs⟩ := hcover ⟨2 + j, by dsimp [targetDim]; omega⟩ b
        refine ⟨s, ?_⟩
        dsimp only [snakeLabelling] at hs
        have hne0 : 2 + j ≠ 0 := by omega
        have hne1 : 2 + j ≠ 1 := by omega
        have hlt : 2 + j < 2 + foldSteps M := by omega
        simp only [hne0, hne1, hlt, ↓reduceIte] at hs
        simpa [scheduleList, Nat.add_sub_cancel_left] using hs)
  -- Closeness of the unfolded second coordinates
  have hv_close : ∀ s₁ s₂ : Fin (targetDim M),
      (unfoldList (scheduleList M) (xs s₁ ⟨1, by dsimp [targetDim]; omega⟩).val
        (secondAux M (xs s₁)).reverse).1 ≤
      (unfoldList (scheduleList M) (xs s₂ ⟨1, by dsimp [targetDim]; omega⟩).val
        (secondAux M (xs s₂)).reverse).1 + 1 :=
    unfoldList_val_close (le_max_right M 6)
      (fun s => (xs s ⟨1, by dsimp [targetDim]; omega⟩).val)
      (fun s => secondAux M (xs s))
      (fun s => by rw [hside]; exact (xs s _).isLt)
      (fun s₁ s₂ => hclose s₁ s₂ ⟨1, by dsimp [targetDim]; omega⟩)
      (fun s => by simp [secondAux])
      (fun s j hj => by simp only [secondAux, List.getElem_ofFn]; exact (xs s _).isLt)
      (fun s₁ s₂ j hj => by
        simp only [secondAux, List.getElem_ofFn]
        exact hclose s₁ s₂ ⟨2 + foldSteps M + j, by dsimp [targetDim]; omega⟩)
      (fun j hj b => by
        obtain ⟨s, hs⟩ := hcover ⟨2 + foldSteps M + j, by dsimp [targetDim]; omega⟩ b
        refine ⟨s, ?_⟩
        dsimp only [snakeLabelling] at hs
        have hne0 : 2 + foldSteps M + j ≠ 0 := by omega
        have hne1 : 2 + foldSteps M + j ≠ 1 := by omega
        have hnlt : ¬ (2 + foldSteps M + j < 2 + foldSteps M) := by omega
        simp only [hne0, hne1, hnlt, ↓reduceIte] at hs
        simpa [scheduleList, Nat.add_sub_cancel_left] using hs)
  -- Closeness of `psi` images
  have hpsi_close : ∀ (s₁ s₂ : Fin (targetDim M)) (i : Fin 2),
      (psi M hM (xs s₁) i).val ≤ (psi M hM (xs s₂) i).val + 1 := by
    intro s₁ s₂ i
    rcases i with ⟨i, hi⟩
    interval_cases i
    · simp only [psi, ↓reduceIte]
      have := hu_close s₁ s₂
      omega
    · simp only [psi, show ¬ ((1 : ℕ) = 0) by omega, ↓reduceIte]
      have := hv_close s₁ s₂
      omega
  -- Apply `pickOpposite_spec` to the list of `(psi (xs s), label)` entries
  let zeroPt : Point 2 M := fun _ => ⟨0, by omega⟩
  let entries : List (Point 2 M × (Bool × Bool)) :=
    List.ofFn fun s : Fin (targetDim M) =>
      let q := psi M hM (xs s)
      (q, (lam q 0, lam q 1))
  have hne : entries ≠ [] := by
    intro h
    have hlen : entries.length = targetDim M := List.length_ofFn
    rw [h] at hlen
    dsimp [targetDim] at hlen
    omega
  have hc0 : ∀ b : Bool, ∃ e ∈ entries, e.2.1 = b := by
    intro b
    obtain ⟨s, hs⟩ := hcover ⟨0, by dsimp [targetDim]; omega⟩ b
    refine ⟨(psi M hM (xs s), (lam (psi M hM (xs s)) 0, lam (psi M hM (xs s)) 1)), ?_, ?_⟩
    · exact List.mem_ofFn.2 ⟨s, rfl⟩
    · simpa [snakeLabelling] using hs
  have hc1 : ∀ b : Bool, ∃ e ∈ entries, e.2.2 = b := by
    intro b
    obtain ⟨s, hs⟩ := hcover ⟨1, by dsimp [targetDim]; omega⟩ b
    refine ⟨(psi M hM (xs s), (lam (psi M hM (xs s)) 0, lam (psi M hM (xs s)) 1)), ?_, ?_⟩
    · exact List.mem_ofFn.2 ⟨s, rfl⟩
    · simpa [snakeLabelling] using hs
  obtain ⟨ea, eb, hea_mem, heb_mem, hpick, hne0, hne1⟩ :=
    pickOpposite_spec zeroPt entries hne hc0 hc1
  obtain ⟨sa, hsa⟩ := List.mem_ofFn.1 hea_mem
  obtain ⟨sb, hsb⟩ := List.mem_ofFn.1 heb_mem
  have hback0 : backSnake M hM lam xs 0 = ea.1 := by
    simp [backSnake, entries, zeroPt, hpick]
  have hback1 : backSnake M hM lam xs 1 = eb.1 := by
    simp [backSnake, entries, zeroPt, hpick]
  have hea1 : ea.1 = psi M hM (xs sa) := by rw [← hsa]
  have heb1 : eb.1 = psi M hM (xs sb) := by rw [← hsb]
  have hea2 : ea.2 = (lam ea.1 0, lam ea.1 1) := by rw [← hsa]
  have heb2 : eb.2 = (lam eb.1 0, lam eb.1 1) := by rw [← hsb]
  constructor
  · intro j k i
    rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
    interval_cases j <;> interval_cases k
    · exact Nat.le_succ _
    · change (backSnake M hM lam xs 0 i).val ≤ (backSnake M hM lam xs 1 i).val + 1
      rw [hback0, hback1, hea1, heb1]; exact hpsi_close sa sb i
    · change (backSnake M hM lam xs 1 i).val ≤ (backSnake M hM lam xs 0 i).val + 1
      rw [hback0, hback1, hea1, heb1]; exact hpsi_close sb sa i
    · exact Nat.le_succ _
  · intro i l
    rcases i with ⟨i, hi⟩
    interval_cases i
    · have hne0' : lam ea.1 0 ≠ lam eb.1 0 := by simpa [hea2, heb2] using hne0
      by_cases h : lam ea.1 0 = l
      · exact ⟨0, by change lam (backSnake M hM lam xs 0) 0 = l; rw [hback0]; exact h⟩
      · refine ⟨1, ?_⟩
        change lam (backSnake M hM lam xs 1) 0 = l
        rw [hback1]
        cases h1 : lam ea.1 0 <;> cases h2 : lam eb.1 0 <;> cases l <;> simp_all
    · have hne1' : lam ea.1 1 ≠ lam eb.1 1 := by simpa [hea2, heb2] using hne1
      by_cases h : lam ea.1 1 = l
      · exact ⟨0, by change lam (backSnake M hM lam xs 0) 1 = l; rw [hback0]; exact h⟩
      · refine ⟨1, ?_⟩
        change lam (backSnake M hM lam xs 1) 1 = l
        rw [hback1]
        cases h1 : lam ea.1 1 <;> cases h2 : lam eb.1 1 <;> cases l <;> simp_all

end TfnpLean.StrongSperner.Snake
