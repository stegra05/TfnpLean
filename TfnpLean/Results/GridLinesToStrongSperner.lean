/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.GridLines
public import TfnpLean.StrongSperner
public import TfnpLean.Results.GridLinesDegree
public import TfnpLean.Results.ThreeLaneLabelling

/-!
# From lines on a grid to StrongSperner in two dimensions: correctness

The reduction from lines on a grid (`TfnpLean.GridLines`) to StrongSperner with `N = 2`
(`TfnpLean.StrongSperner`) paints the graph of a `GridLines` instance on `{0, …, 2^m - 1}²`
onto the grid `{0, …, 4 · 2^m + 1}²` using the three-lane labelling
(`TfnpLean.Results.ThreeLaneLabelling`).

This file proves the correctness of the painting and of the back-map on plain maps `S, P`
satisfying the origin condition of `GridLines.Instance`. Circuits for the labelling and
polynomial-time bounds are in `TfnpLean.Results.GridLinesToStrongSpernerPolyTime`.

## Main definitions

* `GridLines.stepDir`: the unit direction from `u` to `v`, if they are a unit step apart.
* `GridLines.outDirG`, `GridLines.inDirG`: the outgoing and incoming edge directions of a
  `GridLines` graph on `{0, …, 2^m - 1}²`.
* `GridLines.threeLaneLabelling`: the StrongSperner labelling on `[4 · 2^m + 2]²`.
* `GridLines.backStrongSperner`: the back-map from a pair of points in `[4 · 2^m + 2]²` to
  a point of the `2^m × 2^m` grid.

## Main statements

* `GridLines.isGridGraph_of_start`: every `GridLines` graph satisfies the four properties
  `ThreeLane.IsGridGraph (2 ^ m)`.
* `GridLines.boundaryLow_threeLaneLabelling`, `GridLines.boundaryHigh_threeLaneLabelling`:
  the three-lane labelling satisfies both boundary conditions of StrongSperner.
* `GridLines.isSolution_backStrongSperner`: every StrongSperner solution of the three-lane
  labelling is mapped back to a solution (a leaf other than the origin) of `GridLines`.

## Implementation notes

A StrongSperner solution for `N = 2` is a pair `(xs 0, xs 1)` of points within
`ℓ∞`-distance `1` whose labels are opposite in both coordinates. By
`ThreeLane.exists_leaf_of_opposite`, one of the two points is `φ(u) = (4u₁ + 3, 4u₂ + 3)`
for a leaf `u ≠ (0, 0)`, and the other differs from it by at most `1` in each coordinate
(and is distinct from it, so cannot also have both coordinates congruent to `3` modulo `4`).
Thus `backStrongSperner` identifies `φ(u)` purely by checking `x % 4 = 3 ∧ y % 4 = 3` and
divides by `4`, without evaluating any circuit.

## References

* [A. Deligkas, J. Fearnley, A. Hollender, T. Melissourgos, *Pure-Circuit: Tight
  Inapproximability for PPAD*, J. ACM 71(5), 2024, Definition 2 and Remark 3][DFHM24]
* [X. Chen, X. Deng, *On the complexity of 2D discrete fixed point problem*, ECCC
  TR06-037, 2006, Section 5][CD06]
-/

@[expose] public section

namespace TfnpLean.GridLines

open ThreeLane

variable {m : ℕ}

/-! ### From `GridLines` edges to `ThreeLane.IsGridGraph` -/

/-- The unit direction from `u` to `v`, or `none` if `v - u` is not a unit step. -/
def stepDir (u v : ℕ × ℕ) : Option Dir :=
  if v.1 = u.1 + 1 ∧ v.2 = u.2 then some .east
  else if u.1 = v.1 + 1 ∧ v.2 = u.2 then some .west
  else if v.1 = u.1 ∧ v.2 = u.2 + 1 then some .north
  else if v.1 = u.1 ∧ u.2 = v.2 + 1 then some .south
  else none

theorem stepDir_isSome_iff {u v : Point m} :
    (stepDir (u.1, u.2) (v.1, v.2)).isSome = true ↔ IsStep u v := by
  unfold stepDir IsStep directions
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  split_ifs <;> simp <;> omega

theorem stepDir_eq_some_iff {u v : ℕ × ℕ} {d : Dir} :
    stepDir u v = some d ↔
      (d = .east ∧ v.1 = u.1 + 1 ∧ v.2 = u.2) ∨
      (d = .west ∧ u.1 = v.1 + 1 ∧ v.2 = u.2) ∨
      (d = .north ∧ v.1 = u.1 ∧ v.2 = u.2 + 1) ∨
      (d = .south ∧ v.1 = u.1 ∧ u.2 = v.2 + 1) := by
  unfold stepDir
  cases d <;> split_ifs <;> simp <;> omega

/-- The direction of the outgoing edge of `u` in the `GridLines` graph of `S, P`, or `none`. -/
def outDirG (S P : Point m → Point m) (u : ℕ × ℕ) : Option Dir :=
  if hu : u.1 < 2 ^ m ∧ u.2 < 2 ^ m then
    let u' : Point m := (⟨u.1, hu.1⟩, ⟨u.2, hu.2⟩)
    let v := S u'
    if Edge S P u' v then stepDir (u'.1, u'.2) (v.1, v.2) else none
  else
    none

/-- The travel direction of the incoming edge at `u` in the `GridLines` graph of `S, P`, or
`none`. -/
def inDirG (S P : Point m → Point m) (u : ℕ × ℕ) : Option Dir :=
  if hu : u.1 < 2 ^ m ∧ u.2 < 2 ^ m then
    let u' : Point m := (⟨u.1, hu.1⟩, ⟨u.2, hu.2⟩)
    let w := P u'
    if Edge S P w u' then stepDir (w.1, w.2) (u'.1, u'.2) else none
  else
    none

theorem outDirG_isSome_iff (S P : Point m → Point m) (u : Point m) :
    (outDirG S P (u.1, u.2)).isSome = true ↔ Edge S P u (S u) := by
  have hu : u.1.val < 2 ^ m ∧ u.2.val < 2 ^ m := ⟨u.1.isLt, u.2.isLt⟩
  simp only [outDirG, hu, and_self, ↓reduceDIte]
  split_ifs with hE
  · exact ⟨fun _ => hE, fun _ => stepDir_isSome_iff.2 hE.2.1⟩
  · simp [hE]

theorem inDirG_isSome_iff (S P : Point m → Point m) (u : Point m) :
    (inDirG S P (u.1, u.2)).isSome = true ↔ Edge S P (P u) u := by
  have hu : u.1.val < 2 ^ m ∧ u.2.val < 2 ^ m := ⟨u.1.isLt, u.2.isLt⟩
  simp only [inDirG, hu, and_self, ↓reduceDIte]
  split_ifs with hE
  · exact ⟨fun _ => hE, fun _ => stepDir_isSome_iff.2 hE.2.1⟩
  · simp [hE]

/-- Every `GridLines` graph satisfying the origin condition is a `ThreeLane.IsGridGraph` on
`{0, …, 2^m - 1}²`. -/
theorem isGridGraph_of_start {S P : Point m → Point m}
    (hstart : P origin = origin ∧
      (((S origin).1 : ℕ) = 1 ∧ ((S origin).2 : ℕ) = 0) ∧
      P (S origin) = origin) :
    IsGridGraph (2 ^ m) (inDirG S P) (outDirG S P) where
  out_bounds u d h := by
    dsimp only [outDirG] at h
    split_ifs at h with hu hE
    have hs := stepDir_eq_some_iff.1 h
    have hv1 := (S (⟨u.1, hu.1⟩, ⟨u.2, hu.2⟩)).1.isLt
    have hv2 := (S (⟨u.1, hu.1⟩, ⟨u.2, hu.2⟩)).2.isLt
    rcases hs with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;>
      refine ⟨hu.1, hu.2, ?_, ?_, ?_, ?_⟩ <;> intro hd <;> simp at hd <;> omega
  out_in u d h := by
    dsimp only [outDirG] at h
    split_ifs at h with hu hE
    set u' : Point m := (⟨u.1, hu.1⟩, ⟨u.2, hu.2⟩)
    set v : Point m := S u'
    have hs := stepDir_eq_some_iff.1 h
    have hv_eq : d.move u = (v.1.val, v.2.val) := by
      rcases hs with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;>
        exact Prod.ext (by simp [Dir.move]; omega) (by simp [Dir.move]; omega)
    rw [hv_eq]
    have hv : v.1.val < 2 ^ m ∧ v.2.val < 2 ^ m := ⟨v.1.isLt, v.2.isLt⟩
    have hPv : P v = u' := hE.1.2
    simp only [inDirG, hv, and_self, ↓reduceDIte, hPv, hE, ↓reduceIte]
    exact h
  in_out u d h := by
    dsimp only [inDirG] at h
    split_ifs at h with hu hE
    set u' : Point m := (⟨u.1, hu.1⟩, ⟨u.2, hu.2⟩)
    set w : Point m := P u'
    have hs := stepDir_eq_some_iff.1 h
    have hw_eq : d.opp.move u = (w.1.val, w.2.val) := by
      rcases hs with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;>
        exact Prod.ext (by simp [Dir.opp, Dir.move]; omega) (by simp [Dir.opp, Dir.move]; omega)
    have hSw : S w = u' := hE.1.1
    have hw : w.1.val < 2 ^ m ∧ w.2.val < 2 ^ m := ⟨w.1.isLt, w.2.isLt⟩
    have hout : outDirG S P (d.opp.move u) = some d := by
      rw [hw_eq]
      simp only [outDirG, hw, and_self, ↓reduceDIte, hSw, hE, ↓reduceIte]
      exact h
    have hw1 := w.1.isLt
    have hw2 := w.2.isLt
    rcases hs with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;>
      refine ⟨hu.1, hu.2, ?_, ?_, ?_, ?_, hout⟩ <;> intro hd <;> simp at hd <;> omega
  no_anti u d hout hin := by
    dsimp only [outDirG] at hout
    split_ifs at hout with hu hEout
    dsimp only [inDirG] at hin
    simp only [hu, and_self, ↓reduceDIte] at hin
    split_ifs at hin with hEin
    set u' : Point m := (⟨u.1, hu.1⟩, ⟨u.2, hu.2⟩)
    have hs1 := stepDir_eq_some_iff.1 hout
    have hs2 := stepDir_eq_some_iff.1 hin
    have hSP : S u' = P u' := by
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;>
      · rcases hs1 with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;>
          simp only [Dir.opp] at hs2 <;>
          rcases hs2 with ⟨h', h3, h4⟩ | ⟨h', h3, h4⟩ | ⟨h', h3, h4⟩ | ⟨h', h3, h4⟩ <;>
          first | contradiction | omega
    have hcontra : S (S u') = u' ∧ P u' = S u' := by
      rw [hSP]
      exact ⟨hEin.1.1, rfl⟩
    exact hEout.2.2 hcontra
  origin := by
    have hm : 0 < 2 ^ m := Nat.two_pow_pos m
    have h0 : (0 : ℕ) < 2 ^ m ∧ (0 : ℕ) < 2 ^ m := ⟨hm, hm⟩
    have ho : (⟨0, hm⟩, ⟨0, hm⟩) = (origin : Point m) := rfl
    have hS1 : ((S origin).1 : ℕ) = 1 := hstart.2.1.1
    have hS2 : ((S origin).2 : ℕ) = 0 := hstart.2.1.2
    constructor
    · simp only [inDirG, h0, and_self, ↓reduceDIte, ho, hstart.1]
      split_ifs with hE
      · exfalso
        have hstep := hE.2.1
        simp [IsStep, directions, origin] at hstep
      · rfl
    · have hEdge : Edge S P origin (S origin) := by
        refine ⟨⟨rfl, hstart.2.2⟩, ?_, fun h => ?_⟩
        · simp only [IsStep, hS1, hS2, directions, Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq]
          left
          simp [origin]
        · have h1 := congrArg (fun p : Point m => p.1.val) (hstart.1.symm.trans h.2)
          rw [hS1] at h1
          simp [origin] at h1
      simp only [outDirG, h0, and_self, ↓reduceDIte, ho, hEdge, ↓reduceIte]
      simp only [stepDir, hS1, hS2]
      simp

/-! ### The three-lane labelling as a StrongSperner labelling -/

/-- The StrongSperner labelling on `[4 · 2^m + 2]²` associated with `S, P`. -/
def threeLaneLabelling (S P : Point m → Point m) :
    StrongSperner.Labelling 2 (4 * 2 ^ m + 2) := fun x i =>
  let l := label (inDirG S P) (outDirG S P) ((x 0).val, (x 1).val)
  if i = 0 then l.1 else l.2

theorem boundaryLow_threeLaneLabelling (S P : Point m → Point m) :
    StrongSperner.BoundaryLow (threeLaneLabelling S P) := by
  intro x i hi
  rcases i with ⟨i, hi'⟩
  interval_cases i
  · exact label_boundaryLow_fst hi
  · exact label_boundaryLow_snd hi

theorem boundaryHigh_threeLaneLabelling {S P : Point m → Point m}
    (hstart : P origin = origin ∧
      (((S origin).1 : ℕ) = 1 ∧ ((S origin).2 : ℕ) = 0) ∧
      P (S origin) = origin) :
    StrongSperner.BoundaryHigh (threeLaneLabelling S P) := by
  have hG := isGridGraph_of_start hstart
  intro x i hi
  rcases i with ⟨i, hi'⟩
  interval_cases i
  · exact label_boundaryHigh_fst hG hi
  · exact label_boundaryHigh_snd hG hi

/-- The StrongSperner instance on functions for `S, P` satisfying the origin condition. -/
def toStrongSpernerFunctionInstance {S P : Point m → Point m}
    (hstart : P origin = origin ∧
      (((S origin).1 : ℕ) = 1 ∧ ((S origin).2 : ℕ) = 0) ∧
      P (S origin) = origin) :
    StrongSperner.Instance 2 (4 * 2 ^ m + 2) where
  lam := threeLaneLabelling S P
  low := boundaryLow_threeLaneLabelling S P
  high := boundaryHigh_threeLaneLabelling hstart

/-! ### The back-map and its correctness -/

/-- The back-map: among the two points of a StrongSperner candidate, pick the one whose
coordinates are both congruent to `3` modulo `4` (falling back to the second point) and
divide both coordinates by `4`. -/
def backStrongSperner (m : ℕ) (xs : StrongSperner.Candidate 2 (4 * 2 ^ m + 2)) : Point m :=
  let x0 := (xs 0 0).val
  let y0 := (xs 0 1).val
  let x1 := (xs 1 0).val
  let y1 := (xs 1 1).val
  if x0 % 4 = 3 ∧ y0 % 4 = 3 then
    (Fin.ofNat (2 ^ m) (x0 / 4), Fin.ofNat (2 ^ m) (y0 / 4))
  else
    (Fin.ofNat (2 ^ m) (x1 / 4), Fin.ofNat (2 ^ m) (y1 / 4))

/-- For `N = 2`, the StrongSperner `Cover` condition means the two points carry opposite
labels in both coordinates (Observation 1). -/
theorem isOpposite_of_cover {M : ℕ} {lam : StrongSperner.Labelling 2 M}
    {xs : StrongSperner.Candidate 2 M} (hcov : StrongSperner.Cover lam xs) :
    isOpposite (lam (xs 0) 0, lam (xs 0) 1) (lam (xs 1) 0, lam (xs 1) 1) = true := by
  have hcoord : ∀ i : Fin 2, lam (xs 0) i ≠ lam (xs 1) i := by
    intro i heq
    obtain ⟨⟨j, hj'⟩, hj⟩ := hcov i (!lam (xs 0) i)
    interval_cases j
    · simp at hj
    · change lam (xs 1) i = !lam (xs 0) i at hj
      rw [← heq] at hj
      simp at hj
  have h0 := hcoord 0
  have h1 := hcoord 1
  simp [isOpposite, h0, h1]

/-- **Correctness of the back-map on maps.** Every StrongSperner solution of the three-lane
labelling maps back to a leaf of the `GridLines` graph other than the origin. -/
theorem isSolution_backStrongSperner {S P : Point m → Point m}
    (hstart : P origin = origin ∧
      (((S origin).1 : ℕ) = 1 ∧ ((S origin).2 : ℕ) = 0) ∧
      P (S origin) = origin)
    {xs : StrongSperner.Candidate 2 (4 * 2 ^ m + 2)}
    (hsol : StrongSperner.Close xs ∧ StrongSperner.Cover (threeLaneLabelling S P) xs) :
    GridLines.IsSolution S P (backStrongSperner m xs) := by
  have hG := isGridGraph_of_start hstart
  set p₁ : ℕ × ℕ := ((xs 0 0).val, (xs 0 1).val)
  set p₂ : ℕ × ℕ := ((xs 1 0).val, (xs 1 1).val)
  have hopp : isOpposite (label (inDirG S P) (outDirG S P) p₁)
      (label (inDirG S P) (outDirG S P) p₂) = true := by
    simpa [threeLaneLabelling, p₁, p₂] using isOpposite_of_cover hsol.2
  have hne : p₁ ≠ p₂ := by
    intro heq
    rw [heq] at hopp
    simp [isOpposite] at hopp
  have hx1 : (xs 0 0).val ≤ (xs 1 0).val + 1 := hsol.1 0 1 0
  have hx2 : (xs 1 0).val ≤ (xs 0 0).val + 1 := hsol.1 1 0 0
  have hy1 : (xs 0 1).val ≤ (xs 1 1).val + 1 := hsol.1 0 1 1
  have hy2 : (xs 1 1).val ≤ (xs 0 1).val + 1 := hsol.1 1 0 1
  have hp₁x : (xs 0 0).val ≤ 4 * 2 ^ m + 1 := by have := (xs 0 0).isLt; omega
  have hp₁y : (xs 0 1).val ≤ 4 * 2 ^ m + 1 := by have := (xs 0 1).isLt; omega
  have hp₂x : (xs 1 0).val ≤ 4 * 2 ^ m + 1 := by have := (xs 1 0).isLt; omega
  have hp₂y : (xs 1 1).val ≤ 4 * 2 ^ m + 1 := by have := (xs 1 1).isLt; omega
  obtain ⟨u, hu1, hu2, hu0, hleaf, hctr⟩ :=
    exists_leaf_of_opposite hG hp₁x hp₁y hp₂x hp₂y hx1 hx2 hy1 hy2 hopp
  set u' : Point m := (⟨u.1, hu1⟩, ⟨u.2, hu2⟩)
  have hback : backStrongSperner m xs = u' := by
    unfold backStrongSperner
    rcases hctr with h1 | h2
    · have hp1x : (xs 0 0).val = 4 * u.1 + 3 := congrArg Prod.fst h1
      have hp1y : (xs 0 1).val = 4 * u.2 + 3 := congrArg Prod.snd h1
      have hmod : (xs 0 0).val % 4 = 3 ∧ (xs 0 1).val % 4 = 3 := by omega
      simp only [hmod, and_self, ↓reduceIte]
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · change (xs 0 0).val / 4 % 2 ^ m = u.1
        rw [show (xs 0 0).val / 4 = u.1 by omega, Nat.mod_eq_of_lt hu1]
      · change (xs 0 1).val / 4 % 2 ^ m = u.2
        rw [show (xs 0 1).val / 4 = u.2 by omega, Nat.mod_eq_of_lt hu2]
    · have hp2x : (xs 1 0).val = 4 * u.1 + 3 := congrArg Prod.fst h2
      have hp2y : (xs 1 1).val = 4 * u.2 + 3 := congrArg Prod.snd h2
      have hnotmod : ¬ ((xs 0 0).val % 4 = 3 ∧ (xs 0 1).val % 4 = 3) := by
        intro hmod
        apply hne
        exact Prod.ext (by change (xs 0 0).val = (xs 1 0).val; omega)
          (by change (xs 0 1).val = (xs 1 1).val; omega)
      simp only [hnotmod, ↓reduceIte]
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · change (xs 1 0).val / 4 % 2 ^ m = u.1
        rw [show (xs 1 0).val / 4 = u.1 by omega, Nat.mod_eq_of_lt hu1]
      · change (xs 1 1).val / 4 % 2 ^ m = u.2
        rw [show (xs 1 1).val / 4 = u.2 by omega, Nat.mod_eq_of_lt hu2]
  rw [hback]
  refine ⟨?_, ?_⟩
  · intro heq
    apply hu0
    exact Prod.ext (congrArg (fun p : Point m => p.1.val) heq)
      (congrArg (fun p : Point m => p.2.val) heq)
  · rw [isLeaf_iff, ← outDirG_isSome_iff, ← inDirG_isSome_iff]
    change (outDirG S P u).isSome = true ↔ ¬ (inDirG S P u).isSome = true
    cases hin : (inDirG S P u).isSome <;> cases hout : (outDirG S P u).isSome <;>
      simp_all

end TfnpLean.GridLines
