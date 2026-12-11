/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Linarith

/-!
# Nondegenerate bounded polyhedra and vertex pivoting

Self-contained polyhedral foundation over an ordered field `K` (`[Field K] [LinearOrder K]
[IsStrictOrderedRing K]`) for the Lemke-Howson pivoting graph.

A polyhedron `P` is given by `N` linear inequalities `M * z ≤ b` in `d` variables. Under
nondegeneracy (every feasible point has at most `d` tight inequalities) and boundedness (the
recession cone is `{0}`), every valid basis `B` of cardinality `d` determines a unique vertex
`z_B = M_B⁻¹ b_B`, and dropping any constraint `ℓ ∈ B` yields a unique entering constraint
`k ∉ B` forming a valid basis `B' = (B \ {ℓ}) ∪ {k}`, flipping the sign of `det M_B` after
sorting rows into `B'`.

## Main definitions

* `LemkeHowson.Polyhedron`: matrix `M : Matrix (Fin N) (Fin d) K` and RHS `b : Fin N → K`.
* `LemkeHowson.Polyhedron.Feasible`, `tightRows`, `IsNonDegenerate`, `IsBounded`.
* `LemkeHowson.Polyhedron.sortedBasis`, `basisMatrix`, `basisPoint`, `IsValidBasis`.

## Main statements

* `LemkeHowson.tightRows_basisPoint_eq`: valid bases on nondegenerate polyhedra match tight rows.
* `LemkeHowson.det_updateRow_mulVec`: row-replacement determinant formula via `M_B⁻¹`.
* `LemkeHowson.existsUnique_pivot`: existence and uniqueness of entering constraint `ℓ' ∉ B`.
* `LemkeHowson.pivot_det_updateRow_mul_neg`: pivoting flips the updated determinant's sign.
* `LemkeHowson.pivot_involutive`: pivoting is a self-inverse pairing on valid `(B, ℓ)` pairs.
-/

@[expose] public section

namespace TfnpLean.LemkeHowson

/-! ### Polyhedra and valid bases -/

/-- A convex polyhedron `{z : Fin d → K | M.mulVec z ≤ b}` with `N` constraints in `d`
variables over an ordered field `K`. -/
structure Polyhedron (N d : ℕ) (K : Type*) where
  /-- Constraint matrix. -/
  M : Matrix (Fin N) (Fin d) K
  /-- Right-hand side vector. -/
  b : Fin N → K

namespace Polyhedron

variable {N d : ℕ} {K : Type*}

/-- `z` satisfies all `N` linear inequalities of `P`. -/
def Feasible [LE K] [NonUnitalNonAssocSemiring K] (P : Polyhedron N d K)
    (z : Fin d → K) : Prop :=
  ∀ k : Fin N, P.M.mulVec z k ≤ P.b k

/-- Indices of inequalities holding with equality at `z`. -/
def tightRows [DecidableEq K] [NonUnitalNonAssocSemiring K] (P : Polyhedron N d K)
    (z : Fin d → K) : Finset (Fin N) :=
  Finset.univ.filter fun k => P.M.mulVec z k = P.b k

/-- `P` is nondegenerate if every feasible point makes at most `d` rows tight. -/
def IsNonDegenerate [DecidableEq K] [LE K] [NonUnitalNonAssocSemiring K]
    (P : Polyhedron N d K) : Prop :=
  ∀ z : Fin d → K, P.Feasible z → (P.tightRows z).card ≤ d

/-- `P` is bounded if its recession cone `{u | M * u ≤ 0}` is trivial. -/
def IsBounded [LE K] [NonUnitalNonAssocSemiring K] (P : Polyhedron N d K) : Prop :=
  ∀ u : Fin d → K, (∀ k : Fin N, P.M.mulVec u k ≤ 0) → u = 0

/-- Increasing enumeration of a basis `B : Finset (Fin N)` of size `d`. -/
def sortedBasis (B : Finset (Fin N)) (hB : B.card = d) : Fin d ↪o Fin N :=
  B.orderEmbOfFin hB

theorem sortedBasis_mem (B : Finset (Fin N)) (hB : B.card = d) (r : Fin d) :
    sortedBasis B hB r ∈ B :=
  Finset.orderEmbOfFin_mem B hB r

theorem mem_iff_exists_sortedBasis (B : Finset (Fin N)) (hB : B.card = d) (k : Fin N) :
    k ∈ B ↔ ∃ r : Fin d, sortedBasis B hB r = k := by
  constructor
  · intro hk
    have hmem : k ∈ Set.range (sortedBasis B hB) := by
      simpa [sortedBasis, Finset.range_orderEmbOfFin] using hk
    exact hmem
  · rintro ⟨r, rfl⟩
    exact sortedBasis_mem B hB r

/-- Submatrix of `P.M` on the sorted rows in `B`. -/
def basisMatrix (P : Polyhedron N d K) (B : Finset (Fin N)) (hB : B.card = d) :
    Matrix (Fin d) (Fin d) K :=
  fun r c => P.M (sortedBasis B hB r) c

/-- Subvector of `P.b` on the sorted rows in `B`. -/
def basisRhs (P : Polyhedron N d K) (B : Finset (Fin N)) (hB : B.card = d) : Fin d → K :=
  fun r => P.b (sortedBasis B hB r)

/-- Unique intersection point `M_B⁻¹ b_B` when `M_B` is invertible. -/
noncomputable def basisPoint [Field K] (P : Polyhedron N d K) (B : Finset (Fin N))
    (hB : B.card = d) : Fin d → K :=
  (P.basisMatrix B hB)⁻¹.mulVec (P.basisRhs B hB)

/-- `B` is a valid basis of `P` if `|B| = d`, `M_B` is nonsingular, and `M_B⁻¹ b_B` is
feasible in `P`. -/
def IsValidBasis [Field K] [LE K] (P : Polyhedron N d K) (B : Finset (Fin N)) : Prop :=
  ∃ hB : B.card = d, (P.basisMatrix B hB).det ≠ 0 ∧ P.Feasible (P.basisPoint B hB)

end Polyhedron

section MatrixHelpers

variable {N d : ℕ} {K : Type*}

/-- Every constraint in `B` is tight at `P.basisPoint B hB` when `M_B` is invertible. -/
theorem mulVec_basisPoint [Field K] (P : Polyhedron N d K) (B : Finset (Fin N)) (hB : B.card = d)
    (hdet : (P.basisMatrix B hB).det ≠ 0) (r : Fin d) :
    P.M.mulVec (P.basisPoint B hB) (Polyhedron.sortedBasis B hB r) =
      P.b (Polyhedron.sortedBasis B hB r) := by
  have hunit : IsUnit (P.basisMatrix B hB).det := isUnit_iff_ne_zero.mpr hdet
  have hmul : (P.basisMatrix B hB).mulVec (P.basisPoint B hB) = P.basisRhs B hB := by
    dsimp only [Polyhedron.basisPoint]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  exact congrFun hmul r

/-- On a nondegenerate polyhedron, the tight constraints at `basisPoint P B hB` are exactly `B`. -/
theorem tightRows_basisPoint_eq [Field K] [LinearOrder K] {P : Polyhedron N d K}
    (hnd : P.IsNonDegenerate) {B : Finset (Fin N)} (hB : B.card = d)
    (hdet : (P.basisMatrix B hB).det ≠ 0) (hfeas : P.Feasible (P.basisPoint B hB)) :
    P.tightRows (P.basisPoint B hB) = B := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro k hk
    rw [Polyhedron.tightRows, Finset.mem_filter]
    refine ⟨Finset.mem_univ k, ?_⟩
    obtain ⟨r, rfl⟩ := (Polyhedron.mem_iff_exists_sortedBasis B hB k).mp hk
    exact mulVec_basisPoint P B hB hdet r
  · exact (hnd _ hfeas).trans_eq hB.symm

/-- Determinant of replacing row `p` of an invertible matrix `A` with `w`:
`(A.updateRow p w).det = (∑ c, w c * A⁻¹ c p) * A.det`. -/
theorem det_updateRow_mulVec [Field K] (A : Matrix (Fin d) (Fin d) K) (hdet : A.det ≠ 0)
    (p : Fin d) (w : Fin d → K) :
    (A.updateRow p w).det = (∑ c : Fin d, w c * A⁻¹ c p) * A.det := by
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  let cvec : Fin d → K := fun i => ∑ j : Fin d, w j * A⁻¹ j i
  have hw : ∑ i : Fin d, cvec i • A i = w := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cvec]
    have hmul : Matrix.vecMul (Matrix.vecMul w A⁻¹) A = w := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hunit, Matrix.vecMul_one]
    exact congrFun hmul k
  conv_lhs => rw [← hw]
  simpa only [cvec, smul_eq_mul] using Matrix.det_updateRow_sum A p cvec

/-- The sorted row equivalence relating `Function.update (sortedBasis B hB) p k` to
`sortedBasis ((B.erase ℓ) ∪ {k}) hB'`. -/
theorem exists_perm_updateRow_sortedBasis {B : Finset (Fin N)} (hB : B.card = d)
    {ℓ k : Fin N} (hℓ : ℓ ∈ B) (hk : k ∉ B) {p : Fin d}
    (hp : Polyhedron.sortedBasis B hB p = ℓ) :
    ∃ (hB' : ((B.erase ℓ) ∪ {k}).card = d) (τ : Equiv.Perm (Fin d)),
      ∀ r : Fin d,
        Polyhedron.sortedBasis ((B.erase ℓ) ∪ {k}) hB' (τ r) =
          Function.update (Polyhedron.sortedBasis B hB) p k r := by
  have hcard : ((B.erase ℓ) ∪ {k}).card = d := by
    have h1 : k ∉ B.erase ℓ := fun h => hk (Finset.erase_subset ℓ B h)
    rw [Finset.union_comm, ← Finset.insert_eq, Finset.card_insert_of_notMem h1,
      Finset.card_erase_of_mem hℓ, hB]
    have hpos : 0 < d := by
      rw [← hB]
      exact Finset.card_pos.mpr ⟨ℓ, hℓ⟩
    omega
  refine ⟨hcard, ?_⟩
  let B' := (B.erase ℓ) ∪ {k}
  let f : Fin d → Fin N := Function.update (Polyhedron.sortedBasis B hB) p k
  have hf_mem : ∀ r : Fin d, f r ∈ B' := by
    intro r
    by_cases hr : r = p
    · subst hr
      simp [f, B']
    · simp only [f, Function.update_of_ne hr, B', Finset.mem_union, Finset.mem_erase,
        Finset.mem_singleton]
      left
      refine ⟨?_, Polyhedron.sortedBasis_mem B hB r⟩
      intro heq
      apply hr
      apply (Polyhedron.sortedBasis B hB).injective
      rw [heq, hp]
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ h
    by_cases h1 : r₁ = p <;> by_cases h2 : r₂ = p
    · exact h1.trans h2.symm
    · simp only [f, h1, Function.update_self, Function.update_of_ne h2] at h
      exfalso
      apply hk
      rw [h]
      exact Polyhedron.sortedBasis_mem B hB r₂
    · simp only [f, Function.update_of_ne h1, h2, Function.update_self] at h
      exfalso
      apply hk
      rw [← h]
      exact Polyhedron.sortedBasis_mem B hB r₁
    · simp only [f, Function.update_of_ne h1, Function.update_of_ne h2] at h
      exact (Polyhedron.sortedBasis B hB).injective h
  let g : Fin d → Fin d := fun r =>
    ((Polyhedron.mem_iff_exists_sortedBasis B' hcard (f r)).mp (hf_mem r)).choose
  have hg_spec : ∀ r : Fin d, Polyhedron.sortedBasis B' hcard (g r) = f r := fun r =>
    ((Polyhedron.mem_iff_exists_sortedBasis B' hcard (f r)).mp (hf_mem r)).choose_spec
  have hg_inj : Function.Injective g := by
    intro r₁ r₂ h
    apply hf_inj
    rw [← hg_spec r₁, ← hg_spec r₂, h]
  have hg_bij : Function.Bijective g := Finite.injective_iff_bijective.mp hg_inj
  exact ⟨Equiv.ofBijective g hg_bij, hg_spec⟩

/-- `basisMatrix` after pivoting row `p` is a row permutation of `(basisMatrix).updateRow`. -/
theorem basisMatrix_submatrix_eq_updateRow (P : Polyhedron N d K)
    {B B' : Finset (Fin N)} (hB : B.card = d) (hB' : B'.card = d)
    {p : Fin d} {k : Fin N} {τ : Equiv.Perm (Fin d)}
    (hτ : ∀ r : Fin d,
      Polyhedron.sortedBasis B' hB' (τ r) = Function.update (Polyhedron.sortedBasis B hB) p k r) :
    (P.basisMatrix B' hB').submatrix τ id =
      (P.basisMatrix B hB).updateRow p (P.M k) := by
  ext r c
  simp only [Matrix.submatrix_apply, id_eq, Polyhedron.basisMatrix, hτ r]
  by_cases hr : r = p
  · subst hr
    simp
  · simp [Function.update_of_ne hr, Matrix.updateRow_ne hr, Polyhedron.basisMatrix]

/-- Determinant relation across a pivot via the sorting permutation `τ`. -/
theorem det_basisMatrix_eq_perm_mul_updateRow [CommRing K] (P : Polyhedron N d K)
    {B B' : Finset (Fin N)} (hB : B.card = d) (hB' : B'.card = d)
    {p : Fin d} {k : Fin N} {τ : Equiv.Perm (Fin d)}
    (hτ : ∀ r : Fin d,
      Polyhedron.sortedBasis B' hB' (τ r) = Function.update (Polyhedron.sortedBasis B hB) p k r) :
    (Equiv.Perm.sign τ : K) * (P.basisMatrix B' hB').det =
      ((P.basisMatrix B hB).updateRow p (P.M k)).det := by
  rw [← basisMatrix_submatrix_eq_updateRow P hB hB' hτ, Matrix.det_permute]

/-- Uniqueness of the solution to `M_B * z = b_B`: if `M_B` is invertible and all constraints
in `B` are tight at `z`, then `z = basisPoint P B hB`. -/
theorem eq_basisPoint_of_tight [Field K] (P : Polyhedron N d K) {B : Finset (Fin N)}
    (hB : B.card = d) (hdet : (P.basisMatrix B hB).det ≠ 0) {z : Fin d → K}
    (htight : ∀ k ∈ B, P.M.mulVec z k = P.b k) :
    z = P.basisPoint B hB := by
  have hunit : IsUnit (P.basisMatrix B hB).det := isUnit_iff_ne_zero.mpr hdet
  have hmul : (P.basisMatrix B hB).mulVec z = P.basisRhs B hB := by
    ext r
    exact htight _ (Polyhedron.sortedBasis_mem B hB r)
  dsimp only [Polyhedron.basisPoint]
  rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

end MatrixHelpers

section MatrixPivot

variable {N d : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Pivoting flips the sign of `((M_B).updateRow p (M ℓ')).det` relative to `(M_B).det` whenever
the entering edge ray `u` satisfies `0 < (M * u)_{ℓ'}`. -/
theorem pivot_det_updateRow_mul_neg (P : Polyhedron N d K) {B : Finset (Fin N)} (hB : B.card = d)
    (hdet : (P.basisMatrix B hB).det ≠ 0) (p : Fin d) (ℓ' : Fin N)
    (hpos : 0 < P.M.mulVec (-((P.basisMatrix B hB)⁻¹.mulVec (Pi.single p 1))) ℓ') :
    ((P.basisMatrix B hB).updateRow p (P.M ℓ')).det * (P.basisMatrix B hB).det < 0 := by
  set u := -((P.basisMatrix B hB)⁻¹.mulVec (Pi.single p 1))
  have hu_dot :
      ∑ c : Fin d, P.M ℓ' c * (P.basisMatrix B hB)⁻¹ c p = -(P.M.mulVec u ℓ') := by
    have hmul : (P.basisMatrix B hB)⁻¹.mulVec (Pi.single p (1 : K)) =
        fun c => (P.basisMatrix B hB)⁻¹ c p := by
      ext c; simp [Matrix.mulVec_single]
    simp only [u, hmul, Pi.neg_apply, Matrix.mulVec, dotProduct, mul_neg,
      Finset.sum_neg_distrib, neg_neg]
  rw [det_updateRow_mulVec _ hdet p (P.M ℓ'), hu_dot]
  have hsq : 0 < (P.basisMatrix B hB).det * (P.basisMatrix B hB).det :=
    mul_self_pos.mpr hdet
  nlinarith

/-- Pivoting from a valid basis `B` on a nondegenerate bounded polyhedron `P` drops `ℓ ∈ B` and
produces a unique entering label `ℓ' ∉ B` whose replacement `(B.erase ℓ) ∪ {ℓ'}` is valid,
with opposite updated determinant sign and `ℓ' ≠ ℓ`. -/
theorem existsUnique_pivot {P : Polyhedron N d K} (hnd : P.IsNonDegenerate)
    (hbnd : P.IsBounded) {B : Finset (Fin N)} (hV : P.IsValidBasis B)
    {ℓ : Fin N} (hℓ : ℓ ∈ B) :
    ∃! ℓ' : Fin N, ℓ' ∉ B ∧ P.IsValidBasis ((B.erase ℓ) ∪ {ℓ'}) := by
  obtain ⟨hB, hdet, hfeas⟩ := hV
  obtain ⟨p, hp⟩ := (Polyhedron.mem_iff_exists_sortedBasis B hB ℓ).mp hℓ
  have hunit : IsUnit (P.basisMatrix B hB).det := isUnit_iff_ne_zero.mpr hdet
  let zB := P.basisPoint B hB
  let u : Fin d → K := -((P.basisMatrix B hB)⁻¹.mulVec (Pi.single p 1))
  have hMB_u : ∀ r : Fin d, P.M.mulVec u (Polyhedron.sortedBasis B hB r) =
      if r = p then -1 else 0 := by
    intro r
    have hmul : (P.basisMatrix B hB).mulVec u = -(Pi.single p (1 : K)) := by
      dsimp only [u]
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
        Matrix.one_mulVec]
    rw [← show (P.basisMatrix B hB).mulVec u r =
        P.M.mulVec u (Polyhedron.sortedBasis B hB r) from rfl,
      congrFun hmul r, Pi.neg_apply]
    by_cases hrp : r = p
    · subst hrp; simp [Pi.single_eq_same]
    · simp [hrp]
  have hu_ne : u ≠ 0 := by
    intro h0
    have h1 := hMB_u p
    simp [h0, Matrix.mulVec_zero] at h1
  let S : Finset (Fin N) := Finset.univ.filter fun k => 0 < P.M.mulVec u k
  have hS_ne : S.Nonempty := by
    by_contra hnone
    rw [Finset.not_nonempty_iff_eq_empty] at hnone
    apply hu_ne
    refine hbnd u fun k => ?_
    by_contra hgt
    rw [not_le] at hgt
    have hk : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgt⟩
    rw [hnone] at hk
    exact Finset.notMem_empty k hk
  have hS_notMem : ∀ k ∈ S, k ∉ B := by
    intro k hk hkB
    obtain ⟨r, rfl⟩ := (Polyhedron.mem_iff_exists_sortedBasis B hB k).mp hkB
    have hpos : 0 < P.M.mulVec u (Polyhedron.sortedBasis B hB r) := (Finset.mem_filter.mp hk).2
    rw [hMB_u r] at hpos
    split_ifs at hpos <;> linarith
  let ratio : Fin N → K := fun k => (P.b k - P.M.mulVec zB k) / P.M.mulVec u k
  obtain ⟨ℓ', hℓ'S, hmin⟩ := Finset.exists_min_image S ratio hS_ne
  have hℓ'_notMem : ℓ' ∉ B := hS_notMem ℓ' hℓ'S
  have huℓ'_pos : 0 < P.M.mulVec u ℓ' := (Finset.mem_filter.mp hℓ'S).2
  let tstar : K := ratio ℓ'
  have htstar_nonneg : 0 ≤ tstar := by
    have hslack : 0 ≤ P.b ℓ' - P.M.mulVec zB ℓ' := sub_nonneg.mpr (hfeas ℓ')
    exact div_nonneg hslack huℓ'_pos.le
  let z' : Fin d → K := zB + tstar • u
  have hz'_feas : P.Feasible z' := by
    intro k
    have hstep : P.M.mulVec z' k = P.M.mulVec zB k + tstar * P.M.mulVec u k := by
      simp [z', Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul]
    rw [hstep]
    by_cases hk : 0 < P.M.mulVec u k
    · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      have hle : tstar ≤ ratio k := hmin k hkS
      have hmul := (le_div_iff₀ hk).mp hle
      linarith
    · have hle : P.M.mulVec u k ≤ 0 := not_lt.mp hk
      have hnonpos : tstar * P.M.mulVec u k ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos htstar_nonneg hle
      linarith [hfeas k]
  obtain ⟨hB', τ, hτ⟩ := exists_perm_updateRow_sortedBasis hB hℓ hℓ'_notMem hp
  have hdet_upd : ((P.basisMatrix B hB).updateRow p (P.M ℓ')).det *
      (P.basisMatrix B hB).det < 0 :=
    pivot_det_updateRow_mul_neg P hB hdet p ℓ' huℓ'_pos
  have hdet_upd_ne : ((P.basisMatrix B hB).updateRow p (P.M ℓ')).det ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdet_upd
    exact lt_irrefl 0 hdet_upd
  have hdet' : (P.basisMatrix ((B.erase ℓ) ∪ {ℓ'}) hB').det ≠ 0 := by
    intro h0
    have hperm := det_basisMatrix_eq_perm_mul_updateRow P hB hB' hτ
    rw [h0, mul_zero] at hperm
    exact hdet_upd_ne hperm.symm
  have hz'_tight : ∀ k ∈ (B.erase ℓ) ∪ {ℓ'}, P.M.mulVec z' k = P.b k := by
    intro k hk
    have hz'_eq : P.M.mulVec z' k = P.M.mulVec zB k + tstar * P.M.mulVec u k := by
      simp [z', Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul]
    rw [hz'_eq]
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at hk
    rcases hk with ⟨hne, hkB⟩ | rfl
    · obtain ⟨r, rfl⟩ := (Polyhedron.mem_iff_exists_sortedBasis B hB k).mp hkB
      have hrp : r ≠ p := by
        intro h
        apply hne
        rw [← hp, h]
      simp only [hMB_u r, hrp, ↓reduceIte, mul_zero, add_zero]
      exact mulVec_basisPoint P B hB hdet r
    · dsimp only [tstar, ratio]
      rw [div_mul_cancel₀ _ huℓ'_pos.ne']
      ring
  have hz'_eq : z' = P.basisPoint ((B.erase ℓ) ∪ {ℓ'}) hB' :=
    eq_basisPoint_of_tight P hB' hdet' hz'_tight
  refine ⟨ℓ', ⟨hℓ'_notMem, hB', hdet', hz'_eq ▸ hz'_feas⟩, ?_⟩
  rintro k' ⟨hk'_notMem, hB'', hdet'', hfeas''⟩
  let z'' := P.basisPoint ((B.erase ℓ) ∪ {k'}) hB''
  have hz''_tight : ∀ k ∈ (B.erase ℓ) ∪ {k'}, P.M.mulVec z'' k = P.b k := by
    intro k hk
    obtain ⟨r, rfl⟩ := (Polyhedron.mem_iff_exists_sortedBasis _ hB'' k).mp hk
    exact mulVec_basisPoint P _ hB'' hdet'' r
  let t : K := -(P.M.mulVec (z'' - zB) ℓ)
  have hdiff_eq :
      (P.basisMatrix B hB).mulVec (z'' - zB) = (P.basisMatrix B hB).mulVec (t • u) := by
    ext r
    change P.M.mulVec (z'' - zB) (Polyhedron.sortedBasis B hB r) =
      P.M.mulVec (t • u) (Polyhedron.sortedBasis B hB r)
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hMB_u r]
    by_cases hrp : r = p
    · subst hrp
      simp only [hp, ↓reduceIte, mul_neg, mul_one, neg_neg, t]
    · simp only [hrp, ↓reduceIte, mul_zero]
      have hk_mem : Polyhedron.sortedBasis B hB r ∈ (B.erase ℓ) ∪ {k'} := by
        refine Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨?_, Polyhedron.sortedBasis_mem B hB r⟩)
        intro heq
        exact hrp ((Polyhedron.sortedBasis B hB).injective (heq.trans hp.symm))
      rw [Matrix.mulVec_sub, Pi.sub_apply, hz''_tight _ hk_mem, mulVec_basisPoint P B hB hdet r,
        sub_self]
  have hz''_line : z'' = zB + t • u := by
    have hmul := congrArg (P.basisMatrix B hB)⁻¹.mulVec hdiff_eq
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit,
      Matrix.one_mulVec, Matrix.one_mulVec] at hmul
    exact eq_add_of_sub_eq' hmul
  have ht_nonneg : 0 ≤ t := by
    have hℓ_feas := hfeas'' ℓ
    have hstep : P.M.mulVec z'' ℓ = P.M.mulVec zB ℓ + t * P.M.mulVec u ℓ := by
      simp [hz''_line, Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul]
    rw [hstep, ← hp, mulVec_basisPoint P B hB hdet p, hMB_u p] at hℓ_feas
    simp only [↓reduceIte] at hℓ_feas
    linarith
  have ht_pos : 0 < t := by
    rcases eq_or_lt_of_le ht_nonneg with ht0 | ht_pos
    · exfalso
      have hz''_eq : z'' = zB := by simp [hz''_line, ← ht0]
      have hk'_tight_zB : P.M.mulVec zB k' = P.b k' := by
        rw [← hz''_eq]
        exact hz''_tight k' (Finset.mem_union_right _ (Finset.mem_singleton_self k'))
      have hk'_in_tight : k' ∈ P.tightRows zB :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k', hk'_tight_zB⟩
      rw [tightRows_basisPoint_eq hnd hB hdet hfeas] at hk'_in_tight
      exact hk'_notMem hk'_in_tight
    · exact ht_pos
  have hk'_tight_line : P.M.mulVec zB k' + t * P.M.mulVec u k' = P.b k' := by
    have hstep : P.M.mulVec z'' k' = P.M.mulVec zB k' + t * P.M.mulVec u k' := by
      simp [hz''_line, Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul]
    rw [← hstep]
    exact hz''_tight k' (Finset.mem_union_right _ (Finset.mem_singleton_self k'))
  have huk'_pos : 0 < P.M.mulVec u k' := by
    by_contra hle
    rw [not_lt] at hle
    have hnonpos : t * P.M.mulVec u k' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hle
    have hk'_tight_zB : P.M.mulVec zB k' = P.b k' :=
      le_antisymm (hfeas k') (by linarith)
    have hk'_in_tight : k' ∈ P.tightRows zB :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k', hk'_tight_zB⟩
    rw [tightRows_basisPoint_eq hnd hB hdet hfeas] at hk'_in_tight
    exact hk'_notMem hk'_in_tight
  have hk'S : k' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k', huk'_pos⟩
  have ht_ge : tstar ≤ t := by
    have hratio : t = ratio k' := by
      dsimp only [ratio]
      exact (eq_div_iff huk'_pos.ne').mpr (by linarith)
    rw [hratio]
    exact hmin k' hk'S
  have ht_le : t ≤ tstar := by
    have hℓ'_feas := hfeas'' ℓ'
    have hstep : P.M.mulVec z'' ℓ' = P.M.mulVec zB ℓ' + t * P.M.mulVec u ℓ' := by
      simp [hz''_line, Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul]
    rw [hstep] at hℓ'_feas
    have hdiv : t ≤ ratio ℓ' := (le_div_iff₀ huℓ'_pos).mpr (by linarith)
    exact hdiv
  have ht_eq : t = tstar := le_antisymm ht_le ht_ge
  have hz''_eq_z' : z'' = z' := by simp [hz''_line, z', ht_eq]
  have hB_eq : (B.erase ℓ) ∪ {k'} = (B.erase ℓ) ∪ {ℓ'} := by
    have hB''_tight : (B.erase ℓ) ∪ {k'} = P.tightRows z'' :=
      (tightRows_basisPoint_eq hnd hB'' hdet'' hfeas'').symm
    have hB'_tight : (B.erase ℓ) ∪ {ℓ'} = P.tightRows z' := by
      rw [hz'_eq]
      exact (tightRows_basisPoint_eq hnd hB' hdet' (hz'_eq ▸ hz'_feas)).symm
    rw [hB''_tight, hB'_tight, hz''_eq_z']
  have hk'_in_B' : k' ∈ (B.erase ℓ) ∪ {ℓ'} := by
    rw [← hB_eq]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self k')
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at hk'_in_B'
  rcases hk'_in_B' with ⟨_, hk'B⟩ | h
  · exact absurd hk'B hk'_notMem
  · exact h

/-- Noncomputable pivot label `ℓ'` chosen by `existsUnique_pivot`. -/
noncomputable def pivotLabel {P : Polyhedron N d K} (hnd : P.IsNonDegenerate)
    (hbnd : P.IsBounded) {B : Finset (Fin N)} (hV : P.IsValidBasis B)
    {ℓ : Fin N} (hℓ : ℓ ∈ B) : Fin N :=
  Classical.choose (existsUnique_pivot hnd hbnd hV hℓ).exists

theorem pivotLabel_notMem {P : Polyhedron N d K} (hnd : P.IsNonDegenerate)
    (hbnd : P.IsBounded) {B : Finset (Fin N)} (hV : P.IsValidBasis B)
    {ℓ : Fin N} (hℓ : ℓ ∈ B) :
    pivotLabel hnd hbnd hV hℓ ∉ B :=
  (Classical.choose_spec (existsUnique_pivot hnd hbnd hV hℓ).exists).1

theorem pivotLabel_valid {P : Polyhedron N d K} (hnd : P.IsNonDegenerate)
    (hbnd : P.IsBounded) {B : Finset (Fin N)} (hV : P.IsValidBasis B)
    {ℓ : Fin N} (hℓ : ℓ ∈ B) :
    P.IsValidBasis ((B.erase ℓ) ∪ {pivotLabel hnd hbnd hV hℓ}) :=
  (Classical.choose_spec (existsUnique_pivot hnd hbnd hV hℓ).exists).2

theorem pivotLabel_unique {P : Polyhedron N d K} (hnd : P.IsNonDegenerate)
    (hbnd : P.IsBounded) {B : Finset (Fin N)} (hV : P.IsValidBasis B)
    {ℓ : Fin N} (hℓ : ℓ ∈ B) {k : Fin N} (hk : k ∉ B)
    (hVk : P.IsValidBasis ((B.erase ℓ) ∪ {k})) :
    k = pivotLabel hnd hbnd hV hℓ :=
  (existsUnique_pivot hnd hbnd hV hℓ).unique ⟨hk, hVk⟩
    ⟨pivotLabel_notMem hnd hbnd hV hℓ, pivotLabel_valid hnd hbnd hV hℓ⟩

/-- Pivoting is an involution: pivoting at the entering label `ℓ'` from `(B.erase ℓ) ∪ {ℓ'}`
returns `ℓ` and restores `B`. -/
theorem pivot_involutive {P : Polyhedron N d K} (hnd : P.IsNonDegenerate)
    (hbnd : P.IsBounded) {B : Finset (Fin N)} (hV : P.IsValidBasis B)
    {ℓ : Fin N} (hℓ : ℓ ∈ B) :
    let ℓ' := pivotLabel hnd hbnd hV hℓ
    let B' := (B.erase ℓ) ∪ {ℓ'}
    let hV' := pivotLabel_valid hnd hbnd hV hℓ
    let hℓ' : ℓ' ∈ B' := Finset.mem_union_right _ (Finset.mem_singleton_self ℓ')
    pivotLabel hnd hbnd hV' hℓ' = ℓ ∧ (B'.erase ℓ') ∪ {ℓ} = B := by
  intro ℓ' B' hV' hℓ'
  have hℓ_not : ℓ ∉ B' := by
    simp only [B', Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, not_or]
    refine ⟨fun h => h.1 rfl, fun h => ?_⟩
    exact pivotLabel_notMem hnd hbnd hV hℓ (Eq.subst (motive := fun x => x ∈ B) h hℓ)
  have hB_restore : (B'.erase ℓ') ∪ {ℓ} = B := by
    have hnot : ℓ' ∉ B.erase ℓ := fun h =>
      pivotLabel_notMem hnd hbnd hV hℓ (Finset.erase_subset ℓ B h)
    ext x
    simp only [B', Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro (⟨hxne, ⟨hx1, hx2⟩ | rfl⟩ | rfl)
      · exact hx2
      · exact absurd rfl hxne
      · exact hℓ
    · intro hx
      by_cases hxℓ : x = ℓ
      · exact Or.inr hxℓ
      · refine Or.inl ⟨?_, Or.inl ⟨hxℓ, hx⟩⟩
        rintro rfl
        exact pivotLabel_notMem hnd hbnd hV hℓ hx
  have hV_back : P.IsValidBasis ((B'.erase ℓ') ∪ {ℓ}) := hB_restore ▸ hV
  exact ⟨(pivotLabel_unique hnd hbnd hV' hℓ' hℓ_not hV_back).symm, hB_restore⟩

/-- Determinant sign flip across `pivotLabel`: for the sorted row equivalence `τ` between
`(M_B).updateRow p (M ℓ')` and `M_{B'}`, `(τ.sign : K) * det(M_{B'}) * det(M_B) < 0`. -/
theorem pivotLabel_det_mul_neg {P : Polyhedron N d K} (hnd : P.IsNonDegenerate)
    (hbnd : P.IsBounded) {B : Finset (Fin N)} (hV : P.IsValidBasis B)
    {ℓ : Fin N} (hℓ : ℓ ∈ B) (τ : Equiv.Perm (Fin d))
    (hτ : ∀ r : Fin d,
      Polyhedron.sortedBasis ((B.erase ℓ) ∪ {pivotLabel hnd hbnd hV hℓ})
        (pivotLabel_valid hnd hbnd hV hℓ).choose (τ r) =
        Function.update (Polyhedron.sortedBasis B hV.choose)
          ((Polyhedron.mem_iff_exists_sortedBasis B hV.choose ℓ).mp hℓ).choose
          (pivotLabel hnd hbnd hV hℓ) r) :
    (Equiv.Perm.sign τ : K) *
      (P.basisMatrix ((B.erase ℓ) ∪ {pivotLabel hnd hbnd hV hℓ})
        (pivotLabel_valid hnd hbnd hV hℓ).choose).det *
      (P.basisMatrix B hV.choose).det < 0 := by
  set hB := hV.choose
  set hdet := hV.choose_spec.1
  set p := ((Polyhedron.mem_iff_exists_sortedBasis B hB ℓ).mp hℓ).choose
  set ℓ' := pivotLabel hnd hbnd hV hℓ
  set B' := (B.erase ℓ) ∪ {ℓ'}
  set hV' := pivotLabel_valid hnd hbnd hV hℓ
  set hB' := hV'.choose
  have hp : Polyhedron.sortedBasis B hB p = ℓ :=
    ((Polyhedron.mem_iff_exists_sortedBasis B hB ℓ).mp hℓ).choose_spec
  rw [det_basisMatrix_eq_perm_mul_updateRow P hB hB' hτ]
  have hunit : IsUnit (P.basisMatrix B hB).det := isUnit_iff_ne_zero.mpr hdet
  let zB := P.basisPoint B hB
  let u : Fin d → K := -((P.basisMatrix B hB)⁻¹.mulVec (Pi.single p 1))
  have hMB_u : ∀ r : Fin d, P.M.mulVec u (Polyhedron.sortedBasis B hB r) =
      if r = p then -1 else 0 := by
    intro r
    have hmul : (P.basisMatrix B hB).mulVec u = -(Pi.single p (1 : K)) := by
      dsimp only [u]
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
        Matrix.one_mulVec]
    rw [← show (P.basisMatrix B hB).mulVec u r =
        P.M.mulVec u (Polyhedron.sortedBasis B hB r) from rfl,
      congrFun hmul r, Pi.neg_apply]
    by_cases hrp : r = p
    · subst hrp; simp [Pi.single_eq_same]
    · simp [hrp]
  have huℓ'_pos : 0 < P.M.mulVec u ℓ' := by
    have hfeas' := hV'.choose_spec.2
    let z' := P.basisPoint B' hB'
    have hz'_tight : ∀ k ∈ B', P.M.mulVec z' k = P.b k := fun k hk => by
      obtain ⟨r, rfl⟩ := (Polyhedron.mem_iff_exists_sortedBasis B' hB' k).mp hk
      exact mulVec_basisPoint P B' hB' hV'.choose_spec.1 r
    let t : K := -(P.M.mulVec (z' - zB) ℓ)
    have hdiff_eq : (P.basisMatrix B hB).mulVec (z' - zB) =
        (P.basisMatrix B hB).mulVec (t • u) := by
      ext r
      change P.M.mulVec (z' - zB) (Polyhedron.sortedBasis B hB r) =
        P.M.mulVec (t • u) (Polyhedron.sortedBasis B hB r)
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hMB_u r]
      by_cases hrp : r = p
      · subst hrp; simp [hp, t]
      · simp only [hrp, ↓reduceIte, mul_zero]
        have hk_mem : Polyhedron.sortedBasis B hB r ∈ B' := by
          refine Finset.mem_union_left _
            (Finset.mem_erase.mpr ⟨?_, Polyhedron.sortedBasis_mem B hB r⟩)
          intro heq
          exact hrp ((Polyhedron.sortedBasis B hB).injective (heq.trans hp.symm))
        rw [Matrix.mulVec_sub, Pi.sub_apply, hz'_tight _ hk_mem,
          mulVec_basisPoint P B hB hdet r, sub_self]
    have hz'_line : z' = zB + t • u := by
      have hmul := congrArg (P.basisMatrix B hB)⁻¹.mulVec hdiff_eq
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit,
        Matrix.one_mulVec, Matrix.one_mulVec] at hmul
      exact eq_add_of_sub_eq' hmul
    have ht_nonneg : 0 ≤ t := by
      have hℓ_feas := hfeas' ℓ
      have hstep : P.M.mulVec z' ℓ = P.M.mulVec zB ℓ + t * P.M.mulVec u ℓ := by
        simp [hz'_line, Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul]
      rw [hstep, ← hp, mulVec_basisPoint P B hB hdet p, hMB_u p] at hℓ_feas
      simp only [↓reduceIte] at hℓ_feas
      linarith
    have ht_pos : 0 < t := by
      rcases eq_or_lt_of_le ht_nonneg with ht0 | ht_pos
      · exfalso
        have hz'_eq : z' = zB := by simp [hz'_line, ← ht0]
        have htight_ℓ' : P.M.mulVec zB ℓ' = P.b ℓ' := by
          rw [← hz'_eq]
          exact hz'_tight ℓ' (Finset.mem_union_right _ (Finset.mem_singleton_self ℓ'))
        have hmem_tight : ℓ' ∈ P.tightRows zB :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ', htight_ℓ'⟩
        rw [tightRows_basisPoint_eq hnd hB hdet hV.choose_spec.2] at hmem_tight
        exact pivotLabel_notMem hnd hbnd hV hℓ hmem_tight
      · exact ht_pos
    have hℓ'_eq : P.M.mulVec zB ℓ' + t * P.M.mulVec u ℓ' = P.b ℓ' := by
      have hstep : P.M.mulVec z' ℓ' = P.M.mulVec zB ℓ' + t * P.M.mulVec u ℓ' := by
        simp [hz'_line, Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul]
      rw [← hstep]
      exact hz'_tight ℓ' (Finset.mem_union_right _ (Finset.mem_singleton_self ℓ'))
    by_contra hle
    rw [not_lt] at hle
    have hnonpos : t * P.M.mulVec u ℓ' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hle
    have htight_ℓ' : P.M.mulVec zB ℓ' = P.b ℓ' :=
      le_antisymm (hV.choose_spec.2 ℓ') (by linarith)
    have hmem_tight : ℓ' ∈ P.tightRows zB :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ', htight_ℓ'⟩
    rw [tightRows_basisPoint_eq hnd hB hdet hV.choose_spec.2] at hmem_tight
    exact pivotLabel_notMem hnd hbnd hV hℓ hmem_tight
  exact pivot_det_updateRow_mul_neg P hB hdet p ℓ' huℓ'_pos

end MatrixPivot

end TfnpLean.LemkeHowson
