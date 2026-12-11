/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.Results.LemkeHowsonGraph
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Shapley orientation of the Lemke-Howson graph

Self-contained orientation of the abstract Lemke-Howson pivoting graph over a pair `(P₁, P₂)`
of nondegenerate bounded polyhedra in `d₁ = m` and `d₂ = n` variables over an ordered field `K`.

Each almost-completely-labeled (ACL) vertex carries two half-edges (`side = false` for `P₁` and
`side = true` for `P₂`) whose Shapley permutation signs are opposite (`-1`), while each
completely-labeled (CL) vertex carries one active half-edge on the side holding the dropped
label `k₀ = 0`. Every pivot `(v, side) ↦ (v', side)` flips `det(M_B)` after sorting rows into
`B'` and simultaneously multiplies `halfEdgePerm` by the same row-sorting permutation `τ`,
so `τ` cancels and every graph edge is consistently oriented from `+1` to `-1`.

## Main definitions

* `LemkeHowson.originB₁`, `originB₂`: origin bases `{0..m-1}` and `{m..m+n-1}`.
* `LemkeHowson.LHSetup`: pair of nondegenerate bounded polyhedra with origin determinant signs.
* `LemkeHowson.IsCL`, `IsACL`, `IsNode`, `aclDup`: vertex classification.
* `LemkeHowson.halfEdgePerm`, `halfEdgeSign`, `signOf`: Shapley permutation and edge sign.
* `LemkeHowson.lhSucc`, `lhPred`: oriented successor and predecessor maps on basis pairs.

## Main statements

* `LemkeHowson.halfEdgeSign_ne_zero`, `halfEdgeSign_acl_flip`: nonzeroness and ACL sign flip.
* `LemkeHowson.halfEdgeSign_pivot_left`, `halfEdgeSign_pivot_right`: edge sign negation.
* `LemkeHowson.halfEdgeSign_origin`: the origin `0` is an outgoing CL vertex (`+1`).
* `LemkeHowson.lh_edge_symmetry`, `lh_endOfLine_solution`: EndOfLine solutions are non-origin
  completely-labeled vertices.
* `LemkeHowson.permSign_eq_inversionParity`: bridge from `Equiv.Perm.sign` to inversion parity.
-/

@[expose] public section

namespace TfnpLean.LemkeHowson

open scoped BigOperators

/-! ### Permutation sign via inversion parity -/

/-- Number of inversions `(i, j)` with `i < j` and `σ j < σ i` of a permutation on `Fin N`. -/
def inversions {N : ℕ} (σ : Equiv.Perm (Fin N)) : ℕ :=
  ((Finset.univ : Finset (Fin N × Fin N)).filter fun p => p.1 < p.2 ∧ σ p.2 < σ p.1).card

private theorem signAux_eq_sign {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    Equiv.Perm.signAux σ = Equiv.Perm.sign σ := by
  by_cases hN : 2 ≤ N
  · let s : Equiv.Perm (Fin N) →* ℤˣ :=
      MonoidHom.mk' Equiv.Perm.signAux Equiv.Perm.signAux_mul
    have hs : Function.Surjective s := fun u => by
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact ⟨1, map_one s⟩
      · have hne : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
        exact ⟨Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, Equiv.Perm.signAux_swap hne⟩
    have heq := Equiv.Perm.eq_sign_of_surjective_hom hs
    exact congrArg (fun f => f σ) heq
  · have hsub : Subsingleton (Fin N) := Fin.subsingleton_iff_le_one.mpr (by omega)
    have h1 : σ = 1 := Subsingleton.elim σ 1
    subst h1
    simp

/-- For `σ : Equiv.Perm (Fin N)`, `(σ.sign : ℤ)` equals `1` if `inversions σ` is even and
`-1` if odd. -/
theorem permSign_eq_inversionParity {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    (Equiv.Perm.sign σ : ℤ) = if inversions σ % 2 = 0 then 1 else -1 := by
  rw [← signAux_eq_sign σ]
  unfold Equiv.Perm.signAux
  let Pinv := (Equiv.Perm.finPairsLT N).filter fun x => σ x.1 ≤ σ x.2
  have hprod : (∏ x ∈ Equiv.Perm.finPairsLT N,
      if σ x.1 ≤ σ x.2 then (-1 : ℤˣ) else 1) = (-1 : ℤˣ) ^ Pinv.card := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Equiv.Perm.finPairsLT N)
      (fun x => σ x.1 ≤ σ x.2)]
    have h1 : ∏ x ∈ Equiv.Perm.finPairsLT N with σ x.1 ≤ σ x.2,
        (if σ x.1 ≤ σ x.2 then (-1 : ℤˣ) else 1) = (-1 : ℤˣ) ^ Pinv.card := by
      calc ∏ x ∈ Pinv, (if σ x.1 ≤ σ x.2 then (-1 : ℤˣ) else 1)
          = ∏ _x ∈ Pinv, (-1 : ℤˣ) :=
            Finset.prod_congr rfl fun x hx =>
              ite_eq_left_iff.mpr fun h => absurd (Finset.mem_filter.mp hx).2 h
        _ = (-1 : ℤˣ) ^ Pinv.card := Finset.prod_const _
    have h2 : ∏ x ∈ Equiv.Perm.finPairsLT N with ¬ σ x.1 ≤ σ x.2,
        (if σ x.1 ≤ σ x.2 then (-1 : ℤˣ) else 1) = 1 := by
      refine Finset.prod_eq_one fun x hx => ?_
      exact ite_eq_right_iff.mpr fun h => absurd h (Finset.mem_filter.mp hx).2
    rw [h1, h2, mul_one]
  have hcard : Pinv.card = inversions σ := by
    refine Finset.card_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_
    · intro ⟨a, b⟩ hx
      simp only [Pinv, Finset.mem_filter, Equiv.Perm.mem_finPairsLT] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hx.1, lt_of_le_of_ne hx.2 ?_⟩
      intro heq
      have hab : a = b := σ.injective heq
      exact hx.1.ne hab.symm
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      simp [h.1, h.2]
    · rintro ⟨b, a⟩ hba
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hba
      exact ⟨⟨a, b⟩, by
        simp only [Pinv, Finset.mem_filter, Equiv.Perm.mem_finPairsLT]
        exact ⟨hba.1, hba.2.le⟩, rfl⟩
  rw [hprod, hcard, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  rw [← Nat.div_add_mod (inversions σ) 2, pow_add, pow_mul]
  norm_num
  rcases Nat.mod_two_eq_zero_or_one (inversions σ) with hmod | hmod <;> simp [hmod]

/-! ### Origin bases and setup -/

/-- Canonical origin basis for `P₁`: the first `m` constraints `{0..m-1}`. -/
def originB₁ (m n : ℕ) : Finset (Fin (m + n)) :=
  Finset.univ.filter fun k => k.val < m

/-- Canonical origin basis for `P₂`: the last `n` constraints `{m..m+n-1}`. -/
def originB₂ (m n : ℕ) : Finset (Fin (m + n)) :=
  Finset.univ.filter fun k => m ≤ k.val

theorem card_originB₁ (m n : ℕ) : (originB₁ m n).card = m := by
  have heq : originB₁ m n = Finset.univ.map (Fin.castAddEmb n) := by
    ext k
    simp only [originB₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castAddEmb_apply]
    constructor
    · intro hk
      exact ⟨⟨k.val, hk⟩, Fin.ext rfl⟩
    · rintro ⟨r, rfl⟩
      exact r.isLt
  rw [heq, Finset.card_map, Finset.card_fin]

theorem card_originB₂ (m n : ℕ) : (originB₂ m n).card = n := by
  have heq : originB₂ m n = Finset.univ.map (Fin.natAddEmb m) := by
    ext k
    simp only [originB₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.natAddEmb_apply]
    constructor
    · intro hk
      exact ⟨⟨k.val - m, by omega⟩, Fin.ext (by dsimp; omega)⟩
    · rintro ⟨s, rfl⟩
      simp
  rw [heq, Finset.card_map, Finset.card_fin]

theorem sortedBasis_originB₁ (m n : ℕ) (r : Fin m) :
    Polyhedron.sortedBasis (originB₁ m n) (card_originB₁ m n) r = Fin.castAdd n r := by
  let emb : Fin m ↪o Fin (m + n) :=
    { toEmbedding := Fin.castAddEmb n
      map_rel_iff' := by intro a b; rfl }
  have huniq : emb = Polyhedron.sortedBasis (originB₁ m n) (card_originB₁ m n) := by
    refine RelEmbedding.coe_fn_injective
      (Finset.orderEmbOfFin_unique (card_originB₁ m n) ?_ emb.strictMono)
    intro x
    change Fin.castAdd n x ∈ originB₁ m n
    simp [originB₁]
  exact congrFun (congrArg DFunLike.coe huniq.symm) r

theorem sortedBasis_originB₂ (m n : ℕ) (s : Fin n) :
    Polyhedron.sortedBasis (originB₂ m n) (card_originB₂ m n) s = Fin.natAdd m s := by
  let emb : Fin n ↪o Fin (m + n) :=
    { toEmbedding := Fin.natAddEmb m
      map_rel_iff' := by intro a b; exact Nat.add_le_add_iff_left }
  have huniq : emb = Polyhedron.sortedBasis (originB₂ m n) (card_originB₂ m n) := by
    refine RelEmbedding.coe_fn_injective
      (Finset.orderEmbOfFin_unique (card_originB₂ m n) ?_ emb.strictMono)
    intro x
    change Fin.natAdd m x ∈ originB₂ m n
    simp [originB₂]
  exact congrFun (congrArg DFunLike.coe huniq.symm) s

/-- Data bundling two nondegenerate bounded polyhedra `(P₁, P₂)` in `K^m × K^n` with valid
origin bases whose basis determinants equal `(-1)^m` and `(-1)^n`. -/
structure LHSetup (m n : ℕ) (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] where
  /-- Row player has at least one pure action. -/
  hm : 0 < m
  /-- Column player has at least one pure action. -/
  hn : 0 < n
  /-- Best-response polyhedron for the row player. -/
  P₁ : Polyhedron (m + n) m K
  /-- Best-response polyhedron for the column player. -/
  P₂ : Polyhedron (m + n) n K
  /-- Nondegeneracy of `P₁`. -/
  nd₁ : P₁.IsNonDegenerate
  /-- Boundedness of `P₁`. -/
  bnd₁ : P₁.IsBounded
  /-- Nondegeneracy of `P₂`. -/
  nd₂ : P₂.IsNonDegenerate
  /-- Boundedness of `P₂`. -/
  bnd₂ : P₂.IsBounded
  /-- Origin basis is valid for `P₁`. -/
  valid_origin₁ : P₁.IsValidBasis (originB₁ m n)
  /-- Origin basis is valid for `P₂`. -/
  valid_origin₂ : P₂.IsValidBasis (originB₂ m n)
  /-- Basis determinant of `P₁` at the origin equals `(-1)^m`. -/
  det_origin₁ : ∀ h₁, (P₁.basisMatrix (originB₁ m n) h₁).det = (-1 : K) ^ m
  /-- Basis determinant of `P₂` at the origin equals `(-1)^n`. -/
  det_origin₂ : ∀ h₂, (P₂.basisMatrix (originB₂ m n) h₂).det = (-1 : K) ^ n

section Orientation

/-- Canonical origin vertex `(originB₁, originB₂)`. -/
def origin {m n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (_S : LHSetup m n K) : Finset (Fin (m + n)) × Finset (Fin (m + n)) :=
  (originB₁ m n, originB₂ m n)

variable {m n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (S : LHSetup m n K)

/-- Fixed dropped label `k₀ = 0` for the Lemke-Howson path. -/
def k₀ : Fin (m + n) :=
  ⟨0, Nat.add_pos_left S.hm n⟩

/-- A pair of valid bases `(B₁, B₂)` is completely labeled (CL) when `B₁ ∪ B₂ = univ`. -/
def IsCL (v : Finset (Fin (m + n)) × Finset (Fin (m + n))) : Prop :=
  S.P₁.IsValidBasis v.1 ∧ S.P₂.IsValidBasis v.2 ∧ v.1 ∪ v.2 = Finset.univ

/-- A pair of valid bases `(B₁, B₂)` is almost completely labeled (ACL) when it omits `k₀` and
covers `univ.erase k₀`. -/
def IsACL (v : Finset (Fin (m + n)) × Finset (Fin (m + n))) : Prop :=
  S.P₁.IsValidBasis v.1 ∧ S.P₂.IsValidBasis v.2 ∧ k₀ S ∉ v.1 ∧ k₀ S ∉ v.2 ∧
    v.1 ∪ v.2 = Finset.univ.erase (k₀ S)

/-- Vertex predicate in the Lemke-Howson path graph. -/
def IsNode (v : Finset (Fin (m + n)) × Finset (Fin (m + n))) : Prop :=
  IsCL S v ∨ IsACL S v

theorem isCL_not_isACL {v : Finset (Fin (m + n)) × Finset (Fin (m + n))}
    (hCL : IsCL S v) : ¬ IsACL S v := by
  intro hACL
  have hmem : k₀ S ∈ v.1 ∪ v.2 := by rw [hCL.2.2]; exact Finset.mem_univ _
  rcases Finset.mem_union.mp hmem with h1 | h2
  · exact hACL.2.2.1 h1
  · exact hACL.2.2.2.1 h2

theorem isCL_origin : IsCL S (origin S) := by
  refine ⟨S.valid_origin₁, S.valid_origin₂, ?_⟩
  ext k
  simp only [origin, Finset.mem_union, originB₁, originB₂, Finset.mem_filter, Finset.mem_univ,
    true_and, iff_true]
  omega

theorem isCL_disjoint {v : Finset (Fin (m + n)) × Finset (Fin (m + n))}
    (hCL : IsCL S v) : Disjoint v.1 v.2 := by
  have h1 : v.1.card = m := hCL.1.choose
  have h2 : v.2.card = n := hCL.2.1.choose
  have hu : (v.1 ∪ v.2).card = m + n := by rw [hCL.2.2, Finset.card_univ, Fintype.card_fin]
  have hinter : (v.1 ∩ v.2).card = 0 := by
    have hadd := Finset.card_union_add_card_inter v.1 v.2
    omega
  exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter)

theorem isACL_card_inter {v : Finset (Fin (m + n)) × Finset (Fin (m + n))}
    (hACL : IsACL S v) : (v.1 ∩ v.2).card = 1 := by
  have h1 : v.1.card = m := hACL.1.choose
  have h2 : v.2.card = n := hACL.2.1.choose
  have hu : (v.1 ∪ v.2).card = m + n - 1 := by
    rw [hACL.2.2.2.2, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hpos : 0 < m + n := Nat.add_pos_left S.hm n
  have hadd := Finset.card_union_add_card_inter v.1 v.2
  omega

theorem isACL_existsUnique_dup {v : Finset (Fin (m + n)) × Finset (Fin (m + n))}
    (hACL : IsACL S v) : ∃! d : Fin (m + n), d ∈ v.1 ∩ v.2 := by
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (isACL_card_inter S hACL)
  refine ⟨d, hd ▸ Finset.mem_singleton_self d, fun d' hd' => ?_⟩
  rw [hd, Finset.mem_singleton] at hd'
  exact hd'

/-- The unique duplicated label `d ∈ v.1 ∩ v.2` of an ACL vertex `v`. -/
noncomputable def aclDup {v : Finset (Fin (m + n)) × Finset (Fin (m + n))}
    (hACL : IsACL S v) : Fin (m + n) :=
  Classical.choose (isACL_existsUnique_dup S hACL).exists

theorem aclDup_mem_left {v : Finset (Fin (m + n)) × Finset (Fin (m + n))}
    (hACL : IsACL S v) : aclDup S hACL ∈ v.1 :=
  (Finset.mem_inter.mp (Classical.choose_spec (isACL_existsUnique_dup S hACL).exists)).1

theorem aclDup_mem_right {v : Finset (Fin (m + n)) × Finset (Fin (m + n))}
    (hACL : IsACL S v) : aclDup S hACL ∈ v.2 :=
  (Finset.mem_inter.mp (Classical.choose_spec (isACL_existsUnique_dup S hACL).exists)).2

theorem eq_aclDup_of_mem_inter {v : Finset (Fin (m + n)) × Finset (Fin (m + n))}
    (hACL : IsACL S v) {d : Fin (m + n)} (hd1 : d ∈ v.1) (hd2 : d ∈ v.2) :
    d = aclDup S hACL :=
  (isACL_existsUnique_dup S hACL).unique (Finset.mem_inter.mpr ⟨hd1, hd2⟩)
    (Finset.mem_inter.mpr ⟨aclDup_mem_left S hACL, aclDup_mem_right S hACL⟩)

theorem aclDup_ne_k₀ {v : Finset (Fin (m + n)) × Finset (Fin (m + n))}
    (hACL : IsACL S v) : aclDup S hACL ≠ k₀ S := by
  intro heq
  apply hACL.2.2.1
  rw [← heq]
  exact aclDup_mem_left S hACL

theorem isNode_valid₁ {v : Finset (Fin (m + n)) × Finset (Fin (m + n))}
    (hv : IsNode S v) : S.P₁.IsValidBasis v.1 :=
  hv.elim (fun h => h.1) (fun h => h.1)

theorem isNode_valid₂ {v : Finset (Fin (m + n)) × Finset (Fin (m + n))}
    (hv : IsNode S v) : S.P₂.IsValidBasis v.2 :=
  hv.elim (fun h => h.2.1) (fun h => h.2.1)

theorem isNode_card₁ {v : Finset (Fin (m + n)) × Finset (Fin (m + n))}
    (hv : IsNode S v) : v.1.card = m :=
  (isNode_valid₁ S hv).choose

theorem isNode_card₂ {v : Finset (Fin (m + n)) × Finset (Fin (m + n))}
    (hv : IsNode S v) : v.2.card = n :=
  (isNode_valid₂ S hv).choose

/-! ### Shapley permutation and edge orientation sign -/

open Classical in
/-- Raw label assignment for the half-edge `(v, side)` mapped via `finSumFinEquiv.symm`. -/
noncomputable def halfEdgeFun (v : Finset (Fin (m + n)) × Finset (Fin (m + n)))
    (side : Bool) : Fin (m + n) → Fin (m + n) :=
  fun q =>
    if hv : IsNode S v then
      match finSumFinEquiv.symm q with
      | Sum.inl r =>
        let ℓ := Polyhedron.sortedBasis v.1 (isNode_card₁ S hv) r
        if hACL : IsACL S v then
          if side = false ∧ ℓ = aclDup S hACL then k₀ S else ℓ
        else ℓ
      | Sum.inr s =>
        let ℓ := Polyhedron.sortedBasis v.2 (isNode_card₂ S hv) s
        if hACL : IsACL S v then
          if side = true ∧ ℓ = aclDup S hACL then k₀ S else ℓ
        else ℓ
    else q

theorem halfEdgeFun_injective (v : Finset (Fin (m + n)) × Finset (Fin (m + n))) (side : Bool) :
    Function.Injective (halfEdgeFun S v side) := by
  intro q₁ q₂ h
  by_cases hv : IsNode S v
  · simp only [halfEdgeFun, hv, ↓reduceDIte] at h
    have hinj := (finSumFinEquiv (m := m) (n := n)).symm.injective
    apply hinj
    cases hq₁ : finSumFinEquiv.symm q₁ with
    | inl r₁ =>
      cases hq₂ : finSumFinEquiv.symm q₂ with
      | inl r₂ =>
        rw [hq₁, hq₂] at h
        dsimp only at h
        congr 1
        by_cases hACL : IsACL S v
        · simp only [hACL, ↓reduceDIte] at h
          split_ifs at h with h1 h2
          · exact (Polyhedron.sortedBasis v.1 _).injective (h1.2.trans h2.2.symm)
          · exact absurd (h.symm ▸ Polyhedron.sortedBasis_mem _ _ r₂) hACL.2.2.1
          · exact absurd (h ▸ Polyhedron.sortedBasis_mem _ _ r₁) hACL.2.2.1
          · exact (Polyhedron.sortedBasis v.1 _).injective h
        · simp only [hACL, ↓reduceDIte] at h
          exact (Polyhedron.sortedBasis v.1 _).injective h
      | inr s₂ =>
        rw [hq₁, hq₂] at h
        dsimp only at h
        exfalso
        have hv' := hv
        rcases hv' with hCL | hACL
        · have hnot : ¬ IsACL S v := isCL_not_isACL S hCL
          simp only [hnot, ↓reduceDIte] at h
          have hmem₁ : Polyhedron.sortedBasis v.1 (isNode_card₁ S hv) r₁ ∈ v.1 :=
            Polyhedron.sortedBasis_mem _ _ _
          have hmem₂ : Polyhedron.sortedBasis v.2 (isNode_card₂ S hv) s₂ ∈ v.2 :=
            Polyhedron.sortedBasis_mem _ _ _
          exact Finset.disjoint_left.mp (isCL_disjoint S hCL) hmem₁ (h ▸ hmem₂)
        · simp only [hACL, ↓reduceDIte] at h
          split_ifs at h with h1 h2
          · cases side <;> simp at h1 h2
          · exact absurd (h.symm ▸ Polyhedron.sortedBasis_mem _ _ s₂) hACL.2.2.2.1
          · exact absurd (h ▸ Polyhedron.sortedBasis_mem _ _ r₁) hACL.2.2.1
          · have hdup := eq_aclDup_of_mem_inter S hACL
              (Polyhedron.sortedBasis_mem _ _ r₁) (h ▸ Polyhedron.sortedBasis_mem _ _ s₂)
            cases side <;> simp_all
    | inr s₁ =>
      cases hq₂ : finSumFinEquiv.symm q₂ with
      | inl r₂ =>
        rw [hq₁, hq₂] at h
        dsimp only at h
        exfalso
        have hv' := hv
        rcases hv' with hCL | hACL
        · have hnot : ¬ IsACL S v := isCL_not_isACL S hCL
          simp only [hnot, ↓reduceDIte] at h
          have hmem₁ : Polyhedron.sortedBasis v.2 (isNode_card₂ S hv) s₁ ∈ v.2 :=
            Polyhedron.sortedBasis_mem _ _ _
          have hmem₂ : Polyhedron.sortedBasis v.1 (isNode_card₁ S hv) r₂ ∈ v.1 :=
            Polyhedron.sortedBasis_mem _ _ _
          exact Finset.disjoint_left.mp (isCL_disjoint S hCL) (h ▸ hmem₂) hmem₁
        · simp only [hACL, ↓reduceDIte] at h
          split_ifs at h with h1 h2
          · cases side <;> simp at h1 h2
          · exact absurd (h.symm ▸ Polyhedron.sortedBasis_mem _ _ r₂) hACL.2.2.1
          · exact absurd (h ▸ Polyhedron.sortedBasis_mem _ _ s₁) hACL.2.2.2.1
          · have hdup := eq_aclDup_of_mem_inter S hACL
              (h ▸ Polyhedron.sortedBasis_mem _ _ r₂) (Polyhedron.sortedBasis_mem _ _ s₁)
            cases side <;> simp_all
      | inr s₂ =>
        rw [hq₁, hq₂] at h
        dsimp only at h
        congr 1
        by_cases hACL : IsACL S v
        · simp only [hACL, ↓reduceDIte] at h
          split_ifs at h with h1 h2
          · exact (Polyhedron.sortedBasis v.2 _).injective (h1.2.trans h2.2.symm)
          · exact absurd (h.symm ▸ Polyhedron.sortedBasis_mem _ _ s₂) hACL.2.2.2.1
          · exact absurd (h ▸ Polyhedron.sortedBasis_mem _ _ s₁) hACL.2.2.2.1
          · exact (Polyhedron.sortedBasis v.2 _).injective h
        · simp only [hACL, ↓reduceDIte] at h
          exact (Polyhedron.sortedBasis v.2 _).injective h
  · simpa [halfEdgeFun, hv] using h

/-- Permutation of labels at `(v, side)` as an element of `Equiv.Perm (Fin (m + n))`. -/
noncomputable def halfEdgePerm (v : Finset (Fin (m + n)) × Finset (Fin (m + n)))
    (side : Bool) : Equiv.Perm (Fin (m + n)) :=
  Equiv.ofBijective (halfEdgeFun S v side)
    (Finite.injective_iff_bijective.mp (halfEdgeFun_injective S v side))

/-- Scalar sign in `{-1, 0, +1}` of an element of an ordered field `K`. -/
def signOf (x : K) : ℤ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

omit [IsStrictOrderedRing K] in
theorem signOf_ne_zero {x : K} (hx : x ≠ 0) : signOf x = 1 ∨ signOf x = -1 := by
  rcases lt_trichotomy 0 x with h | rfl | h
  · left; simp [signOf, h]
  · exact absurd rfl hx
  · right; simp [signOf, not_lt.mpr h.le, h]

theorem signOf_mul_neg {x y : K} (hxy : x * y < 0) : signOf x = -signOf y := by
  rcases lt_trichotomy 0 x with hx | rfl | hx
  · have hy : y < 0 := by nlinarith
    simp [signOf, hx, hy, not_lt.mpr hy.le]
  · simp at hxy
  · have hy : 0 < y := by nlinarith
    simp [signOf, hx, hy, not_lt.mpr hx.le]

theorem signOf_neg_one_pow (k : ℕ) : signOf ((-1 : K) ^ k) = (-1 : ℤ) ^ k := by
  induction k with
  | zero => simp [signOf]
  | succ k ih =>
    rw [pow_succ, mul_neg_one, pow_succ, mul_neg_one, ← ih]
    rcases lt_trichotomy (0 : K) ((-1 : K) ^ k) with h | h | h
    · have hneg : (-1 : K) ^ k < 0 → False := fun h' => lt_irrefl (0 : K) (h.trans h')
      simp [signOf, h, not_lt.mpr h.le]
    · exfalso; exact absurd h.symm (pow_ne_zero k (by norm_num))
    · simp [signOf, h, not_lt.mpr h.le, neg_pos.mpr h]

open Classical in
/-- Shapley orientation sign of the half-edge `(v, side)` in `{-1, +1}` (or `0` off nodes). -/
noncomputable def halfEdgeSign (v : Finset (Fin (m + n)) × Finset (Fin (m + n)))
    (side : Bool) : ℤ :=
  if hv : IsNode S v then
    ((-1 : ℤ) ^ (m + n)) * (Equiv.Perm.sign (halfEdgePerm S v side) : ℤ) *
      signOf (S.P₁.basisMatrix v.1 (isNode_card₁ S hv)).det *
      signOf (S.P₂.basisMatrix v.2 (isNode_card₂ S hv)).det
  else 0

theorem halfEdgeSign_ne_zero {v : Finset (Fin (m + n)) × Finset (Fin (m + n))}
    (hv : IsNode S v) (side : Bool) :
    halfEdgeSign S v side = 1 ∨ halfEdgeSign S v side = -1 := by
  simp only [halfEdgeSign, hv, ↓reduceDIte]
  have h1 : ((-1 : ℤ) ^ (m + n)) = 1 ∨ ((-1 : ℤ) ^ (m + n)) = -1 := by
    rw [← Nat.div_add_mod (m + n) 2, pow_add, pow_mul]
    norm_num
    rcases Nat.mod_two_eq_zero_or_one (m + n) with hm | hm <;> simp [hm]
  have h2 : (Equiv.Perm.sign (halfEdgePerm S v side) : ℤ) = 1 ∨
      (Equiv.Perm.sign (halfEdgePerm S v side) : ℤ) = -1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (halfEdgePerm S v side)) with hp | hp <;>
      simp [hp]
  have h3 := signOf_ne_zero (isNode_valid₁ S hv).choose_spec.1
  have h4 := signOf_ne_zero (isNode_valid₂ S hv).choose_spec.1
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;>
    simp [h1, h2, h3, h4]

/-- Switching sides on an ACL vertex negates `halfEdgeSign`. -/
theorem halfEdgeSign_acl_flip {v : Finset (Fin (m + n)) × Finset (Fin (m + n))}
    (hACL : IsACL S v) :
    halfEdgeSign S v true = -halfEdgeSign S v false := by
  classical
  have hv : IsNode S v := Or.inr hACL
  obtain ⟨p, hp⟩ := (Polyhedron.mem_iff_exists_sortedBasis v.1 (isNode_card₁ S hv)
    (aclDup S hACL)).mp (aclDup_mem_left S hACL)
  obtain ⟨q, hq⟩ := (Polyhedron.mem_iff_exists_sortedBasis v.2 (isNode_card₂ S hv)
    (aclDup S hACL)).mp (aclDup_mem_right S hACL)
  let a : Fin (m + n) := finSumFinEquiv (Sum.inl p)
  let b : Fin (m + n) := finSumFinEquiv (Sum.inr q)
  have hab : a ≠ b := by
    intro h
    have := finSumFinEquiv.injective h
    simp at this
  have hperm : halfEdgePerm S v true =
      (Equiv.swap a b).trans (halfEdgePerm S v false) := by
    ext x
    simp only [halfEdgePerm, Equiv.coe_trans, Function.comp_apply, Equiv.coe_ofBijective]
    by_cases hxa : x = a
    · subst hxa
      simp [a, b, halfEdgeFun, hv, hACL, hp, hq]
    · by_cases hxb : x = b
      · subst hxb
        simp [a, b, halfEdgeFun, hv, hACL, hp, hq]
      · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
        simp only [halfEdgeFun, hv, ↓reduceDIte, hACL]
        cases hx : finSumFinEquiv.symm x with
        | inl r =>
          have hrp : r ≠ p := by
            intro heq
            apply hxa
            apply finSumFinEquiv.symm.injective
            simp [a, hx, heq]
          have hne : Polyhedron.sortedBasis v.1 (isNode_card₁ S hv) r ≠ aclDup S hACL := by
            intro heq
            exact hrp ((Polyhedron.sortedBasis v.1 _).injective (heq.trans hp.symm))
          simp [hne]
        | inr s =>
          have hsq : s ≠ q := by
            intro heq
            apply hxb
            apply finSumFinEquiv.symm.injective
            simp [b, hx, heq]
          have hne : Polyhedron.sortedBasis v.2 (isNode_card₂ S hv) s ≠ aclDup S hACL := by
            intro heq
            exact hsq ((Polyhedron.sortedBasis v.2 _).injective (heq.trans hq.symm))
          simp [hne]
  have hsgn : (Equiv.Perm.sign (halfEdgePerm S v true) : ℤ) =
      -(Equiv.Perm.sign (halfEdgePerm S v false) : ℤ) := by
    rw [hperm, Equiv.Perm.sign_trans, Equiv.Perm.sign_swap hab]
    simp
  simp only [halfEdgeSign, hv, ↓reduceDIte, hsgn]
  ring

/-! ### Pivoting along active half-edges -/

/-- Whether `(v, side)` is an active half-edge of node `v`: on ACL nodes both sides are active,
while on CL nodes only the side holding `k₀` is active. -/
def IsActiveHalfEdge (v : Finset (Fin (m + n)) × Finset (Fin (m + n))) (side : Bool) : Prop :=
  IsACL S v ∨ (IsCL S v ∧ decide (k₀ S ∈ v.2) = side)

open Classical in
/-- Label dropped by leaving node `v` along active half-edge `(v, _side)`. -/
noncomputable def dropLabel (v : Finset (Fin (m + n)) × Finset (Fin (m + n)))
    (_side : Bool) : Fin (m + n) :=
  if hACL : IsACL S v then aclDup S hACL else k₀ S

theorem dropLabel_mem_left {v : Finset (Fin (m + n)) × Finset (Fin (m + n))}
    (hact : IsActiveHalfEdge S v false) : dropLabel S v false ∈ v.1 := by
  rcases hact with hACL | ⟨hCL, hside⟩
  · simp [dropLabel, hACL, aclDup_mem_left]
  · have hnot : ¬ IsACL S v := isCL_not_isACL S hCL
    simp only [dropLabel, hnot, ↓reduceDIte]
    have hnot2 : k₀ S ∉ v.2 := by simpa using hside
    have hmem : k₀ S ∈ v.1 ∪ v.2 := by rw [hCL.2.2]; exact Finset.mem_univ _
    exact (Finset.mem_union.mp hmem).resolve_right hnot2

theorem dropLabel_mem_right {v : Finset (Fin (m + n)) × Finset (Fin (m + n))}
    (hact : IsActiveHalfEdge S v true) : dropLabel S v true ∈ v.2 := by
  rcases hact with hACL | ⟨hCL, hside⟩
  · simp [dropLabel, hACL, aclDup_mem_right]
  · have hnot : ¬ IsACL S v := isCL_not_isACL S hCL
    simp only [dropLabel, hnot, ↓reduceDIte]
    simpa using hside

open Classical in
/-- Pivot neighbor obtained from `v` by pivoting along `(v, side)` when active; `v` otherwise. -/
noncomputable def pivotNeighbor (v : Finset (Fin (m + n)) × Finset (Fin (m + n)))
    (side : Bool) : Finset (Fin (m + n)) × Finset (Fin (m + n)) :=
  if side = false then
    if h : IsActiveHalfEdge S v false then
      let hv₁ := (isNode_valid₁ S (h.elim Or.inr fun hc => Or.inl hc.1))
      let ℓ := dropLabel S v false
      let ℓ' := pivotLabel S.nd₁ S.bnd₁ hv₁ (dropLabel_mem_left S h)
      ((v.1.erase ℓ) ∪ {ℓ'}, v.2)
    else v
  else
    if h : IsActiveHalfEdge S v true then
      let hv₂ := (isNode_valid₂ S (h.elim Or.inr fun hc => Or.inl hc.1))
      let ℓ := dropLabel S v true
      let ℓ' := pivotLabel S.nd₂ S.bnd₂ hv₂ (dropLabel_mem_right S h)
      (v.1, (v.2.erase ℓ) ∪ {ℓ'})
    else v

theorem pivotNeighbor_left_spec {v : Finset (Fin (m + n)) × Finset (Fin (m + n))}
    (hact : IsActiveHalfEdge S v false) :
    let v' := pivotNeighbor S v false
    v' ≠ v ∧ IsActiveHalfEdge S v' false ∧
      pivotNeighbor S v' false = v ∧ halfEdgeSign S v' false = -halfEdgeSign S v false := by
  classical
  have hv : IsNode S v := hact.elim Or.inr fun h => Or.inl h.1
  have hv₁ := isNode_valid₁ S hv
  have hv₂ := isNode_valid₂ S hv
  set ℓ := dropLabel S v false
  have hℓ : ℓ ∈ v.1 := dropLabel_mem_left S hact
  set ℓ' := pivotLabel S.nd₁ S.bnd₁ hv₁ hℓ
  have hℓ'_not : ℓ' ∉ v.1 := pivotLabel_notMem S.nd₁ S.bnd₁ hv₁ hℓ
  have hV₁' := pivotLabel_valid S.nd₁ S.bnd₁ hv₁ hℓ
  have hB₁' : ((v.1.erase ℓ) ∪ {ℓ'}).card = m := hV₁'.choose
  set v' := ((v.1.erase ℓ) ∪ {ℓ'}, v.2)
  have hv'_def : pivotNeighbor S v false = v' := by
    simp [pivotNeighbor, hact, v', ℓ, ℓ']
  rw [hv'_def]
  have hne : v' ≠ v := by
    intro heq
    have hv1 : (v.1.erase ℓ) ∪ {ℓ'} = v.1 := congrArg Prod.fst heq
    apply hℓ'_not
    rw [← hv1]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self ℓ')
  have hk₀_not_v2 : k₀ S ∉ v.2 := by
    rcases hact with hACL | ⟨_, hside⟩
    · exact hACL.2.2.2.1
    · simpa using hside
  have hcov : v.1.erase ℓ ∪ v.2 = Finset.univ.erase (k₀ S) := by
    rcases hact with hACL | ⟨hCL, hside⟩
    · have hℓ_dup : ℓ = aclDup S hACL := by simp [ℓ, dropLabel, hACL]
      have hℓ_v2 : ℓ ∈ v.2 := hℓ_dup ▸ aclDup_mem_right S hACL
      ext x
      simp only [Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro (⟨_, hx1⟩ | hx2)
        · have hx := hACL.2.2.2.2 ▸ Finset.mem_union_left v.2 hx1
          exact (Finset.mem_erase.mp hx).1 |> fun h => ⟨h, Finset.mem_univ x⟩
        · have hx := hACL.2.2.2.2 ▸ Finset.mem_union_right v.1 hx2
          exact (Finset.mem_erase.mp hx).1 |> fun h => ⟨h, Finset.mem_univ x⟩
      · rintro ⟨hxne, _⟩
        have hx : x ∈ v.1 ∪ v.2 := by
          rw [hACL.2.2.2.2]; exact Finset.mem_erase.mpr ⟨hxne, Finset.mem_univ x⟩
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · by_cases hxℓ : x = ℓ
          · exact Or.inr (hxℓ ▸ hℓ_v2)
          · exact Or.inl ⟨hxℓ, hx1⟩
        · exact Or.inr hx2
    · have hnot : ¬ IsACL S v := isCL_not_isACL S hCL
      have hℓ_eq : ℓ = k₀ S := by simp [ℓ, dropLabel, hnot]
      ext x
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro (⟨hxne, _⟩ | hx2)
        · exact hℓ_eq ▸ hxne
        · exact fun h => hk₀_not_v2 (h ▸ hx2)
      · intro hxne
        have hx : x ∈ v.1 ∪ v.2 := by rw [hCL.2.2]; exact Finset.mem_univ x
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · exact Or.inl ⟨hℓ_eq ▸ hxne, hx1⟩
        · exact Or.inr hx2
  have hv'_node_act : IsActiveHalfEdge S v' false ∧
      (IsCL S v' ↔ ℓ' = k₀ S) ∧
      (∀ hACL' : IsACL S v', aclDup S hACL' = ℓ') := by
    by_cases hℓ'k₀ : ℓ' = k₀ S
    · have hCL' : IsCL S v' := by
        refine ⟨hV₁', hv₂, ?_⟩
        ext x
        simp only [v', Finset.mem_union, Finset.mem_singleton, Finset.mem_univ, iff_true]
        by_cases hxk₀ : x = k₀ S
        · left; right; exact hxk₀.trans hℓ'k₀.symm
        · have hx : x ∈ v.1.erase ℓ ∪ v.2 := by
            rw [hcov]
            exact Finset.mem_erase.mpr ⟨hxk₀, Finset.mem_univ x⟩
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · left; left; exact hx1
          · right; exact hx2
      have hact' : IsActiveHalfEdge S v' false := by
        right
        refine ⟨hCL', ?_⟩
        simpa [v'] using hk₀_not_v2
      exact ⟨hact', ⟨fun _ => hℓ'k₀, fun _ => hCL'⟩,
        fun hACL' => absurd hACL' (isCL_not_isACL S hCL')⟩
    · have hk₀_not_v1' : k₀ S ∉ (v.1.erase ℓ) ∪ {ℓ'} := by
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, not_or]
        refine ⟨fun ⟨hne, hmem⟩ => ?_, fun h => hℓ'k₀ h.symm⟩
        rcases hact with hACL | ⟨hCL, _⟩
        · exact hACL.2.2.1 hmem
        · have hnot : ¬ IsACL S v := isCL_not_isACL S hCL
          apply hne
          simp [ℓ, dropLabel, hnot]
      have hℓ'_v2 : ℓ' ∈ v.2 := by
        have hmem : ℓ' ∈ Finset.univ.erase (k₀ S) :=
          Finset.mem_erase.mpr ⟨hℓ'k₀, Finset.mem_univ _⟩
        rw [← hcov] at hmem
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact absurd (Finset.erase_subset ℓ v.1 h1) hℓ'_not
        · exact h2
      have hACL' : IsACL S v' := by
        refine ⟨hV₁', hv₂, hk₀_not_v1', hk₀_not_v2, ?_⟩
        ext x
        simp only [v', Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ((hx1 | rfl) | hx2)
          · exact hcov ▸ Finset.mem_union_left v.2 hx1
          · exact hcov ▸ Finset.mem_union_right (v.1.erase ℓ) hℓ'_v2
          · exact hcov ▸ Finset.mem_union_right (v.1.erase ℓ) hx2
        · intro hx
          rw [← hcov] at hx
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · exact Or.inl (Or.inl hx1)
          · exact Or.inr hx2
      have hdup' : aclDup S hACL' = ℓ' := by
        refine (eq_aclDup_of_mem_inter S hACL' ?_ hℓ'_v2).symm
        exact Finset.mem_union_right _ (Finset.mem_singleton_self ℓ')
      exact ⟨Or.inl hACL',
        ⟨fun hCL' => absurd hACL' (isCL_not_isACL S hCL'), fun h => absurd h hℓ'k₀⟩,
        fun hACL'' => by convert hdup'⟩
  obtain ⟨hact', hcl_iff, hdup_eq⟩ := hv'_node_act
  have hv' : IsNode S v' := hact'.elim Or.inr fun h => Or.inl h.1
  have hinv := pivot_involutive S.nd₁ S.bnd₁ hv₁ hℓ
  have hpivot_back : pivotNeighbor S v' false = v := by
    simp only [pivotNeighbor, ↓reduceIte, ↓reduceDIte, hact']
    have hdrop' : dropLabel S v' false = ℓ' := by
      by_cases hACL' : IsACL S v'
      · simp [dropLabel, hACL', hdup_eq hACL']
      · have hCL' : IsCL S v' := hv'.elim id fun h => absurd h hACL'
        have hℓ'k₀ : ℓ' = k₀ S := hcl_iff.mp hCL'
        simp [dropLabel, hACL', hℓ'k₀]
    have hback_label : pivotLabel S.nd₁ S.bnd₁ (isNode_valid₁ S hv')
        (dropLabel_mem_left S hact') = ℓ := by
      convert hinv.1 using 2
    rw [Prod.ext_iff]
    refine ⟨?_, rfl⟩
    rw [hback_label, hdrop']
    exact hinv.2
  have hB₁ : v.1.card = m := isNode_card₁ S hv
  have hB₁'_card : v'.1.card = m := isNode_card₁ S hv'
  let p := ((Polyhedron.mem_iff_exists_sortedBasis v.1 hB₁ ℓ).mp hℓ).choose
  have hp : Polyhedron.sortedBasis v.1 hB₁ p = ℓ :=
    ((Polyhedron.mem_iff_exists_sortedBasis v.1 hB₁ ℓ).mp hℓ).choose_spec
  obtain ⟨hB₁'', τ, hτ⟩ := exists_perm_updateRow_sortedBasis hB₁ hℓ hℓ'_not hp
  have hdet_neg := pivotLabel_det_mul_neg S.nd₁ S.bnd₁ hv₁ hℓ τ (by
    intro r
    convert hτ r using 2)
  let e := (finSumFinEquiv (m := m) (n := n)).symm
  have hperm_rel : halfEdgePerm S v false =
      ((e.trans (τ.sumCongr (Equiv.refl (Fin n)))).trans e.symm).trans
        (halfEdgePerm S v' false) := by
    refine Equiv.ext fun q => ?_
    simp only [halfEdgePerm, Equiv.coe_trans, Function.comp_apply, Equiv.coe_ofBijective,
      e, Equiv.symm_symm]
    simp only [halfEdgeFun, hv, hv', ↓reduceDIte, Equiv.symm_apply_apply]
    cases hq : finSumFinEquiv.symm q with
    | inl r =>
      simp only [Equiv.sumCongr_apply, Sum.map_inl]
      have hsub : Polyhedron.sortedBasis v'.1 (isNode_card₁ S hv') (τ r) =
          Function.update (Polyhedron.sortedBasis v.1 hB₁) p ℓ' r := by
        convert hτ r using 2
      rw [hsub]
      by_cases hrp : r = p
      · subst hrp
        simp only [Function.update_self]
        trans (k₀ S)
        · by_cases hACL : IsACL S v
          · have hℓ_dup :
                Polyhedron.sortedBasis v.1 (isNode_card₁ S hv) p = aclDup S hACL := by
              convert hp using 2; simp [ℓ, dropLabel, hACL]
            simp [hACL, hℓ_dup]
          · have hℓ_k₀ : Polyhedron.sortedBasis v.1 (isNode_card₁ S hv) p = k₀ S := by
              convert hp using 2; simp [ℓ, dropLabel, hACL]
            simp [hACL, hℓ_k₀]
        · symm
          by_cases hACL' : IsACL S v'
          · simp [hACL', hdup_eq hACL']
          · have hCL' : IsCL S v' := hv'.elim id fun h => absurd h hACL'
            simp [hACL', hcl_iff.mp hCL']
      · simp only [Function.update_of_ne hrp]
        set val := Polyhedron.sortedBasis v.1 (isNode_card₁ S hv) r
        have hval_ne_ℓ : val ≠ ℓ := by
          intro h; apply hrp; exact (Polyhedron.sortedBasis v.1 _).injective (h.trans hp.symm)
        have hval_ne_ℓ' : val ≠ ℓ' := by
          intro h; apply hℓ'_not; rw [← h]; exact Polyhedron.sortedBasis_mem _ _ _
        trans val
        · by_cases hACL : IsACL S v
          · have hneq : val ≠ aclDup S hACL := by
              intro h; apply hval_ne_ℓ; simp [h, ℓ, dropLabel, hACL]
            simp [hACL, hneq]
          · simp [hACL]
        · symm
          by_cases hACL' : IsACL S v'
          · have hneq : val ≠ aclDup S hACL' := by rw [hdup_eq hACL']; exact hval_ne_ℓ'
            simp [hACL', hneq]
          · simp [hACL']
    | inr s =>
      simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply, v']
      by_cases hACL : IsACL S v <;> by_cases hACL' : IsACL S v' <;>
        simp [hACL]
  have hsgn_perm : (Equiv.Perm.sign (halfEdgePerm S v false) : ℤ) =
      (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign (halfEdgePerm S v' false) : ℤ) := by
    rw [hperm_rel, Equiv.Perm.sign_trans, Equiv.Perm.sign_trans_trans_symm,
      Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_refl, mul_one, Units.val_mul]
    ring
  have hsgn_det₁ : (Equiv.Perm.sign τ : ℤ) *
      signOf (S.P₁.basisMatrix v'.1 (isNode_card₁ S hv')).det =
      -signOf (S.P₁.basisMatrix v.1 (isNode_card₁ S hv)).det := by
    have hmul_k : ((Equiv.Perm.sign τ : K) *
        (S.P₁.basisMatrix v'.1 (isNode_card₁ S hv')).det) *
        (S.P₁.basisMatrix v.1 (isNode_card₁ S hv)).det < 0 := by
      convert hdet_neg using 2
    have hmul_sgn := signOf_mul_neg hmul_k
    have hperm_sgn : signOf ((Equiv.Perm.sign τ : K) *
        (S.P₁.basisMatrix v'.1 (isNode_card₁ S hv')).det) =
        (Equiv.Perm.sign τ : ℤ) *
          signOf (S.P₁.basisMatrix v'.1 (isNode_card₁ S hv')).det := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hτ1 | hτ1 <;> rw [hτ1]
      · simp [signOf]
      · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
          signOf, neg_pos, neg_lt_zero]
        split_ifs <;> linarith
    rw [← hperm_sgn, hmul_sgn]
  have hsgn_edge : halfEdgeSign S v' false = -halfEdgeSign S v false := by
    simp only [halfEdgeSign, hv, hv', ↓reduceDIte]
    have hτsq : (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hτ1 | hτ1 <;> simp [hτ1]
    calc ((-1 : ℤ) ^ (m + n)) * (Equiv.Perm.sign (halfEdgePerm S v' false) : ℤ) *
          signOf (S.P₁.basisMatrix v'.1 (isNode_card₁ S hv')).det *
          signOf (S.P₂.basisMatrix v'.2 (isNode_card₂ S hv')).det
        = ((-1 : ℤ) ^ (m + n)) * ((Equiv.Perm.sign τ : ℤ) *
            (Equiv.Perm.sign (halfEdgePerm S v' false) : ℤ)) *
            ((Equiv.Perm.sign τ : ℤ) *
              signOf (S.P₁.basisMatrix v'.1 (isNode_card₁ S hv')).det) *
            signOf (S.P₂.basisMatrix v'.2 (isNode_card₂ S hv')).det := by
          calc ((-1 : ℤ) ^ (m + n)) * (Equiv.Perm.sign (halfEdgePerm S v' false) : ℤ) *
                signOf (S.P₁.basisMatrix v'.1 (isNode_card₁ S hv')).det *
                signOf (S.P₂.basisMatrix v'.2 (isNode_card₂ S hv')).det
              = ((-1 : ℤ) ^ (m + n)) * (Equiv.Perm.sign (halfEdgePerm S v' false) : ℤ) *
                  signOf (S.P₁.basisMatrix v'.1 (isNode_card₁ S hv')).det *
                  signOf (S.P₂.basisMatrix v'.2 (isNode_card₂ S hv')).det *
                  ((Equiv.Perm.sign τ : ℤ) *
                    (Equiv.Perm.sign τ : ℤ)) := by rw [hτsq, mul_one]
            _ = _ := by ring
      _ = -(((-1 : ℤ) ^ (m + n)) * (Equiv.Perm.sign (halfEdgePerm S v false) : ℤ) *
            signOf (S.P₁.basisMatrix v.1 (isNode_card₁ S hv)).det *
            signOf (S.P₂.basisMatrix v.2 (isNode_card₂ S hv)).det) := by
          rw [← hsgn_perm, hsgn_det₁]
          dsimp only [v']
          ring
  exact ⟨hne, hact', hpivot_back, hsgn_edge⟩

theorem pivotNeighbor_right_spec {v : Finset (Fin (m + n)) × Finset (Fin (m + n))}
    (hact : IsActiveHalfEdge S v true) :
    let v' := pivotNeighbor S v true
    v' ≠ v ∧ IsActiveHalfEdge S v' true ∧
      pivotNeighbor S v' true = v ∧ halfEdgeSign S v' true = -halfEdgeSign S v true := by
  classical
  have hv : IsNode S v := hact.elim Or.inr fun h => Or.inl h.1
  have hv₁ := isNode_valid₁ S hv
  have hv₂ := isNode_valid₂ S hv
  set ℓ := dropLabel S v true
  have hℓ : ℓ ∈ v.2 := dropLabel_mem_right S hact
  set ℓ' := pivotLabel S.nd₂ S.bnd₂ hv₂ hℓ
  have hℓ'_not : ℓ' ∉ v.2 := pivotLabel_notMem S.nd₂ S.bnd₂ hv₂ hℓ
  have hV₂' := pivotLabel_valid S.nd₂ S.bnd₂ hv₂ hℓ
  set v' := (v.1, (v.2.erase ℓ) ∪ {ℓ'})
  have hv'_def : pivotNeighbor S v true = v' := by
    simp [pivotNeighbor, hact, v', ℓ, ℓ']
  rw [hv'_def]
  have hne : v' ≠ v := by
    intro heq
    have hv2 : (v.2.erase ℓ) ∪ {ℓ'} = v.2 := congrArg Prod.snd heq
    apply hℓ'_not
    rw [← hv2]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self ℓ')
  have hk₀_not_v1 : k₀ S ∉ v.1 := by
    rcases hact with hACL | ⟨hCL, hside⟩
    · exact hACL.2.2.1
    · have hk2 : k₀ S ∈ v.2 := by simpa using hside
      exact Finset.disjoint_right.mp (isCL_disjoint S hCL) hk2
  have hcov : v.1 ∪ v.2.erase ℓ = Finset.univ.erase (k₀ S) := by
    rcases hact with hACL | ⟨hCL, hside⟩
    · have hℓ_dup : ℓ = aclDup S hACL := by simp [ℓ, dropLabel, hACL]
      have hℓ_v1 : ℓ ∈ v.1 := hℓ_dup ▸ aclDup_mem_left S hACL
      ext x
      simp only [Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro (hx1 | ⟨_, hx2⟩)
        · have hx := hACL.2.2.2.2 ▸ Finset.mem_union_left v.2 hx1
          exact (Finset.mem_erase.mp hx).1 |> fun h => ⟨h, Finset.mem_univ x⟩
        · have hx := hACL.2.2.2.2 ▸ Finset.mem_union_right v.1 hx2
          exact (Finset.mem_erase.mp hx).1 |> fun h => ⟨h, Finset.mem_univ x⟩
      · rintro ⟨hxne, _⟩
        have hx : x ∈ v.1 ∪ v.2 := by
          rw [hACL.2.2.2.2]; exact Finset.mem_erase.mpr ⟨hxne, Finset.mem_univ x⟩
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · exact Or.inl hx1
        · by_cases hxℓ : x = ℓ
          · exact Or.inl (hxℓ ▸ hℓ_v1)
          · exact Or.inr ⟨hxℓ, hx2⟩
    · have hnot : ¬ IsACL S v := isCL_not_isACL S hCL
      have hℓ_eq : ℓ = k₀ S := by simp [ℓ, dropLabel, hnot]
      ext x
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro (hx1 | ⟨hxne, _⟩)
        · exact fun h => hk₀_not_v1 (h ▸ hx1)
        · exact hℓ_eq ▸ hxne
      · intro hxne
        have hx : x ∈ v.1 ∪ v.2 := by rw [hCL.2.2]; exact Finset.mem_univ x
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · exact Or.inl hx1
        · exact Or.inr ⟨hℓ_eq ▸ hxne, hx2⟩
  have hv'_node_act : IsActiveHalfEdge S v' true ∧
      (IsCL S v' ↔ ℓ' = k₀ S) ∧
      (∀ hACL' : IsACL S v', aclDup S hACL' = ℓ') := by
    by_cases hℓ'k₀ : ℓ' = k₀ S
    · have hCL' : IsCL S v' := by
        refine ⟨hv₁, hV₂', ?_⟩
        ext x
        simp only [v', Finset.mem_union, Finset.mem_singleton, Finset.mem_univ, iff_true]
        by_cases hxk₀ : x = k₀ S
        · right; right; exact hxk₀.trans hℓ'k₀.symm
        · have hx : x ∈ v.1 ∪ v.2.erase ℓ := by
            rw [hcov]
            exact Finset.mem_erase.mpr ⟨hxk₀, Finset.mem_univ x⟩
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · left; exact hx1
          · right; left; exact hx2
      have hact' : IsActiveHalfEdge S v' true := by
        right
        refine ⟨hCL', ?_⟩
        simp [v', hℓ'k₀]
      exact ⟨hact', ⟨fun _ => hℓ'k₀, fun _ => hCL'⟩,
        fun hACL' => absurd hACL' (isCL_not_isACL S hCL')⟩
    · have hk₀_not_v2' : k₀ S ∉ (v.2.erase ℓ) ∪ {ℓ'} := by
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, not_or]
        refine ⟨fun ⟨hne, hmem⟩ => ?_, fun h => hℓ'k₀ h.symm⟩
        rcases hact with hACL | ⟨hCL, _⟩
        · exact hACL.2.2.2.1 hmem
        · have hnot : ¬ IsACL S v := isCL_not_isACL S hCL
          apply hne
          simp [ℓ, dropLabel, hnot]
      have hℓ'_v1 : ℓ' ∈ v.1 := by
        have hmem : ℓ' ∈ Finset.univ.erase (k₀ S) :=
          Finset.mem_erase.mpr ⟨hℓ'k₀, Finset.mem_univ _⟩
        rw [← hcov] at hmem
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact h1
        · exact absurd (Finset.erase_subset ℓ v.2 h2) hℓ'_not
      have hACL' : IsACL S v' := by
        refine ⟨hv₁, hV₂', hk₀_not_v1, hk₀_not_v2', ?_⟩
        ext x
        simp only [v', Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro (hx1 | hx2 | rfl)
          · exact hcov ▸ Finset.mem_union_left (v.2.erase ℓ) hx1
          · exact hcov ▸ Finset.mem_union_right v.1 hx2
          · exact hcov ▸ Finset.mem_union_left (v.2.erase ℓ) hℓ'_v1
        · intro hx
          rw [← hcov] at hx
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · exact Or.inl hx1
          · exact Or.inr (Or.inl hx2)
      have hdup' : aclDup S hACL' = ℓ' := by
        refine (eq_aclDup_of_mem_inter S hACL' hℓ'_v1 ?_).symm
        exact Finset.mem_union_right _ (Finset.mem_singleton_self ℓ')
      exact ⟨Or.inl hACL',
        ⟨fun hCL' => absurd hACL' (isCL_not_isACL S hCL'), fun h => absurd h hℓ'k₀⟩,
        fun hACL'' => by convert hdup'⟩
  obtain ⟨hact', hcl_iff, hdup_eq⟩ := hv'_node_act
  have hv' : IsNode S v' := hact'.elim Or.inr fun h => Or.inl h.1
  have hinv := pivot_involutive S.nd₂ S.bnd₂ hv₂ hℓ
  have hpivot_back : pivotNeighbor S v' true = v := by
    simp only [pivotNeighbor, Bool.true_eq_false, ↓reduceIte, ↓reduceDIte, hact']
    have hdrop' : dropLabel S v' true = ℓ' := by
      by_cases hACL' : IsACL S v'
      · simp [dropLabel, hACL', hdup_eq hACL']
      · have hCL' : IsCL S v' := hv'.elim id fun h => absurd h hACL'
        have hℓ'k₀ : ℓ' = k₀ S := hcl_iff.mp hCL'
        simp [dropLabel, hACL', hℓ'k₀]
    have hback_label : pivotLabel S.nd₂ S.bnd₂ (isNode_valid₂ S hv')
        (dropLabel_mem_right S hact') = ℓ := by
      convert hinv.1 using 2
    rw [Prod.ext_iff]
    refine ⟨rfl, ?_⟩
    rw [hback_label, hdrop']
    exact hinv.2
  have hB₂ : v.2.card = n := isNode_card₂ S hv
  let p := ((Polyhedron.mem_iff_exists_sortedBasis v.2 hB₂ ℓ).mp hℓ).choose
  have hp : Polyhedron.sortedBasis v.2 hB₂ p = ℓ :=
    ((Polyhedron.mem_iff_exists_sortedBasis v.2 hB₂ ℓ).mp hℓ).choose_spec
  obtain ⟨hB₂'', τ, hτ⟩ := exists_perm_updateRow_sortedBasis hB₂ hℓ hℓ'_not hp
  have hdet_neg := pivotLabel_det_mul_neg S.nd₂ S.bnd₂ hv₂ hℓ τ (by
    intro r
    convert hτ r using 2)
  let e := (finSumFinEquiv (m := m) (n := n)).symm
  have hperm_rel : halfEdgePerm S v true =
      ((e.trans ((Equiv.refl (Fin m)).sumCongr τ)).trans e.symm).trans
        (halfEdgePerm S v' true) := by
    refine Equiv.ext fun q => ?_
    simp only [halfEdgePerm, Equiv.coe_trans, Function.comp_apply, Equiv.coe_ofBijective,
      e, Equiv.symm_symm]
    simp only [halfEdgeFun, hv, hv', ↓reduceDIte, Equiv.symm_apply_apply]
    cases hq : finSumFinEquiv.symm q with
    | inl r =>
      simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply, v']
      by_cases hACL : IsACL S v <;> by_cases hACL' : IsACL S v' <;>
        simp [hACL]
    | inr s =>
      simp only [Equiv.sumCongr_apply, Sum.map_inr]
      have hsub : Polyhedron.sortedBasis v'.2 (isNode_card₂ S hv') (τ s) =
          Function.update (Polyhedron.sortedBasis v.2 hB₂) p ℓ' s := by
        convert hτ s using 2
      rw [hsub]
      by_cases hsp : s = p
      · subst hsp
        simp only [Function.update_self]
        trans (k₀ S)
        · by_cases hACL : IsACL S v
          · have hℓ_dup :
                Polyhedron.sortedBasis v.2 (isNode_card₂ S hv) p = aclDup S hACL := by
              convert hp using 2; simp [ℓ, dropLabel, hACL]
            simp [hACL, hℓ_dup]
          · have hℓ_k₀ : Polyhedron.sortedBasis v.2 (isNode_card₂ S hv) p = k₀ S := by
              convert hp using 2; simp [ℓ, dropLabel, hACL]
            simp [hACL, hℓ_k₀]
        · symm
          by_cases hACL' : IsACL S v'
          · simp [hACL', hdup_eq hACL']
          · have hCL' : IsCL S v' := hv'.elim id fun h => absurd h hACL'
            simp [hACL', hcl_iff.mp hCL']
      · simp only [Function.update_of_ne hsp]
        set val := Polyhedron.sortedBasis v.2 (isNode_card₂ S hv) s
        have hval_ne_ℓ : val ≠ ℓ := by
          intro h; apply hsp; exact (Polyhedron.sortedBasis v.2 _).injective (h.trans hp.symm)
        have hval_ne_ℓ' : val ≠ ℓ' := by
          intro h; apply hℓ'_not; rw [← h]; exact Polyhedron.sortedBasis_mem _ _ _
        trans val
        · by_cases hACL : IsACL S v
          · have hneq : val ≠ aclDup S hACL := by
              intro h; apply hval_ne_ℓ; simp [h, ℓ, dropLabel, hACL]
            simp [hACL, hneq]
          · simp [hACL]
        · symm
          by_cases hACL' : IsACL S v'
          · have hneq : val ≠ aclDup S hACL' := by rw [hdup_eq hACL']; exact hval_ne_ℓ'
            simp [hACL', hneq]
          · simp [hACL']
  have hsgn_perm : (Equiv.Perm.sign (halfEdgePerm S v true) : ℤ) =
      (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign (halfEdgePerm S v' true) : ℤ) := by
    rw [hperm_rel, Equiv.Perm.sign_trans, Equiv.Perm.sign_trans_trans_symm,
      Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_refl, one_mul, Units.val_mul]
    ring
  have hsgn_det₂ : (Equiv.Perm.sign τ : ℤ) *
      signOf (S.P₂.basisMatrix v'.2 (isNode_card₂ S hv')).det =
      -signOf (S.P₂.basisMatrix v.2 (isNode_card₂ S hv)).det := by
    have hmul_k : ((Equiv.Perm.sign τ : K) *
        (S.P₂.basisMatrix v'.2 (isNode_card₂ S hv')).det) *
        (S.P₂.basisMatrix v.2 (isNode_card₂ S hv)).det < 0 := by
      convert hdet_neg using 2
    have hmul_sgn := signOf_mul_neg hmul_k
    have hperm_sgn : signOf ((Equiv.Perm.sign τ : K) *
        (S.P₂.basisMatrix v'.2 (isNode_card₂ S hv')).det) =
        (Equiv.Perm.sign τ : ℤ) *
          signOf (S.P₂.basisMatrix v'.2 (isNode_card₂ S hv')).det := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hτ1 | hτ1 <;> rw [hτ1]
      · simp [signOf]
      · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
          signOf, neg_pos, neg_lt_zero]
        split_ifs <;> linarith
    rw [← hperm_sgn, hmul_sgn]
  have hsgn_edge : halfEdgeSign S v' true = -halfEdgeSign S v true := by
    simp only [halfEdgeSign, hv, hv', ↓reduceDIte]
    have hτsq : (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hτ1 | hτ1 <;> simp [hτ1]
    calc ((-1 : ℤ) ^ (m + n)) * (Equiv.Perm.sign (halfEdgePerm S v' true) : ℤ) *
          signOf (S.P₁.basisMatrix v'.1 (isNode_card₁ S hv')).det *
          signOf (S.P₂.basisMatrix v'.2 (isNode_card₂ S hv')).det
        = ((-1 : ℤ) ^ (m + n)) * ((Equiv.Perm.sign τ : ℤ) *
            (Equiv.Perm.sign (halfEdgePerm S v' true) : ℤ)) *
            signOf (S.P₁.basisMatrix v'.1 (isNode_card₁ S hv')).det *
            ((Equiv.Perm.sign τ : ℤ) *
              signOf (S.P₂.basisMatrix v'.2 (isNode_card₂ S hv')).det) := by
          calc ((-1 : ℤ) ^ (m + n)) * (Equiv.Perm.sign (halfEdgePerm S v' true) : ℤ) *
                signOf (S.P₁.basisMatrix v'.1 (isNode_card₁ S hv')).det *
                signOf (S.P₂.basisMatrix v'.2 (isNode_card₂ S hv')).det
              = ((-1 : ℤ) ^ (m + n)) * (Equiv.Perm.sign (halfEdgePerm S v' true) : ℤ) *
                  signOf (S.P₁.basisMatrix v'.1 (isNode_card₁ S hv')).det *
                  signOf (S.P₂.basisMatrix v'.2 (isNode_card₂ S hv')).det *
                  ((Equiv.Perm.sign τ : ℤ) *
                    (Equiv.Perm.sign τ : ℤ)) := by rw [hτsq, mul_one]
            _ = _ := by ring
      _ = -(((-1 : ℤ) ^ (m + n)) * (Equiv.Perm.sign (halfEdgePerm S v true) : ℤ) *
            signOf (S.P₁.basisMatrix v.1 (isNode_card₁ S hv)).det *
            signOf (S.P₂.basisMatrix v.2 (isNode_card₂ S hv)).det) := by
          rw [← hsgn_perm, hsgn_det₂]
          dsimp only [v']
          ring
  exact ⟨hne, hact', hpivot_back, hsgn_edge⟩

theorem halfEdgeSign_origin : halfEdgeSign S (origin S) false = 1 := by
  classical
  have hCL := isCL_origin S
  have hv : IsNode S (origin S) := Or.inl hCL
  have hnot : ¬ IsACL S (origin S) := isCL_not_isACL S hCL
  have hperm : halfEdgePerm S (origin S) false = Equiv.refl (Fin (m + n)) := by
    refine Equiv.ext fun q => ?_
    simp only [halfEdgePerm, Equiv.coe_ofBijective, Equiv.refl_apply]
    simp only [halfEdgeFun, hv, ↓reduceDIte, hnot]
    cases hq : finSumFinEquiv.symm q with
    | inl r =>
      have hsub := sortedBasis_originB₁ m n r
      have hq' := congrArg (finSumFinEquiv (m := m) (n := n)) hq
      rw [Equiv.apply_symm_apply] at hq'
      simpa [origin, finSumFinEquiv_apply_left, hsub] using hq'.symm
    | inr s =>
      have hsub := sortedBasis_originB₂ m n s
      have hq' := congrArg (finSumFinEquiv (m := m) (n := n)) hq
      rw [Equiv.apply_symm_apply] at hq'
      simpa [origin, finSumFinEquiv_apply_right, hsub] using hq'.symm
  simp only [halfEdgeSign, hv, ↓reduceDIte, hperm, Equiv.Perm.sign_refl, Units.val_one, mul_one]
  have hd₁ : (S.P₁.basisMatrix (origin S).1 (isNode_card₁ S hv)).det = (-1) ^ m :=
    S.det_origin₁ (isNode_card₁ S hv)
  have hd₂ : (S.P₂.basisMatrix (origin S).2 (isNode_card₂ S hv)).det = (-1) ^ n :=
    S.det_origin₂ (isNode_card₂ S hv)
  rw [hd₁, hd₂, signOf_neg_one_pow, signOf_neg_one_pow]
  rw [← pow_add, ← pow_add]
  have hexp : m + n + m + n = 2 * (m + n) := by omega
  rw [hexp, pow_mul]
  norm_num

/-! ### Oriented successor and predecessor maps -/

open Classical in
/-- Oriented successor map `lhSucc S v`: follows the `+1` half-edge from `v` if one exists,
otherwise returns `v`. -/
noncomputable def lhSucc (v : Finset (Fin (m + n)) × Finset (Fin (m + n))) :
    Finset (Fin (m + n)) × Finset (Fin (m + n)) :=
  if _hCL : IsCL S v then
    let side := decide (k₀ S ∈ v.2)
    if halfEdgeSign S v side = 1 then pivotNeighbor S v side else v
  else if _hACL : IsACL S v then
    if halfEdgeSign S v false = 1 then pivotNeighbor S v false else pivotNeighbor S v true
  else v

open Classical in
/-- Oriented predecessor map `lhPred S v`: follows the `-1` half-edge from `v` if one exists,
otherwise returns `v`. -/
noncomputable def lhPred (v : Finset (Fin (m + n)) × Finset (Fin (m + n))) :
    Finset (Fin (m + n)) × Finset (Fin (m + n)) :=
  if _hCL : IsCL S v then
    let side := decide (k₀ S ∈ v.2)
    if halfEdgeSign S v side = -1 then pivotNeighbor S v side else v
  else if _hACL : IsACL S v then
    if halfEdgeSign S v false = -1 then pivotNeighbor S v false else pivotNeighbor S v true
  else v

theorem lhPred_origin : lhPred S (origin S) = origin S := by
  classical
  have hCL := isCL_origin S
  have hnot2 : k₀ S ∉ originB₂ m n := by simp [originB₂, k₀, Nat.not_le.mpr S.hm]
  have hsgn : halfEdgeSign S (origin S) false = 1 := halfEdgeSign_origin S
  have hside : decide (k₀ S ∈ (origin S).2) = false := by simp [origin, hnot2]
  simp only [lhPred, hCL, ↓reduceDIte, hside, hsgn]
  norm_num

theorem lhSucc_origin_ne : lhSucc S (origin S) ≠ origin S := by
  classical
  have hCL := isCL_origin S
  have hnot2 : k₀ S ∉ originB₂ m n := by simp [originB₂, k₀, Nat.not_le.mpr S.hm]
  have hact : IsActiveHalfEdge S (origin S) false := by
    right; refine ⟨hCL, ?_⟩; simp [origin, hnot2]
  have hspec := pivotNeighbor_left_spec S hact
  have hside : decide (k₀ S ∈ (origin S).2) = false := by simp [origin, hnot2]
  simp only [lhSucc, hCL, ↓reduceDIte, hside, halfEdgeSign_origin S, ↓reduceIte]
  exact hspec.1

private theorem pivotNeighbor_spec (v : Finset (Fin (m + n)) × Finset (Fin (m + n))) (side : Bool)
    (hact : IsActiveHalfEdge S v side) :
    let v' := pivotNeighbor S v side
    v' ≠ v ∧ IsActiveHalfEdge S v' side ∧
      pivotNeighbor S v' side = v ∧ halfEdgeSign S v' side = -halfEdgeSign S v side := by
  cases side
  · exact pivotNeighbor_left_spec S hact
  · exact pivotNeighbor_right_spec S hact

theorem lh_succ_symm {v w : Finset (Fin (m + n)) × Finset (Fin (m + n))}
    (hsucc : lhSucc S v = w) (hne : v ≠ w) : lhPred S w = v := by
  classical
  by_cases hCL : IsCL S v
  · simp only [lhSucc, hCL, ↓reduceDIte] at hsucc
    set side := decide (k₀ S ∈ v.2)
    split_ifs at hsucc with hsgn
    · have hact : IsActiveHalfEdge S v side := Or.inr ⟨hCL, rfl⟩
      obtain ⟨_, hact', hback, hsgn'⟩ := pivotNeighbor_spec S v side hact
      rw [hsgn] at hsgn'
      rw [← hsucc]
      rcases hact' with hACL' | ⟨hCL', hside'⟩
      · have hnotCL' : ¬ IsCL S (pivotNeighbor S v side) := fun hc => isCL_not_isACL S hc hACL'
        simp only [lhPred, hnotCL', ↓reduceDIte, hACL']
        by_cases hside : side = false
        · simp only [hside] at hsgn' hback
          simp [hside, hsgn', hback]
        · have hside_t : side = true := Bool.eq_true_of_not_eq_false hside
          simp only [hside_t] at hsgn' hback hACL' hnotCL'
          have hsgn'_f : halfEdgeSign S (pivotNeighbor S v true) false = 1 := by
            have := halfEdgeSign_acl_flip S hACL'; rw [hsgn'] at this; linarith
          simp [hside_t, hsgn'_f, hback]
      · simp only [lhPred, hCL', ↓reduceDIte, hside', hsgn', ↓reduceIte]
        exact hback
    · exact absurd hsucc hne
  · by_cases hACL : IsACL S v
    · simp only [lhSucc, hCL, ↓reduceDIte, hACL] at hsucc
      split_ifs at hsucc with hsgn
      · have hact : IsActiveHalfEdge S v false := Or.inl hACL
        obtain ⟨_, hact', hback, hsgn'⟩ := pivotNeighbor_spec S v false hact
        rw [hsgn] at hsgn'
        rw [← hsucc]
        rcases hact' with hACL' | ⟨hCL', hside'⟩
        · have hnotCL' : ¬ IsCL S (pivotNeighbor S v false) := fun hc => isCL_not_isACL S hc hACL'
          simp only [lhPred, hnotCL', ↓reduceDIte, hACL', hsgn', ↓reduceIte]
          exact hback
        · simp only [lhPred, hCL', ↓reduceDIte, hside', hsgn', ↓reduceIte]
          exact hback
      · have hact : IsActiveHalfEdge S v true := Or.inl hACL
        obtain ⟨_, hact', hback, hsgn'⟩ := pivotNeighbor_spec S v true hact
        have hsgn_f : halfEdgeSign S v false = -1 :=
          (halfEdgeSign_ne_zero S (Or.inr hACL) false).resolve_left hsgn
        have hsgn_t : halfEdgeSign S v true = 1 := by
          rw [halfEdgeSign_acl_flip S hACL, hsgn_f]; norm_num
        rw [hsgn_t] at hsgn'
        rw [← hsucc]
        rcases hact' with hACL' | ⟨hCL', hside'⟩
        · have hnotCL' : ¬ IsCL S (pivotNeighbor S v true) := fun hc => isCL_not_isACL S hc hACL'
          have hsgn'_f : halfEdgeSign S (pivotNeighbor S v true) false = 1 := by
            have := halfEdgeSign_acl_flip S hACL'
            rw [hsgn'] at this; linarith
          simp only [lhPred, hnotCL', ↓reduceDIte, hACL', hsgn'_f]
          norm_num
          exact hback
        · simp only [lhPred, hCL', ↓reduceDIte, hside', hsgn', ↓reduceIte]
          exact hback
    · simp only [lhSucc, hCL, ↓reduceDIte, hACL] at hsucc
      exact absurd hsucc hne

theorem lh_pred_symm {v w : Finset (Fin (m + n)) × Finset (Fin (m + n))}
    (hpred : lhPred S v = w) (hne : v ≠ w) : lhSucc S w = v := by
  classical
  by_cases hCL : IsCL S v
  · simp only [lhPred, hCL, ↓reduceDIte] at hpred
    set side := decide (k₀ S ∈ v.2)
    split_ifs at hpred with hsgn
    · have hact : IsActiveHalfEdge S v side := Or.inr ⟨hCL, rfl⟩
      obtain ⟨_, hact', hback, hsgn'⟩ := pivotNeighbor_spec S v side hact
      rw [hsgn] at hsgn'
      norm_num at hsgn'
      rw [← hpred]
      rcases hact' with hACL' | ⟨hCL', hside'⟩
      · have hnotCL' : ¬ IsCL S (pivotNeighbor S v side) := fun hc => isCL_not_isACL S hc hACL'
        simp only [lhSucc, hnotCL', ↓reduceDIte, hACL']
        by_cases hside : side = false
        · simp only [hside] at hsgn' hback
          simp [hside, hsgn', hback]
        · have hside_t : side = true := Bool.eq_true_of_not_eq_false hside
          simp only [hside_t] at hsgn' hback hACL' hnotCL'
          have hsgn'_f : halfEdgeSign S (pivotNeighbor S v true) false = -1 := by
            have := halfEdgeSign_acl_flip S hACL'
            rw [hsgn'] at this; linarith
          simp [hside_t, hsgn'_f, hback]
      · simp only [lhSucc, hCL', ↓reduceDIte, hside', hsgn', ↓reduceIte]
        exact hback
    · exact absurd hpred hne
  · by_cases hACL : IsACL S v
    · simp only [lhPred, hCL, ↓reduceDIte, hACL] at hpred
      split_ifs at hpred with hsgn
      · have hact : IsActiveHalfEdge S v false := Or.inl hACL
        obtain ⟨_, hact', hback, hsgn'⟩ := pivotNeighbor_spec S v false hact
        rw [hsgn] at hsgn'
        norm_num at hsgn'
        rw [← hpred]
        rcases hact' with hACL' | ⟨hCL', hside'⟩
        · have hnotCL' : ¬ IsCL S (pivotNeighbor S v false) := fun hc => isCL_not_isACL S hc hACL'
          simp only [lhSucc, hnotCL', ↓reduceDIte, hACL', hsgn', ↓reduceIte]
          exact hback
        · simp only [lhSucc, hCL', ↓reduceDIte, hside', hsgn', ↓reduceIte]
          exact hback
      · have hact : IsActiveHalfEdge S v true := Or.inl hACL
        obtain ⟨_, hact', hback, hsgn'⟩ := pivotNeighbor_spec S v true hact
        have hsgn_f : halfEdgeSign S v false = 1 :=
          (halfEdgeSign_ne_zero S (Or.inr hACL) false).resolve_right hsgn
        have hsgn_t : halfEdgeSign S v true = -1 := by
          rw [halfEdgeSign_acl_flip S hACL, hsgn_f]
        rw [hsgn_t] at hsgn'
        norm_num at hsgn'
        rw [← hpred]
        rcases hact' with hACL' | ⟨hCL', hside'⟩
        · have hnotCL' : ¬ IsCL S (pivotNeighbor S v true) := fun hc => isCL_not_isACL S hc hACL'
          have hsgn'_f : halfEdgeSign S (pivotNeighbor S v true) false = -1 := by
            have := halfEdgeSign_acl_flip S hACL'
            rw [hsgn'] at this; linarith
          simp only [lhSucc, hnotCL', ↓reduceDIte, hACL', hsgn'_f]
          norm_num
          exact hback
        · simp only [lhSucc, hCL', ↓reduceDIte, hside', hsgn', ↓reduceIte]
          exact hback
    · simp only [lhPred, hCL, ↓reduceDIte, hACL] at hpred
      exact absurd hpred hne

/-- Any End-of-Line solution of `(lhSucc S, lhPred S)` is a non-origin completely-labeled
vertex. -/
theorem lh_endOfLine_solution {v : Finset (Fin (m + n)) × Finset (Fin (m + n))}
    (hsol : lhPred S (lhSucc S v) ≠ v ∨ (lhSucc S (lhPred S v) ≠ v ∧ v ≠ origin S)) :
    IsCL S v ∧ v ≠ origin S := by
  have hv_cl : IsCL S v := by
    by_contra hnotCL
    by_cases hACL : IsACL S v
    · rcases hsol with h1 | ⟨h2, _⟩
      · by_cases hsame : lhSucc S v = v
        · simp only [lhSucc, hnotCL, hACL, ↓reduceDIte] at hsame
          split_ifs at hsame with hsgn
          · have hspec := pivotNeighbor_spec S v false (Or.inl hACL)
            exact hspec.1 hsame
          · have hspec := pivotNeighbor_spec S v true (Or.inl hACL)
            exact hspec.1 hsame
        · exact h1 (lh_succ_symm S rfl (Ne.symm hsame))
      · by_cases hsame : lhPred S v = v
        · simp only [lhPred, hnotCL, hACL, ↓reduceDIte] at hsame
          split_ifs at hsame with hsgn
          · have hspec := pivotNeighbor_spec S v false (Or.inl hACL)
            exact hspec.1 hsame
          · have hspec := pivotNeighbor_spec S v true (Or.inl hACL)
            exact hspec.1 hsame
        · exact h2 (lh_pred_symm S rfl (Ne.symm hsame))
    · have hs : lhSucc S v = v := by simp [lhSucc, hnotCL, hACL]
      have hp : lhPred S v = v := by simp [lhPred, hnotCL, hACL]
      rcases hsol with h1 | ⟨h2, _⟩
      · exact h1 (by rw [hs, hp])
      · exact h2 (by rw [hp, hs])
  refine ⟨hv_cl, ?_⟩
  rintro rfl
  rcases hsol with h1 | ⟨_, h2⟩
  · exact h1 (lh_succ_symm S rfl (lhSucc_origin_ne S).symm)
  · exact h2 rfl

end Orientation

end TfnpLean.LemkeHowson
