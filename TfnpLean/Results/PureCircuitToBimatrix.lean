/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.Problems
public import TfnpLean.Reduction
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# From Pure-Circuit to Bimatrix Nash: construction and correctness

Reduces `PureCircuit.problem norPurify` to `BimatrixNash.problem` using a direct two-copy
bipartite polymatrix gadget lifted to a `(2n) × (2n)` bimatrix game with a hide-and-seek
diagonal shift `M = 10n`.

Each node `i : Fin n` has two actions (`0` and `1`) for both the row player (`R_i`) and the
column player (`C_i`). The column player's copy matrix forces `C_i` to mirror `R_i` when `R_i`
plays a pure action, while the row player's gate matrix implements `NOR` and `PURIFY` with
entries in `{0, 1, 3}`. Adding `M = 10n` to block `i = j` for the row player and to off-blocks
`i ≠ j` for the column player guarantees uniform-scale block masses `X_i ≥ 9/(10n)` and
`7/(10n) ≤ Y_i ≤ 13/(10n)` in every exact Nash equilibrium.

## Main definitions

* `PureCircuit.gatePolyPayoff`: `{0, 1, 3}` polymatrix payoff contribution of a gate.
* `PureCircuit.toBimatrixInstance`: forward map sending `PureCircuit.Instance norPurify n`
  to a `(2n) × (2n)` bimatrix game (or `1 × 1` zero game when `n = 0`).
* `PureCircuit.decodePureCircuit`: back-map extracting `Value` from a row strategy.
* `PureCircuit.pureCircuitToBimatrix`: the untimed `Reduction`.

## Main statements

* `PureCircuit.isSolution_backPureCircuit`: every exact Nash equilibrium of the target game
  decodes to a satisfying `PureCircuit` assignment.

## References

* [A. Deligkas, J. Fearnley, A. Hollender, T. Melissourgos, *Pure-Circuit: Tight
  Inapproximability for PPAD*, J. ACM 71(5), 2024, Section 4][DFHM24]
-/

@[expose] public section

namespace TfnpLean.PureCircuit

open TfnpLean.BimatrixNash

/-- Unique gate in `I.gates` having `i` as an output node. -/
noncomputable def gateOfNode {n : ℕ} {S : Finset GateType} (I : Instance S n) (i : Fin n) :
    Gate n :=
  Classical.choose (I.output_unique i).exists

theorem gateOfNode_mem {n : ℕ} {S : Finset GateType} (I : Instance S n) (i : Fin n) :
    gateOfNode I i ∈ I.gates :=
  (Classical.choose_spec (I.output_unique i).exists).1

theorem gateOfNode_outputs {n : ℕ} {S : Finset GateType} (I : Instance S n) (i : Fin n) :
    i ∈ (gateOfNode I i).outputs :=
  (Classical.choose_spec (I.output_unique i).exists).2

theorem eq_gateOfNode {n : ℕ} {S : Finset GateType} (I : Instance S n) (i : Fin n)
    {g : Gate n} (hg : g ∈ I.gates) (hout : i ∈ g.outputs) : g = gateOfNode I i :=
  (I.output_unique i).unique ⟨hg, hout⟩ ⟨gateOfNode_mem I i, gateOfNode_outputs I i⟩

/-- Polymatrix payoff entry `A_poly` for output node `i` playing bit `s` against column node
`j` playing bit `t`, determined by `g = gateOfNode I i`. Entries lie in `{0, 1, 3}`. -/
def gatePolyPayoff {n : ℕ} (g : Gate n) (i j : Fin n) (s t : Fin 2) : ℚ :=
  match g with
  | .nor u v _ =>
    if j = u ∨ j = v then
      if s = 0 ∧ t = 1 then 3 else if s = 1 ∧ t = 0 then 1 else 0
    else 0
  | .purify u v w =>
    if j = u then
      if i = v then
        if s = 0 ∧ t = 0 then 1 else if s = 1 ∧ t = 1 then 3 else 0
      else if i = w then
        if s = 0 ∧ t = 0 then 3 else if s = 1 ∧ t = 1 then 1 else 0
      else 0
    else 0
  | _ => 0

/-- Flat index `2 * i + s` in `Fin (2 * n)` for node `i : Fin n` and bit `s : Fin 2`. -/
def nodeIdx (n : ℕ) (i : Fin n) (s : Fin 2) : Fin (2 * n) :=
  ⟨2 * i.val + s.val, by omega⟩

theorem nodeIdx_eq_iff {n : ℕ} {i₁ i₂ : Fin n} {s₁ s₂ : Fin 2} :
    nodeIdx n i₁ s₁ = nodeIdx n i₂ s₂ ↔ i₁ = i₂ ∧ s₁ = s₂ := by
  constructor
  · intro h
    have hv : 2 * i₁.val + s₁.val = 2 * i₂.val + s₂.val := congrArg Fin.val h
    have hs1 : s₁.val < 2 := s₁.isLt
    have hs2 : s₂.val < 2 := s₂.isLt
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Sum over `Fin (2 * n)` grouped by node pairs `(2i, 2i+1)`. -/
theorem sum_fin_two_mul {n : ℕ} (f : Fin (2 * n) → ℚ) :
    ∑ k : Fin (2 * n), f k = ∑ i : Fin n, (f (nodeIdx n i 0) + f (nodeIdx n i 1)) := by
  have hbij : (∑ k : Fin (2 * n), f k) =
      ∑ p : Fin n × Fin 2, f (nodeIdx n p.1 p.2) := by
    refine Fintype.sum_equiv
      { toFun := fun k : Fin (2 * n) =>
          ((⟨k.val / 2, by omega⟩ : Fin n), (⟨k.val % 2, by omega⟩ : Fin 2))
        invFun := fun p => nodeIdx n p.1 p.2
        left_inv := fun k => Fin.ext (by
          dsimp [nodeIdx]
          exact Nat.div_add_mod k.val 2)
        right_inv := fun ⟨i, s⟩ => Prod.ext
          (Fin.ext (by
            dsimp [nodeIdx]
            rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt s.isLt, add_zero]))
          (Fin.ext (by
            dsimp [nodeIdx]
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt])) }
      f _ (fun k => by
        congr 1
        exact Fin.ext (by dsimp [nodeIdx]; exact (Nat.div_add_mod k.val 2).symm))
  rw [hbij, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => by simp [Fin.sum_univ_two]

/-- Row-player payoff entry for the `(2n) × (2n)` bimatrix game. -/
noncomputable def bimatrixA {n : ℕ} (I : Instance norPurify n) (r c : Fin (2 * n)) : ℚ :=
  let i : Fin n := ⟨r.val / 2, by omega⟩
  let s : Fin 2 := ⟨r.val % 2, by omega⟩
  let j : Fin n := ⟨c.val / 2, by omega⟩
  let t : Fin 2 := ⟨c.val % 2, by omega⟩
  let M : ℚ := (10 * n : ℕ)
  gatePolyPayoff (gateOfNode I i) i j s t + if i = j then M else 0

/-- Column-player payoff entry for the `(2n) × (2n)` bimatrix game. -/
def bimatrixB (n : ℕ) (r c : Fin (2 * n)) : ℚ :=
  let i : Fin n := ⟨r.val / 2, by omega⟩
  let s : Fin 2 := ⟨r.val % 2, by omega⟩
  let j : Fin n := ⟨c.val / 2, by omega⟩
  let t : Fin 2 := ⟨c.val % 2, by omega⟩
  let M : ℚ := (10 * n : ℕ)
  (if i = j ∧ s = t then 1 else 0) + if i ≠ j then M else 0

theorem bimatrixA_nodeIdx {n : ℕ} (I : Instance norPurify n) (i j : Fin n) (s t : Fin 2) :
    bimatrixA I (nodeIdx n i s) (nodeIdx n j t) =
      gatePolyPayoff (gateOfNode I i) i j s t + if i = j then (10 * n : ℕ) else 0 := by
  have hs : s.val < 2 := s.isLt
  have ht : t.val < 2 := t.isLt
  have hi : (⟨(2 * i.val + s.val) / 2, by omega⟩ : Fin n) = i :=
    Fin.ext (by dsimp; rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hs, add_zero])
  have hs' : (⟨(2 * i.val + s.val) % 2, by omega⟩ : Fin 2) = s :=
    Fin.ext (by dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs])
  have hj : (⟨(2 * j.val + t.val) / 2, by omega⟩ : Fin n) = j :=
    Fin.ext (by dsimp; rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt ht, add_zero])
  have ht' : (⟨(2 * j.val + t.val) % 2, by omega⟩ : Fin 2) = t :=
    Fin.ext (by dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht])
  dsimp only [bimatrixA, nodeIdx]
  rw [hi, hs', hj, ht']
  by_cases hij : i = j <;> simp [hij]

theorem bimatrixB_nodeIdx (n : ℕ) (i j : Fin n) (s t : Fin 2) :
    bimatrixB n (nodeIdx n i s) (nodeIdx n j t) =
      (if i = j ∧ s = t then 1 else 0) + if i ≠ j then (10 * n : ℕ) else 0 := by
  have hs : s.val < 2 := s.isLt
  have ht : t.val < 2 := t.isLt
  have hi : (⟨(2 * i.val + s.val) / 2, by omega⟩ : Fin n) = i :=
    Fin.ext (by dsimp; rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hs, add_zero])
  have hs' : (⟨(2 * i.val + s.val) % 2, by omega⟩ : Fin 2) = s :=
    Fin.ext (by dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs])
  have hj : (⟨(2 * j.val + t.val) / 2, by omega⟩ : Fin n) = j :=
    Fin.ext (by dsimp; rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt ht, add_zero])
  have ht' : (⟨(2 * j.val + t.val) % 2, by omega⟩ : Fin 2) = t :=
    Fin.ext (by dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht])
  dsimp only [bimatrixB, nodeIdx]
  rw [hi, hs', hj, ht']
  by_cases hij : i = j <;> simp [hij]

/-- Forward map from `PureCircuit` over `norPurify` to `BimatrixNash`. When `n = 0`, maps to
the trivial `1 × 1` zero game. -/
noncomputable def toBimatrixInstance :
    (Σ n, Instance norPurify n) → Σ m k, BimatrixNash.Instance m k
  | ⟨0, _⟩ =>
    ⟨1, 1, { A := fun _ _ => 0, B := fun _ _ => 0, hm := Nat.one_pos, hn := Nat.one_pos }⟩
  | ⟨n + 1, I⟩ =>
    ⟨2 * (n + 1), 2 * (n + 1),
      { A := bimatrixA I
        B := bimatrixB (n + 1)
        hm := by omega
        hn := by omega }⟩

/-- Decode a Pure-Circuit assignment from the row player's mixed strategy `x : Fin (2 * n) → ℚ`.
`x(2i) = 0` decodes to `1`, `x(2i) > 0` and `x(2i+1) = 0` decodes to `0`, and full mixing
decodes to `⊥`. -/
def decodePureCircuit {n : ℕ} (x : Strategy (2 * n)) (i : Fin n) : Value :=
  if x (nodeIdx n i 0) = 0 then .one
  else if x (nodeIdx n i 1) = 0 then .zero
  else .bot

/-- Back-map from a bimatrix candidate to a Pure-Circuit assignment. -/
def backPureCircuit : (x : Σ n, Instance norPurify n) →
    BimatrixNash.Candidate (toBimatrixInstance x).1 (toBimatrixInstance x).2.1 →
      Fin x.1 → Value
  | ⟨0, _⟩, _, i => Fin.elim0 i
  | ⟨_ + 1, _⟩, s, i => decodePureCircuit s.1 i

/-! ### Equilibrium analysis and soundness -/

section Soundness

private lemma rowPolySum_nonneg_le_three {n : ℕ} (I : Instance norPurify n) (i : Fin n)
    (s : Fin 2) {y : Strategy (2 * n)} (hy : IsMixedStrategy y) :
    let polySum := ∑ j : Fin n, (gatePolyPayoff (gateOfNode I i) i j s 0 * y (nodeIdx n j 0) +
      gatePolyPayoff (gateOfNode I i) i j s 1 * y (nodeIdx n j 1))
    0 ≤ polySum ∧ polySum ≤ 3 := by
  intro polySum
  let Y : Fin n → ℚ := fun j => y (nodeIdx n j 0) + y (nodeIdx n j 1)
  have hy0 : ∀ k, 0 ≤ y k := hy.1
  have hY0 : ∀ j, 0 ≤ Y j := fun j => add_nonneg (hy0 _) (hy0 _)
  have hYsum : ∑ j : Fin n, Y j = 1 := by
    simpa [Y, sum_fin_two_mul] using hy.2
  have hgmem := gateOfNode_mem I i
  have hgall := I.allowed _ hgmem
  have hgdist := I.distinct _ hgmem
  have hpoly_nonneg : 0 ≤ polySum := by
    refine Finset.sum_nonneg fun j _ => ?_
    have hcoeff : ∀ t, 0 ≤ gatePolyPayoff (gateOfNode I i) i j s t := by
      intro t
      cases gateOfNode I i <;> simp [gatePolyPayoff] <;> split_ifs <;> norm_num
    exact add_nonneg (mul_nonneg (hcoeff 0) (hy0 _)) (mul_nonneg (hcoeff 1) (hy0 _))
  refine ⟨hpoly_nonneg, ?_⟩
  cases hgt : gateOfNode I i with
  | nor u v w =>
    rw [hgt] at hgdist
    have huv : u ≠ v := hgdist.1
    have hsum_uv : Y u + Y v ≤ 1 := by
      rw [← hYsum]
      calc Y u + Y v = ∑ j ∈ ({u, v} : Finset (Fin n)), Y j := by
            rw [Finset.sum_pair huv]
        _ ≤ ∑ j : Fin n, Y j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hY0 j
    have hterm : ∀ j : Fin n,
        gatePolyPayoff (Gate.nor u v w) i j s 0 * y (nodeIdx n j 0) +
          gatePolyPayoff (Gate.nor u v w) i j s 1 * y (nodeIdx n j 1) ≤
          if j = u ∨ j = v then 3 * Y j else 0 := by
      intro j
      fin_cases s <;> dsimp <;> simp only [gatePolyPayoff] <;> split_ifs <;>
        nlinarith [hy0 (nodeIdx n j 0), hy0 (nodeIdx n j 1),
          show Y j = y (nodeIdx n j 0) + y (nodeIdx n j 1) from rfl]
    calc polySum = ∑ j : Fin n,
            (gatePolyPayoff (Gate.nor u v w) i j s 0 * y (nodeIdx n j 0) +
              gatePolyPayoff (Gate.nor u v w) i j s 1 * y (nodeIdx n j 1)) := by
          simp only [polySum, hgt]
      _ ≤ ∑ j : Fin n, (if j = u ∨ j = v then 3 * Y j else 0) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = 3 * (Y u + Y v) := by
          have hsub : Finset.univ.filter (fun j : Fin n => j = u ∨ j = v) = {u, v} := by
            ext j; simp
          rw [← Finset.sum_filter, hsub, Finset.sum_pair huv]
          ring
      _ ≤ 3 := by linarith
  | purify u v w =>
    have hYu : Y u ≤ 1 := by
      rw [← hYsum]
      exact Finset.single_le_sum (fun j _ => hY0 j) (Finset.mem_univ u)
    have hterm : ∀ j : Fin n,
        gatePolyPayoff (Gate.purify u v w) i j s 0 * y (nodeIdx n j 0) +
          gatePolyPayoff (Gate.purify u v w) i j s 1 * y (nodeIdx n j 1) ≤
          if j = u then 3 * Y u else 0 := by
      intro j
      by_cases hju : j = u
      · subst hju
        fin_cases s <;> dsimp <;> simp only [gatePolyPayoff] <;> split_ifs <;>
          linarith [hy0 (nodeIdx n j 0), hy0 (nodeIdx n j 1),
            show Y j = y (nodeIdx n j 0) + y (nodeIdx n j 1) from rfl]
      · simp [gatePolyPayoff, hju]
    calc polySum = ∑ j : Fin n,
            (gatePolyPayoff (Gate.purify u v w) i j s 0 * y (nodeIdx n j 0) +
              gatePolyPayoff (Gate.purify u v w) i j s 1 * y (nodeIdx n j 1)) := by
          simp only [polySum, hgt]
      _ ≤ ∑ j : Fin n, (if j = u then 3 * Y u else 0) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = 3 * Y u := by simp
      _ ≤ 3 := by linarith
  | copy u v => rw [hgt] at hgall; simp [Gate.type, norPurify] at hgall
  | not u v => rw [hgt] at hgall; simp [Gate.type, norPurify] at hgall
  | or u v w => rw [hgt] at hgall; simp [Gate.type, norPurify] at hgall
  | and u v w => rw [hgt] at hgall; simp [Gate.type, norPurify] at hgall
  | nand u v w => rw [hgt] at hgall; simp [Gate.type, norPurify] at hgall

private lemma rowPurePayoff_eq {n : ℕ} (I : Instance norPurify n) (_hn : n ≠ 0)
    (i : Fin n) (s : Fin 2) (y : Strategy (2 * n)) :
    let J : BimatrixNash.Instance (2 * n) (2 * n) :=
      { A := bimatrixA I, B := bimatrixB n, hm := by omega, hn := by omega }
    J.rowPurePayoff (nodeIdx n i s) y =
      (∑ j : Fin n, (gatePolyPayoff (gateOfNode I i) i j s 0 * y (nodeIdx n j 0) +
        gatePolyPayoff (gateOfNode I i) i j s 1 * y (nodeIdx n j 1))) +
        (10 * n : ℕ) * (y (nodeIdx n i 0) + y (nodeIdx n i 1)) := by
  intro J
  simp only [Instance.rowPurePayoff, sum_fin_two_mul, J, bimatrixA_nodeIdx]
  calc ∑ j : Fin n,
        ((gatePolyPayoff (gateOfNode I i) i j s 0 + if i = j then (10 * n : ℕ) else 0) *
            y (nodeIdx n j 0) +
          (gatePolyPayoff (gateOfNode I i) i j s 1 + if i = j then (10 * n : ℕ) else 0) *
            y (nodeIdx n j 1))
      = (∑ j : Fin n, (gatePolyPayoff (gateOfNode I i) i j s 0 * y (nodeIdx n j 0) +
            gatePolyPayoff (gateOfNode I i) i j s 1 * y (nodeIdx n j 1))) +
          ∑ j : Fin n, (if i = j then (10 * n : ℕ) * (y (nodeIdx n j 0) + y (nodeIdx n j 1))
            else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
    _ = _ := by
        simp [Finset.sum_ite_eq, Finset.mem_univ]

private lemma colPurePayoff_eq {n : ℕ} (_I : Instance norPurify n) (_hn : n ≠ 0)
    (x : Strategy (2 * n)) (hx : IsMixedStrategy x) (j : Fin n) (t : Fin 2) :
    let J : BimatrixNash.Instance (2 * n) (2 * n) :=
      { A := bimatrixA _I, B := bimatrixB n, hm := by omega, hn := by omega }
    let X : Fin n → ℚ := fun i => x (nodeIdx n i 0) + x (nodeIdx n i 1)
    J.colPurePayoff x (nodeIdx n j t) =
      x (nodeIdx n j t) + (10 * n : ℕ) * (1 - X j) := by
  intro J X
  have hXsum : ∑ i : Fin n, X i = 1 := by
    simpa [X, sum_fin_two_mul] using hx.2
  simp only [Instance.colPurePayoff, sum_fin_two_mul, J, bimatrixB_nodeIdx]
  have h1 : ∑ i : Fin n,
      (x (nodeIdx n i 0) * ((if i = j ∧ (0 : Fin 2) = t then 1 else 0) +
          if i ≠ j then (10 * n : ℕ) else 0) +
        x (nodeIdx n i 1) * ((if i = j ∧ (1 : Fin 2) = t then 1 else 0) +
          if i ≠ j then (10 * n : ℕ) else 0)) =
      (∑ i : Fin n, if i = j then
          (x (nodeIdx n i 0) * (if (0 : Fin 2) = t then 1 else 0) +
           x (nodeIdx n i 1) * (if (1 : Fin 2) = t then 1 else 0)) else 0) +
        ∑ i : Fin n, if i ≠ j then (10 * n : ℕ) * X i else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, X]; ring
  rw [h1]
  have hfirst : (∑ i : Fin n, if i = j then
      (x (nodeIdx n i 0) * (if (0 : Fin 2) = t then 1 else 0) +
       x (nodeIdx n i 1) * (if (1 : Fin 2) = t then 1 else 0)) else 0) = x (nodeIdx n j t) := by
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    fin_cases t <;> simp
  have hsecond : (∑ i : Fin n, if i ≠ j then (10 * n : ℕ) * X i else 0) =
      (10 * n : ℕ) * (1 - X j) := by
    have hsplit : (∑ i : Fin n, (10 * n : ℕ) * X i) =
        (∑ i : Fin n, if i = j then (10 * n : ℕ) * X i else 0) +
          ∑ i : Fin n, if i ≠ j then (10 * n : ℕ) * X i else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hij : i = j <;> simp [hij]
    have htot : (∑ i : Fin n, (10 * n : ℕ) * X i) = (10 * n : ℕ) := by
      rw [← Finset.mul_sum, hXsum, mul_one]
    have hsingle : (∑ i : Fin n, if i = j then (10 * n : ℕ) * X i else 0) =
        (10 * n : ℕ) * X j := by
      simp [Finset.sum_ite_eq']
    linarith
  rw [hfirst, hsecond]

private lemma exists_ge_inv {n : ℕ} (hn : n ≠ 0) (w : Fin n → ℚ) (hsum : ∑ i, w i = 1) :
    ∃ i : Fin n, (1 : ℚ) / (n : ℚ) ≤ w i := by
  by_contra h
  push Not at h
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have hlt : ∑ i : Fin n, w i < ∑ _i : Fin n, ((1 : ℚ) / (n : ℚ)) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)
  have hconst : ∑ _i : Fin n, ((1 : ℚ) / (n : ℚ)) = 1 := by
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn0]
  linarith

private lemma mass_bounds {n : ℕ} (I : Instance norPurify n) (hn : n ≠ 0)
    {x y : Strategy (2 * n)}
    (hsol : ({ A := bimatrixA I, B := bimatrixB n, hm := by omega, hn := by omega } :
      BimatrixNash.Instance (2 * n) (2 * n)).IsSolution (x, y)) :
    let X : Fin n → ℚ := fun i => x (nodeIdx n i 0) + x (nodeIdx n i 1)
    let Y : Fin n → ℚ := fun j => y (nodeIdx n j 0) + y (nodeIdx n j 1)
    (∀ i, (9 : ℚ) / (10 * n : ℚ) ≤ X i) ∧
      (∀ j, (7 : ℚ) / (10 * n : ℚ) ≤ Y j ∧ Y j ≤ (13 : ℚ) / (10 * n : ℚ)) := by
  intro X Y
  set J : BimatrixNash.Instance (2 * n) (2 * n) :=
    { A := bimatrixA I, B := bimatrixB n, hm := by omega, hn := by omega }
  have hx := hsol.1
  have hy := hsol.2.1
  have hrow := hsol.2.2.1
  have hcol := hsol.2.2.2
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hn_ne : (n : ℚ) ≠ 0 := hn_pos.ne'
  have hX0 : ∀ i, 0 ≤ X i := fun i => add_nonneg (hx.1 _) (hx.1 _)
  have hY0 : ∀ j, 0 ≤ Y j := fun j => add_nonneg (hy.1 _) (hy.1 _)
  have hXsum : ∑ i, X i = 1 := by simpa [X, sum_fin_two_mul] using hx.2
  have hYsum : ∑ j, Y j = 1 := by simpa [Y, sum_fin_two_mul] using hy.2
  have hbr := (isSolution_iff_bestResponse J).mp hsol
  set v₁ := J.rowPayoff x y
  set v₂ := J.colPayoff x y
  have hv₁_ge : (10 : ℚ) ≤ v₁ := by
    obtain ⟨jstar, hjstar⟩ := exists_ge_inv hn Y hYsum
    have hle := hrow (nodeIdx n jstar 0)
    rw [rowPurePayoff_eq I hn jstar 0 y] at hle
    have hpoly := (rowPolySum_nonneg_le_three I jstar 0 hy).1
    have hMY : (10 : ℚ) ≤ (10 : ℚ) * (n : ℚ) * Y jstar := by
      have h1 : (10 : ℚ) = (10 * (n : ℚ)) * ((1 : ℚ) / (n : ℚ)) := by
        field_simp [hn_ne]
      calc (10 : ℚ) = (10 * (n : ℚ)) * ((1 : ℚ) / (n : ℚ)) := h1
        _ ≤ (10 * (n : ℚ)) * Y jstar := mul_le_mul_of_nonneg_left hjstar (by positivity)
    change _ + ((10 * n : ℕ) : ℚ) * Y jstar ≤ v₁ at hle
    push_cast at hle
    linarith
  have hY_pos : ∀ j, 0 < Y j := by
    intro j₀
    by_contra hj₀
    have hj₀_eq : Y j₀ = 0 := le_antisymm (not_lt.mp hj₀) (hY0 j₀)
    have hX₀ : X j₀ = 0 := by
      have hz : ∀ s : Fin 2, x (nodeIdx n j₀ s) = 0 := by
        intro s
        by_contra hxs
        have hpos : 0 < x (nodeIdx n j₀ s) := lt_of_le_of_ne (hx.1 _) (Ne.symm hxs)
        have hmax := hbr.2.2.1 (nodeIdx n j₀ s) hpos
        have hpay_eq : J.rowPurePayoff (nodeIdx n j₀ s) y = v₁ := by
          have h1 := hrow (nodeIdx n j₀ s)
          have h2 : v₁ ≤ J.rowPurePayoff (nodeIdx n j₀ s) y := by
            have := sum_fin_two_mul (fun k => x k * J.rowPurePayoff k y)
            calc v₁ = ∑ k, x k * J.rowPurePayoff k y := rfl
              _ ≤ ∑ k, x k * J.rowPurePayoff (nodeIdx n j₀ s) y := by
                refine Finset.sum_le_sum fun k _ => ?_
                exact mul_le_mul_of_nonneg_left (hmax k) (hx.1 k)
              _ = J.rowPurePayoff (nodeIdx n j₀ s) y := by
                rw [← Finset.sum_mul, hx.2, one_mul]
          linarith
        rw [rowPurePayoff_eq I hn j₀ s y] at hpay_eq
        have hpoly := (rowPolySum_nonneg_le_three I j₀ s hy).2
        change _ + ((10 * n : ℕ) : ℚ) * Y j₀ = v₁ at hpay_eq
        rw [hj₀_eq, mul_zero, add_zero] at hpay_eq
        linarith
      simp [X, hz 0, hz 1]
    have hv₂_ge : ((10 * n : ℕ) : ℚ) ≤ v₂ := by
      have hle := hcol (nodeIdx n j₀ 0)
      rw [colPurePayoff_eq I hn x hx j₀ 0] at hle
      change x (nodeIdx n j₀ 0) + ((10 * n : ℕ) : ℚ) * (1 - X j₀) ≤ v₂ at hle
      rw [hX₀, sub_zero, mul_one] at hle
      linarith [hx.1 (nodeIdx n j₀ 0)]
    obtain ⟨j₁, hj₁⟩ := exists_ge_inv hn X hXsum
    have hY₁ : Y j₁ = 0 := by
      have hz : ∀ t : Fin 2, y (nodeIdx n j₁ t) = 0 := by
        intro t
        by_contra hyt
        have hpos : 0 < y (nodeIdx n j₁ t) := lt_of_le_of_ne (hy.1 _) (Ne.symm hyt)
        have hmax := hbr.2.2.2 (nodeIdx n j₁ t) hpos
        have hpay_eq : J.colPurePayoff x (nodeIdx n j₁ t) = v₂ := by
          have h1 := hcol (nodeIdx n j₁ t)
          have h2 : v₂ ≤ J.colPurePayoff x (nodeIdx n j₁ t) := by
            calc v₂ = ∑ k, J.colPurePayoff x k * y k := rfl
              _ ≤ ∑ k, J.colPurePayoff x (nodeIdx n j₁ t) * y k := by
                refine Finset.sum_le_sum fun k _ => ?_
                exact mul_le_mul_of_nonneg_right (hmax k) (hy.1 k)
              _ = J.colPurePayoff x (nodeIdx n j₁ t) := by
                rw [← Finset.mul_sum, hy.2, mul_one]
          linarith
        rw [colPurePayoff_eq I hn x hx j₁ t] at hpay_eq
        have hxle : x (nodeIdx n j₁ t) ≤ 1 := by
          rw [← hx.2]
          exact Finset.single_le_sum (fun k _ => hx.1 k) (Finset.mem_univ _)
        have hM1 : ((10 * n : ℕ) : ℚ) * (1 - X j₁) ≤ ((10 * n : ℕ) : ℚ) - 10 := by
          have hsub : 1 - X j₁ ≤ 1 - (1 : ℚ) / (n : ℚ) := by linarith
          calc ((10 * n : ℕ) : ℚ) * (1 - X j₁)
              ≤ ((10 * n : ℕ) : ℚ) * (1 - (1 : ℚ) / (n : ℚ)) :=
                mul_le_mul_of_nonneg_left hsub (by positivity)
            _ = ((10 * n : ℕ) : ℚ) - 10 := by
                push_cast; field_simp [hn_ne]
        linarith
      simp [Y, hz 0, hz 1]
    have hX₁ : X j₁ = 0 := by
      have hz : ∀ s : Fin 2, x (nodeIdx n j₁ s) = 0 := by
        intro s
        by_contra hxs
        have hpos : 0 < x (nodeIdx n j₁ s) := lt_of_le_of_ne (hx.1 _) (Ne.symm hxs)
        have hmax := hbr.2.2.1 (nodeIdx n j₁ s) hpos
        have hpay_eq : J.rowPurePayoff (nodeIdx n j₁ s) y = v₁ := by
          have h1 := hrow (nodeIdx n j₁ s)
          have h2 : v₁ ≤ J.rowPurePayoff (nodeIdx n j₁ s) y := by
            calc v₁ = ∑ k, x k * J.rowPurePayoff k y := rfl
              _ ≤ ∑ k, x k * J.rowPurePayoff (nodeIdx n j₁ s) y :=
                Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hmax k) (hx.1 k)
              _ = J.rowPurePayoff (nodeIdx n j₁ s) y := by rw [← Finset.sum_mul, hx.2, one_mul]
          linarith
        rw [rowPurePayoff_eq I hn j₁ s y] at hpay_eq
        have hpoly := (rowPolySum_nonneg_le_three I j₁ s hy).2
        change _ + ((10 * n : ℕ) : ℚ) * Y j₁ = v₁ at hpay_eq
        rw [hY₁, mul_zero, add_zero] at hpay_eq
        linarith
      simp [X, hz 0, hz 1]
    have hinv_pos : (0 : ℚ) < (1 : ℚ) / (n : ℚ) := div_pos one_pos hn_pos
    linarith
  have hcol_band : ∀ j, ((10 * n : ℕ) : ℚ) * (1 - X j) ≤ v₂ ∧
      v₂ ≤ ((10 * n : ℕ) : ℚ) * (1 - X j) + 1 := by
    intro j
    have hYj := hY_pos j
    have hex : ∃ t : Fin 2, 0 < y (nodeIdx n j t) := by
      by_contra h
      push Not at h
      have h0 : y (nodeIdx n j 0) ≤ 0 := h 0
      have h1 : y (nodeIdx n j 1) ≤ 0 := h 1
      linarith [hy.1 (nodeIdx n j 0), hy.1 (nodeIdx n j 1)]
    obtain ⟨t, ht⟩ := hex
    have hmax := hbr.2.2.2 (nodeIdx n j t) ht
    have hpay_eq : J.colPurePayoff x (nodeIdx n j t) = v₂ := by
      have h1 := hcol (nodeIdx n j t)
      have h2 : v₂ ≤ J.colPurePayoff x (nodeIdx n j t) := by
        calc v₂ = ∑ k, J.colPurePayoff x k * y k := rfl
          _ ≤ ∑ k, J.colPurePayoff x (nodeIdx n j t) * y k :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hmax k) (hy.1 k)
          _ = J.colPurePayoff x (nodeIdx n j t) := by rw [← Finset.mul_sum, hy.2, mul_one]
      linarith
    rw [colPurePayoff_eq I hn x hx j t] at hpay_eq
    have hx0 : 0 ≤ x (nodeIdx n j t) := hx.1 _
    have hx1 : x (nodeIdx n j t) ≤ 1 := by
      rw [← hx.2]; exact Finset.single_le_sum (fun k _ => hx.1 k) (Finset.mem_univ _)
    constructor <;> linarith
  have hv₂_ub : (n : ℚ) * v₂ ≤ ((10 * n : ℕ) : ℚ) * ((n : ℚ) - 1) + (n : ℚ) := by
    calc (n : ℚ) * v₂ = ∑ _j : Fin n, v₂ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j : Fin n, (((10 * n : ℕ) : ℚ) * (1 - X j) + 1) :=
          Finset.sum_le_sum fun j _ => (hcol_band j).2
      _ = ((10 * n : ℕ) : ℚ) * ((n : ℚ) - ∑ j : Fin n, X j) + (n : ℚ) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_sub_distrib]
      _ = ((10 * n : ℕ) : ℚ) * ((n : ℚ) - 1) + (n : ℚ) := by rw [hXsum]
  have hX_lb : ∀ i, (9 : ℚ) / (10 * n : ℚ) ≤ X i := by
    intro i
    have hi := (hcol_band i).1
    have hmul : (n : ℚ) * (((10 * n : ℕ) : ℚ) * (1 - X i)) ≤
        ((10 * n : ℕ) : ℚ) * ((n : ℚ) - 1) + (n : ℚ) :=
      le_trans (mul_le_mul_of_nonneg_left hi hn_pos.le) hv₂_ub
    push_cast at hmul
    have hdiff : 10 * (n : ℚ) ^ 2 * X i ≥ 9 * (n : ℚ) := by nlinarith
    have hpos : 0 < 10 * (n : ℚ) ^ 2 := by positivity
    rw [div_le_iff₀ (by positivity)]
    have hq : (9 : ℚ) * (10 * (n : ℚ)) ≤
        X i * (10 * (n : ℚ)) * (10 * (n : ℚ)) := by nlinarith
    nlinarith
  have hX_pos : ∀ i, 0 < X i := fun i =>
    lt_of_lt_of_le (div_pos (by norm_num) (by linarith : (0 : ℚ) < 10 * (n : ℚ))) (hX_lb i)
  have hrow_band : ∀ i, ((10 * n : ℕ) : ℚ) * Y i ≤ v₁ ∧
      v₁ ≤ ((10 * n : ℕ) : ℚ) * Y i + 3 := by
    intro i
    have hXi := hX_pos i
    have hex : ∃ s : Fin 2, 0 < x (nodeIdx n i s) := by
      by_contra h
      push Not at h
      linarith [hx.1 (nodeIdx n i 0), hx.1 (nodeIdx n i 1), h 0, h 1]
    obtain ⟨s, hs⟩ := hex
    have hmax := hbr.2.2.1 (nodeIdx n i s) hs
    have hpay_eq : J.rowPurePayoff (nodeIdx n i s) y = v₁ := by
      have h1 := hrow (nodeIdx n i s)
      have h2 : v₁ ≤ J.rowPurePayoff (nodeIdx n i s) y := by
        calc v₁ = ∑ k, x k * J.rowPurePayoff k y := rfl
          _ ≤ ∑ k, x k * J.rowPurePayoff (nodeIdx n i s) y :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hmax k) (hx.1 k)
          _ = J.rowPurePayoff (nodeIdx n i s) y := by rw [← Finset.sum_mul, hx.2, one_mul]
      linarith
    rw [rowPurePayoff_eq I hn i s y] at hpay_eq
    have hpoly := rowPolySum_nonneg_le_three I i s hy
    change _ + ((10 * n : ℕ) : ℚ) * Y i = v₁ at hpay_eq
    constructor <;> linarith [hpoly.1, hpoly.2]
  have hv₁_lb : ((10 * n : ℕ) : ℚ) ≤ (n : ℚ) * v₁ := by
    calc ((10 * n : ℕ) : ℚ) = ∑ i : Fin n, ((10 * n : ℕ) : ℚ) * Y i := by
          rw [← Finset.mul_sum, hYsum, mul_one]
      _ ≤ ∑ _i : Fin n, v₁ := Finset.sum_le_sum fun i _ => (hrow_band i).1
      _ = (n : ℚ) * v₁ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hv₁_ub : (n : ℚ) * v₁ ≤ ((10 * n : ℕ) : ℚ) + 3 * (n : ℚ) := by
    calc (n : ℚ) * v₁ = ∑ _i : Fin n, v₁ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : Fin n, (((10 * n : ℕ) : ℚ) * Y i + 3) :=
          Finset.sum_le_sum fun i _ => (hrow_band i).2
      _ = ((10 * n : ℕ) : ℚ) * (∑ i : Fin n, Y i) + 3 * (n : ℚ) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
          ring
      _ = ((10 * n : ℕ) : ℚ) + 3 * (n : ℚ) := by rw [hYsum, mul_one]
  refine ⟨hX_lb, fun j => ⟨?_, ?_⟩⟩
  · have hj := (hrow_band j).2
    have hmul : ((10 * n : ℕ) : ℚ) ≤ (n : ℚ) * (((10 * n : ℕ) : ℚ) * Y j + 3) :=
      hv₁_lb.trans (mul_le_mul_of_nonneg_left hj hn_pos.le)
    push_cast at hmul
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · have hj := (hrow_band j).1
    have hmul : (n : ℚ) * (((10 * n : ℕ) : ℚ) * Y j) ≤
        ((10 * n : ℕ) : ℚ) + 3 * (n : ℚ) :=
      (mul_le_mul_of_nonneg_left hj hn_pos.le).trans hv₁_ub
    push_cast at hmul
    rw [le_div_iff₀ (by positivity)]
    nlinarith

/-- Every exact Nash equilibrium of `toBimatrixInstance ⟨n, I⟩` decodes to a satisfying
assignment of `I`. -/
private lemma isSolution_backPureCircuit_pos {n : ℕ} (hn : n ≠ 0) (I : Instance norPurify n)
    (s : BimatrixNash.Candidate (2 * n) (2 * n))
    (hs : ({ A := bimatrixA I, B := bimatrixB n, hm := by omega, hn := by omega } :
      BimatrixNash.Instance (2 * n) (2 * n)).IsSolution s) :
    I.IsSolution (fun i => decodePureCircuit s.1 i) := by
  rcases s with ⟨x, y⟩
  set J : BimatrixNash.Instance (2 * n) (2 * n) :=
    { A := bimatrixA I, B := bimatrixB n, hm := by omega, hn := by omega }
  have hmb := mass_bounds I hn hs
  · have hX_lb := hmb.1
    have hY_band := hmb.2
    have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hX_pos : ∀ i, 0 < x (nodeIdx n i 0) + x (nodeIdx n i 1) := fun i =>
      lt_of_lt_of_le (div_pos (by norm_num) (by linarith : (0 : ℚ) < 10 * (n : ℚ))) (hX_lb i)
    have hY_pos : ∀ j, 0 < y (nodeIdx n j 0) + y (nodeIdx n j 1) := fun j =>
      lt_of_lt_of_le (div_pos (by norm_num) (by linarith : (0 : ℚ) < 10 * (n : ℚ)))
        (hY_band j).1
    have hcopy0 : ∀ i : Fin n, decodePureCircuit x i = .zero →
        y (nodeIdx n i 1) = 0 ∧ y (nodeIdx n i 0) = y (nodeIdx n i 0) + y (nodeIdx n i 1) := by
      intro i hi
      simp only [decodePureCircuit] at hi
      split_ifs at hi with hx0 hx1
      have hx0_pos : 0 < x (nodeIdx n i 0) := lt_of_le_of_ne (hs.1.1 _) (Ne.symm hx0)
      have hy1 : y (nodeIdx n i 1) = 0 := by
        refine colPurePayoff_lt_implies_zero J hs (j := nodeIdx n i 1) (j' := nodeIdx n i 0) ?_
        rw [colPurePayoff_eq I hn x hs.1 i 1, colPurePayoff_eq I hn x hs.1 i 0]
        linarith
      exact ⟨hy1, by linarith⟩
    have hcopy1 : ∀ i : Fin n, decodePureCircuit x i = .one →
        y (nodeIdx n i 0) = 0 ∧ y (nodeIdx n i 1) = y (nodeIdx n i 0) + y (nodeIdx n i 1) := by
      intro i hi
      simp only [decodePureCircuit] at hi
      split_ifs at hi with hx0 hx1
      have hx1_pos : 0 < x (nodeIdx n i 1) := by linarith [hX_pos i]
      have hy0 : y (nodeIdx n i 0) = 0 := by
        refine colPurePayoff_lt_implies_zero J hs (j := nodeIdx n i 0) (j' := nodeIdx n i 1) ?_
        rw [colPurePayoff_eq I hn x hs.1 i 0, colPurePayoff_eq I hn x hs.1 i 1]
        linarith
      exact ⟨hy0, by linarith⟩
    have hdec_zero : ∀ i : Fin n, x (nodeIdx n i 0) ≠ 0 → x (nodeIdx n i 1) = 0 →
        decodePureCircuit x i = .zero := by
      intro i h0 h1
      simp [decodePureCircuit, h0, h1]
    have hdec_one : ∀ i : Fin n, x (nodeIdx n i 0) = 0 → decodePureCircuit x i = .one := by
      intro i h0
      simp [decodePureCircuit, h0]
    intro g hg
    have hgall := I.allowed g hg
    have hgdist := I.distinct g hg
    cases g with
    | nor u v w =>
      have huv : u ≠ v := hgdist.1
      have hgw : gateOfNode I w = Gate.nor u v w :=
        (eq_gateOfNode I w hg (by simp [Gate.outputs])).symm
      have hpay0 : J.rowPurePayoff (nodeIdx n w 0) y =
          3 * y (nodeIdx n u 1) + 3 * y (nodeIdx n v 1) +
            (10 * n : ℕ) * (y (nodeIdx n w 0) + y (nodeIdx n w 1)) := by
        rw [rowPurePayoff_eq I hn w 0 y, hgw]
        have hsum : (∑ j : Fin n,
            (gatePolyPayoff (Gate.nor u v w) w j 0 0 * y (nodeIdx n j 0) +
              gatePolyPayoff (Gate.nor u v w) w j 0 1 * y (nodeIdx n j 1))) =
            3 * y (nodeIdx n u 1) + 3 * y (nodeIdx n v 1) := by
          have hsub : ∀ j : Fin n,
              gatePolyPayoff (Gate.nor u v w) w j 0 0 * y (nodeIdx n j 0) +
                gatePolyPayoff (Gate.nor u v w) w j 0 1 * y (nodeIdx n j 1) =
                if j = u ∨ j = v then 3 * y (nodeIdx n j 1) else 0 := by
            intro j
            by_cases hju : j = u <;> by_cases hjv : j = v <;>
              simp [gatePolyPayoff, hju, hjv]
          simp_rw [hsub]
          have hfil : Finset.univ.filter (fun j : Fin n => j = u ∨ j = v) = {u, v} := by
            ext j; simp
          rw [← Finset.sum_filter, hfil, Finset.sum_pair huv]
        rw [hsum]
      have hpay1 : J.rowPurePayoff (nodeIdx n w 1) y =
          y (nodeIdx n u 0) + y (nodeIdx n v 0) +
            (10 * n : ℕ) * (y (nodeIdx n w 0) + y (nodeIdx n w 1)) := by
        rw [rowPurePayoff_eq I hn w 1 y, hgw]
        have hsum : (∑ j : Fin n,
            (gatePolyPayoff (Gate.nor u v w) w j 1 0 * y (nodeIdx n j 0) +
              gatePolyPayoff (Gate.nor u v w) w j 1 1 * y (nodeIdx n j 1))) =
            y (nodeIdx n u 0) + y (nodeIdx n v 0) := by
          have hsub : ∀ j : Fin n,
              gatePolyPayoff (Gate.nor u v w) w j 1 0 * y (nodeIdx n j 0) +
                gatePolyPayoff (Gate.nor u v w) w j 1 1 * y (nodeIdx n j 1) =
                if j = u ∨ j = v then y (nodeIdx n j 0) else 0 := by
            intro j
            by_cases hju : j = u <;> by_cases hjv : j = v <;>
              simp [gatePolyPayoff, hju, hjv]
          simp_rw [hsub]
          have hfil : Finset.univ.filter (fun j : Fin n => j = u ∨ j = v) = {u, v} := by
            ext j; simp
          rw [← Finset.sum_filter, hfil, Finset.sum_pair huv]
        rw [hsum]
      constructor
      · rintro ⟨hu0, hv0⟩
        obtain ⟨hu1_z, hu0_eq⟩ := hcopy0 u hu0
        obtain ⟨hv1_z, hv0_eq⟩ := hcopy0 v hv0
        have hx0 : x (nodeIdx n w 0) = 0 := by
          refine rowPurePayoff_lt_implies_zero J hs (i := nodeIdx n w 0) (i' := nodeIdx n w 1) ?_
          rw [hpay0, hpay1, hu1_z, hv1_z, hu0_eq, hv0_eq]
          linarith [hY_pos u, hY_pos v]
        exact hdec_one w hx0
      · rintro (hu1 | hv1)
        · obtain ⟨hu0_z, hu1_eq⟩ := hcopy1 u hu1
          have hx1 : x (nodeIdx n w 1) = 0 := by
            refine rowPurePayoff_lt_implies_zero J hs (i := nodeIdx n w 1) (i' := nodeIdx n w 0) ?_
            rw [hpay0, hpay1, hu0_z, hu1_eq]
            have hYu_lb := (hY_band u).1
            have hYv_ub := (hY_band v).2
            have hv0_le : y (nodeIdx n v 0) ≤ y (nodeIdx n v 0) + y (nodeIdx n v 1) :=
              le_add_of_nonneg_right (hs.2.1.1 _)
            have hv1_ge : 0 ≤ y (nodeIdx n v 1) := hs.2.1.1 _
            have hcmp : (13 : ℚ) / (10 * n : ℚ) < 3 * ((7 : ℚ) / (10 * n : ℚ)) := by
              have hn0 : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
              have h13 : (13 : ℚ) / (10 * (n : ℚ)) < 21 / (10 * (n : ℚ)) :=
                div_lt_div_of_pos_right (by norm_num) (by positivity)
              have h21 : 3 * ((7 : ℚ) / (10 * (n : ℚ))) = 21 / (10 * (n : ℚ)) := by ring
              linarith
            linarith
          have hx0 : x (nodeIdx n w 0) ≠ 0 := by linarith [hX_pos w]
          exact hdec_zero w hx0 hx1
        · obtain ⟨hv0_z, hv1_eq⟩ := hcopy1 v hv1
          have hx1 : x (nodeIdx n w 1) = 0 := by
            refine rowPurePayoff_lt_implies_zero J hs (i := nodeIdx n w 1) (i' := nodeIdx n w 0) ?_
            rw [hpay0, hpay1, hv0_z, hv1_eq]
            have hYv_lb := (hY_band v).1
            have hYu_ub := (hY_band u).2
            have hu0_le : y (nodeIdx n u 0) ≤ y (nodeIdx n u 0) + y (nodeIdx n u 1) :=
              le_add_of_nonneg_right (hs.2.1.1 _)
            have hu1_ge : 0 ≤ y (nodeIdx n u 1) := hs.2.1.1 _
            have hcmp : (13 : ℚ) / (10 * n : ℚ) < 3 * ((7 : ℚ) / (10 * n : ℚ)) := by
              have hn0 : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
              have h13 : (13 : ℚ) / (10 * (n : ℚ)) < 21 / (10 * (n : ℚ)) :=
                div_lt_div_of_pos_right (by norm_num) (by positivity)
              have h21 : 3 * ((7 : ℚ) / (10 * (n : ℚ))) = 21 / (10 * (n : ℚ)) := by ring
              linarith
            linarith
          have hx0 : x (nodeIdx n w 0) ≠ 0 := by linarith [hX_pos w]
          exact hdec_zero w hx0 hx1
    | purify u v w =>
      have hvw : v ≠ w := hgdist.2.2
      have hgv : gateOfNode I v = Gate.purify u v w :=
        (eq_gateOfNode I v hg (by simp [Gate.outputs])).symm
      have hgw : gateOfNode I w = Gate.purify u v w :=
        (eq_gateOfNode I w hg (by simp [Gate.outputs])).symm
      have hv_pay0 : J.rowPurePayoff (nodeIdx n v 0) y =
          y (nodeIdx n u 0) + (10 * n : ℕ) * (y (nodeIdx n v 0) + y (nodeIdx n v 1)) := by
        rw [rowPurePayoff_eq I hn v 0 y, hgv]
        have hsub : ∀ j : Fin n,
            gatePolyPayoff (Gate.purify u v w) v j 0 0 * y (nodeIdx n j 0) +
              gatePolyPayoff (Gate.purify u v w) v j 0 1 * y (nodeIdx n j 1) =
              if j = u then y (nodeIdx n u 0) else 0 := by
          intro j
          by_cases hju : j = u <;> simp [gatePolyPayoff, hju]
        simp [hsub]
      have hv_pay1 : J.rowPurePayoff (nodeIdx n v 1) y =
          3 * y (nodeIdx n u 1) + (10 * n : ℕ) * (y (nodeIdx n v 0) + y (nodeIdx n v 1)) := by
        rw [rowPurePayoff_eq I hn v 1 y, hgv]
        have hsub : ∀ j : Fin n,
            gatePolyPayoff (Gate.purify u v w) v j 1 0 * y (nodeIdx n j 0) +
              gatePolyPayoff (Gate.purify u v w) v j 1 1 * y (nodeIdx n j 1) =
              if j = u then 3 * y (nodeIdx n u 1) else 0 := by
          intro j
          by_cases hju : j = u <;> simp [gatePolyPayoff, hju]
        simp [hsub]
      have hw_pay0 : J.rowPurePayoff (nodeIdx n w 0) y =
          3 * y (nodeIdx n u 0) + (10 * n : ℕ) * (y (nodeIdx n w 0) + y (nodeIdx n w 1)) := by
        rw [rowPurePayoff_eq I hn w 0 y, hgw]
        have hsub : ∀ j : Fin n,
            gatePolyPayoff (Gate.purify u v w) w j 0 0 * y (nodeIdx n j 0) +
              gatePolyPayoff (Gate.purify u v w) w j 0 1 * y (nodeIdx n j 1) =
              if j = u then 3 * y (nodeIdx n u 0) else 0 := by
          intro j
          by_cases hju : j = u <;> simp [gatePolyPayoff, hju, hvw.symm]
        simp [hsub]
      have hw_pay1 : J.rowPurePayoff (nodeIdx n w 1) y =
          y (nodeIdx n u 1) + (10 * n : ℕ) * (y (nodeIdx n w 0) + y (nodeIdx n w 1)) := by
        rw [rowPurePayoff_eq I hn w 1 y, hgw]
        have hsub : ∀ j : Fin n,
            gatePolyPayoff (Gate.purify u v w) w j 1 0 * y (nodeIdx n j 0) +
              gatePolyPayoff (Gate.purify u v w) w j 1 1 * y (nodeIdx n j 1) =
              if j = u then y (nodeIdx n u 1) else 0 := by
          intro j
          by_cases hju : j = u <;> simp [gatePolyPayoff, hju, hvw.symm]
        simp [hsub]
      have hv_one_of_le : y (nodeIdx n u 0) ≤ y (nodeIdx n u 1) →
          decodePureCircuit x v = .one := by
        intro hle
        have hx0 : x (nodeIdx n v 0) = 0 := by
          refine rowPurePayoff_lt_implies_zero J hs (i := nodeIdx n v 0) (i' := nodeIdx n v 1) ?_
          rw [hv_pay0, hv_pay1]
          have hyu1_pos : 0 < y (nodeIdx n u 1) := by linarith [hY_pos u]
          linarith
        exact hdec_one v hx0
      have hw_zero_of_le : y (nodeIdx n u 1) ≤ y (nodeIdx n u 0) →
          decodePureCircuit x w = .zero := by
        intro hle
        have hx1 : x (nodeIdx n w 1) = 0 := by
          refine rowPurePayoff_lt_implies_zero J hs (i := nodeIdx n w 1) (i' := nodeIdx n w 0) ?_
          rw [hw_pay0, hw_pay1]
          have hyu0_pos : 0 < y (nodeIdx n u 0) := by linarith [hY_pos u]
          linarith
        exact hdec_zero w (by linarith [hX_pos w]) hx1
      constructor
      · rcases le_total (y (nodeIdx n u 0)) (y (nodeIdx n u 1)) with hle | hle
        · left; simp [Value.IsPure, hv_one_of_le hle]
        · right; simp [Value.IsPure, hw_zero_of_le hle]
      · intro hupure
        simp only [Value.IsPure] at hupure
        rcases hupure with hu0 | hu1
        · obtain ⟨hu1_z, hu0_eq⟩ := hcopy0 u hu0
          have hyu0_pos : 0 < y (nodeIdx n u 0) := by linarith [hY_pos u]
          have hv1 : x (nodeIdx n v 1) = 0 := by
            refine rowPurePayoff_lt_implies_zero J hs (i := nodeIdx n v 1) (i' := nodeIdx n v 0) ?_
            rw [hv_pay0, hv_pay1, hu1_z]
            linarith
          have hw1 : x (nodeIdx n w 1) = 0 := hw_zero_of_le (by linarith) |> fun _ => by
            refine rowPurePayoff_lt_implies_zero J hs (i := nodeIdx n w 1) (i' := nodeIdx n w 0) ?_
            rw [hw_pay0, hw_pay1, hu1_z]
            linarith
          exact ⟨by dsimp only; rw [hdec_zero v (by linarith [hX_pos v]) hv1, hu0],
            by dsimp only; rw [hdec_zero w (by linarith [hX_pos w]) hw1, hu0]⟩
        · obtain ⟨hu0_z, hu1_eq⟩ := hcopy1 u hu1
          have hyu1_pos : 0 < y (nodeIdx n u 1) := by linarith [hY_pos u]
          have hv0 : x (nodeIdx n v 0) = 0 := by
            refine rowPurePayoff_lt_implies_zero J hs (i := nodeIdx n v 0) (i' := nodeIdx n v 1) ?_
            rw [hv_pay0, hv_pay1, hu0_z]
            linarith
          have hw0 : x (nodeIdx n w 0) = 0 := by
            refine rowPurePayoff_lt_implies_zero J hs (i := nodeIdx n w 0) (i' := nodeIdx n w 1) ?_
            rw [hw_pay0, hw_pay1, hu0_z]
            linarith
          exact ⟨by dsimp only; rw [hdec_one v hv0, hu1],
            by dsimp only; rw [hdec_one w hw0, hu1]⟩
    | copy u v => simp [Gate.type, norPurify] at hgall
    | not u v => simp [Gate.type, norPurify] at hgall
    | or u v w => simp [Gate.type, norPurify] at hgall
    | and u v w => simp [Gate.type, norPurify] at hgall
    | nand u v w => simp [Gate.type, norPurify] at hgall

/-- Every exact Nash equilibrium of `toBimatrixInstance ⟨n, I⟩` decodes to a satisfying
assignment of `I`. -/
theorem isSolution_backPureCircuit (x : Σ n, Instance norPurify n)
    (s : BimatrixNash.Candidate (toBimatrixInstance x).1 (toBimatrixInstance x).2.1)
    (hs : (toBimatrixInstance x).2.2.IsSolution s) :
    x.2.IsSolution (backPureCircuit x s) := by
  rcases x with ⟨_ | n, I⟩
  · intro g hg
    cases g <;> rename_i u _ <;> exact Fin.elim0 u
  · exact isSolution_backPureCircuit_pos (Nat.succ_ne_zero n) I s hs

end Soundness

/-- Untimed reduction from `PureCircuit.problem norPurify` to `BimatrixNash.problem`. -/
noncomputable def pureCircuitToBimatrix :
    TfnpLean.Reduction (PureCircuit.problem norPurify) BimatrixNash.problem where
  f := toBimatrixInstance
  g := backPureCircuit
  correct := isSolution_backPureCircuit

end TfnpLean.PureCircuit
