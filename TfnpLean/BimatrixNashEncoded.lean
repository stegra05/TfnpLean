/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.PolyTime
public import TfnpLean.Problems
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat

/-!
# Bimatrix Nash as an encoded problem

Binary encoding of rational bimatrix games and polynomial-length rational Nash equilibrium
witnesses (`docs/DESIGN.md`, D27, D37).

Because degenerate bimatrix games admit arbitrary rational mixed equilibria of unbounded bit
length, `BimatrixNash.encoded` attaches an explicit polynomial witness-length bound
`witnessBound L = 256 * L ^ 3 + 256` to `IsSolution`, matching `[DGP09, Section 3.1, p. 201]`
(`S_x ⊆ Σ^{|x|^k}`).

## Main definitions

* `BimatrixNash.RawBimatrix`, `BimatrixNash.encRawBimatrix`: matrices as lists of lists of `ℚ`.
* `BimatrixNash.RawCandidate`, `BimatrixNash.encRawCandidate`: strategy pairs as lists of `ℚ`.
* `BimatrixNash.witnessBound`: cubic upper bound on valid encoded Nash witnesses.
* `BimatrixNash.boundedProblem`: `BimatrixNash.problem` restricted to polynomially bounded
  witnesses.
* `BimatrixNash.encoded`: encoded bimatrix Nash search problem.
* `BimatrixNash.partialDecodeRat`, `BimatrixNash.partialDecodeCandidate`: strict
  polynomial-time decoders for `encRat` and `encRawCandidate`.

## Main statements

* `BimatrixNash.rawInstance_injective`, `BimatrixNash.rawCandidate_injective`: injectivity of
  the raw encodings.
* `BimatrixNash.dim_le_length_encRawBimatrix`, `BimatrixNash.den_prod_lt_two_pow_length`:
  dimension and denominator-product bounds in terms of encoded input length `L`.

## References

* [C. Daskalakis, P. W. Goldberg, C. H. Papadimitriou, *The complexity of computing a Nash
  equilibrium*, SIAM J. Comput. 39(1), 2009, Section 3.1, p. 201][DGP09]
* [C. H. Papadimitriou, *On the complexity of the parity argument and other inefficient
  proofs of existence*, JCSS 48(3), 1994, Theorem 8][Pap94]
-/

@[expose] public section

namespace TfnpLean.BimatrixNash

open Turing.MultiTapeTM

/-! ### Raw representations and bit-string encodings -/

/-- A rational bimatrix game written as two lists of rows `(A, B)`. -/
abbrev RawBimatrix := List (List ℚ) × List (List ℚ)

/-- Bit-string encoding of a raw bimatrix game using binary rationals (`encRat`). -/
abbrev encRawBimatrix : RawBimatrix ↪ List Bool :=
  encPair (encList (encList encRat)) (encList (encList encRat))

/-- Convert a typed `BimatrixNash.Instance` into lists of rows `(A, B)`. -/
def rawInstance (x : Σ m n, Instance m n) : RawBimatrix :=
  (List.ofFn fun i : Fin x.1 => List.ofFn fun j : Fin x.2.1 => x.2.2.A i j,
   List.ofFn fun i : Fin x.1 => List.ofFn fun j : Fin x.2.1 => x.2.2.B i j)

private theorem list_ofFn_fin_eq {k₁ k₂ : ℕ} {α : Type*} {f₁ : Fin k₁ → α} {f₂ : Fin k₂ → α}
    (h : List.ofFn f₁ = List.ofFn f₂) : k₁ = k₂ := by
  have hlen := congrArg List.length h
  simpa only [List.length_ofFn] using hlen

theorem rawInstance_injective : Function.Injective rawInstance := by
  rintro ⟨m₁, n₁, I₁⟩ ⟨m₂, n₂, I₂⟩ h
  simp only [rawInstance, Prod.mk.injEq] at h
  obtain ⟨hA, hB⟩ := h
  obtain rfl : m₁ = m₂ := list_ofFn_fin_eq hA
  have hn_eq : n₁ = n₂ := by
    have h0 : (List.ofFn fun i : Fin m₁ => List.ofFn fun j : Fin n₁ => I₁.A i j).getD 0 [] =
        (List.ofFn fun i : Fin m₁ => List.ofFn fun j : Fin n₂ => I₂.A i j).getD 0 [] :=
      congrArg (fun rows => rows.getD 0 []) hA
    have h0' : (List.ofFn fun j : Fin n₁ => I₁.A ⟨0, I₁.hm⟩ j) =
        (List.ofFn fun j : Fin n₂ => I₂.A ⟨0, I₂.hm⟩ j) := by
      simpa [List.getD_eq_getElem?_getD, I₁.hm] using h0
    exact list_ofFn_fin_eq h0'
  subst hn_eq
  have hA' : I₁.A = I₂.A := by
    funext i j
    have hi := congrArg (fun rows => (rows.getD i.val []).getD j.val 0) hA
    simpa [List.getD_eq_getElem?_getD, i.isLt, j.isLt] using hi
  have hB' : I₁.B = I₂.B := by
    funext i j
    have hi := congrArg (fun rows => (rows.getD i.val []).getD j.val 0) hB
    simpa [List.getD_eq_getElem?_getD, i.isLt, j.isLt] using hi
  cases I₁
  cases I₂
  simp only at hA' hB'
  subst hA'
  subst hB'
  rfl

/-- A candidate strategy pair written as two lists of rationals. -/
abbrev RawCandidate := List ℚ × List ℚ

/-- Bit-string encoding of a candidate strategy pair. -/
abbrev encRawCandidate : RawCandidate ↪ List Bool :=
  encPair (encList encRat) (encList encRat)

/-- Convert a typed strategy pair into lists of rationals. -/
def rawCandidate {m n : ℕ} (s : Candidate m n) : RawCandidate :=
  (List.ofFn s.1, List.ofFn s.2)

theorem rawCandidate_injective {m n : ℕ} : Function.Injective (rawCandidate (m := m) (n := n)) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  simp only [rawCandidate, Prod.mk.injEq] at h
  exact Prod.ext (List.ofFn_injective h.1) (List.ofFn_injective h.2)

/-- Polynomial witness-length bound on encoded Nash equilibrium candidates. -/
def witnessBound (L : ℕ) : ℕ := 256 * L ^ 3 + 256

/-- Bimatrix Nash as a search problem with polynomially bounded rational witnesses
[DGP09, Section 3.1, p. 201]. -/
def boundedProblem : SearchProblem where
  Instance := Σ m n, Instance m n
  Solution x := Candidate x.1 x.2.1
  IsSolution x s :=
    x.2.2.IsSolution s ∧
      (encRawCandidate (rawCandidate s)).length ≤
        witnessBound (encRawBimatrix (rawInstance x)).length

/-- Bimatrix Nash with binary rational encoding of payoff matrices and strategy pairs. -/
def encoded : EncodedProblem where
  toSearchProblem := boundedProblem
  encInstance :=
    (⟨rawInstance, rawInstance_injective⟩ : (Σ m n, Instance m n) ↪ RawBimatrix).trans
      encRawBimatrix
  encSolution _ :=
    (⟨rawCandidate, rawCandidate_injective⟩ : Candidate _ _ ↪ RawCandidate).trans
      encRawCandidate

/-! ### Strict partial decoders -/

/-- Strict polynomial-time partial decoder for canonical rational bit strings `encRat`. -/
def partialDecodeRat : PartialDecoder encRat :=
  let dPair := PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.intBin)
    (PartialDecoder.ofDecoder Decoder.nat)
  PartialDecoder.checked
    (fun word => (dPair.decode word).elim none fun p => some (Rat.divInt p.1 p.2))
    (fun q => by
      change ((dPair.decode (encRatData (q.num, q.den))).elim none
        fun p => some (Rat.divInt p.1 p.2)) = some q
      rw [dPair.decode_enc]
      simp [Rat.divInt_eq_div, Rat.num_div_den])
    (by
      have hd := dPair.computable
      have hbody : ComputableInPolyTime
          (fun p : List Bool × (ℤ × ℕ) => some (Rat.divInt p.2.1 p.2.2))
          (encPair encBits encRatData) (encOption encRat) := by
        have hp := ComputableInPolyTime.snd encBits encRatData
        have h1 : ComputableInPolyTime (fun p : List Bool × (ℤ × ℕ) => p.2.1)
            (encPair encBits encRatData) encIntBin := hp.fst'
        have h2 : ComputableInPolyTime (fun p : List Bool × (ℤ × ℕ) => (p.2.2 : ℤ))
            (encPair encBits encRatData) encIntBin :=
          ComputableInPolyTime.intBin_natCast.comp hp.snd'
        exact (ComputableInPolyTime.optionSome encRat).comp
          (ComputableInPolyTime.rat_divInt' h1 h2)
      exact hd.optionElimWithInput (ComputableInPolyTime.const none) hbody)

/-- Strict polynomial-time partial decoder for encoded strategy pairs `encRawCandidate`. -/
def partialDecodeCandidate : PartialDecoder encRawCandidate :=
  PartialDecoder.pair (PartialDecoder.list partialDecodeRat) (PartialDecoder.list partialDecodeRat)

/-! ### Size and denominator-product bounds -/

private theorem list_prod_den_le_two_pow {l : List ℚ} :
    (l.map Rat.den).prod ≤ 2 ^ (encList encRat l).length := by
  induction l with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.prod_cons, encList_cons, List.length_append, length_frame]
    have hq : q.den ≤ 2 ^ (encRat q).length := (den_lt_two_pow_length_encRat q).le
    have hmul : q.den * (qs.map Rat.den).prod ≤
        2 ^ (encRat q).length * 2 ^ (encList encRat qs).length :=
      Nat.mul_le_mul hq ih
    have hexp : (encRat q).length + (encList encRat qs).length ≤
        2 * (encRat q).length + 1 + (encList encRat qs).length := by omega
    rw [← pow_add] at hmul
    exact hmul.trans (Nat.pow_le_pow_right (by omega) hexp)

private theorem matrix_list_prod_den_le_two_pow {rows : List (List ℚ)} :
    (rows.flatten.map Rat.den).prod ≤ 2 ^ (encList (encList encRat) rows).length := by
  induction rows with
  | nil => simp
  | cons row rs ih =>
    simp only [List.flatten_cons, List.map_append, List.prod_append, encList_cons,
      List.length_append, length_frame]
    have hrow : (row.map Rat.den).prod ≤ 2 ^ (encList encRat row).length :=
      list_prod_den_le_two_pow
    have hmul : (row.map Rat.den).prod * (rs.flatten.map Rat.den).prod ≤
        2 ^ (encList encRat row).length * 2 ^ (encList (encList encRat) rs).length :=
      Nat.mul_le_mul hrow ih
    have hexp : (encList encRat row).length + (encList (encList encRat) rs).length ≤
        2 * (encList encRat row).length + 1 + (encList (encList encRat) rs).length := by omega
    rw [← pow_add] at hmul
    exact hmul.trans (Nat.pow_le_pow_right (by omega) hexp)

/-- If every row of `rows` has length `n`, then
`rows.length * n ≤ (encList (encList encRat) rows).length`. -/
theorem rows_mul_cols_le_length {rows : List (List ℚ)} {n : ℕ}
    (hn : ∀ row ∈ rows, row.length = n) :
    rows.length * n ≤ (encList (encList encRat) rows).length := by
  induction rows with
  | nil => simp
  | cons row rs ih =>
    have h1 : row.length = n := hn row List.mem_cons_self
    have hrs : ∀ r ∈ rs, r.length = n := fun r hr => hn r (List.mem_cons_of_mem _ hr)
    have hlen_row : n ≤ (encList encRat row).length := by
      rw [← h1]
      exact SizedListEncoding.length_le (encA := encRat) row
    have ih' := ih hrs
    simp only [List.length_cons, encList_cons, List.length_append, length_frame]
    nlinarith

/-- For any encoded bimatrix instance `x = ⟨m, n, I⟩` with encoded length `L`, we have
`m ≤ L`, `n ≤ L`, `m * n ≤ L`, `m + n ≤ L`, `1 ≤ L`, and the flattened denominator products of
`A` and `B` are strictly less than `2 ^ L`. -/
theorem instance_size_bounds (x : Σ m n, Instance m n) :
    let L := (encoded.encInstance x).length
    x.1 ≤ L ∧ x.2.1 ≤ L ∧ x.1 * x.2.1 ≤ L ∧ x.1 + x.2.1 ≤ L ∧ 1 ≤ L ∧
      ((rawInstance x).1.flatten.map Rat.den).prod < 2 ^ L ∧
      ((rawInstance x).2.flatten.map Rat.den).prod < 2 ^ L ∧
      (∀ i j, (encRat (x.2.2.A i j)).length ≤ L) ∧
      (∀ i j, (encRat (x.2.2.B i j)).length ≤ L) := by
  rcases x with ⟨m, n, I⟩
  dsimp only [encoded, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk]
  set raw := rawInstance ⟨m, n, I⟩
  set L := (encRawBimatrix raw).length
  have hL_left : (encList (encList encRat) raw.1).length ≤ L :=
    length_le_encPair_left _ _ raw
  have hL_right : (encList (encList encRat) raw.2).length ≤ L :=
    length_le_encPair_right _ _ raw
  have hL_left_lt : (encList (encList encRat) raw.1).length < L := by
    simp only [L, length_encPair]; omega
  have hmn_le : m * n ≤ (encList (encList encRat) raw.1).length := by
    have hrows : raw.1.length = m := by simp [raw, rawInstance]
    have hcols : ∀ row ∈ raw.1, row.length = n := by
      intro row hrow
      simp only [raw, rawInstance, List.mem_ofFn] at hrow
      rcases hrow with ⟨i, rfl⟩
      simp
    simpa [hrows] using rows_mul_cols_le_length hcols
  have hmnL : m * n ≤ L := hmn_le.trans hL_left
  have hmL : m ≤ L := (Nat.le_mul_of_pos_right m I.hn).trans hmnL
  have hnL : n ≤ L := (Nat.le_mul_of_pos_left n I.hm).trans hmnL
  have hplusL : m + n ≤ L := by
    rcases Nat.eq_or_lt_of_le I.hm with hm1 | hm2
    · have : m = 1 := by omega
      subst this
      have hlen1 : (encList (encList encRat) raw.1).length ≥ n := by
        have hrow0 : (List.ofFn fun j : Fin n => I.A ⟨0, I.hm⟩ j) ∈ raw.1 := by
          simp only [raw, rawInstance, List.mem_ofFn]
          exact ⟨⟨0, I.hm⟩, rfl⟩
        have hmem := SizedListEncoding.length_elem_le
          (encA := encList encRat) (encL := encList (encList encRat)) raw.1 _ hrow0
        have hn' : n ≤ (encList encRat (List.ofFn fun j : Fin n => I.A ⟨0, I.hm⟩ j)).length := by
          simpa using SizedListEncoding.length_le (encA := encRat)
            (List.ofFn fun j : Fin n => I.A ⟨0, I.hm⟩ j)
        exact hn'.trans hmem
      have : L ≥ 2 * (encList (encList encRat) raw.1).length + 1 := by
        simp only [L, length_encPair]; omega
      omega
    · rcases Nat.eq_or_lt_of_le I.hn with hn1 | hn2
      · have : n = 1 := by omega
        subst this
        have : L ≥ 2 * (encList (encList encRat) raw.1).length + 1 := by
          simp only [L, length_encPair]; omega
        have hm1 : m ≤ (encList (encList encRat) raw.1).length := by
          simpa using hmn_le
        omega
      · have hprod : m + n ≤ m * n := by nlinarith
        exact hprod.trans hmnL
  have h1L : 1 ≤ L := le_trans I.hm hmL
  have hda : (raw.1.flatten.map Rat.den).prod < 2 ^ L :=
    matrix_list_prod_den_le_two_pow.trans_lt (Nat.pow_lt_pow_right (by omega) hL_left_lt)
  have hL_right_lt : (encList (encList encRat) raw.2).length < L := by
    have hpos : 0 < (encList (encList encRat) raw.1).length :=
      lt_of_lt_of_le (Nat.mul_pos I.hm I.hn) hmn_le
    simp only [L, length_encPair]; omega
  have hdb : (raw.2.flatten.map Rat.den).prod < 2 ^ L :=
    matrix_list_prod_den_le_two_pow.trans_lt (Nat.pow_lt_pow_right (by omega) hL_right_lt)
  have hencA : ∀ i j, (encRat (I.A i j)).length ≤ L := by
    intro i j
    have hrow : (List.ofFn fun j' : Fin n => I.A i j') ∈ raw.1 := by
      simp only [raw, rawInstance, List.mem_ofFn]
      exact ⟨i, rfl⟩
    have hcell : I.A i j ∈ List.ofFn fun j' : Fin n => I.A i j' := by
      simp only [List.mem_ofFn]
      exact ⟨j, rfl⟩
    exact ((SizedListEncoding.length_elem_le (encA := encRat) _ _ hcell).trans
      (SizedListEncoding.length_elem_le (encA := encList encRat) _ _ hrow)).trans hL_left
  have hencB : ∀ i j, (encRat (I.B i j)).length ≤ L := by
    intro i j
    have hrow : (List.ofFn fun j' : Fin n => I.B i j') ∈ raw.2 := by
      simp only [raw, rawInstance, List.mem_ofFn]
      exact ⟨i, rfl⟩
    have hcell : I.B i j ∈ List.ofFn fun j' : Fin n => I.B i j' := by
      simp only [List.mem_ofFn]
      exact ⟨j, rfl⟩
    exact ((SizedListEncoding.length_elem_le (encA := encRat) _ _ hcell).trans
      (SizedListEncoding.length_elem_le (encA := encList encRat) _ _ hrow)).trans hL_right
  exact ⟨hmL, hnL, hmnL, hplusL, h1L, hda, hdb, hencA, hencB⟩

end TfnpLean.BimatrixNash
