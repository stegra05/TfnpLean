/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.TFNP
public import TfnpLean.BimatrixNashEncoded
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.PolyTime.Int.DotProduct
public import CslibFrontier.Computability.PolyTime.Int.Table

/-!
# Result: Bimatrix Nash is in FNP

Proves `PolyBalanced` and `PolyVerifiable` for `BimatrixNash.encoded`, establishing
`BimatrixNash.encoded ∈ FNP`.

Verification clears denominators of the two payoff matrices and the decoded strategy pair
using binary integer arithmetic (`ListMatrix.dotProduct`, `ComputableInPolyTime.binary_prod`,
`Cslib.tabulateTable`), avoiding any rational division during checking.

## Main definitions

* `BimatrixNash.rawVerify`: executable polynomial-time verifier on `(RawBimatrix, List Bool)`.

## Main statements

* `BimatrixNash.encoded_polyBalanced`: valid witnesses satisfy the cubic `witnessBound`.
* `BimatrixNash.rawVerify_polyTime`: `rawVerify` is polynomial-time computable.
* `BimatrixNash.rawVerify_eq_true_iff`: `rawVerify` accepts iff `w` encodes a valid bounded
  Nash equilibrium.
* `BimatrixNash.encoded_polyVerifiable`: `BimatrixNash.encoded.PolyVerifiable`.
* `BimatrixNash.encoded_mem_FNP`: `BimatrixNash.encoded ∈ FNP`.

## References

* [C. Daskalakis, P. W. Goldberg, C. H. Papadimitriou, *The complexity of computing a Nash
  equilibrium*, SIAM J. Comput. 39(1), 2009, Section 3.1, p. 201][DGP09]
* [C. H. Papadimitriou, *On the complexity of the parity argument and other inefficient
  proofs of existence*, JCSS 48(3), 1994, Theorem 8][Pap94]
-/

@[expose] public section

namespace TfnpLean.BimatrixNash

open Cslib Mathlib.Tactic.Matrix
open Turing.MultiTapeTM ComputableInPolyTime

/-- Candidate witnesses satisfy the explicit cubic length bound `witnessBound`. -/
theorem encoded_polyBalanced : BimatrixNash.encoded.PolyBalanced := by
  refine ⟨Polynomial.C 256 * Polynomial.X ^ 3 + Polynomial.C 256, fun x s hs => ?_⟩
  change (encRawCandidate (rawCandidate s)).length ≤
    (Polynomial.C 256 * Polynomial.X ^ 3 + Polynomial.C 256).eval
      (encRawBimatrix (rawInstance x)).length
  simpa only [witnessBound, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] using hs.2

/-- Clear denominators of a list of rationals against a common natural multiple `D`. -/
def clearVec (xs : List ℚ) (D : ℕ) : List ℤ :=
  xs.map fun r => r.num * ((D / r.den : ℕ) : ℤ)

/-- Integer payoff matrix `A` scaled by `Da`, stored as `m × n` integer rows. -/
def scaleMatA (rawA : List (List ℚ)) (m n Da : ℕ) : List (List ℤ) :=
  tabulateTable m n fun i j =>
    let r := (rawA.getD i []).getD j 0
    r.num * ((Da / r.den : ℕ) : ℤ)

/-- Integer payoff matrix `Bᵀ` scaled by `Db`, stored as `n × m` integer rows so row `j`
contains column `j` of `B`. -/
def scaleMatBT (rawB : List (List ℚ)) (m n Db : ℕ) : List (List ℤ) :=
  tabulateTable n m fun j i =>
    let r := (rawB.getD i []).getD j 0
    r.num * ((Db / r.den : ℕ) : ℤ)

/-- Verifier core once the candidate has been decoded to `(xs, ys)`. -/
def rawVerifyDecoded (c : RawBimatrix) (xs ys : List ℚ) : Bool :=
  let m := c.1.length
  let n := (c.1.getD 0 []).length
  let Dx := (xs.map Rat.den).prod
  let Dy := (ys.map Rat.den).prod
  let Da := (c.1.flatten.map Rat.den).prod
  let Db := (c.2.flatten.map Rat.den).prod
  let X := clearVec xs Dx
  let Y := clearVec ys Dy
  let Aint := scaleMatA c.1 m n Da
  let BTint := scaleMatBT c.2 m n Db
  let rPay := Aint.map fun row => ListMatrix.dotProduct n row Y
  let cPay := BTint.map fun col => ListMatrix.dotProduct m col X
  let expR := ListMatrix.dotProduct m X rPay
  let expC := ListMatrix.dotProduct n Y cPay
  (0 < m && 0 < n && xs.length == m && ys.length == n) &&
    (xs.all (fun r => decide (0 ≤ r.num)) && ys.all (fun r => decide (0 ≤ r.num))) &&
    (X.sum == (Dx : ℤ) && Y.sum == (Dy : ℤ)) &&
    (rPay.all (fun v => decide ((Dx : ℤ) * v ≤ expR)) &&
      cPay.all (fun v => decide ((Dy : ℤ) * v ≤ expC)))

/-- Raw polynomial-time verifier on `(rawInstance x, w)`. -/
def rawVerify (q : RawBimatrix × List Bool) : Bool :=
  let L := (encRawBimatrix q.1).length
  decide (q.2.length ≤ witnessBound L) &&
    (partialDecodeCandidate.decode q.2).elim false fun p => rawVerifyDecoded q.1 p.1 p.2

/-! ### Polynomial-time certificates for `rawVerify` -/

section PolyTime

private theorem clearVec_polyTime {α : Type} {enc : α ↪ List Bool}
    {xs : α → List ℚ} {D : α → ℕ}
    (hxs : ComputableInPolyTime xs enc (encList encRat))
    (hD : ComputableInPolyTime D enc encNat) :
    ComputableInPolyTime (fun a => clearVec (xs a) (D a)) enc (encList encIntBin) := by
  unfold clearVec
  have hstep : ComputableInPolyTime
      (fun p : ℕ × ℚ => p.2.num * ((p.1 / p.2.den : ℕ) : ℤ))
      (encPair encNat encRat) encIntBin := by
    have hD' : ComputableInPolyTime (fun p : ℕ × ℚ => p.1) (encPair encNat encRat) encNat := by
      fun_prop
    have hr : ComputableInPolyTime (fun p : ℕ × ℚ => p.2) (encPair encNat encRat) encRat := by
      fun_prop
    have hnum : ComputableInPolyTime (fun p : ℕ × ℚ => p.2.num)
        (encPair encNat encRat) encIntBin := ComputableInPolyTime.rat_num.comp hr
    have hden : ComputableInPolyTime (fun p : ℕ × ℚ => p.2.den)
        (encPair encNat encRat) encNat := ComputableInPolyTime.rat_den.comp hr
    have hdiv : ComputableInPolyTime (fun p : ℕ × ℚ => p.1 / p.2.den)
        (encPair encNat encRat) encNat := ComputableInPolyTime.binary_div' hD' hden
    have hdivz : ComputableInPolyTime (fun p : ℕ × ℚ => ((p.1 / p.2.den : ℕ) : ℤ))
        (encPair encNat encRat) encIntBin := ComputableInPolyTime.intBin_natCast.comp hdiv
    exact ComputableInPolyTime.intBin_mul' hnum hdivz
  exact ComputableInPolyTime.mapWith hstep hD hxs

private theorem scaleMatA_polyTime {α : Type} {enc : α ↪ List Bool}
    {rawA : α → List (List ℚ)} {m n Da : α → ℕ}
    (hA : ComputableInPolyTime rawA enc (encList (encList encRat)))
    (hm : ComputableInPolyTime m enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary)
    (hDa : ComputableInPolyTime Da enc encNat) :
    ComputableInPolyTime (fun a => scaleMatA (rawA a) (m a) (n a) (Da a)) enc encIntTable := by
  unfold scaleMatA
  refine computableInPolyTime_tabulateTable hm hn ?_
  have hr : ComputableInPolyTime
      (fun p : TableIndex α => ((rawA p.ctx).getD p.row []).getD p.col 0)
      (encPair (encPair enc encUnary) encUnary) encRat := by
    have hrow : ComputableInPolyTime
        (fun q : α × ℕ => (rawA q.1).getD q.2 [])
        (encPair enc encUnary) (encList encRat) :=
      (ComputableInPolyTime.listGetD (encA := encList encRat) []).comp
        ((hA.comp (fst enc encUnary)).prod (snd enc encUnary))
    exact (ComputableInPolyTime.listGetD (encA := encRat) 0).comp
      ((hrow.comp (fst (encPair enc encUnary) encUnary)).prod
        (snd (encPair enc encUnary) encUnary))
  have hDa' : ComputableInPolyTime (fun p : TableIndex α => Da p.ctx)
      (encPair (encPair enc encUnary) encUnary) encNat :=
    hDa.comp ((fst enc encUnary).comp (fst (encPair enc encUnary) encUnary))
  have hnum := ComputableInPolyTime.rat_num.comp hr
  have hden := ComputableInPolyTime.rat_den.comp hr
  have hdivz := ComputableInPolyTime.intBin_natCast.comp
    (ComputableInPolyTime.binary_div' hDa' hden)
  exact ComputableInPolyTime.intBin_mul' hnum hdivz

private theorem scaleMatBT_polyTime {α : Type} {enc : α ↪ List Bool}
    {rawB : α → List (List ℚ)} {m n Db : α → ℕ}
    (hB : ComputableInPolyTime rawB enc (encList (encList encRat)))
    (hm : ComputableInPolyTime m enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary)
    (hDb : ComputableInPolyTime Db enc encNat) :
    ComputableInPolyTime (fun a => scaleMatBT (rawB a) (m a) (n a) (Db a)) enc encIntTable := by
  unfold scaleMatBT
  refine computableInPolyTime_tabulateTable hn hm ?_
  have hr : ComputableInPolyTime
      (fun p : TableIndex α => ((rawB p.ctx).getD p.col []).getD p.row 0)
      (encPair (encPair enc encUnary) encUnary) encRat := by
    have hrow : ComputableInPolyTime
        (fun p : TableIndex α => (rawB p.ctx).getD p.col [])
        (encPair (encPair enc encUnary) encUnary) (encList encRat) :=
      (ComputableInPolyTime.listGetD (encA := encList encRat) []).comp
        ((hB.comp ((fst enc encUnary).comp (fst (encPair enc encUnary) encUnary))).prod
          (snd (encPair enc encUnary) encUnary))
    exact (ComputableInPolyTime.listGetD (encA := encRat) 0).comp
      (hrow.prod ((snd enc encUnary).comp (fst (encPair enc encUnary) encUnary)))
  have hDb' : ComputableInPolyTime (fun p : TableIndex α => Db p.ctx)
      (encPair (encPair enc encUnary) encUnary) encNat :=
    hDb.comp ((fst enc encUnary).comp (fst (encPair enc encUnary) encUnary))
  have hnum := ComputableInPolyTime.rat_num.comp hr
  have hden := ComputableInPolyTime.rat_den.comp hr
  have hdivz := ComputableInPolyTime.intBin_natCast.comp
    (ComputableInPolyTime.binary_div' hDb' hden)
  exact ComputableInPolyTime.intBin_mul' hnum hdivz

private theorem rawVerifyDecoded_polyTime :
    ComputableInPolyTime (fun p : RawBimatrix × (List ℚ × List ℚ) =>
      rawVerifyDecoded p.1 p.2.1 p.2.2)
      (encPair encRawBimatrix encRawCandidate) encBool := by
  unfold rawVerifyDecoded
  set encIn := encPair encRawBimatrix encRawCandidate
  have hcA : ComputableInPolyTime (fun p : RawBimatrix × RawCandidate => p.1.1)
      encIn (encList (encList encRat)) := (fst _ _).fst'
  have hcB : ComputableInPolyTime (fun p : RawBimatrix × RawCandidate => p.1.2)
      encIn (encList (encList encRat)) := (fst _ _).snd'
  have hxs : ComputableInPolyTime (fun p : RawBimatrix × RawCandidate => p.2.1)
      encIn (encList encRat) := (snd _ _).fst'
  have hys : ComputableInPolyTime (fun p : RawBimatrix × RawCandidate => p.2.2)
      encIn (encList encRat) := (snd _ _).snd'
  have hm : ComputableInPolyTime (fun p : RawBimatrix × RawCandidate => p.1.1.length)
      encIn encUnary := (length_list (encList encRat)).comp hcA
  have hn : ComputableInPolyTime (fun p : RawBimatrix × RawCandidate => (p.1.1.getD 0 []).length)
      encIn encUnary :=
    (length_list encRat).comp
      ((listGetD (encA := encList encRat) []).comp (hcA.prod (const 0)))
  have hDx : ComputableInPolyTime (fun p : RawBimatrix × RawCandidate => (p.2.1.map Rat.den).prod)
      encIn encNat := binary_prod.comp ((ComputableInPolyTime.map rat_den).comp hxs)
  have hDy : ComputableInPolyTime (fun p : RawBimatrix × RawCandidate => (p.2.2.map Rat.den).prod)
      encIn encNat := binary_prod.comp ((ComputableInPolyTime.map rat_den).comp hys)
  have hDa : ComputableInPolyTime
      (fun p : RawBimatrix × RawCandidate => (p.1.1.flatten.map Rat.den).prod) encIn encNat :=
    binary_prod.comp ((ComputableInPolyTime.map rat_den).comp ((flatten encRat).comp hcA))
  have hDb : ComputableInPolyTime
      (fun p : RawBimatrix × RawCandidate => (p.1.2.flatten.map Rat.den).prod) encIn encNat :=
    binary_prod.comp ((ComputableInPolyTime.map rat_den).comp ((flatten encRat).comp hcB))
  have hX := clearVec_polyTime hxs hDx
  have hY := clearVec_polyTime hys hDy
  have hAint := scaleMatA_polyTime hcA hm hn hDa
  have hBTint := scaleMatBT_polyTime hcB hm hn hDb
  have hrPay : ComputableInPolyTime
      (fun p : RawBimatrix × RawCandidate =>
        (scaleMatA p.1.1 p.1.1.length (p.1.1.getD 0 []).length (p.1.1.flatten.map Rat.den).prod).map
          fun row => ListMatrix.dotProduct (p.1.1.getD 0 []).length row
            (clearVec p.2.2 (p.2.2.map Rat.den).prod))
      encIn (encList encIntBin) := by
    have hdot : ComputableInPolyTime
        (fun q : (ℕ × List ℤ) × List ℤ => ListMatrix.dotProduct q.1.1 q.2 q.1.2)
        (encPair (encPair encUnary (encList encIntBin)) (encList encIntBin)) encIntBin := by
      have h1 : ComputableInPolyTime (fun q : (ℕ × List ℤ) × List ℤ =>
          (q.1.1, (q.2, q.1.2)))
          (encPair (encPair encUnary (encList encIntBin)) (encList encIntBin))
          (encPair encUnary (encPair (encList encIntBin) (encList encIntBin))) := by
        fun_prop
      exact listDotProduct.comp h1
    exact mapWith hdot (hn.prod hY) hAint
  have hcPay : ComputableInPolyTime
      (fun p : RawBimatrix × RawCandidate =>
        (scaleMatBT p.1.2 p.1.1.length (p.1.1.getD 0 []).length
            (p.1.2.flatten.map Rat.den).prod).map
          fun col => ListMatrix.dotProduct p.1.1.length col
            (clearVec p.2.1 (p.2.1.map Rat.den).prod))
      encIn (encList encIntBin) := by
    have hdot : ComputableInPolyTime
        (fun q : (ℕ × List ℤ) × List ℤ => ListMatrix.dotProduct q.1.1 q.2 q.1.2)
        (encPair (encPair encUnary (encList encIntBin)) (encList encIntBin)) encIntBin := by
      have h1 : ComputableInPolyTime (fun q : (ℕ × List ℤ) × List ℤ =>
          (q.1.1, (q.2, q.1.2)))
          (encPair (encPair encUnary (encList encIntBin)) (encList encIntBin))
          (encPair encUnary (encPair (encList encIntBin) (encList encIntBin))) := by
        fun_prop
      exact listDotProduct.comp h1
    exact mapWith hdot (hm.prod hX) hBTint
  have hexpR : ComputableInPolyTime
      (fun p : RawBimatrix × RawCandidate =>
        ListMatrix.dotProduct p.1.1.length
          (clearVec p.2.1 (p.2.1.map Rat.den).prod)
          ((scaleMatA p.1.1 p.1.1.length (p.1.1.getD 0 []).length
              (p.1.1.flatten.map Rat.den).prod).map
            fun row => ListMatrix.dotProduct (p.1.1.getD 0 []).length row
              (clearVec p.2.2 (p.2.2.map Rat.den).prod)))
      encIn encIntBin :=
    listDotProduct.comp (hm.prod (hX.prod hrPay))
  have hexpC : ComputableInPolyTime
      (fun p : RawBimatrix × RawCandidate =>
        ListMatrix.dotProduct (p.1.1.getD 0 []).length
          (clearVec p.2.2 (p.2.2.map Rat.den).prod)
          ((scaleMatBT p.1.2 p.1.1.length (p.1.1.getD 0 []).length
              (p.1.2.flatten.map Rat.den).prod).map
            fun col => ListMatrix.dotProduct p.1.1.length col
              (clearVec p.2.1 (p.2.1.map Rat.den).prod)))
      encIn encIntBin :=
    listDotProduct.comp (hn.prod (hY.prod hcPay))
  have hDims : ComputableInPolyTime
      (fun p : RawBimatrix × RawCandidate =>
        0 < p.1.1.length && 0 < (p.1.1.getD 0 []).length &&
          p.2.1.length == p.1.1.length && p.2.2.length == (p.1.1.getD 0 []).length)
      encIn encBool := by
    have hxsLen := (length_list encRat).comp hxs
    have hysLen := (length_list encRat).comp hys
    have h0m := unary_lt.comp ((const 0).prod hm)
    have h0n := unary_lt.comp ((const 0).prod hn)
    have hxm := unary_beq hxsLen hm
    have hyn := unary_beq hysLen hn
    exact bool_and.comp ((bool_and.comp ((bool_and.comp (h0m.prod h0n)).prod hxm)).prod hyn)
  have hNonneg : ComputableInPolyTime
      (fun p : RawBimatrix × RawCandidate =>
        p.2.1.all (fun r => decide (0 ≤ r.num)) && p.2.2.all (fun r => decide (0 ≤ r.num)))
      encIn encBool := by
    have hge0 : ComputableInPolyTime (fun q : Unit × ℚ => decide (0 ≤ q.2.num))
        (encPair encUnit encRat) encBool :=
      intBin_le' (const 0) (rat_num.comp (snd encUnit encRat))
    have ha1 := allWith hge0 (const ()) hxs
    have ha2 := allWith hge0 (const ()) hys
    exact bool_and.comp (ha1.prod ha2)
  have hSums : ComputableInPolyTime
      (fun p : RawBimatrix × RawCandidate =>
        (clearVec p.2.1 (p.2.1.map Rat.den).prod).sum ==
          ((p.2.1.map Rat.den).prod : ℤ) &&
        (clearVec p.2.2 (p.2.2.map Rat.den).prod).sum ==
          ((p.2.2.map Rat.den).prod : ℤ))
      encIn encBool := by
    have hs1 := beq (intBin_sum.comp hX) (intBin_natCast.comp hDx)
    have hs2 := beq (intBin_sum.comp hY) (intBin_natCast.comp hDy)
    exact bool_and.comp (hs1.prod hs2)
  have hPay : ComputableInPolyTime
      (fun p : RawBimatrix × RawCandidate =>
        ((scaleMatA p.1.1 p.1.1.length (p.1.1.getD 0 []).length
              (p.1.1.flatten.map Rat.den).prod).map
            fun row => ListMatrix.dotProduct (p.1.1.getD 0 []).length row
              (clearVec p.2.2 (p.2.2.map Rat.den).prod)).all
            (fun v => decide (((p.2.1.map Rat.den).prod : ℤ) * v ≤
              ListMatrix.dotProduct p.1.1.length (clearVec p.2.1 (p.2.1.map Rat.den).prod)
                ((scaleMatA p.1.1 p.1.1.length (p.1.1.getD 0 []).length
                    (p.1.1.flatten.map Rat.den).prod).map
                  fun row => ListMatrix.dotProduct (p.1.1.getD 0 []).length row
                    (clearVec p.2.2 (p.2.2.map Rat.den).prod)))) &&
        ((scaleMatBT p.1.2 p.1.1.length (p.1.1.getD 0 []).length
              (p.1.2.flatten.map Rat.den).prod).map
            fun col => ListMatrix.dotProduct p.1.1.length col
              (clearVec p.2.1 (p.2.1.map Rat.den).prod)).all
            (fun v => decide (((p.2.2.map Rat.den).prod : ℤ) * v ≤
              ListMatrix.dotProduct (p.1.1.getD 0 []).length
                (clearVec p.2.2 (p.2.2.map Rat.den).prod)
                ((scaleMatBT p.1.2 p.1.1.length (p.1.1.getD 0 []).length
                    (p.1.2.flatten.map Rat.den).prod).map
                  fun col => ListMatrix.dotProduct p.1.1.length col
                    (clearVec p.2.1 (p.2.1.map Rat.den).prod)))))
      encIn encBool := by
    have htest : ComputableInPolyTime
        (fun q : (ℤ × ℤ) × ℤ => decide (q.1.1 * q.2 ≤ q.1.2))
        (encPair (encPair encIntBin encIntBin) encIntBin) encBool := by
      have h1 : ComputableInPolyTime (fun q : (ℤ × ℤ) × ℤ => q.1.1 * q.2)
          (encPair (encPair encIntBin encIntBin) encIntBin) encIntBin :=
        intBin_mul' (fst _ _).fst' (snd _ _)
      have h2 : ComputableInPolyTime (fun q : (ℤ × ℤ) × ℤ => q.1.2)
          (encPair (encPair encIntBin encIntBin) encIntBin) encIntBin :=
        (fst _ _).snd'
      exact intBin_le' h1 h2
    have hrAll := allWith htest ((intBin_natCast.comp hDx).prod hexpR) hrPay
    have hcAll := allWith htest ((intBin_natCast.comp hDy).prod hexpC) hcPay
    exact bool_and.comp (hrAll.prod hcAll)
  exact bool_and.comp ((bool_and.comp ((bool_and.comp (hDims.prod hNonneg)).prod hSums)).prod hPay)

theorem rawVerify_polyTime :
    ComputableInPolyTime rawVerify (encPair encRawBimatrix encBits) encBool := by
  unfold rawVerify
  have hLenBnd : ComputableInPolyTime
      (fun q : RawBimatrix × List Bool =>
        decide (q.2.length ≤ witnessBound (encRawBimatrix q.1).length))
      (encPair encRawBimatrix encBits) encBool := by
    have hq2 : ComputableInPolyTime (fun q : RawBimatrix × List Bool => q.2.length)
        (encPair encRawBimatrix encBits) encUnary :=
      length_bits.comp (snd encRawBimatrix encBits)
    have hL : ComputableInPolyTime
        (fun q : RawBimatrix × List Bool => (encRawBimatrix q.1).length)
        (encPair encRawBimatrix encBits) encUnary :=
      (encoding_length encRawBimatrix).comp (fst encRawBimatrix encBits)
    have hwb : ComputableInPolyTime (fun L : ℕ => witnessBound L) encUnary encUnary := by
      unfold witnessBound
      fun_prop
    exact unary_le' hq2 (hwb.comp hL)
  have hDec : ComputableInPolyTime
      (fun q : RawBimatrix × List Bool => partialDecodeCandidate.decode q.2)
      (encPair encRawBimatrix encBits) (encOption encRawCandidate) :=
    partialDecodeCandidate.computable.comp (snd encRawBimatrix encBits)
  have hBody : ComputableInPolyTime
      (fun p : (RawBimatrix × List Bool) × RawCandidate =>
        rawVerifyDecoded p.1.1 p.2.1 p.2.2)
      (encPair (encPair encRawBimatrix encBits) encRawCandidate) encBool :=
    rawVerifyDecoded_polyTime.comp (((fst encRawBimatrix encBits).comp (fst _ _)).prod (snd _ _))
  have hElim := hDec.optionElimWithInput (body := fun p c => rawVerifyDecoded p.1 c.1 c.2)
    (const false) hBody
  exact bool_and.comp (hLenBnd.prod hElim)

end PolyTime

/-! ### Soundness and completeness of `rawVerify` -/

private theorem prod_den_pos (l : List ℚ) : 0 < (l.map Rat.den).prod := by
  induction l with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_pos q.den_pos ih

private theorem dvd_prod_den {l : List ℚ} {q : ℚ} (hq : q ∈ l) :
    q.den ∣ (l.map Rat.den).prod := by
  induction l with
  | nil => simp at hq
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hq with rfl | ht
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih ht) _

private theorem clearVec_rat {xs : List ℚ} {D : ℕ} (_hDpos : 0 < D)
    (hDdvd : ∀ r ∈ xs, r.den ∣ D) {k : ℕ} (hk : k < xs.length) :
    (((clearVec xs D).getD k 0 : ℤ) : ℚ) = (D : ℚ) * xs[k] := by
  have hk_clear : k < (clearVec xs D).length := by simpa [clearVec] using hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_clear, Option.getD_some]
  simp only [clearVec, List.getElem_map]
  set r := xs[k]
  have hdvd : r.den ∣ D := hDdvd r (List.getElem_mem hk)
  have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_ne_zero
  have hdiv : ((D / r.den : ℕ) : ℚ) = (D : ℚ) / (r.den : ℚ) := by
    rw [eq_div_iff hden0, ← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  rw [Int.cast_mul, Int.cast_natCast, hdiv,
    show (r.num : ℚ) * ((D : ℚ) / (r.den : ℚ)) = (D : ℚ) * ((r.num : ℚ) / (r.den : ℚ)) by ring,
    Rat.num_div_den r]

private theorem clearMat_rat {rows : List (List ℚ)} {m n D : ℕ}
    (hrows : rows.length = m) (hcols : ∀ row ∈ rows, row.length = n)
    (hDdvd : ∀ r ∈ rows.flatten, r.den ∣ D) {i j : ℕ} (hi : i < m) (hj : j < n) :
    ((((rows.getD i []).getD j 0).num * ((D / ((rows.getD i []).getD j 0).den : ℕ) : ℤ) : ℤ) : ℚ) =
      (D : ℚ) * (rows[i]'(hrows ▸ hi))[j]'(by
        have := hcols (rows[i]'(hrows ▸ hi)) (List.getElem_mem (hrows ▸ hi))
        omega) := by
  have hi' : i < rows.length := hrows ▸ hi
  have hj' : j < (rows[i]'hi').length := by
    have := hcols (rows[i]'hi') (List.getElem_mem hi')
    omega
  have hget : (rows.getD i []).getD j 0 = (rows[i]'hi')[j]'hj' := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some,
      List.getElem?_eq_getElem hj']
  rw [hget]
  set r := (rows[i]'hi')[j]'hj'
  have hmem : r ∈ rows.flatten :=
    List.mem_flatten.mpr ⟨rows[i]'hi', List.getElem_mem hi', List.getElem_mem hj'⟩
  have hdvd : r.den ∣ D := hDdvd r hmem
  have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_ne_zero
  have hdiv : ((D / r.den : ℕ) : ℚ) = (D : ℚ) / (r.den : ℚ) := by
    rw [eq_div_iff hden0, ← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  rw [Int.cast_mul, Int.cast_natCast, hdiv,
    show (r.num : ℚ) * ((D : ℚ) / (r.den : ℚ)) = (D : ℚ) * ((r.num : ℚ) / (r.den : ℚ)) by ring,
    Rat.num_div_den r]

private theorem list_sum_clearVec {xs : List ℚ} {D : ℕ} (hDpos : 0 < D)
    (hDdvd : ∀ r ∈ xs, r.den ∣ D) :
    ((clearVec xs D).sum : ℚ) = (D : ℚ) * xs.sum := by
  rw [show ((clearVec xs D).sum : ℚ) = ((clearVec xs D).map (Int.cast (R := ℚ))).sum by
    clear hDpos hDdvd; induction clearVec xs D with | nil => simp | cons a t ih => simp [ih]]
  rw [show (D : ℚ) * xs.sum = (xs.map fun r => (D : ℚ) * r).sum by
    clear hDpos hDdvd; induction xs with | nil => simp | cons a t ih => simp [ih, mul_add]]
  apply congrArg List.sum
  apply List.ext_getElem
  · simp [clearVec]
  · intro k hk1 hk2
    have hk : k < xs.length := by simpa [clearVec] using hk1
    simp only [List.getElem_map]
    have h1 := clearVec_rat hDpos hDdvd hk
    simpa [List.getD_eq_getElem?_getD, hk, clearVec] using h1

private theorem dotProduct_eq_sum_fin {k : ℕ} (a b : List ℤ) :
    ((ListMatrix.dotProduct k a b : ℤ) : ℚ) =
      ∑ i : Fin k, ((a.getD i.val 0 : ℤ) : ℚ) * ((b.getD i.val 0 : ℤ) : ℚ) := by
  have h0 : ListMatrix.dotProduct k a b =
      ((List.range k).map fun i => a.getD i 0 * b.getD i 0).sum :=
    ListMatrix.dotProduct_eq_sum_map_range k a b
  have h1 : (((List.range k).map fun i => a.getD i 0 * b.getD i 0).sum : ℚ) =
      ((List.range k).map fun i => ((a.getD i 0 : ℤ) : ℚ) * ((b.getD i 0 : ℤ) : ℚ)).sum := by
    induction List.range k with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, ih]
  have h2 : ((List.range k).map fun i => ((a.getD i 0 : ℤ) : ℚ) * ((b.getD i 0 : ℤ) : ℚ)).sum =
      ∑ i : Fin k, ((a.getD i.val 0 : ℤ) : ℚ) * ((b.getD i.val 0 : ℤ) : ℚ) := by
    clear h0 h1
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, add_zero, Fin.sum_univ_castSucc, Fin.val_castSucc,
        Fin.val_last]
      rw [ih]
  rw [h0, h1, h2]

theorem rawVerify_eq_true_iff (x : Σ m n, Instance m n) (w : List Bool) :
    rawVerify (rawInstance x, w) = true ↔
      ∃ s : Candidate x.1 x.2.1,
        (⟨rawCandidate, rawCandidate_injective⟩ : Candidate _ _ ↪ RawCandidate).trans
            encRawCandidate s = w ∧
          boundedProblem.IsSolution x s := by
  rcases x with ⟨m, n, I⟩
  set c := rawInstance ⟨m, n, I⟩
  have hcm : c.1.length = m := by simp [c, rawInstance]
  have hcn : (c.1.getD 0 []).length = n := by
    simp [c, rawInstance, List.getD_eq_getElem?_getD, I.hm]
  have hAcols : ∀ row ∈ c.1, row.length = n := by
    intro row hrow
    simp only [c, rawInstance, List.mem_ofFn] at hrow
    rcases hrow with ⟨i, rfl⟩
    simp
  have hBcols : ∀ row ∈ c.2, row.length = n := by
    intro row hrow
    simp only [c, rawInstance, List.mem_ofFn] at hrow
    rcases hrow with ⟨i, rfl⟩
    simp
  have hAelem : ∀ (i : Fin m) (j : Fin n),
      (c.1[i.val]'(by omega))[j.val]'(by
        have := hAcols (c.1[i.val]'(by omega)) (List.getElem_mem (by omega))
        omega) = I.A i j := by
    intro i j
    simp [c, rawInstance]
  have hBelem : ∀ (i : Fin m) (j : Fin n),
      (c.2[i.val]'(by simp [c, rawInstance]))[j.val]'(by
        have := hBcols (c.2[i.val]'(by simp [c, rawInstance]))
          (List.getElem_mem (by simp [c, rawInstance]))
        omega) = I.B i j := by
    intro i j
    simp [c, rawInstance]
  constructor
  · intro hw
    simp only [rawVerify, Bool.and_eq_true, decide_eq_true_eq] at hw
    rcases hw with ⟨hbnd, hdec⟩
    cases hd : partialDecodeCandidate.decode w with
    | none => simp [hd] at hdec
    | some p =>
      rw [hd, Option.elim_some] at hdec
      rcases p with ⟨xs, ys⟩
      have hw_eq : encRawCandidate (xs, ys) = w :=
        (partialDecodeCandidate.decode_eq_some_iff w (xs, ys)).mp hd
      simp only [rawVerifyDecoded, hcm, hcn, Bool.and_eq_true, beq_iff_eq,
        List.all_eq_true, decide_eq_true_eq] at hdec
      obtain ⟨⟨⟨⟨⟨⟨-, -⟩, hxs_len⟩, hys_len⟩, ⟨hxs_nn, hys_nn⟩⟩, ⟨hXsum, hYsum⟩⟩,
        ⟨hRpay, hCpay⟩⟩ := hdec
      let xVec : Strategy m := fun i => xs[i.val]'(hxs_len ▸ i.isLt)
      let yVec : Strategy n := fun j => ys[j.val]'(hys_len ▸ j.isLt)
      have hxs_ofFn : List.ofFn xVec = xs := by
        apply List.ext_getElem (by simp [hxs_len])
        intro i hi _
        simp [xVec]
      have hys_ofFn : List.ofFn yVec = ys := by
        apply List.ext_getElem (by simp [hys_len])
        intro j hj _
        simp [yVec]
      have hs_enc : encRawCandidate (rawCandidate (xVec, yVec)) = w := by
        simpa [rawCandidate, hxs_ofFn, hys_ofFn] using hw_eq
      refine ⟨(xVec, yVec), hs_enc, ?_, hs_enc ▸ hbnd⟩
      set Dx := (xs.map Rat.den).prod
      set Dy := (ys.map Rat.den).prod
      set Da := (c.1.flatten.map Rat.den).prod
      set Db := (c.2.flatten.map Rat.den).prod
      have hDx_pos : 0 < Dx := prod_den_pos xs
      have hDy_pos : 0 < Dy := prod_den_pos ys
      have hDa_pos : 0 < Da := prod_den_pos c.1.flatten
      have hDb_pos : 0 < Db := prod_den_pos c.2.flatten
      have hDx_q : (Dx : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDx_pos.ne'
      have hDy_q : (Dy : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDy_pos.ne'
      have hDa_q : (Da : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDa_pos.ne'
      have hDb_q : (Db : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDb_pos.ne'
      have hx_mixed : IsMixedStrategy xVec := by
        refine ⟨fun i => ?_, ?_⟩
        · exact Rat.num_nonneg.mp (hxs_nn _ (List.getElem_mem (hxs_len ▸ i.isLt)))
        · have hsum_q := list_sum_clearVec (xs := xs) hDx_pos (fun r hr => dvd_prod_den hr)
          have hsum_int : ((clearVec xs Dx).sum : ℚ) = (Dx : ℚ) := by
            exact_mod_cast hXsum
          have hxs_sum : xs.sum = ∑ i : Fin m, xVec i := by
            rw [← hxs_ofFn, List.sum_ofFn]
          rw [hsum_int, hxs_sum] at hsum_q
          exact mul_left_cancel₀ hDx_q (by simpa [mul_one] using hsum_q.symm)
      have hy_mixed : IsMixedStrategy yVec := by
        refine ⟨fun j => ?_, ?_⟩
        · exact Rat.num_nonneg.mp (hys_nn _ (List.getElem_mem (hys_len ▸ j.isLt)))
        · have hsum_q := list_sum_clearVec (xs := ys) hDy_pos (fun r hr => dvd_prod_den hr)
          have hsum_int : ((clearVec ys Dy).sum : ℚ) = (Dy : ℚ) := by
            exact_mod_cast hYsum
          have hys_sum : ys.sum = ∑ j : Fin n, yVec j := by
            rw [← hys_ofFn, List.sum_ofFn]
          rw [hsum_int, hys_sum] at hsum_q
          exact mul_left_cancel₀ hDy_q (by simpa [mul_one] using hsum_q.symm)
      have hrPay_eq : ∀ i : Fin m,
          ((((scaleMatA c.1 m n Da).map fun row =>
            ListMatrix.dotProduct n row (clearVec ys Dy)).getD i.val 0 : ℤ) : ℚ) =
            (Da : ℚ) * (Dy : ℚ) * I.rowPurePayoff i yVec := by
        intro i
        have hi : i.val < (scaleMatA c.1 m n Da).length := by simp [scaleMatA]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some,
          dotProduct_eq_sum_fin]
        simp only [scaleMatA, tabulateTable, List.getElem_map, List.getElem_range]
        calc ∑ j : Fin n,
              (((((List.range n).map fun j' =>
                let r := (c.1.getD i.val []).getD j' 0
                r.num * ((Da / r.den : ℕ) : ℤ)).getD j.val 0 : ℤ) : ℚ) *
                (((clearVec ys Dy).getD j.val 0 : ℤ) : ℚ))
            = ∑ j : Fin n, ((Da : ℚ) * I.A i j) * ((Dy : ℚ) * yVec j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              have hj_len : j.val < n := j.isLt
              have hgetA : ((List.range n).map fun j' =>
                  let r := (c.1.getD i.val []).getD j' 0
                  r.num * ((Da / r.den : ℕ) : ℤ)).getD j.val 0 =
                  let r := (c.1.getD i.val []).getD j.val 0
                  r.num * ((Da / r.den : ℕ) : ℤ) := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                  List.getElem?_range hj_len, Option.map_some, Option.getD_some]
              rw [hgetA]
              have hA_ij := clearMat_rat hcm hAcols (fun r hr => dvd_prod_den hr) i.isLt j.isLt
              rw [hAelem i j] at hA_ij
              have hY_j := clearVec_rat hDy_pos (fun r hr => dvd_prod_den hr)
                (k := j.val) (hys_len ▸ j.isLt)
              rw [hA_ij, hY_j]
          _ = (Da : ℚ) * (Dy : ℚ) * I.rowPurePayoff i yVec := by
              simp only [Instance.rowPurePayoff, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
      have hexpR_eq :
          ((ListMatrix.dotProduct m (clearVec xs Dx)
            ((scaleMatA c.1 m n Da).map fun row =>
              ListMatrix.dotProduct n row (clearVec ys Dy)) : ℤ) : ℚ) =
            (Dx : ℚ) * (Da : ℚ) * (Dy : ℚ) * I.rowPayoff xVec yVec := by
        rw [dotProduct_eq_sum_fin]
        calc ∑ i : Fin m,
              (((clearVec xs Dx).getD i.val 0 : ℤ) : ℚ) *
                ((((scaleMatA c.1 m n Da).map fun row =>
                  ListMatrix.dotProduct n row (clearVec ys Dy)).getD i.val 0 : ℤ) : ℚ)
            = ∑ i : Fin m,
                ((Dx : ℚ) * xVec i) * ((Da : ℚ) * (Dy : ℚ) * I.rowPurePayoff i yVec) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [clearVec_rat hDx_pos (fun r hr => dvd_prod_den hr) (hxs_len ▸ i.isLt), hrPay_eq i]
          _ = (Dx : ℚ) * (Da : ℚ) * (Dy : ℚ) * I.rowPayoff xVec yVec := by
              simp only [Instance.rowPayoff, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
      have hcPay_eq : ∀ j : Fin n,
          ((((scaleMatBT c.2 m n Db).map fun col =>
            ListMatrix.dotProduct m col (clearVec xs Dx)).getD j.val 0 : ℤ) : ℚ) =
            (Db : ℚ) * (Dx : ℚ) * I.colPurePayoff xVec j := by
        intro j
        have hj : j.val < (scaleMatBT c.2 m n Db).length := by simp [scaleMatBT]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some,
          dotProduct_eq_sum_fin]
        simp only [scaleMatBT, tabulateTable, List.getElem_map, List.getElem_range]
        calc ∑ i : Fin m,
              (((((List.range m).map fun i' =>
                let r := (c.2.getD i' []).getD j.val 0
                r.num * ((Db / r.den : ℕ) : ℤ)).getD i.val 0 : ℤ) : ℚ) *
                (((clearVec xs Dx).getD i.val 0 : ℤ) : ℚ))
            = ∑ i : Fin m, ((Db : ℚ) * I.B i j) * ((Dx : ℚ) * xVec i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have hi_len : i.val < m := i.isLt
              have hgetB : ((List.range m).map fun i' =>
                  let r := (c.2.getD i' []).getD j.val 0
                  r.num * ((Db / r.den : ℕ) : ℤ)).getD i.val 0 =
                  let r := (c.2.getD i.val []).getD j.val 0
                  r.num * ((Db / r.den : ℕ) : ℤ) := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                  List.getElem?_range hi_len, Option.map_some, Option.getD_some]
              rw [hgetB]
              have hcm2 : c.2.length = m := by simp [c, rawInstance]
              have hB_ij := clearMat_rat (D := Db) hcm2 hBcols
                (fun r hr => dvd_prod_den hr) i.isLt j.isLt
              rw [hBelem i j] at hB_ij
              have hX_i := clearVec_rat (D := Dx) hDx_pos (fun r hr => dvd_prod_den hr)
                (k := i.val) (hxs_len ▸ i.isLt)
              rw [hB_ij, hX_i]
          _ = (Db : ℚ) * (Dx : ℚ) * I.colPurePayoff xVec j := by
              simp only [Instance.colPurePayoff, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
      have hexpC_eq :
          ((ListMatrix.dotProduct n (clearVec ys Dy)
            ((scaleMatBT c.2 m n Db).map fun col =>
              ListMatrix.dotProduct m col (clearVec xs Dx)) : ℤ) : ℚ) =
            (Dy : ℚ) * (Db : ℚ) * (Dx : ℚ) * I.colPayoff xVec yVec := by
        rw [dotProduct_eq_sum_fin]
        calc ∑ j : Fin n,
              (((clearVec ys Dy).getD j.val 0 : ℤ) : ℚ) *
                ((((scaleMatBT c.2 m n Db).map fun col =>
                  ListMatrix.dotProduct m col (clearVec xs Dx)).getD j.val 0 : ℤ) : ℚ)
            = ∑ j : Fin n,
                ((Dy : ℚ) * yVec j) * ((Db : ℚ) * (Dx : ℚ) * I.colPurePayoff xVec j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [clearVec_rat (D := Dy) hDy_pos (fun r hr => dvd_prod_den hr)
                (k := j.val) (hys_len ▸ j.isLt), hcPay_eq j]
          _ = (Dy : ℚ) * (Db : ℚ) * (Dx : ℚ) * I.colPayoff xVec yVec := by
              simp only [Instance.colPayoff, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
      refine ⟨hx_mixed, hy_mixed, ?_, ?_⟩
      · intro i
        have hi_mem :
            (((scaleMatA c.1 m n Da).map fun row =>
              ListMatrix.dotProduct n row (clearVec ys Dy)).getD i.val 0) ∈
              (scaleMatA c.1 m n Da).map fun row =>
                ListMatrix.dotProduct n row (clearVec ys Dy) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [scaleMatA])]
          exact List.getElem_mem _
        have hle_z := hRpay _ hi_mem
        have hle_q : ((Dx : ℚ)) * ((Da : ℚ) * (Dy : ℚ) * I.rowPurePayoff i yVec) ≤
            (Dx : ℚ) * (Da : ℚ) * (Dy : ℚ) * I.rowPayoff xVec yVec := by
          have hle := (Int.cast_le (R := ℚ)).mpr hle_z
          rw [Int.cast_mul, Int.cast_natCast, hrPay_eq i, hexpR_eq] at hle
          exact hle
        have hpos : (0 : ℚ) < (Dx : ℚ) * (Da : ℚ) * (Dy : ℚ) := by positivity
        nlinarith
      · intro j
        have hj_mem :
            (((scaleMatBT c.2 m n Db).map fun col =>
              ListMatrix.dotProduct m col (clearVec xs Dx)).getD j.val 0) ∈
              (scaleMatBT c.2 m n Db).map fun col =>
                ListMatrix.dotProduct m col (clearVec xs Dx) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [scaleMatBT])]
          exact List.getElem_mem _
        have hle_z := hCpay _ hj_mem
        have hle_q : ((Dy : ℚ)) * ((Db : ℚ) * (Dx : ℚ) * I.colPurePayoff xVec j) ≤
            (Dy : ℚ) * (Db : ℚ) * (Dx : ℚ) * I.colPayoff xVec yVec := by
          have hle := (Int.cast_le (R := ℚ)).mpr hle_z
          rw [Int.cast_mul, Int.cast_natCast, hcPay_eq j, hexpC_eq] at hle
          exact hle
        have hpos : (0 : ℚ) < (Dy : ℚ) * (Db : ℚ) * (Dx : ℚ) := by positivity
        nlinarith
  · rintro ⟨⟨xVec, yVec⟩, rfl, ⟨hsol, hbnd⟩⟩
    simp only [rawVerify, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
      rawCandidate, partialDecodeCandidate.decode_enc, Option.elim_some, Bool.and_eq_true,
      decide_eq_true_eq]
    refine ⟨hbnd, ?_⟩
    set xs := List.ofFn xVec
    set ys := List.ofFn yVec
    set Dx := (xs.map Rat.den).prod
    set Dy := (ys.map Rat.den).prod
    set Da := (c.1.flatten.map Rat.den).prod
    set Db := (c.2.flatten.map Rat.den).prod
    have hDx_pos : 0 < Dx := prod_den_pos xs
    have hDy_pos : 0 < Dy := prod_den_pos ys
    have hDa_pos : 0 < Da := prod_den_pos c.1.flatten
    have hDb_pos : 0 < Db := prod_den_pos c.2.flatten
    simp only [rawVerifyDecoded, hcm, hcn, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      decide_eq_true_eq, xs, ys, List.length_ofFn, I.hm, I.hn, true_and]
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩⟩
    · intro r hr
      simp only [List.mem_ofFn] at hr
      rcases hr with ⟨i, rfl⟩
      exact Rat.num_nonneg.mpr (hsol.1.1 i)
    · intro r hr
      simp only [List.mem_ofFn] at hr
      rcases hr with ⟨j, rfl⟩
      exact Rat.num_nonneg.mpr (hsol.2.1.1 j)
    · have hsum_q := list_sum_clearVec (xs := xs) hDx_pos (fun r hr => dvd_prod_den hr)
      have hxs_sum : xs.sum = 1 := by
        simpa [xs, List.sum_ofFn] using hsol.1.2
      rw [hxs_sum, mul_one] at hsum_q
      change (clearVec xs Dx).sum = (Dx : ℤ)
      exact_mod_cast hsum_q
    · have hsum_q := list_sum_clearVec (xs := ys) hDy_pos (fun r hr => dvd_prod_den hr)
      have hys_sum : ys.sum = 1 := by
        simpa [ys, List.sum_ofFn] using hsol.2.1.2
      rw [hys_sum, mul_one] at hsum_q
      change (clearVec ys Dy).sum = (Dy : ℤ)
      exact_mod_cast hsum_q
    · intro v hv
      simp only [scaleMatA, tabulateTable, List.mem_map, List.mem_range] at hv
      rcases hv with ⟨row, ⟨i, hi, rfl⟩, rfl⟩
      have hrPay : ((ListMatrix.dotProduct n
          ((List.range n).map fun j =>
            let r := (c.1.getD i []).getD j 0
            r.num * ((Da / r.den : ℕ) : ℤ)) (clearVec ys Dy) : ℤ) : ℚ) =
          (Da : ℚ) * (Dy : ℚ) * I.rowPurePayoff ⟨i, hi⟩ yVec := by
        rw [dotProduct_eq_sum_fin]
        calc ∑ j : Fin n,
              (((((List.range n).map fun j' =>
                let r := (c.1.getD i []).getD j' 0
                r.num * ((Da / r.den : ℕ) : ℤ)).getD j.val 0 : ℤ) : ℚ) *
                (((clearVec ys Dy).getD j.val 0 : ℤ) : ℚ))
            = ∑ j : Fin n, ((Da : ℚ) * I.A ⟨i, hi⟩ j) * ((Dy : ℚ) * yVec j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              have hgetA : ((List.range n).map fun j' =>
                  let r := (c.1.getD i []).getD j' 0
                  r.num * ((Da / r.den : ℕ) : ℤ)).getD j.val 0 =
                  let r := (c.1.getD i []).getD j.val 0
                  r.num * ((Da / r.den : ℕ) : ℤ) := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                  List.getElem?_range j.isLt, Option.map_some, Option.getD_some]
              rw [hgetA]
              have hA_ij := clearMat_rat (D := Da) hcm hAcols
                (fun r hr => dvd_prod_den hr) hi j.isLt
              rw [hAelem ⟨i, hi⟩ j] at hA_ij
              have hY_j := clearVec_rat (D := Dy) hDy_pos (fun r hr => dvd_prod_den hr)
                (xs := ys) (k := j.val) (by simp [ys, j.isLt])
              have hy_val : ys[j.val]'(by simp [ys, j.isLt]) = yVec j := by simp [ys]
              rw [hA_ij, hY_j, hy_val]
          _ = (Da : ℚ) * (Dy : ℚ) * I.rowPurePayoff ⟨i, hi⟩ yVec := by
              simp only [Instance.rowPurePayoff, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
      have hexpR : ((ListMatrix.dotProduct m (clearVec xs Dx)
          ((scaleMatA c.1 m n Da).map fun row =>
            ListMatrix.dotProduct n row (clearVec ys Dy)) : ℤ) : ℚ) =
          (Dx : ℚ) * (Da : ℚ) * (Dy : ℚ) * I.rowPayoff xVec yVec := by
        rw [dotProduct_eq_sum_fin]
        calc ∑ i' : Fin m,
              (((clearVec xs Dx).getD i'.val 0 : ℤ) : ℚ) *
                ((((scaleMatA c.1 m n Da).map fun row =>
                  ListMatrix.dotProduct n row (clearVec ys Dy)).getD i'.val 0 : ℤ) : ℚ)
            = ∑ i' : Fin m, ((Dx : ℚ) * xVec i') *
                ((Da : ℚ) * (Dy : ℚ) * I.rowPurePayoff i' yVec) := by
              refine Finset.sum_congr rfl fun i' _ => ?_
              have hX_i := clearVec_rat (D := Dx) hDx_pos (fun r hr => dvd_prod_den hr)
                (xs := xs) (k := i'.val) (by simp [xs, i'.isLt])
              have hx_val : xs[i'.val]'(by simp [xs, i'.isLt]) = xVec i' := by simp [xs]
              rw [hX_i, hx_val]
              have hhi' : i'.val < (scaleMatA c.1 m n Da).length := by simp [scaleMatA]
              rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem hhi', Option.map_some, Option.getD_some,
                dotProduct_eq_sum_fin]
              simp only [scaleMatA, tabulateTable, List.getElem_map, List.getElem_range]
              congr 1
              calc ∑ j : Fin n,
                    (((((List.range n).map fun j' =>
                      let r := (c.1.getD i'.val []).getD j' 0
                      r.num * ((Da / r.den : ℕ) : ℤ)).getD j.val 0 : ℤ) : ℚ) *
                      (((clearVec ys Dy).getD j.val 0 : ℤ) : ℚ))
                  = ∑ j : Fin n, ((Da : ℚ) * I.A i' j) * ((Dy : ℚ) * yVec j) := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    have hgetA : ((List.range n).map fun j' =>
                        let r := (c.1.getD i'.val []).getD j' 0
                        r.num * ((Da / r.den : ℕ) : ℤ)).getD j.val 0 =
                        let r := (c.1.getD i'.val []).getD j.val 0
                        r.num * ((Da / r.den : ℕ) : ℤ) := by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                        List.getElem?_range j.isLt, Option.map_some, Option.getD_some]
                    rw [hgetA]
                    have hA_ij := clearMat_rat (D := Da) hcm hAcols
                      (fun r hr => dvd_prod_den hr) i'.isLt j.isLt
                    rw [hAelem i' j] at hA_ij
                    have hY_j := clearVec_rat (D := Dy) hDy_pos (fun r hr => dvd_prod_den hr)
                      (xs := ys) (k := j.val) (by simp [ys, j.isLt])
                    have hy_val : ys[j.val]'(by simp [ys, j.isLt]) = yVec j := by simp [ys]
                    rw [hA_ij, hY_j, hy_val]
                _ = (Da : ℚ) * (Dy : ℚ) * I.rowPurePayoff i' yVec := by
                    simp only [Instance.rowPurePayoff, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun j _ => by ring
          _ = (Dx : ℚ) * (Da : ℚ) * (Dy : ℚ) * I.rowPayoff xVec yVec := by
              simp only [Instance.rowPayoff, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i' _ => by ring
      have hpos : (0 : ℚ) ≤ (Dx : ℚ) * (Da : ℚ) * (Dy : ℚ) := by positivity
      have hineq := hsol.2.2.1 ⟨i, hi⟩
      rw [← Int.cast_le (R := ℚ), Int.cast_mul, Int.cast_natCast, hrPay, hexpR]
      nlinarith
    · intro v hv
      simp only [scaleMatBT, tabulateTable, List.mem_map, List.mem_range] at hv
      rcases hv with ⟨col, ⟨j, hj, rfl⟩, rfl⟩
      have hcPay : ((ListMatrix.dotProduct m
          ((List.range m).map fun i =>
            let r := (c.2.getD i []).getD j 0
            r.num * ((Db / r.den : ℕ) : ℤ)) (clearVec xs Dx) : ℤ) : ℚ) =
          (Db : ℚ) * (Dx : ℚ) * I.colPurePayoff xVec ⟨j, hj⟩ := by
        rw [dotProduct_eq_sum_fin]
        calc ∑ i : Fin m,
              (((((List.range m).map fun i' =>
                let r := (c.2.getD i' []).getD j 0
                r.num * ((Db / r.den : ℕ) : ℤ)).getD i.val 0 : ℤ) : ℚ) *
                (((clearVec xs Dx).getD i.val 0 : ℤ) : ℚ))
            = ∑ i : Fin m, ((Db : ℚ) * I.B i ⟨j, hj⟩) * ((Dx : ℚ) * xVec i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have hgetB : ((List.range m).map fun i' =>
                  let r := (c.2.getD i' []).getD j 0
                  r.num * ((Db / r.den : ℕ) : ℤ)).getD i.val 0 =
                  let r := (c.2.getD i.val []).getD j 0
                  r.num * ((Db / r.den : ℕ) : ℤ) := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                  List.getElem?_range i.isLt, Option.map_some, Option.getD_some]
              rw [hgetB]
              have hcm2 : c.2.length = m := by simp [c, rawInstance]
              have hB_ij := clearMat_rat (D := Db) hcm2 hBcols
                (fun r hr => dvd_prod_den hr) i.isLt hj
              rw [hBelem i ⟨j, hj⟩] at hB_ij
              have hX_i := clearVec_rat (D := Dx) hDx_pos (fun r hr => dvd_prod_den hr)
                (xs := xs) (k := i.val) (by simp [xs, i.isLt])
              have hx_val : xs[i.val]'(by simp [xs, i.isLt]) = xVec i := by simp [xs]
              rw [hB_ij, hX_i, hx_val]
          _ = (Db : ℚ) * (Dx : ℚ) * I.colPurePayoff xVec ⟨j, hj⟩ := by
              simp only [Instance.colPurePayoff, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
      have hexpC : ((ListMatrix.dotProduct n (clearVec ys Dy)
          ((scaleMatBT c.2 m n Db).map fun col =>
            ListMatrix.dotProduct m col (clearVec xs Dx)) : ℤ) : ℚ) =
          (Dy : ℚ) * (Db : ℚ) * (Dx : ℚ) * I.colPayoff xVec yVec := by
        rw [dotProduct_eq_sum_fin]
        calc ∑ j' : Fin n,
              (((clearVec ys Dy).getD j'.val 0 : ℤ) : ℚ) *
                ((((scaleMatBT c.2 m n Db).map fun col =>
                  ListMatrix.dotProduct m col (clearVec xs Dx)).getD j'.val 0 : ℤ) : ℚ)
            = ∑ j' : Fin n, ((Dy : ℚ) * yVec j') *
                ((Db : ℚ) * (Dx : ℚ) * I.colPurePayoff xVec j') := by
              refine Finset.sum_congr rfl fun j' _ => ?_
              have hY_j := clearVec_rat (D := Dy) hDy_pos (fun r hr => dvd_prod_den hr)
                (xs := ys) (k := j'.val) (by simp [ys, j'.isLt])
              have hy_val : ys[j'.val]'(by simp [ys, j'.isLt]) = yVec j' := by simp [ys]
              rw [hY_j, hy_val]
              have hhj' : j'.val < (scaleMatBT c.2 m n Db).length := by simp [scaleMatBT]
              rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem hhj', Option.map_some, Option.getD_some,
                dotProduct_eq_sum_fin]
              simp only [scaleMatBT, tabulateTable, List.getElem_map, List.getElem_range]
              congr 1
              calc ∑ i : Fin m,
                    (((((List.range m).map fun i' =>
                      let r := (c.2.getD i' []).getD j'.val 0
                      r.num * ((Db / r.den : ℕ) : ℤ)).getD i.val 0 : ℤ) : ℚ) *
                      (((clearVec xs Dx).getD i.val 0 : ℤ) : ℚ))
                  = ∑ i : Fin m, ((Db : ℚ) * I.B i j') * ((Dx : ℚ) * xVec i) := by
                    refine Finset.sum_congr rfl fun i _ => ?_
                    have hgetB : ((List.range m).map fun i' =>
                        let r := (c.2.getD i' []).getD j'.val 0
                        r.num * ((Db / r.den : ℕ) : ℤ)).getD i.val 0 =
                        let r := (c.2.getD i.val []).getD j'.val 0
                        r.num * ((Db / r.den : ℕ) : ℤ) := by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                        List.getElem?_range i.isLt, Option.map_some, Option.getD_some]
                    rw [hgetB]
                    have hcm2 : c.2.length = m := by simp [c, rawInstance]
                    have hB_ij := clearMat_rat (D := Db) hcm2 hBcols
                      (fun r hr => dvd_prod_den hr) i.isLt j'.isLt
                    rw [hBelem i j'] at hB_ij
                    have hX_i := clearVec_rat (D := Dx) hDx_pos (fun r hr => dvd_prod_den hr)
                      (xs := xs) (k := i.val) (by simp [xs, i.isLt])
                    have hx_val : xs[i.val]'(by simp [xs, i.isLt]) = xVec i := by simp [xs]
                    rw [hB_ij, hX_i, hx_val]
                _ = (Db : ℚ) * (Dx : ℚ) * I.colPurePayoff xVec j' := by
                    simp only [Instance.colPurePayoff, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun i _ => by ring
          _ = (Dy : ℚ) * (Db : ℚ) * (Dx : ℚ) * I.colPayoff xVec yVec := by
              simp only [Instance.colPayoff, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j' _ => by ring
      have hpos : (0 : ℚ) ≤ (Dy : ℚ) * (Db : ℚ) * (Dx : ℚ) := by positivity
      have hineq := hsol.2.2.2 ⟨j, hj⟩
      rw [← Int.cast_le (R := ℚ), Int.cast_mul, Int.cast_natCast, hcPay, hexpC]
      nlinarith

/-- Solutions of `BimatrixNash.encoded` can be checked in polynomial time. -/
theorem encoded_polyVerifiable : BimatrixNash.encoded.PolyVerifiable := by
  refine ⟨fun p => rawVerify (rawInstance p.1, p.2), ?_, ?_⟩
  · exact computableInPolyTime_of_enc_eq (fun p => (rawInstance p.1, p.2)) rawVerify_polyTime
      (fun _ => rfl) (fun _ => rfl)
  · intro x w
    exact rawVerify_eq_true_iff x w

/-- `BimatrixNash.encoded` is in `FNP`. -/
theorem encoded_mem_FNP : BimatrixNash.encoded ∈ FNP :=
  ⟨encoded_polyBalanced, encoded_polyVerifiable⟩

end TfnpLean.BimatrixNash
