/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.StrongSpernerEncoded
public import TfnpLean.Results.SnakeEmbedding
public import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
public import CslibFrontier.Foundations.Data.BitString.List.LowBits
import Mathlib.Tactic.IntervalCases

/-!
# Snake embedding for StrongSperner: polynomial time

The reduction of `TfnpLean.Results.SnakeEmbedding` on encoded inputs, with both maps
polynomial-time computable: the third step of the hardness chain from End-of-Line to
Pure-Circuit [DFHM24, Remark 3, p. 11].

The forward map sends an instance `(M, C)` of `StrongSperner.encodedTwoDim` (`N = 2`,
`M ≥ 2` in binary) to an instance `(N', 6, C')` of `StrongSperner.encodedUnary` (`M' = 6`
and `N' = 2 + 2 * foldSteps M` in unary), where `C'` is obtained from cslib-frontier's
uniform circuit compilation theorem applied to the polynomial-time bit-level evaluator
`snakeLabelBits`.

The back-map decodes a target candidate `List (List ℕ)` from `encList (encList encUnary)`
via `Decoder.unary.list.list`, unfolds each point's coordinates through the schedule into
`[M]^2`, evaluates the source circuit `C` at each image point, extracts two opposite-labelled
points with `pickOpposite`, and returns their binary coordinates as `List (List ℕ)`.

## Main definitions

* `StrongSperner.Snake.coordAt`: read a 3-bit coordinate from the bit string of a point in
  `[6]^N`.
* `StrongSperner.Snake.evalTwoDim`: evaluate a 2-dimensional StrongSperner circuit code on
  a pair of coordinates.
* `StrongSperner.Snake.snakeLabelBits`: the folded labelling as a function on bit strings.
* `StrongSperner.Snake.snakeCircuit`: the Boolean circuit computing `snakeLabelling`,
  obtained from `Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily`.
* `StrongSperner.Snake.backSnakeList`: the back-map returning binary coordinate lists.
* `StrongSperner.toUnary`: the polynomial-time reduction from `encodedTwoDim` to
  `encodedUnary`.

## Main statements

* `StrongSperner.Snake.width_six`: `StrongSperner.width 6 = 3`.
* `StrongSperner.Snake.polyTime_snakeLabelBits`: `snakeLabelBits` is polynomial-time
  computable.
* `StrongSperner.Snake.polyTime_backSnakeList`: `backSnakeList` is polynomial-time
  computable.
* `StrongSperner.twoDim_reducesTo_unary`: StrongSperner with `N = 2` and `M` in binary
  reduces in polynomial time to StrongSperner with `M` in unary.

## Implementation notes

As in arrows a and b (D33, D34), the labelling circuit `C'` is obtained via cslib-frontier's
compilation theorem `Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily` rather than
wired gate by gate, so the forward map is noncomputable and no explicit gate bound is stated.

## References

* [A. Deligkas, J. Fearnley, A. Hollender, T. Melissourgos, *Pure-Circuit: Tight
  Inapproximability for PPAD*, J. ACM 71(5), 2024, Definition 2, Theorem 3.1 and
  Remark 3][DFHM24]
* [X. Chen, X. Deng, S.-H. Teng, *Settling the complexity of computing two-player Nash
  equilibria*, J. ACM 56(3), 2009, Section 7][CDT09]
* [A. Deligkas, J. Fearnley, A. Hollender, T. Melissourgos, *Constant inapproximability
  for PPA*, STOC 2022, Section 4.2][DFHM22a]
-/

@[expose] public section

namespace TfnpLean.StrongSperner.Snake

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity (CircuitCode evalCircuitOutputs evalCircuitOutputs_code)
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Bit layouts for `[6]^N` and `[M]^2` -/

/-- The coordinate bit width of `M = 6` is `3`. -/
theorem width_six : StrongSperner.width 6 = 3 := by decide

/-- Read the `i`-th 3-bit coordinate (lowest bit first) from the bit list of a point in
`[6]^N`. -/
def coordAt (bits : List Bool) (i : ℕ) : ℕ :=
  lsbValue ((bits.drop (3 * i)).take 3)

theorem coordAt_ofFn_pointBits {N : ℕ} (p : Point N 6) (i : Fin N) :
    coordAt (List.ofFn (pointBits p)) i.val = (p i).val := by
  unfold coordAt
  have hw : width 6 = 3 := width_six
  have hslice : ((List.ofFn (pointBits p)).drop (3 * i.val)).take 3 = lowBits 3 (p i).val := by
    refine List.ext_getElem ?_ fun j hj1 hj2 => ?_
    · simp only [List.length_take, List.length_drop, List.length_ofFn, length_lowBits, hw]
      have := i.isLt
      omega
    · have hj3 : j < 3 := by simpa [length_lowBits] using hj2
      have hidx : 3 * i.val + j < N * width 6 := by
        rw [hw]; have := i.isLt; omega
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, pointBits,
        lowBits, List.getElem_map, List.getElem_range]
      have hsymm : finProdFinEquiv.symm (⟨3 * i.val + j, hidx⟩ : Fin (N * width 6)) =
          (i, ⟨j, by rw [hw]; exact hj3⟩) := by
        rw [Equiv.symm_apply_eq]
        apply Fin.ext
        simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk, hw]
        omega
      rw [hsymm]
  rw [hslice, lsbValue_lowBits]
  have := (p i).isLt
  omega

/-- The bit list of a 2-dimensional StrongSperner point is the concatenation of the
`width M` low bits of its two coordinates. -/
theorem ofFn_pointBits_twoDim {M : ℕ} (q : Point 2 M) :
    List.ofFn (pointBits q) = lowBits (width M) (q 0).val ++ lowBits (width M) (q 1).val := by
  let w := width M
  refine List.ext_getElem ?_ fun k hk1 hk2 => ?_
  · simp only [List.length_ofFn, List.length_append, length_lowBits]
    omega
  · have hk : k < 2 * w := by simpa [List.length_ofFn] using hk1
    simp only [List.getElem_ofFn, pointBits]
    by_cases hkw : k < w
    · have hsymm : finProdFinEquiv.symm (⟨k, hk⟩ : Fin (2 * w)) =
          ((0 : Fin 2), (⟨k, hkw⟩ : Fin w)) := by
        rw [Equiv.symm_apply_eq]
        apply Fin.ext
        simp [finProdFinEquiv]
      rw [hsymm, List.getElem_append_left (by simp only [length_lowBits]; exact hkw)]
      simp [lowBits]
    · have hkw' : k - w < w := by omega
      have hsymm : finProdFinEquiv.symm (⟨k, hk⟩ : Fin (2 * w)) =
          ((1 : Fin 2), (⟨k - w, hkw'⟩ : Fin w)) := by
        rw [Equiv.symm_apply_eq]
        apply Fin.ext
        simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk, Fin.val_one]
        omega
      rw [hsymm, List.getElem_append_right (by simp only [length_lowBits]; omega)]
      simp only [lowBits, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
      rfl

/-- Evaluate a 2-dimensional StrongSperner circuit code at coordinates `(u, v)`. -/
def evalTwoDim (M : ℕ) (code : CircuitCode) (u v : ℕ) : List Bool :=
  evalCircuitOutputs code (lowBits (width M) u ++ lowBits (width M) v)

theorem evalTwoDim_code {M : ℕ} (C : LabelCircuit 2 M) (q : Point 2 M) :
    evalTwoDim M C.code (q 0).val (q 1).val = List.ofFn (labelling C q) := by
  unfold evalTwoDim labelling
  rw [← ofFn_pointBits_twoDim q, evalCircuitOutputs_code C (pointBits q)]

/-! ### Bit-level evaluator for `snakeLabelling` -/

/-- The folded StrongSperner labelling on raw bit strings: given `((M, C.code), bits)` where
`bits` encodes a point of `[6]^(2 + 2k)`, return its `2 + 2k` label bits. -/
def snakeLabelBits (q : (ℕ × CircuitCode) × List Bool) : List Bool :=
  let M := q.1.1
  let code := q.1.2
  let bits := q.2
  let k := foldSteps M
  let sched := scheduleList M
  let u := coordAt bits 0
  let v := coordAt bits 1
  let ysRev := ((List.range k).map fun j => coordAt bits (2 + j)).reverse
  let ysRev' := ((List.range k).map fun j => coordAt bits (2 + k + j)).reverse
  let r1 := unfoldList sched u ysRev
  let r2 := unfoldList sched v ysRev'
  let out := evalTwoDim M code (min r1.1 (M - 1)) (min r2.1 (M - 1))
  out.getD 0 false :: out.getD 1 false :: (r1.2 ++ r2.2)

theorem snakeLabelBits_ofFn_pointBits {M : ℕ} (hM : 2 ≤ M) (C : LabelCircuit 2 M)
    (p : Point (targetDim M) 6) (j : Fin (targetDim M)) :
    (snakeLabelBits ((M, C.code), List.ofFn (pointBits p))).getD j.val false =
      snakeLabelling M hM (labelling C) p j := by
  have hu : coordAt (List.ofFn (pointBits p)) 0 = (p ⟨0, by dsimp [targetDim]; omega⟩).val :=
    coordAt_ofFn_pointBits p ⟨0, by dsimp [targetDim]; omega⟩
  have hv : coordAt (List.ofFn (pointBits p)) 1 = (p ⟨1, by dsimp [targetDim]; omega⟩).val :=
    coordAt_ofFn_pointBits p ⟨1, by dsimp [targetDim]; omega⟩
  have hys : ((List.range (foldSteps M)).map fun t =>
      coordAt (List.ofFn (pointBits p)) (2 + t)) = firstAux M p := by
    refine List.ext_getElem (by simp [firstAux]) fun t ht1 ht2 => ?_
    have ht : t < foldSteps M := by simpa using ht1
    simp only [List.getElem_map, List.getElem_range, firstAux, List.getElem_ofFn]
    exact coordAt_ofFn_pointBits p ⟨2 + t, by dsimp [targetDim]; omega⟩
  have hys' : ((List.range (foldSteps M)).map fun t =>
      coordAt (List.ofFn (pointBits p)) (2 + foldSteps M + t)) = secondAux M p := by
    refine List.ext_getElem (by simp [secondAux]) fun t ht1 ht2 => ?_
    have ht : t < foldSteps M := by simpa using ht1
    simp only [List.getElem_map, List.getElem_range, secondAux, List.getElem_ofFn]
    exact coordAt_ofFn_pointBits p ⟨2 + foldSteps M + t, by dsimp [targetDim]; omega⟩
  dsimp only [snakeLabelBits]
  rw [hu, hv, hys, hys']
  set r1 := unfoldList (scheduleList M) (p ⟨0, by dsimp [targetDim]; omega⟩).val
    (firstAux M p).reverse
  set r2 := unfoldList (scheduleList M) (p ⟨1, by dsimp [targetDim]; omega⟩).val
    (secondAux M p).reverse
  have hout : evalTwoDim M C.code (min r1.1 (M - 1)) (min r2.1 (M - 1)) =
      List.ofFn (labelling C (psi M hM p)) := by
    have hq0 : (psi M hM p 0).val = min r1.1 (M - 1) := by simp [psi, r1]
    have hq1 : (psi M hM p 1).val = min r2.1 (M - 1) := by simp [psi, r2]
    rw [← hq0, ← hq1]
    exact evalTwoDim_code C (psi M hM p)
  rw [hout]
  have hr1len : r1.2.length = foldSteps M :=
    (unfoldList_length _ _ _ (by simp [scheduleList_length, firstAux])).trans
      (scheduleList_length M)
  have hr2len : r2.2.length = foldSteps M :=
    (unfoldList_length _ _ _ (by simp [scheduleList_length, secondAux])).trans
      (scheduleList_length M)
  unfold snakeLabelling
  change ((List.ofFn (labelling C (psi M hM p))).getD 0 false ::
      (List.ofFn (labelling C (psi M hM p))).getD 1 false :: (r1.2 ++ r2.2)).getD j.val false = _
  rcases j with ⟨j, hj⟩
  dsimp only
  match j with
  | 0 => simp [List.getD_eq_getElem?_getD]
  | 1 => simp [List.getD_eq_getElem?_getD]
  | j' + 2 =>
    have hne0 : j' + 2 ≠ 0 := by omega
    have hne1 : j' + 2 ≠ 1 := by omega
    simp only [hne0, hne1, ↓reduceIte, List.getD_cons_succ, Nat.add_sub_cancel]
    by_cases hlt : j' + 2 < 2 + foldSteps M
    · simp only [hlt, ↓reduceIte]
      have hj' : j' < r1.2.length := by omega
      have hjapp : j' < (r1.2 ++ r2.2).length := by rw [List.length_append]; omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjapp,
        List.getElem_append_left hj']
      rw [List.getElem?_eq_getElem hj']
    · simp only [hlt, ↓reduceIte]
      have hj1 : ¬ (j' < r1.2.length) := by omega
      have hj2 : j' - r1.2.length < r2.2.length := by
        dsimp [targetDim] at hj; omega
      have hjapp : j' < (r1.2 ++ r2.2).length := by rw [List.length_append]; omega
      have hsub : j' + 2 - (2 + foldSteps M) = j' - r1.2.length := by omega
      rw [hsub]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjapp,
        List.getElem_append_right (Nat.le_of_not_lt hj1)]
      rw [List.getElem?_eq_getElem hj2]

/-! ### Encoding-length bounds and polynomial-time helpers -/

section PolyTime

variable {α : Type} {enc : α ↪ List Bool}

private theorem length_encNat_mono {a b : ℕ} (h : a ≤ b) :
    (encNat a).length ≤ (encNat b).length := by
  rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  exact Nat.size_le_size h

private theorem clog_two_le_length_encNat (M : ℕ) : Nat.clog 2 M ≤ (encNat M).length := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.clog_le_of_le_pow (Nat.lt_size_self M).le

private theorem length_encNat_max_six_le (M : ℕ) :
    (encNat (max M 6)).length ≤ (encNat M).length + 3 := by
  rcases le_total M 6 with h | h
  · rw [max_eq_right h]
    have h6 : (encNat 6).length = 3 := by decide
    omega
  · rw [max_eq_left h]
    omega

private theorem polyTime_lsbValue {bits : α → List Bool}
    (hbits : ComputableInPolyTime bits enc encBits) :
    ComputableInPolyTime (fun a => lsbValue (bits a)) enc encNat :=
  (ComputableInPolyTime.bitsToNat.comp hbits).of_enc_eq fun _ => by
    simp only [Function.comp_apply, ofBits_eq_lsbValue]

private theorem polyTime_natBeq {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun a => f a == g a) enc encBool :=
  ComputableInPolyTime.beq hf hg

private theorem polyTime_boolBne {f g : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun a => f a != g a) enc encBool := by
  have heq : (fun a => f a != g a) = fun a => !(f a == g a) := by
    funext a; rfl
  rw [heq]
  exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.beq hf hg)

/-! #### Schedule in polynomial time -/

theorem polyTime_nextSide : ComputableInPolyTime nextSide encNat encNat := by
  unfold nextSide
  exact ComputableInPolyTime.binary_max' (ComputableInPolyTime.const 6)
    (ComputableInPolyTime.binary_div'
      (ComputableInPolyTime.binary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 10))
      (ComputableInPolyTime.const 3))

private theorem foldStepsStep_le_start (r₀ i : ℕ) :
    (foldStepsStep^[i] (r₀, 0)).1 ≤ r₀ ∧ (foldStepsStep^[i] (r₀, 0)).2 ≤ i := by
  induction i with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    dsimp only [foldStepsStep]
    split_ifs with h
    · exact ⟨ih.1, by omega⟩
    · exact ⟨(nextSide_le_self (by omega)).trans ih.1, by omega⟩

theorem polyTime_foldSteps : ComputableInPolyTime foldSteps encNat encUnary := by
  have hstep : ComputableInPolyTime foldStepsStep
      (encPair encNat encUnary) (encPair encNat encUnary) := by
    have hf : ComputableInPolyTime (fun s : ℕ × ℕ => s.1) (encPair encNat encUnary) encNat :=
      ComputableInPolyTime.fst encNat encUnary
    have hs : ComputableInPolyTime (fun s : ℕ × ℕ => s.2) (encPair encNat encUnary) encUnary :=
      ComputableInPolyTime.snd encNat encUnary
    have hcond : ComputableInPolyTime (fun s : ℕ × ℕ => decide (s.1 ≤ 6))
        (encPair encNat encUnary) encBool :=
      ComputableInPolyTime.binary_le' hf (ComputableInPolyTime.const 6)
    have hnext : ComputableInPolyTime (fun s : ℕ × ℕ => (nextSide s.1, s.2 + 1))
        (encPair encNat encUnary) (encPair encNat encUnary) :=
      (polyTime_nextSide.comp hf).prod
        (ComputableInPolyTime.unary_add' hs (ComputableInPolyTime.const 1))
    exact hcond.ite_decide ComputableInPolyTime.id' hnext
  have hinit : ComputableInPolyTime (fun M : ℕ => (max M 6, 0))
      encNat (encPair encNat encUnary) :=
    (ComputableInPolyTime.binary_max' ComputableInPolyTime.id'
      (ComputableInPolyTime.const 6)).prod (ComputableInPolyTime.const 0)
  have hiter := ComputableInPolyTime.iterate
    (encIn := encNat) (encState := encPair encNat encUnary)
    (count := Nat.clog 2) (init := fun M => (max M 6, 0)) (step := foldStepsStep)
    ComputableInPolyTime.binary_clog_two hinit hstep
    (bound := fun M => 3 * (encNat M).length + 7)
    (PolyBounded.of_forall_le 7 1 (fun M => by simp only [pow_one]; omega))
    (fun M i hi => by
      have hst := foldStepsStep_le_start (max M 6) i
      have h1 : (encNat (foldStepsStep^[i] (max M 6, 0)).1).length ≤ (encNat M).length + 3 :=
        (length_encNat_mono hst.1).trans (length_encNat_max_six_le M)
      have h2 : (encUnary (foldStepsStep^[i] (max M 6, 0)).2).length ≤ (encNat M).length := by
        simp only [encUnary_apply, List.length_replicate]
        exact hst.2.trans (hi.trans (clog_two_le_length_encNat M))
      rw [length_encPair]
      omega)
  exact (ComputableInPolyTime.snd encNat encUnary).comp hiter

theorem polyTime_targetDim : ComputableInPolyTime targetDim encNat encUnary := by
  unfold targetDim
  exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2)
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) polyTime_foldSteps)

theorem polyTime_scheduleList :
    ComputableInPolyTime scheduleList encNat (encList (encPair encNat encNat)) := by
  let encL := encList (encPair encNat encNat)
  let encS := encPair encNat encL
  have hstep : ComputableInPolyTime scheduleStep encS encS := by
    have hf : ComputableInPolyTime (fun s : ℕ × List (ℕ × ℕ) => s.1) encS encNat :=
      ComputableInPolyTime.fst encNat encL
    have hs : ComputableInPolyTime (fun s : ℕ × List (ℕ × ℕ) => s.2) encS encL :=
      ComputableInPolyTime.snd encNat encL
    have hnext : ComputableInPolyTime (fun s : ℕ × List (ℕ × ℕ) => nextSide s.1) encS encNat :=
      polyTime_nextSide.comp hf
    have hpair : ComputableInPolyTime (fun s : ℕ × List (ℕ × ℕ) => (nextSide s.1, s.1))
        encS (encPair encNat encNat) :=
      hnext.prod hf
    have hcons : ComputableInPolyTime (fun s : ℕ × List (ℕ × ℕ) => (nextSide s.1, s.1) :: s.2)
        encS encL :=
      (ComputableInPolyTime.cons (encPair encNat encNat)).comp (hpair.prod hs)
    exact hnext.prod hcons
  have hinit : ComputableInPolyTime (fun M : ℕ => (max M 6, ([] : List (ℕ × ℕ)))) encNat encS :=
    (ComputableInPolyTime.binary_max' ComputableInPolyTime.id'
      (ComputableInPolyTime.const 6)).prod (ComputableInPolyTime.const [])
  have hiter := ComputableInPolyTime.iterate
    (encIn := encNat) (encState := encS)
    (count := foldSteps) (init := fun M => (max M 6, [])) (step := scheduleStep)
    polyTime_foldSteps hinit hstep
    (bound := fun M => 30 * ((encNat M).length + 1) ^ 2)
    (PolyBounded.of_forall_le 30 2 (fun _ => le_rfl))
    (fun M i hi => by
      set L := (encNat M).length
      have h0 : 6 ≤ max M 6 := le_max_right M 6
      have h1_val : (scheduleStep^[i] (max M 6, [])).1 ≤ max M 6 := by
        rw [scheduleStep_fst]
        exact side_le_start h0 i
      have h1 : (encNat (scheduleStep^[i] (max M 6, [])).1).length ≤ L + 3 :=
        (length_encNat_mono h1_val).trans (length_encNat_max_six_le M)
      have hlist_eq : (scheduleStep^[i] (max M 6, [])).2 = scheduleListFrom (max M 6) i := rfl
      have hlen_le : i ≤ L :=
        hi.trans ((foldSteps_le_clog M).trans (clog_two_le_length_encNat M))
      have helem : ∀ p ∈ scheduleListFrom (max M 6) i,
          (encPair encNat encNat p).length ≤ 3 * L + 10 := by
        intro p hp
        obtain ⟨hp1, hp2⟩ := scheduleListFrom_mem_le h0 hp
        have ha := (length_encNat_mono hp1).trans (length_encNat_max_six_le M)
        have hr := (length_encNat_mono hp2).trans (length_encNat_max_six_le M)
        rw [length_encPair]
        omega
      have h2 : (encL (scheduleStep^[i] (max M 6, [])).2).length ≤ L * (6 * L + 21) := by
        rw [hlist_eq]
        refine (length_encList_le (encPair encNat encNat) _ helem).trans ?_
        rw [scheduleListFrom_length]
        exact Nat.mul_le_mul hlen_le (by omega)
      change (encPair encNat encL (scheduleStep^[i] (max M 6, []))).length ≤ 30 * (L + 1) ^ 2
      rw [length_encPair]
      have hsq : 2 * (L + 3) + 1 + L * (6 * L + 21) ≤ 30 * (L + 1) ^ 2 := by
        have : (L + 1) ^ 2 = L * L + 2 * L + 1 := by ring
        nlinarith
      omega)
  exact (ComputableInPolyTime.snd encNat encL).comp hiter

/-! #### Fold step and 1D fold chain in polynomial time -/

private theorem polyTime_tau0 {fa fx fy : α → ℕ}
    (ha : ComputableInPolyTime fa enc encNat)
    (hx : ComputableInPolyTime fx enc encNat)
    (hy : ComputableInPolyTime fy enc encNat) :
    ComputableInPolyTime (fun q => tau0 (fa q) (fx q) (fy q)) enc encNat := by
  unfold tau0
  have h2a := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) ha
  have hmid := ComputableInPolyTime.binary_sub'
    (ComputableInPolyTime.binary_sub' h2a (ComputableInPolyTime.const 5))
    (ComputableInPolyTime.binary_min' hx
      (ComputableInPolyTime.binary_sub' ha (ComputableInPolyTime.const 3)))
  have htop := ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_sub' h2a (ComputableInPolyTime.const 8))
    (ComputableInPolyTime.binary_max' hx (ComputableInPolyTime.const 2))
  exact (ComputableInPolyTime.binary_le' hy (ComputableInPolyTime.const 1)).ite_decide hx
    ((ComputableInPolyTime.binary_le' hy (ComputableInPolyTime.const 3)).ite_decide hmid htop)

private theorem polyTime_phi0 {fa fr fx fy : α → ℕ}
    (ha : ComputableInPolyTime fa enc encNat)
    (hr : ComputableInPolyTime fr enc encNat)
    (hx : ComputableInPolyTime fx enc encNat)
    (hy : ComputableInPolyTime fy enc encNat) :
    ComputableInPolyTime (fun q => phi0 (fa q) (fr q) (fx q) (fy q)) enc encNat := by
  unfold phi0
  have hr1 := ComputableInPolyTime.binary_sub' hr (ComputableInPolyTime.const 1)
  have ha1 := ComputableInPolyTime.binary_sub' ha (ComputableInPolyTime.const 1)
  have hmin := ComputableInPolyTime.binary_min' hr1 (polyTime_tau0 ha hx hy)
  have hc0 := polyTime_natBeq hx (ComputableInPolyTime.const 0)
  have hca := polyTime_natBeq hx ha1
  have hite := hc0.ite (ComputableInPolyTime.const 0) (hca.ite hr1 hmin)
  convert hite using 1
  funext q
  simp only [beq_iff_eq]

private theorem polyTime_sigma0 {fa fx fy : α → ℕ}
    (ha : ComputableInPolyTime fa enc encNat)
    (hx : ComputableInPolyTime fx enc encNat)
    (hy : ComputableInPolyTime fy enc encNat) :
    ComputableInPolyTime (fun q => sigma0 (fa q) (fx q) (fy q)) enc encBool := by
  unfold sigma0
  have ha2 := ComputableInPolyTime.binary_sub' ha (ComputableInPolyTime.const 2)
  have hc0 := polyTime_natBeq hy (ComputableInPolyTime.const 0)
  have hite := hc0.ite (ComputableInPolyTime.const true)
    ((ComputableInPolyTime.binary_le' hy (ComputableInPolyTime.const 2)).ite_decide
      (ComputableInPolyTime.binary_le' ha2 hx)
      ((ComputableInPolyTime.binary_le' hy (ComputableInPolyTime.const 4)).ite_decide
        (ComputableInPolyTime.binary_le' (ComputableInPolyTime.const 2) hx)
        (ComputableInPolyTime.const false)))
  convert hite using 1
  funext q
  simp only [beq_iff_eq]

private theorem foldl_unfoldStep_bound (l : List ((ℕ × ℕ) × ℕ)) (u B : ℕ) (acc : List Bool)
    (hu : (encNat u).length ≤ B) (hl : ∀ e ∈ l, (encNat e.1.2).length ≤ B) :
    (encNat (l.foldl unfoldStep (u, acc)).1).length ≤ B ∧
    (l.foldl unfoldStep (u, acc)).2.length = acc.length + l.length := by
  induction l generalizing u acc with
  | nil => exact ⟨hu, by simp⟩
  | cons e rest ih =>
    simp only [List.foldl_cons, unfoldStep]
    have he : (encNat (phi0 e.1.1 e.1.2 u e.2)).length ≤ B :=
      (length_encNat_mono ((phi0_le_sub_one e.1.1 e.1.2 u e.2).trans (Nat.sub_le _ _))).trans
        (hl e List.mem_cons_self)
    have hrest := ih (phi0 e.1.1 e.1.2 u e.2) (sigma0 e.1.1 u e.2 :: acc) he
      (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    refine ⟨hrest.1, ?_⟩
    rw [hrest.2, List.length_cons, List.length_cons]
    omega

/-- Unfolding one coordinate along a computed schedule and auxiliary list takes polynomial
time. -/
theorem polyTime_unfoldList {sched : α → List (ℕ × ℕ)} {u : α → ℕ} {ysRev : α → List ℕ}
    (hsched : ComputableInPolyTime sched enc (encList (encPair encNat encNat)))
    (hu : ComputableInPolyTime u enc encNat)
    (hysRev : ComputableInPolyTime ysRev enc (encList encNat)) :
    ComputableInPolyTime (fun a => unfoldList (sched a) (u a) (ysRev a))
      enc (encPair encNat encBits) := by
  let encA := encPair (encPair encNat encNat) encNat
  let encB := encPair encNat encBits
  have hlist : ComputableInPolyTime (fun a => (sched a).zip (ysRev a)) enc (encList encA) :=
    (ComputableInPolyTime.zip (encPair encNat encNat) encNat).comp (hsched.prod hysRev)
  have hinit : ComputableInPolyTime (fun a => (u a, ([] : List Bool))) enc encB :=
    hu.prod (ComputableInPolyTime.const [])
  have hstep : ComputableInPolyTime (fun p : (ℕ × List Bool) × ((ℕ × ℕ) × ℕ) =>
      unfoldStep p.1 p.2) (encPair encB encA) encB := by
    have hst := ComputableInPolyTime.fst encB encA
    have hent := ComputableInPolyTime.snd encB encA
    have hcur := (ComputableInPolyTime.fst encNat encBits).comp hst
    have hsigns := (ComputableInPolyTime.snd encNat encBits).comp hst
    have har := (ComputableInPolyTime.fst (encPair encNat encNat) encNat).comp hent
    have ha := (ComputableInPolyTime.fst encNat encNat).comp har
    have hr := (ComputableInPolyTime.snd encNat encNat).comp har
    have hy := (ComputableInPolyTime.snd (encPair encNat encNat) encNat).comp hent
    exact (polyTime_phi0 ha hr hcur hy).prod
      (ComputableInPolyTime.bitsCons (polyTime_sigma0 ha hcur hy) hsigns)
  obtain ⟨cu, du, hbu⟩ := hu.polyBounded_length.exists_le
  obtain ⟨cs, ds, hbs⟩ := hsched.polyBounded_length.exists_le
  let B : α → ℕ := fun a =>
    (encNat (u a)).length + (encList (encPair encNat encNat) (sched a)).length
  have hB : PolyBounded (fun a => (enc a).length) (fun a => 3 * B a + 1) := by
    refine PolyBounded.of_forall_le (3 * (cu + cs) + 1) (max du ds) fun a => ?_
    have h1 := (hbu a).trans (Nat.mul_le_mul_left cu
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left du ds)))
    have h2 := (hbs a).trans (Nat.mul_le_mul_left cs
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right du ds)))
    have hpow : 1 ≤ ((enc a).length + 1) ^ max du ds := Nat.one_le_pow _ _ (Nat.succ_pos _)
    dsimp only [B]
    nlinarith
  exact ComputableInPolyTime.foldl' hlist hinit hstep hB fun a i hi => by
    have hmem : ∀ e ∈ ((sched a).zip (ysRev a)).take i, (encNat e.1.2).length ≤ B a := by
      intro e he
      have he_zip := List.mem_of_mem_take he
      have he_sched : e.1 ∈ sched a := (List.of_mem_zip he_zip).1
      have h1 : (encNat e.1.2).length ≤ (encPair encNat encNat e.1).length :=
        length_le_encPair_right encNat encNat e.1
      have h2 : (encPair encNat encNat e.1).length ≤
          (encList (encPair encNat encNat) (sched a)).length :=
        SizedListEncoding.length_elem_le (sched a) e.1 he_sched
      dsimp only [B]
      omega
    have hfb := foldl_unfoldStep_bound (((sched a).zip (ysRev a)).take i) (u a) (B a) []
      (by dsimp only [B]; omega) hmem
    have hlen : (((sched a).zip (ysRev a)).take i).length ≤ B a := by
      have h1 : (((sched a).zip (ysRev a)).take i).length ≤ (sched a).length := by
        simp only [List.length_take, List.length_zip]
        omega
      have h2 : (sched a).length ≤ (encList (encPair encNat encNat) (sched a)).length :=
        SizedListEncoding.length_le (encA := encPair encNat encNat)
          (encL := encList (encPair encNat encNat)) (sched a)
      dsimp only [B]
      omega
    change (encPair encNat encBits _).length ≤ 3 * B a + 1
    rw [length_encPair]
    simp only [encBits_apply, hfb.2, List.length_nil, Nat.zero_add]
    have := hfb.1
    omega

/-! #### `snakeLabelBits` in polynomial time -/

private theorem polyTime_coordAt {bits : α → List Bool} {idx : α → ℕ}
    (hbits : ComputableInPolyTime bits enc encBits)
    (hidx : ComputableInPolyTime idx enc encUnary) :
    ComputableInPolyTime (fun a => coordAt (bits a) (idx a)) enc encNat := by
  unfold coordAt
  have h3i := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hidx
  have hdrop := ComputableInPolyTime.bitsDropWithInput hbits h3i
  have htake := ComputableInPolyTime.bitsTakeWithInput hdrop (ComputableInPolyTime.const 3)
  exact polyTime_lsbValue htake

private theorem polyTime_evalTwoDim {fM : α → ℕ} {fcode : α → CircuitCode} {fu fv : α → ℕ}
    (hM : ComputableInPolyTime fM enc encNat)
    (hcode : ComputableInPolyTime fcode enc Boolean.encCode)
    (hu : ComputableInPolyTime fu enc encNat)
    (hv : ComputableInPolyTime fv enc encNat) :
    ComputableInPolyTime (fun a => evalTwoDim (fM a) (fcode a) (fu a) (fv a)) enc encBits := by
  unfold evalTwoDim StrongSperner.width
  have hw : ComputableInPolyTime (fun a => Nat.clog 2 (fM a)) enc encUnary :=
    ComputableInPolyTime.binary_clog_two.comp hM
  have hin : ComputableInPolyTime
      (fun a => lowBits (Nat.clog 2 (fM a)) (fu a) ++ lowBits (Nat.clog 2 (fM a)) (fv a))
      enc encBits :=
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsLow hw hu)
      (ComputableInPolyTime.bitsLow hw hv)
  exact Cslib.Complexity.computableInPolyTime_evalCircuitOutputs hcode hin

/-- Encoding of a two-dimensional StrongSperner input code `(M, C.code)`. -/
abbrev encTwoDimCode : ℕ × CircuitCode ↪ List Bool :=
  encPair encNat Boolean.encCode

theorem polyTime_snakeLabelBits :
    ComputableInPolyTime snakeLabelBits (encPair encTwoDimCode encBits) encBits := by
  let encIn := encPair encTwoDimCode encBits
  have hc : ComputableInPolyTime (fun q : (ℕ × CircuitCode) × List Bool => q.1)
      encIn encTwoDimCode :=
    ComputableInPolyTime.fst encTwoDimCode encBits
  have hM : ComputableInPolyTime (fun q : (ℕ × CircuitCode) × List Bool => q.1.1) encIn encNat :=
    (ComputableInPolyTime.fst encNat Boolean.encCode).comp hc
  have hcode : ComputableInPolyTime (fun q : (ℕ × CircuitCode) × List Bool => q.1.2)
      encIn Boolean.encCode :=
    (ComputableInPolyTime.snd encNat Boolean.encCode).comp hc
  have hbits : ComputableInPolyTime (fun q : (ℕ × CircuitCode) × List Bool => q.2) encIn encBits :=
    ComputableInPolyTime.snd encTwoDimCode encBits
  have hk : ComputableInPolyTime (fun q : (ℕ × CircuitCode) × List Bool => foldSteps q.1.1)
      encIn encUnary :=
    polyTime_foldSteps.comp hM
  have hsched : ComputableInPolyTime (fun q : (ℕ × CircuitCode) × List Bool => scheduleList q.1.1)
      encIn (encList (encPair encNat encNat)) :=
    polyTime_scheduleList.comp hM
  have hu : ComputableInPolyTime (fun q : (ℕ × CircuitCode) × List Bool => coordAt q.2 0)
      encIn encNat :=
    polyTime_coordAt hbits (ComputableInPolyTime.const 0)
  have hv : ComputableInPolyTime (fun q : (ℕ × CircuitCode) × List Bool => coordAt q.2 1)
      encIn encNat :=
    polyTime_coordAt hbits (ComputableInPolyTime.const 1)
  have hrange : ComputableInPolyTime
      (fun q : (ℕ × CircuitCode) × List Bool => List.range (foldSteps q.1.1))
      encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp hk
  have hys_fwd : ComputableInPolyTime
      (fun q : (ℕ × CircuitCode) × List Bool =>
        (List.range (foldSteps q.1.1)).map fun j => coordAt q.2 (2 + j))
      encIn (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput hrange ?_
    exact polyTime_coordAt
      (hbits.comp (ComputableInPolyTime.fst encIn encUnary))
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.snd encIn encUnary))
  have hys : ComputableInPolyTime
      (fun q : (ℕ × CircuitCode) × List Bool =>
        ((List.range (foldSteps q.1.1)).map fun j => coordAt q.2 (2 + j)).reverse)
      encIn (encList encNat) :=
    (ComputableInPolyTime.listReverse encNat).comp hys_fwd
  have hys'_fwd : ComputableInPolyTime
      (fun q : (ℕ × CircuitCode) × List Bool =>
        (List.range (foldSteps q.1.1)).map fun j => coordAt q.2 (2 + foldSteps q.1.1 + j))
      encIn (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput hrange ?_
    exact polyTime_coordAt
      (hbits.comp (ComputableInPolyTime.fst encIn encUnary))
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2)
          (hk.comp (ComputableInPolyTime.fst encIn encUnary)))
        (ComputableInPolyTime.snd encIn encUnary))
  have hys' : ComputableInPolyTime
      (fun q : (ℕ × CircuitCode) × List Bool =>
        ((List.range (foldSteps q.1.1)).map fun j =>
          coordAt q.2 (2 + foldSteps q.1.1 + j)).reverse)
      encIn (encList encNat) :=
    (ComputableInPolyTime.listReverse encNat).comp hys'_fwd
  have hr1 := polyTime_unfoldList hsched hu hys
  have hr2 := polyTime_unfoldList hsched hv hys'
  have hr1_val := (ComputableInPolyTime.fst encNat encBits).comp hr1
  have hr1_signs := (ComputableInPolyTime.snd encNat encBits).comp hr1
  have hr2_val := (ComputableInPolyTime.fst encNat encBits).comp hr2
  have hr2_signs := (ComputableInPolyTime.snd encNat encBits).comp hr2
  have hM1 := ComputableInPolyTime.binary_sub' hM (ComputableInPolyTime.const 1)
  have huFinal := ComputableInPolyTime.binary_min' hr1_val hM1
  have hvFinal := ComputableInPolyTime.binary_min' hr2_val hM1
  have hout := polyTime_evalTwoDim hM hcode huFinal hvFinal
  have hs0 := ComputableInPolyTime.bitsGetDWithInput hout (ComputableInPolyTime.const 0) false
  have hs1 := ComputableInPolyTime.bitsGetDWithInput hout (ComputableInPolyTime.const 1) false
  unfold snakeLabelBits
  exact ComputableInPolyTime.bitsCons hs0
    (ComputableInPolyTime.bitsCons hs1 (ComputableInPolyTime.bitsAppend hr1_signs hr2_signs))

end PolyTime

/-! ### The compiled labelling circuit -/

/-- The folded StrongSperner labelling is computed by a uniform family of Boolean circuits
whose codes are polynomial-time computable from `(M, C.code)`. -/
theorem exists_snakeCircuits :
    ∃ C : (c : ℕ × CircuitCode) → LabelCircuit (targetDim c.1) 6,
      ComputableInPolyTime (fun c => (C c).code) encTwoDimCode Boolean.encCode ∧
      ∀ c v j, (C c).eval Boolean.interpretation v j =
        (snakeLabelBits (c, List.ofFn v)).getD j.val false := by
  have hdim : ComputableInPolyTime (fun c : ℕ × CircuitCode => targetDim c.1)
      encTwoDimCode encUnary :=
    polyTime_targetDim.comp (ComputableInPolyTime.fst encNat Boolean.encCode)
  have hin : ComputableInPolyTime
      (fun c : ℕ × CircuitCode => targetDim c.1 * StrongSperner.width 6)
      encTwoDimCode encUnary := by
    have heq : (fun c : ℕ × CircuitCode => targetDim c.1 * StrongSperner.width 6) =
        fun c => targetDim c.1 * 3 := by
      funext c; rw [width_six]
    rw [heq]
    exact ComputableInPolyTime.unary_mul' hdim (ComputableInPolyTime.const 3)
  exact Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily hin hdim polyTime_snakeLabelBits

/-- The compiled labelling circuit for a 2-dimensional StrongSperner input code. -/
noncomputable def snakeCircuit (c : ℕ × CircuitCode) : LabelCircuit (targetDim c.1) 6 :=
  exists_snakeCircuits.choose c

theorem polyTime_snakeCircuit :
    ComputableInPolyTime (fun c => (snakeCircuit c).code) encTwoDimCode Boolean.encCode :=
  exists_snakeCircuits.choose_spec.1

theorem snakeCircuit_eval (c : ℕ × CircuitCode)
    (v : Fin (targetDim c.1 * StrongSperner.width 6) → Bool) (j : Fin (targetDim c.1)) :
    (snakeCircuit c).eval Boolean.interpretation v j =
      (snakeLabelBits (c, List.ofFn v)).getD j.val false :=
  exists_snakeCircuits.choose_spec.2 c v j

/-- For every valid 2-dimensional circuit instance `(M, C)` with `M ≥ 2`, `snakeCircuit`
computes `snakeLabelling M hM (labelling C)`. -/
theorem labelling_snakeCircuit {M : ℕ} (hM : 2 ≤ M) (C : LabelCircuit 2 M) :
    labelling (snakeCircuit (M, C.code)) = snakeLabelling M hM (labelling C) := by
  funext p j
  dsimp only [labelling]
  rw [snakeCircuit_eval (M, C.code) (pointBits p) j]
  exact snakeLabelBits_ofFn_pointBits hM C p j

/-! ### Forward map and back-map on raw bit strings -/

/-- Forward map sending an instance of `StrongSperner.twoDimProblem` to an instance of
`StrongSperner.circuitProblem` with side length `6` and dimension `2 + 2 * foldSteps M`. -/
noncomputable def toUnaryInstance (x : twoDimProblem.Instance) : circuitProblem.Instance :=
  ⟨⟨targetDim x.1.1, 6,
    { circuit := snakeCircuit (twoDimCode x.1)
      low := by
        dsimp only [twoDimCode]
        rw [labelling_snakeCircuit x.2 x.1.2.circuit]
        exact boundaryLow_snakeLabelling x.2 x.1.2.low
      high := by
        dsimp only [twoDimCode]
        rw [labelling_snakeCircuit x.2 x.1.2.circuit]
        exact boundaryHigh_snakeLabelling x.2 x.1.2.high }⟩,
    ⟨by dsimp [targetDim]; omega, by dsimp; omega⟩⟩

/-- Map one decoded candidate point `pt : List ℕ` (coordinates in `{0, …, 5}`) through the
schedule and source circuit `code`, returning `((uFinal, vFinal), (sign₀, sign₁))`. -/
def decodePointEntry (M : ℕ) (code : CircuitCode) (k : ℕ) (sched : List (ℕ × ℕ))
    (pt : List ℕ) : (ℕ × ℕ) × (Bool × Bool) :=
  let u := pt.getD 0 0
  let v := pt.getD 1 0
  let ysRev := ((pt.drop 2).take k).reverse
  let ysRev' := ((pt.drop (2 + k)).take k).reverse
  let u0 := (unfoldList sched u ysRev).1
  let v0 := (unfoldList sched v ysRev').1
  let uFinal := min u0 (M - 1)
  let vFinal := min v0 (M - 1)
  let out := evalTwoDim M code uFinal vFinal
  ((uFinal, vFinal), (out.getD 0 false, out.getD 1 false))

/-- Back-map on raw bit strings returning the `2 × 2` coordinate list of the 2-dimensional
candidate (encoded with `encList (encList encNat)`). -/
def backSnakeList (q : (ℕ × CircuitCode) × List Bool) : List (List ℕ) :=
  let M := q.1.1
  let code := q.1.2
  let k := foldSteps M
  let sched := scheduleList M
  let pts := Decoder.unary.list.list.decode q.2
  let entries := pts.map (decodePointEntry M code k sched)
  let pair := pickOpposite (0, 0) entries
  [[pair.1.1, pair.1.2], [pair.2.1, pair.2.2]]

theorem decodePointEntry_ofFn {M : ℕ} (hM : 2 ≤ M) (C : LabelCircuit 2 M)
    (p : Point (targetDim M) 6) :
    decodePointEntry M C.code (foldSteps M) (scheduleList M)
      (List.ofFn fun i : Fin (targetDim M) => (p i).val) =
      (((psi M hM p 0).val, (psi M hM p 1).val),
        (labelling C (psi M hM p) 0, labelling C (psi M hM p) 1)) := by
  set pt := List.ofFn fun i : Fin (targetDim M) => (p i).val
  have hptlen : pt.length = targetDim M := List.length_ofFn
  have h0 : pt.getD 0 0 = (p ⟨0, by dsimp [targetDim]; omega⟩).val := by
    simp [pt, List.getD_eq_getElem?_getD, show 0 < targetDim M by dsimp [targetDim]; omega]
  have h1 : pt.getD 1 0 = (p ⟨1, by dsimp [targetDim]; omega⟩).val := by
    simp [pt, List.getD_eq_getElem?_getD, show 1 < targetDim M by dsimp [targetDim]; omega]
  have hys : (pt.drop 2).take (foldSteps M) = firstAux M p := by
    refine List.ext_getElem ?_ fun t ht1 ht2 => ?_
    · simp only [List.length_take, List.length_drop, hptlen, firstAux, List.length_ofFn,
        targetDim]
      omega
    · simp [pt, firstAux]
  have hys' : (pt.drop (2 + foldSteps M)).take (foldSteps M) = secondAux M p := by
    refine List.ext_getElem ?_ fun t ht1 ht2 => ?_
    · simp only [List.length_take, List.length_drop, hptlen, secondAux, List.length_ofFn,
        targetDim]
      omega
    · simp [pt, secondAux]
  dsimp only [decodePointEntry]
  rw [h0, h1, hys, hys']
  have hq0 : min (unfoldList (scheduleList M) (p ⟨0, by dsimp [targetDim]; omega⟩).val
      (firstAux M p).reverse).1 (M - 1) = (psi M hM p 0).val := by
    simp [psi]
  have hq1 : min (unfoldList (scheduleList M) (p ⟨1, by dsimp [targetDim]; omega⟩).val
      (secondAux M p).reverse).1 (M - 1) = (psi M hM p 1).val := by
    simp [psi]
  rw [hq0, hq1, evalTwoDim_code C (psi M hM p)]
  simp [List.getD_eq_getElem?_getD]

theorem backSnakeList_eq (x : twoDimProblem.Instance)
    (xs : Candidate (targetDim x.1.1) 6) :
    backSnakeList (twoDimCode x.1, encodedUnary.encSolution (toUnaryInstance x) xs) =
      coords (backSnake x.1.1 x.2 (labelling x.1.2.circuit) xs) := by
  dsimp only [backSnakeList]
  have hdec : Decoder.unary.list.list.decode
      (encodedUnary.encSolution (toUnaryInstance x) xs) = coords xs :=
    Decoder.unary.list.list.decode_enc (coords xs)
  rw [hdec]
  dsimp only [twoDimCode, coords]
  let f : Point 2 x.1.1 → ℕ × ℕ := fun q => ((q 0).val, (q 1).val)
  let zeroPt : Point 2 x.1.1 := fun _ => ⟨0, by have := x.2; omega⟩
  let rawEntries := List.ofFn fun s : Fin (targetDim x.1.1) =>
    let q := psi x.1.1 x.2 (xs s)
    (q, (labelling x.1.2.circuit q 0, labelling x.1.2.circuit q 1))
  have hentries :
      (List.ofFn fun j => List.ofFn fun i => (xs j i).val).map
        (decodePointEntry x.1.1 x.1.2.circuit.code (foldSteps x.1.1) (scheduleList x.1.1)) =
      rawEntries.map fun e => (f e.1, e.2) := by
    rw [List.map_ofFn, List.map_ofFn]
    congr 1
    funext s
    exact decodePointEntry_ofFn x.2 x.1.2.circuit (xs s)
  rw [hentries]
  have hf0 : (0, 0) = f zeroPt := rfl
  rw [hf0, pickOpposite_map f zeroPt rawEntries]
  dsimp only [backSnake, f, List.ofFn_succ, List.ofFn_zero]
  rfl

section BackPolyTime

private theorem polyTime_decodePointEntry :
    ComputableInPolyTime
      (fun q : ((ℕ × CircuitCode) × List Bool) × List ℕ =>
        decodePointEntry q.1.1.1 q.1.1.2 (foldSteps q.1.1.1) (scheduleList q.1.1.1) q.2)
      (encPair (encPair encTwoDimCode encBits) (encList encUnary))
      (encPair (encPair encNat encNat) (encPair encBool encBool)) := by
  let encP := encPair (encPair encTwoDimCode encBits) (encList encUnary)
  have houter := ComputableInPolyTime.fst (encPair encTwoDimCode encBits) (encList encUnary)
  have hpt := ComputableInPolyTime.snd (encPair encTwoDimCode encBits) (encList encUnary)
  have hc := (ComputableInPolyTime.fst encTwoDimCode encBits).comp houter
  have hM := (ComputableInPolyTime.fst encNat Boolean.encCode).comp hc
  have hcode := (ComputableInPolyTime.snd encNat Boolean.encCode).comp hc
  have hk := polyTime_foldSteps.comp hM
  have hsched := polyTime_scheduleList.comp hM
  have hu_u := ComputableInPolyTime.listGetDWithInput hpt (ComputableInPolyTime.const 0) 0
  have hv_u := ComputableInPolyTime.listGetDWithInput hpt (ComputableInPolyTime.const 1) 0
  have hu := ComputableInPolyTime.unary_to_binary.comp hu_u
  have hv := ComputableInPolyTime.unary_to_binary.comp hv_u
  have hys_u : ComputableInPolyTime
      (fun q : ((ℕ × CircuitCode) × List Bool) × List ℕ =>
        ((q.2.drop 2).take (foldSteps q.1.1.1)).reverse)
      encP (encList encUnary) :=
    (ComputableInPolyTime.listReverse encUnary).comp
      (ComputableInPolyTime.listTakeWithInput
        (ComputableInPolyTime.listDropWithInput hpt (ComputableInPolyTime.const 2)) hk)
  have hys'_u : ComputableInPolyTime
      (fun q : ((ℕ × CircuitCode) × List Bool) × List ℕ =>
        ((q.2.drop (2 + foldSteps q.1.1.1)).take (foldSteps q.1.1.1)).reverse)
      encP (encList encUnary) :=
    (ComputableInPolyTime.listReverse encUnary).comp
      (ComputableInPolyTime.listTakeWithInput
        (ComputableInPolyTime.listDropWithInput hpt
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2) hk)) hk)
  have hys := ComputableInPolyTime.reencodeList hys_u ComputableInPolyTime.unary_to_binary
  have hys' := ComputableInPolyTime.reencodeList hys'_u ComputableInPolyTime.unary_to_binary
  have hu0 := (ComputableInPolyTime.fst encNat encBits).comp (polyTime_unfoldList hsched hu hys)
  have hv0 := (ComputableInPolyTime.fst encNat encBits).comp (polyTime_unfoldList hsched hv hys')
  have hM1 := ComputableInPolyTime.binary_sub' hM (ComputableInPolyTime.const 1)
  have huFinal := ComputableInPolyTime.binary_min' hu0 hM1
  have hvFinal := ComputableInPolyTime.binary_min' hv0 hM1
  have hout := polyTime_evalTwoDim hM hcode huFinal hvFinal
  have hl0 := ComputableInPolyTime.bitsGetDWithInput hout (ComputableInPolyTime.const 0) false
  have hl1 := ComputableInPolyTime.bitsGetDWithInput hout (ComputableInPolyTime.const 1) false
  unfold decodePointEntry
  exact (huFinal.prod hvFinal).prod (hl0.prod hl1)

theorem polyTime_backSnakeList :
    ComputableInPolyTime backSnakeList
      (encPair encTwoDimCode encBits) (encList (encList encNat)) := by
  let encIn := encPair encTwoDimCode encBits
  let encPt := encPair encNat encNat
  let encLbl := encPair encBool encBool
  let encEntry := encPair encPt encLbl
  have hpts : ComputableInPolyTime
      (fun q : (ℕ × CircuitCode) × List Bool => Decoder.unary.list.list.decode q.2)
      encIn (encList (encList encUnary)) :=
    Decoder.unary.list.list.computableInPolyTime.comp
      (ComputableInPolyTime.snd encTwoDimCode encBits)
  have hentries : ComputableInPolyTime
      (fun q : (ℕ × CircuitCode) × List Bool =>
        (Decoder.unary.list.list.decode q.2).map
          (decodePointEntry q.1.1 q.1.2 (foldSteps q.1.1) (scheduleList q.1.1)))
      encIn (encList encEntry) :=
    ComputableInPolyTime.mapWithInput hpts polyTime_decodePointEntry
  have hpick : ComputableInPolyTime
      (fun l : List ((ℕ × ℕ) × (Bool × Bool)) => pickOpposite (0, 0) l)
      (encList encEntry) (encPair encPt encPt) := by
    unfold pickOpposite
    have he0 : ComputableInPolyTime
        (fun l : List ((ℕ × ℕ) × (Bool × Bool)) => l.headD ((0, 0), (false, false)))
        (encList encEntry) encEntry :=
      ComputableInPolyTime.headD ((0, 0), (false, false))
    have htest1 : ComputableInPolyTime
        (fun p : List ((ℕ × ℕ) × (Bool × Bool)) × ((ℕ × ℕ) × (Bool × Bool)) =>
          p.2.2.1 != (p.1.headD ((0, 0), (false, false))).2.1)
        (encPair (encList encEntry) encEntry) encBool :=
      polyTime_boolBne
        ((ComputableInPolyTime.fst encBool encBool).comp
          ((ComputableInPolyTime.snd encPt encLbl).comp
            (ComputableInPolyTime.snd (encList encEntry) encEntry)))
        ((ComputableInPolyTime.fst encBool encBool).comp
          ((ComputableInPolyTime.snd encPt encLbl).comp
            (he0.comp (ComputableInPolyTime.fst (encList encEntry) encEntry))))
    have htest2 : ComputableInPolyTime
        (fun p : List ((ℕ × ℕ) × (Bool × Bool)) × ((ℕ × ℕ) × (Bool × Bool)) =>
          p.2.2.2 != (p.1.headD ((0, 0), (false, false))).2.2)
        (encPair (encList encEntry) encEntry) encBool :=
      polyTime_boolBne
        ((ComputableInPolyTime.snd encBool encBool).comp
          ((ComputableInPolyTime.snd encPt encLbl).comp
            (ComputableInPolyTime.snd (encList encEntry) encEntry)))
        ((ComputableInPolyTime.snd encBool encBool).comp
          ((ComputableInPolyTime.snd encPt encLbl).comp
            (he0.comp (ComputableInPolyTime.fst (encList encEntry) encEntry))))
    have he1 : ComputableInPolyTime
        (fun l : List ((ℕ × ℕ) × (Bool × Bool)) =>
          (l.find? (fun e => e.2.1 != (l.headD ((0, 0), (false, false))).2.1)).getD
            (l.headD ((0, 0), (false, false))))
        (encList encEntry) encEntry :=
      ComputableInPolyTime.optionGetDWithInput
        (ComputableInPolyTime.findWithInput ComputableInPolyTime.id' htest1) he0
    have he2 : ComputableInPolyTime
        (fun l : List ((ℕ × ℕ) × (Bool × Bool)) =>
          (l.find? (fun e => e.2.2 != (l.headD ((0, 0), (false, false))).2.2)).getD
            (l.headD ((0, 0), (false, false))))
        (encList encEntry) encEntry :=
      ComputableInPolyTime.optionGetDWithInput
        (ComputableInPolyTime.findWithInput ComputableInPolyTime.id' htest2) he0
    have he0_1 := (ComputableInPolyTime.fst encPt encLbl).comp he0
    have he1_1 := (ComputableInPolyTime.fst encPt encLbl).comp he1
    have he2_1 := (ComputableInPolyTime.fst encPt encLbl).comp he2
    have he0_21 := (ComputableInPolyTime.fst encBool encBool).comp
      ((ComputableInPolyTime.snd encPt encLbl).comp he0)
    have he0_22 := (ComputableInPolyTime.snd encBool encBool).comp
      ((ComputableInPolyTime.snd encPt encLbl).comp he0)
    have he1_22 := (ComputableInPolyTime.snd encBool encBool).comp
      ((ComputableInPolyTime.snd encPt encLbl).comp he1)
    have he2_21 := (ComputableInPolyTime.fst encBool encBool).comp
      ((ComputableInPolyTime.snd encPt encLbl).comp he2)
    have hc1 := polyTime_boolBne he1_22 he0_22
    have hc2 := ComputableInPolyTime.beq he2_21 he0_21
    exact hc1.ite (he0_1.prod he1_1) (hc2.ite (he1_1.prod he2_1) (he0_1.prod he2_1))
  have hpair := hpick.comp hentries
  have hmkPt : ComputableInPolyTime (fun p : ℕ × ℕ => [p.1, p.2]) encPt (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp
      ((ComputableInPolyTime.fst encNat encNat).prod
        ((ComputableInPolyTime.cons encNat).comp
          ((ComputableInPolyTime.snd encNat encNat).prod (ComputableInPolyTime.const []))))
  have hmkPair : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) => [[p.1.1, p.1.2], [p.2.1, p.2.2]])
      (encPair encPt encPt) (encList (encList encNat)) :=
    (ComputableInPolyTime.cons (encList encNat)).comp
      ((hmkPt.comp (ComputableInPolyTime.fst encPt encPt)).prod
        ((ComputableInPolyTime.cons (encList encNat)).comp
          ((hmkPt.comp (ComputableInPolyTime.snd encPt encPt)).prod
            (ComputableInPolyTime.const []))))
  exact hmkPair.comp hpair

end BackPolyTime

end TfnpLean.StrongSperner.Snake

namespace TfnpLean.StrongSperner

open Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity (CircuitCode)
open Turing.MultiTapeTM ComputableInPolyTime
open Snake

private theorem encSolution_twoDim_eq (x : twoDimProblem.Instance) (qs : Candidate 2 x.1.1) :
    encodedTwoDim.encSolution x qs = encList (encList encNat) (coords qs) :=
  rfl

/-- **Arrow c (snake embedding)**: StrongSperner with `N = 2` and `M` in binary reduces in
polynomial time to StrongSperner with `M` in unary (always targeting side length `6` and
dimension `2 + 2 * foldSteps M`) [DFHM24, Remark 3, p. 11; CDT09, §7; DFHM22a, §4.2]. -/
noncomputable def toUnary : PolyTimeReduction encodedTwoDim encodedUnary where
  f := toUnaryInstance
  g x xs := backSnake x.1.1 x.2 (labelling x.1.2.circuit) xs
  correct x xs hsol := by
    have hsol' : Close xs ∧ Cover (snakeLabelling x.1.1 x.2 (labelling x.1.2.circuit)) xs := by
      simpa [encodedUnary, circuitProblem, toUnaryInstance, twoDimCode,
        CircuitInstance.toInstance, Instance.IsSolution,
        labelling_snakeCircuit x.2 x.1.2.circuit] using hsol
    exact isSolution_backSnake x.2 hsol'.1 hsol'.2
  f_polyTime := by
    have hdim : ComputableInPolyTime (fun c : ℕ × CircuitCode => targetDim c.1)
        encTwoDimCode encUnary :=
      polyTime_targetDim.comp (ComputableInPolyTime.fst encNat Boolean.encCode)
    have h : ComputableInPolyTime
        (fun c : ℕ × CircuitCode => (targetDim c.1, (6, (snakeCircuit c).code)))
        encTwoDimCode (encPair encUnary (encPair encUnary Boolean.encCode)) :=
      hdim.prod ((ComputableInPolyTime.const 6).prod polyTime_snakeCircuit)
    exact computableInPolyTime_of_enc_eq (fun x => twoDimCode x.1) h (fun _ => rfl) (fun _ => rfl)
  g_polyTime := by
    refine ⟨fun q => encList (encList encNat) (backSnakeList (twoDimCode q.1.1, q.2)), ?_, ?_⟩
    · exact computableInPolyTime_of_enc_eq (fun q => (twoDimCode q.1.1, q.2))
        polyTime_backSnakeList (fun _ => rfl) (fun _ => rfl)
    · intro x xs
      dsimp only
      rw [encSolution_twoDim_eq x, backSnakeList_eq x xs]

/-- StrongSperner with `N = 2` and `M` in binary reduces to StrongSperner with `M` in unary:
the third step (arrow c) of the hardness chain [DFHM24, Remark 3, p. 11]. -/
theorem twoDim_reducesTo_unary : ReducesTo encodedTwoDim encodedUnary :=
  ⟨toUnary⟩

end TfnpLean.StrongSperner
