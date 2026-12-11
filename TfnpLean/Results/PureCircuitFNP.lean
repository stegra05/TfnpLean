/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.TFNP
public import TfnpLean.PureCircuitEncoded
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Result: Pure-Circuit is in FNP

Proves `PolyBalanced` and `PolyVerifiable` for `PureCircuit.encoded S` for every gate set
`S`, establishing `PureCircuit.encoded S ∈ FNP` (in particular for `S = norPurify`).

## Main statements

* `PureCircuit.encoded_polyBalanced`: candidate assignments have length `2 * n`, at most
  twice the unary prefix `n` of `PureCircuit.encoded S`.
* `PureCircuit.encoded_polyVerifiable`: candidate bit strings are checked in polynomial time
  by validating each two-bit node block and evaluating every raw gate constraint.
* `PureCircuit.encoded_mem_FNP`: `PureCircuit.encoded S ∈ FNP`.
-/

@[expose] public section

namespace TfnpLean.PureCircuit

open Turing.MultiTapeTM

/-- Candidate assignments have length `2 * n`, bounded by `2 * |(encoded S).encInstance x|`. -/
theorem encoded_polyBalanced (S : Finset GateType) : (encoded S).PolyBalanced := by
  refine ⟨Polynomial.C 2 * Polynomial.X, fun x a _ => ?_⟩
  have hsol : ((encoded S).encSolution x a).length = 2 * x.1 := length_bitsOf a
  have hinst : ((encoded S).encInstance x).length =
      (encPair encUnary (encList encRawGate) (rawInstance x)).length := rfl
  rw [hsol, hinst, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hle := length_le_encPair_left encUnary (encList encRawGate) (rawInstance x)
  have hx : x.1 ≤ (encPair encUnary (encList encRawGate) (rawInstance x)).length :=
    le_trans (by simp [encUnary_apply, rawInstance]) hle
  omega

/-- Check that the two-bit block for node `i` is not the unused encoding `[true, true]`. -/
def rawBitPairOk (w : List Bool) (i : ℕ) : Bool :=
  !(w.getD (2 * i) false && w.getD (2 * i + 1) false)

/-- Decode the two-bit block of node `i` to `0` (`zero`), `1` (`one`), or `2` (`bot`). -/
def rawNodeVal (w : List Bool) (i : ℕ) : ℕ :=
  if w.getD (2 * i) false then 2
  else if w.getD (2 * i + 1) false then 1
  else 0

/-- Check whether raw gate `g` is satisfied by the assignment encoded in `w`. -/
def rawGateSatisfied (w : List Bool) (g : RawGate) : Bool :=
  let t := g.1
  let xu := rawNodeVal w g.2.1
  let xv := rawNodeVal w g.2.2.1
  let xw := rawNodeVal w g.2.2.2
  if t == 0 then
    (!(xu == 0 && xv == 0) || xw == 1) && (!(xu == 1 || xv == 1) || xw == 0)
  else if t == 1 then
    ((xv == 0 || xv == 1) || (xw == 0 || xw == 1)) &&
      (!(xu == 0 || xu == 1) || (xv == xu && xw == xu))
  else if t == 2 then
    (!(xu == 0) || xv == 0) && (!(xu == 1) || xv == 1)
  else if t == 3 then
    (!(xu == 0) || xv == 1) && (!(xu == 1) || xv == 0)
  else if t == 4 then
    (!(xu == 0 && xv == 0) || xw == 0) && (!(xu == 1 || xv == 1) || xw == 1)
  else if t == 5 then
    (!(xu == 1 && xv == 1) || xw == 1) && (!(xu == 0 || xv == 0) || xw == 0)
  else if t == 6 then
    (!(xu == 1 && xv == 1) || xw == 0) && (!(xu == 0 || xv == 0) || xw == 1)
  else
    false

/-- Raw polynomial-time verifier on `((n, gates), w)`. -/
def rawVerify (q : (ℕ × List RawGate) × List Bool) : Bool :=
  let n := q.1.1
  let gates := q.1.2
  let w := q.2
  (w.length == 2 * n) &&
    ((List.range n).all (rawBitPairOk w) && gates.all (rawGateSatisfied w))

private theorem rawBitPairOk_polyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ => rawBitPairOk p.1 p.2)
      (encPair encBits encUnary) encBool := by
  unfold rawBitPairOk
  have h0 : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.getD (2 * p.2) false)
      (encPair encBits encUnary) encBool := by fun_prop
  have h1 : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.getD (2 * p.2 + 1) false)
      (encPair encBits encUnary) encBool := by fun_prop
  exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bool_and.comp (h0.prod h1))

private theorem rawNodeVal_polyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ => rawNodeVal p.1 p.2)
      (encPair encBits encUnary) encUnary := by
  unfold rawNodeVal
  have h0 : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.getD (2 * p.2) false)
      (encPair encBits encUnary) encBool := by fun_prop
  have h1 : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.getD (2 * p.2 + 1) false)
      (encPair encBits encUnary) encBool := by fun_prop
  exact ComputableInPolyTime.ite' h0 (ComputableInPolyTime.const 2)
    (ComputableInPolyTime.ite' h1 (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0))

private theorem rawGateSatisfied_polyTime :
    ComputableInPolyTime (fun p : List Bool × RawGate => rawGateSatisfied p.1 p.2)
      (encPair encBits encRawGate) encBool := by
  unfold rawGateSatisfied
  have hpu : ComputableInPolyTime (fun p : List Bool × RawGate => (p.1, p.2.2.1))
      (encPair encBits encRawGate) (encPair encBits encUnary) := by fun_prop
  have hpv : ComputableInPolyTime (fun p : List Bool × RawGate => (p.1, p.2.2.2.1))
      (encPair encBits encRawGate) (encPair encBits encUnary) := by fun_prop
  have hpw : ComputableInPolyTime (fun p : List Bool × RawGate => (p.1, p.2.2.2.2))
      (encPair encBits encRawGate) (encPair encBits encUnary) := by fun_prop
  have hu : ComputableInPolyTime (fun p : List Bool × RawGate => rawNodeVal p.1 p.2.2.1)
      (encPair encBits encRawGate) encUnary :=
    rawNodeVal_polyTime.comp hpu
  have hv : ComputableInPolyTime (fun p : List Bool × RawGate => rawNodeVal p.1 p.2.2.2.1)
      (encPair encBits encRawGate) encUnary :=
    rawNodeVal_polyTime.comp hpv
  have hw : ComputableInPolyTime (fun p : List Bool × RawGate => rawNodeVal p.1 p.2.2.2.2)
      (encPair encBits encRawGate) encUnary :=
    rawNodeVal_polyTime.comp hpw
  have ht : ComputableInPolyTime (fun p : List Bool × RawGate => p.2.1)
      (encPair encBits encRawGate) encUnary := by fun_prop
  have heq0 (f : List Bool × RawGate → ℕ)
      (hf : ComputableInPolyTime f (encPair encBits encRawGate) encUnary) :
      ComputableInPolyTime (fun p => f p == 0) (encPair encBits encRawGate) encBool :=
    ComputableInPolyTime.unary_beq hf (ComputableInPolyTime.const 0)
  have heq1 (f : List Bool × RawGate → ℕ)
      (hf : ComputableInPolyTime f (encPair encBits encRawGate) encUnary) :
      ComputableInPolyTime (fun p => f p == 1) (encPair encBits encRawGate) encBool :=
    ComputableInPolyTime.unary_beq hf (ComputableInPolyTime.const 1)
  have hu0 := heq0 _ hu; have hu1 := heq1 _ hu
  have hv0 := heq0 _ hv; have hv1 := heq1 _ hv
  have hw0 := heq0 _ hw; have hw1 := heq1 _ hw
  have hvu := ComputableInPolyTime.unary_beq hv hu
  have hwu := ComputableInPolyTime.unary_beq hw hu
  have bAnd {f g : List Bool × RawGate → Bool}
      (hf : ComputableInPolyTime f (encPair encBits encRawGate) encBool)
      (hg : ComputableInPolyTime g (encPair encBits encRawGate) encBool) :=
    ComputableInPolyTime.bool_and.comp (hf.prod hg)
  have bOr {f g : List Bool × RawGate → Bool}
      (hf : ComputableInPolyTime f (encPair encBits encRawGate) encBool)
      (hg : ComputableInPolyTime g (encPair encBits encRawGate) encBool) :=
    ComputableInPolyTime.bool_or.comp (hf.prod hg)
  have bNot {f : List Bool × RawGate → Bool}
      (hf : ComputableInPolyTime f (encPair encBits encRawGate) encBool) :=
    ComputableInPolyTime.bool_not.comp hf
  have hNor := bAnd (bOr (bNot (bAnd hu0 hv0)) hw1) (bOr (bNot (bOr hu1 hv1)) hw0)
  have hPurify := bAnd (bOr (bOr hv0 hv1) (bOr hw0 hw1))
    (bOr (bNot (bOr hu0 hu1)) (bAnd hvu hwu))
  have hCopy := bAnd (bOr (bNot hu0) hv0) (bOr (bNot hu1) hv1)
  have hNot := bAnd (bOr (bNot hu0) hv1) (bOr (bNot hu1) hv0)
  have hOr := bAnd (bOr (bNot (bAnd hu0 hv0)) hw0) (bOr (bNot (bOr hu1 hv1)) hw1)
  have hAnd := bAnd (bOr (bNot (bAnd hu1 hv1)) hw1) (bOr (bNot (bOr hu0 hv0)) hw0)
  have hNand := bAnd (bOr (bNot (bAnd hu1 hv1)) hw0) (bOr (bNot (bOr hu0 hv0)) hw1)
  exact ComputableInPolyTime.ite'
    (ComputableInPolyTime.unary_beq ht (ComputableInPolyTime.const 0)) hNor
    (ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_beq ht (ComputableInPolyTime.const 1)) hPurify
      (ComputableInPolyTime.ite'
        (ComputableInPolyTime.unary_beq ht (ComputableInPolyTime.const 2)) hCopy
        (ComputableInPolyTime.ite'
          (ComputableInPolyTime.unary_beq ht (ComputableInPolyTime.const 3)) hNot
          (ComputableInPolyTime.ite'
            (ComputableInPolyTime.unary_beq ht (ComputableInPolyTime.const 4)) hOr
            (ComputableInPolyTime.ite'
              (ComputableInPolyTime.unary_beq ht (ComputableInPolyTime.const 5)) hAnd
              (ComputableInPolyTime.ite'
                (ComputableInPolyTime.unary_beq ht (ComputableInPolyTime.const 6)) hNand
                (ComputableInPolyTime.const false)))))))

theorem rawVerify_polyTime :
    ComputableInPolyTime rawVerify (encPair encRawInstance encBits) encBool := by
  unfold rawVerify
  have hLen : ComputableInPolyTime
      (fun q : (ℕ × List RawGate) × List Bool => q.2.length == 2 * q.1.1)
      (encPair encRawInstance encBits) encBool := by fun_prop
  have hRange : ComputableInPolyTime
      (fun q : (ℕ × List RawGate) × List Bool => List.range q.1.1)
      (encPair encRawInstance encBits) (encList encUnary) := by fun_prop
  have hPairIn : ComputableInPolyTime
      (fun p : ((ℕ × List RawGate) × List Bool) × ℕ => (p.1.2, p.2))
      (encPair (encPair encRawInstance encBits) encUnary) (encPair encBits encUnary) := by fun_prop
  have hPairTest : ComputableInPolyTime
      (fun p : ((ℕ × List RawGate) × List Bool) × ℕ => rawBitPairOk p.1.2 p.2)
      (encPair (encPair encRawInstance encBits) encUnary) encBool :=
    rawBitPairOk_polyTime.comp hPairIn
  have hAllPairs : ComputableInPolyTime
      (fun q : (ℕ × List RawGate) × List Bool =>
        (List.range q.1.1).all (rawBitPairOk q.2))
      (encPair encRawInstance encBits) encBool :=
    ComputableInPolyTime.allWithInput hRange hPairTest
  have hGateIn : ComputableInPolyTime
      (fun p : ((ℕ × List RawGate) × List Bool) × RawGate => (p.1.2, p.2))
      (encPair (encPair encRawInstance encBits) encRawGate) (encPair encBits encRawGate) := by
    fun_prop
  have hGateTest : ComputableInPolyTime
      (fun p : ((ℕ × List RawGate) × List Bool) × RawGate => rawGateSatisfied p.1.2 p.2)
      (encPair (encPair encRawInstance encBits) encRawGate) encBool :=
    rawGateSatisfied_polyTime.comp hGateIn
  have hAllGates : ComputableInPolyTime
      (fun q : (ℕ × List RawGate) × List Bool =>
        q.1.2.all (rawGateSatisfied q.2))
      (encPair encRawInstance encBits) encBool :=
    ComputableInPolyTime.allWithInput (by fun_prop) hGateTest
  exact ComputableInPolyTime.bool_and.comp
    (hLen.prod (ComputableInPolyTime.bool_and.comp (hAllPairs.prod hAllGates)))

private def valueCode : Value → ℕ
  | .zero => 0
  | .one => 1
  | .bot => 2

private def decodeValue (b0 b1 : Bool) : Value :=
  if b0 then .bot else if b1 then .one else .zero

private def decodeAssignment (n : ℕ) (w : List Bool) (i : Fin n) : Value :=
  decodeValue (w.getD (2 * i.val) false) (w.getD (2 * i.val + 1) false)

private theorem bitsOf_decodeAssignment (n : ℕ) (w : List Bool)
    (hlen : w.length = 2 * n)
    (hvalid : ∀ i ∈ List.range n, rawBitPairOk w i = true) :
    bitsOf (decodeAssignment n w) = w := by
  induction n generalizing w with
  | zero =>
    simp only [Nat.mul_zero, List.length_eq_zero_iff] at hlen
    subst hlen
    rfl
  | succ n ih =>
    rcases w with _ | ⟨b0, _ | ⟨b1, w'⟩⟩
    · simp at hlen
    · simp at hlen; omega
    · have hlen' : w'.length = 2 * n := by simp at hlen; omega
      have h0 : rawBitPairOk (b0 :: b1 :: w') 0 = true :=
        hvalid 0 (List.mem_range.mpr (Nat.zero_lt_succ n))
      simp only [rawBitPairOk, Nat.mul_zero, Nat.zero_add, List.getD_cons_zero,
        List.getD_cons_succ, Bool.not_and, Bool.or_eq_true, Bool.not_eq_true'] at h0
      have hhead : (decodeValue b0 b1).bits = [b0, b1] := by
        cases b0 <;> cases b1 <;> simp_all [decodeValue, Value.bits]
      have hvalid' : ∀ i ∈ List.range n, rawBitPairOk w' i = true := by
        intro i hi
        have hi' := hvalid (i + 1) (List.mem_range.mpr (Nat.succ_lt_succ (List.mem_range.mp hi)))
        simpa [rawBitPairOk, Nat.mul_add, Nat.add_assoc] using hi'
      have ih' := ih w' hlen' hvalid'
      have htail : (fun i : Fin n => decodeAssignment (n + 1) (b0 :: b1 :: w') i.succ) =
          decodeAssignment n w' := by
        funext i
        simp [decodeAssignment, Nat.mul_add, Nat.add_assoc]
      rw [bitsOf, List.ofFn_succ, List.flatMap_cons, htail, ← bitsOf, ih',
        show decodeAssignment (n + 1) (b0 :: b1 :: w') 0 = decodeValue b0 b1 by
          simp [decodeAssignment], hhead]
      rfl

private theorem getD_bitsOf_even {n : ℕ} (a : Fin n → Value) (i : Fin n) :
    (bitsOf a).getD (2 * i.val) false = ((a i).bits).getD 0 false ∧
    (bitsOf a).getD (2 * i.val + 1) false = ((a i).bits).getD 1 false := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [bitsOf, List.ofFn_succ, List.flatMap_cons]
    have hlen : (a 0).bits.length = 2 := by cases a 0 <;> rfl
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_add]
      cases h0 : a 0 <;> simp [Value.bits]
    · intro j
      simp only [Fin.val_succ, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
      have h0 : 2 * j.val + 2 ≥ (a 0).bits.length := by omega
      have h1 : 2 * j.val + 3 ≥ (a 0).bits.length := by omega
      have hg0 : ((a 0).bits ++ (List.ofFn fun k : Fin n => a k.succ).flatMap Value.bits).getD
          (2 * j.val + 2) false =
          ((List.ofFn fun k : Fin n => a k.succ).flatMap Value.bits).getD (2 * j.val) false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h0, hlen]
      have hg1 : ((a 0).bits ++ (List.ofFn fun k : Fin n => a k.succ).flatMap Value.bits).getD
          (2 * j.val + 2 + 1) false =
          ((List.ofFn fun k : Fin n => a k.succ).flatMap Value.bits).getD
            (2 * j.val + 1) false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h1, hlen, Nat.add_assoc]
      rw [hg0, hg1]
      exact ih (fun k => a k.succ) j

private theorem rawBitPairOk_bitsOf {n : ℕ} (a : Fin n → Value) (i : ℕ) (hi : i < n) :
    rawBitPairOk (bitsOf a) i = true := by
  have ⟨h0, h1⟩ := getD_bitsOf_even a ⟨i, hi⟩
  simp only [rawBitPairOk, h0, h1]
  cases a ⟨i, hi⟩ <;> rfl

private theorem rawNodeVal_bitsOf {n : ℕ} (a : Fin n → Value) (i : Fin n) :
    rawNodeVal (bitsOf a) i.val = valueCode (a i) := by
  have ⟨h0, h1⟩ := getD_bitsOf_even a i
  simp only [rawNodeVal, h0, h1]
  cases a i <;> rfl

private theorem rawGateSatisfied_0 (w : List Bool) (u v xw : ℕ) :
    rawGateSatisfied w (0, u, v, xw) =
      ((!(rawNodeVal w u == 0 && rawNodeVal w v == 0) || rawNodeVal w xw == 1) &&
       (!(rawNodeVal w u == 1 || rawNodeVal w v == 1) || rawNodeVal w xw == 0)) := rfl

private theorem rawGateSatisfied_1 (w : List Bool) (u v xw : ℕ) :
    rawGateSatisfied w (1, u, v, xw) =
      (((rawNodeVal w v == 0 || rawNodeVal w v == 1) ||
        (rawNodeVal w xw == 0 || rawNodeVal w xw == 1)) &&
       (!(rawNodeVal w u == 0 || rawNodeVal w u == 1) ||
        (rawNodeVal w v == rawNodeVal w u && rawNodeVal w xw == rawNodeVal w u))) := rfl

private theorem rawGateSatisfied_2 (w : List Bool) (u v z : ℕ) :
    rawGateSatisfied w (2, u, v, z) =
      ((!(rawNodeVal w u == 0) || rawNodeVal w v == 0) &&
       (!(rawNodeVal w u == 1) || rawNodeVal w v == 1)) := rfl

private theorem rawGateSatisfied_3 (w : List Bool) (u v z : ℕ) :
    rawGateSatisfied w (3, u, v, z) =
      ((!(rawNodeVal w u == 0) || rawNodeVal w v == 1) &&
       (!(rawNodeVal w u == 1) || rawNodeVal w v == 0)) := rfl

private theorem rawGateSatisfied_4 (w : List Bool) (u v xw : ℕ) :
    rawGateSatisfied w (4, u, v, xw) =
      ((!(rawNodeVal w u == 0 && rawNodeVal w v == 0) || rawNodeVal w xw == 0) &&
       (!(rawNodeVal w u == 1 || rawNodeVal w v == 1) || rawNodeVal w xw == 1)) := rfl

private theorem rawGateSatisfied_5 (w : List Bool) (u v xw : ℕ) :
    rawGateSatisfied w (5, u, v, xw) =
      ((!(rawNodeVal w u == 1 && rawNodeVal w v == 1) || rawNodeVal w xw == 1) &&
       (!(rawNodeVal w u == 0 || rawNodeVal w v == 0) || rawNodeVal w xw == 0)) := rfl

private theorem rawGateSatisfied_6 (w : List Bool) (u v xw : ℕ) :
    rawGateSatisfied w (6, u, v, xw) =
      ((!(rawNodeVal w u == 1 && rawNodeVal w v == 1) || rawNodeVal w xw == 0) &&
       (!(rawNodeVal w u == 0 || rawNodeVal w v == 0) || rawNodeVal w xw == 1)) := rfl

private theorem rawGateSatisfied_bitsOf {n : ℕ} (a : Fin n → Value) (g : Gate n) :
    rawGateSatisfied (bitsOf a) g.toRaw = true ↔ g.Satisfied a := by
  cases g with
  | nor u v w =>
    rw [Gate.toRaw, rawGateSatisfied_0, rawNodeVal_bitsOf a u, rawNodeVal_bitsOf a v,
      rawNodeVal_bitsOf a w, Gate.Satisfied]
    cases a u <;> cases a v <;> cases a w <;> decide
  | purify u v w =>
    rw [Gate.toRaw, rawGateSatisfied_1, rawNodeVal_bitsOf a u, rawNodeVal_bitsOf a v,
      rawNodeVal_bitsOf a w, Gate.Satisfied, Value.IsPure, Value.IsPure, Value.IsPure]
    cases a u <;> cases a v <;> cases a w <;> decide
  | copy u v =>
    rw [Gate.toRaw, rawGateSatisfied_2, rawNodeVal_bitsOf a u, rawNodeVal_bitsOf a v,
      Gate.Satisfied]
    cases a u <;> cases a v <;> decide
  | not u v =>
    rw [Gate.toRaw, rawGateSatisfied_3, rawNodeVal_bitsOf a u, rawNodeVal_bitsOf a v,
      Gate.Satisfied]
    cases a u <;> cases a v <;> decide
  | or u v w =>
    rw [Gate.toRaw, rawGateSatisfied_4, rawNodeVal_bitsOf a u, rawNodeVal_bitsOf a v,
      rawNodeVal_bitsOf a w, Gate.Satisfied]
    cases a u <;> cases a v <;> cases a w <;> decide
  | and u v w =>
    rw [Gate.toRaw, rawGateSatisfied_5, rawNodeVal_bitsOf a u, rawNodeVal_bitsOf a v,
      rawNodeVal_bitsOf a w, Gate.Satisfied]
    cases a u <;> cases a v <;> cases a w <;> decide
  | nand u v w =>
    rw [Gate.toRaw, rawGateSatisfied_6, rawNodeVal_bitsOf a u, rawNodeVal_bitsOf a v,
      rawNodeVal_bitsOf a w, Gate.Satisfied]
    cases a u <;> cases a v <;> cases a w <;> decide

theorem rawVerify_eq_true_iff (x : Σ n, ListInstance S n) (w : List Bool) :
    rawVerify (rawInstance x, w) = true ↔
      ∃ a : Fin x.1 → Value, bitsOf a = w ∧ x.2.toInstance.IsSolution a := by
  rcases x with ⟨n, L⟩
  constructor
  · intro hw
    simp only [rawVerify, rawInstance, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      List.mem_map] at hw
    rcases hw with ⟨hlen, hpairs, hgates⟩
    let a : Fin n → Value := decodeAssignment n w
    have ha : bitsOf a = w := bitsOf_decodeAssignment n w hlen hpairs
    refine ⟨a, ha, fun g hg => ?_⟩
    have hgL : g ∈ L.gates := List.mem_toFinset.mp hg
    have hsat := hgates g.toRaw ⟨g, hgL, rfl⟩
    rwa [← ha, rawGateSatisfied_bitsOf] at hsat
  · rintro ⟨a, rfl, ha⟩
    simp only [rawVerify, rawInstance, length_bitsOf, beq_self_eq_true, Bool.true_and,
      Bool.and_eq_true, List.all_eq_true, List.mem_range, List.mem_map]
    refine ⟨fun i hi => rawBitPairOk_bitsOf a i hi, ?_⟩
    rintro _ ⟨g, hgL, rfl⟩
    exact (rawGateSatisfied_bitsOf a g).mpr (ha g (List.mem_toFinset.mpr hgL))

/-- Solutions of `PureCircuit.encoded S` can be checked in polynomial time. -/
theorem encoded_polyVerifiable (S : Finset GateType) : (encoded S).PolyVerifiable := by
  refine ⟨fun p => rawVerify (rawInstance p.1, p.2), ?_, ?_⟩
  · exact computableInPolyTime_of_enc_eq (fun p => (rawInstance p.1, p.2)) rawVerify_polyTime
      (fun _ => rfl) (fun _ => rfl)
  · intro x w
    exact rawVerify_eq_true_iff x w

/-- `PureCircuit.encoded S` is in `FNP` for every gate set `S`. -/
theorem encoded_mem_FNP (S : Finset GateType) : encoded S ∈ FNP :=
  ⟨encoded_polyBalanced S, encoded_polyVerifiable S⟩

end TfnpLean.PureCircuit
