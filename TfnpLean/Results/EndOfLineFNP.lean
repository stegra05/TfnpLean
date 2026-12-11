/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.PPAD
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Result: End-of-Line is in FNP and PPAD-complete

Proves the two cost conditions (`PolyBalanced` and `PolyVerifiable`) for `EndOfLine.encoded`,
establishing `EndOfLine.encoded ∈ FNP`, `EndOfLine.encoded ∈ TFNP`, and unconditional
`Complete PPAD EndOfLine.encoded` via `EndOfLine.complete_PPAD`.

## Main statements

* `EndOfLine.encoded_polyBalanced`: candidate vertices have length at most the input length.
* `EndOfLine.encoded_polyVerifiable`: candidate vertices are checked in polynomial time by
  evaluating the successor and predecessor circuit codes.
* `EndOfLine.encoded_mem_FNP`: `EndOfLine.encoded ∈ FNP`.
* `EndOfLine.encoded_mem_TFNP`: `EndOfLine.encoded ∈ TFNP`.
* `EndOfLine.isComplete_PPAD`: `Complete PPAD EndOfLine.encoded`.
-/

@[expose] public section

namespace TfnpLean.EndOfLine

open Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity (CircuitCode evalCircuitOutputs evalCircuitOutputs_code
  computableInPolyTime_evalCircuitOutputs)
open Turing.MultiTapeTM

/-- Candidate vertices have length `n`, which is bounded by the unary prefix `n` of
`EndOfLine.encoded`. -/
theorem encoded_polyBalanced : EndOfLine.encoded.PolyBalanced := by
  refine ⟨Polynomial.X, fun x v _ => ?_⟩
  have hsol : (encoded.encSolution x v).length = x.1 := List.length_ofFn
  have hinst : (encoded.encInstance x).length =
      (encPair encUnary (encPair Boolean.encCode Boolean.encCode) (toCode x)).length := rfl
  rw [hsol, hinst]
  have hle := length_le_encPair_left encUnary (encPair Boolean.encCode Boolean.encCode) (toCode x)
  simpa [Polynomial.eval_X, encUnary_apply, toCode] using hle

/-- Raw polynomial-time verifier on `((n, (pCode, sCode)), w)`. -/
def rawVerify (q : (ℕ × CircuitCode × CircuitCode) × List Bool) : Bool :=
  let n := q.1.1
  let pCode := q.1.2.1
  let sCode := q.1.2.2
  let w := q.2
  (w.length == n) &&
    (evalCircuitOutputs pCode (evalCircuitOutputs sCode w) != w ||
      (evalCircuitOutputs sCode (evalCircuitOutputs pCode w) != w &&
        w != List.replicate n false))

theorem rawVerify_polyTime :
    ComputableInPolyTime rawVerify (encPair encCode encBits) encBool := by
  unfold rawVerify
  have hLen : ComputableInPolyTime
      (fun q : (ℕ × CircuitCode × CircuitCode) × List Bool => q.2.length == q.1.1)
      (encPair encCode encBits) encBool := by fun_prop
  have hS : ComputableInPolyTime
      (fun q : (ℕ × CircuitCode × CircuitCode) × List Bool =>
        evalCircuitOutputs q.1.2.2 q.2)
      (encPair encCode encBits) encBits := by fun_prop
  have hP : ComputableInPolyTime
      (fun q : (ℕ × CircuitCode × CircuitCode) × List Bool =>
        evalCircuitOutputs q.1.2.1 q.2)
      (encPair encCode encBits) encBits := by fun_prop
  have hPS : ComputableInPolyTime
      (fun q : (ℕ × CircuitCode × CircuitCode) × List Bool =>
        evalCircuitOutputs q.1.2.1 (evalCircuitOutputs q.1.2.2 q.2) != q.2)
      (encPair encCode encBits) encBool :=
    ComputableInPolyTime.bne
      (computableInPolyTime_evalCircuitOutputs (by fun_prop) hS) (by fun_prop)
  have hSP : ComputableInPolyTime
      (fun q : (ℕ × CircuitCode × CircuitCode) × List Bool =>
        evalCircuitOutputs q.1.2.2 (evalCircuitOutputs q.1.2.1 q.2) != q.2)
      (encPair encCode encBits) encBool :=
    ComputableInPolyTime.bne
      (computableInPolyTime_evalCircuitOutputs (by fun_prop) hP) (by fun_prop)
  have hNeZeros : ComputableInPolyTime
      (fun q : (ℕ × CircuitCode × CircuitCode) × List Bool =>
        q.2 != List.replicate q.1.1 false)
      (encPair encCode encBits) encBool := by fun_prop
  have hSecond : ComputableInPolyTime
      (fun q : (ℕ × CircuitCode × CircuitCode) × List Bool =>
        evalCircuitOutputs q.1.2.2 (evalCircuitOutputs q.1.2.1 q.2) != q.2 &&
          q.2 != List.replicate q.1.1 false)
      (encPair encCode encBits) encBool :=
    ComputableInPolyTime.bool_and.comp (hSP.prod hNeZeros)
  have hCond : ComputableInPolyTime
      (fun q : (ℕ × CircuitCode × CircuitCode) × List Bool =>
        evalCircuitOutputs q.1.2.1 (evalCircuitOutputs q.1.2.2 q.2) != q.2 ||
          (evalCircuitOutputs q.1.2.2 (evalCircuitOutputs q.1.2.1 q.2) != q.2 &&
            q.2 != List.replicate q.1.1 false))
      (encPair encCode encBits) encBool :=
    ComputableInPolyTime.bool_or.comp (hPS.prod hSecond)
  exact ComputableInPolyTime.bool_and.comp (hLen.prod hCond)

private theorem list_ofFn_zeros (n : ℕ) :
    List.ofFn (zeros (n := n)) = List.replicate n false := by
  apply List.ext_getElem <;> simp [zeros]

private theorem eval_eq_of_list_ofFn {n : ℕ} (I : Instance n) (v : Vertex n) :
    evalCircuitOutputs I.P.code (evalCircuitOutputs I.S.code (List.ofFn v)) =
      List.ofFn (I.P.fn (I.S.fn v)) ∧
    evalCircuitOutputs I.S.code (evalCircuitOutputs I.P.code (List.ofFn v)) =
      List.ofFn (I.S.fn (I.P.fn v)) := by
  constructor
  · change evalCircuitOutputs I.P.code (evalCircuitOutputs I.S.code (List.ofFn v)) =
      List.ofFn (I.P.eval Boolean.interpretation (I.S.eval Boolean.interpretation v))
    rw [evalCircuitOutputs_code, evalCircuitOutputs_code]
  · change evalCircuitOutputs I.S.code (evalCircuitOutputs I.P.code (List.ofFn v)) =
      List.ofFn (I.S.eval Boolean.interpretation (I.P.eval Boolean.interpretation v))
    rw [evalCircuitOutputs_code, evalCircuitOutputs_code]

theorem rawVerify_eq_true_iff (x : Σ n, Instance n) (w : List Bool) :
    rawVerify (toCode x, w) = true ↔ ∃ v : Vertex x.1, List.ofFn v = w ∧ x.2.IsSolution v := by
  rcases x with ⟨n, I⟩
  constructor
  · intro hw
    simp only [rawVerify, toCode, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      bne_iff_ne, ne_eq] at hw
    rcases hw with ⟨hlen, hcond⟩
    let v : Vertex n := fun i => w[i.val]'(by omega)
    have hv : List.ofFn v = w := by
      apply List.ext_getElem (by simp [hlen])
      intro i hi _
      simp [v]
    refine ⟨v, hv, ?_⟩
    rw [← hv] at hcond
    obtain ⟨hPS, hSP⟩ := eval_eq_of_list_ofFn I v
    rw [hPS, hSP, ← list_ofFn_zeros n] at hcond
    rcases hcond with h1 | ⟨h2, h3⟩
    · left
      intro hEq
      exact h1 (congrArg List.ofFn hEq)
    · right
      refine ⟨?_, ?_⟩
      · intro hEq
        exact h2 (congrArg List.ofFn hEq)
      · intro hEq
        exact h3 (congrArg List.ofFn hEq)
  · rintro ⟨v, rfl, hv⟩
    obtain ⟨hPS, hSP⟩ := eval_eq_of_list_ofFn I v
    simp only [rawVerify, toCode, List.length_ofFn, beq_self_eq_true, Bool.true_and,
      Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq]
    rw [hPS, hSP, ← list_ofFn_zeros n]
    rcases hv with h1 | ⟨h2, h3⟩
    · left
      intro hEq
      exact h1 (List.ofFn_injective hEq)
    · right
      refine ⟨?_, ?_⟩
      · intro hEq
        exact h2 (List.ofFn_injective hEq)
      · intro hEq
        exact h3 (List.ofFn_injective hEq)

/-- Solutions of `EndOfLine.encoded` can be checked in polynomial time. -/
theorem encoded_polyVerifiable : EndOfLine.encoded.PolyVerifiable := by
  refine ⟨fun p => rawVerify (toCode p.1, p.2), ?_, ?_⟩
  · exact computableInPolyTime_of_enc_eq (fun p => (toCode p.1, p.2)) rawVerify_polyTime
      (fun _ => rfl) (fun _ => rfl)
  · intro x w
    exact rawVerify_eq_true_iff x w

/-- `EndOfLine.encoded` is in `FNP`. -/
theorem encoded_mem_FNP : EndOfLine.encoded ∈ FNP :=
  ⟨encoded_polyBalanced, encoded_polyVerifiable⟩

/-- `EndOfLine.encoded` is in `TFNP`. -/
theorem encoded_mem_TFNP : EndOfLine.encoded ∈ TFNP :=
  ⟨encoded_mem_FNP, problem_isTotal⟩

/-- `EndOfLine.encoded` is unconditionally PPAD-complete. -/
theorem isComplete_PPAD : Complete PPAD EndOfLine.encoded :=
  complete_PPAD encoded_mem_FNP

end TfnpLean.EndOfLine
