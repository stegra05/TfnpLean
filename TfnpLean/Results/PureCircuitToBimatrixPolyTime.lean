/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.Results.PureCircuitPPADHard
public import TfnpLean.Results.PureCircuitToBimatrix
public import TfnpLean.BimatrixNashEncoded
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.PolyTime.Int.Table

/-!
# Result: Pure-Circuit reduces to BimatrixNash in polynomial time

Certifies the polynomial-time computability of the forward and back maps of
`PureCircuit.pureCircuitToBimatrix` over the concrete bit-string encodings
`PureCircuit.encoded norPurify` and `BimatrixNash.encoded`.

Combining this reduction with `PureCircuit.hard_PPAD` yields `BimatrixNash.hard_PPAD`.

## Main definitions

* `PureCircuit.rawFindGate`, `PureCircuit.rawToBimatrix`: polynomial-time raw forward map.
* `PureCircuit.rawBack`: polynomial-time raw back-map decoding mixed equilibria to 2-bit blocks.
* `PureCircuit.toBimatrix`: polynomial-time reduction from `PureCircuit.encoded norPurify` to
  `BimatrixNash.encoded`.

## Main statements

* `PureCircuit.reducesTo_bimatrixNash`: `PureCircuit.encoded norPurify` reduces to
  `BimatrixNash.encoded` in polynomial time.
* `BimatrixNash.hard_PPAD`: `Hard PPAD BimatrixNash.encoded`.

## References

* [A. Deligkas, J. Fearnley, A. Hollender, T. Melissourgos, *Pure-Circuit: Tight
  Inapproximability for PPAD*, J. ACM 71(5), 2024, Section 4][DFHM24]
-/

@[expose] public section

namespace TfnpLean.PureCircuit

open Cslib
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Raw forward map -/

/-- Boolean test checking whether raw gate `g` (in `norPurify`) outputs on node `i`. -/
def rawGateOutputs (i : ℕ) (g : RawGate) : Bool :=
  (decide (g.1 = 0) && decide (g.2.2.2 = i)) ||
    (decide (g.1 = 1) && (decide (g.2.2.1 = i) || decide (g.2.2.2 = i)))

/-- Look up the raw gate outputting node `i` in `gates`. -/
def rawFindGate (gates : List RawGate) (i : ℕ) : RawGate :=
  (gates.find? (rawGateOutputs i)).elim (0, 0, 0, 0) fun r => r

/-- Raw `{0, 1, 3}` polymatrix payoff contribution of raw gate `g`. -/
def rawGatePolyPayoff (g : RawGate) (i j s t : ℕ) : ℕ :=
  if decide (g.1 = 0) then
    let u := g.2.1
    let v := g.2.2.1
    if decide (j = u) || decide (j = v) then
      if decide (s = 0) && decide (t = 1) then 3
      else if decide (s = 1) && decide (t = 0) then 1
      else 0
    else 0
  else if decide (g.1 = 1) then
    let u := g.2.1
    let v := g.2.2.1
    let w := g.2.2.2
    if decide (j = u) then
      if decide (i = v) then
        if decide (s = 0) && decide (t = 0) then 1
        else if decide (s = 1) && decide (t = 1) then 3
        else 0
      else if decide (i = w) then
        if decide (s = 0) && decide (t = 0) then 3
        else if decide (s = 1) && decide (t = 1) then 1
        else 0
      else 0
    else 0
  else 0

/-- Raw row-player integer payoff table for `PureCircuit` over `norPurify`. -/
def rawTableA (n : ℕ) (gates : List RawGate) : List (List ℤ) :=
  if decide (n = 0) then [[0]]
  else tabulateTable (2 * n) (2 * n) fun r c =>
    (((rawGatePolyPayoff (rawFindGate gates (r / 2)) (r / 2) (c / 2) (r % 2) (c % 2) +
      if decide (r / 2 = c / 2) then 10 * n else 0 : ℕ) : ℤ))

/-- Raw column-player integer payoff table for `PureCircuit` over `norPurify`. -/
def rawTableB (n : ℕ) : List (List ℤ) :=
  if decide (n = 0) then [[0]]
  else tabulateTable (2 * n) (2 * n) fun r c =>
    ((((if decide (r / 2 = c / 2) && decide (r % 2 = c % 2) then 1 else 0) +
      if decide (r / 2 ≠ c / 2) then 10 * n else 0 : ℕ) : ℤ))

/-- Forward map on raw data `(n, gates) ↦ (A, B)`. -/
def rawToBimatrix (x : ℕ × List RawGate) : BimatrixNash.RawBimatrix :=
  ((rawTableA x.1 x.2).map (List.map fun z : ℤ => (z : ℚ)),
   (rawTableB x.1).map (List.map fun z : ℤ => (z : ℚ)))

/-! ### Raw back-map -/

/-- Convert a rational pair `(x_{2i}, x_{2i+1})` to the two-bit Pure-Circuit encoding. -/
def rawValueBits (x0 x1 : ℚ) : List Bool :=
  if decide (x0 = 0) then [false, true]
  else if decide (x1 = 0) then [false, false]
  else [true, false]

/-- Decode the first `n` node pairs of `xs` into concatenated 2-bit blocks. -/
def rawBackDecoded (n : ℕ) (xs : List ℚ) : List Bool :=
  (List.range n).flatMap fun i => rawValueBits (xs.getD (2 * i) 0) (xs.getD (2 * i + 1) 0)

/-- Executable back-map on `(rawInstance x, candBits)`. -/
def rawBack (p : (ℕ × List RawGate) × List Bool) : List Bool :=
  if decide (p.1.1 = 0) then []
  else (BimatrixNash.partialDecodeCandidate.decode p.2).elim [] fun cand =>
    rawBackDecoded p.1.1 cand.1

/-! ### Semantic agreement proofs -/

private theorem rawGateOutputs_iff {n : ℕ} {g : Gate n} (hg : g.type ∈ norPurify) (i : Fin n) :
    rawGateOutputs i.val g.toRaw = true ↔ i ∈ g.outputs := by
  cases g with
  | nor u v w =>
    simp only [rawGateOutputs, Gate.toRaw, Gate.outputs, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Finset.mem_singleton, Fin.ext_iff]
    simp [eq_comm]
  | purify u v w =>
    dsimp only [rawGateOutputs, Gate.toRaw]
    simp only [one_ne_zero, decide_false, Bool.false_and, decide_true, Bool.true_and,
      Bool.false_or, Bool.or_eq_true, decide_eq_true_eq, Gate.outputs, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    constructor <;> rintro (h | h) <;> [left; right; left; right] <;> exact h.symm
  | copy u v => simp [Gate.type, norPurify] at hg
  | not u v => simp [Gate.type, norPurify] at hg
  | or u v w => simp [Gate.type, norPurify] at hg
  | and u v w => simp [Gate.type, norPurify] at hg
  | nand u v w => simp [Gate.type, norPurify] at hg

private theorem rawFindGate_eq {n : ℕ} (I : ListInstance norPurify n) (i : Fin n) :
    rawFindGate (I.gates.map Gate.toRaw) i.val = (gateOfNode I.toInstance i).toRaw := by
  have hgmem : gateOfNode I.toInstance i ∈ I.gates :=
    List.mem_toFinset.mp (gateOfNode_mem I.toInstance i)
  have hgout : i ∈ (gateOfNode I.toInstance i).outputs := gateOfNode_outputs I.toInstance i
  have hgall : (gateOfNode I.toInstance i).type ∈ norPurify := I.allowed _ hgmem
  cases hres : (I.gates.map Gate.toRaw).find? (rawGateOutputs i.val) with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hres _ (List.mem_map_of_mem hgmem)
    simp [(rawGateOutputs_iff hgall i).mpr hgout] at hnone
  | some r =>
    have hr_mem := List.mem_of_find?_eq_some hres
    have hr_out := List.find?_some hres
    obtain ⟨g, hg_mem, rfl⟩ := List.mem_map.mp hr_mem
    have hg_out : i ∈ g.outputs := (rawGateOutputs_iff (I.allowed g hg_mem) i).mp hr_out
    have hg_eq : g = gateOfNode I.toInstance i :=
      eq_gateOfNode I.toInstance i (List.mem_toFinset.mpr hg_mem) hg_out
    simp [rawFindGate, hres, hg_eq]

private theorem rawGatePolyPayoff_eq {n : ℕ} {g : Gate n} (hg : g.type ∈ norPurify)
    (i j : Fin n) (s t : Fin 2) :
    ((rawGatePolyPayoff g.toRaw i.val j.val s.val t.val : ℕ) : ℚ) = gatePolyPayoff g i j s t := by
  cases g with
  | nor u v w =>
    simp only [rawGatePolyPayoff, Gate.toRaw, gatePolyPayoff, Fin.ext_iff]
    norm_num
    by_cases hju : j.val = u.val <;> by_cases hjv : j.val = v.val <;>
      fin_cases s <;> fin_cases t <;> simp [hju, hjv]
  | purify u v w =>
    simp only [rawGatePolyPayoff, Gate.toRaw, gatePolyPayoff, Fin.ext_iff]
    norm_num
    by_cases hju : j.val = u.val <;> by_cases hiv : i.val = v.val <;>
      by_cases hiw : i.val = w.val <;> fin_cases s <;> fin_cases t <;>
      simp [hju, hiv, hiw]
  | copy u v => simp [Gate.type, norPurify] at hg
  | not u v => simp [Gate.type, norPurify] at hg
  | or u v w => simp [Gate.type, norPurify] at hg
  | and u v w => simp [Gate.type, norPurify] at hg
  | nand u v w => simp [Gate.type, norPurify] at hg

theorem rawToBimatrix_eq (x : Σ n, ListInstance norPurify n) :
    rawToBimatrix (rawInstance x) =
      BimatrixNash.rawInstance (toBimatrixInstance ⟨x.1, x.2.toInstance⟩) := by
  rcases x with ⟨_ | n, I⟩
  · simp [rawToBimatrix, rawInstance, rawTableA, rawTableB, toBimatrixInstance,
      BimatrixNash.rawInstance]
  · simp only [rawToBimatrix, rawInstance, rawTableA, rawTableB, toBimatrixInstance,
      BimatrixNash.rawInstance, Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false,
      Bool.false_eq_true, ↓reduceIte, tabulateTable]
    have hA : (List.map (List.map fun z : ℤ => (z : ℚ))
        ((List.range (2 * (n + 1))).map fun r =>
          (List.range (2 * (n + 1))).map fun c =>
            ((rawGatePolyPayoff (rawFindGate (I.gates.map Gate.toRaw) (r / 2))
                (r / 2) (c / 2) (r % 2) (c % 2) +
              if decide (r / 2 = c / 2) then 10 * (n + 1) else 0 : ℕ) : ℤ))) =
        List.ofFn fun r : Fin (2 * (n + 1)) =>
          List.ofFn fun c : Fin (2 * (n + 1)) =>
            bimatrixA I.toInstance r c := by
      refine List.ext_getElem (by simp; omega) fun r hr1 hr2 => ?_
      have hr : r < 2 * (n + 1) := by simpa using hr1
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      refine List.ext_getElem (by simp; omega) fun c hc1 hc2 => ?_
      have hc : c < 2 * (n + 1) := by simpa using hc1
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      set ri : Fin (n + 1) := ⟨r / 2, by omega⟩
      set rs : Fin 2 := ⟨r % 2, by omega⟩
      set cj : Fin (n + 1) := ⟨c / 2, by omega⟩
      set ct : Fin 2 := ⟨c % 2, by omega⟩
      have hfind := rawFindGate_eq I ri
      have hgate : gatePolyPayoff (gateOfNode I.toInstance ri) ri cj rs ct =
          ((rawGatePolyPayoff (rawFindGate (I.gates.map Gate.toRaw) (r / 2))
            (r / 2) (c / 2) (r % 2) (c % 2) : ℕ) : ℚ) := by
        dsimp only [ri] at hfind
        rw [hfind]
        exact (rawGatePolyPayoff_eq (I.toInstance.allowed _ (gateOfNode_mem I.toInstance ri))
          ri cj rs ct).symm
      dsimp only [bimatrixA]
      push_cast
      rw [← hgate]
      by_cases hij : ri = cj
      · have hv : r / 2 = c / 2 := congrArg Fin.val hij
        simp [hij, hv]
        dsimp only [ri, rs, cj, ct]
      · have hv : r / 2 ≠ c / 2 := fun h => hij (Fin.ext h)
        simp [hv]
        dsimp only [ri, rs, cj, ct]
    have hB : (List.map (List.map fun z : ℤ => (z : ℚ))
        ((List.range (2 * (n + 1))).map fun r =>
          (List.range (2 * (n + 1))).map fun c =>
            (((if decide (r / 2 = c / 2) && decide (r % 2 = c % 2) then 1 else 0) +
              if decide (r / 2 ≠ c / 2) then 10 * (n + 1) else 0 : ℕ) : ℤ))) =
        List.ofFn fun r : Fin (2 * (n + 1)) =>
          List.ofFn fun c : Fin (2 * (n + 1)) =>
            bimatrixB (n + 1) r c := by
      refine List.ext_getElem (by simp; omega) fun r hr1 hr2 => ?_
      have hr : r < 2 * (n + 1) := by simpa using hr1
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      refine List.ext_getElem (by simp; omega) fun c hc1 hc2 => ?_
      have hc : c < 2 * (n + 1) := by simpa using hc1
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
        Nat.cast_add, bimatrixB]
      push_cast
      by_cases h1 : r / 2 = c / 2 <;> by_cases h2 : r % 2 = c % 2 <;>
        simp [Fin.ext_iff, h1, h2]
    exact Prod.ext hA hB

theorem rawBack_eq (x : Σ n, ListInstance norPurify n)
    (s : BimatrixNash.Candidate (toBimatrixInstance ⟨x.1, x.2.toInstance⟩).1
      (toBimatrixInstance ⟨x.1, x.2.toInstance⟩).2.1) :
    rawBack (rawInstance x, BimatrixNash.encoded.encSolution _ s) =
      bitsOf (backPureCircuit ⟨x.1, x.2.toInstance⟩ s) := by
  rcases x with ⟨_ | n, I⟩
  · simp [rawBack, rawInstance, bitsOf]
  · simp only [rawBack, rawInstance, Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false,
      Bool.false_eq_true, ↓reduceIte, BimatrixNash.encoded, BimatrixNash.boundedProblem]
    erw [BimatrixNash.partialDecodeCandidate.decode_enc]
    simp only [Option.elim_some, rawBackDecoded, bitsOf, List.flatMap_def,
      Function.Embedding.coeFn_mk]
    refine congrArg List.flatten ?_
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    have hi : i < n + 1 := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, backPureCircuit,
      decodePureCircuit, BimatrixNash.rawCandidate]
    have hget : ∀ k : ℕ, (hk : k < 2 * (n + 1)) →
        (List.ofFn s.1).getD k 0 = s.1 ⟨k, hk⟩ := by
      intro k hk
      have hk' : k < (toBimatrixInstance ⟨n + 1, I.toInstance⟩).fst := hk
      simp [List.getD_eq_getElem?_getD, hk']
    rw [hget (2 * i) (by omega), hget (2 * i + 1) (by omega)]
    change rawValueBits (s.1 (nodeIdx (n + 1) ⟨i, hi⟩ 0))
        (s.1 (nodeIdx (n + 1) ⟨i, hi⟩ 1)) =
      Value.bits (if s.1 (nodeIdx (n + 1) ⟨i, hi⟩ 0) = 0 then .one
        else if s.1 (nodeIdx (n + 1) ⟨i, hi⟩ 1) = 0 then .zero else .bot)
    dsimp only [rawValueBits]
    by_cases h0 : s.1 (nodeIdx (n + 1) ⟨i, hi⟩ 0) = 0
    · simp [h0, Value.bits]
    · by_cases h1 : s.1 (nodeIdx (n + 1) ⟨i, hi⟩ 1) = 0 <;> simp [h0, h1, Value.bits]

/-! ### Polynomial-time certificates -/

section PolyTime

private theorem unary_eq_const {α : Type} {enc : α ↪ List Bool} {f : α → ℕ} (c : ℕ)
    (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun a => decide (f a = c)) enc encBool :=
  unary_beq hf (const c)

private theorem rawGateOutputs_polyTime :
    ComputableInPolyTime (fun p : ℕ × RawGate => rawGateOutputs p.1 p.2)
      (encPair encUnary encRawGate) encBool := by
  unfold rawGateOutputs
  fun_prop

private theorem rawFindGate_polyTime {α : Type} {enc : α ↪ List Bool}
    {gates : α → List RawGate} {i : α → ℕ}
    (hg : ComputableInPolyTime gates enc (encList encRawGate))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => rawFindGate (gates a) (i a)) enc encRawGate := by
  unfold rawFindGate
  have hfind : ComputableInPolyTime
      (fun a => (gates a).find? (fun g => rawGateOutputs (i a) g))
      enc (encOption encRawGate) :=
    findWith (rawGateOutputs_polyTime) hi hg
  exact hfind.optionElimWithInput (body := fun _ r => r) (const (0, 0, 0, 0))
    (snd enc encRawGate)

private theorem rawGatePolyPayoff_polyTime :
    ComputableInPolyTime (fun p : RawGate × ℕ × ℕ × ℕ × ℕ =>
      rawGatePolyPayoff p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair encRawGate (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))
      encUnary := by
  unfold rawGatePolyPayoff
  fun_prop

private theorem rawTableA_polyTime :
    ComputableInPolyTime (fun x : ℕ × List RawGate => rawTableA x.1 x.2)
      encRawInstance encIntTable := by
  unfold rawTableA
  refine ComputableInPolyTime.ite' (unary_eq_const 0 (fst _ _)) (const [[0]]) ?_
  have hdim : ComputableInPolyTime (fun x : ℕ × List RawGate => 2 * x.1)
      encRawInstance encUnary := by
    simpa only [two_mul] using unary_add' (fst _ _) (fst _ _)
  refine computableInPolyTime_tabulateTable hdim hdim ?_
  set encT := encPair (encPair encRawInstance encUnary) encUnary
  have hn : ComputableInPolyTime (fun p : TableIndex (ℕ × List RawGate) => p.ctx.1)
      encT encUnary := by fun_prop
  have hgs : ComputableInPolyTime (fun p : TableIndex (ℕ × List RawGate) => p.ctx.2)
      encT (encList encRawGate) := by fun_prop
  have hr : ComputableInPolyTime (fun p : TableIndex (ℕ × List RawGate) => p.row)
      encT encUnary := by fun_prop
  have hc : ComputableInPolyTime (fun p : TableIndex (ℕ × List RawGate) => p.col)
      encT encUnary := by fun_prop
  have hr2 : ComputableInPolyTime (fun p : TableIndex (ℕ × List RawGate) => p.row / 2)
      encT encUnary := unary_div' hr (const 2)
  have hc2 : ComputableInPolyTime (fun p : TableIndex (ℕ × List RawGate) => p.col / 2)
      encT encUnary := unary_div' hc (const 2)
  have hrm : ComputableInPolyTime (fun p : TableIndex (ℕ × List RawGate) => p.row % 2)
      encT encUnary := unary_mod' hr (const 2)
  have hcm : ComputableInPolyTime (fun p : TableIndex (ℕ × List RawGate) => p.col % 2)
      encT encUnary := unary_mod' hc (const 2)
  have hg : ComputableInPolyTime
      (fun p : TableIndex (ℕ × List RawGate) => rawFindGate p.ctx.2 (p.row / 2))
      encT encRawGate := rawFindGate_polyTime hgs hr2
  have hpay : ComputableInPolyTime
      (fun p : TableIndex (ℕ × List RawGate) =>
        rawGatePolyPayoff (rawFindGate p.ctx.2 (p.row / 2))
          (p.row / 2) (p.col / 2) (p.row % 2) (p.col % 2))
      encT encUnary :=
    rawGatePolyPayoff_polyTime.comp (hg.prod (hr2.prod (hc2.prod (hrm.prod hcm))))
  have hshift : ComputableInPolyTime
      (fun p : TableIndex (ℕ × List RawGate) =>
        if decide (p.row / 2 = p.col / 2) then 10 * p.ctx.1 else 0)
      encT encUnary :=
    ComputableInPolyTime.ite' (unary_beq hr2 hc2) (unary_mul' (const 10) hn) (const 0)
  exact intBin_natCast_unary.comp (unary_add' hpay hshift)

private theorem rawTableB_polyTime :
    ComputableInPolyTime (fun x : ℕ × List RawGate => rawTableB x.1)
      encRawInstance encIntTable := by
  unfold rawTableB
  refine ComputableInPolyTime.ite' (unary_eq_const 0 (fst _ _)) (const [[0]]) ?_
  have hdim : ComputableInPolyTime (fun x : ℕ × List RawGate => 2 * x.1)
      encRawInstance encUnary := by
    simpa only [two_mul] using unary_add' (fst _ _) (fst _ _)
  refine computableInPolyTime_tabulateTable hdim hdim ?_
  set encT := encPair (encPair encRawInstance encUnary) encUnary
  have hn : ComputableInPolyTime (fun p : TableIndex (ℕ × List RawGate) => p.ctx.1)
      encT encUnary := by fun_prop
  have hr : ComputableInPolyTime (fun p : TableIndex (ℕ × List RawGate) => p.row)
      encT encUnary := by fun_prop
  have hc : ComputableInPolyTime (fun p : TableIndex (ℕ × List RawGate) => p.col)
      encT encUnary := by fun_prop
  have hr2 : ComputableInPolyTime (fun p : TableIndex (ℕ × List RawGate) => p.row / 2)
      encT encUnary := unary_div' hr (const 2)
  have hc2 : ComputableInPolyTime (fun p : TableIndex (ℕ × List RawGate) => p.col / 2)
      encT encUnary := unary_div' hc (const 2)
  have hrm : ComputableInPolyTime (fun p : TableIndex (ℕ × List RawGate) => p.row % 2)
      encT encUnary := unary_mod' hr (const 2)
  have hcm : ComputableInPolyTime (fun p : TableIndex (ℕ × List RawGate) => p.col % 2)
      encT encUnary := unary_mod' hc (const 2)
  have hdiag : ComputableInPolyTime
      (fun p : TableIndex (ℕ × List RawGate) =>
        if decide (p.row / 2 = p.col / 2) && decide (p.row % 2 = p.col % 2) then 1 else 0)
      encT encUnary := by fun_prop
  have hoff : ComputableInPolyTime
      (fun p : TableIndex (ℕ × List RawGate) =>
        if decide (p.row / 2 ≠ p.col / 2) then 10 * p.ctx.1 else 0)
      encT encUnary :=
    ComputableInPolyTime.ite' (by fun_prop) (unary_mul' (const 10) hn) (const 0)
  exact intBin_natCast_unary.comp (unary_add' hdiag hoff)

theorem rawToBimatrix_polyTime :
    ComputableInPolyTime rawToBimatrix encRawInstance BimatrixNash.encRawBimatrix := by
  unfold rawToBimatrix
  have hcastRow : ComputableInPolyTime (fun row : List ℤ => row.map fun z : ℤ => (z : ℚ))
      (encList encIntBin) (encList encRat) :=
    ComputableInPolyTime.map rat_intCast
  have hcastMat : ComputableInPolyTime
      (fun tbl : List (List ℤ) => tbl.map (List.map fun z : ℤ => (z : ℚ)))
      encIntTable (encList (encList encRat)) :=
    ComputableInPolyTime.map hcastRow
  exact (hcastMat.comp rawTableA_polyTime).prod (hcastMat.comp rawTableB_polyTime)

theorem rawBack_polyTime :
    ComputableInPolyTime rawBack (encPair encRawInstance encBits) encBits := by
  unfold rawBack
  have hdec : ComputableInPolyTime
      (fun p : (ℕ × List RawGate) × List Bool =>
        BimatrixNash.partialDecodeCandidate.decode p.2)
      (encPair encRawInstance encBits) (encOption BimatrixNash.encRawCandidate) :=
    BimatrixNash.partialDecodeCandidate.computable.comp (snd _ _)
  have hbits : ComputableInPolyTime (fun p : ℚ × ℚ => rawValueBits p.1 p.2)
      (encPair encRat encRat) (encList encBool) := by
    unfold rawValueBits
    refine ComputableInPolyTime.ite' (rat_isZero.comp (fst _ _)) (const [false, true]) ?_
    exact ComputableInPolyTime.ite' (rat_isZero.comp (snd _ _))
      (const [false, false]) (const [true, false])
  have hbody : ComputableInPolyTime
      (fun p : ((ℕ × List RawGate) × List Bool) × BimatrixNash.RawCandidate =>
        rawBackDecoded p.1.1.1 p.2.1)
      (encPair (encPair encRawInstance encBits) BimatrixNash.encRawCandidate) encBits := by
    unfold rawBackDecoded
    set encP := encPair (encPair encRawInstance encBits) BimatrixNash.encRawCandidate
    have hn : ComputableInPolyTime
        (fun p : ((ℕ × List RawGate) × List Bool) × BimatrixNash.RawCandidate => p.1.1.1)
        encP encUnary := by fun_prop
    have hxs : ComputableInPolyTime
        (fun p : ((ℕ × List RawGate) × List Bool) × BimatrixNash.RawCandidate => p.2.1)
        encP (encList encRat) := by fun_prop
    have hrange : ComputableInPolyTime
        (fun p : ((ℕ × List RawGate) × List Bool) × BimatrixNash.RawCandidate =>
          List.range p.1.1.1)
        encP (encList encUnary) := by fun_prop
    have hstep : ComputableInPolyTime
        (fun q : (((ℕ × List RawGate) × List Bool) × BimatrixNash.RawCandidate) × ℕ =>
          rawValueBits (q.1.2.1.getD (2 * q.2) 0) (q.1.2.1.getD (2 * q.2 + 1) 0))
        (encPair encP encUnary) (encList encBool) := by
      have hxs' := hxs.comp (fst encP encUnary)
      have hi := snd encP encUnary
      have hi0 : ComputableInPolyTime
          (fun q : (((ℕ × List RawGate) × List Bool) × BimatrixNash.RawCandidate) × ℕ =>
            2 * q.2)
          (encPair encP encUnary) encUnary := by
        simpa only [two_mul] using unary_add' hi hi
      have hi1 : ComputableInPolyTime
          (fun q : (((ℕ × List RawGate) × List Bool) × BimatrixNash.RawCandidate) × ℕ =>
            2 * q.2 + 1)
          (encPair encP encUnary) encUnary := unary_add' hi0 (const 1)
      have hx0 : ComputableInPolyTime
          (fun q : (((ℕ × List RawGate) × List Bool) × BimatrixNash.RawCandidate) × ℕ =>
            q.1.2.1.getD (2 * q.2) 0)
          (encPair encP encUnary) encRat :=
        (listGetD (encA := encRat) 0).comp (hxs'.prod hi0)
      have hx1 : ComputableInPolyTime
          (fun q : (((ℕ × List RawGate) × List Bool) × BimatrixNash.RawCandidate) × ℕ =>
            q.1.2.1.getD (2 * q.2 + 1) 0)
          (encPair encP encUnary) encRat :=
        (listGetD (encA := encRat) 0).comp (hxs'.prod hi1)
      exact hbits.comp (hx0.prod hx1)
    have hflat : ComputableInPolyTime
        (fun p : ((ℕ × List RawGate) × List Bool) × BimatrixNash.RawCandidate =>
          (List.range p.1.1.1).flatMap fun i =>
            rawValueBits (p.2.1.getD (2 * i) 0) (p.2.1.getD (2 * i + 1) 0))
        encP (encList encBool) :=
      flatMapWithInput hrange hstep
    exact (bits_encList_polyTime encBool).2.comp hflat
  refine ComputableInPolyTime.ite' (unary_eq_const 0 ((fst _ _).fst')) (const []) ?_
  exact hdec.optionElimWithInput (const []) hbody

end PolyTime

/-! ### Exported polynomial-time reduction and PPAD-hardness -/

/-- Polynomial-time reduction from `PureCircuit.encoded norPurify` to
`BimatrixNash.encoded`. -/
noncomputable def toBimatrix :
    PolyTimeReduction (encoded norPurify) BimatrixNash.encoded where
  f x := toBimatrixInstance ⟨x.1, x.2.toInstance⟩
  g x s := backPureCircuit ⟨x.1, x.2.toInstance⟩ s
  correct x s hs := isSolution_backPureCircuit ⟨x.1, x.2.toInstance⟩ s hs.1
  f_polyTime := by
    refine computableInPolyTime_of_enc_eq rawInstance rawToBimatrix_polyTime
      (fun _ => rfl) fun x => ?_
    change BimatrixNash.encRawBimatrix (BimatrixNash.rawInstance _) =
      BimatrixNash.encRawBimatrix (rawToBimatrix (rawInstance x))
    exact congrArg BimatrixNash.encRawBimatrix (rawToBimatrix_eq x).symm
  g_polyTime := by
    refine ⟨fun p => rawBack (rawInstance p.1, p.2), ?_, fun x s => rawBack_eq x s⟩
    exact rawBack_polyTime.comp
      ((of_eq (f := rawInstance) (encIn := (encoded norPurify).encInstance)
        (encOut := encRawInstance) fun _ => rfl).comp (fst _ _) |>.prod (snd _ _))

/-- `PureCircuit.encoded norPurify` reduces in polynomial time to `BimatrixNash.encoded`. -/
theorem reducesTo_bimatrixNash : ReducesTo (encoded norPurify) BimatrixNash.encoded :=
  ⟨toBimatrix⟩

end TfnpLean.PureCircuit

namespace TfnpLean.BimatrixNash

/-- `BimatrixNash.encoded` is PPAD-hard [Pap94, Theorem 8; DGP09; DFHM24, Section 4]. -/
theorem hard_PPAD : Hard PPAD BimatrixNash.encoded :=
  PureCircuit.hard_PPAD.of_reducesTo PureCircuit.reducesTo_bimatrixNash

end TfnpLean.BimatrixNash
