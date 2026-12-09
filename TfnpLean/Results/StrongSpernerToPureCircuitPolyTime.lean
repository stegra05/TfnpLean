/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.StrongSpernerEncoded
public import TfnpLean.PureCircuitEncoded
public import TfnpLean.Results.StrongSpernerToPureCircuit
public import TfnpLean.Results.PureCircuitRichToNor
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# StrongSperner (unary `M`) to Pure-Circuit: polynomial time

The polynomial-time layer on top of `TfnpLean.Results.StrongSpernerToPureCircuit` and
`TfnpLean.Results.PureCircuitRichToNor`: the fourth and final step (arrow d) of the
PPAD-hardness chain from End-of-Line to Pure-Circuit [DFHM24, Section 3.2, pp. 11 to 15].

Unlike arrows a, b and c, whose target is a Boolean circuit obtained via uniform circuit
compilation, the target here is a Pure-Circuit gate list, so both the forward map and the
back-map are directly computable functions on the encoded data.

## Main definitions

* `StrongSperner.ToPureCircuit.rawBuild`: the forward map on raw `(N, M, CircuitCode)` tuples,
  emitting the total node count and the `RawGate` list over `PureCircuit.richGates`.
* `StrongSperner.ToPureCircuit.backRaw`: the back-map on raw `((N, M, CircuitCode), bits)`
  pairs, reading the good copies directly from `PureCircuit.bitsOf` and thinning to `N`
  points.
* `StrongSperner.toPureCircuitRich`: polynomial-time reduction from
  `StrongSperner.encodedUnary` to `PureCircuit.encoded richGates`.
* `StrongSperner.toPureCircuit`: polynomial-time reduction from
  `StrongSperner.encodedUnary` to `PureCircuit.encoded norPurify`, obtained by composing
  `toPureCircuitRich` with `PureCircuit.richToNorPurifyPolyTime`.

## Main statements

* `StrongSperner.ToPureCircuit.rawBuild_eq`: `rawBuild` computes `PureCircuit.rawInstance` of
  `buildInstance`.
* `StrongSperner.ToPureCircuit.polyTime_rawBuild`: `rawBuild` is polynomial-time computable.
* `StrongSperner.ToPureCircuit.backRaw_eq`: `backRaw` computes `StrongSperner.coords` of
  `backPureCircuit`.
* `StrongSperner.ToPureCircuit.polyTime_backRaw`: `backRaw` is polynomial-time computable.
* `StrongSperner.unary_reducesTo_pureCircuit`: `StrongSperner.encodedUnary` reduces in
  polynomial time to `PureCircuit.encoded norPurify`.

## References

* [A. Deligkas, J. Fearnley, A. Hollender, T. Melissourgos, *Pure-Circuit: Tight
  Inapproximability for PPAD*, J. ACM 71(5), 2024, Section 3.2, pp. 11 to 15][DFHM24]
-/

@[expose] public section

namespace TfnpLean.StrongSperner.ToPureCircuit

open Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity (CircuitCode)
open TfnpLean.PureCircuit
open Turing.MultiTapeTM ComputableInPolyTime

/-- Source input encoding for `StrongSperner.encodedUnary`: `N` in unary, `M` in unary, and
the circuit code. -/
abbrev encSrc : (ℕ × ℕ × CircuitCode) ↪ List Bool :=
  encPair encUnary (encPair encUnary Boolean.encCode)

/-! ### Raw forward map (`RawGate` lists for Stages 0 to 4) -/

/-- Raw Stage 4 gates: copy selected sorted wires back to `orig(i, j)`. -/
def rawStage4Gates (N M G : ℕ) : List RawGate :=
  (List.range N).flatMap fun i =>
    (List.range (unaryBits M)).map fun j =>
      (2, sortWireIdx N M G i (numCopies N M) (selIdx N M j), origIdx M i j, 0)

/-- Raw Stage 0 gates: unconditional constant `0` and `1` gadget rooted at `orig(0, 0)`. -/
def rawStage0Gates (N M : ℕ) : List RawGate :=
  [ (1, origIdx M 0 0, constIdx N M 0, constIdx N M 1),
    (3, constIdx N M 0, constIdx N M 2, 0),
    (3, constIdx N M 1, constIdx N M 3, 0),
    (5, constIdx N M 0, constIdx N M 2, constIdx N M 4),
    (5, constIdx N M 1, constIdx N M 3, constIdx N M 5),
    (5, constIdx N M 4, constIdx N M 5, constIdx N M 6),
    (3, constIdx N M 6, constIdx N M 7, 0) ]

/-- Raw Stage 1 gates: `PURIFY` comb producing `K` purified copies of each `orig(i, j)`. -/
def rawStage1Gates (N M : ℕ) : List RawGate :=
  (List.range N).flatMap fun i =>
    (List.range (unaryBits M)).flatMap fun j =>
      (List.range (numCopies N M - 1)).map fun t =>
        let inp := if t == 0 then origIdx M i j else midIdx N M i j (t - 1)
        let out1 := leafIdx N M i j t
        let out2 := if t < numCopies N M - 2 then midIdx N M i j t
          else leafIdx N M i j (numCopies N M - 1)
        (1, inp, out1, out2)

/-- Raw Stage 2a gates: unary-to-binary half-adder chains for all copies and coordinates. -/
def rawStage2aGates (N M : ℕ) : List RawGate :=
  (List.range (numCopies N M)).flatMap fun k =>
    (List.range N).flatMap fun i =>
      (List.range (unaryBits M)).flatMap fun j =>
        (List.range (width M)).flatMap fun r =>
          let a := adderInAIdx N M k i j r
          let c := adderInCIdx N M k i j r
          let cNext := adderIdx N M k i j r 0
          let orAC := adderIdx N M k i j r 1
          let notC := adderIdx N M k i j r 2
          let sumB := adderIdx N M k i j r 3
          [ (5, a, c, cNext),
            (4, a, c, orAC),
            (3, cNext, notC, 0),
            (5, orAC, notC, sumB) ]

/-- Raw Stage 2b gates: translate every gate of `C.program` in each copy `k`. Binary wire
numbers are capped at `N * width M + G` into unary via `min`. -/
def rawStage2bGates (N M : ℕ) (cGates : List (Boolean.Op × List ℕ)) : List RawGate :=
  let G := cGates.length
  let bound := N * width M + G
  (List.range (numCopies N M)).flatMap fun k =>
    cGates.zipIdx.map fun entry =>
      let opCode := entry.1.1.toNat
      let ws := entry.1.2
      let g := entry.2
      let out := cgateIdx N M G k g
      let w0 := wireNodeIdx N M G k (min bound (ws.getD 0 0))
      let w1 := wireNodeIdx N M G k (min bound (ws.getD 1 0))
      if opCode == 0 then (2, const0Idx N M, out, 0)
      else if opCode == 1 then (2, const1Idx N M, out, 0)
      else if opCode == 2 then (3, w0, out, 0)
      else if opCode == 3 then
        if w0 == w1 then (2, w0, out, 0) else (5, w0, w1, out)
      else
        if w0 == w1 then (2, w0, out, 0) else (4, w0, w1, out)

/-- Raw Stage 2c gates: copy designated outputs of `C` into `cout(k, i)`. -/
def rawStage2cGates (N M G : ℕ) (cOuts : List ℕ) : List RawGate :=
  let bound := N * width M + G
  (List.range (numCopies N M)).flatMap fun k =>
    cOuts.zipIdx.map fun entry =>
      (2, wireNodeIdx N M G k (min bound entry.1), coutIdx N M G k entry.2, 0)

/-- Raw Stage 3 gates: `K`-pass bubble-sort network for every coordinate `i`. -/
def rawStage3Gates (N M G : ℕ) : List RawGate :=
  (List.range N).flatMap fun i =>
    (List.range (numCopies N M)).flatMap fun s =>
      (List.range (numCopies N M - 1)).flatMap fun p =>
        let cur := sortCurIdx N M G i s p
        let nxt := sortWireIdx N M G i s (p + 1)
        [ (5, cur, nxt, sortIdx N M G i s p 0),
          (4, cur, nxt, sortIdx N M G i s p 1) ]

/-- Complete raw forward map on `(N, M, C.code)`. -/
def rawBuild (q : ℕ × ℕ × CircuitCode) : ℕ × List RawGate :=
  let N := q.1
  let M := q.2.1
  let cGates := q.2.2.1
  let cOuts := q.2.2.2
  let G := cGates.length
  (totalNodes N M G,
    rawStage4Gates N M G ++ rawStage0Gates N M ++ rawStage1Gates N M ++
      rawStage2aGates N M ++ rawStage2bGates N M cGates ++
      rawStage2cGates N M G cOuts ++ rawStage3Gates N M G)

/-! ### Correctness of `rawBuild` against `buildInstance` -/

private theorem map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  refine List.ext_getElem (by simp) fun i h1 h2 => by simp

private theorem map_finRange_eq_map_range {α : Type*} (n : ℕ) (f : ℕ → α) :
    (List.finRange n).map (fun i : Fin n => f i.val) = (List.range n).map f := by
  rw [← map_val_finRange n, List.map_map]
  rfl

private theorem flatMap_finRange_eq_flatMap_range {α : Type*} (n : ℕ) (f : ℕ → List α) :
    (List.finRange n).flatMap (fun i : Fin n => f i.val) = (List.range n).flatMap f := by
  rw [← map_val_finRange n, List.flatMap_map]

private theorem zipIdx_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) :
    (List.ofFn f).zipIdx = (List.finRange n).map fun i => (f i, i.val) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => by simp

theorem map_toRaw_stage4Gates {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) (C : LabelCircuit N M) :
    (stage4Gates hN hM C).map Gate.toRaw = rawStage4Gates N M C.size := by
  unfold stage4Gates rawStage4Gates
  rw [List.map_flatMap, ← flatMap_finRange_eq_flatMap_range]
  congr 1; funext i
  rw [List.map_map, ← map_finRange_eq_map_range]
  rfl

theorem map_toRaw_stage0Gates {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) (C : LabelCircuit N M) :
    (stage0Gates hN hM C).map Gate.toRaw = rawStage0Gates N M := by
  simp [stage0Gates, rawStage0Gates, Gate.toRaw, origNode, constNode]

theorem map_toRaw_stage1Gates {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) (C : LabelCircuit N M) :
    (stage1Gates hN hM C).map Gate.toRaw = rawStage1Gates N M := by
  unfold stage1Gates rawStage1Gates
  rw [List.map_flatMap, ← flatMap_finRange_eq_flatMap_range]
  congr 1; funext i
  rw [List.map_flatMap, ← flatMap_finRange_eq_flatMap_range]
  congr 1; funext j
  rw [List.map_map, ← map_finRange_eq_map_range]
  congr 1; funext t
  unfold stage1Gate
  dsimp only
  by_cases h0 : t.val = 0 <;> by_cases hlt : t.val < numCopies N M - 2 <;>
    simp [h0, hlt, Gate.toRaw, origNode, midNode, leafNode] <;> split_ifs <;> rfl

theorem map_toRaw_stage2aGates {N M : ℕ} (C : LabelCircuit N M) :
    (stage2aGates C).map Gate.toRaw = rawStage2aGates N M := by
  unfold stage2aGates rawStage2aGates
  rw [List.map_flatMap, ← flatMap_finRange_eq_flatMap_range]
  congr 1; funext k
  rw [List.map_flatMap, ← flatMap_finRange_eq_flatMap_range]
  congr 1; funext i
  rw [List.map_flatMap, ← flatMap_finRange_eq_flatMap_range]
  congr 1; funext j
  rw [List.map_flatMap, ← flatMap_finRange_eq_flatMap_range]
  rfl

theorem map_toRaw_stage2bGates {N M : ℕ} (hM : 2 ≤ M) (C : LabelCircuit N M) :
    (stage2bGates hM C).map Gate.toRaw = rawStage2bGates N M C.program.code := by
  unfold stage2bGates rawStage2bGates
  rw [List.map_flatMap, ← flatMap_finRange_eq_flatMap_range]
  congr 1; funext k
  rw [C.program.length_code, C.program.code_eq_ofFn_lines, zipIdx_ofFn, List.map_map, List.map_map]
  congr 1; funext g
  dsimp only [Function.comp_apply]
  have hstep : ∀ (line : Line Boolean.signature (N * width M) C.size),
      (match hop : line.op with
        | .const false => Gate.copy (constNode C 6) (cgateNode C k g)
        | .const true  => Gate.copy (constNode C 7) (cgateNode C k g)
        | .not =>
          let w0 := wireNode hM C k (line.wires (hop ▸ (0 : Fin 1)))
          Gate.not w0 (cgateNode C k g)
        | .and =>
          let w0 := wireNode hM C k (line.wires (hop ▸ (0 : Fin 2)))
          let w1 := wireNode hM C k (line.wires (hop ▸ (1 : Fin 2)))
          if w0 = w1 then Gate.copy w0 (cgateNode C k g) else Gate.and w0 w1 (cgateNode C k g)
        | .or =>
          let w0 := wireNode hM C k (line.wires (hop ▸ (0 : Fin 2)))
          let w1 := wireNode hM C k (line.wires (hop ▸ (1 : Fin 2)))
          if w0 = w1 then Gate.copy w0 (cgateNode C k g)
          else Gate.or w0 w1 (cgateNode C k g)).toRaw =
      (let opCode := line.code.1.toNat
       let ws := line.code.2
       let out := cgateIdx N M C.size k.val g.val
       let w0 := wireNodeIdx N M C.size k.val (min (N * width M + C.size) (ws.getD 0 0))
       let w1 := wireNodeIdx N M C.size k.val (min (N * width M + C.size) (ws.getD 1 0))
       if opCode == 0 then (2, const0Idx N M, out, 0)
       else if opCode == 1 then (2, const1Idx N M, out, 0)
       else if opCode == 2 then (3, w0, out, 0)
       else if opCode == 3 then
         if w0 == w1 then (2, w0, out, 0) else (5, w0, w1, out)
       else
         if w0 == w1 then (2, w0, out, 0) else (4, w0, w1, out)) := by
    intro ⟨lop, lw⟩
    cases lop with
    | const b =>
      cases b <;> simp [Line.code, Boolean.Op.toNat, Gate.toRaw, constNode, cgateNode]
    | not =>
      have hmin0 : min (N * width M + C.size) (lw 0).toNat = (lw 0).toNat :=
        Nat.min_eq_right (lw 0).toNat_lt.le
      simp [Line.code, Boolean.Op.toNat, Gate.toRaw, wireNode, cgateNode, hmin0]
    | and =>
      have h0 : (List.ofFn fun a : Fin 2 => (lw a).toNat).getD 0 0 = (lw 0).toNat := by
        simp [List.getD_eq_getElem?_getD]
      have h1 : (List.ofFn fun a : Fin 2 => (lw a).toNat).getD 1 0 = (lw 1).toNat := by
        simp [List.getD_eq_getElem?_getD]
      have hmin0 : min (N * width M + C.size) (lw 0).toNat = (lw 0).toNat :=
        Nat.min_eq_right (lw 0).toNat_lt.le
      have hmin1 : min (N * width M + C.size) (lw 1).toNat = (lw 1).toNat :=
        Nat.min_eq_right (lw 1).toNat_lt.le
      dsimp only
      simp only [Line.code, Boolean.Op.toNat, h0, h1, hmin0, hmin1, beq_iff_eq,
        show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
        ↓reduceIte]
      by_cases heq : wireNode hM C k (lw 0) = wireNode hM C k (lw 1)
      · have hval : wireNodeIdx N M C.size k.val (lw 0).toNat =
            wireNodeIdx N M C.size k.val (lw 1).toNat := congrArg Fin.val heq
        simp [hval, Gate.toRaw, wireNode, cgateNode]
      · have hval : wireNodeIdx N M C.size k.val (lw 0).toNat ≠
            wireNodeIdx N M C.size k.val (lw 1).toNat := fun h => heq (Fin.ext h)
        simp [hval, Gate.toRaw, wireNode, cgateNode]
    | or =>
      have h0 : (List.ofFn fun a : Fin 2 => (lw a).toNat).getD 0 0 = (lw 0).toNat := by
        simp [List.getD_eq_getElem?_getD]
      have h1 : (List.ofFn fun a : Fin 2 => (lw a).toNat).getD 1 0 = (lw 1).toNat := by
        simp [List.getD_eq_getElem?_getD]
      have hmin0 : min (N * width M + C.size) (lw 0).toNat = (lw 0).toNat :=
        Nat.min_eq_right (lw 0).toNat_lt.le
      have hmin1 : min (N * width M + C.size) (lw 1).toNat = (lw 1).toNat :=
        Nat.min_eq_right (lw 1).toNat_lt.le
      dsimp only
      simp only [Line.code, Boolean.Op.toNat, h0, h1, hmin0, hmin1, beq_iff_eq,
        show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
        show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]
      by_cases heq : wireNode hM C k (lw 0) = wireNode hM C k (lw 1)
      · have hval : wireNodeIdx N M C.size k.val (lw 0).toNat =
            wireNodeIdx N M C.size k.val (lw 1).toNat := congrArg Fin.val heq
        simp [hval, Gate.toRaw, wireNode, cgateNode]
      · have hval : wireNodeIdx N M C.size k.val (lw 0).toNat ≠
            wireNodeIdx N M C.size k.val (lw 1).toNat := fun h => heq (Fin.ext h)
        simp [hval, Gate.toRaw, wireNode, cgateNode]
  exact hstep (C.program.lines g)

theorem map_toRaw_stage2cGates {N M : ℕ} (hM : 2 ≤ M) (C : LabelCircuit N M) :
    (stage2cGates hM C).map Gate.toRaw = rawStage2cGates N M C.size C.code.2 := by
  unfold stage2cGates rawStage2cGates
  rw [List.map_flatMap, ← flatMap_finRange_eq_flatMap_range]
  congr 1; funext k
  have hc2 : C.code.2 = List.ofFn fun i : Fin N => (C.outputs i).toNat := rfl
  rw [hc2, zipIdx_ofFn, List.map_map, List.map_map]
  congr 1; funext i
  dsimp only [Function.comp_apply]
  have hmin : min (N * width M + C.size) (C.outputs i).toNat = (C.outputs i).toNat :=
    Nat.min_eq_right (C.outputs i).toNat_lt.le
  simp [stage2cGate, Gate.toRaw, wireNode, coutNode, hmin]

theorem map_toRaw_stage3Gates {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) (C : LabelCircuit N M) :
    (stage3Gates hN hM C).map Gate.toRaw = rawStage3Gates N M C.size := by
  unfold stage3Gates rawStage3Gates
  rw [List.map_flatMap, ← flatMap_finRange_eq_flatMap_range]
  congr 1; funext i
  rw [List.map_flatMap, ← flatMap_finRange_eq_flatMap_range]
  congr 1; funext s
  rw [List.map_flatMap, ← flatMap_finRange_eq_flatMap_range]
  rfl

/-- `rawBuild` computes `PureCircuit.rawInstance` of `buildInstance`. -/
theorem rawBuild_eq {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) (I : CircuitInstance N M) :
    rawInstance ⟨nNodes N M I.circuit, buildInstance hN hM I.circuit⟩ =
      rawBuild (toCode ⟨N, M, I⟩) := by
  have hlen : I.circuit.code.1.length = I.circuit.size := I.circuit.program.length_code
  simp only [rawInstance, rawBuild, buildInstance, buildGates, toCode, nNodes, hlen,
    List.map_append]
  rw [map_toRaw_stage4Gates, map_toRaw_stage0Gates, map_toRaw_stage1Gates,
    map_toRaw_stage2aGates, map_toRaw_stage2bGates, map_toRaw_stage2cGates,
    map_toRaw_stage3Gates]
  rfl

/-! ### Polynomial time for `rawBuild` -/

section PolyTimeHelpers

variable {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}

@[local fun_prop]
private theorem polyTime_allWithInput {test : α → β → Bool} {list : α → List β}
    (hlist : ComputableInPolyTime list encA (encList encB))
    (htest : ComputableInPolyTime (fun p : α × β => test p.1 p.2) (encPair encA encB) encBool) :
    ComputableInPolyTime (fun x => (list x).all (test x)) encA encBool :=
  allWith htest id' hlist

@[local fun_prop]
private theorem polyTime_opToNat :
    ComputableInPolyTime Boolean.Op.toNat Boolean.encOp encUnary :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[local fun_prop]
private theorem polyTime_width {f : α → ℕ}
    (hf : ComputableInPolyTime f encA encUnary) :
    ComputableInPolyTime (fun a => width (f a)) encA encUnary :=
  (unary_clog_const 2).comp hf

@[local fun_prop]
private theorem polyTime_unaryBits {f : α → ℕ}
    (hf : ComputableInPolyTime f encA encUnary) :
    ComputableInPolyTime (fun a => unaryBits (f a)) encA encUnary := by
  unfold unaryBits; fun_prop

@[local fun_prop]
private theorem polyTime_stride {f g : α → ℕ}
    (hf : ComputableInPolyTime f encA encUnary) (hg : ComputableInPolyTime g encA encUnary) :
    ComputableInPolyTime (fun a => stride (f a) (g a)) encA encUnary := by
  unfold stride; fun_prop

@[local fun_prop]
private theorem polyTime_numCopies {f g : α → ℕ}
    (hf : ComputableInPolyTime f encA encUnary) (hg : ComputableInPolyTime g encA encUnary) :
    ComputableInPolyTime (fun a => numCopies (f a) (g a)) encA encUnary := by
  unfold numCopies; fun_prop

@[local fun_prop]
private theorem polyTime_selIdx {f g h : α → ℕ}
    (hf : ComputableInPolyTime f encA encUnary) (hg : ComputableInPolyTime g encA encUnary)
    (hh : ComputableInPolyTime h encA encUnary) :
    ComputableInPolyTime (fun a => selIdx (f a) (g a) (h a)) encA encUnary := by
  unfold selIdx; fun_prop

@[local fun_prop]
private theorem polyTime_off1 {f g : α → ℕ}
    (hf : ComputableInPolyTime f encA encUnary) (hg : ComputableInPolyTime g encA encUnary) :
    ComputableInPolyTime (fun a => off1 (f a) (g a)) encA encUnary := by
  unfold off1 sz0; fun_prop

@[local fun_prop]
private theorem polyTime_off2 {f g : α → ℕ}
    (hf : ComputableInPolyTime f encA encUnary) (hg : ComputableInPolyTime g encA encUnary) :
    ComputableInPolyTime (fun a => off2 (f a) (g a)) encA encUnary := by
  unfold off2 sz1; fun_prop

@[local fun_prop]
private theorem polyTime_off3 {f g : α → ℕ}
    (hf : ComputableInPolyTime f encA encUnary) (hg : ComputableInPolyTime g encA encUnary) :
    ComputableInPolyTime (fun a => off3 (f a) (g a)) encA encUnary := by
  unfold off3 sz2; fun_prop

@[local fun_prop]
private theorem polyTime_off4 {f g : α → ℕ}
    (hf : ComputableInPolyTime f encA encUnary) (hg : ComputableInPolyTime g encA encUnary) :
    ComputableInPolyTime (fun a => off4 (f a) (g a)) encA encUnary := by
  unfold off4 sz3; fun_prop

@[local fun_prop]
private theorem polyTime_off5 {f g : α → ℕ}
    (hf : ComputableInPolyTime f encA encUnary) (hg : ComputableInPolyTime g encA encUnary) :
    ComputableInPolyTime (fun a => off5 (f a) (g a)) encA encUnary := by
  unfold off5 sz4; fun_prop

@[local fun_prop]
private theorem polyTime_off6 {f g h : α → ℕ}
    (hf : ComputableInPolyTime f encA encUnary) (hg : ComputableInPolyTime g encA encUnary)
    (hh : ComputableInPolyTime h encA encUnary) :
    ComputableInPolyTime (fun a => off6 (f a) (g a) (h a)) encA encUnary := by
  unfold off6 sz5; fun_prop

@[local fun_prop]
private theorem polyTime_off7 {f g h : α → ℕ}
    (hf : ComputableInPolyTime f encA encUnary) (hg : ComputableInPolyTime g encA encUnary)
    (hh : ComputableInPolyTime h encA encUnary) :
    ComputableInPolyTime (fun a => off7 (f a) (g a) (h a)) encA encUnary := by
  unfold off7 sz6; fun_prop

@[local fun_prop]
private theorem polyTime_totalNodes {f g h : α → ℕ}
    (hf : ComputableInPolyTime f encA encUnary) (hg : ComputableInPolyTime g encA encUnary)
    (hh : ComputableInPolyTime h encA encUnary) :
    ComputableInPolyTime (fun a => totalNodes (f a) (g a) (h a)) encA encUnary := by
  unfold totalNodes sz7; fun_prop

@[local fun_prop]
private theorem polyTime_origIdx {f g h : α → ℕ}
    (hf : ComputableInPolyTime f encA encUnary) (hg : ComputableInPolyTime g encA encUnary)
    (hh : ComputableInPolyTime h encA encUnary) :
    ComputableInPolyTime (fun a => origIdx (f a) (g a) (h a)) encA encUnary := by
  unfold origIdx; fun_prop

@[local fun_prop]
private theorem polyTime_constIdx {f g h : α → ℕ}
    (hf : ComputableInPolyTime f encA encUnary) (hg : ComputableInPolyTime g encA encUnary)
    (hh : ComputableInPolyTime h encA encUnary) :
    ComputableInPolyTime (fun a => constIdx (f a) (g a) (h a)) encA encUnary := by
  unfold constIdx; fun_prop

@[local fun_prop]
private theorem polyTime_leafIdx {f1 f2 f3 f4 f5 : α → ℕ}
    (h1 : ComputableInPolyTime f1 encA encUnary) (h2 : ComputableInPolyTime f2 encA encUnary)
    (h3 : ComputableInPolyTime f3 encA encUnary) (h4 : ComputableInPolyTime f4 encA encUnary)
    (h5 : ComputableInPolyTime f5 encA encUnary) :
    ComputableInPolyTime (fun a => leafIdx (f1 a) (f2 a) (f3 a) (f4 a) (f5 a)) encA encUnary := by
  unfold leafIdx; fun_prop

@[local fun_prop]
private theorem polyTime_midIdx {f1 f2 f3 f4 f5 : α → ℕ}
    (h1 : ComputableInPolyTime f1 encA encUnary) (h2 : ComputableInPolyTime f2 encA encUnary)
    (h3 : ComputableInPolyTime f3 encA encUnary) (h4 : ComputableInPolyTime f4 encA encUnary)
    (h5 : ComputableInPolyTime f5 encA encUnary) :
    ComputableInPolyTime (fun a => midIdx (f1 a) (f2 a) (f3 a) (f4 a) (f5 a)) encA encUnary := by
  unfold midIdx; fun_prop

@[local fun_prop]
private theorem polyTime_adderIdx {f1 f2 f3 f4 f5 f6 f7 : α → ℕ}
    (h1 : ComputableInPolyTime f1 encA encUnary) (h2 : ComputableInPolyTime f2 encA encUnary)
    (h3 : ComputableInPolyTime f3 encA encUnary) (h4 : ComputableInPolyTime f4 encA encUnary)
    (h5 : ComputableInPolyTime f5 encA encUnary) (h6 : ComputableInPolyTime f6 encA encUnary)
    (h7 : ComputableInPolyTime f7 encA encUnary) :
    ComputableInPolyTime
      (fun a => adderIdx (f1 a) (f2 a) (f3 a) (f4 a) (f5 a) (f6 a) (f7 a)) encA encUnary := by
  unfold adderIdx; fun_prop

@[local fun_prop]
private theorem polyTime_cgateIdx {f1 f2 f3 f4 f5 : α → ℕ}
    (h1 : ComputableInPolyTime f1 encA encUnary) (h2 : ComputableInPolyTime f2 encA encUnary)
    (h3 : ComputableInPolyTime f3 encA encUnary) (h4 : ComputableInPolyTime f4 encA encUnary)
    (h5 : ComputableInPolyTime f5 encA encUnary) :
    ComputableInPolyTime (fun a => cgateIdx (f1 a) (f2 a) (f3 a) (f4 a) (f5 a)) encA encUnary := by
  unfold cgateIdx; fun_prop

@[local fun_prop]
private theorem polyTime_coutIdx {f1 f2 f3 f4 f5 : α → ℕ}
    (h1 : ComputableInPolyTime f1 encA encUnary) (h2 : ComputableInPolyTime f2 encA encUnary)
    (h3 : ComputableInPolyTime f3 encA encUnary) (h4 : ComputableInPolyTime f4 encA encUnary)
    (h5 : ComputableInPolyTime f5 encA encUnary) :
    ComputableInPolyTime (fun a => coutIdx (f1 a) (f2 a) (f3 a) (f4 a) (f5 a)) encA encUnary := by
  unfold coutIdx; fun_prop

@[local fun_prop]
private theorem polyTime_sortIdx {f1 f2 f3 f4 f5 f6 f7 : α → ℕ}
    (h1 : ComputableInPolyTime f1 encA encUnary) (h2 : ComputableInPolyTime f2 encA encUnary)
    (h3 : ComputableInPolyTime f3 encA encUnary) (h4 : ComputableInPolyTime f4 encA encUnary)
    (h5 : ComputableInPolyTime f5 encA encUnary) (h6 : ComputableInPolyTime f6 encA encUnary)
    (h7 : ComputableInPolyTime f7 encA encUnary) :
    ComputableInPolyTime
      (fun a => sortIdx (f1 a) (f2 a) (f3 a) (f4 a) (f5 a) (f6 a) (f7 a)) encA encUnary := by
  unfold sortIdx; fun_prop

@[local fun_prop]
private theorem polyTime_adderInAIdx {f1 f2 f3 f4 f5 f6 : α → ℕ}
    (h1 : ComputableInPolyTime f1 encA encUnary) (h2 : ComputableInPolyTime f2 encA encUnary)
    (h3 : ComputableInPolyTime f3 encA encUnary) (h4 : ComputableInPolyTime f4 encA encUnary)
    (h5 : ComputableInPolyTime f5 encA encUnary) (h6 : ComputableInPolyTime f6 encA encUnary) :
    ComputableInPolyTime
      (fun a => adderInAIdx (f1 a) (f2 a) (f3 a) (f4 a) (f5 a) (f6 a)) encA encUnary := by
  unfold adderInAIdx; fun_prop

@[local fun_prop]
private theorem polyTime_adderInCIdx {f1 f2 f3 f4 f5 f6 : α → ℕ}
    (h1 : ComputableInPolyTime f1 encA encUnary) (h2 : ComputableInPolyTime f2 encA encUnary)
    (h3 : ComputableInPolyTime f3 encA encUnary) (h4 : ComputableInPolyTime f4 encA encUnary)
    (h5 : ComputableInPolyTime f5 encA encUnary) (h6 : ComputableInPolyTime f6 encA encUnary) :
    ComputableInPolyTime
      (fun a => adderInCIdx (f1 a) (f2 a) (f3 a) (f4 a) (f5 a) (f6 a)) encA encUnary := by
  unfold adderInCIdx; fun_prop

@[local fun_prop]
private theorem polyTime_wireNodeIdx {f1 f2 f3 f4 f5 : α → ℕ}
    (h1 : ComputableInPolyTime f1 encA encUnary) (h2 : ComputableInPolyTime f2 encA encUnary)
    (h3 : ComputableInPolyTime f3 encA encUnary) (h4 : ComputableInPolyTime f4 encA encUnary)
    (h5 : ComputableInPolyTime f5 encA encUnary) :
    ComputableInPolyTime
      (fun a => wireNodeIdx (f1 a) (f2 a) (f3 a) (f4 a) (f5 a)) encA encUnary := by
  unfold wireNodeIdx; fun_prop

@[local fun_prop]
private theorem polyTime_sortWireIdx {f1 f2 f3 f4 f5 f6 : α → ℕ}
    (h1 : ComputableInPolyTime f1 encA encUnary) (h2 : ComputableInPolyTime f2 encA encUnary)
    (h3 : ComputableInPolyTime f3 encA encUnary) (h4 : ComputableInPolyTime f4 encA encUnary)
    (h5 : ComputableInPolyTime f5 encA encUnary) (h6 : ComputableInPolyTime f6 encA encUnary) :
    ComputableInPolyTime
      (fun a => sortWireIdx (f1 a) (f2 a) (f3 a) (f4 a) (f5 a) (f6 a)) encA encUnary := by
  unfold sortWireIdx; fun_prop

@[local fun_prop]
private theorem polyTime_sortCurIdx {f1 f2 f3 f4 f5 f6 : α → ℕ}
    (h1 : ComputableInPolyTime f1 encA encUnary) (h2 : ComputableInPolyTime f2 encA encUnary)
    (h3 : ComputableInPolyTime f3 encA encUnary) (h4 : ComputableInPolyTime f4 encA encUnary)
    (h5 : ComputableInPolyTime f5 encA encUnary) (h6 : ComputableInPolyTime f6 encA encUnary) :
    ComputableInPolyTime
      (fun a => sortCurIdx (f1 a) (f2 a) (f3 a) (f4 a) (f5 a) (f6 a)) encA encUnary := by
  unfold sortCurIdx; fun_prop

theorem polyTime_rawStage4 :
    ComputableInPolyTime (fun q : ℕ × ℕ × CircuitCode => rawStage4Gates q.1 q.2.1 q.2.2.1.length)
      encSrc (encList encRawGate) := by
  unfold rawStage4Gates; fun_prop

theorem polyTime_rawStage0 :
    ComputableInPolyTime (fun q : ℕ × ℕ × CircuitCode => rawStage0Gates q.1 q.2.1)
      encSrc (encList encRawGate) := by
  unfold rawStage0Gates; fun_prop

theorem polyTime_rawStage1 :
    ComputableInPolyTime (fun q : ℕ × ℕ × CircuitCode => rawStage1Gates q.1 q.2.1)
      encSrc (encList encRawGate) := by
  unfold rawStage1Gates; fun_prop

theorem polyTime_rawStage2a :
    ComputableInPolyTime (fun q : ℕ × ℕ × CircuitCode => rawStage2aGates q.1 q.2.1)
      encSrc (encList encRawGate) := by
  unfold rawStage2aGates; fun_prop

theorem polyTime_rawStage2b :
    ComputableInPolyTime (fun q : ℕ × ℕ × CircuitCode => rawStage2bGates q.1 q.2.1 q.2.2.1)
      encSrc (encList encRawGate) := by
  let encK := encPair encSrc encUnary
  let encEntry := encPair Boolean.encGate encUnary
  let encKE := encPair encK encEntry
  have hks : ComputableInPolyTime (fun q : ℕ × ℕ × CircuitCode => List.range (numCopies q.1 q.2.1))
      encSrc (encList encUnary) := by fun_prop
  have hzip : ComputableInPolyTime
      (fun p : (ℕ × ℕ × CircuitCode) × ℕ => p.1.2.2.1.zipIdx)
      encK (encList encEntry) := by fun_prop
  have hN : ComputableInPolyTime (fun p : ((ℕ × ℕ × CircuitCode) × ℕ) ×
      ((Boolean.Op × List ℕ) × ℕ) => p.1.1.1) encKE encUnary := by fun_prop
  have hM : ComputableInPolyTime (fun p : ((ℕ × ℕ × CircuitCode) × ℕ) ×
      ((Boolean.Op × List ℕ) × ℕ) => p.1.1.2.1) encKE encUnary := by fun_prop
  have hG : ComputableInPolyTime (fun p : ((ℕ × ℕ × CircuitCode) × ℕ) ×
      ((Boolean.Op × List ℕ) × ℕ) => p.1.1.2.2.1.length) encKE encUnary := by fun_prop
  have hk : ComputableInPolyTime (fun p : ((ℕ × ℕ × CircuitCode) × ℕ) ×
      ((Boolean.Op × List ℕ) × ℕ) => p.1.2) encKE encUnary := by fun_prop
  have hg : ComputableInPolyTime (fun p : ((ℕ × ℕ × CircuitCode) × ℕ) ×
      ((Boolean.Op × List ℕ) × ℕ) => p.2.2) encKE encUnary := by fun_prop
  have hop : ComputableInPolyTime (fun p : ((ℕ × ℕ × CircuitCode) × ℕ) ×
      ((Boolean.Op × List ℕ) × ℕ) => p.2.1.1.toNat) encKE encUnary := by fun_prop
  have hws : ComputableInPolyTime (fun p : ((ℕ × ℕ × CircuitCode) × ℕ) ×
      ((Boolean.Op × List ℕ) × ℕ) => p.2.1.2) encKE (encList encNat) := by fun_prop
  have hbound : ComputableInPolyTime (fun p : ((ℕ × ℕ × CircuitCode) × ℕ) ×
      ((Boolean.Op × List ℕ) × ℕ) => p.1.1.1 * width p.1.1.2.1 + p.1.1.2.2.1.length)
      encKE encUnary := by fun_prop
  have ha0 : ComputableInPolyTime (fun p : ((ℕ × ℕ × CircuitCode) × ℕ) ×
      ((Boolean.Op × List ℕ) × ℕ) =>
        min (p.1.1.1 * width p.1.1.2.1 + p.1.1.2.2.1.length) (p.2.1.2.getD 0 0))
      encKE encUnary :=
    binary_min_unary' hbound (listGetDWithInput hws (const 0) 0)
  have ha1 : ComputableInPolyTime (fun p : ((ℕ × ℕ × CircuitCode) × ℕ) ×
      ((Boolean.Op × List ℕ) × ℕ) =>
        min (p.1.1.1 * width p.1.1.2.1 + p.1.1.2.2.1.length) (p.2.1.2.getD 1 0))
      encKE encUnary :=
    binary_min_unary' hbound (listGetDWithInput hws (const 1) 0)
  have hw0 : ComputableInPolyTime (fun p : ((ℕ × ℕ × CircuitCode) × ℕ) ×
      ((Boolean.Op × List ℕ) × ℕ) =>
        wireNodeIdx p.1.1.1 p.1.1.2.1 p.1.1.2.2.1.length p.1.2
          (min (p.1.1.1 * width p.1.1.2.1 + p.1.1.2.2.1.length) (p.2.1.2.getD 0 0)))
      encKE encUnary :=
    polyTime_wireNodeIdx hN hM hG hk ha0
  have hw1 : ComputableInPolyTime (fun p : ((ℕ × ℕ × CircuitCode) × ℕ) ×
      ((Boolean.Op × List ℕ) × ℕ) =>
        wireNodeIdx p.1.1.1 p.1.1.2.1 p.1.1.2.2.1.length p.1.2
          (min (p.1.1.1 * width p.1.1.2.1 + p.1.1.2.2.1.length) (p.2.1.2.getD 1 0)))
      encKE encUnary :=
    polyTime_wireNodeIdx hN hM hG hk ha1
  have hout : ComputableInPolyTime (fun p : ((ℕ × ℕ × CircuitCode) × ℕ) ×
      ((Boolean.Op × List ℕ) × ℕ) =>
        cgateIdx p.1.1.1 p.1.1.2.1 p.1.1.2.2.1.length p.1.2 p.2.2)
      encKE encUnary :=
    polyTime_cgateIdx hN hM hG hk hg
  have hc0 : ComputableInPolyTime (fun p : ((ℕ × ℕ × CircuitCode) × ℕ) ×
      ((Boolean.Op × List ℕ) × ℕ) => const0Idx p.1.1.1 p.1.1.2.1) encKE encUnary :=
    polyTime_constIdx hN hM (const 6)
  have hc1 : ComputableInPolyTime (fun p : ((ℕ × ℕ × CircuitCode) × ℕ) ×
      ((Boolean.Op × List ℕ) × ℕ) => const1Idx p.1.1.1 p.1.1.2.1) encKE encUnary :=
    polyTime_constIdx hN hM (const 7)
  have hgate : ComputableInPolyTime (fun p : ((ℕ × ℕ × CircuitCode) × ℕ) ×
      ((Boolean.Op × List ℕ) × ℕ) =>
        let N := p.1.1.1
        let M := p.1.1.2.1
        let G := p.1.1.2.2.1.length
        let k := p.1.2
        let bound := N * width M + G
        let opCode := p.2.1.1.toNat
        let ws := p.2.1.2
        let g := p.2.2
        let out := cgateIdx N M G k g
        let w0 := wireNodeIdx N M G k (min bound (ws.getD 0 0))
        let w1 := wireNodeIdx N M G k (min bound (ws.getD 1 0))
        if opCode == 0 then (2, const0Idx N M, out, 0)
        else if opCode == 1 then (2, const1Idx N M, out, 0)
        else if opCode == 2 then (3, w0, out, 0)
        else if opCode == 3 then
          if w0 == w1 then (2, w0, out, 0) else (5, w0, w1, out)
        else
          if w0 == w1 then (2, w0, out, 0) else (4, w0, w1, out))
      encKE encRawGate := by
    have h0u : ComputableInPolyTime (fun _ : ((ℕ × ℕ × CircuitCode) × ℕ) ×
        ((Boolean.Op × List ℕ) × ℕ) => (0 : ℕ)) encKE encUnary := const 0
    have h1u : ComputableInPolyTime (fun _ : ((ℕ × ℕ × CircuitCode) × ℕ) ×
        ((Boolean.Op × List ℕ) × ℕ) => (1 : ℕ)) encKE encUnary := const 1
    have h2u : ComputableInPolyTime (fun _ : ((ℕ × ℕ × CircuitCode) × ℕ) ×
        ((Boolean.Op × List ℕ) × ℕ) => (2 : ℕ)) encKE encUnary := const 2
    have h3u : ComputableInPolyTime (fun _ : ((ℕ × ℕ × CircuitCode) × ℕ) ×
        ((Boolean.Op × List ℕ) × ℕ) => (3 : ℕ)) encKE encUnary := const 3
    have h4u : ComputableInPolyTime (fun _ : ((ℕ × ℕ × CircuitCode) × ℕ) ×
        ((Boolean.Op × List ℕ) × ℕ) => (4 : ℕ)) encKE encUnary := const 4
    have h5u : ComputableInPolyTime (fun _ : ((ℕ × ℕ × CircuitCode) × ℕ) ×
        ((Boolean.Op × List ℕ) × ℕ) => (5 : ℕ)) encKE encUnary := const 5
    have hcopy0 := h2u.prod (hc0.prod (hout.prod h0u))
    have hcopy1 := h2u.prod (hc1.prod (hout.prod h0u))
    have hnot := h3u.prod (hw0.prod (hout.prod h0u))
    have hcopyw := h2u.prod (hw0.prod (hout.prod h0u))
    have hand := h5u.prod (hw0.prod (hw1.prod hout))
    have hor := h4u.prod (hw0.prod (hw1.prod hout))
    have heq := beq hw0 hw1
    have hbr3 := heq.ite hcopyw hand
    have hbr4 := heq.ite hcopyw hor
    exact (beq hop h0u).ite hcopy0
      ((beq hop h1u).ite hcopy1
        ((beq hop h2u).ite hnot
          ((beq hop h3u).ite hbr3 hbr4)))
  exact flatMapWithInput hks (mapWithInput hzip hgate)

theorem polyTime_rawStage2c :
    ComputableInPolyTime
      (fun q : ℕ × ℕ × CircuitCode => rawStage2cGates q.1 q.2.1 q.2.2.1.length q.2.2.2)
      encSrc (encList encRawGate) := by
  let encK := encPair encSrc encUnary
  let encEntry := encPair encNat encUnary
  let encKE := encPair encK encEntry
  have hks : ComputableInPolyTime (fun q : ℕ × ℕ × CircuitCode => List.range (numCopies q.1 q.2.1))
      encSrc (encList encUnary) := by fun_prop
  have hzip : ComputableInPolyTime
      (fun p : (ℕ × ℕ × CircuitCode) × ℕ => p.1.2.2.2.zipIdx)
      encK (encList encEntry) := by fun_prop
  have hN : ComputableInPolyTime (fun p : ((ℕ × ℕ × CircuitCode) × ℕ) × (ℕ × ℕ) => p.1.1.1)
      encKE encUnary := by fun_prop
  have hM : ComputableInPolyTime (fun p : ((ℕ × ℕ × CircuitCode) × ℕ) × (ℕ × ℕ) => p.1.1.2.1)
      encKE encUnary := by fun_prop
  have hG : ComputableInPolyTime
      (fun p : ((ℕ × ℕ × CircuitCode) × ℕ) × (ℕ × ℕ) => p.1.1.2.2.1.length)
      encKE encUnary := by fun_prop
  have hk : ComputableInPolyTime (fun p : ((ℕ × ℕ × CircuitCode) × ℕ) × (ℕ × ℕ) => p.1.2)
      encKE encUnary := by fun_prop
  have hi : ComputableInPolyTime (fun p : ((ℕ × ℕ × CircuitCode) × ℕ) × (ℕ × ℕ) => p.2.2)
      encKE encUnary := by fun_prop
  have hbound : ComputableInPolyTime (fun p : ((ℕ × ℕ × CircuitCode) × ℕ) × (ℕ × ℕ) =>
      p.1.1.1 * width p.1.1.2.1 + p.1.1.2.2.1.length) encKE encUnary := by fun_prop
  have ha : ComputableInPolyTime (fun p : ((ℕ × ℕ × CircuitCode) × ℕ) × (ℕ × ℕ) =>
      min (p.1.1.1 * width p.1.1.2.1 + p.1.1.2.2.1.length) p.2.1) encKE encUnary :=
    binary_min_unary' hbound ((fst encNat encUnary).comp (snd encK encEntry))
  have hw := polyTime_wireNodeIdx hN hM hG hk ha
  have hout := polyTime_coutIdx hN hM hG hk hi
  have hgate : ComputableInPolyTime (fun p : ((ℕ × ℕ × CircuitCode) × ℕ) × (ℕ × ℕ) =>
      (2, wireNodeIdx p.1.1.1 p.1.1.2.1 p.1.1.2.2.1.length p.1.2
            (min (p.1.1.1 * width p.1.1.2.1 + p.1.1.2.2.1.length) p.2.1),
          coutIdx p.1.1.1 p.1.1.2.1 p.1.1.2.2.1.length p.1.2 p.2.2, 0))
      encKE encRawGate :=
    (const 2).prod (hw.prod (hout.prod (const 0)))
  exact flatMapWithInput hks (mapWithInput hzip hgate)

theorem polyTime_rawStage3 :
    ComputableInPolyTime (fun q : ℕ × ℕ × CircuitCode => rawStage3Gates q.1 q.2.1 q.2.2.1.length)
      encSrc (encList encRawGate) := by
  unfold rawStage3Gates; fun_prop

/-- The forward map `rawBuild` is polynomial-time computable. -/
theorem polyTime_rawBuild :
    ComputableInPolyTime rawBuild encSrc encRawInstance := by
  have htot : ComputableInPolyTime
      (fun q : ℕ × ℕ × CircuitCode => totalNodes q.1 q.2.1 q.2.2.1.length) encSrc encUnary := by
    fun_prop
  have app := listAppend encRawGate
  have h40 := app.comp (polyTime_rawStage4.prod polyTime_rawStage0)
  have h401 := app.comp (h40.prod polyTime_rawStage1)
  have h4012a := app.comp (h401.prod polyTime_rawStage2a)
  have h4012ab := app.comp (h4012a.prod polyTime_rawStage2b)
  have h4012abc := app.comp (h4012ab.prod polyTime_rawStage2c)
  have hall := app.comp (h4012abc.prod polyTime_rawStage3)
  exact htot.prod hall

/-! ### Raw back-map on bits -/

/-- Read bit `2 * u` (is `⊥`?) and bit `2 * u + 1` (is `1`?) from `Value.bits` flatMap. -/
theorem flatMap_bits_getElem {l : List Value} {u : ℕ} (hu : u < l.length) :
    (l.flatMap Value.bits)[2 * u]'(by rw [length_flatMap_bits]; omega) =
      decide (¬ l[u].IsPure) ∧
    (l.flatMap Value.bits)[2 * u + 1]'(by rw [length_flatMap_bits]; omega) =
      isOne l[u] := by
  induction l generalizing u with
  | nil => simp at hu
  | cons v t ih =>
    cases u with
    | zero =>
      cases v <;> simp [Value.bits, Value.IsPure, isOne]
    | succ u' =>
      have hu' : u' < t.length := by simpa using hu
      have hvlen : (Value.bits v).length = 2 := by cases v <;> rfl
      have hsub0 : 2 * (u' + 1) - (Value.bits v).length = 2 * u' := by omega
      have hsub1 : 2 * (u' + 1) + 1 - (Value.bits v).length = 2 * u' + 1 := by omega
      obtain ⟨h0, h1⟩ := ih hu'
      have hle0 : (Value.bits v).length ≤ 2 * (u' + 1) := by omega
      have hle1 : (Value.bits v).length ≤ 2 * (u' + 1) + 1 := by omega
      constructor
      · simp only [List.flatMap_cons, List.getElem_append_right hle0, List.getElem_cons_succ]
        simpa [hsub0] using h0
      · simp only [List.flatMap_cons, List.getElem_append_right hle1, List.getElem_cons_succ]
        simpa [hsub1] using h1

theorem bitsOf_getD_even {n : ℕ} (a : Fin n → Value) (u : Fin n) :
    (bitsOf a).getD (2 * u.val) false = decide (¬ (a u).IsPure) := by
  have hlt : 2 * u.val < (bitsOf a).length := by rw [length_bitsOf]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  have h := (flatMap_bits_getElem (l := List.ofFn a) (u := u.val) (by simp)).1
  simpa [bitsOf] using h

theorem bitsOf_getD_odd {n : ℕ} (a : Fin n → Value) (u : Fin n) :
    (bitsOf a).getD (2 * u.val + 1) false = isOne (a u) := by
  have hlt : 2 * u.val + 1 < (bitsOf a).length := by rw [length_bitsOf]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  have h := (flatMap_bits_getElem (l := List.ofFn a) (u := u.val) (by simp)).2
  simpa [bitsOf] using h

/-- List of good copy indices read from raw assignment bits. -/
def rawGoodCopies (N M : ℕ) (bits : List Bool) : List ℕ :=
  (List.range (numCopies N M)).filter fun k =>
    (List.range N).all fun i =>
      (List.range (unaryBits M)).all fun j =>
        !(bits.getD (2 * leafIdx N M i j k) false)

/-- Grid point of copy `k` read from raw assignment bits (list of `N` coordinates). -/
def rawPointOfCopy (N M : ℕ) (bits : List Bool) (k : ℕ) : List ℕ :=
  (List.range N).map fun i =>
    (List.range (unaryBits M)).countP fun j =>
      bits.getD (2 * leafIdx N M i j k + 1) false

/-- Label of copy `k` read from raw assignment bits (list of `N` Booleans). -/
def rawLabelOfCopy (N M G : ℕ) (bits : List Bool) (k : ℕ) : List Bool :=
  (List.range N).map fun i =>
    bits.getD (2 * coutIdx N M G k i + 1) false

/-- Thin a list of raw `(point, label)` pairs down to `N` points, mirroring `thinCandidates`. -/
def rawThin (N : ℕ) (pairs : List (List ℕ × List Bool)) : List (List ℕ) :=
  let fallback : List ℕ × List Bool := (List.replicate N 0, List.replicate N false)
  let p0 := pairs.headD fallback
  let qs : List (List ℕ × List Bool) :=
    (List.range N).map fun i =>
      (pairs.find? fun q => !(q.2.getD i false == p0.2.getD i false)).getD p0
  let found := (List.range N).find? fun i0 =>
    qs.all fun qj => !(qj.2.getD i0 false == p0.2.getD i0 false)
  found.elim (qs.map Prod.fst) fun i0 =>
    qs.zipIdx.map fun entry =>
      if entry.2 == i0 then p0.1 else entry.1.1

/-- Complete raw back-map on `((N, M, C.code), bits)`. -/
def backRaw (p : (ℕ × ℕ × CircuitCode) × List Bool) : List (List ℕ) :=
  let N := p.1.1
  let M := p.1.2.1
  let G := p.1.2.2.1.length
  let bits := p.2
  let pairs := (rawGoodCopies N M bits).map fun k =>
    (rawPointOfCopy N M bits k, rawLabelOfCopy N M G bits k)
  rawThin N pairs

/-! ### Correctness of `backRaw` against `backPureCircuit` -/

private theorem rawGoodCopies_eq {N M : ℕ} (I : CircuitInstance N M)
    (x : Fin (nNodes N M I.circuit) → Value) :
    rawGoodCopies N M (bitsOf x) = (goodCopyList I x).map Fin.val := by
  unfold rawGoodCopies goodCopyList
  rw [← map_val_finRange (numCopies N M), List.filter_map]
  congr 1
  apply List.filter_congr
  intro k _
  change ((List.range N).all fun i =>
      (List.range (unaryBits M)).all fun j =>
        !((bitsOf x).getD (2 * leafIdx N M i j k.val) false)) =
    decide (IsGoodCopy I x k)
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', IsGoodCopy]
  constructor
  · intro h i j
    have hij := h i.val i.isLt j.val j.isLt
    have hbit : (bitsOf x).getD (2 * leafIdx N M i.val j.val k.val) false =
        decide (¬ (x (leafNode I.circuit i j k)).IsPure) :=
      bitsOf_getD_even x (leafNode I.circuit i j k)
    rw [hbit] at hij
    simpa [decide_eq_false_iff_not] using hij
  · intro h i hi j hj
    have hbit : (bitsOf x).getD (2 * leafIdx N M i j k.val) false =
        decide (¬ (x (leafNode I.circuit ⟨i, hi⟩ ⟨j, hj⟩ k)).IsPure) :=
      bitsOf_getD_even x (leafNode I.circuit ⟨i, hi⟩ ⟨j, hj⟩ k)
    rw [hbit]
    simpa [decide_eq_false_iff_not] using h ⟨i, hi⟩ ⟨j, hj⟩

private theorem countP_range_eq_card_filter {n : ℕ} (p : Fin n → Bool) :
    (List.range n).countP (fun j => if h : j < n then p ⟨j, h⟩ else false) =
      ((Finset.univ : Finset (Fin n)).filter fun j => p j = true).card := by
  rw [← map_val_finRange n, List.countP_map]
  dsimp only [Function.comp_def]
  have hcongr : (List.finRange n).countP
      (fun i : Fin n => if h : i.val < n then p ⟨i.val, h⟩ else false) =
      (List.finRange n).countP p := by
    apply List.countP_congr
    intro i _
    simp [i.isLt]
  rw [hcongr, List.countP_eq_length_filter]
  have hnodup : ((List.finRange n).filter p).Nodup := (List.nodup_finRange n).filter p
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext j
  simp

private theorem rawPointOfCopy_eq {N M : ℕ} (hM : 2 ≤ M) (I : CircuitInstance N M)
    (x : Fin (nNodes N M I.circuit) → Value) (k : Fin (numCopies N M)) :
    rawPointOfCopy N M (bitsOf x) k.val =
      List.ofFn fun i : Fin N => (pointOfCopy hM I x k i).val := by
  unfold rawPointOfCopy
  rw [← map_finRange_eq_map_range, List.ofFn_eq_map]
  congr 1; funext i
  have hcongr : (List.range (unaryBits M)).countP
      (fun j => (bitsOf x).getD (2 * leafIdx N M i.val j k.val + 1) false) =
      (List.range (unaryBits M)).countP (fun j =>
        if hj : j < unaryBits M then isOne (x (leafNode I.circuit i ⟨j, hj⟩ k)) else false) := by
    apply List.countP_congr
    intro j hj
    have hj' : j < unaryBits M := List.mem_range.mp hj
    rw [dite_eq_left hj']
    have hbit := bitsOf_getD_odd x (leafNode I.circuit i ⟨j, hj'⟩ k)
    simpa [leafNode] using hbit
  rw [hcongr, countP_range_eq_card_filter (p := fun j => isOne (x (leafNode I.circuit i j k)))]
  rfl

private theorem rawLabelOfCopy_eq {N M : ℕ} (I : CircuitInstance N M)
    (x : Fin (nNodes N M I.circuit) → Value) (k : Fin (numCopies N M)) :
    rawLabelOfCopy N M I.circuit.size (bitsOf x) k.val = List.ofFn (labelOfCopy I x k) := by
  unfold rawLabelOfCopy
  rw [← map_finRange_eq_map_range, List.ofFn_eq_map]
  congr 1; funext i
  have hbit := bitsOf_getD_odd x (coutNode I.circuit k i)
  simpa [coutNode, labelOfCopy] using hbit

private def rawOfPair {N M : ℕ} (pair : Point N M × Label N) : List ℕ × List Bool :=
  (List.ofFn fun i : Fin N => (pair.1 i).val, List.ofFn pair.2)

private theorem rawThin_eq {N M : ℕ} (hM : 2 ≤ M) (pairs : List (Point N M × Label N)) :
    rawThin N (pairs.map rawOfPair) = coords (thinCandidates hM pairs) := by
  let fbFin : Point N M × Label N := (fun _ => ⟨0, by omega⟩, fun _ => false)
  let fbRaw : List ℕ × List Bool := (List.replicate N 0, List.replicate N false)
  have hfb : rawOfPair fbFin = fbRaw := by
    simp [rawOfPair, fbFin, fbRaw, List.ofFn_const]
  let p0Fin := pairs.headD fbFin
  let p0Raw := (pairs.map rawOfPair).headD fbRaw
  have hp0 : p0Raw = rawOfPair p0Fin := by
    cases pairs with
    | nil => simp [p0Raw, p0Fin, hfb]
    | cons a as => simp [p0Raw, p0Fin]
  let qsFin : Fin N → Point N M × Label N := fun i =>
    (pairs.find? fun q => q.2 i != p0Fin.2 i).getD p0Fin
  let qsRaw : List (List ℕ × List Bool) :=
    (List.range N).map fun i =>
      ((pairs.map rawOfPair).find? fun q => !(q.2.getD i false == p0Raw.2.getD i false)).getD p0Raw
  have hgetLbl : ∀ (q : Point N M × Label N) (i : Fin N),
      (rawOfPair q).2.getD i.val false = q.2 i := by
    intro q i
    simp [rawOfPair, List.getD_eq_getElem?_getD]
  have hqs : qsRaw = (List.finRange N).map fun i => rawOfPair (qsFin i) := by
    unfold qsRaw
    rw [← map_finRange_eq_map_range]
    congr 1; funext i
    have hfind : (pairs.map rawOfPair).find?
        (fun q => !(q.2.getD i.val false == p0Raw.2.getD i.val false)) =
        (pairs.find? fun q => q.2 i != p0Fin.2 i).map rawOfPair := by
      rw [List.find?_map]
      congr 1
      apply List.find?_congr
      intro q _
      simp only [Function.comp_apply, hp0, hgetLbl]
      rfl
    rw [hfind, hp0]
    dsimp only [qsFin]
    cases pairs.find? fun q => q.2 i != p0Fin.2 i <;> rfl
  let resFin := (List.finRange N).find? fun i0 =>
    (List.finRange N).all fun j => (qsFin j).2 i0 != p0Fin.2 i0
  let resRaw := (List.range N).find? fun i0 =>
    qsRaw.all fun qj => !(qj.2.getD i0 false == p0Raw.2.getD i0 false)
  have hres : resRaw = resFin.map Fin.val := by
    unfold resRaw resFin
    rw [← map_val_finRange N, List.find?_map]
    congr 1
    apply List.find?_congr
    intro i0 _
    simp only [Function.comp_apply, hqs, List.all_map, hp0]
    congr 1; funext j
    simp only [Function.comp_apply, hgetLbl]
    rfl
  change resRaw.elim (qsRaw.map Prod.fst) (fun i0 =>
      qsRaw.zipIdx.map fun entry => if entry.2 == i0 then p0Raw.1 else entry.1.1) =
    coords (match resFin with
      | none => fun j => (qsFin j).1
      | some i0 => fun j => if j = i0 then p0Fin.1 else (qsFin j).1)
  rw [hres]
  cases resFin with
  | none =>
    simp only [Option.map_none, Option.elim_none, hqs, List.map_map, coords, List.ofFn_eq_map]
    congr 1; funext j
    simp [rawOfPair, List.ofFn_eq_map]
  | some i0 =>
    simp only [Option.map_some, Option.elim_some, hqs, coords, List.ofFn_eq_map]
    have hzip : ((List.finRange N).map fun i => rawOfPair (qsFin i)).zipIdx =
        (List.finRange N).map fun j => (rawOfPair (qsFin j), j.val) := by
      rw [← List.ofFn_eq_map, zipIdx_ofFn]
    rw [hzip, List.map_map]
    congr 1; funext j
    dsimp only [Function.comp_apply]
    rw [hp0]
    by_cases hj : j = i0
    · subst hj; simp [rawOfPair, List.ofFn_eq_map]
    · have hne : (j.val == i0.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hj)
      simp [hj, hne, rawOfPair, List.ofFn_eq_map]

/-- `backRaw` computes `StrongSperner.coords` of `backPureCircuit`. -/
theorem backRaw_eq {N M : ℕ} (hM : 2 ≤ M) (I : CircuitInstance N M)
    (x : Fin (nNodes N M I.circuit) → Value) :
    backRaw (toCode ⟨N, M, I⟩, bitsOf x) = coords (backPureCircuit hM I x) := by
  unfold backRaw backPureCircuit
  have hlen : I.circuit.code.1.length = I.circuit.size := I.circuit.program.length_code
  simp only [toCode, hlen]
  rw [rawGoodCopies_eq I x, List.map_map]
  have hpairs : (goodCopyList I x).map
      ((fun k => (rawPointOfCopy N M (bitsOf x) k,
        rawLabelOfCopy N M I.circuit.size (bitsOf x) k)) ∘ Fin.val) =
      ((goodCopyList I x).map fun k => (pointOfCopy hM I x k, labelOfCopy I x k)).map
        rawOfPair := by
    rw [List.map_map]
    congr 1; funext k
    simp only [Function.comp_apply, rawOfPair, rawPointOfCopy_eq hM I x k, rawLabelOfCopy_eq I x k]
  rw [hpairs]
  exact rawThin_eq hM _

/-! ### Polynomial time for `backRaw` -/

theorem polyTime_rawGoodCopies :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ × CircuitCode) × List Bool => rawGoodCopies p.1.1 p.1.2.1 p.2)
      (encPair encSrc encBits) (encList encUnary) := by
  unfold rawGoodCopies; fun_prop

theorem polyTime_rawPointOfCopy :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ × CircuitCode) × List Bool) × ℕ =>
        rawPointOfCopy p.1.1.1 p.1.1.2.1 p.1.2 p.2)
      (encPair (encPair encSrc encBits) encUnary) (encList encUnary) := by
  unfold rawPointOfCopy; fun_prop

theorem polyTime_rawLabelOfCopy :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ × CircuitCode) × List Bool) × ℕ =>
        rawLabelOfCopy p.1.1.1 p.1.1.2.1 p.1.1.2.2.1.length p.1.2 p.2)
      (encPair (encPair encSrc encBits) encUnary) (encList encBool) := by
  unfold rawLabelOfCopy; fun_prop

theorem polyTime_rawThin :
    ComputableInPolyTime
      (fun p : ℕ × List (List ℕ × List Bool) => rawThin p.1 p.2)
      (encPair encUnary (encList (encPair (encList encUnary) (encList encBool))))
      (encList (encList encUnary)) := by
  let encPt := encList encUnary
  let encLbl := encList encBool
  let encP := encPair encPt encLbl
  let encIn := encPair encUnary (encList encP)
  have hN : ComputableInPolyTime (fun p : ℕ × List (List ℕ × List Bool) => p.1) encIn encUnary :=
    fst encUnary (encList encP)
  have hps : ComputableInPolyTime (fun p : ℕ × List (List ℕ × List Bool) => p.2)
      encIn (encList encP) :=
    snd encUnary (encList encP)
  have hfb : ComputableInPolyTime
      (fun p : ℕ × List (List ℕ × List Bool) => (List.replicate p.1 0, List.replicate p.1 false))
      encIn encP :=
    (replicate hN (const (encOut := encUnary) 0)).prod
      (replicate hN (const (encOut := encBool) false))
  have hp0 : ComputableInPolyTime
      (fun p : ℕ × List (List ℕ × List Bool) =>
        p.2.headD (List.replicate p.1 0, List.replicate p.1 false))
      encIn encP :=
    listHeadDWithInput hps hfb
  have hqs : ComputableInPolyTime
      (fun p : ℕ × List (List ℕ × List Bool) =>
        let p0 := p.2.headD (List.replicate p.1 0, List.replicate p.1 false)
        (List.range p.1).map fun i =>
          (p.2.find? fun q => !(q.2.getD i false == p0.2.getD i false)).getD p0)
      encIn (encList encP) := by
    let encInI := encPair encIn encUnary
    have hp0I : ComputableInPolyTime
        (fun x : (ℕ × List (List ℕ × List Bool)) × ℕ =>
          x.1.2.headD (List.replicate x.1.1 0, List.replicate x.1.1 false))
        encInI encP :=
      hp0.comp (fst encIn encUnary)
    have hpsI : ComputableInPolyTime
        (fun x : (ℕ × List (List ℕ × List Bool)) × ℕ => x.1.2) encInI (encList encP) :=
      hps.comp (fst encIn encUnary)
    have htest : ComputableInPolyTime
        (fun y : ((ℕ × List (List ℕ × List Bool)) × ℕ) × (List ℕ × List Bool) =>
          let p0 := y.1.1.2.headD (List.replicate y.1.1.1 0, List.replicate y.1.1.1 false)
          !(y.2.2.getD y.1.2 false == p0.2.getD y.1.2 false))
        (encPair encInI encP) encBool := by
      have hi := (snd encIn encUnary).comp (fst encInI encP)
      have hq2 := (snd encPt encLbl).comp (snd encInI encP)
      have hp02 := (snd encPt encLbl).comp (hp0I.comp (fst encInI encP))
      exact bool_not.comp
        (beq (listGetDWithInput hq2 hi false) (listGetDWithInput hp02 hi false))
    exact mapWithInput (range.comp hN) (optionGetDWithInput (findWithInput hpsI htest) hp0I)
  have hfound : ComputableInPolyTime
      (fun p : ℕ × List (List ℕ × List Bool) =>
        let p0 := p.2.headD (List.replicate p.1 0, List.replicate p.1 false)
        let qs := (List.range p.1).map fun i =>
          (p.2.find? fun q => !(q.2.getD i false == p0.2.getD i false)).getD p0
        (List.range p.1).find? fun i0 =>
          qs.all fun qj => !(qj.2.getD i0 false == p0.2.getD i0 false))
      encIn (encOption encUnary) := by
    let encInI := encPair encIn encUnary
    have hqsI : ComputableInPolyTime
        (fun x : (ℕ × List (List ℕ × List Bool)) × ℕ =>
          let p0 := x.1.2.headD (List.replicate x.1.1 0, List.replicate x.1.1 false)
          (List.range x.1.1).map fun i =>
            (x.1.2.find? fun q => !(q.2.getD i false == p0.2.getD i false)).getD p0)
        encInI (encList encP) :=
      hqs.comp (fst encIn encUnary)
    have hp0I := hp0.comp (fst encIn encUnary)
    have htest : ComputableInPolyTime
        (fun y : ((ℕ × List (List ℕ × List Bool)) × ℕ) × (List ℕ × List Bool) =>
          let p0 := y.1.1.2.headD (List.replicate y.1.1.1 0, List.replicate y.1.1.1 false)
          !(y.2.2.getD y.1.2 false == p0.2.getD y.1.2 false))
        (encPair encInI encP) encBool := by
      have hi := (snd encIn encUnary).comp (fst encInI encP)
      have hq2 := (snd encPt encLbl).comp (snd encInI encP)
      have hp02 := (snd encPt encLbl).comp (hp0I.comp (fst encInI encP))
      exact bool_not.comp
        (beq (listGetDWithInput hq2 hi false) (listGetDWithInput hp02 hi false))
    exact findWithInput (range.comp hN) (allWith htest id' hqsI)
  have hnone : ComputableInPolyTime
      (fun p : ℕ × List (List ℕ × List Bool) =>
        let p0 := p.2.headD (List.replicate p.1 0, List.replicate p.1 false)
        let qs := (List.range p.1).map fun i =>
          (p.2.find? fun q => !(q.2.getD i false == p0.2.getD i false)).getD p0
        qs.map Prod.fst)
      encIn (encList encPt) :=
    (map (fst encPt encLbl)).comp hqs
  have hsome : ComputableInPolyTime
      (fun x : (ℕ × List (List ℕ × List Bool)) × ℕ =>
        let p0 := x.1.2.headD (List.replicate x.1.1 0, List.replicate x.1.1 false)
        let qs := (List.range x.1.1).map fun i =>
          (x.1.2.find? fun q => !(q.2.getD i false == p0.2.getD i false)).getD p0
        qs.zipIdx.map fun entry =>
          if entry.2 == x.2 then p0.1 else entry.1.1)
      (encPair encIn encUnary) (encList encPt) := by
    let encInI := encPair encIn encUnary
    let encE := encPair encP encUnary
    have hzip : ComputableInPolyTime
        (fun x : (ℕ × List (List ℕ × List Bool)) × ℕ =>
          let p0 := x.1.2.headD (List.replicate x.1.1 0, List.replicate x.1.1 false)
          ((List.range x.1.1).map fun i =>
            (x.1.2.find? fun q => !(q.2.getD i false == p0.2.getD i false)).getD p0).zipIdx)
        encInI (encList encE) :=
      (zipIdx encP).comp (hqs.comp (fst encIn encUnary))
    have hbody : ComputableInPolyTime
        (fun y : ((ℕ × List (List ℕ × List Bool)) × ℕ) × ((List ℕ × List Bool) × ℕ) =>
          let p0 := y.1.1.2.headD (List.replicate y.1.1.1 0, List.replicate y.1.1.1 false)
          if y.2.2 == y.1.2 then p0.1 else y.2.1.1)
        (encPair encInI encE) encPt := by
      have hi0 := (snd encIn encUnary).comp (fst encInI encE)
      have hj := (snd encP encUnary).comp (snd encInI encE)
      have hp01 := (fst encPt encLbl).comp (hp0.comp ((fst encIn encUnary).comp (fst encInI encE)))
      have he1 := (fst encPt encLbl).comp ((fst encP encUnary).comp (snd encInI encE))
      exact (beq hj hi0).ite hp01 he1
    exact mapWithInput hzip hbody
  exact optionElimWithInput hfound hnone hsome

/-- The raw back-map `backRaw` is polynomial-time computable. -/
theorem polyTime_backRaw :
    ComputableInPolyTime backRaw (encPair encSrc encBits) (encList (encList encUnary)) := by
  let encPt := encList encUnary
  let encLbl := encList encBool
  let encP := encPair encPt encLbl
  have hpairs : ComputableInPolyTime
      (fun p : (ℕ × ℕ × CircuitCode) × List Bool =>
        (rawGoodCopies p.1.1 p.1.2.1 p.2).map fun k =>
          (rawPointOfCopy p.1.1 p.1.2.1 p.2 k,
            rawLabelOfCopy p.1.1 p.1.2.1 p.1.2.2.1.length p.2 k))
      (encPair encSrc encBits) (encList encP) :=
    mapWithInput polyTime_rawGoodCopies (polyTime_rawPointOfCopy.prod polyTime_rawLabelOfCopy)
  have hN : ComputableInPolyTime
      (fun p : (ℕ × ℕ × CircuitCode) × List Bool => p.1.1) (encPair encSrc encBits) encUnary :=
    (fst encUnary (encPair encUnary Boolean.encCode)).comp (fst encSrc encBits)
  change ComputableInPolyTime
    ((fun q : ℕ × List (List ℕ × List Bool) => rawThin q.1 q.2) ∘
      fun p : (ℕ × ℕ × CircuitCode) × List Bool =>
        (p.1.1, (rawGoodCopies p.1.1 p.1.2.1 p.2).map fun k =>
          (rawPointOfCopy p.1.1 p.1.2.1 p.2 k,
            rawLabelOfCopy p.1.1 p.1.2.1 p.1.2.2.1.length p.2 k)))
    (encPair encSrc encBits) (encList (encList encUnary))
  exact polyTime_rawThin.comp (hN.prod hpairs)

end PolyTimeHelpers

end TfnpLean.StrongSperner.ToPureCircuit

namespace TfnpLean.StrongSperner

open TfnpLean.PureCircuit
open TfnpLean.StrongSperner.ToPureCircuit
open Turing.MultiTapeTM

/-- Polynomial-time reduction from `StrongSperner.encodedUnary` to Pure-Circuit over
`{PURIFY, COPY, NOT, OR, AND}` [DFHM24, Section 3.2, pp. 11 to 15]. -/
def toPureCircuitRich : PolyTimeReduction encodedUnary (PureCircuit.encoded richGates) where
  f x := ⟨nNodes x.1.1 x.1.2.1 x.1.2.2.circuit, buildInstance x.2.1 x.2.2 x.1.2.2.circuit⟩
  g x a := backPureCircuit x.2.2 x.1.2.2 a
  correct x _ h := isSolution_backPureCircuit x.2.1 x.2.2 x.1.2.2 h
  f_polyTime :=
    computableInPolyTime_of_enc_eq (fun x => toCode x.1) polyTime_rawBuild
      (fun _ => rfl)
      (fun x => congrArg encRawInstance (rawBuild_eq x.2.1 x.2.2 x.1.2.2))
  g_polyTime := by
    refine ⟨fun p => encList (encList encUnary) (backRaw (toCode p.1.1, p.2)), ?_, ?_⟩
    · exact computableInPolyTime_of_enc_eq
        (fun p : encodedUnary.Instance × List Bool => (toCode p.1.1, p.2))
        polyTime_backRaw (fun _ => rfl) (fun _ => rfl)
    · intro x a
      exact congrArg (encList (encList encUnary)) (backRaw_eq x.2.2 x.1.2.2 a)

/-- Polynomial-time reduction from `StrongSperner.encodedUnary` to Pure-Circuit over
`{NOR, PURIFY}` [DFHM24, Section 3.2, pp. 11 to 15]. -/
def toPureCircuit : PolyTimeReduction encodedUnary (PureCircuit.encoded norPurify) :=
  toPureCircuitRich.trans PureCircuit.richToNorPurifyPolyTime

/-- StrongSperner with `M` in unary reduces in polynomial time to Pure-Circuit over
`{NOR, PURIFY}` [DFHM24, Section 3.2]. -/
theorem unary_reducesTo_pureCircuit :
    ReducesTo encodedUnary (PureCircuit.encoded norPurify) :=
  ⟨toPureCircuit⟩

end TfnpLean.StrongSperner
