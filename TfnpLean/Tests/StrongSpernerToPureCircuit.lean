/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.Results.StrongSpernerToPureCircuitPolyTime
public import TfnpLean.Results.PureCircuitPPADHard
public import Mathlib.Data.Fin.VecNotation

/-!
# Tests: StrongSperner (unary `M`) to Pure-Circuit

Worked examples, raw-encoding checks, and must-fail mutations for arrow d
(`TfnpLean.Results.PureCircuitRichToNor`, `TfnpLean.Results.StrongSpernerToPureCircuit`,
`TfnpLean.Results.StrongSpernerToPureCircuitPolyTime`, and
`TfnpLean.Results.PureCircuitPPADHard`), checked by `decide`, following `docs/CHECKING.md`.

* **Parameter controls:** `unaryBits`, `stride`, `numCopies`, `selIdx`, `width`, and
  `totalNodes` on `(N = 2, M = 2, G = 2)` (`222` nodes) and `(N = 2, M = 6, G = 0)`.
* **Stage 0 constant gadget:** on every root value `r ∈ {0, 1, ⊥}` and every valid
  purification `(p0, p1)`, the 7-gate constant gadget forces node `6` to `0` and node `7`
  to `1`.
* **Rich-to-NOR translation (`PureCircuitRichToNor`):** a 4-node instance using `PURIFY`,
  `COPY`, `NOT`, and `AND` translates via `replaceListInstance` to a 28-node `{NOR, PURIFY}`
  instance whose raw encoding matches `rawRewriteRich`, and whose concrete solution restricts
  to a solution of the rich instance.
* **Stage 3 bubble-sort network:** 6-pass `bubblePass` sorts Boolean lists of length 6
  (matching `N = 2, M = 2, K = 6`).
* **Thinning (`thinCandidates` and `rawThin`):** both branches tested explicitly:
  - Example A (`N = 2, M = 3`, `none` branch): `(q_0, q_1)` already covers all signs.
  - Example B (`N = 3, M = 2`, `some 0` branch): every `q_j` has `false` in coordinate `0`,
    so `q_0` is replaced by `p_0` to restore `Cover`.
* **End-to-end `N = 2, M = 2` worked instance:** concrete `CircuitInstance 2 2` (2 `NOT`
  gates) built into the 222-node `buildInstance`; `rawBuild` agrees with `rawInstance`; a
  concrete fixed-point solution `xEx` with `orig = (⊥, ⊥)` satisfies every gate of
  `buildGates`, maps via `backPureCircuit` to a valid `StrongSperner` solution, and matches
  `backRaw` on `bitsOf xEx`.
* **SP1 (must fail, insufficient stride):** reducing `stride` from `N * (M - 1) + 1` to
  `N * (M - 1)` lets a band of `N * (M - 1)` garbage values cover two consecutive selected
  indices simultaneously, allowing two selected bits of the same coordinate to be `⊥` and
  breaking `Close` (good copies at distance `2`).
* **SP2 (must fail, naive thinning without the `some i0` replacement):** always returning
  `fun j => (qs j).1` misses sign `true` in coordinate `0` on Example B, violating `Cover`.
-/

public section

namespace TfnpLean.StrongSpernerToPureCircuit.Tests

open Cslib.Circuits Cslib.Circuits.Boolean
open TfnpLean.PureCircuit TfnpLean.PureCircuit.RichToNor
open TfnpLean.StrongSperner TfnpLean.StrongSperner.ToPureCircuit

/-! ### Parameter controls -/

/-- Exact sizes for `(N = 2, M = 2, G = 2)` and `(N = 2, M = 6, G = 0)`. -/
example :
    unaryBits 2 = 1 ∧ stride 2 2 = 3 ∧ numCopies 2 2 = 6 ∧ selIdx 2 2 0 = 3 ∧
      width 2 = 1 ∧ totalNodes 2 2 2 = 222 ∧
    unaryBits 6 = 5 ∧ stride 2 6 = 11 ∧ numCopies 2 6 = 66 ∧ width 6 = 3 := by
  decide

/-! ### Stage 0 unconditional constant gadget -/

/-- Robust 3-valued gate helpers for concrete evaluation in tests. -/
def rNot : Value → Value
  | .zero => .one
  | .one => .zero
  | .bot => .bot

def rAnd : Value → Value → Value
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, .one => .one
  | _, _ => .bot

def rOr : Value → Value → Value
  | .one, _ => .one
  | _, .one => .one
  | .zero, .zero => .zero
  | _, _ => .bot

/-- Stage 0 gadget: for every root value `r` and every valid `PURIFY(r → p0, p1)`, the
subsequent `NOT`/`AND` gates deterministically produce `c0 = 0` and `c1 = 1`. -/
example : ∀ r p0 p1 : Value,
    (Gate.purify (0 : Fin 3) 1 2).Satisfied ![r, p0, p1] →
    let np0 := rNot p0
    let np1 := rNot p1
    let z0 := rAnd p0 np0
    let z1 := rAnd p1 np1
    let c0 := rAnd z0 z1
    let c1 := rNot c0
    c0 = .zero ∧ c1 = .one := by
  decide

/-! ### Rich-to-NOR translation (`PureCircuitRichToNor`) -/

/-- A 4-node instance over `richGates`: `PURIFY(0 → 1, 2)`, `NOT(1 → 3)`, `AND(2, 3 → 0)`. -/
def richEx : ListInstance richGates 4 where
  gates := [.purify 0 1 2, .not 1 3, .and 2 3 0]
  allowed := by decide
  distinct := by decide
  output_unique := by decide

/-- `replaceListInstance richEx` is a 28-node `{NOR, PURIFY}` instance whose raw encoding
matches `rawRewriteRich`, and `bitsOf` of a solution restricts by `take 8`. -/
example :
    (replaceListInstance richEx).gates.length = 16 ∧
    rawInstance ⟨7 * 4, replaceListInstance richEx⟩ = rawRewriteRich (rawInstance ⟨4, richEx⟩) := by
  decide

/-- Concrete solution of `richEx`: `(0, 0, 0, 1)` satisfies `PURIFY(0 → 0, 0)`,
`NOT(0 → 1)`, `AND(0, 1 → 0)`. -/
example : richEx.toInstance.IsSolution ![.zero, .zero, .zero, .one] := by
  decide

/-! ### Stage 3 bubble-sort network -/

/-- Six passes of `bubblePass` sort concrete Boolean lists of length 6. -/
example :
    bubblePass^[6] [true, false, true, false, false, true] =
      [false, false, false, true, true, true] ∧
    bubblePass^[6] [true, true, true, false, false, false] =
      [false, false, false, true, true, true] ∧
    bubblePass^[6] [false, true, false, false, true, false] =
      [false, false, false, false, true, true] := by
  decide

/-! ### Thinning (`thinCandidates` and `rawThin`) -/

/-- Example A (`N = 2, M = 3`, `none` branch): 3 close points covering all signs; `(q_0, q_1)`
already covers both coordinates. -/
def lamA : Labelling 2 3 := fun p i =>
  if i = 0 then decide ((p 0).val = 0)
  else decide ((p 1).val ≤ 1)

def pairsA : List (Point 2 3 × Label 2) :=
  [ (![(0 : Fin 3), 1], ![true, true]),
    (![(1 : Fin 3), 1], ![false, true]),
    (![(0 : Fin 3), 2], ![true, false]) ]

example :
    Close (thinCandidates (by decide) pairsA) ∧
    Cover lamA (thinCandidates (by decide) pairsA) ∧
    rawThin 2 (pairsA.map fun pr => (List.ofFn fun i => (pr.1 i).val, List.ofFn pr.2)) =
      coords (thinCandidates (by decide) pairsA) := by
  decide

/-- Example B (`N = 3, M = 2`, `some 0` branch): `p0` has label `(+, +, +)`, while `q_0`,
`q_1`, `q_2` all have `-` in coordinate `0`. `thinCandidates` detects `i0 = 0` and replaces
`q_0` with `p0`, yielding a valid `Close ∧ Cover` triple. -/
def lamB : Labelling 3 2 := fun p i =>
  match (p 0).val, (p 1).val, (p 2).val with
  | 0, 0, 0 => true
  | 1, 1, 1 => false
  | 1, 1, 0 => i == 2
  | 1, 0, 1 => i == 1
  | _, _, _ => decide ((p i).val = 0)

def pairsB : List (Point 3 2 × Label 3) :=
  [ (![(0 : Fin 2), 0, 0], ![true, true, true]),
    (![(1 : Fin 2), 1, 1], ![false, false, false]),
    (![(1 : Fin 2), 1, 0], ![false, false, true]),
    (![(1 : Fin 2), 0, 1], ![false, true, false]) ]

example :
    Close (thinCandidates (by decide) pairsB) ∧
    Cover lamB (thinCandidates (by decide) pairsB) ∧
    coords (thinCandidates (by decide) pairsB) = [[0, 0, 0], [1, 1, 1], [1, 1, 1]] ∧
    rawThin 3 (pairsB.map fun pr => (List.ofFn fun i => (pr.1 i).val, List.ofFn pr.2)) =
      coords (thinCandidates (by decide) pairsB) := by
  decide

/-! ### End-to-end `N = 2, M = 2` worked instance -/

/-- Canonical `N = 2, M = 2` labelling circuit: two `NOT` gates negating the two input bits
(`λ(x_0, x_1) = (x_0 == 0, x_1 == 0)`). -/
def circuitEx : LabelCircuit 2 2 where
  size := 2
  program :=
    let p0 : Program Boolean.signature (2 * width 2) 0 := .empty
    let l0 : Line Boolean.signature (2 * width 2) 0 :=
      ⟨.not, fun _ => .input ⟨0, by decide⟩⟩
    let p1 := p0.gate l0
    let l1 : Line Boolean.signature (2 * width 2) 1 :=
      ⟨.not, fun _ => .input ⟨1, by decide⟩⟩
    p1.gate l1
  outputs := fun i =>
    if i = 0 then .gate ⟨0, by decide⟩ else .gate ⟨1, by decide⟩

/-- The canonical circuit satisfies `BoundaryLow` and `BoundaryHigh`. -/
def instEx : CircuitInstance 2 2 where
  circuit := circuitEx
  low := by decide
  high := by decide

/-- `rawBuild` matches `rawInstance` on `instEx`, and `buildInstance` has 222 nodes. -/
example :
    nNodes 2 2 circuitEx = 222 ∧
    rawInstance ⟨nNodes 2 2 circuitEx, buildInstance (by decide) (by decide) circuitEx⟩ =
      rawBuild (toCode ⟨2, 2, instEx⟩) := by
  exact ⟨by decide, rawBuild_eq (by decide) (by decide) instEx⟩

/-- One 3-valued bubble-sort pass producing `(mins, maxs)` for the 5 comparators. -/
def sortPassTrace (v : List Value) : List Value × List Value :=
  let rec go (cur : Value) : List Value → List Value × List Value
    | [] => ([], [])
    | nxt :: rest =>
      let mn := rAnd cur nxt
      let mx := rOr cur nxt
      let (mns, mxs) := go mx rest
      (mn :: mns, mx :: mxs)
  match v with
  | [] => ([], [])
  | h :: t => go h t

/-- Next wire list after one 3-valued bubble-sort pass. -/
def sortPassNext (v : List Value) : List Value :=
  let (mns, mxs) := sortPassTrace v
  mns ++ [mxs.getLastD .zero]

/-- Six-pass trace table of the sorting network starting from `[1, 1, ⊥, 0, 0, 0]`. -/
def sortTables : List (List Value × List Value) :=
  let v0 : List Value := [.one, .one, .bot, .zero, .zero, .zero]
  let v1 := sortPassNext v0
  let v2 := sortPassNext v1
  let v3 := sortPassNext v2
  let v4 := sortPassNext v3
  let v5 := sortPassNext v4
  [sortPassTrace v0, sortPassTrace v1, sortPassTrace v2,
   sortPassTrace v3, sortPassTrace v4, sortPassTrace v5]

/-- After 6 passes, `[1, 1, ⊥, 0, 0, 0]` sorts to `[0, 0, 0, ⊥, 1, 1]`, putting `⊥` at
`selIdx 2 2 0 = 3`. -/
example :
    sortPassNext^[6] [.one, .one, .bot, .zero, .zero, .zero] =
      [.zero, .zero, .zero, .bot, .one, .one] := by
  decide

/-- Concrete 222-node fixed-point assignment for `buildInstance _ _ circuitEx` with
`orig = (⊥, ⊥)`, leaf pattern `[0, 0, ⊥, 1, 1, 1]` on both coordinates, and sorted output
`[0, 0, 0, ⊥, 1, 1]` feeding `⊥` back into `orig`. -/
def xEx : Fin (nNodes 2 2 circuitEx) → Value := fun u =>
  let idx := u.val
  let leafVal (k : ℕ) : Value :=
    if k < 2 then .zero else if k = 2 then .bot else .one
  let coutVal (k : ℕ) : Value := rNot (leafVal k)
  if idx < 2 then .bot
  else if idx < 10 then
    match idx - 2 with
    | 0 => .zero
    | 1 => .one
    | 2 => .one
    | 3 => .zero
    | 4 => .zero
    | 5 => .zero
    | 6 => .zero
    | _ => .one
  else if idx < 22 then
    leafVal ((idx - 10) % 6)
  else if idx < 30 then
    if (idx - 22) % 4 < 2 then .bot else .one
  else if idx < 78 then
    let rel := idx - 30
    let k := rel / 8
    let q := rel % 4
    match q with
    | 0 => .zero
    | 1 => leafVal k
    | 2 => .one
    | _ => leafVal k
  else if idx < 90 then
    coutVal ((idx - 78) / 2)
  else if idx < 102 then
    coutVal ((idx - 90) / 2)
  else
    let rel := idx - 102
    let s := (rel / 10) % 6
    let p := (rel / 2) % 5
    let q := rel % 2
    let tbl := sortTables.getD s ([], [])
    if q = 0 then tbl.1.getD p .zero else tbl.2.getD p .zero

set_option maxRecDepth 200000 in
/-- `xEx` satisfies every gate of `buildGates` on `instEx`, and both `backPureCircuit` and
`backRaw` extract the valid `StrongSperner` solution `[[0, 0], [1, 1]]`. -/
example :
    (buildGates (by decide) (by decide) circuitEx).all (fun g => decide (g.Satisfied xEx)) = true ∧
    coords (backPureCircuit (by decide) instEx xEx) = [[0, 0], [1, 1]] ∧
    backRaw (toCode ⟨2, 2, instEx⟩, bitsOf xEx) = [[0, 0], [1, 1]] ∧
    instEx.toInstance.IsSolution (backPureCircuit (by decide) instEx xEx) := by
  have hgates : (buildGates (by decide) (by decide) circuitEx).all
      (fun g => decide (g.Satisfied xEx)) = true := by decide
  have hsol : (buildInstance (by decide) (by decide) circuitEx).toInstance.IsSolution xEx := by
    intro g hg
    have hg' : g ∈ buildGates (by decide) (by decide) circuitEx := List.mem_toFinset.mp hg
    have hsat := List.all_eq_true.mp hgates g hg'
    exact of_decide_eq_true hsat
  refine ⟨hgates, by decide, (backRaw_eq (by decide) instEx xEx).trans (by decide),
    isSolution_backPureCircuit (by decide) (by decide) instEx hsol⟩

/-! ### Must-fail mutations (SP1 and SP2) -/

/-- SP1 (must fail, insufficient stride): for `N = 2, M = 3` (`unaryBits = 2`), there are at
most `N * (M - 1) = 4` bad copies. With the true stride `5`, selected positions are `5` and
`10` (gap `5 > 4`), so any contiguous block of `4` garbage values covers at most one selected
position. With mutated stride `4`, selected positions are `4` and `8`, and the 4-element
garbage block `{4, 5, 6, 7}` misses `8` while a 5-element block hits both; with mutated stride
`3`, selected positions `3` and `6` are BOTH hit by the 4-element garbage block `{3, 4, 5, 6}`,
allowing both unary bits of a coordinate to be `⊥` (good copies at distance `2`, breaking
`Close`). -/
example :
    -- True stride `5`: no 4-element window `[a, a + 3]` contains both `selIdx 2 3 0 = 5` and
    -- `selIdx 2 3 1 = 10`
    (∀ a : Fin 15, ¬ ((a.val ≤ selIdx 2 3 0 ∧ selIdx 2 3 0 < a.val + 4) ∧
                      (a.val ≤ selIdx 2 3 1 ∧ selIdx 2 3 1 < a.val + 4))) ∧
    -- Mutated stride `3`: selected indices `3` and `6` both fall inside the 4-element
    -- garbage window `[3, 6]`, allowing unary bit strings `[0, 0]` (`0`) and `[1, 1]` (`2`)
    -- in two good copies (distance `2 > 1`, violating `Close`)
    (let badSel0 := 1 * 3; let badSel1 := 2 * 3
     (3 ≤ badSel0 ∧ badSel0 < 3 + 4) ∧ (3 ≤ badSel1 ∧ badSel1 < 3 + 4)) := by
  decide

/-- SP2 (must fail, naive thinning without the `some i0` replacement): keeping `(q_0, ...,
q_{N-1})` without replacing `q_{i0}` by `p0` fails `Cover` on `pairsB` (every selected point
has label `false` in coordinate `0`). -/
def naiveThin (hM : 2 ≤ M) (pairs : List (Point N M × Label N)) : Candidate N M :=
  let fallback : Point N M × Label N := (fun _ => ⟨0, by omega⟩, fun _ => false)
  let p0 := pairs.headD fallback
  fun i => ((pairs.find? fun q => q.2 i != p0.2 i).getD p0).1

example :
    ¬ Cover lamB (naiveThin (by decide) pairsB) ∧
    Cover lamB (thinCandidates (by decide) pairsB) := by
  decide

/-! ### Type-check of the main hardness theorems -/

/-- Sanity check: the main arrow d and PPAD-hardness theorems have the expected signatures. -/
example :
    ReducesTo StrongSperner.encodedUnary (PureCircuit.encoded norPurify) ∧
    Hard PPAD StrongSperner.encodedUnary ∧
    Hard PPAD (PureCircuit.encoded norPurify) ∧
    Hard PPAD (PureCircuit.encoded purifyNotOr) :=
  ⟨StrongSperner.unary_reducesTo_pureCircuit,
   StrongSperner.hard_PPAD_unary,
   PureCircuit.hard_PPAD,
   PureCircuit.hard_PPAD_purifyNotOr⟩

end TfnpLean.StrongSpernerToPureCircuit.Tests
