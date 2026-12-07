/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.PPAD
public import TfnpLean.GridLinesEncoded
public import TfnpLean.Results.EndOfLineToGridLines
public import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
public import CslibFrontier.Foundations.Data.BitString.List.LowBits

/-!
# From End-of-Line to lines on a grid: the reduction in polynomial time

The reduction of `TfnpLean.Results.EndOfLineToGridLines` on encoded inputs, with both maps
polynomial-time computable: the first step of the hardness chain from End-of-Line to
Pure-Circuit [DFHM24, Remark 3, p. 11], taken by Chen and Deng with the problem RLEAFD
[CD06, Section 4, pp. 6 to 7].

The forward map sends an End-of-Line input on `n` bits, two circuit codes, to a pair of
circuits on `(n + 2) + (n + 2)` bits that compute the two candidates of the drawing. The
back-map drops the two lowest bits of the first coordinate of a solution.

## Main definitions

* `EndOfLine.evalNat`: a circuit code as a map on numbers.
* `EndOfLine.codeOut`, `EndOfLine.codeInn`: the lines of an input, read from its code.
* `EndOfLine.succBits`, `EndOfLine.predBits`: the two candidates of the drawing as maps
  on bit strings, computed from the code of an input.
* `EndOfLine.succCircuit`, `EndOfLine.predCircuit`: circuits for these two maps.
* `EndOfLine.toGridLinesInstance`: the forward map.
* `EndOfLine.toGridLines`: the reduction.

## Main statements

* `EndOfLine.polyTime_succBits`, `EndOfLine.polyTime_predBits`: the two candidates are
  polynomial-time computable from the code of an input and the bits of a point.
* `EndOfLine.isDrawing_circuits`: the two circuits compute the candidates of the drawing.
* `EndOfLine.reducesTo_gridLines`: End-of-Line reduces to lines on a grid.

## Implementation notes

The two circuits are not written down gate by gate. A candidate of the drawing is a
polynomial-time function of the code of the input and the bits of a point: evaluate the
two circuits of the input (cslib-frontier's `evalCircuitOutputs`), read the rule table,
add or subtract one. For a function of this kind cslib-frontier's compilation theorem
`Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily` gives circuits whose codes are
polynomial-time computable from the first argument. `succCircuit` and `predCircuit` are
chosen from that theorem, so the forward map is noncomputable and no bound on the number
of gates is stated (`docs/DESIGN.md`, D33).

The rule tables return an `Option Dir`. For the running time they are read through
`dirCode`, a number from `0` to `4`, so that a table is a nest of `if` on comparisons of
numbers.

## References

* [A. Deligkas, J. Fearnley, A. Hollender, T. Melissourgos, *Pure-Circuit: Tight
  Inapproximability for PPAD*, J. ACM 71(5), 2024, Remark 3][DFHM24]
* [X. Chen, X. Deng, *On the complexity of 2D discrete fixed point problem*, ECCC
  TR06-037, 2006, Section 4, pp. 6 to 7][CD06]
-/

@[expose] public section

namespace TfnpLean.EndOfLine

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity (CircuitCode evalCircuitOutputs evalCircuitOutputs_code)
open Turing.MultiTapeTM ComputableInPolyTime
open GridDrawing GridLines

variable {n : ℕ}

/-! ### Circuits on numbers -/

/-- The number a circuit code sends the number `u` to, on `n` input bits, lowest bit
first. -/
def evalNat (n : ℕ) (c : CircuitCode) (u : ℕ) : ℕ :=
  lsbValue (evalCircuitOutputs c (lowBits n u))

theorem vertexNat_eq_lsbValue (v : Vertex n) : vertexNat v = lsbValue (List.ofFn v) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_lsbValue]
  by_cases hi : i < n
  · rw [vertexNat, Nat.testBit_ofBits_lt v i hi]
    simp [hi]
  · have hlt : vertexNat v < 2 ^ i :=
      (vertexNat_lt v).trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 hi))
    rw [Nat.testBit_lt_two_pow hlt]
    simp [hi]

/-- On the code of a circuit, `evalNat` is the function of the circuit on numbers. -/
theorem evalNat_code (C : BoolCircuit n) : evalNat n C.code = natFn C.fn := by
  funext u
  rw [evalNat, lowBits_eq_ofFn]
  exact (congrArg lsbValue (evalCircuitOutputs_code C (natVertex n u))).trans
    (vertexNat_eq_lsbValue _).symm

/-! ### The two maps on bit strings -/

/-- The direction of a table entry as a number: `0` for no edge, then east, west, north,
south. -/
def dirCode : Option Dir → ℕ
  | none => 0
  | some .east => 1
  | some .west => 2
  | some .north => 3
  | some .south => 4

theorem dirCode_none : dirCode none = 0 := rfl

theorem dirCode_east : dirCode (some .east) = 1 := rfl

theorem dirCode_west : dirCode (some .west) = 2 := rfl

theorem dirCode_north : dirCode (some .north) = 3 := rfl

theorem dirCode_south : dirCode (some .south) = 4 := rfl

theorem succ_fst (out inn : ℕ → ℕ) (p : ℕ × ℕ) : (succ out inn p).1 =
    if dirCode (outDir out inn p) = 1 then p.1 + 1
    else if dirCode (outDir out inn p) = 2 then p.1 - 1 else p.1 := by
  unfold succ
  cases outDir out inn p with
  | none => rfl
  | some d => cases d <;> rfl

theorem succ_snd (out inn : ℕ → ℕ) (p : ℕ × ℕ) : (succ out inn p).2 =
    if dirCode (outDir out inn p) = 3 then p.2 + 1
    else if dirCode (outDir out inn p) = 4 then p.2 - 1 else p.2 := by
  unfold succ
  cases outDir out inn p with
  | none => rfl
  | some d => cases d <;> rfl

theorem pred_fst (out inn : ℕ → ℕ) (p : ℕ × ℕ) : (pred out inn p).1 =
    if dirCode (inDir out inn p) = 1 then p.1 - 1
    else if dirCode (inDir out inn p) = 2 then p.1 + 1 else p.1 := by
  unfold pred
  cases inDir out inn p with
  | none => rfl
  | some d => cases d <;> rfl

theorem pred_snd (out inn : ℕ → ℕ) (p : ℕ × ℕ) : (pred out inn p).2 =
    if dirCode (inDir out inn p) = 3 then p.2 - 1
    else if dirCode (inDir out inn p) = 4 then p.2 + 1 else p.2 := by
  unfold pred
  cases inDir out inn p with
  | none => rfl
  | some d => cases d <;> rfl

/-- Where the line leaves a vertex, for an input given by its code `(n, P, S)`. -/
def codeOut (c : ℕ × CircuitCode × CircuitCode) : ℕ → ℕ :=
  line (2 ^ c.1) (evalNat c.1 c.2.2) (evalNat c.1 c.2.1)

/-- Where the line enters a vertex from, for an input given by its code `(n, P, S)`. -/
def codeInn (c : ℕ × CircuitCode × CircuitCode) : ℕ → ℕ :=
  line (2 ^ c.1) (evalNat c.1 c.2.1) (evalNat c.1 c.2.2)

theorem codeOut_toCode (x : Σ n, Instance n) :
    codeOut (toCode x) = outLine x.2.S.fn x.2.P.fn := by
  simp only [codeOut, toCode, evalNat_code, outLine]

theorem codeInn_toCode (x : Σ n, Instance n) :
    codeInn (toCode x) = innLine x.2.S.fn x.2.P.fn := by
  simp only [codeInn, toCode, evalNat_code, innLine]

/-- The pair of numbers that `m + m` bits stand for. -/
def bitsCoords (m : ℕ) (w : List Bool) : ℕ × ℕ := (lsbValue (w.take m), lsbValue (w.drop m))

/-- A pair of numbers as `m + m` bits. -/
def coordsBits (m : ℕ) (r : ℕ × ℕ) : List Bool := lowBits m r.1 ++ lowBits m r.2

/-- The successor candidate of the drawing on bit strings: the input is the code of an
End-of-Line input and the bits of a point. -/
def succBits (q : (ℕ × CircuitCode × CircuitCode) × List Bool) : List Bool :=
  coordsBits (q.1.1 + 2) (succ (codeOut q.1) (codeInn q.1) (bitsCoords (q.1.1 + 2) q.2))

/-- The predecessor candidate of the drawing on bit strings. -/
def predBits (q : (ℕ × CircuitCode × CircuitCode) × List Bool) : List Bool :=
  coordsBits (q.1.1 + 2) (pred (codeOut q.1) (codeInn q.1) (bitsCoords (q.1.1 + 2) q.2))

/-! ### Polynomial time -/

section PolyTime

variable {α : Type} {enc : α ↪ List Bool}

private theorem polyTime_lsbValue {bits : α → List Bool}
    (hbits : ComputableInPolyTime bits enc encBits) :
    ComputableInPolyTime (fun a => lsbValue (bits a)) enc encNat :=
  (ComputableInPolyTime.bitsToNat.comp hbits).of_enc_eq fun _ => by
    simp only [Function.comp_apply, ofBits_eq_lsbValue]

private theorem polyTime_evalNat {n : α → ℕ} {code : α → CircuitCode} {u : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hcode : ComputableInPolyTime code enc Boolean.encCode)
    (hu : ComputableInPolyTime u enc encNat) :
    ComputableInPolyTime (fun a => evalNat (n a) (code a) (u a)) enc encNat :=
  polyTime_lsbValue (Cslib.Complexity.computableInPolyTime_evalCircuitOutputs hcode
    (ComputableInPolyTime.bitsLow hn hu))

attribute [local fun_prop]
  ComputableInPolyTime.binary_add' ComputableInPolyTime.binary_sub'
  ComputableInPolyTime.binary_mul' ComputableInPolyTime.binary_pow'
  ComputableInPolyTime.binary_mod' polyTime_lsbValue polyTime_evalNat

private theorem polyTime_line {n : α → ℕ} {f g : α → CircuitCode} {u : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hf : ComputableInPolyTime f enc Boolean.encCode)
    (hg : ComputableInPolyTime g enc Boolean.encCode)
    (hu : ComputableInPolyTime u enc encNat) :
    ComputableInPolyTime
      (fun a => line (2 ^ n a) (evalNat (n a) (f a)) (evalNat (n a) (g a)) (u a))
      enc encNat := by
  unfold line
  fun_prop

private theorem polyTime_dirCode_outRule {X Y a' b x y : α → ℕ}
    (hX : ComputableInPolyTime X enc encNat) (hY : ComputableInPolyTime Y enc encNat)
    (ha : ComputableInPolyTime a' enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hx : ComputableInPolyTime x enc encNat) (hy : ComputableInPolyTime y enc encNat) :
    ComputableInPolyTime
      (fun a => dirCode (outRule (X a) (Y a) (a' a) (b a) (x a) (y a))) enc encNat := by
  simp only [outRule, apply_ite dirCode, dirCode_none, dirCode_east, dirCode_west, dirCode_north,
    dirCode_south]
  fun_prop

private theorem polyTime_dirCode_inRule {X Y a' b x y : α → ℕ}
    (hX : ComputableInPolyTime X enc encNat) (hY : ComputableInPolyTime Y enc encNat)
    (ha : ComputableInPolyTime a' enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hx : ComputableInPolyTime x enc encNat) (hy : ComputableInPolyTime y enc encNat) :
    ComputableInPolyTime
      (fun a => dirCode (inRule (X a) (Y a) (a' a) (b a) (x a) (y a))) enc encNat := by
  simp only [inRule, apply_ite dirCode, dirCode_none, dirCode_east, dirCode_west, dirCode_north,
    dirCode_south]
  fun_prop

attribute [local fun_prop] polyTime_line polyTime_dirCode_outRule polyTime_dirCode_inRule

theorem polyTime_succBits :
    ComputableInPolyTime succBits (encPair EndOfLine.encCode encBits) encBits := by
  unfold succBits coordsBits bitsCoords
  simp only [succ_fst, succ_snd, outDir, codeOut, codeInn]
  fun_prop

theorem polyTime_predBits :
    ComputableInPolyTime predBits (encPair EndOfLine.encCode encBits) encBits := by
  unfold predBits coordsBits bitsCoords
  simp only [pred_fst, pred_snd, inDir, codeOut, codeInn]
  fun_prop

end PolyTime

/-! ### Bit strings and points -/

section Bits

variable {m : ℕ}

theorem ofFn_pointBits (u : Point m) : List.ofFn (pointBits u) = coordsBits m (coords u) := by
  simp only [pointBits, List.ofFn_fin_append, coordsBits, lowBits_eq_ofFn, coords]

theorem bitsCoords_coordsBits {r : ℕ × ℕ} (h1 : r.1 < 2 ^ m) (h2 : r.2 < 2 ^ m) :
    bitsCoords m (coordsBits m r) = r := by
  simp only [bitsCoords, coordsBits, List.take_left' (length_lowBits m r.1),
    List.drop_left' (length_lowBits m r.1), lsbValue_lowBits h1, lsbValue_lowBits h2]

/-- A circuit whose output bits on the bits of `u` are the bits of the pair `r` maps `u`
to the point with the coordinates `r`. -/
theorem coords_pointFn {C : BoolCircuit (m + m)} {u : Point m} {r : ℕ × ℕ}
    (h1 : r.1 < 2 ^ m) (h2 : r.2 < 2 ^ m)
    (hC : ∀ j : Fin (m + m), C.fn (pointBits u) j = (coordsBits m r).getD j.val false) :
    coords (pointFn C u) = r := by
  have hb1 : (fun i : Fin m => C.fn (pointBits u) (Fin.castAdd m i)) =
      fun i : Fin m => r.1.testBit i := by
    funext i
    rw [hC]
    simp [coordsBits, lowBits, List.getD_eq_getElem?_getD, List.getElem?_append_left]
  have hb2 : (fun i : Fin m => C.fn (pointBits u) (Fin.natAdd m i)) =
      fun i : Fin m => r.2.testBit i := by
    funext i
    rw [hC]
    simp [coordsBits, lowBits, List.getD_eq_getElem?_getD]
  refine Prod.ext ?_ ?_
  · change Nat.ofBits (fun i : Fin m => C.fn (pointBits u) (Fin.castAdd m i)) = r.1
    rw [hb1, Nat.ofBits_testBit, Nat.mod_eq_of_lt h1]
  · change Nat.ofBits (fun i : Fin m => C.fn (pointBits u) (Fin.natAdd m i)) = r.2
    rw [hb2, Nat.ofBits_testBit, Nat.mod_eq_of_lt h2]

end Bits

/-! ### The circuits -/

/-- The two maps on bit strings are computed by circuits, and the codes of the circuits
are computed from the code of the input in polynomial time. -/
theorem exists_drawingCircuits :
    ∃ Sc Pc : (c : ℕ × CircuitCode × CircuitCode) → BoolCircuit ((c.1 + 2) + (c.1 + 2)),
      ComputableInPolyTime (fun c => (Sc c).code) EndOfLine.encCode Boolean.encCode ∧
      ComputableInPolyTime (fun c => (Pc c).code) EndOfLine.encCode Boolean.encCode ∧
      (∀ c v j, (Sc c).fn v j = (succBits (c, List.ofFn v)).getD j.val false) ∧
      (∀ c v j, (Pc c).fn v j = (predBits (c, List.ofFn v)).getD j.val false) := by
  have hw : ComputableInPolyTime
      (fun c : ℕ × CircuitCode × CircuitCode => (c.1 + 2) + (c.1 + 2))
      EndOfLine.encCode encUnary := by
    fun_prop
  obtain ⟨Sc, hSc, hScSem⟩ :=
    Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily hw hw polyTime_succBits
  obtain ⟨Pc, hPc, hPcSem⟩ :=
    Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily hw hw polyTime_predBits
  exact ⟨Sc, Pc, hSc, hPc, hScSem, hPcSem⟩

/-- The successor circuit `S'` of the reduction, for an input given by its code. -/
noncomputable def succCircuit (c : ℕ × CircuitCode × CircuitCode) :
    BoolCircuit ((c.1 + 2) + (c.1 + 2)) :=
  exists_drawingCircuits.choose c

/-- The predecessor circuit `P'` of the reduction, for an input given by its code. -/
noncomputable def predCircuit (c : ℕ × CircuitCode × CircuitCode) :
    BoolCircuit ((c.1 + 2) + (c.1 + 2)) :=
  exists_drawingCircuits.choose_spec.choose c

theorem polyTime_succCircuit :
    ComputableInPolyTime (fun c => (succCircuit c).code) EndOfLine.encCode Boolean.encCode :=
  exists_drawingCircuits.choose_spec.choose_spec.1

theorem polyTime_predCircuit :
    ComputableInPolyTime (fun c => (predCircuit c).code) EndOfLine.encCode Boolean.encCode :=
  exists_drawingCircuits.choose_spec.choose_spec.2.1

theorem succCircuit_fn (c : ℕ × CircuitCode × CircuitCode)
    (v : Vertex ((c.1 + 2) + (c.1 + 2))) (j : Fin ((c.1 + 2) + (c.1 + 2))) :
    (succCircuit c).fn v j = (succBits (c, List.ofFn v)).getD j.val false :=
  exists_drawingCircuits.choose_spec.choose_spec.2.2.1 c v j

theorem predCircuit_fn (c : ℕ × CircuitCode × CircuitCode)
    (v : Vertex ((c.1 + 2) + (c.1 + 2))) (j : Fin ((c.1 + 2) + (c.1 + 2))) :
    (predCircuit c).fn v j = (predBits (c, List.ofFn v)).getD j.val false :=
  exists_drawingCircuits.choose_spec.choose_spec.2.2.2 c v j

/-- The successor circuit computes the successor candidate of the drawing of the lines
that the code describes, as long as these stay below `2^n`. -/
theorem coords_pointFn_succCircuit (c : ℕ × CircuitCode × CircuitCode)
    (hout : ∀ z < 2 ^ c.1, codeOut c z < 2 ^ c.1) (u : Point (c.1 + 2)) :
    coords (pointFn (succCircuit c) u) = succ (codeOut c) (codeInn c) (coords u) := by
  have h4 : 2 ^ (c.1 + 2) = 4 * 2 ^ c.1 := by rw [pow_succ, pow_succ]; omega
  have hlt := succ_lt (out := codeOut c) (inn := codeInn c) hout (p := coords u)
    (h4 ▸ u.1.isLt) (h4 ▸ u.2.isLt)
  rw [← h4] at hlt
  refine coords_pointFn hlt.1 hlt.2 fun j => ?_
  rw [succCircuit_fn, ofFn_pointBits]
  simp only [succBits, bitsCoords_coordsBits (r := coords u) u.1.isLt u.2.isLt]

/-- The predecessor circuit computes the predecessor candidate of the drawing. -/
theorem coords_pointFn_predCircuit (c : ℕ × CircuitCode × CircuitCode)
    (hinn : ∀ z < 2 ^ c.1, codeInn c z < 2 ^ c.1) (u : Point (c.1 + 2)) :
    coords (pointFn (predCircuit c) u) = pred (codeOut c) (codeInn c) (coords u) := by
  have h4 : 2 ^ (c.1 + 2) = 4 * 2 ^ c.1 := by rw [pow_succ, pow_succ]; omega
  have hlt := pred_lt (out := codeOut c) (inn := codeInn c) hinn (p := coords u)
    (h4 ▸ u.1.isLt) (h4 ▸ u.2.isLt)
  rw [← h4] at hlt
  refine coords_pointFn hlt.1 hlt.2 fun j => ?_
  rw [predCircuit_fn, ofFn_pointBits]
  simp only [predBits, bitsCoords_coordsBits (r := coords u) u.1.isLt u.2.isLt]

/-- The two circuits compute the two candidates of the drawing of the input. -/
theorem isDrawing_circuits (x : Σ n, Instance n) :
    IsDrawing (outLine x.2.S.fn x.2.P.fn) (innLine x.2.S.fn x.2.P.fn)
      (pointFn (succCircuit (toCode x))) (pointFn (predCircuit (toCode x))) := by
  have hS := codeOut_toCode x
  have hI := codeInn_toCode x
  constructor
  · intro u
    have h := coords_pointFn_succCircuit (toCode x)
      (fun z hz => by rw [hS]; exact line_lt (natFn_lt _) hz) u
    rwa [hS, hI] at h
  · intro u
    have h := coords_pointFn_predCircuit (toCode x)
      (fun z hz => by rw [hI]; exact line_lt (natFn_lt _) hz) u
    rwa [hS, hI] at h

/-! ### The reduction -/

/-- The forward map: the two circuits of the drawing, on the grid of side `2^(n+2)`. -/
noncomputable def toGridLinesInstance (x : Σ n, Instance n) : Σ m, GridLines.Instance m :=
  ⟨x.1 + 2,
    { S := succCircuit (toCode x)
      P := predCircuit (toCode x)
      start := (isDrawing_circuits x).start (isLines_outLine_innLine x.2.source.1) }⟩

/-- The back-map on bit strings: drop the two lowest bits of the first coordinate and keep
the next `n` bits. -/
theorem take_drop_coordsBits (n : ℕ) (r : ℕ × ℕ) :
    ((coordsBits (n + 2) r).drop 2).take n = List.ofFn (natVertex n (r.1 / 4)) := by
  refine List.ext_getElem ?_ fun i h1 h2 => ?_
  · simp only [coordsBits, List.length_take, List.length_drop, List.length_append,
      length_lowBits, List.length_ofFn]
    omega
  · have hi : i < n := by simpa using h2
    have h4 : r.1 / 4 = r.1 / 2 ^ 2 := rfl
    simp [coordsBits, lowBits, natVertex, List.getElem_append_left, hi, h4,
      Nat.testBit_div_two_pow, Nat.add_comm]

/-- The back-map on the bits of a point. -/
theorem take_drop_ofFn_pointBits (u : Point (n + 2)) :
    ((List.ofFn (pointBits u)).drop 2).take n = List.ofFn (back u) := by
  rw [ofFn_pointBits]
  exact take_drop_coordsBits n (coords u)

/-- End-of-Line reduces to lines on a grid in polynomial time [CD06, Section 4]: the
forward map draws the graph of the input on the grid of side `2^(n+2)`, the back-map drops
the two lowest bits of the first coordinate of a solution. -/
noncomputable def toGridLines : PolyTimeReduction EndOfLine.encoded GridLines.encoded where
  f := toGridLinesInstance
  g _ u := back u
  correct x _ hu := isSolution_back x.2.source.1 x.2.source.2 (isDrawing_circuits x) hu
  f_polyTime := by
    have hS := polyTime_succCircuit
    have hP := polyTime_predCircuit
    have h : ComputableInPolyTime
        (fun c : ℕ × CircuitCode × CircuitCode =>
          (c.1 + 2, (predCircuit c).code, (succCircuit c).code))
        EndOfLine.encCode GridLines.encCode := by
      fun_prop
    exact computableInPolyTime_of_enc_eq toCode h (fun _ => rfl) (fun _ => rfl)
  g_polyTime := by
    refine ⟨fun q => (q.2.drop 2).take q.1.1, ?_, fun _ u => take_drop_ofFn_pointBits u⟩
    have h : ComputableInPolyTime
        (fun q : (ℕ × CircuitCode × CircuitCode) × List Bool => (q.2.drop 2).take q.1.1)
        (encPair EndOfLine.encCode encBits) encBits := by
      fun_prop
    exact computableInPolyTime_of_enc_eq (fun q => (toCode q.1, q.2)) h (fun _ => rfl)
      (fun _ => rfl)

/-- End-of-Line reduces to lines on a grid: the first step of the hardness chain
[DFHM24, Remark 3, p. 11]. -/
theorem reducesTo_gridLines : ReducesTo EndOfLine.encoded GridLines.encoded :=
  ⟨toGridLines⟩

end TfnpLean.EndOfLine
