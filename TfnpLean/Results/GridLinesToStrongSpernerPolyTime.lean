/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.GridLinesEncoded
public import TfnpLean.StrongSpernerEncoded
public import TfnpLean.Results.GridLinesToStrongSperner
public import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
public import CslibFrontier.Foundations.Data.BitString.List.LowBits

/-!
# From lines on a grid to StrongSperner in two dimensions: polynomial time

The reduction of `TfnpLean.Results.GridLinesToStrongSperner` on encoded inputs, with both
maps polynomial-time computable: the second step of the hardness chain from End-of-Line to
Pure-Circuit [DFHM24, Remark 3, p. 11], replacing Chen and Deng's three-colour painting
[CD06, Section 5] by a three-lane painting for StrongSperner with `N = 2`.

The forward map sends a `GridLines` input on `2m` bits (a grid of side `2^m`) to the side
length `M = 4 · 2^m + 2` (in binary) together with a Boolean circuit on `2(m + 3)` input
bits and `2` output bits computing the three-lane labelling. The back-map decodes the two
points of a StrongSperner candidate from `encList (encList encNat)`, picks the point with
both coordinates congruent to `3` modulo `4` (falling back to the second point), divides
both coordinates by `4`, and writes them as `m + m` bits.

## Main definitions

* `GridLines.evalGrid`: evaluating a `GridLines` circuit code on a pair of numbers.
* `GridLines.codeOutDir`, `GridLines.codeInDir`: the outgoing and incoming edge directions
  of a `GridLines` input read from its code.
* `GridLines.labelBits`: the three-lane labelling as a map on bit strings.
* `GridLines.labelCircuit`: the Boolean circuit computing the three-lane labelling, obtained
  from cslib-frontier's uniform circuit compilation theorem.
* `GridLines.toStrongSpernerTwoDimInstance`: the forward map.
* `GridLines.toStrongSpernerTwoDim`: the polynomial-time reduction.

## Main statements

* `GridLines.width_threeLaneSide`: `StrongSperner.width (4 * 2 ^ m + 2) = m + 3`.
* `GridLines.polyTime_labelBits`: the three-lane labelling is polynomial-time computable
  from the code of a `GridLines` input and the bits of a point.
* `GridLines.reducesTo_strongSpernerTwoDim`: lines on a grid reduce to StrongSperner with
  `N = 2` and `M` in binary.

## Implementation notes

As in arrow a (`TfnpLean.Results.EndOfLineToGridLinesPolyTime`, D33), the labelling circuit
is obtained from cslib-frontier's compilation theorem
`Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily` rather than wired gate by gate,
so the forward map is noncomputable and no gate bound is stated.

The back-map does not evaluate any circuit: it decodes the candidate list via
`Turing.MultiTapeTM.Decoder.nat.list.list`, selects the point with `x % 4 = 3 ∧ y % 4 = 3`,
divides by `4`, and emits `lowBits m`.

## References

* [A. Deligkas, J. Fearnley, A. Hollender, T. Melissourgos, *Pure-Circuit: Tight
  Inapproximability for PPAD*, J. ACM 71(5), 2024, Definition 2 and Remark 3][DFHM24]
* [X. Chen, X. Deng, *On the complexity of 2D discrete fixed point problem*, ECCC
  TR06-037, 2006, Section 5][CD06]
-/

@[expose] public section

namespace TfnpLean.GridLines

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity (CircuitCode evalCircuitOutputs evalCircuitOutputs_code)
open Turing.MultiTapeTM ComputableInPolyTime
open ThreeLane

variable {m : ℕ}

/-! ### Bit width and coordinates of StrongSperner points -/

/-- The coordinate bit width of `M = 4 · 2^m + 2` is `m + 3` for every `m`. -/
theorem width_threeLaneSide (m : ℕ) : StrongSperner.width (4 * 2 ^ m + 2) = m + 3 := by
  unfold StrongSperner.width
  refine le_antisymm ?_ ?_
  · rw [Nat.clog_le_iff_le_pow one_lt_two]
    have hpos : 1 ≤ 2 ^ m := Nat.two_pow_pos m
    have hpow : 2 ^ (m + 3) = 8 * 2 ^ m := by rw [pow_succ, pow_succ, pow_succ]; omega
    omega
  · by_contra hlt
    have hle : Nat.clog 2 (4 * 2 ^ m + 2) ≤ m + 2 := by omega
    have hpow : 4 * 2 ^ m + 2 ≤ 2 ^ (m + 2) := (Nat.clog_le_iff_le_pow one_lt_two).1 hle
    have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_succ, pow_succ]; omega
    omega

/-- Reading `w + w` bits as a pair of numbers, lowest bit first. -/
def ssBitsCoords (w : ℕ) (bits : List Bool) : ℕ × ℕ :=
  (lsbValue (bits.take w), lsbValue (bits.drop w))

/-- Writing a pair of numbers as `w + w` bits, lowest bit first. -/
def ssCoordsBits (w : ℕ) (p : ℕ × ℕ) : List Bool :=
  lowBits w p.1 ++ lowBits w p.2

theorem ssBitsCoords_ssCoordsBits {w : ℕ} {p : ℕ × ℕ} (h1 : p.1 < 2 ^ w) (h2 : p.2 < 2 ^ w) :
    ssBitsCoords w (ssCoordsBits w p) = p := by
  simp only [ssBitsCoords, ssCoordsBits, List.take_left' (length_lowBits w p.1),
    List.drop_left' (length_lowBits w p.1), lsbValue_lowBits h1, lsbValue_lowBits h2]

/-- The bit list of a `2`-dimensional StrongSperner point is the concatenation of the
`width M` low bits of its two coordinates. -/
theorem ofFn_strongSperner_pointBits {M : ℕ} (x : StrongSperner.Point 2 M) :
    List.ofFn (StrongSperner.pointBits x) =
      ssCoordsBits (StrongSperner.width M) ((x 0).val, (x 1).val) := by
  let w := StrongSperner.width M
  refine List.ext_getElem ?_ fun k hk1 hk2 => ?_
  · simp only [List.length_ofFn, ssCoordsBits, List.length_append, length_lowBits]
    omega
  · have hk : k < 2 * w := by simpa [List.length_ofFn] using hk1
    simp only [List.getElem_ofFn, StrongSperner.pointBits, ssCoordsBits]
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

/-! ### Evaluating `GridLines` circuits on numbers -/

/-- Evaluate a `GridLines` circuit code on a pair of numbers `u = (ux, uy)` (each on `m`
bits, lowest bit first) and read the `m + m` output bits back as a pair of numbers. -/
def evalGrid (m : ℕ) (code : CircuitCode) (u : ℕ × ℕ) : ℕ × ℕ :=
  let out := evalCircuitOutputs code (lowBits m u.1 ++ lowBits m u.2)
  (lsbValue (out.take m), lsbValue (out.drop m))

theorem ofFn_grid_pointBits (u : Point m) :
    List.ofFn (pointBits u) = lowBits m u.1.val ++ lowBits m u.2.val := by
  simp only [pointBits, List.ofFn_fin_append, lowBits_eq_ofFn]

private theorem ofBits_eq_lsbValue_ofFn (f : Fin m → Bool) :
    Nat.ofBits f = lsbValue (List.ofFn f) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_lsbValue]
  by_cases hi : i < m
  · rw [Nat.testBit_ofBits_lt f i hi]
    simp [hi]
  · have hlt : Nat.ofBits f < 2 ^ i :=
      (Nat.ofBits_lt_two_pow f).trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 hi))
    rw [Nat.testBit_lt_two_pow hlt]
    simp [hi]

theorem evalGrid_code (C : EndOfLine.BoolCircuit (m + m)) (u : Point m) :
    evalGrid m C.code (u.1.val, u.2.val) = ((pointFn C u).1.val, (pointFn C u).2.val) := by
  dsimp only [evalGrid, pointFn, bitsPoint]
  rw [← ofFn_grid_pointBits u, evalCircuitOutputs_code C (pointBits u)]
  set v := C.fn (pointBits u)
  have htake : (List.ofFn v).take m = List.ofFn (fun i : Fin m => v (Fin.castAdd m i)) := by
    refine List.ext_getElem ?_ fun i h1 h2 => ?_
    · simp only [List.length_take, List.length_ofFn]; omega
    · simp [List.getElem_take]
  have hdrop : (List.ofFn v).drop m = List.ofFn (fun i : Fin m => v (Fin.natAdd m i)) := by
    refine List.ext_getElem ?_ fun i h1 h2 => ?_
    · simp only [List.length_drop, List.length_ofFn]; omega
    · simp [List.getElem_drop, Fin.natAdd]
  change (lsbValue ((List.ofFn v).take m), lsbValue ((List.ofFn v).drop m)) = _
  rw [htake, hdrop, ← ofBits_eq_lsbValue_ofFn, ← ofBits_eq_lsbValue_ofFn]

/-! ### Edge directions and packed road codes from a circuit code -/

/-- Unit-step check on pairs of natural numbers. -/
def isStepNat (u v : ℕ × ℕ) : Bool :=
  (v.1 == u.1 + 1 && v.2 == u.2) || (u.1 == v.1 + 1 && v.2 == u.2) ||
  (v.1 == u.1 && v.2 == u.2 + 1) || (v.1 == u.1 && u.2 == v.2 + 1)

theorem isStepNat_iff {u v : Point m} :
    isStepNat (u.1.val, u.2.val) (v.1.val, v.2.val) = true ↔ IsStep u v := by
  unfold isStepNat IsStep directions
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  omega

/-- Whether `(u, v)` is an edge of the `GridLines` graph represented by `c = (m, P, S)`. -/
def codeEdge (c : ℕ × CircuitCode × CircuitCode) (u v : ℕ × ℕ) : Bool :=
  let K := 2 ^ c.1
  let su := evalGrid c.1 c.2.2 u
  let pv := evalGrid c.1 c.2.1 v
  let sv := evalGrid c.1 c.2.2 v
  let pu := evalGrid c.1 c.2.1 u
  decide (u.1 < K) && decide (u.2 < K) && decide (v.1 < K) && decide (v.2 < K) &&
  isStepNat u v &&
  (su.1 == v.1) && (su.2 == v.2) && (pv.1 == u.1) && (pv.2 == u.2) &&
  !((sv.1 == u.1) && (sv.2 == u.2) && (pu.1 == v.1) && (pu.2 == v.2))

/-- Outgoing edge direction at `u` read from `c = (m, P, S)`. -/
def codeOutDir (c : ℕ × CircuitCode × CircuitCode) (u : ℕ × ℕ) : Option Dir :=
  let v := evalGrid c.1 c.2.2 u
  if codeEdge c u v then stepDir u v else none

/-- Incoming edge travel direction at `u` read from `c = (m, P, S)`. -/
def codeInDir (c : ℕ × CircuitCode × CircuitCode) (u : ℕ × ℕ) : Option Dir :=
  let w := evalGrid c.1 c.2.1 u
  if codeEdge c w u then stepDir w u else none

theorem codeEdge_toCode (x : Σ m, Instance m) (u v : Point x.1) :
    codeEdge (toCode x) (u.1.val, u.2.val) (v.1.val, v.2.val) = true ↔
      Edge (pointFn x.2.S) (pointFn x.2.P) u v := by
  unfold codeEdge toCode Edge
  dsimp only
  rw [evalGrid_code x.2.S u, evalGrid_code x.2.P v, evalGrid_code x.2.S v, evalGrid_code x.2.P u,
    Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    isStepNat_iff]
  simp only [u.1.isLt, u.2.isLt, v.1.isLt, v.2.isLt, decide_true, true_and, beq_iff_eq,
    Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  have hpeq : ∀ a b : Point x.1, (a.1.val = b.1.val ∧ a.2.val = b.2.val) ↔ a = b := fun a b =>
    ⟨fun ⟨h1, h2⟩ => Prod.ext (Fin.ext h1) (Fin.ext h2),
     fun h => ⟨congrArg (fun p => p.1.val) h, congrArg (fun p => p.2.val) h⟩⟩
  constructor
  · rintro ⟨⟨⟨⟨⟨hstep, hsu1⟩, hsu2⟩, hpv1⟩, hpv2⟩, hanti⟩
    refine ⟨⟨(hpeq _ _).1 ⟨hsu1, hsu2⟩, (hpeq _ _).1 ⟨hpv1, hpv2⟩⟩, hstep, fun ⟨h1, h2⟩ => ?_⟩
    have ⟨h1a, h1b⟩ := (hpeq _ _).2 h1
    have ⟨h2a, h2b⟩ := (hpeq _ _).2 h2
    rcases hanti with ((h | h) | h) | h <;> exact h (by assumption)
  · rintro ⟨⟨hsu, hpv⟩, hstep, hanti⟩
    have ⟨hsu1, hsu2⟩ := (hpeq _ _).2 hsu
    have ⟨hpv1, hpv2⟩ := (hpeq _ _).2 hpv
    refine ⟨⟨⟨⟨⟨hstep, hsu1⟩, hsu2⟩, hpv1⟩, hpv2⟩, ?_⟩
    by_contra h
    push Not at h
    rcases h with ⟨⟨⟨h1a, h1b⟩, h2a⟩, h2b⟩
    exact hanti ⟨(hpeq _ _).1 ⟨h1a, h1b⟩, (hpeq _ _).1 ⟨h2a, h2b⟩⟩

theorem codeOutDir_toCode (x : Σ m, Instance m) :
    codeOutDir (toCode x) = outDirG (pointFn x.2.S) (pointFn x.2.P) := by
  funext u
  dsimp only [codeOutDir, outDirG]
  by_cases hu : u.1 < 2 ^ x.1 ∧ u.2 < 2 ^ x.1
  · simp only [hu, and_self, ↓reduceDIte]
    set u' : Point x.1 := (⟨u.1, hu.1⟩, ⟨u.2, hu.2⟩)
    have hev : evalGrid (toCode x).1 (toCode x).2.2 u =
        ((pointFn x.2.S u').1.val, (pointFn x.2.S u').2.val) :=
      evalGrid_code x.2.S u'
    rw [hev]
    have hE : codeEdge (toCode x) u ((pointFn x.2.S u').1.val, (pointFn x.2.S u').2.val) = true ↔
        Edge (pointFn x.2.S) (pointFn x.2.P) u' (pointFn x.2.S u') :=
      codeEdge_toCode x u' (pointFn x.2.S u')
    by_cases h1 : codeEdge (toCode x) u
        ((pointFn x.2.S u').1.val, (pointFn x.2.S u').2.val) = true
    · simp [h1, hE.1 h1]
    · have h2 : ¬ Edge (pointFn x.2.S) (pointFn x.2.P) u' (pointFn x.2.S u') :=
        fun h => h1 (hE.2 h)
      simp [h1, h2]
  · simp only [hu, ↓reduceDIte]
    have hf : codeEdge (toCode x) u (evalGrid (toCode x).1 (toCode x).2.2 u) = false := by
      unfold codeEdge toCode
      have : ¬ (u.1 < 2 ^ x.1 ∧ u.2 < 2 ^ x.1) := hu
      by_cases h1 : u.1 < 2 ^ x.1
      · have h2 : ¬ u.2 < 2 ^ x.1 := fun h => this ⟨h1, h⟩
        simp [h1, h2]
      · simp [h1]
    simp [hf]

theorem codeInDir_toCode (x : Σ m, Instance m) :
    codeInDir (toCode x) = inDirG (pointFn x.2.S) (pointFn x.2.P) := by
  funext u
  dsimp only [codeInDir, inDirG]
  by_cases hu : u.1 < 2 ^ x.1 ∧ u.2 < 2 ^ x.1
  · simp only [hu, and_self, ↓reduceDIte]
    set u' : Point x.1 := (⟨u.1, hu.1⟩, ⟨u.2, hu.2⟩)
    have hev : evalGrid (toCode x).1 (toCode x).2.1 u =
        ((pointFn x.2.P u').1.val, (pointFn x.2.P u').2.val) :=
      evalGrid_code x.2.P u'
    rw [hev]
    have hE : codeEdge (toCode x) ((pointFn x.2.P u').1.val, (pointFn x.2.P u').2.val) u = true ↔
        Edge (pointFn x.2.S) (pointFn x.2.P) (pointFn x.2.P u') u' :=
      codeEdge_toCode x (pointFn x.2.P u') u'
    by_cases h1 : codeEdge (toCode x) ((pointFn x.2.P u').1.val, (pointFn x.2.P u').2.val) u = true
    · simp [h1, hE.1 h1]
    · have h2 : ¬ Edge (pointFn x.2.S) (pointFn x.2.P) (pointFn x.2.P u') u' :=
        fun h => h1 (hE.2 h)
      simp [h1, h2]
  · simp only [hu, ↓reduceDIte]
    have hf : codeEdge (toCode x) (evalGrid (toCode x).1 (toCode x).2.1 u) u = false := by
      unfold codeEdge toCode
      have : ¬ (u.1 < 2 ^ x.1 ∧ u.2 < 2 ^ x.1) := hu
      by_cases h1 : u.1 < 2 ^ x.1
      · have h2 : ¬ u.2 < 2 ^ x.1 := fun h => this ⟨h1, h⟩
        simp [h1, h2]
      · simp [h1]
    simp [hf]

/-- The labelling of `c = (m, P, S)` on a bit string encoding a point of `[4 · 2^m + 2]²`:
returns `[l₀, l₁]`. -/
def labelBits (q : (ℕ × CircuitCode × CircuitCode) × List Bool) : List Bool :=
  let p := ssBitsCoords (q.1.1 + 3) q.2
  let l := label (codeInDir q.1) (codeOutDir q.1) p
  [l.1, l.2]

/-! ### Numeric codes of directions and road states for polynomial time -/

/-- Numeric code of an optional direction (`0`..`4`). -/
def dirCode : Option Dir → ℕ
  | none => 0
  | some .east => 1
  | some .west => 2
  | some .north => 3
  | some .south => 4

/-- Inverse of `dirCode` on `0`..`4`. -/
def unpackDir (k : ℕ) : Option Dir :=
  if k = 1 then some .east
  else if k = 2 then some .west
  else if k = 3 then some .north
  else if k = 4 then some .south
  else none

/-- Pack `Option (Option Dir × Option Dir)` into `{0, …, 25}`. -/
def roadPack : Option (Option Dir × Option Dir) → ℕ
  | none => 0
  | some (di, do_) => 1 + dirCode di * 5 + dirCode do_

/-- Evaluate a side-offset predicate on a packed road code (returning `false` outside
`1..25`). -/
def matchSide (pred : Option Dir × Option Dir → ℤ → ℤ → Bool) (dx dy : ℤ) (k : ℕ) : Bool :=
  if k = 0 ∨ 26 ≤ k then false
  else pred (unpackDir ((k - 1) / 5), unpackDir ((k - 1) % 5)) dx dy

theorem matchSide_roadPack (pred : Option Dir × Option Dir → ℤ → ℤ → Bool) (dx dy : ℤ)
    (r : Option (Option Dir × Option Dir)) :
    matchSide pred dx dy (roadPack r) =
      match r with
      | none => false
      | some info => pred info dx dy := by
  rcases r with _ | ⟨di, do_⟩
  · rfl
  · rcases di with _ | d₁ <;> rcases do_ with _ | d₂ <;>
      first | rfl | (cases d₁ <;> rfl) | (cases d₂ <;> rfl) | (cases d₁ <;> cases d₂ <;> rfl)

theorem isSome_eq_roadPack_ne_zero (r : Option (Option Dir × Option Dir)) :
    r.isSome = decide (roadPack r ≠ 0) := by
  rcases r with _ | ⟨di, do_⟩ <;> simp [roadPack]

theorem dirCode_stepDir (u v : ℕ × ℕ) :
    dirCode (stepDir u v) =
      if v.1 == u.1 + 1 && v.2 == u.2 then 1
      else if u.1 == v.1 + 1 && v.2 == u.2 then 2
      else if v.1 == u.1 && v.2 == u.2 + 1 then 3
      else if v.1 == u.1 && u.2 == v.2 + 1 then 4
      else 0 := by
  unfold stepDir
  simp only [Bool.and_eq_true, beq_iff_eq]
  split_ifs <;> rfl

theorem dirCode_codeOutDir (c : ℕ × CircuitCode × CircuitCode) (u : ℕ × ℕ) :
    dirCode (codeOutDir c u) =
      if codeEdge c u (evalGrid c.1 c.2.2 u) then dirCode (stepDir u (evalGrid c.1 c.2.2 u))
      else 0 := by
  dsimp only [codeOutDir]
  split_ifs <;> rfl

theorem dirCode_codeInDir (c : ℕ × CircuitCode × CircuitCode) (u : ℕ × ℕ) :
    dirCode (codeInDir c u) =
      if codeEdge c (evalGrid c.1 c.2.1 u) u then dirCode (stepDir (evalGrid c.1 c.2.1 u) u)
      else 0 := by
  dsimp only [codeInDir]
  split_ifs <;> rfl

theorem roadPack_feederRoad (q : ℕ × ℕ) :
    roadPack (feederRoad q) =
      if q.1 == 0 && q.2 == 0 then 4
      else if q.1 == 0 && q.2 == 1 then 19
      else if q.1 == 0 && q.2 == 2 then 19
      else if q.1 == 0 && q.2 == 3 then 17
      else if q.1 == 1 && q.2 == 3 then 7
      else if q.1 == 2 && q.2 == 3 then 7
      else 0 := by
  rcases q with ⟨qx, qy⟩
  rcases qx with _ | _ | _ | qx <;> rcases qy with _ | _ | _ | _ | qy <;> rfl

theorem roadPack_road (inG outG : ℕ × ℕ → Option Dir) (q : ℕ × ℕ) :
    roadPack (road inG outG q) =
      if decide (q.1 < 3) || decide (q.2 < 3) then roadPack (feederRoad q)
      else
        let ux := (q.1 - 3) / 4
        let rx := (q.1 - 3) % 4
        let uy := (q.2 - 3) / 4
        let ry := (q.2 - 3) % 4
        if rx == 0 && ry == 0 then
          if ux == 0 && uy == 0 then 6 + dirCode (outG (0, 0))
          else
            let di := dirCode (inG (ux, uy))
            let do_ := dirCode (outG (ux, uy))
            if di == 0 && do_ == 0 then 0 else 1 + di * 5 + do_
        else if ry == 0 then
          if dirCode (outG (ux, uy)) == 1 then 7
          else if dirCode (outG (ux + 1, uy)) == 2 then 13
          else 0
        else if rx == 0 then
          if dirCode (outG (ux, uy)) == 3 then 19
          else if dirCode (outG (ux, uy + 1)) == 4 then 25
          else 0
        else 0 := by
  have hdir : ∀ (o : Option Dir) (d : Dir), (o = some d) ↔ (dirCode o = dirCode (some d)) := by
    intro o d
    rcases o with _ | d'
    · cases d <;> simp [dirCode]
    · cases d' <;> cases d <;> simp [dirCode]
  have hnone : ∀ o : Option Dir, o.isNone = true ↔ dirCode o = 0 := by
    intro o
    rcases o with _ | d
    · simp [dirCode]
    · cases d <;> simp [dirCode]
  dsimp only [road]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hdir, hnone,
    dirCode]
  split_ifs <;> rfl

/-! ### Polynomial time -/

section PolyTime

variable {α : Type} {enc : α ↪ List Bool}

private theorem polyTime_lsbValue {bits : α → List Bool}
    (hbits : ComputableInPolyTime bits enc encBits) :
    ComputableInPolyTime (fun a => lsbValue (bits a)) enc encNat :=
  (ComputableInPolyTime.bitsToNat.comp hbits).of_enc_eq fun _ => by
    simp only [Function.comp_apply, ofBits_eq_lsbValue]

/-- Equality of binary naturals, with the encoding fixed to avoid proof-search ambiguity. -/
private theorem polyTime_natBeq {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun a => f a == g a) enc encBool :=
  ComputableInPolyTime.beq hf hg

/-- Boolean `ite` returning a binary natural. -/
private theorem polyTime_iteNat {c : α → Bool} {t f : α → ℕ}
    (hc : ComputableInPolyTime c enc encBool)
    (ht : ComputableInPolyTime t enc encNat)
    (hf : ComputableInPolyTime f enc encNat) :
    ComputableInPolyTime (fun a => if c a = true then t a else f a) enc encNat :=
  hc.ite ht hf

/-- Boolean `ite` returning a Boolean. -/
private theorem polyTime_iteBool {c t f : α → Bool}
    (hc : ComputableInPolyTime c enc encBool)
    (ht : ComputableInPolyTime t enc encBool)
    (hf : ComputableInPolyTime f enc encBool) :
    ComputableInPolyTime (fun a => if c a = true then t a else f a) enc encBool :=
  hc.ite ht hf

private theorem polyTime_boolAnd {f g : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun a => f a && g a) enc encBool := by
  have heq : (fun a => f a && g a) = fun a => if f a = true then g a else false := by
    funext a; cases f a <;> rfl
  rw [heq]
  exact polyTime_iteBool hf hg (ComputableInPolyTime.const false)

private theorem polyTime_boolOr {f g : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun a => f a || g a) enc encBool := by
  have heq : (fun a => f a || g a) = fun a => if f a = true then true else g a := by
    funext a; cases f a <;> rfl
  rw [heq]
  exact polyTime_iteBool hf (ComputableInPolyTime.const true) hg

private theorem polyTime_boolNot {f : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) :
    ComputableInPolyTime (fun a => !f a) enc encBool := by
  have heq : (fun a => !f a) = fun a => if f a = true then false else true := by
    funext a; cases f a <;> rfl
  rw [heq]
  exact polyTime_iteBool hf (ComputableInPolyTime.const false) (ComputableInPolyTime.const true)

/-- Any Boolean function on binary naturals that vanishes from some threshold `N` onwards is
polynomial-time computable. -/
private theorem polyTime_of_bounded_support {f : ℕ → Bool} :
    ∀ N : ℕ, (∀ k, N ≤ k → f k = false) → ComputableInPolyTime f encNat encBool
  | 0, hf => by
    have heq : f = fun _ => false := funext fun k => hf k (Nat.zero_le k)
    rw [heq]
    exact ComputableInPolyTime.const false
  | N + 1, hf => by
    let g : ℕ → Bool := fun k => if k = N then false else f k
    have hg : ComputableInPolyTime g encNat encBool :=
      polyTime_of_bounded_support N fun k hk => by
        dsimp only [g]
        split_ifs with h
        · rfl
        · exact hf k (by omega)
    have hbeq : ComputableInPolyTime (fun k : ℕ => k == N) encNat encBool :=
      polyTime_natBeq ComputableInPolyTime.id' (ComputableInPolyTime.const N)
    have hite : ComputableInPolyTime (fun k : ℕ => if (k == N) = true then f N else g k)
        encNat encBool :=
      polyTime_iteBool hbeq (ComputableInPolyTime.const (f N)) hg
    have heq : f = fun k => if (k == N) = true then f N else g k := funext fun k => by
      dsimp only [g]
      simp only [beq_iff_eq]
      split_ifs with h
      · rw [h]
      · rfl
    rw [heq]
    exact hite

private theorem polyTime_matchSide (pred : Option Dir × Option Dir → ℤ → ℤ → Bool)
    (dx dy : ℤ) : ComputableInPolyTime (matchSide pred dx dy) encNat encBool :=
  polyTime_of_bounded_support 26 fun k hk => by simp [matchSide, hk]

private theorem polyTime_binary_two_pow' {k : α → ℕ}
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun a => 2 ^ k a) enc encNat :=
  ComputableInPolyTime.binary_two_pow.comp hk

private theorem polyTime_evalGrid_fst {m : α → ℕ} {code : α → CircuitCode} {ux uy : α → ℕ}
    (hm : ComputableInPolyTime m enc encUnary)
    (hcode : ComputableInPolyTime code enc Boolean.encCode)
    (hux : ComputableInPolyTime ux enc encNat)
    (huy : ComputableInPolyTime uy enc encNat) :
    ComputableInPolyTime (fun a => (evalGrid (m a) (code a) (ux a, uy a)).1) enc encNat := by
  unfold evalGrid
  have hin : ComputableInPolyTime (fun a => lowBits (m a) (ux a) ++ lowBits (m a) (uy a))
      enc encBits :=
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsLow hm hux)
      (ComputableInPolyTime.bitsLow hm huy)
  have hout : ComputableInPolyTime
      (fun a => evalCircuitOutputs (code a) (lowBits (m a) (ux a) ++ lowBits (m a) (uy a)))
      enc encBits :=
    Cslib.Complexity.computableInPolyTime_evalCircuitOutputs hcode hin
  exact polyTime_lsbValue (ComputableInPolyTime.bitsTakeWithInput hout hm)

private theorem polyTime_evalGrid_snd {m : α → ℕ} {code : α → CircuitCode} {ux uy : α → ℕ}
    (hm : ComputableInPolyTime m enc encUnary)
    (hcode : ComputableInPolyTime code enc Boolean.encCode)
    (hux : ComputableInPolyTime ux enc encNat)
    (huy : ComputableInPolyTime uy enc encNat) :
    ComputableInPolyTime (fun a => (evalGrid (m a) (code a) (ux a, uy a)).2) enc encNat := by
  unfold evalGrid
  have hin : ComputableInPolyTime (fun a => lowBits (m a) (ux a) ++ lowBits (m a) (uy a))
      enc encBits :=
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsLow hm hux)
      (ComputableInPolyTime.bitsLow hm huy)
  have hout : ComputableInPolyTime
      (fun a => evalCircuitOutputs (code a) (lowBits (m a) (ux a) ++ lowBits (m a) (uy a)))
      enc encBits :=
    Cslib.Complexity.computableInPolyTime_evalCircuitOutputs hcode hin
  exact polyTime_lsbValue (ComputableInPolyTime.bitsDropWithInput hout hm)

private theorem polyTime_isStepNat {ux uy vx vy : α → ℕ}
    (hux : ComputableInPolyTime ux enc encNat) (huy : ComputableInPolyTime uy enc encNat)
    (hvx : ComputableInPolyTime vx enc encNat) (hvy : ComputableInPolyTime vy enc encNat) :
    ComputableInPolyTime (fun a => isStepNat (ux a, uy a) (vx a, vy a)) enc encBool := by
  unfold isStepNat
  have h1 := polyTime_boolAnd
    (polyTime_natBeq hvx (ComputableInPolyTime.binary_add' hux (ComputableInPolyTime.const 1)))
    (polyTime_natBeq hvy huy)
  have h2 := polyTime_boolAnd
    (polyTime_natBeq hux (ComputableInPolyTime.binary_add' hvx (ComputableInPolyTime.const 1)))
    (polyTime_natBeq hvy huy)
  have h3 := polyTime_boolAnd (polyTime_natBeq hvx hux)
    (polyTime_natBeq hvy (ComputableInPolyTime.binary_add' huy (ComputableInPolyTime.const 1)))
  have h4 := polyTime_boolAnd (polyTime_natBeq hvx hux)
    (polyTime_natBeq huy (ComputableInPolyTime.binary_add' hvy (ComputableInPolyTime.const 1)))
  exact polyTime_boolOr (polyTime_boolOr (polyTime_boolOr h1 h2) h3) h4

private theorem polyTime_codeEdge {c : α → ℕ × CircuitCode × CircuitCode} {ux uy vx vy : α → ℕ}
    (hc : ComputableInPolyTime c enc GridLines.encCode)
    (hux : ComputableInPolyTime ux enc encNat) (huy : ComputableInPolyTime uy enc encNat)
    (hvx : ComputableInPolyTime vx enc encNat) (hvy : ComputableInPolyTime vy enc encNat) :
    ComputableInPolyTime (fun a => codeEdge (c a) (ux a, uy a) (vx a, vy a)) enc encBool := by
  unfold codeEdge
  have hm : ComputableInPolyTime (fun a => (c a).1) enc encUnary :=
    (ComputableInPolyTime.fst encUnary _).comp hc
  have hP : ComputableInPolyTime (fun a => (c a).2.1) enc Boolean.encCode :=
    ((ComputableInPolyTime.fst Boolean.encCode Boolean.encCode).comp
      (ComputableInPolyTime.snd encUnary _)).comp hc
  have hS : ComputableInPolyTime (fun a => (c a).2.2) enc Boolean.encCode :=
    ((ComputableInPolyTime.snd Boolean.encCode Boolean.encCode).comp
      (ComputableInPolyTime.snd encUnary _)).comp hc
  have hK := polyTime_binary_two_pow' hm
  have hsu1 := polyTime_evalGrid_fst hm hS hux huy
  have hsu2 := polyTime_evalGrid_snd hm hS hux huy
  have hpv1 := polyTime_evalGrid_fst hm hP hvx hvy
  have hpv2 := polyTime_evalGrid_snd hm hP hvx hvy
  have hsv1 := polyTime_evalGrid_fst hm hS hvx hvy
  have hsv2 := polyTime_evalGrid_snd hm hS hvx hvy
  have hpu1 := polyTime_evalGrid_fst hm hP hux huy
  have hpu2 := polyTime_evalGrid_snd hm hP hux huy
  have hb1 := ComputableInPolyTime.binary_lt' hux hK
  have hb2 := ComputableInPolyTime.binary_lt' huy hK
  have hb3 := ComputableInPolyTime.binary_lt' hvx hK
  have hb4 := ComputableInPolyTime.binary_lt' hvy hK
  have hst := polyTime_isStepNat hux huy hvx hvy
  have he1 := polyTime_natBeq hsu1 hvx
  have he2 := polyTime_natBeq hsu2 hvy
  have he3 := polyTime_natBeq hpv1 hux
  have he4 := polyTime_natBeq hpv2 huy
  have hanti := polyTime_boolNot (polyTime_boolAnd
    (polyTime_boolAnd (polyTime_boolAnd (polyTime_natBeq hsv1 hux) (polyTime_natBeq hsv2 huy))
      (polyTime_natBeq hpu1 hvx))
    (polyTime_natBeq hpu2 hvy))
  exact polyTime_boolAnd (polyTime_boolAnd (polyTime_boolAnd (polyTime_boolAnd
    (polyTime_boolAnd (polyTime_boolAnd (polyTime_boolAnd (polyTime_boolAnd
      (polyTime_boolAnd hb1 hb2) hb3) hb4) hst) he1) he2) he3) he4) hanti

private theorem polyTime_dirCode_stepDir {ux uy vx vy : α → ℕ}
    (hux : ComputableInPolyTime ux enc encNat) (huy : ComputableInPolyTime uy enc encNat)
    (hvx : ComputableInPolyTime vx enc encNat) (hvy : ComputableInPolyTime vy enc encNat) :
    ComputableInPolyTime (fun a => dirCode (stepDir (ux a, uy a) (vx a, vy a))) enc encNat := by
  simp only [dirCode_stepDir]
  have h1 := polyTime_boolAnd
    (polyTime_natBeq hvx (ComputableInPolyTime.binary_add' hux (ComputableInPolyTime.const 1)))
    (polyTime_natBeq hvy huy)
  have h2 := polyTime_boolAnd
    (polyTime_natBeq hux (ComputableInPolyTime.binary_add' hvx (ComputableInPolyTime.const 1)))
    (polyTime_natBeq hvy huy)
  have h3 := polyTime_boolAnd (polyTime_natBeq hvx hux)
    (polyTime_natBeq hvy (ComputableInPolyTime.binary_add' huy (ComputableInPolyTime.const 1)))
  have h4 := polyTime_boolAnd (polyTime_natBeq hvx hux)
    (polyTime_natBeq huy (ComputableInPolyTime.binary_add' hvy (ComputableInPolyTime.const 1)))
  exact polyTime_iteNat h1 (ComputableInPolyTime.const 1)
    (polyTime_iteNat h2 (ComputableInPolyTime.const 2)
      (polyTime_iteNat h3 (ComputableInPolyTime.const 3)
        (polyTime_iteNat h4 (ComputableInPolyTime.const 4) (ComputableInPolyTime.const 0))))

private theorem polyTime_dirCode_codeOutDir {c : α → ℕ × CircuitCode × CircuitCode} {ux uy : α → ℕ}
    (hc : ComputableInPolyTime c enc GridLines.encCode)
    (hux : ComputableInPolyTime ux enc encNat) (huy : ComputableInPolyTime uy enc encNat) :
    ComputableInPolyTime (fun a => dirCode (codeOutDir (c a) (ux a, uy a))) enc encNat := by
  simp only [dirCode_codeOutDir]
  have hm : ComputableInPolyTime (fun a => (c a).1) enc encUnary :=
    (ComputableInPolyTime.fst encUnary _).comp hc
  have hS : ComputableInPolyTime (fun a => (c a).2.2) enc Boolean.encCode :=
    ((ComputableInPolyTime.snd Boolean.encCode Boolean.encCode).comp
      (ComputableInPolyTime.snd encUnary _)).comp hc
  have hvx := polyTime_evalGrid_fst hm hS hux huy
  have hvy := polyTime_evalGrid_snd hm hS hux huy
  exact polyTime_iteNat (polyTime_codeEdge hc hux huy hvx hvy)
    (polyTime_dirCode_stepDir hux huy hvx hvy) (ComputableInPolyTime.const 0)

private theorem polyTime_dirCode_codeInDir {c : α → ℕ × CircuitCode × CircuitCode} {ux uy : α → ℕ}
    (hc : ComputableInPolyTime c enc GridLines.encCode)
    (hux : ComputableInPolyTime ux enc encNat) (huy : ComputableInPolyTime uy enc encNat) :
    ComputableInPolyTime (fun a => dirCode (codeInDir (c a) (ux a, uy a))) enc encNat := by
  simp only [dirCode_codeInDir]
  have hm : ComputableInPolyTime (fun a => (c a).1) enc encUnary :=
    (ComputableInPolyTime.fst encUnary _).comp hc
  have hP : ComputableInPolyTime (fun a => (c a).2.1) enc Boolean.encCode :=
    ((ComputableInPolyTime.fst Boolean.encCode Boolean.encCode).comp
      (ComputableInPolyTime.snd encUnary _)).comp hc
  have hwx := polyTime_evalGrid_fst hm hP hux huy
  have hwy := polyTime_evalGrid_snd hm hP hux huy
  exact polyTime_iteNat (polyTime_codeEdge hc hwx hwy hux huy)
    (polyTime_dirCode_stepDir hwx hwy hux huy) (ComputableInPolyTime.const 0)

private theorem polyTime_roadPack_feeder {qx qy : α → ℕ}
    (hqx : ComputableInPolyTime qx enc encNat) (hqy : ComputableInPolyTime qy enc encNat) :
    ComputableInPolyTime (fun a => roadPack (feederRoad (qx a, qy a))) enc encNat := by
  simp only [roadPack_feederRoad]
  have heq := fun k => polyTime_natBeq hqx (ComputableInPolyTime.const k)
  have heqy := fun k => polyTime_natBeq hqy (ComputableInPolyTime.const k)
  exact polyTime_iteNat (polyTime_boolAnd (heq 0) (heqy 0)) (ComputableInPolyTime.const 4)
    (polyTime_iteNat (polyTime_boolAnd (heq 0) (heqy 1)) (ComputableInPolyTime.const 19)
      (polyTime_iteNat (polyTime_boolAnd (heq 0) (heqy 2)) (ComputableInPolyTime.const 19)
        (polyTime_iteNat (polyTime_boolAnd (heq 0) (heqy 3)) (ComputableInPolyTime.const 17)
          (polyTime_iteNat (polyTime_boolAnd (heq 1) (heqy 3)) (ComputableInPolyTime.const 7)
            (polyTime_iteNat (polyTime_boolAnd (heq 2) (heqy 3)) (ComputableInPolyTime.const 7)
              (ComputableInPolyTime.const 0))))))

private theorem polyTime_roadPack {c : α → ℕ × CircuitCode × CircuitCode} {qx qy : α → ℕ}
    (hc : ComputableInPolyTime c enc GridLines.encCode)
    (hqx : ComputableInPolyTime qx enc encNat) (hqy : ComputableInPolyTime qy enc encNat) :
    ComputableInPolyTime
      (fun a => roadPack (road (codeInDir (c a)) (codeOutDir (c a)) (qx a, qy a))) enc encNat := by
  simp only [roadPack_road]
  have hlt := polyTime_boolOr
    (ComputableInPolyTime.binary_lt' hqx (ComputableInPolyTime.const 3))
    (ComputableInPolyTime.binary_lt' hqy (ComputableInPolyTime.const 3))
  have hfeed := polyTime_roadPack_feeder hqx hqy
  have hux := ComputableInPolyTime.binary_div'
    (ComputableInPolyTime.binary_sub' hqx (ComputableInPolyTime.const 3))
    (ComputableInPolyTime.const 4)
  have hrx := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_sub' hqx (ComputableInPolyTime.const 3))
    (ComputableInPolyTime.const 4)
  have huy := ComputableInPolyTime.binary_div'
    (ComputableInPolyTime.binary_sub' hqy (ComputableInPolyTime.const 3))
    (ComputableInPolyTime.const 4)
  have hry := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_sub' hqy (ComputableInPolyTime.const 3))
    (ComputableInPolyTime.const 4)
  have hrx0 := polyTime_natBeq hrx (ComputableInPolyTime.const 0)
  have hry0 := polyTime_natBeq hry (ComputableInPolyTime.const 0)
  have hux0 := polyTime_natBeq hux (ComputableInPolyTime.const 0)
  have huy0 := polyTime_natBeq huy (ComputableInPolyTime.const 0)
  have hdi := polyTime_dirCode_codeInDir hc hux huy
  have hdo := polyTime_dirCode_codeOutDir hc hux huy
  have hdo00 := polyTime_dirCode_codeOutDir hc (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.const 0)
  have hdoE := polyTime_dirCode_codeOutDir hc
    (ComputableInPolyTime.binary_add' hux (ComputableInPolyTime.const 1)) huy
  have hdoN := polyTime_dirCode_codeOutDir hc hux
    (ComputableInPolyTime.binary_add' huy (ComputableInPolyTime.const 1))
  have hbranch00 : ComputableInPolyTime
      (fun a =>
        let ux := (qx a - 3) / 4
        let uy := (qy a - 3) / 4
        if (ux == 0 && uy == 0) = true then 6 + dirCode (codeOutDir (c a) (0, 0))
        else
          let di := dirCode (codeInDir (c a) (ux, uy))
          let do_ := dirCode (codeOutDir (c a) (ux, uy))
          if (di == 0 && do_ == 0) = true then 0 else 1 + di * 5 + do_)
      enc encNat :=
    polyTime_iteNat (polyTime_boolAnd hux0 huy0)
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 6) hdo00)
      (polyTime_iteNat
        (polyTime_boolAnd (polyTime_natBeq hdi (ComputableInPolyTime.const 0))
          (polyTime_natBeq hdo (ComputableInPolyTime.const 0)))
        (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 1)
            (ComputableInPolyTime.binary_mul' hdi (ComputableInPolyTime.const 5))) hdo))
  have hbranchH :=
    polyTime_iteNat (polyTime_natBeq hdo (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.const 7)
      (polyTime_iteNat (polyTime_natBeq hdoE (ComputableInPolyTime.const 2))
        (ComputableInPolyTime.const 13) (ComputableInPolyTime.const 0))
  have hbranchV :=
    polyTime_iteNat (polyTime_natBeq hdo (ComputableInPolyTime.const 3))
      (ComputableInPolyTime.const 19)
      (polyTime_iteNat (polyTime_natBeq hdoN (ComputableInPolyTime.const 4))
        (ComputableInPolyTime.const 25) (ComputableInPolyTime.const 0))
  exact polyTime_iteNat hlt hfeed
    (polyTime_iteNat (polyTime_boolAnd hrx0 hry0) hbranch00
      (polyTime_iteNat hry0 hbranchH
        (polyTime_iteNat hrx0 hbranchV (ComputableInPolyTime.const 0))))

private theorem polyTime_checkNbr {c : α → ℕ × CircuitCode × CircuitCode} {px py : α → ℕ}
    (hc : ComputableInPolyTime c enc GridLines.encCode)
    (hpx : ComputableInPolyTime px enc encNat) (hpy : ComputableInPolyTime py enc encNat)
    (pred : Option Dir × Option Dir → ℤ → ℤ → Bool) (ox oy : ℤ) :
    ComputableInPolyTime
      (fun a => checkNbr (road (codeInDir (c a)) (codeOutDir (c a))) pred (px a, py a) ox oy)
      enc encBool := by
  let qxFn : α → ℕ := fun a =>
    if ox < 0 then px a - 1 else if ox > 0 then px a + 1 else px a
  let qyFn : α → ℕ := fun a =>
    if oy < 0 then py a - 1 else if oy > 0 then py a + 1 else py a
  let condFn : α → Bool := fun a =>
    (decide (ox < 0) && (px a == 0)) || (decide (oy < 0) && (py a == 0))
  have hqx : ComputableInPolyTime qxFn enc encNat := by
    dsimp only [qxFn]
    split_ifs
    · exact ComputableInPolyTime.binary_sub' hpx (ComputableInPolyTime.const 1)
    · exact ComputableInPolyTime.binary_add' hpx (ComputableInPolyTime.const 1)
    · exact hpx
  have hqy : ComputableInPolyTime qyFn enc encNat := by
    dsimp only [qyFn]
    split_ifs
    · exact ComputableInPolyTime.binary_sub' hpy (ComputableInPolyTime.const 1)
    · exact ComputableInPolyTime.binary_add' hpy (ComputableInPolyTime.const 1)
    · exact hpy
  have hcond : ComputableInPolyTime condFn enc encBool :=
    polyTime_boolOr
      (polyTime_boolAnd (ComputableInPolyTime.const (decide (ox < 0)))
        (polyTime_natBeq hpx (ComputableInPolyTime.const 0)))
      (polyTime_boolAnd (ComputableInPolyTime.const (decide (oy < 0)))
        (polyTime_natBeq hpy (ComputableInPolyTime.const 0)))
  have hms : ComputableInPolyTime
      (fun a => matchSide pred (-ox) (-oy)
        (roadPack (road (codeInDir (c a)) (codeOutDir (c a)) (qxFn a, qyFn a))))
      enc encBool :=
    (polyTime_matchSide pred (-ox) (-oy)).comp (polyTime_roadPack hc hqx hqy)
  have hite := polyTime_iteBool hcond (ComputableInPolyTime.const false) hms
  have heq : (fun a =>
      checkNbr (road (codeInDir (c a)) (codeOutDir (c a))) pred (px a, py a) ox oy) =
      fun a => if condFn a = true then false
        else matchSide pred (-ox) (-oy)
          (roadPack (road (codeInDir (c a)) (codeOutDir (c a)) (qxFn a, qyFn a))) := by
    funext a
    dsimp only [checkNbr, condFn, qxFn, qyFn]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    split_ifs <;> first | rfl | (rw [matchSide_roadPack]; rfl)
  rw [heq]
  exact hite

private theorem polyTime_hasSideNbr {c : α → ℕ × CircuitCode × CircuitCode} {px py : α → ℕ}
    (hc : ComputableInPolyTime c enc GridLines.encCode)
    (hpx : ComputableInPolyTime px enc encNat) (hpy : ComputableInPolyTime py enc encNat)
    (pred : Option Dir × Option Dir → ℤ → ℤ → Bool) :
    ComputableInPolyTime
      (fun a => hasSideNbr (road (codeInDir (c a)) (codeOutDir (c a))) pred (px a, py a))
      enc encBool := by
  unfold hasSideNbr
  have h1 := polyTime_checkNbr hc hpx hpy pred (-1) (-1)
  have h2 := polyTime_checkNbr hc hpx hpy pred (-1) 0
  have h3 := polyTime_checkNbr hc hpx hpy pred (-1) 1
  have h4 := polyTime_checkNbr hc hpx hpy pred 0 (-1)
  have h5 := polyTime_checkNbr hc hpx hpy pred 0 1
  have h6 := polyTime_checkNbr hc hpx hpy pred 1 (-1)
  have h7 := polyTime_checkNbr hc hpx hpy pred 1 0
  have h8 := polyTime_checkNbr hc hpx hpy pred 1 1
  exact polyTime_boolOr (polyTime_boolOr (polyTime_boolOr (polyTime_boolOr
    (polyTime_boolOr (polyTime_boolOr (polyTime_boolOr h1 h2) h3) h4) h5) h6) h7) h8

theorem polyTime_labelBits :
    ComputableInPolyTime labelBits (encPair GridLines.encCode encBits) encBits := by
  have hc : ComputableInPolyTime (fun q : (ℕ × CircuitCode × CircuitCode) × List Bool => q.1)
      (encPair GridLines.encCode encBits) GridLines.encCode :=
    ComputableInPolyTime.fst GridLines.encCode encBits
  have hm : ComputableInPolyTime (fun q : (ℕ × CircuitCode × CircuitCode) × List Bool => q.1.1)
      (encPair GridLines.encCode encBits) encUnary :=
    (ComputableInPolyTime.fst encUnary _).comp hc
  have hm3 : ComputableInPolyTime
      (fun q : (ℕ × CircuitCode × CircuitCode) × List Bool => q.1.1 + 3)
      (encPair GridLines.encCode encBits) encUnary :=
    ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const 3)
  have hw : ComputableInPolyTime (fun q : (ℕ × CircuitCode × CircuitCode) × List Bool => q.2)
      (encPair GridLines.encCode encBits) encBits :=
    ComputableInPolyTime.snd GridLines.encCode encBits
  have hpx : ComputableInPolyTime
      (fun q : (ℕ × CircuitCode × CircuitCode) × List Bool => (ssBitsCoords (q.1.1 + 3) q.2).1)
      (encPair GridLines.encCode encBits) encNat :=
    polyTime_lsbValue (ComputableInPolyTime.bitsTakeWithInput hw hm3)
  have hpy : ComputableInPolyTime
      (fun q : (ℕ × CircuitCode × CircuitCode) × List Bool => (ssBitsCoords (q.1.1 + 3) q.2).2)
      (encPair GridLines.encCode encBits) encNat :=
    polyTime_lsbValue (ComputableInPolyTime.bitsDropWithInput hw hm3)
  have hrp := polyTime_roadPack hc hpx hpy
  have hroad := polyTime_boolNot (polyTime_natBeq hrp (ComputableInPolyTime.const 0))
  have hL := polyTime_hasSideNbr hc hpx hpy isLeftOffset
  have hR := polyTime_hasSideNbr hc hpx hpy isRightOffset
  have hpx0 := polyTime_natBeq hpx (ComputableInPolyTime.const 0)
  have hpy0 := polyTime_natBeq hpy (ComputableInPolyTime.const 0)
  have hl1 : ComputableInPolyTime
      (fun q : (ℕ × CircuitCode × CircuitCode) × List Bool =>
        (label (codeInDir q.1) (codeOutDir q.1) (ssBitsCoords (q.1.1 + 3) q.2)).1)
      (encPair GridLines.encCode encBits) encBool := by
    have hcomp :=
      polyTime_iteBool hroad (ComputableInPolyTime.const true)
        (polyTime_iteBool hL (ComputableInPolyTime.const true)
          (polyTime_iteBool hR (ComputableInPolyTime.const false)
            (polyTime_iteBool hpx0 (ComputableInPolyTime.const true)
              (polyTime_iteBool hpy0 (ComputableInPolyTime.const false)
                (ComputableInPolyTime.const false)))))
    convert hcomp using 1
    funext q
    dsimp only [label]
    rw [isSome_eq_roadPack_ne_zero]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq, beq_iff_eq]
    split_ifs <;> rfl
  have hl2 : ComputableInPolyTime
      (fun q : (ℕ × CircuitCode × CircuitCode) × List Bool =>
        (label (codeInDir q.1) (codeOutDir q.1) (ssBitsCoords (q.1.1 + 3) q.2)).2)
      (encPair GridLines.encCode encBits) encBool := by
    have hcomp :=
      polyTime_iteBool hroad (ComputableInPolyTime.const true)
        (polyTime_iteBool hL (ComputableInPolyTime.const false)
          (polyTime_iteBool hR (ComputableInPolyTime.const true)
            (polyTime_iteBool hpx0 (ComputableInPolyTime.const false)
              (polyTime_iteBool hpy0 (ComputableInPolyTime.const true)
                (ComputableInPolyTime.const false)))))
    convert hcomp using 1
    funext q
    dsimp only [label]
    rw [isSome_eq_roadPack_ne_zero]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq, beq_iff_eq]
    split_ifs <;> rfl
  unfold labelBits
  exact ComputableInPolyTime.bitsCons hl1
    (ComputableInPolyTime.bitsCons hl2 (ComputableInPolyTime.const []))

end PolyTime

/-! ### The labelling circuit -/

/-- The three-lane labelling is computed by a uniform family of Boolean circuits whose codes
are polynomial-time computable from the code of the `GridLines` input. -/
theorem exists_labelCircuits :
    ∃ C : (c : ℕ × CircuitCode × CircuitCode) → StrongSperner.LabelCircuit 2 (4 * 2 ^ c.1 + 2),
      ComputableInPolyTime (fun c => (C c).code) GridLines.encCode Boolean.encCode ∧
      ∀ c v j, (C c).eval Boolean.interpretation v j =
        (labelBits (c, List.ofFn v)).getD j.val false := by
  have hin : ComputableInPolyTime
      (fun c : ℕ × CircuitCode × CircuitCode => 2 * StrongSperner.width (4 * 2 ^ c.1 + 2))
      GridLines.encCode encUnary := by
    have heq : (fun c : ℕ × CircuitCode × CircuitCode =>
        2 * StrongSperner.width (4 * 2 ^ c.1 + 2)) = fun c => 2 * (c.1 + 3) := by
      funext c; rw [width_threeLaneSide]
    rw [heq]
    fun_prop
  have hout : ComputableInPolyTime
      (fun _ : ℕ × CircuitCode × CircuitCode => (2 : ℕ)) GridLines.encCode encUnary :=
    ComputableInPolyTime.const 2
  exact Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily hin hout polyTime_labelBits

/-- The labelling circuit for a `GridLines` input given by its code. -/
noncomputable def labelCircuit (c : ℕ × CircuitCode × CircuitCode) :
    StrongSperner.LabelCircuit 2 (4 * 2 ^ c.1 + 2) :=
  exists_labelCircuits.choose c

theorem polyTime_labelCircuit :
    ComputableInPolyTime (fun c => (labelCircuit c).code) GridLines.encCode Boolean.encCode :=
  exists_labelCircuits.choose_spec.1

theorem labelCircuit_eval (c : ℕ × CircuitCode × CircuitCode)
    (v : Fin (2 * StrongSperner.width (4 * 2 ^ c.1 + 2)) → Bool) (j : Fin 2) :
    (labelCircuit c).eval Boolean.interpretation v j =
      (labelBits (c, List.ofFn v)).getD j.val false :=
  exists_labelCircuits.choose_spec.2 c v j

/-- For any `GridLines` instance `I`, `labelCircuit (m, I.P.code, I.S.code)` computes
`threeLaneLabelling (pointFn I.S) (pointFn I.P)`. -/
theorem labelling_labelCircuit (m : ℕ) (I : Instance m) :
    StrongSperner.labelling (labelCircuit (m, I.P.code, I.S.code)) =
      threeLaneLabelling (pointFn I.S) (pointFn I.P) := by
  funext pt j
  dsimp only [StrongSperner.labelling, threeLaneLabelling]
  rw [labelCircuit_eval, ofFn_strongSperner_pointBits pt]
  have hw : StrongSperner.width (4 * 2 ^ m + 2) = m + 3 := width_threeLaneSide m
  have h1 : (pt 0).val < 2 ^ (m + 3) := by
    have hlt : (pt 0).val < 4 * 2 ^ m + 2 := (pt 0).isLt
    have hpow : 2 ^ (m + 3) = 8 * 2 ^ m := by rw [pow_succ, pow_succ, pow_succ]; omega
    have hpos : 1 ≤ 2 ^ m := Nat.two_pow_pos m
    omega
  have h2 : (pt 1).val < 2 ^ (m + 3) := by
    have hlt : (pt 1).val < 4 * 2 ^ m + 2 := (pt 1).isLt
    have hpow : 2 ^ (m + 3) = 8 * 2 ^ m := by rw [pow_succ, pow_succ, pow_succ]; omega
    have hpos : 1 ≤ 2 ^ m := Nat.two_pow_pos m
    omega
  dsimp only [labelBits]
  rw [hw, ssBitsCoords_ssCoordsBits h1 h2]
  have hIn : codeInDir (m, I.P.code, I.S.code) = inDirG (pointFn I.S) (pointFn I.P) :=
    codeInDir_toCode ⟨m, I⟩
  have hOut : codeOutDir (m, I.P.code, I.S.code) = outDirG (pointFn I.S) (pointFn I.P) :=
    codeOutDir_toCode ⟨m, I⟩
  rw [hIn, hOut]
  rcases j with ⟨j, hj⟩
  interval_cases j <;> rfl

/-! ### The reduction -/

/-- The forward map from `GridLines` to two-dimensional StrongSperner: side length
`M = 4 · 2^m + 2` and the compiled three-lane labelling circuit. -/
noncomputable def toStrongSpernerTwoDimInstance (x : Σ m, Instance m) :
    StrongSperner.twoDimProblem.Instance :=
  ⟨⟨4 * 2 ^ x.1 + 2,
    { circuit := labelCircuit (x.1, x.2.P.code, x.2.S.code)
      low := by
        rw [labelling_labelCircuit x.1 x.2]
        exact boundaryLow_threeLaneLabelling (pointFn x.2.S) (pointFn x.2.P)
      high := by
        rw [labelling_labelCircuit x.1 x.2]
        exact boundaryHigh_threeLaneLabelling x.2.start }⟩,
    by dsimp; omega⟩

/-- The back-map on raw bit strings: decode `List (List ℕ)` via `Decoder.nat.list.list`,
select the point with `x % 4 = 3 ∧ y % 4 = 3` (falling back to the second point), divide by
`4`, and emit `m + m` bits. -/
def backStrongSpernerBits (q : (ℕ × CircuitCode × CircuitCode) × List Bool) : List Bool :=
  let pts := Decoder.nat.list.list.decode q.2
  let p0 := pts.getD 0 []
  let p1 := pts.getD 1 []
  let x0 := p0.getD 0 0
  let y0 := p0.getD 1 0
  let x1 := p1.getD 0 0
  let y1 := p1.getD 1 0
  let cond := (x0 % 4 == 3) && (y0 % 4 == 3)
  let cx := if cond then x0 else x1
  let cy := if cond then y0 else y1
  lowBits q.1.1 (cx / 4) ++ lowBits q.1.1 (cy / 4)

private theorem lowBits_mod_two_pow (m a : ℕ) :
    lowBits m (a % 2 ^ m) = lowBits m a := by
  refine List.ext_getElem ?_ fun i h1 h2 => ?_
  · simp [length_lowBits]
  · have hi : i < m := by simpa [length_lowBits] using h1
    simp [lowBits, Nat.testBit_mod_two_pow, hi]

theorem backStrongSpernerBits_eq (x : Σ m, Instance m)
    (xs : StrongSperner.Candidate 2 (4 * 2 ^ x.1 + 2)) :
    backStrongSpernerBits (toCode x,
      StrongSperner.encodedTwoDim.encSolution (toStrongSpernerTwoDimInstance x) xs) =
      GridLines.encoded.encSolution x (backStrongSperner x.1 xs) := by
  dsimp only [backStrongSpernerBits]
  change _ = List.ofFn (pointBits (backStrongSperner x.1 xs))
  have hdec : Decoder.nat.list.list.decode
      (StrongSperner.encodedTwoDim.encSolution (toStrongSpernerTwoDimInstance x) xs) =
      StrongSperner.coords xs :=
    Decoder.nat.list.list.decode_enc (StrongSperner.coords xs)
  rw [hdec]
  have hcoords : StrongSperner.coords xs =
      [[(xs 0 0).val, (xs 0 1).val], [(xs 1 0).val, (xs 1 1).val]] := by
    simp [StrongSperner.coords, List.ofFn_succ]
  rw [hcoords]
  simp only [List.getD_cons_zero, List.getD_cons_succ, Bool.and_eq_true, beq_iff_eq]
  rw [ofFn_grid_pointBits]
  dsimp only [backStrongSperner, toCode]
  split_ifs with h
  · simp [Fin.ofNat, lowBits_mod_two_pow]
  · simp [Fin.ofNat, lowBits_mod_two_pow]

theorem polyTime_backStrongSpernerBits :
    ComputableInPolyTime backStrongSpernerBits (encPair GridLines.encCode encBits) encBits := by
  unfold backStrongSpernerBits
  have hm : ComputableInPolyTime (fun q : (ℕ × CircuitCode × CircuitCode) × List Bool => q.1.1)
      (encPair GridLines.encCode encBits) encUnary :=
    (ComputableInPolyTime.fst encUnary _).comp (ComputableInPolyTime.fst GridLines.encCode encBits)
  have hpts : ComputableInPolyTime
      (fun q : (ℕ × CircuitCode × CircuitCode) × List Bool => Decoder.nat.list.list.decode q.2)
      (encPair GridLines.encCode encBits) (encList (encList encNat)) :=
    Decoder.nat.list.list.computableInPolyTime.comp
      (ComputableInPolyTime.snd GridLines.encCode encBits)
  have hp0 : ComputableInPolyTime
      (fun q : (ℕ × CircuitCode × CircuitCode) × List Bool =>
        (Decoder.nat.list.list.decode q.2).getD 0 [])
      (encPair GridLines.encCode encBits) (encList encNat) :=
    ComputableInPolyTime.listGetDWithInput hpts (ComputableInPolyTime.const 0) []
  have hp1 : ComputableInPolyTime
      (fun q : (ℕ × CircuitCode × CircuitCode) × List Bool =>
        (Decoder.nat.list.list.decode q.2).getD 1 [])
      (encPair GridLines.encCode encBits) (encList encNat) :=
    ComputableInPolyTime.listGetDWithInput hpts (ComputableInPolyTime.const 1) []
  have hx0 := ComputableInPolyTime.listGetDWithInput hp0 (ComputableInPolyTime.const 0) 0
  have hy0 := ComputableInPolyTime.listGetDWithInput hp0 (ComputableInPolyTime.const 1) 0
  have hx1 := ComputableInPolyTime.listGetDWithInput hp1 (ComputableInPolyTime.const 0) 0
  have hy1 := ComputableInPolyTime.listGetDWithInput hp1 (ComputableInPolyTime.const 1) 0
  have hcond := polyTime_boolAnd
    (polyTime_natBeq (ComputableInPolyTime.binary_mod' hx0 (ComputableInPolyTime.const 4))
      (ComputableInPolyTime.const 3))
    (polyTime_natBeq (ComputableInPolyTime.binary_mod' hy0 (ComputableInPolyTime.const 4))
      (ComputableInPolyTime.const 3))
  have hcx := polyTime_iteNat hcond hx0 hx1
  have hcy := polyTime_iteNat hcond hy0 hy1
  exact ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.bitsLow hm
      (ComputableInPolyTime.binary_div' hcx (ComputableInPolyTime.const 4)))
    (ComputableInPolyTime.bitsLow hm
      (ComputableInPolyTime.binary_div' hcy (ComputableInPolyTime.const 4)))

/-- Lines on a grid reduce to StrongSperner with `N = 2` and `M` in binary in polynomial
time [DFHM24, Remark 3, p. 11; CD06, Section 5]. -/
noncomputable def toStrongSpernerTwoDim :
    PolyTimeReduction GridLines.encoded StrongSperner.encodedTwoDim where
  f := toStrongSpernerTwoDimInstance
  g x xs := backStrongSperner x.1 xs
  correct x xs hsol := by
    have hsol' : StrongSperner.Close xs ∧
        StrongSperner.Cover (threeLaneLabelling (pointFn x.2.S) (pointFn x.2.P)) xs := by
      simpa [StrongSperner.encodedTwoDim, StrongSperner.twoDimProblem,
        toStrongSpernerTwoDimInstance, StrongSperner.CircuitInstance.toInstance,
        StrongSperner.Instance.IsSolution, labelling_labelCircuit x.1 x.2] using hsol
    exact isSolution_backStrongSperner x.2.start hsol'
  f_polyTime := by
    have hC := polyTime_labelCircuit
    have hM : ComputableInPolyTime
        (fun c : ℕ × CircuitCode × CircuitCode => 4 * 2 ^ c.1 + 2)
        GridLines.encCode encNat := by
      have hm : ComputableInPolyTime (fun c : ℕ × CircuitCode × CircuitCode => c.1)
          GridLines.encCode encUnary :=
        ComputableInPolyTime.fst encUnary _
      have hpow : ComputableInPolyTime (fun c : ℕ × CircuitCode × CircuitCode => 2 ^ c.1)
          GridLines.encCode encNat :=
        ComputableInPolyTime.binary_two_pow.comp hm
      exact ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4) hpow)
        (ComputableInPolyTime.const 2)
    have h : ComputableInPolyTime
        (fun c : ℕ × CircuitCode × CircuitCode => (4 * 2 ^ c.1 + 2, (labelCircuit c).code))
        GridLines.encCode (encPair encNat Boolean.encCode) :=
      hM.prod hC
    exact computableInPolyTime_of_enc_eq toCode h (fun _ => rfl) (fun _ => rfl)
  g_polyTime := by
    refine ⟨fun q => backStrongSpernerBits (toCode q.1, q.2), ?_, backStrongSpernerBits_eq⟩
    exact computableInPolyTime_of_enc_eq (fun q => (toCode q.1, q.2))
      polyTime_backStrongSpernerBits (fun _ => rfl) (fun _ => rfl)

/-- Lines on a grid reduce to StrongSperner with `N = 2` and `M` in binary: the second step
of the hardness chain [DFHM24, Remark 3, p. 11]. -/
theorem reducesTo_strongSpernerTwoDim :
    ReducesTo GridLines.encoded StrongSperner.encodedTwoDim :=
  ⟨toStrongSpernerTwoDim⟩

end TfnpLean.GridLines
