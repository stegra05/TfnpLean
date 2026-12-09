/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.StrongSpernerEncoded
public import TfnpLean.PureCircuitEncoded
public import TfnpLean.Results.PureCircuitRichToNor

/-!
# StrongSperner reduces to Pure-Circuit: construction and correctness

The reduction from `StrongSperner` (with `M` in unary, `N ≥ 2`, `M ≥ 2`) to `Pure-Circuit`
over `{PURIFY, COPY, NOT, OR, AND}` [DFHM24, Section 3.2, Lemmas 3.2 to 3.6, pp. 11 to 15].
Together with `PureCircuit.richToNorPurifyPolyTime` (simulating those five gates by
`{NOR, PURIFY}`) and the polynomial-time proofs in `StrongSpernerToPureCircuitPolyTime.lean`,
this establishes arrow d of the hardness chain.

## Construction overview

Given an instance `(N, M, C)` of `StrongSperner.CircuitInstance` with `2 ≤ N`, `2 ≤ M`, and
`G = C.size` internal gates:

* `B = M - 1 ≥ 1` unary bits encode each coordinate `0, ..., M - 1` by the count of `1`s
  (the alternative representation noted in [DFHM24, p. 12], avoiding a special case for `0^M`).
* `w = StrongSperner.width M = Nat.clog 2 M ≥ 1` binary bits per coordinate feed into `C`.
* `stride = N * B + 1` and `K = (B + 1) * stride ≥ 6` copies are purified in parallel.

The Pure-Circuit instance has eight contiguous blocks of nodes:

0. `orig(i, j)` (`N * B` nodes): the original unary inputs `u_{i,j}`.
1. `constBlock` (`8` nodes): an unconditional constant-`0` and constant-`1` gadget built from
   `orig(0, 0)` using `PURIFY`, `NOT`, `AND` (so `C`'s constant gates and the unary-to-binary
   initializer always receive pure `0`/`1`).
2. `leaf(i, j, k)` (`N * B * K` nodes) and
3. `mid(i, j, t)` (`N * B * (K - 2)` nodes): for each `(i, j)`, a comb (right-leaning binary
   tree) of `K - 1` `PURIFY` gates rooted at `orig(i, j)` with leaves `leaf(i, j, 0..K-1)`.
4. `adder(k, i, j, r, q)` (`K * N * B * w * 4` nodes): for each copy `k` and coordinate `i`, a
   4-gate half-adder chain converting the `B` unary bits into the `w` binary bits of `u_i^(k)`.
5. `cgate(k, g)` (`K * G` nodes): `K` copies of `C.program`'s gates (using `COPY` when an
   `AND`/`OR` line reads the same wire twice, preserving `Gate.Distinct`).
6. `cout(k, i)` (`K * N` nodes): `COPY` gates reading `C.outputs i` in copy `k` (`v_i^(k)`).
7. `sort(i, s, p, q)` (`N * K * (K - 1) * 2` nodes): `K` bubble-sort passes of `AND`/`OR`
   comparators sorting `v_i^(0..K-1)` into `w_i^(0..K-1)`.

Finally, Stage 4 feeds `w_i^((j + 1) * stride)` back into `orig(i, j)` via `COPY`.

## Main results

* `StrongSperner.ToPureCircuit.buildInstance`: the constructed `PureCircuit.ListInstance
  richGates (totalNodes N M C.size)`.
* `StrongSperner.ToPureCircuit.purification_pure_of_root`, `purification_at_most_one_bot`,
  `card_goodCopies_ge`: Purification Lemma ([DFHM24, Lemma 3.2]).
* `StrongSperner.ToPureCircuit.circuit_eval_of_goodCopy`: Circuit Lemma ([DFHM24, Lemma 3.3]).
* `StrongSperner.ToPureCircuit.sorting_zeros`, `sorting_ones`: Sorting Lemma
  ([DFHM24, Lemma 3.4]).
* `StrongSperner.ToPureCircuit.selection_close`, `selection_agree`: Selection Lemma
  ([DFHM24, Lemma 3.5]).
* `StrongSperner.ToPureCircuit.backPureCircuit`, `isSolution_backPureCircuit`: thinning to `N`
  points ([DFHM22a, Lemma 3.1]) and Solution Lemma ([DFHM24, Lemma 3.6]).

## References

* [A. Deligkas, J. Fearnley, A. Hollender, T. Melissourgos, *Pure-Circuit: Tight
  Inapproximability for PPAD*, J. ACM 71(5), 2024, Section 3.2, Lemmas 3.2 to 3.6,
  pp. 11 to 15][DFHM24]
* [A. Deligkas, J. Fearnley, A. Hollender, T. Melissourgos, *Constant inapproximability for
  PPA*, STOC 2022, Lemma 3.1][DFHM22a]
-/

@[expose] public section

namespace TfnpLean.StrongSperner.ToPureCircuit

open Cslib.Circuits Cslib.Circuits.Boolean
open TfnpLean.PureCircuit

/-! ### Value / Bool conversions -/

/-- Embed a Boolean into `PureCircuit.Value`: `false ↦ 0`, `true ↦ 1`. -/
def valOfBool : Bool → Value
  | false => .zero
  | true => .one

@[simp] theorem valOfBool_false : valOfBool false = .zero := rfl
@[simp] theorem valOfBool_true : valOfBool true = .one := rfl

@[simp] theorem valOfBool_isPure (b : Bool) : (valOfBool b).IsPure := by
  cases b <;> simp [valOfBool, Value.IsPure]

@[simp] theorem valOfBool_inj {a b : Bool} : valOfBool a = valOfBool b ↔ a = b := by
  cases a <;> cases b <;> decide

/-- Boolean predicate testing whether a value equals `1` (`true` for `1`, `false` for `0` or
`⊥`). Matches bit `1` of `PureCircuit.Value.bits`. -/
def isOne : Value → Bool
  | .one => true
  | _ => false

@[simp] theorem isOne_valOfBool (b : Bool) : isOne (valOfBool b) = b := by
  cases b <;> rfl

theorem valOfBool_isOne_of_isPure {v : Value} (hv : v.IsPure) : valOfBool (isOne v) = v := by
  rcases hv with rfl | rfl <;> rfl

/-! ### Mixed-radix indexing helpers -/

theorem mixedRadix_lt {a b A B : ℕ} (ha : a < A) (hb : b < B) : a * B + b < A * B := by
  have : (a + 1) * B ≤ A * B := Nat.mul_le_mul_right B ha
  nlinarith

theorem mixedRadix_inj {a₁ a₂ b₁ b₂ B : ℕ} (hb₁ : b₁ < B) (hb₂ : b₂ < B)
    (h : a₁ * B + b₁ = a₂ * B + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hB : 0 < B := by omega
  have hdiv : (a₁ * B + b₁) / B = (a₂ * B + b₂) / B := congrArg (· / B) h
  have hmod : (a₁ * B + b₁) % B = (a₂ * B + b₂) % B := congrArg (· % B) h
  rw [Nat.mul_comm a₁ B, Nat.mul_comm a₂ B] at hdiv hmod
  rw [Nat.mul_add_div hB, Nat.mul_add_div hB, Nat.div_eq_of_lt hb₁, Nat.div_eq_of_lt hb₂] at hdiv
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hb₁, Nat.mod_eq_of_lt hb₂] at hmod
  exact ⟨by omega, hmod⟩

/-! ### Parameters and block layout -/

/-- Number of unary bits per coordinate: `M - 1` (at least `1` when `M ≥ 2`). -/
def unaryBits (M : ℕ) : ℕ := M - 1

/-- Selection spacing `stride = N * (M - 1) + 1`. -/
def stride (N M : ℕ) : ℕ := N * unaryBits M + 1

/-- Number of purified copies `K = ((M - 1) + 1) * (N * (M - 1) + 1)`. -/
def numCopies (N M : ℕ) : ℕ := (unaryBits M + 1) * stride N M

/-- Selected index `j` in the sorted list: `(j + 1) * stride`. -/
def selIdx (N M j : ℕ) : ℕ := (j + 1) * stride N M

theorem unaryBits_pos {M : ℕ} (hM : 2 ≤ M) : 0 < unaryBits M := by
  unfold unaryBits; omega

theorem width_pos {M : ℕ} (hM : 2 ≤ M) : 0 < width M := by
  unfold width
  exact Nat.clog_pos one_lt_two (by omega)

theorem stride_ge_three {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) : 3 ≤ stride N M := by
  unfold stride unaryBits
  have : 2 * 1 ≤ N * (M - 1) := Nat.mul_le_mul hN (by omega)
  omega

theorem numCopies_ge_six {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) : 6 ≤ numCopies N M := by
  unfold numCopies
  have hs := stride_ge_three hN hM
  have hb := unaryBits_pos hM
  nlinarith

theorem selIdx_lt {N M j : ℕ} (hj : j < unaryBits M) : selIdx N M j < numCopies N M := by
  unfold selIdx numCopies stride
  have : j + 1 < unaryBits M + 1 := by omega
  exact Nat.mul_lt_mul_of_pos_right this (Nat.succ_pos _)

/-- Block 0 size: `N * (M - 1)` original input nodes `u_{i,j}`. -/
def sz0 (N M : ℕ) : ℕ := N * unaryBits M

/-- Block 1 size: `8` nodes for the constant-`0` / constant-`1` gadget. -/
def sz1 : ℕ := 8

/-- Block 2 size: `N * (M - 1) * K` purification leaf nodes. -/
def sz2 (N M : ℕ) : ℕ := N * unaryBits M * numCopies N M

/-- Block 3 size: `N * (M - 1) * (K - 2)` purification internal nodes. -/
def sz3 (N M : ℕ) : ℕ := N * unaryBits M * (numCopies N M - 2)

/-- Block 4 size: `K * N * (M - 1) * width M * 4` unary-to-binary half-adder nodes. -/
def sz4 (N M : ℕ) : ℕ := numCopies N M * N * unaryBits M * width M * 4

/-- Block 5 size: `K * G` internal gate nodes for `K` copies of `C`. -/
def sz5 (N M G : ℕ) : ℕ := numCopies N M * G

/-- Block 6 size: `K * N` circuit output nodes `v_i^(k)`. -/
def sz6 (N M : ℕ) : ℕ := numCopies N M * N

/-- Block 7 size: `N * K * (K - 1) * 2` sorting network nodes. -/
def sz7 (N M : ℕ) : ℕ := N * numCopies N M * (numCopies N M - 1) * 2

def off1 (N M : ℕ) : ℕ := sz0 N M
def off2 (N M : ℕ) : ℕ := off1 N M + sz1
def off3 (N M : ℕ) : ℕ := off2 N M + sz2 N M
def off4 (N M : ℕ) : ℕ := off3 N M + sz3 N M
def off5 (N M : ℕ) : ℕ := off4 N M + sz4 N M
def off6 (N M G : ℕ) : ℕ := off5 N M + sz5 N M G
def off7 (N M G : ℕ) : ℕ := off6 N M G + sz6 N M

/-- Total number of nodes in the Pure-Circuit instance over `richGates`. -/
def totalNodes (N M G : ℕ) : ℕ := off7 N M G + sz7 N M

/-! ### Raw `ℕ` node index formulas -/

def origIdx (M i j : ℕ) : ℕ := i * unaryBits M + j
def constIdx (N M t : ℕ) : ℕ := off1 N M + t
def leafIdx (N M i j k : ℕ) : ℕ := off2 N M + ((i * unaryBits M + j) * numCopies N M + k)
def midIdx (N M i j t : ℕ) : ℕ := off3 N M + ((i * unaryBits M + j) * (numCopies N M - 2) + t)
def adderIdx (N M k i j r q : ℕ) : ℕ :=
  off4 N M + ((((k * N + i) * unaryBits M + j) * width M + r) * 4 + q)
def cgateIdx (N M G k g : ℕ) : ℕ := off5 N M + (k * G + g)
def coutIdx (N M G k i : ℕ) : ℕ := off6 N M G + (k * N + i)
def sortIdx (N M G i s p q : ℕ) : ℕ :=
  off7 N M G + (((i * numCopies N M + s) * (numCopies N M - 1) + p) * 2 + q)

/-- Node index of the unconditional constant `0` node (`constIdx N M 6`). -/
abbrev const0Idx (N M : ℕ) : ℕ := constIdx N M 6

/-- Node index of the unconditional constant `1` node (`constIdx N M 7`). -/
abbrev const1Idx (N M : ℕ) : ℕ := constIdx N M 7

/-- Input `a_r` to half-adder cell `(k, i, j, r)`. -/
def adderInAIdx (N M k i j r : ℕ) : ℕ :=
  if j = 0 then const0Idx N M else adderIdx N M k i (j - 1) r 3

/-- Input `c_r` (carry) to half-adder cell `(k, i, j, r)`. -/
def adderInCIdx (N M k i j r : ℕ) : ℕ :=
  if r = 0 then leafIdx N M i j k else adderIdx N M k i j (r - 1) 0

/-- Node index representing wire `a` (`< N * width M + G`) in copy `k` of circuit `C`. -/
def wireNodeIdx (N M G k a : ℕ) : ℕ :=
  if a < N * width M then
    adderIdx N M k (a / width M) (unaryBits M - 1) (a % width M) 3
  else
    cgateIdx N M G k (a - N * width M)

/-- Node index of wire `p` (`< K`) entering pass `s` (`≤ K`) of coordinate `i`'s sorter. -/
def sortWireIdx (N M G i s p : ℕ) : ℕ :=
  if s = 0 then coutIdx N M G p i
  else if p < numCopies N M - 1 then sortIdx N M G i (s - 1) p 0
  else sortIdx N M G i (s - 1) (numCopies N M - 2) 1

/-- Node index of the running carry wire at step `p` (`< K - 1`) of pass `s` (`< K`). -/
def sortCurIdx (N M G i s p : ℕ) : ℕ :=
  if p = 0 then sortWireIdx N M G i s 0
  else sortIdx N M G i s (p - 1) 1

/-! ### Block bounds and injectivity lemmas -/

theorem origIdx_lt {N M i j : ℕ} (hi : i < N) (hj : j < unaryBits M) :
    origIdx M i j < off1 N M :=
  mixedRadix_lt hi hj

theorem constIdx_ge {N M t : ℕ} : off1 N M ≤ constIdx N M t := Nat.le_add_right _ _

theorem constIdx_lt {N M t : ℕ} (ht : t < 8) : constIdx N M t < off2 N M := by
  unfold constIdx off2 sz1; omega

theorem leafIdx_ge {N M i j k : ℕ} : off2 N M ≤ leafIdx N M i j k := Nat.le_add_right _ _

theorem leafIdx_lt {N M i j k : ℕ} (hi : i < N) (hj : j < unaryBits M) (hk : k < numCopies N M) :
    leafIdx N M i j k < off3 N M := by
  unfold leafIdx off3 sz2
  have h1 := mixedRadix_lt hi hj
  have h2 := mixedRadix_lt h1 hk
  omega

theorem midIdx_ge {N M i j t : ℕ} : off3 N M ≤ midIdx N M i j t := Nat.le_add_right _ _

theorem midIdx_lt {N M i j t : ℕ} (hi : i < N) (hj : j < unaryBits M)
    (ht : t < numCopies N M - 2) : midIdx N M i j t < off4 N M := by
  unfold midIdx off4 sz3
  have h1 := mixedRadix_lt hi hj
  have h2 := mixedRadix_lt h1 ht
  omega

theorem adderIdx_ge {N M k i j r q : ℕ} : off4 N M ≤ adderIdx N M k i j r q :=
  Nat.le_add_right _ _

theorem adderIdx_lt {N M k i j r q : ℕ} (hk : k < numCopies N M) (hi : i < N)
    (hj : j < unaryBits M) (hr : r < width M) (hq : q < 4) :
    adderIdx N M k i j r q < off5 N M := by
  unfold adderIdx off5 sz4
  have h1 := mixedRadix_lt hk hi
  have h2 := mixedRadix_lt h1 hj
  have h3 := mixedRadix_lt h2 hr
  have h4 := mixedRadix_lt h3 hq
  omega

theorem cgateIdx_ge {N M G k g : ℕ} : off5 N M ≤ cgateIdx N M G k g := Nat.le_add_right _ _

theorem cgateIdx_lt {N M G k g : ℕ} (hk : k < numCopies N M) (hg : g < G) :
    cgateIdx N M G k g < off6 N M G := by
  unfold cgateIdx off6 sz5
  have h1 := mixedRadix_lt hk hg
  omega

theorem coutIdx_ge {N M G k i : ℕ} : off6 N M G ≤ coutIdx N M G k i := Nat.le_add_right _ _

theorem coutIdx_lt {N M G k i : ℕ} (hk : k < numCopies N M) (hi : i < N) :
    coutIdx N M G k i < off7 N M G := by
  unfold coutIdx off7 sz6
  have h1 := mixedRadix_lt hk hi
  omega

theorem sortIdx_ge {N M G i s p q : ℕ} : off7 N M G ≤ sortIdx N M G i s p q :=
  Nat.le_add_right _ _

theorem sortIdx_lt {N M G i s p q : ℕ} (hi : i < N) (hs : s < numCopies N M)
    (hp : p < numCopies N M - 1) (hq : q < 2) :
    sortIdx N M G i s p q < totalNodes N M G := by
  unfold sortIdx totalNodes sz7
  have h1 := mixedRadix_lt hi hs
  have h2 := mixedRadix_lt h1 hp
  have h3 := mixedRadix_lt h2 hq
  omega

theorem off_mono (N M G : ℕ) :
    off1 N M ≤ off2 N M ∧ off2 N M ≤ off3 N M ∧ off3 N M ≤ off4 N M ∧
    off4 N M ≤ off5 N M ∧ off5 N M ≤ off6 N M G ∧ off6 N M G ≤ off7 N M G ∧
    off7 N M G ≤ totalNodes N M G :=
  ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
    Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩

theorem origIdx_lt_total {N M G i j : ℕ} (hi : i < N) (hj : j < unaryBits M) :
    origIdx M i j < totalNodes N M G := by
  have := origIdx_lt hi hj; have := off_mono N M G; omega

theorem constIdx_lt_total {N M G t : ℕ} (ht : t < 8) :
    constIdx N M t < totalNodes N M G := by
  have := constIdx_lt (N := N) (M := M) ht; have := off_mono N M G; omega

theorem leafIdx_lt_total {N M G i j k : ℕ} (hi : i < N) (hj : j < unaryBits M)
    (hk : k < numCopies N M) : leafIdx N M i j k < totalNodes N M G := by
  have := leafIdx_lt hi hj hk; have := off_mono N M G; omega

theorem midIdx_lt_total {N M G i j t : ℕ} (hi : i < N) (hj : j < unaryBits M)
    (ht : t < numCopies N M - 2) : midIdx N M i j t < totalNodes N M G := by
  have := midIdx_lt hi hj ht; have := off_mono N M G; omega

theorem adderIdx_lt_total {N M G k i j r q : ℕ} (hk : k < numCopies N M) (hi : i < N)
    (hj : j < unaryBits M) (hr : r < width M) (hq : q < 4) :
    adderIdx N M k i j r q < totalNodes N M G := by
  have := adderIdx_lt hk hi hj hr hq; have := off_mono N M G; omega

theorem cgateIdx_lt_total {N M G k g : ℕ} (hk : k < numCopies N M) (hg : g < G) :
    cgateIdx N M G k g < totalNodes N M G := by
  have := cgateIdx_lt hk hg; have := off_mono N M G; omega

theorem coutIdx_lt_total {N M G k i : ℕ} (hk : k < numCopies N M) (hi : i < N) :
    coutIdx N M G k i < totalNodes N M G := by
  have := coutIdx_lt (G := G) hk hi; have := off_mono N M G; omega

theorem adderInAIdx_lt_total {N M G k i j r : ℕ} (hk : k < numCopies N M) (hi : i < N)
    (hj : j < unaryBits M) (hr : r < width M) :
    adderInAIdx N M k i j r < totalNodes N M G := by
  unfold adderInAIdx
  split_ifs with h0
  · exact constIdx_lt_total (by omega)
  · exact adderIdx_lt_total hk hi (by omega) hr (by omega)

theorem adderInCIdx_lt_total {N M G k i j r : ℕ} (hk : k < numCopies N M) (hi : i < N)
    (hj : j < unaryBits M) (hr : r < width M) :
    adderInCIdx N M k i j r < totalNodes N M G := by
  unfold adderInCIdx
  split_ifs with h0
  · exact leafIdx_lt_total hi hj hk
  · exact adderIdx_lt_total hk hi hj (by omega) (by omega)

theorem wireNodeIdx_lt_total {N M G k a : ℕ} (hM : 2 ≤ M) (hk : k < numCopies N M)
    (ha : a < N * width M + G) : wireNodeIdx N M G k a < totalNodes N M G := by
  unfold wireNodeIdx
  have hw := width_pos hM
  have hb := unaryBits_pos hM
  split_ifs with hlt
  · exact adderIdx_lt_total hk (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt))
      (by omega) (Nat.mod_lt a hw) (by omega)
  · exact cgateIdx_lt_total hk (by omega)

theorem sortWireIdx_lt_total {N M G i s p : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) (hi : i < N)
    (hs : s ≤ numCopies N M) (hp : p < numCopies N M) :
    sortWireIdx N M G i s p < totalNodes N M G := by
  unfold sortWireIdx
  have hK := numCopies_ge_six hN hM
  split_ifs with h0 hlt
  · exact coutIdx_lt_total hp hi
  · exact sortIdx_lt hi (by omega) hlt (by omega)
  · exact sortIdx_lt hi (by omega) (by omega) (by omega)

theorem sortCurIdx_lt_total {N M G i s p : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) (hi : i < N)
    (hs : s < numCopies N M) (hp : p < numCopies N M - 1) :
    sortCurIdx N M G i s p < totalNodes N M G := by
  unfold sortCurIdx
  have hK := numCopies_ge_six hN hM
  split_ifs with h0
  · exact sortWireIdx_lt_total hN hM hi (by omega) (by omega)
  · exact sortIdx_lt hi hs (by omega) (by omega)

/-! ### Within-block injectivity -/

theorem origIdx_inj {M i₁ i₂ j₁ j₂ : ℕ} (hj₁ : j₁ < unaryBits M) (hj₂ : j₂ < unaryBits M)
    (h : origIdx M i₁ j₁ = origIdx M i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ :=
  mixedRadix_inj hj₁ hj₂ h

theorem leafIdx_inj {N M i₁ i₂ j₁ j₂ k₁ k₂ : ℕ}
    (hj₁ : j₁ < unaryBits M) (hj₂ : j₂ < unaryBits M)
    (hk₁ : k₁ < numCopies N M) (hk₂ : k₂ < numCopies N M)
    (h : leafIdx N M i₁ j₁ k₁ = leafIdx N M i₂ j₂ k₂) : i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ := by
  unfold leafIdx at h
  obtain ⟨hij, hk⟩ := mixedRadix_inj hk₁ hk₂ (Nat.add_left_cancel h)
  obtain ⟨hi, hj⟩ := mixedRadix_inj hj₁ hj₂ hij
  exact ⟨hi, hj, hk⟩

theorem midIdx_inj {N M i₁ i₂ j₁ j₂ t₁ t₂ : ℕ}
    (hj₁ : j₁ < unaryBits M) (hj₂ : j₂ < unaryBits M)
    (ht₁ : t₁ < numCopies N M - 2) (ht₂ : t₂ < numCopies N M - 2)
    (h : midIdx N M i₁ j₁ t₁ = midIdx N M i₂ j₂ t₂) : i₁ = i₂ ∧ j₁ = j₂ ∧ t₁ = t₂ := by
  unfold midIdx at h
  obtain ⟨hij, ht⟩ := mixedRadix_inj ht₁ ht₂ (Nat.add_left_cancel h)
  obtain ⟨hi, hj⟩ := mixedRadix_inj hj₁ hj₂ hij
  exact ⟨hi, hj, ht⟩

theorem adderIdx_inj {N M k₁ k₂ i₁ i₂ j₁ j₂ r₁ r₂ q₁ q₂ : ℕ}
    (hi₁ : i₁ < N) (hi₂ : i₂ < N) (hj₁ : j₁ < unaryBits M) (hj₂ : j₂ < unaryBits M)
    (hr₁ : r₁ < width M) (hr₂ : r₂ < width M) (hq₁ : q₁ < 4) (hq₂ : q₂ < 4)
    (h : adderIdx N M k₁ i₁ j₁ r₁ q₁ = adderIdx N M k₂ i₂ j₂ r₂ q₂) :
    k₁ = k₂ ∧ i₁ = i₂ ∧ j₁ = j₂ ∧ r₁ = r₂ ∧ q₁ = q₂ := by
  unfold adderIdx at h
  obtain ⟨h3, hq⟩ := mixedRadix_inj hq₁ hq₂ (Nat.add_left_cancel h)
  obtain ⟨h2, hr⟩ := mixedRadix_inj hr₁ hr₂ h3
  obtain ⟨h1, hj⟩ := mixedRadix_inj hj₁ hj₂ h2
  obtain ⟨hk, hi⟩ := mixedRadix_inj hi₁ hi₂ h1
  exact ⟨hk, hi, hj, hr, hq⟩

theorem cgateIdx_inj {N M G k₁ k₂ g₁ g₂ : ℕ} (hg₁ : g₁ < G) (hg₂ : g₂ < G)
    (h : cgateIdx N M G k₁ g₁ = cgateIdx N M G k₂ g₂) : k₁ = k₂ ∧ g₁ = g₂ :=
  mixedRadix_inj hg₁ hg₂ (Nat.add_left_cancel h)

theorem coutIdx_inj {N M G k₁ k₂ i₁ i₂ : ℕ} (hi₁ : i₁ < N) (hi₂ : i₂ < N)
    (h : coutIdx N M G k₁ i₁ = coutIdx N M G k₂ i₂) : k₁ = k₂ ∧ i₁ = i₂ :=
  mixedRadix_inj hi₁ hi₂ (Nat.add_left_cancel h)

theorem sortIdx_inj {N M G i₁ i₂ s₁ s₂ p₁ p₂ q₁ q₂ : ℕ}
    (hs₁ : s₁ < numCopies N M) (hs₂ : s₂ < numCopies N M)
    (hp₁ : p₁ < numCopies N M - 1) (hp₂ : p₂ < numCopies N M - 1)
    (hq₁ : q₁ < 2) (hq₂ : q₂ < 2)
    (h : sortIdx N M G i₁ s₁ p₁ q₁ = sortIdx N M G i₂ s₂ p₂ q₂) :
    i₁ = i₂ ∧ s₁ = s₂ ∧ p₁ = p₂ ∧ q₁ = q₂ := by
  unfold sortIdx at h
  obtain ⟨h2, hq⟩ := mixedRadix_inj hq₁ hq₂ (Nat.add_left_cancel h)
  obtain ⟨h1, hp⟩ := mixedRadix_inj hp₁ hp₂ h2
  obtain ⟨hi, hs⟩ := mixedRadix_inj hs₁ hs₂ h1
  exact ⟨hi, hs, hp, hq⟩

/-! ### Key distinctness lemmas for gate inputs -/

theorem adderInAIdx_ne_adderInCIdx {N M k i j r : ℕ}
    (hk : k < numCopies N M) (hi : i < N) (hj : j < unaryBits M) (hr : r < width M) :
    adderInAIdx N M k i j r ≠ adderInCIdx N M k i j r := by
  unfold adderInAIdx adderInCIdx const0Idx
  have hm := off_mono N M 0
  split_ifs with h1 h2 h2
  · have := constIdx_lt (N := N) (M := M) (t := 6) (by omega)
    have := leafIdx_ge (N := N) (M := M) (i := i) (j := j) (k := k)
    omega
  · have := constIdx_lt (N := N) (M := M) (t := 6) (by omega)
    have := adderIdx_ge (N := N) (M := M) (k := k) (i := i) (j := j) (r := r - 1) (q := 0)
    omega
  · have := leafIdx_lt hi hj hk
    have := adderIdx_ge (N := N) (M := M) (k := k) (i := i) (j := j - 1) (r := r) (q := 3)
    omega
  · intro heq
    have := adderIdx_inj hi hi (by omega) hj hr (by omega) (by omega) (by omega) heq
    omega

theorem adderInAIdx_lt_adderIdx {N M k i j r q : ℕ}
    (_hk : k < numCopies N M) (_hi : i < N) (_hj : j < unaryBits M) (hr : r < width M) :
    adderInAIdx N M k i j r < adderIdx N M k i j r q := by
  unfold adderInAIdx const0Idx
  have hm := off_mono N M 0
  split_ifs with h0
  · have := constIdx_lt (N := N) (M := M) (t := 6) (by omega)
    have := adderIdx_ge (N := N) (M := M) (k := k) (i := i) (j := j) (r := r) (q := q)
    omega
  · unfold adderIdx
    have hstep : (k * N + i) * unaryBits M + (j - 1) + 1 ≤ (k * N + i) * unaryBits M + j := by
      omega
    have hmul : (((k * N + i) * unaryBits M + (j - 1)) * width M + r) * 4 + 3 <
        (((k * N + i) * unaryBits M + j) * width M + r) * 4 + q := by
      have h1 : (((k * N + i) * unaryBits M + (j - 1)) + 1) * width M ≤
          ((k * N + i) * unaryBits M + j) * width M :=
        Nat.mul_le_mul_right (width M) hstep
      nlinarith
    omega

theorem adderInCIdx_lt_adderIdx {N M k i j r q : ℕ}
    (hk : k < numCopies N M) (hi : i < N) (hj : j < unaryBits M) (_hr : r < width M) :
    adderInCIdx N M k i j r < adderIdx N M k i j r q := by
  unfold adderInCIdx
  have hm := off_mono N M 0
  split_ifs with h0
  · have := leafIdx_lt hi hj hk
    have := adderIdx_ge (N := N) (M := M) (k := k) (i := i) (j := j) (r := r) (q := q)
    omega
  · unfold adderIdx
    have : ((((k * N + i) * unaryBits M + j) * width M + (r - 1)) * 4 + 0) <
        ((((k * N + i) * unaryBits M + j) * width M + r) * 4 + q) := by
      omega
    omega

theorem wireNodeIdx_lt_cgateIdx {N M G k g a : ℕ} (hM : 2 ≤ M)
    (hk : k < numCopies N M) (ha : a < N * width M + g) :
    wireNodeIdx N M G k a < cgateIdx N M G k g := by
  unfold wireNodeIdx
  have hw := width_pos hM
  have hb := unaryBits_pos hM
  split_ifs with hlt
  · have h1 := adderIdx_lt hk (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt))
      (by omega : unaryBits M - 1 < unaryBits M) (Nat.mod_lt a hw) (by omega : 3 < 4)
    have h2 := cgateIdx_ge (N := N) (M := M) (G := G) (k := k) (g := g)
    omega
  · unfold cgateIdx
    omega

theorem wireNodeIdx_lt_coutIdx {N M G k i a : ℕ} (hM : 2 ≤ M)
    (hk : k < numCopies N M) (ha : a < N * width M + G) :
    wireNodeIdx N M G k a < coutIdx N M G k i := by
  unfold wireNodeIdx
  have hw := width_pos hM
  have hb := unaryBits_pos hM
  have hm := off_mono N M G
  split_ifs with hlt
  · have h1 := adderIdx_lt hk (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt))
      (by omega : unaryBits M - 1 < unaryBits M) (Nat.mod_lt a hw) (by omega : 3 < 4)
    have h2 := coutIdx_ge (N := N) (M := M) (G := G) (k := k) (i := i)
    omega
  · have h1 := cgateIdx_lt hk (by omega : a - N * width M < G)
    have h2 := coutIdx_ge (N := N) (M := M) (G := G) (k := k) (i := i)
    omega

theorem sortWireIdx_lt_sortIdx {N M G i s p p' q : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hi : i < N) (_hs : s < numCopies N M) (hp : p < numCopies N M) :
    sortWireIdx N M G i s p < sortIdx N M G i s p' q := by
  unfold sortWireIdx
  have hK := numCopies_ge_six hN hM
  split_ifs with h0 hlt
  · have h1 := coutIdx_lt (G := G) hp hi
    have h2 := sortIdx_ge (N := N) (M := M) (G := G) (i := i) (s := s) (p := p') (q := q)
    omega
  · unfold sortIdx
    have h1 : (i * numCopies N M + (s - 1)) + 1 ≤ i * numCopies N M + s := by omega
    have h2 : ((i * numCopies N M + (s - 1)) + 1) * (numCopies N M - 1) ≤
        (i * numCopies N M + s) * (numCopies N M - 1) :=
      Nat.mul_le_mul_right _ h1
    nlinarith
  · unfold sortIdx
    have h1 : (i * numCopies N M + (s - 1)) + 1 ≤ i * numCopies N M + s := by omega
    have h2 : ((i * numCopies N M + (s - 1)) + 1) * (numCopies N M - 1) ≤
        (i * numCopies N M + s) * (numCopies N M - 1) :=
      Nat.mul_le_mul_right _ h1
    have h3 : (i * numCopies N M + (s - 1)) * (numCopies N M - 1) + (numCopies N M - 2) <
        (i * numCopies N M + s) * (numCopies N M - 1) + p' := by
      have : numCopies N M - 2 + 1 = numCopies N M - 1 := by omega
      nlinarith
    omega

theorem sortCurIdx_lt_sortIdx {N M G i s p q : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hi : i < N) (hs : s < numCopies N M) (_hp : p < numCopies N M - 1) :
    sortCurIdx N M G i s p < sortIdx N M G i s p q := by
  unfold sortCurIdx
  have hK := numCopies_ge_six hN hM
  split_ifs with h0
  · exact sortWireIdx_lt_sortIdx hN hM hi hs (by omega)
  · unfold sortIdx; omega

theorem sortCurIdx_ne_sortWireIdx {N M G i s p : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hi : i < N) (hs : s < numCopies N M) (hp : p < numCopies N M - 1) :
    sortCurIdx N M G i s p ≠ sortWireIdx N M G i s (p + 1) := by
  have hK := numCopies_ge_six hN hM
  unfold sortCurIdx
  split_ifs with h0
  · subst h0
    unfold sortWireIdx
    by_cases hs0 : s = 0
    · simp only [hs0, ↓reduceIte]
      intro heq
      have := coutIdx_inj hi hi heq
      omega
    · have h0lt : 0 < numCopies N M - 1 := by omega
      have h1lt : 1 < numCopies N M - 1 := by omega
      simp only [hs0, ↓reduceIte, h0lt, h1lt]
      intro heq
      have := sortIdx_inj (by omega) (by omega) h0lt h1lt (by omega) (by omega) heq
      omega
  · have hlt : sortWireIdx N M G i s (p + 1) < sortIdx N M G i s (p - 1) 1 :=
      sortWireIdx_lt_sortIdx hN hM hi hs (by omega)
    omega

/-! ### Construction of the Pure-Circuit gate list for a `CircuitInstance` -/

section Build

variable {N M : ℕ}

/-- Shorthand for total nodes of the constructed Pure-Circuit instance. -/
abbrev nNodes (N M : ℕ) (C : LabelCircuit N M) : ℕ := totalNodes N M C.size

/-- Node `orig(i, j)` in `Fin (nNodes N M C)`. -/
def origNode (C : LabelCircuit N M) (i : Fin N) (j : Fin (unaryBits M)) : Fin (nNodes N M C) :=
  ⟨origIdx M i.val j.val, origIdx_lt_total i.isLt j.isLt⟩

/-- Node `const(t)` (`t < 8`) in `Fin (nNodes N M C)`. -/
def constNode (C : LabelCircuit N M) (t : Fin 8) : Fin (nNodes N M C) :=
  ⟨constIdx N M t.val, constIdx_lt_total t.isLt⟩

/-- Node `leaf(i, j, k)` in `Fin (nNodes N M C)`. -/
def leafNode (C : LabelCircuit N M) (i : Fin N) (j : Fin (unaryBits M))
    (k : Fin (numCopies N M)) : Fin (nNodes N M C) :=
  ⟨leafIdx N M i.val j.val k.val, leafIdx_lt_total i.isLt j.isLt k.isLt⟩

/-- Node `mid(i, j, t)` in `Fin (nNodes N M C)`. -/
def midNode (C : LabelCircuit N M) (i : Fin N) (j : Fin (unaryBits M))
    (t : Fin (numCopies N M - 2)) : Fin (nNodes N M C) :=
  ⟨midIdx N M i.val j.val t.val, midIdx_lt_total i.isLt j.isLt t.isLt⟩

/-- Node `adder(k, i, j, r, q)` in `Fin (nNodes N M C)`. -/
def adderNode (C : LabelCircuit N M) (k : Fin (numCopies N M)) (i : Fin N)
    (j : Fin (unaryBits M)) (r : Fin (width M)) (q : Fin 4) : Fin (nNodes N M C) :=
  ⟨adderIdx N M k.val i.val j.val r.val q.val,
    adderIdx_lt_total k.isLt i.isLt j.isLt r.isLt q.isLt⟩

/-- Node `cgate(k, g)` in `Fin (nNodes N M C)`. -/
def cgateNode (C : LabelCircuit N M) (k : Fin (numCopies N M)) (g : Fin C.size) :
    Fin (nNodes N M C) :=
  ⟨cgateIdx N M C.size k.val g.val, cgateIdx_lt_total k.isLt g.isLt⟩

/-- Node `cout(k, i)` in `Fin (nNodes N M C)`. -/
def coutNode (C : LabelCircuit N M) (k : Fin (numCopies N M)) (i : Fin N) :
    Fin (nNodes N M C) :=
  ⟨coutIdx N M C.size k.val i.val, coutIdx_lt_total k.isLt i.isLt⟩

/-- Node `sort(i, s, p, q)` in `Fin (nNodes N M C)`. -/
def sortNode (C : LabelCircuit N M) (i : Fin N) (s : Fin (numCopies N M))
    (p : Fin (numCopies N M - 1)) (q : Fin 2) : Fin (nNodes N M C) :=
  ⟨sortIdx N M C.size i.val s.val p.val q.val, sortIdx_lt i.isLt s.isLt p.isLt q.isLt⟩

/-- Node for wire `w : Wire (N * width M) C.size` in copy `k`. -/
def wireNode (hM : 2 ≤ M) (C : LabelCircuit N M) (k : Fin (numCopies N M))
    (w : Wire (N * width M) C.size) : Fin (nNodes N M C) :=
  ⟨wireNodeIdx N M C.size k.val w.toNat, wireNodeIdx_lt_total hM k.isLt w.toNat_lt⟩

/-- Node for wire `p` entering pass `s ≤ K` of coordinate `i`'s sorting network. -/
def sortWireNode (hN : 2 ≤ N) (hM : 2 ≤ M) (C : LabelCircuit N M)
    (i : Fin N) (s : ℕ) (hs : s ≤ numCopies N M) (p : Fin (numCopies N M)) :
    Fin (nNodes N M C) :=
  ⟨sortWireIdx N M C.size i.val s p.val, sortWireIdx_lt_total hN hM i.isLt hs p.isLt⟩

/-- Stage 4 gates: copy `w_i^((j+1)*stride)` back into `orig(i, j)`. -/
def stage4Gate (hN : 2 ≤ N) (hM : 2 ≤ M) (C : LabelCircuit N M)
    (i : Fin N) (j : Fin (unaryBits M)) : Gate (nNodes N M C) :=
  .copy (sortWireNode hN hM C i (numCopies N M) le_rfl ⟨selIdx N M j.val, selIdx_lt j.isLt⟩)
    (origNode C i j)

def stage4Gates (hN : 2 ≤ N) (hM : 2 ≤ M) (C : LabelCircuit N M) :
    List (Gate (nNodes N M C)) :=
  (List.finRange N).flatMap fun i =>
    (List.finRange (unaryBits M)).map fun j => stage4Gate hN hM C i j

/-- Stage 0 gates: unconditional constant `0` (`constNode 6`) and `1` (`constNode 7`)
rooted at `orig(0, 0)`. -/
def stage0Gates (hN : 2 ≤ N) (hM : 2 ≤ M) (C : LabelCircuit N M) :
    List (Gate (nNodes N M C)) :=
  let r := origNode C ⟨0, by omega⟩ ⟨0, unaryBits_pos hM⟩
  [ .purify r (constNode C 0) (constNode C 1),
    .not (constNode C 0) (constNode C 2),
    .not (constNode C 1) (constNode C 3),
    .and (constNode C 0) (constNode C 2) (constNode C 4),
    .and (constNode C 1) (constNode C 3) (constNode C 5),
    .and (constNode C 4) (constNode C 5) (constNode C 6),
    .not (constNode C 6) (constNode C 7) ]

/-- Stage 1 gate `t < K - 1` of the `PURIFY` comb for `(i, j)`. -/
def stage1Gate (hN : 2 ≤ N) (hM : 2 ≤ M) (C : LabelCircuit N M)
    (i : Fin N) (j : Fin (unaryBits M)) (t : Fin (numCopies N M - 1)) :
    Gate (nNodes N M C) :=
  let hK := numCopies_ge_six hN hM
  let inp : Fin (nNodes N M C) :=
    if h0 : t.val = 0 then origNode C i j
    else midNode C i j ⟨t.val - 1, by omega⟩
  let out1 : Fin (nNodes N M C) := leafNode C i j ⟨t.val, by omega⟩
  let out2 : Fin (nNodes N M C) :=
    if hlast : t.val < numCopies N M - 2 then midNode C i j ⟨t.val, hlast⟩
    else leafNode C i j ⟨numCopies N M - 1, by omega⟩
  .purify inp out1 out2

def stage1Gates (hN : 2 ≤ N) (hM : 2 ≤ M) (C : LabelCircuit N M) :
    List (Gate (nNodes N M C)) :=
  (List.finRange N).flatMap fun i =>
    (List.finRange (unaryBits M)).flatMap fun j =>
      (List.finRange (numCopies N M - 1)).map fun t => stage1Gate hN hM C i j t

/-- Stage 2a gates: the four half-adder gates at `(k, i, j, r)`. -/
def stage2aCell (C : LabelCircuit N M) (k : Fin (numCopies N M)) (i : Fin N)
    (j : Fin (unaryBits M)) (r : Fin (width M)) : List (Gate (nNodes N M C)) :=
  let a : Fin (nNodes N M C) :=
    ⟨adderInAIdx N M k.val i.val j.val r.val, adderInAIdx_lt_total k.isLt i.isLt j.isLt r.isLt⟩
  let c : Fin (nNodes N M C) :=
    ⟨adderInCIdx N M k.val i.val j.val r.val, adderInCIdx_lt_total k.isLt i.isLt j.isLt r.isLt⟩
  let cNext := adderNode C k i j r 0
  let orAC  := adderNode C k i j r 1
  let notC  := adderNode C k i j r 2
  let sumB  := adderNode C k i j r 3
  [ .and a c cNext,
    .or a c orAC,
    .not cNext notC,
    .and orAC notC sumB ]

def stage2aGates (C : LabelCircuit N M) : List (Gate (nNodes N M C)) :=
  (List.finRange (numCopies N M)).flatMap fun k =>
    (List.finRange N).flatMap fun i =>
      (List.finRange (unaryBits M)).flatMap fun j =>
        (List.finRange (width M)).flatMap fun r => stage2aCell C k i j r

/-- Stage 2b gate: translate gate `g` of `C.program` in copy `k`. -/
def stage2bGate (hM : 2 ≤ M) (C : LabelCircuit N M)
    (k : Fin (numCopies N M)) (g : Fin C.size) : Gate (nNodes N M C) :=
  let line := C.program.lines g
  let out := cgateNode C k g
  match hop : line.op with
  | .const false => .copy (constNode C 6) out
  | .const true  => .copy (constNode C 7) out
  | .not =>
    let w0 := wireNode hM C k (line.wires (hop ▸ (0 : Fin 1)))
    .not w0 out
  | .and =>
    let w0 := wireNode hM C k (line.wires (hop ▸ (0 : Fin 2)))
    let w1 := wireNode hM C k (line.wires (hop ▸ (1 : Fin 2)))
    if w0 = w1 then .copy w0 out else .and w0 w1 out
  | .or =>
    let w0 := wireNode hM C k (line.wires (hop ▸ (0 : Fin 2)))
    let w1 := wireNode hM C k (line.wires (hop ▸ (1 : Fin 2)))
    if w0 = w1 then .copy w0 out else .or w0 w1 out

def stage2bGates (hM : 2 ≤ M) (C : LabelCircuit N M) : List (Gate (nNodes N M C)) :=
  (List.finRange (numCopies N M)).flatMap fun k =>
    (List.finRange C.size).map fun g => stage2bGate hM C k g

/-- Stage 2c gate: copy designated output `i` of copy `k` into `cout(k, i)`. -/
def stage2cGate (hM : 2 ≤ M) (C : LabelCircuit N M)
    (k : Fin (numCopies N M)) (i : Fin N) : Gate (nNodes N M C) :=
  .copy (wireNode hM C k (C.outputs i)) (coutNode C k i)

def stage2cGates (hM : 2 ≤ M) (C : LabelCircuit N M) : List (Gate (nNodes N M C)) :=
  (List.finRange (numCopies N M)).flatMap fun k =>
    (List.finRange N).map fun i => stage2cGate hM C k i

/-- Stage 3 gates: one `AND`/`OR` comparator at `(i, s, p)` of the bubble-sort network. -/
def stage3Cell (hN : 2 ≤ N) (hM : 2 ≤ M) (C : LabelCircuit N M)
    (i : Fin N) (s : Fin (numCopies N M)) (p : Fin (numCopies N M - 1)) :
    List (Gate (nNodes N M C)) :=
  let hK := numCopies_ge_six hN hM
  let cur : Fin (nNodes N M C) :=
    ⟨sortCurIdx N M C.size i.val s.val p.val, sortCurIdx_lt_total hN hM i.isLt s.isLt p.isLt⟩
  let nxt : Fin (nNodes N M C) :=
    sortWireNode hN hM C i s.val (by omega) ⟨p.val + 1, by omega⟩
  [ .and cur nxt (sortNode C i s p 0),
    .or cur nxt (sortNode C i s p 1) ]

def stage3Gates (hN : 2 ≤ N) (hM : 2 ≤ M) (C : LabelCircuit N M) :
    List (Gate (nNodes N M C)) :=
  (List.finRange N).flatMap fun i =>
    (List.finRange (numCopies N M)).flatMap fun s =>
      (List.finRange (numCopies N M - 1)).flatMap fun p => stage3Cell hN hM C i s p

/-- Complete list of gates of the constructed Pure-Circuit instance. -/
def buildGates (hN : 2 ≤ N) (hM : 2 ≤ M) (C : LabelCircuit N M) :
    List (Gate (nNodes N M C)) :=
  stage4Gates hN hM C ++ stage0Gates hN hM C ++ stage1Gates hN hM C ++
    stage2aGates C ++ stage2bGates hM C ++ stage2cGates hM C ++ stage3Gates hN hM C

/-! ### Validity of `buildGates`: `allowed`, `distinct`, `output_unique` -/

/-- Every wire read by widened line `g` of a CSLib program has wire number `< n + g`. -/
theorem program_lines_wire_lt {σ : Signature} {n k : ℕ} (p : Program σ n k)
    (g : Fin k) :
    ∀ (a : Fin (σ.Arity (p.lines g).op)), ((p.lines g).wires a).toNat < n + g.val := by
  have hcast : ∀ {m b : ℕ} (l : Line σ n m), (∀ a, (l.wires a).toNat < b) →
      ∀ a, ((l.mapWires Wire.Renaming.castSucc).wires a).toNat < b := by
    intro m b l hl a
    have hwa : (l.wires a).toNat < b := hl a
    change (Wire.Renaming.castSucc (l.wires a)).toNat < b
    rw [Wire.Renaming.castSucc_apply, Wire.toNat_castSucc]
    exact hwa
  induction p with
  | empty => exact Fin.elim0 g
  | @gate k' p line ih =>
    cases g using Fin.lastCases with
    | last =>
      rw [Fin.val_last]
      exact (Program.lines_gate_last p line).symm ▸
        hcast line fun a => (line.wires a).toNat_lt
    | cast g' =>
      rw [Fin.val_castSucc]
      exact (Program.lines_gate_castSucc p line g').symm ▸ hcast (p.lines g') (ih g')

theorem stage4Gates_allowed (hN : 2 ≤ N) (hM : 2 ≤ M) (C : LabelCircuit N M)
    (g : Gate (nNodes N M C)) (hg : g ∈ stage4Gates hN hM C) :
    g.type ∈ richGates := by
  simp only [stage4Gates, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hg
  rcases hg with ⟨i, j, rfl⟩
  simp [stage4Gate, Gate.type, richGates]

theorem stage0Gates_allowed (hN : 2 ≤ N) (hM : 2 ≤ M) (C : LabelCircuit N M)
    (g : Gate (nNodes N M C)) (hg : g ∈ stage0Gates hN hM C) :
    g.type ∈ richGates := by
  simp only [stage0Gates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Gate.type, richGates]

theorem stage1Gates_allowed (hN : 2 ≤ N) (hM : 2 ≤ M) (C : LabelCircuit N M)
    (g : Gate (nNodes N M C)) (hg : g ∈ stage1Gates hN hM C) :
    g.type ∈ richGates := by
  simp only [stage1Gates, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hg
  rcases hg with ⟨i, j, t, rfl⟩
  simp [stage1Gate, Gate.type, richGates]

theorem stage2aGates_allowed (C : LabelCircuit N M)
    (g : Gate (nNodes N M C)) (hg : g ∈ stage2aGates C) :
    g.type ∈ richGates := by
  simp only [stage2aGates, List.mem_flatMap, List.mem_finRange, true_and] at hg
  rcases hg with ⟨k, i, j, r, hg⟩
  simp only [stage2aCell, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp [Gate.type, richGates]

theorem stage2bGates_allowed (hM : 2 ≤ M) (C : LabelCircuit N M)
    (g : Gate (nNodes N M C)) (hg : g ∈ stage2bGates hM C) :
    g.type ∈ richGates := by
  simp only [stage2bGates, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hg
  rcases hg with ⟨k, gi, rfl⟩
  unfold stage2bGate
  dsimp only
  split <;> (try split_ifs) <;> simp [Gate.type, richGates]

theorem stage2cGates_allowed (hM : 2 ≤ M) (C : LabelCircuit N M)
    (g : Gate (nNodes N M C)) (hg : g ∈ stage2cGates hM C) :
    g.type ∈ richGates := by
  simp only [stage2cGates, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hg
  rcases hg with ⟨k, i, rfl⟩
  simp [stage2cGate, Gate.type, richGates]

theorem stage3Gates_allowed (hN : 2 ≤ N) (hM : 2 ≤ M) (C : LabelCircuit N M)
    (g : Gate (nNodes N M C)) (hg : g ∈ stage3Gates hN hM C) :
    g.type ∈ richGates := by
  simp only [stage3Gates, List.mem_flatMap, List.mem_finRange, true_and] at hg
  rcases hg with ⟨i, s, p, hg⟩
  simp only [stage3Cell, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> simp [Gate.type, richGates]

theorem buildGates_allowed (hN : 2 ≤ N) (hM : 2 ≤ M) (C : LabelCircuit N M)
    (g : Gate (nNodes N M C)) (hg : g ∈ buildGates hN hM C) :
    g.type ∈ richGates := by
  simp only [buildGates, List.mem_append] at hg
  rcases hg with (((((hg | hg) | hg) | hg) | hg) | hg) | hg
  · exact stage4Gates_allowed hN hM C g hg
  · exact stage0Gates_allowed hN hM C g hg
  · exact stage1Gates_allowed hN hM C g hg
  · exact stage2aGates_allowed C g hg
  · exact stage2bGates_allowed hM C g hg
  · exact stage2cGates_allowed hM C g hg
  · exact stage3Gates_allowed hN hM C g hg

theorem stage4Gates_distinct (hN : 2 ≤ N) (hM : 2 ≤ M) (C : LabelCircuit N M)
    (g : Gate (nNodes N M C)) (hg : g ∈ stage4Gates hN hM C) :
    g.Distinct := by
  simp only [stage4Gates, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hg
  rcases hg with ⟨i, j, rfl⟩
  simp only [stage4Gate, Gate.Distinct, ne_eq, Fin.ext_iff, sortWireNode, origNode]
  have hK := numCopies_ge_six hN hM
  have hm := off_mono N M C.size
  have h1 := origIdx_lt i.isLt j.isLt
  unfold sortWireIdx
  have hKne : numCopies N M ≠ 0 := by omega
  simp only [hKne, ↓reduceIte]
  split_ifs
  · have h2 := sortIdx_ge (N := N) (M := M) (G := C.size) (i := i.val)
      (s := numCopies N M - 1) (p := selIdx N M j.val) (q := 0)
    omega
  · have h2 := sortIdx_ge (N := N) (M := M) (G := C.size) (i := i.val)
      (s := numCopies N M - 1) (p := numCopies N M - 2) (q := 1)
    omega

theorem stage0Gates_distinct (hN : 2 ≤ N) (hM : 2 ≤ M) (C : LabelCircuit N M)
    (g : Gate (nNodes N M C)) (hg : g ∈ stage0Gates hN hM C) :
    g.Distinct := by
  simp only [stage0Gates, List.mem_cons, List.not_mem_nil, or_false] at hg
  have h1 : origIdx M 0 0 < off1 N M := origIdx_lt (by omega) (unaryBits_pos hM)
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Gate.Distinct, ne_eq, Fin.ext_iff, origNode, constNode, constIdx] <;> omega

theorem stage1Gates_distinct (hN : 2 ≤ N) (hM : 2 ≤ M) (C : LabelCircuit N M)
    (g : Gate (nNodes N M C)) (hg : g ∈ stage1Gates hN hM C) :
    g.Distinct := by
  simp only [stage1Gates, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hg
  rcases hg with ⟨i, j, t, rfl⟩
  simp only [stage1Gate, Gate.Distinct, ne_eq, Fin.ext_iff]
  have hK := numCopies_ge_six hN hM
  have hm := off_mono N M C.size
  have hor := origIdx_lt i.isLt j.isLt
  have hlf1 := leafIdx_lt i.isLt j.isLt (by omega : t.val < numCopies N M)
  have hlf1g := leafIdx_ge (N := N) (M := M) (i := i.val) (j := j.val) (k := t.val)
  split_ifs with h0 hlast hlast
  · have hmg := midIdx_ge (N := N) (M := M) (i := i.val) (j := j.val) (t := t.val)
    simp only [origNode, leafNode, midNode]; omega
  · omega
  · have hmg1 := midIdx_ge (N := N) (M := M) (i := i.val) (j := j.val) (t := t.val - 1)
    have hmg2 := midIdx_ge (N := N) (M := M) (i := i.val) (j := j.val) (t := t.val)
    simp only [midNode, leafNode]
    refine ⟨by omega, ?_, by omega⟩
    intro heq
    have := midIdx_inj j.isLt j.isLt (by omega) hlast heq
    omega
  · have hmg1 := midIdx_ge (N := N) (M := M) (i := i.val) (j := j.val) (t := t.val - 1)
    have hlf2 := leafIdx_lt i.isLt j.isLt (by omega : numCopies N M - 1 < numCopies N M)
    simp only [midNode, leafNode]
    refine ⟨by omega, by omega, ?_⟩
    intro heq
    have := leafIdx_inj j.isLt j.isLt (by omega) (by omega) heq
    omega

theorem stage2aGates_distinct (C : LabelCircuit N M)
    (g : Gate (nNodes N M C)) (hg : g ∈ stage2aGates C) :
    g.Distinct := by
  simp only [stage2aGates, List.mem_flatMap, List.mem_finRange, true_and] at hg
  rcases hg with ⟨k, i, j, r, hg⟩
  simp only [stage2aCell, List.mem_cons, List.not_mem_nil, or_false] at hg
  have hne := adderInAIdx_ne_adderInCIdx k.isLt i.isLt j.isLt r.isLt
  have ha0 := adderInAIdx_lt_adderIdx (q := 0) k.isLt i.isLt j.isLt r.isLt
  have hc0 := adderInCIdx_lt_adderIdx (q := 0) k.isLt i.isLt j.isLt r.isLt
  have ha1 := adderInAIdx_lt_adderIdx (q := 1) k.isLt i.isLt j.isLt r.isLt
  have hc1 := adderInCIdx_lt_adderIdx (q := 1) k.isLt i.isLt j.isLt r.isLt
  rcases hg with rfl | rfl | rfl | rfl <;>
    simp only [Gate.Distinct, ne_eq, Fin.ext_iff, adderNode, adderIdx] at * <;> omega

theorem stage2bGates_distinct (hM : 2 ≤ M) (C : LabelCircuit N M)
    (g : Gate (nNodes N M C)) (hg : g ∈ stage2bGates hM C) :
    g.Distinct := by
  simp only [stage2bGates, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hg
  rcases hg with ⟨k, gi, rfl⟩
  unfold stage2bGate
  dsimp only
  have hm := off_mono N M C.size
  split
  · simp only [Gate.Distinct, ne_eq, Fin.ext_iff, constNode, cgateNode]
    have h6 : (constIdx N M (6 : Fin 8).val) < off2 N M := constIdx_lt (by omega)
    have hcg := cgateIdx_ge (N := N) (M := M) (G := C.size) (k := k.val) (g := gi.val)
    omega
  · simp only [Gate.Distinct, ne_eq, Fin.ext_iff, constNode, cgateNode]
    have h7 : (constIdx N M (7 : Fin 8).val) < off2 N M := constIdx_lt (by omega)
    have hcg := cgateIdx_ge (N := N) (M := M) (G := C.size) (k := k.val) (g := gi.val)
    omega
  · rename_i hop
    simp only [Gate.Distinct, ne_eq, Fin.ext_iff, wireNode, cgateNode]
    have hlt := wireNodeIdx_lt_cgateIdx (G := C.size) hM k.isLt
      (program_lines_wire_lt C.program gi (hop ▸ (0 : Fin 1)))
    omega
  · rename_i hop
    have hlt0 := wireNodeIdx_lt_cgateIdx (G := C.size) hM k.isLt
      (program_lines_wire_lt C.program gi (hop ▸ (0 : Fin 2)))
    have hlt1 := wireNodeIdx_lt_cgateIdx (G := C.size) hM k.isLt
      (program_lines_wire_lt C.program gi (hop ▸ (1 : Fin 2)))
    split_ifs with heq
    · simp only [Gate.Distinct, ne_eq, Fin.ext_iff, wireNode, cgateNode]; omega
    · simp only [Gate.Distinct, ne_eq, Fin.ext_iff, wireNode, cgateNode] at heq ⊢
      exact ⟨heq, by omega, by omega⟩
  · rename_i hop
    have hlt0 := wireNodeIdx_lt_cgateIdx (G := C.size) hM k.isLt
      (program_lines_wire_lt C.program gi (hop ▸ (0 : Fin 2)))
    have hlt1 := wireNodeIdx_lt_cgateIdx (G := C.size) hM k.isLt
      (program_lines_wire_lt C.program gi (hop ▸ (1 : Fin 2)))
    split_ifs with heq
    · simp only [Gate.Distinct, ne_eq, Fin.ext_iff, wireNode, cgateNode]; omega
    · simp only [Gate.Distinct, ne_eq, Fin.ext_iff, wireNode, cgateNode] at heq ⊢
      exact ⟨heq, by omega, by omega⟩

theorem stage2cGates_distinct (hM : 2 ≤ M) (C : LabelCircuit N M)
    (g : Gate (nNodes N M C)) (hg : g ∈ stage2cGates hM C) :
    g.Distinct := by
  simp only [stage2cGates, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hg
  rcases hg with ⟨k, i, rfl⟩
  simp only [stage2cGate, Gate.Distinct, ne_eq, Fin.ext_iff, wireNode, coutNode]
  have hlt := wireNodeIdx_lt_coutIdx (G := C.size) (i := i.val) hM k.isLt (C.outputs i).toNat_lt
  omega

theorem stage3Gates_distinct (hN : 2 ≤ N) (hM : 2 ≤ M) (C : LabelCircuit N M)
    (g : Gate (nNodes N M C)) (hg : g ∈ stage3Gates hN hM C) :
    g.Distinct := by
  simp only [stage3Gates, List.mem_flatMap, List.mem_finRange, true_and] at hg
  rcases hg with ⟨i, s, p, hg⟩
  simp only [stage3Cell, List.mem_cons, List.not_mem_nil, or_false] at hg
  have hK := numCopies_ge_six hN hM
  have hne := sortCurIdx_ne_sortWireIdx (G := C.size) hN hM i.isLt s.isLt p.isLt
  have hcur0 := sortCurIdx_lt_sortIdx (G := C.size) (q := 0) hN hM i.isLt s.isLt p.isLt
  have hnxt0 := sortWireIdx_lt_sortIdx (G := C.size) (p' := p.val) (q := 0)
    hN hM i.isLt s.isLt (by omega : p.val + 1 < numCopies N M)
  have hcur1 := sortCurIdx_lt_sortIdx (G := C.size) (q := 1) hN hM i.isLt s.isLt p.isLt
  have hnxt1 := sortWireIdx_lt_sortIdx (G := C.size) (p' := p.val) (q := 1)
    hN hM i.isLt s.isLt (by omega : p.val + 1 < numCopies N M)
  rcases hg with rfl | rfl <;>
    simp only [Gate.Distinct, ne_eq, Fin.ext_iff, sortWireNode, sortNode, Fin.val_zero,
      Fin.val_one] <;> omega

theorem buildGates_distinct (hN : 2 ≤ N) (hM : 2 ≤ M) (C : LabelCircuit N M)
    (g : Gate (nNodes N M C)) (hg : g ∈ buildGates hN hM C) :
    g.Distinct := by
  simp only [buildGates, List.mem_append] at hg
  rcases hg with (((((hg | hg) | hg) | hg) | hg) | hg) | hg
  · exact stage4Gates_distinct hN hM C g hg
  · exact stage0Gates_distinct hN hM C g hg
  · exact stage1Gates_distinct hN hM C g hg
  · exact stage2aGates_distinct C g hg
  · exact stage2bGates_distinct hM C g hg
  · exact stage2cGates_distinct hM C g hg
  · exact stage3Gates_distinct hN hM C g hg

/-! ### Output range of each stage (for `OutputUnique`) -/

theorem stage4Gates_out_range (hN : 2 ≤ N) (hM : 2 ≤ M) (C : LabelCircuit N M)
    {g : Gate (nNodes N M C)} (hg : g ∈ stage4Gates hN hM C)
    {u : Fin (nNodes N M C)} (hu : u ∈ g.outputs) : u.val < off1 N M := by
  simp only [stage4Gates, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hg
  rcases hg with ⟨i, j, rfl⟩
  simp only [stage4Gate, Gate.outputs, Finset.mem_singleton] at hu
  subst hu
  exact origIdx_lt i.isLt j.isLt

theorem stage0Gates_out_range (hN : 2 ≤ N) (hM : 2 ≤ M) (C : LabelCircuit N M)
    {g : Gate (nNodes N M C)} (hg : g ∈ stage0Gates hN hM C)
    {u : Fin (nNodes N M C)} (hu : u ∈ g.outputs) : off1 N M ≤ u.val ∧ u.val < off2 N M := by
  simp only [stage0Gates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Gate.outputs, Finset.mem_insert, Finset.mem_singleton] at hu
  · rcases hu with rfl | rfl
    · exact ⟨constIdx_ge, constIdx_lt (by omega)⟩
    · exact ⟨constIdx_ge, constIdx_lt (by omega)⟩
  all_goals subst hu; exact ⟨constIdx_ge, constIdx_lt (by omega)⟩

theorem stage1Gates_out_range (hN : 2 ≤ N) (hM : 2 ≤ M) (C : LabelCircuit N M)
    {g : Gate (nNodes N M C)} (hg : g ∈ stage1Gates hN hM C)
    {u : Fin (nNodes N M C)} (hu : u ∈ g.outputs) : off2 N M ≤ u.val ∧ u.val < off4 N M := by
  simp only [stage1Gates, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hg
  rcases hg with ⟨i, j, t, rfl⟩
  have hK := numCopies_ge_six hN hM
  have hm := off_mono N M C.size
  simp only [stage1Gate, Gate.outputs, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl
  · have h1 := leafIdx_ge (N := N) (M := M) (i := i.val) (j := j.val) (k := t.val)
    have h2 := leafIdx_lt i.isLt j.isLt (by omega : t.val < numCopies N M)
    simp only [leafNode]; exact ⟨h1, by omega⟩
  · split_ifs with hlast
    · have h1 := midIdx_ge (N := N) (M := M) (i := i.val) (j := j.val) (t := t.val)
      have h2 := midIdx_lt i.isLt j.isLt hlast
      simp only [midNode]; exact ⟨by omega, h2⟩
    · have h1 := leafIdx_ge (N := N) (M := M) (i := i.val) (j := j.val) (k := numCopies N M - 1)
      have h2 := leafIdx_lt i.isLt j.isLt (by omega : numCopies N M - 1 < numCopies N M)
      simp only [leafNode]; exact ⟨h1, by omega⟩

theorem stage2aGates_out_range (C : LabelCircuit N M)
    {g : Gate (nNodes N M C)} (hg : g ∈ stage2aGates C)
    {u : Fin (nNodes N M C)} (hu : u ∈ g.outputs) : off4 N M ≤ u.val ∧ u.val < off5 N M := by
  simp only [stage2aGates, List.mem_flatMap, List.mem_finRange, true_and] at hg
  rcases hg with ⟨k, i, j, r, hg⟩
  simp only [stage2aCell, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;>
    simp only [Gate.outputs, Finset.mem_singleton] at hu <;>
    subst hu <;>
    exact ⟨adderIdx_ge, adderIdx_lt k.isLt i.isLt j.isLt r.isLt (by omega)⟩

theorem stage2bGate_outputs (hM : 2 ≤ M) (C : LabelCircuit N M)
    (k : Fin (numCopies N M)) (g : Fin C.size) :
    (stage2bGate hM C k g).outputs = {cgateNode C k g} := by
  unfold stage2bGate
  dsimp only
  split <;> (try split_ifs) <;> rfl

theorem stage2bGates_out_range (hM : 2 ≤ M) (C : LabelCircuit N M)
    {g : Gate (nNodes N M C)} (hg : g ∈ stage2bGates hM C)
    {u : Fin (nNodes N M C)} (hu : u ∈ g.outputs) : off5 N M ≤ u.val ∧ u.val < off6 N M C.size := by
  simp only [stage2bGates, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hg
  rcases hg with ⟨k, gi, rfl⟩
  rw [stage2bGate_outputs, Finset.mem_singleton] at hu
  subst hu
  exact ⟨cgateIdx_ge, cgateIdx_lt k.isLt gi.isLt⟩

theorem stage2cGates_out_range (hM : 2 ≤ M) (C : LabelCircuit N M)
    {g : Gate (nNodes N M C)} (hg : g ∈ stage2cGates hM C)
    {u : Fin (nNodes N M C)} (hu : u ∈ g.outputs) :
    off6 N M C.size ≤ u.val ∧ u.val < off7 N M C.size := by
  simp only [stage2cGates, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hg
  rcases hg with ⟨k, i, rfl⟩
  simp only [stage2cGate, Gate.outputs, Finset.mem_singleton] at hu
  subst hu
  exact ⟨coutIdx_ge, coutIdx_lt k.isLt i.isLt⟩

theorem stage3Gates_out_range (hN : 2 ≤ N) (hM : 2 ≤ M) (C : LabelCircuit N M)
    {g : Gate (nNodes N M C)} (hg : g ∈ stage3Gates hN hM C)
    {u : Fin (nNodes N M C)} (hu : u ∈ g.outputs) : off7 N M C.size ≤ u.val := by
  simp only [stage3Gates, List.mem_flatMap, List.mem_finRange, true_and] at hg
  rcases hg with ⟨i, s, p, hg⟩
  simp only [stage3Cell, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;>
    simp only [Gate.outputs, Finset.mem_singleton] at hu <;>
    subst hu <;> exact sortIdx_ge

/-- Every node of `Fin (nNodes N M C)` is the output of a unique gate in `buildGates`. -/
theorem buildGates_outputUnique (hN : 2 ≤ N) (hM : 2 ≤ M) (C : LabelCircuit N M) :
    OutputUnique (buildGates hN hM C).toFinset := by
  intro u
  have hK := numCopies_ge_six hN hM
  have hb := unaryBits_pos hM
  have hw := width_pos hM
  have hm := off_mono N M C.size
  -- Case split by which block `u.val` belongs to.
  by_cases h0 : u.val < off1 N M
  · -- Block 0: orig(i, j)
    let i : Fin N := ⟨u.val / unaryBits M, Nat.div_lt_of_lt_mul (by
      rw [Nat.mul_comm]; exact h0)⟩
    let j : Fin (unaryBits M) := ⟨u.val % unaryBits M, Nat.mod_lt _ hb⟩
    have hu : u = origNode C i j := by
      apply Fin.ext; simp only [origNode, origIdx, i, j]; rw [Nat.mul_comm, Nat.div_add_mod]
    refine ⟨stage4Gate hN hM C i j, ⟨List.mem_toFinset.mpr ?_, ?_⟩, ?_⟩
    · simp only [buildGates, List.mem_append, stage4Gates, List.mem_flatMap, List.mem_map,
        List.mem_finRange, true_and]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, j, rfl⟩)))))
    · simp [stage4Gate, Gate.outputs, hu]
    · rintro g ⟨hg, hgu⟩
      rw [List.mem_toFinset] at hg
      simp only [buildGates, List.mem_append] at hg
      rcases hg with (((((hg | hg) | hg) | hg) | hg) | hg) | hg
      · simp only [stage4Gates, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hg
        rcases hg with ⟨i', j', rfl⟩
        simp only [stage4Gate, Gate.outputs, Finset.mem_singleton] at hgu
        have heq : origIdx M i.val j.val = origIdx M i'.val j'.val := by
          have := congrArg Fin.val (hu.symm.trans hgu); simpa [origNode] using this
        obtain ⟨hi, hj⟩ := origIdx_inj j.isLt j'.isLt heq
        obtain rfl : i = i' := Fin.ext hi
        obtain rfl : j = j' := Fin.ext hj
        rfl
      · have := stage0Gates_out_range hN hM C hg hgu; omega
      · have := stage1Gates_out_range hN hM C hg hgu; omega
      · have := stage2aGates_out_range C hg hgu; omega
      · have := stage2bGates_out_range hM C hg hgu; omega
      · have := stage2cGates_out_range hM C hg hgu; omega
      · have := stage3Gates_out_range hN hM C hg hgu; omega
  by_cases h1 : u.val < off2 N M
  · -- Block 1: const(t), t < 8
    have ht : u.val - off1 N M < 8 := by unfold off2 sz1 at h1; omega
    let t : Fin 8 := ⟨u.val - off1 N M, ht⟩
    have hu : u = constNode C t := by
      apply Fin.ext; simp only [constNode, constIdx, t]; omega
    -- All non-stage0 gates have outputs outside `[off1, off2)`.
    have honly0 : ∀ g ∈ buildGates hN hM C, u ∈ g.outputs → g ∈ stage0Gates hN hM C := by
      intro g hg hgu
      simp only [buildGates, List.mem_append] at hg
      rcases hg with (((((hg | hg) | hg) | hg) | hg) | hg) | hg
      · have := stage4Gates_out_range hN hM C hg hgu; omega
      · exact hg
      · have := stage1Gates_out_range hN hM C hg hgu; omega
      · have := stage2aGates_out_range C hg hgu; omega
      · have := stage2bGates_out_range hM C hg hgu; omega
      · have := stage2cGates_out_range hM C hg hgu; omega
      · have := stage3Gates_out_range hN hM C hg hgu; omega
    have huniq0 : ∀ g₁ ∈ stage0Gates hN hM C, ∀ g₂ ∈ stage0Gates hN hM C,
        u ∈ g₁.outputs → u ∈ g₂.outputs → g₁ = g₂ := by
      intro g₁ hg₁ g₂ hg₂ hu₁ hu₂
      simp only [stage0Gates, List.mem_cons, List.not_mem_nil, or_false] at hg₁ hg₂
      rcases hg₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hg₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        try rfl
      all_goals
        simp only [Gate.outputs, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
          constNode, constIdx] at hu₁ hu₂
        omega
    -- Pick the owning gate in `stage0Gates` by `fin_cases t`.
    have hex0 : ∃ g ∈ stage0Gates hN hM C, u ∈ g.outputs := by
      rw [hu]
      generalize t = t'
      fin_cases t' <;> simp [stage0Gates, Gate.outputs]
    obtain ⟨g, hg, hgu⟩ := hex0
    refine ⟨g, ⟨List.mem_toFinset.mpr ?_, hgu⟩, fun g' ⟨hg', hgu'⟩ =>
      huniq0 g' (honly0 g' (List.mem_toFinset.mp hg') hgu') g hg hgu' hgu⟩
    simp only [buildGates, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hg)))))
  by_cases h23 : u.val < off4 N M
  · -- Blocks 2 & 3: purification comb `leaf` and `mid`
    have honly1 : ∀ g ∈ buildGates hN hM C, u ∈ g.outputs → g ∈ stage1Gates hN hM C := by
      intro g hg hgu
      simp only [buildGates, List.mem_append] at hg
      rcases hg with (((((hg | hg) | hg) | hg) | hg) | hg) | hg
      · have := stage4Gates_out_range hN hM C hg hgu; omega
      · have := stage0Gates_out_range hN hM C hg hgu; omega
      · exact hg
      · have := stage2aGates_out_range C hg hgu; omega
      · have := stage2bGates_out_range hM C hg hgu; omega
      · have := stage2cGates_out_range hM C hg hgu; omega
      · have := stage3Gates_out_range hN hM C hg hgu; omega
    have huniq1 : ∀ g₁ ∈ stage1Gates hN hM C, ∀ g₂ ∈ stage1Gates hN hM C,
        u ∈ g₁.outputs → u ∈ g₂.outputs → g₁ = g₂ := by
      intro g₁ hg₁ g₂ hg₂ hu₁ hu₂
      simp only [stage1Gates, List.mem_flatMap, List.mem_map, List.mem_finRange,
        true_and] at hg₁ hg₂
      rcases hg₁ with ⟨i₁, j₁, t₁, rfl⟩
      rcases hg₂ with ⟨i₂, j₂, t₂, rfl⟩
      simp only [stage1Gate, Gate.outputs, Finset.mem_insert, Finset.mem_singleton] at hu₁ hu₂
      have heq_case : i₁ = i₂ ∧ j₁ = j₂ ∧ t₁ = t₂ := by
        rcases hu₁ with hu₁ | hu₁ <;> rcases hu₂ with hu₂ | hu₂
        · have heq := congrArg Fin.val (hu₁.symm.trans hu₂)
          simp only [leafNode] at heq
          obtain ⟨hi, hj, ht⟩ := leafIdx_inj j₁.isLt j₂.isLt (by omega) (by omega) heq
          exact ⟨Fin.ext hi, Fin.ext hj, Fin.ext ht⟩
        · split_ifs at hu₂ with hlast₂
          · have h1 := leafIdx_lt i₁.isLt j₁.isLt (by omega : t₁.val < numCopies N M)
            have h2 := midIdx_ge (N := N) (M := M) (i := i₂.val) (j := j₂.val) (t := t₂.val)
            have := congrArg Fin.val (hu₁.symm.trans hu₂)
            simp only [leafNode, midNode] at this; omega
          · have heq := congrArg Fin.val (hu₁.symm.trans hu₂)
            simp only [leafNode] at heq
            obtain ⟨hi, hj, ht⟩ := leafIdx_inj j₁.isLt j₂.isLt (by omega) (by omega) heq
            omega
        · split_ifs at hu₁ with hlast₁
          · have h1 := leafIdx_lt i₂.isLt j₂.isLt (by omega : t₂.val < numCopies N M)
            have h2 := midIdx_ge (N := N) (M := M) (i := i₁.val) (j := j₁.val) (t := t₁.val)
            have := congrArg Fin.val (hu₁.symm.trans hu₂)
            simp only [leafNode, midNode] at this; omega
          · have heq := congrArg Fin.val (hu₁.symm.trans hu₂)
            simp only [leafNode] at heq
            obtain ⟨hi, hj, ht⟩ := leafIdx_inj j₁.isLt j₂.isLt (by omega) (by omega) heq
            omega
        · split_ifs at hu₁ hu₂ with hlast₁ hlast₂ hlast₂
          · have heq := congrArg Fin.val (hu₁.symm.trans hu₂)
            simp only [midNode] at heq
            obtain ⟨hi, hj, ht⟩ := midIdx_inj j₁.isLt j₂.isLt hlast₁ hlast₂ heq
            exact ⟨Fin.ext hi, Fin.ext hj, Fin.ext ht⟩
          · have h1 := leafIdx_lt i₂.isLt j₂.isLt (by omega : numCopies N M - 1 < numCopies N M)
            have h2 := midIdx_ge (N := N) (M := M) (i := i₁.val) (j := j₁.val) (t := t₁.val)
            have := congrArg Fin.val (hu₁.symm.trans hu₂)
            simp only [leafNode, midNode] at this; omega
          · have h1 := leafIdx_lt i₁.isLt j₁.isLt (by omega : numCopies N M - 1 < numCopies N M)
            have h2 := midIdx_ge (N := N) (M := M) (i := i₂.val) (j := j₂.val) (t := t₂.val)
            have := congrArg Fin.val (hu₁.symm.trans hu₂)
            simp only [leafNode, midNode] at this; omega
          · have heq := congrArg Fin.val (hu₁.symm.trans hu₂)
            simp only [leafNode] at heq
            obtain ⟨hi, hj, _⟩ := leafIdx_inj j₁.isLt j₂.isLt (by omega) (by omega) heq
            exact ⟨Fin.ext hi, Fin.ext hj, Fin.ext (by omega)⟩
      rcases heq_case with ⟨rfl, rfl, rfl⟩
      rfl
    have hex1 : ∃ g ∈ stage1Gates hN hM C, u ∈ g.outputs := by
      by_cases h2 : u.val < off3 N M
      · -- Block 2: leaf(i, j, k)
        let d := u.val - off2 N M
        have hd : d < N * unaryBits M * numCopies N M := by unfold off3 sz2 at h2; omega
        let ij := d / numCopies N M
        have hij : ij < N * unaryBits M :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hd)
        let i : Fin N := ⟨ij / unaryBits M, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hij)⟩
        let j : Fin (unaryBits M) := ⟨ij % unaryBits M, Nat.mod_lt _ hb⟩
        let k : ℕ := d % numCopies N M
        have hk : k < numCopies N M := Nat.mod_lt _ (by omega)
        have hu : u = leafNode C i j ⟨k, hk⟩ := by
          apply Fin.ext
          simp only [leafNode, leafIdx, i, j, k, ij, d]
          have h1 : (d / numCopies N M / unaryBits M) * unaryBits M +
              (d / numCopies N M) % unaryBits M = d / numCopies N M := by
            rw [Nat.mul_comm, Nat.div_add_mod]
          rw [h1]
          have h2' : (d / numCopies N M) * numCopies N M + d % numCopies N M = d := by
            rw [Nat.mul_comm, Nat.div_add_mod]
          rw [h2']; omega
        by_cases hkl : k < numCopies N M - 1
        · refine ⟨stage1Gate hN hM C i j ⟨k, hkl⟩, ?_, ?_⟩
          · simp only [stage1Gates, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
            exact ⟨i, j, ⟨k, hkl⟩, rfl⟩
          · simp [stage1Gate, Gate.outputs, hu]
        · refine ⟨stage1Gate hN hM C i j ⟨numCopies N M - 2, by omega⟩, ?_, ?_⟩
          · simp only [stage1Gates, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
            exact ⟨i, j, ⟨numCopies N M - 2, by omega⟩, rfl⟩
          · have hk_eq : k = numCopies N M - 1 := by omega
            simp [stage1Gate, Gate.outputs, hu, hk_eq]
      · -- Block 3: mid(i, j, t)
        let d := u.val - off3 N M
        have hd : d < N * unaryBits M * (numCopies N M - 2) := by unfold off4 sz3 at h23; omega
        let ij := d / (numCopies N M - 2)
        have hij : ij < N * unaryBits M :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hd)
        let i : Fin N := ⟨ij / unaryBits M, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hij)⟩
        let j : Fin (unaryBits M) := ⟨ij % unaryBits M, Nat.mod_lt _ hb⟩
        let t : ℕ := d % (numCopies N M - 2)
        have ht : t < numCopies N M - 2 := Nat.mod_lt _ (by omega)
        have hu : u = midNode C i j ⟨t, ht⟩ := by
          apply Fin.ext
          simp only [midNode, midIdx, i, j, t, ij, d]
          have h1 : (d / (numCopies N M - 2) / unaryBits M) * unaryBits M +
              (d / (numCopies N M - 2)) % unaryBits M = d / (numCopies N M - 2) := by
            rw [Nat.mul_comm, Nat.div_add_mod]
          rw [h1]
          have h2' : (d / (numCopies N M - 2)) * (numCopies N M - 2) +
              d % (numCopies N M - 2) = d := by
            rw [Nat.mul_comm, Nat.div_add_mod]
          rw [h2']; omega
        refine ⟨stage1Gate hN hM C i j ⟨t, by omega⟩, ?_, ?_⟩
        · simp only [stage1Gates, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
          exact ⟨i, j, ⟨t, by omega⟩, rfl⟩
        · simp [stage1Gate, Gate.outputs, hu, ht]
    obtain ⟨g, hg, hgu⟩ := hex1
    refine ⟨g, ⟨List.mem_toFinset.mpr ?_, hgu⟩, fun g' ⟨hg', hgu'⟩ =>
      huniq1 g' (honly1 g' (List.mem_toFinset.mp hg') hgu') g hg hgu' hgu⟩
    simp only [buildGates, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hg))))
  by_cases h4 : u.val < off5 N M
  · -- Block 4: adder(k, i, j, r, q)
    let d := u.val - off4 N M
    have hd : d < numCopies N M * N * unaryBits M * width M * 4 := by unfold off5 sz4 at h4; omega
    let d3 := d / 4
    let q : Fin 4 := ⟨d % 4, Nat.mod_lt _ (by omega)⟩
    have hd3 : d3 < numCopies N M * N * unaryBits M * width M :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hd)
    let d2 := d3 / width M
    let r : Fin (width M) := ⟨d3 % width M, Nat.mod_lt _ hw⟩
    have hd2 : d2 < numCopies N M * N * unaryBits M :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hd3)
    let d1 := d2 / unaryBits M
    let j : Fin (unaryBits M) := ⟨d2 % unaryBits M, Nat.mod_lt _ hb⟩
    have hd1 : d1 < numCopies N M * N :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hd2)
    let k : Fin (numCopies N M) := ⟨d1 / N, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hd1)⟩
    let i : Fin N := ⟨d1 % N, Nat.mod_lt _ (by omega)⟩
    have hu : u = adderNode C k i j r q := by
      apply Fin.ext
      simp only [adderNode, adderIdx, k, i, j, r, q, d1, d2, d3, d]
      have e1 : d1 / N * N + d1 % N = d1 := by rw [Nat.mul_comm, Nat.div_add_mod]
      have e2 : d2 / unaryBits M * unaryBits M + d2 % unaryBits M = d2 := by
        rw [Nat.mul_comm, Nat.div_add_mod]
      have e3 : d3 / width M * width M + d3 % width M = d3 := by
        rw [Nat.mul_comm, Nat.div_add_mod]
      have e4 : d / 4 * 4 + d % 4 = d := by rw [Nat.mul_comm, Nat.div_add_mod]
      change u.val = off4 N M + ((((d1 / N * N + d1 % N) * unaryBits M + d2 % unaryBits M) *
        width M + d3 % width M) * 4 + d % 4)
      rw [e1, show d1 = d2 / unaryBits M from rfl, e2, show d2 = d3 / width M from rfl, e3,
        show d3 = d / 4 from rfl, e4]
      omega
    have honly2a : ∀ g ∈ buildGates hN hM C, u ∈ g.outputs → g ∈ stage2aGates C := by
      intro g hg hgu
      simp only [buildGates, List.mem_append] at hg
      rcases hg with (((((hg | hg) | hg) | hg) | hg) | hg) | hg
      · have := stage4Gates_out_range hN hM C hg hgu; omega
      · have := stage0Gates_out_range hN hM C hg hgu; omega
      · have := stage1Gates_out_range hN hM C hg hgu; omega
      · exact hg
      · have := stage2bGates_out_range hM C hg hgu; omega
      · have := stage2cGates_out_range hM C hg hgu; omega
      · have := stage3Gates_out_range hN hM C hg hgu; omega
    have huniq2a : ∀ g₁ ∈ stage2aGates C, ∀ g₂ ∈ stage2aGates C,
        u ∈ g₁.outputs → u ∈ g₂.outputs → g₁ = g₂ := by
      intro g₁ hg₁ g₂ hg₂ hu₁ hu₂
      simp only [stage2aGates, List.mem_flatMap, List.mem_finRange, true_and] at hg₁ hg₂
      rcases hg₁ with ⟨k₁, i₁, j₁, r₁, hg₁⟩
      rcases hg₂ with ⟨k₂, i₂, j₂, r₂, hg₂⟩
      simp only [stage2aCell, List.mem_cons, List.not_mem_nil, or_false] at hg₁ hg₂
      rcases hg₁ with rfl | rfl | rfl | rfl <;> rcases hg₂ with rfl | rfl | rfl | rfl <;>
        simp only [Gate.outputs, Finset.mem_singleton] at hu₁ hu₂ <;>
        have heq := congrArg Fin.val (hu₁.symm.trans hu₂) <;>
        simp only [adderNode] at heq <;>
        obtain ⟨hk', hi', hj', hr', hq'⟩ :=
          adderIdx_inj i₁.isLt i₂.isLt j₁.isLt j₂.isLt r₁.isLt r₂.isLt (by omega) (by omega) heq
      all_goals
        first
        | omega
        | (obtain rfl : k₁ = k₂ := Fin.ext hk'
           obtain rfl : i₁ = i₂ := Fin.ext hi'
           obtain rfl : j₁ = j₂ := Fin.ext hj'
           obtain rfl : r₁ = r₂ := Fin.ext hr'
           rfl)
    have hex2a : ∃ g ∈ stage2aGates C, u ∈ g.outputs := by
      have : ∃ g ∈ stage2aCell C k i j r, u ∈ g.outputs := by
        rw [hu]
        generalize q = q'
        fin_cases q' <;> simp [stage2aCell, Gate.outputs]
      obtain ⟨g, hg, hgu⟩ := this
      refine ⟨g, ?_, hgu⟩
      simp only [stage2aGates, List.mem_flatMap, List.mem_finRange, true_and]
      exact ⟨k, i, j, r, hg⟩
    obtain ⟨g, hg, hgu⟩ := hex2a
    refine ⟨g, ⟨List.mem_toFinset.mpr ?_, hgu⟩, fun g' ⟨hg', hgu'⟩ =>
      huniq2a g' (honly2a g' (List.mem_toFinset.mp hg') hgu') g hg hgu' hgu⟩
    simp only [buildGates, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr hg)))
  by_cases h5 : u.val < off6 N M C.size
  · -- Block 5: cgate(k, gi)
    let d := u.val - off5 N M
    have hd : d < numCopies N M * C.size := by unfold off6 sz5 at h5; omega
    have hGpos : 0 < C.size := by
      rcases Nat.eq_zero_or_pos C.size with h0' | hpos
      · rw [h0', Nat.mul_zero] at hd; omega
      · exact hpos
    let k : Fin (numCopies N M) := ⟨d / C.size,
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hd)⟩
    let gi : Fin C.size := ⟨d % C.size, Nat.mod_lt _ hGpos⟩
    have hu : u = cgateNode C k gi := by
      apply Fin.ext
      simp only [cgateNode, cgateIdx, k, gi]
      have hdm : d / C.size * C.size + d % C.size = d := by rw [Nat.mul_comm, Nat.div_add_mod]
      rw [hdm]; dsimp only [d]; omega
    refine ⟨stage2bGate hM C k gi, ⟨List.mem_toFinset.mpr ?_, ?_⟩, ?_⟩
    · simp only [buildGates, List.mem_append, stage2bGates, List.mem_flatMap, List.mem_map,
        List.mem_finRange, true_and]
      exact Or.inl (Or.inl (Or.inr ⟨k, gi, rfl⟩))
    · rw [stage2bGate_outputs, Finset.mem_singleton, hu]
    · rintro g ⟨hg, hgu⟩
      rw [List.mem_toFinset] at hg
      simp only [buildGates, List.mem_append] at hg
      rcases hg with (((((hg | hg) | hg) | hg) | hg) | hg) | hg
      · have := stage4Gates_out_range hN hM C hg hgu; omega
      · have := stage0Gates_out_range hN hM C hg hgu; omega
      · have := stage1Gates_out_range hN hM C hg hgu; omega
      · have := stage2aGates_out_range C hg hgu; omega
      · simp only [stage2bGates, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hg
        rcases hg with ⟨k', gi', rfl⟩
        rw [stage2bGate_outputs, Finset.mem_singleton] at hgu
        have heq := congrArg Fin.val (hu.symm.trans hgu)
        simp only [cgateNode] at heq
        obtain ⟨hk', hgi'⟩ := cgateIdx_inj gi.isLt gi'.isLt heq
        obtain rfl : k = k' := Fin.ext hk'
        obtain rfl : gi = gi' := Fin.ext hgi'
        rfl
      · have := stage2cGates_out_range hM C hg hgu; omega
      · have := stage3Gates_out_range hN hM C hg hgu; omega
  by_cases h6 : u.val < off7 N M C.size
  · -- Block 6: cout(k, i)
    let d := u.val - off6 N M C.size
    have hd : d < numCopies N M * N := by unfold off7 sz6 at h6; omega
    let k : Fin (numCopies N M) := ⟨d / N, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hd)⟩
    let i : Fin N := ⟨d % N, Nat.mod_lt _ (by omega)⟩
    have hu : u = coutNode C k i := by
      apply Fin.ext
      simp only [coutNode, coutIdx, k, i]
      have hdm : d / N * N + d % N = d := by rw [Nat.mul_comm, Nat.div_add_mod]
      rw [hdm]; dsimp only [d]; omega
    refine ⟨stage2cGate hM C k i, ⟨List.mem_toFinset.mpr ?_, ?_⟩, ?_⟩
    · simp only [buildGates, List.mem_append, stage2cGates, List.mem_flatMap, List.mem_map,
        List.mem_finRange, true_and]
      exact Or.inl (Or.inr ⟨k, i, rfl⟩)
    · simp [stage2cGate, Gate.outputs, hu]
    · rintro g ⟨hg, hgu⟩
      rw [List.mem_toFinset] at hg
      simp only [buildGates, List.mem_append] at hg
      rcases hg with (((((hg | hg) | hg) | hg) | hg) | hg) | hg
      · have := stage4Gates_out_range hN hM C hg hgu; omega
      · have := stage0Gates_out_range hN hM C hg hgu; omega
      · have := stage1Gates_out_range hN hM C hg hgu; omega
      · have := stage2aGates_out_range C hg hgu; omega
      · have := stage2bGates_out_range hM C hg hgu; omega
      · simp only [stage2cGates, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hg
        rcases hg with ⟨k', i', rfl⟩
        simp only [stage2cGate, Gate.outputs, Finset.mem_singleton] at hgu
        have heq := congrArg Fin.val (hu.symm.trans hgu)
        simp only [coutNode] at heq
        obtain ⟨hk', hi'⟩ := coutIdx_inj i.isLt i'.isLt heq
        obtain rfl : k = k' := Fin.ext hk'
        obtain rfl : i = i' := Fin.ext hi'
        rfl
      · have := stage3Gates_out_range hN hM C hg hgu; omega
  · -- Block 7: sort(i, s, p, q)
    let d := u.val - off7 N M C.size
    have hd : d < N * numCopies N M * (numCopies N M - 1) * 2 := by
      have := u.isLt; unfold nNodes totalNodes sz7 at this; omega
    let d2 := d / 2
    let q : Fin 2 := ⟨d % 2, Nat.mod_lt _ (by omega)⟩
    have hd2 : d2 < N * numCopies N M * (numCopies N M - 1) :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hd)
    let d1 := d2 / (numCopies N M - 1)
    let p : Fin (numCopies N M - 1) := ⟨d2 % (numCopies N M - 1), Nat.mod_lt _ (by omega)⟩
    have hd1 : d1 < N * numCopies N M :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hd2)
    let i : Fin N := ⟨d1 / numCopies N M, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hd1)⟩
    let s : Fin (numCopies N M) := ⟨d1 % numCopies N M, Nat.mod_lt _ (by omega)⟩
    have hu : u = sortNode C i s p q := by
      apply Fin.ext
      simp only [sortNode, sortIdx, i, s, p, q, d1, d2, d]
      have e1 : d1 / numCopies N M * numCopies N M + d1 % numCopies N M = d1 := by
        rw [Nat.mul_comm, Nat.div_add_mod]
      have e2 : d2 / (numCopies N M - 1) * (numCopies N M - 1) + d2 % (numCopies N M - 1) = d2 := by
        rw [Nat.mul_comm, Nat.div_add_mod]
      have e3 : d / 2 * 2 + d % 2 = d := by rw [Nat.mul_comm, Nat.div_add_mod]
      change u.val = off7 N M C.size +
        ((((d1 / numCopies N M * numCopies N M + d1 % numCopies N M) * (numCopies N M - 1) +
          d2 % (numCopies N M - 1)) * 2 + d % 2))
      rw [e1, show d1 = d2 / (numCopies N M - 1) from rfl, e2, show d2 = d / 2 from rfl, e3]
      omega
    have honly3 : ∀ g ∈ buildGates hN hM C, u ∈ g.outputs → g ∈ stage3Gates hN hM C := by
      intro g hg hgu
      simp only [buildGates, List.mem_append] at hg
      rcases hg with (((((hg | hg) | hg) | hg) | hg) | hg) | hg
      · have := stage4Gates_out_range hN hM C hg hgu; omega
      · have := stage0Gates_out_range hN hM C hg hgu; omega
      · have := stage1Gates_out_range hN hM C hg hgu; omega
      · have := stage2aGates_out_range C hg hgu; omega
      · have := stage2bGates_out_range hM C hg hgu; omega
      · have := stage2cGates_out_range hM C hg hgu; omega
      · exact hg
    have huniq3 : ∀ g₁ ∈ stage3Gates hN hM C, ∀ g₂ ∈ stage3Gates hN hM C,
        u ∈ g₁.outputs → u ∈ g₂.outputs → g₁ = g₂ := by
      intro g₁ hg₁ g₂ hg₂ hu₁ hu₂
      simp only [stage3Gates, List.mem_flatMap, List.mem_finRange, true_and] at hg₁ hg₂
      rcases hg₁ with ⟨i₁, s₁, p₁, hg₁⟩
      rcases hg₂ with ⟨i₂, s₂, p₂, hg₂⟩
      simp only [stage3Cell, List.mem_cons, List.not_mem_nil, or_false] at hg₁ hg₂
      rcases hg₁ with rfl | rfl <;> rcases hg₂ with rfl | rfl <;>
        simp only [Gate.outputs, Finset.mem_singleton] at hu₁ hu₂ <;>
        have heq := congrArg Fin.val (hu₁.symm.trans hu₂) <;>
        simp only [sortNode] at heq <;>
        obtain ⟨hi', hs', hp', hq'⟩ :=
          sortIdx_inj s₁.isLt s₂.isLt p₁.isLt p₂.isLt (by omega) (by omega) heq
      all_goals
        first
        | omega
        | (obtain rfl : i₁ = i₂ := Fin.ext hi'
           obtain rfl : s₁ = s₂ := Fin.ext hs'
           obtain rfl : p₁ = p₂ := Fin.ext hp'
           rfl)
    have hex3 : ∃ g ∈ stage3Gates hN hM C, u ∈ g.outputs := by
      have : ∃ g ∈ stage3Cell hN hM C i s p, u ∈ g.outputs := by
        rw [hu]
        generalize q = q'
        fin_cases q' <;> simp [stage3Cell, Gate.outputs]
      obtain ⟨g, hg, hgu⟩ := this
      refine ⟨g, ?_, hgu⟩
      simp only [stage3Gates, List.mem_flatMap, List.mem_finRange, true_and]
      exact ⟨i, s, p, hg⟩
    obtain ⟨g, hg, hgu⟩ := hex3
    refine ⟨g, ⟨List.mem_toFinset.mpr ?_, hgu⟩, fun g' ⟨hg', hgu'⟩ =>
      huniq3 g' (honly3 g' (List.mem_toFinset.mp hg') hgu') g hg hgu' hgu⟩
    simp only [buildGates, List.mem_append]
    exact Or.inr hg

/-- The constructed `PureCircuit.ListInstance` over `richGates`. -/
def buildInstance (hN : 2 ≤ N) (hM : 2 ≤ M) (C : LabelCircuit N M) :
    ListInstance richGates (nNodes N M C) where
  gates := buildGates hN hM C
  allowed := buildGates_allowed hN hM C
  distinct := buildGates_distinct hN hM C
  output_unique := buildGates_outputUnique hN hM C

end Build

/-! ### Pure helpers for unary-to-binary addition and bubble-sort networks -/

/-- Partial sum of `b 0, ..., b (j - 1)` for a unary bit vector `b : Fin B → Bool`. -/
def countUpTo {B : ℕ} (b : Fin B → Bool) : ℕ → ℕ
  | 0 => 0
  | j + 1 => countUpTo b j + if h : j < B then (b ⟨j, h⟩).toNat else 0

theorem countUpTo_full {B : ℕ} (b : Fin B → Bool) :
    countUpTo b B = (Finset.univ.filter fun j : Fin B => b j = true).card := by
  have hgen : ∀ m, m ≤ B →
      countUpTo b m = (Finset.univ.filter fun j : Fin B => j.val < m ∧ b j = true).card := by
    intro m
    induction m with
    | zero => intro _; simp [countUpTo]
    | succ m ih =>
      intro hm
      have hlt : m < B := by omega
      rw [countUpTo, dite_eq_left hlt, ih (by omega)]
      let s1 := Finset.univ.filter fun j : Fin B => j.val < m ∧ b j = true
      let s2 := Finset.univ.filter fun j : Fin B => j.val < m + 1 ∧ b j = true
      change s1.card + (b ⟨m, hlt⟩).toNat = s2.card
      cases hb : b ⟨m, hlt⟩
      · simp only [Bool.toNat_false, Nat.add_zero]
        congr 1
        ext j
        simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          by_contra hge
          have hjeq : j = ⟨m, hlt⟩ := Fin.ext (by dsimp; omega)
          rw [hjeq, hb] at h2
          exact Bool.false_ne_true h2
      · simp only [Bool.toNat_true]
        have hmem : (⟨m, hlt⟩ : Fin B) ∉ s1 := by simp [s1]
        have hEq : s2 = insert ⟨m, hlt⟩ s1 := by
          ext j
          simp only [s1, s2, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h1, h2⟩
            by_cases hjm : j.val < m
            · exact Or.inr ⟨hjm, h2⟩
            · exact Or.inl (Fin.ext (by dsimp; omega))
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨Nat.lt_succ_self m, hb⟩
            · exact ⟨by omega, h2⟩
        rw [hEq, Finset.card_insert_of_notMem hmem]
  simpa using hgen B le_rfl

/-- Carry bit at position `r` when adding single bit `c0` to natural `a`. -/
def addCarry (a : ℕ) (c0 : Bool) : ℕ → Bool
  | 0 => c0
  | r + 1 => a.testBit r && addCarry a c0 r

/-- Key half-adder identity: `(a + c0.toNat) / 2^r = a / 2^r + (addCarry a c0 r).toNat`. -/
theorem div_add_carry (a : ℕ) (c0 : Bool) (r : ℕ) :
    (a + c0.toNat) / 2 ^ r = a / 2 ^ r + (addCarry a c0 r).toNat := by
  induction r with
  | zero => simp [addCarry]
  | succ r ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ih, ← Nat.div_div_eq_div_mul]
    set q := a / 2 ^ r
    have hbit : a.testBit r = decide (q % 2 = 1) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
    have hmod : q % 2 = 0 ∨ q % 2 = 1 := by omega
    rcases hmod with h0 | h0 <;> cases hc : addCarry a c0 r <;>
      simp [addCarry, hbit, h0, hc] <;> omega

/-- Bit `r` of `a + c0.toNat` is `xor (a.testBit r) (addCarry a c0 r)`. -/
theorem testBit_add_bit (a : ℕ) (c0 : Bool) (r : ℕ) :
    (a + c0.toNat).testBit r = xor (a.testBit r) (addCarry a c0 r) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, div_add_carry, Nat.testBit_eq_decide_div_mod_eq]
  set q := a / 2 ^ r
  have hmod : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases hmod with h0 | h0 <;> cases hc : addCarry a c0 r <;> simp [h0] <;> omega

/-- Half-adder 4-gate cell evaluation on pure inputs. -/
theorem halfAdder_cell_eval {n : ℕ} {x : Fin n → Value} {a c cNext orAC notC sumB : Fin n}
    {ba bc : Bool}
    (ha : x a = valOfBool ba) (hc : x c = valOfBool bc)
    (h1 : (Gate.and a c cNext).Satisfied x)
    (h2 : (Gate.or a c orAC).Satisfied x)
    (h3 : (Gate.not cNext notC).Satisfied x)
    (h4 : (Gate.and orAC notC sumB).Satisfied x) :
    x cNext = valOfBool (ba && bc) ∧ x sumB = valOfBool (xor ba bc) := by
  cases ba <;> cases bc <;> simp only [valOfBool] at ha hc ⊢
  · have hcN : x cNext = .zero := h1.2 (.inl ha)
    have hor : x orAC = .zero := h2.1 ⟨ha, hc⟩
    exact ⟨hcN, h4.2 (.inl hor)⟩
  · have hcN : x cNext = .zero := h1.2 (.inl ha)
    have hor : x orAC = .one := h2.2 (.inr hc)
    have hnc : x notC = .one := h3.1 hcN
    exact ⟨hcN, h4.1 ⟨hor, hnc⟩⟩
  · have hcN : x cNext = .zero := h1.2 (.inr hc)
    have hor : x orAC = .one := h2.2 (.inl ha)
    have hnc : x notC = .one := h3.1 hcN
    exact ⟨hcN, h4.1 ⟨hor, hnc⟩⟩
  · have hcN : x cNext = .one := h1.1 ⟨ha, hc⟩
    have hor : x orAC = .one := h2.2 (.inl ha)
    have hnc : x notC = .zero := h3.2 hcN
    exact ⟨hcN, h4.2 (.inr hnc)⟩

/-- One sequential pass of an `AND`/`OR` bubble-sort comparator over a Boolean list. -/
def bubbleStep : Bool → List Bool → List Bool
  | c, [] => [c]
  | c, y :: ys => (c && y) :: bubbleStep (c || y) ys

/-- A full bubble pass on a Boolean list. -/
def bubblePass : List Bool → List Bool
  | [] => []
  | a :: as => bubbleStep a as

@[simp] theorem bubbleStep_true (ys : List Bool) : bubbleStep true ys = ys ++ [true] := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [bubbleStep, ih]

theorem bubbleStep_false_replicate (k : ℕ) (ys : List Bool) :
    bubbleStep false (List.replicate k false ++ ys) =
      List.replicate k false ++ bubbleStep false ys := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, bubbleStep, ih]

theorem bubblePass_replicate_false (k : ℕ) :
    bubblePass (List.replicate k false) = List.replicate k false := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [List.replicate_succ, bubblePass, ← List.append_nil (List.replicate k false),
      bubbleStep_false_replicate, bubbleStep, ← List.replicate_succ', List.replicate_succ]
    simp

theorem bubblePass_replicate_false_true (k : ℕ) (rest : List Bool) :
    bubblePass (List.replicate k false ++ true :: rest) =
      List.replicate k false ++ rest ++ [true] := by
  cases k with
  | zero => simp [bubblePass]
  | succ k =>
    rw [List.replicate_succ, List.cons_append, bubblePass, bubbleStep_false_replicate,
      bubbleStep, Bool.false_and, Bool.false_or, bubbleStep_true, ← List.singleton_append,
      ← List.append_assoc, ← List.replicate_succ', List.replicate_succ]
    simp [List.append_assoc]

theorem length_bubbleStep (c : Bool) (ys : List Bool) :
    (bubbleStep c ys).length = ys.length + 1 := by
  induction ys generalizing c with
  | nil => rfl
  | cons y ys ih => simp [bubbleStep, ih]

theorem length_bubblePass (l : List Bool) : (bubblePass l).length = l.length := by
  cases l with
  | nil => rfl
  | cons a as => simp [bubblePass, length_bubbleStep]

theorem count_true_bubbleStep (c : Bool) (ys : List Bool) :
    (bubbleStep c ys).count true = c.toNat + ys.count true := by
  induction ys generalizing c with
  | nil => cases c <;> simp [bubbleStep]
  | cons y ys ih =>
    simp only [bubbleStep, List.count_cons, ih]
    cases c <;> cases y <;> simp <;> omega

theorem count_true_bubblePass (l : List Bool) : (bubblePass l).count true = l.count true := by
  cases l with
  | nil => rfl
  | cons a as =>
    simp only [bubblePass, count_true_bubbleStep, List.count_cons]
    cases a <;> simp [Nat.add_comm]

/-- Every list of Booleans splits at its first `true` (or is all `false`). -/
theorem eq_replicate_or_split (l : List Bool) :
    l = List.replicate l.length false ∨
      ∃ k rest, l = List.replicate k false ++ true :: rest := by
  induction l with
  | nil => left; rfl
  | cons a as ih =>
    cases a
    · rcases ih with h | ⟨k, rest, h⟩
      · left; rw [List.length_cons, List.replicate_succ]; exact congrArg (false :: ·) h
      · right; exact ⟨k + 1, rest, by rw [h]; simp [List.replicate_succ]⟩
    · right; exact ⟨0, as, by simp⟩

/-- After `s` bubble passes, the last `min s (l.count true)` entries are all `true`. -/
theorem bubblePass_iter_suffix (l : List Bool) (s : ℕ) :
    ∃ pre, bubblePass^[s] l = pre ++ List.replicate (min s (l.count true)) true ∧
      pre.length + min s (l.count true) = l.length ∧
      pre.count true + min s (l.count true) = l.count true := by
  induction s with
  | zero => exact ⟨l, by simp, by simp, by simp⟩
  | succ s ih =>
    obtain ⟨pre, hpre, hlen, hcnt⟩ := ih
    rw [Function.iterate_succ_apply', hpre]
    rcases eq_replicate_or_split pre with hfalse | ⟨k, rest, hsplit⟩
    · have hpc0 : pre.count true = 0 := by rw [hfalse, List.count_replicate]; simp
      have hge : l.count true ≤ s := by omega
      have hmin : min (s + 1) (l.count true) = l.count true := by omega
      have hmin_s : min s (l.count true) = l.count true := by omega
      rw [hmin, hmin_s] at *
      rw [hfalse]
      cases hm : l.count true with
      | zero =>
        refine ⟨List.replicate pre.length false, ?_, by simp; omega,
          by simp [List.count_replicate]⟩
        simpa using bubblePass_replicate_false pre.length
      | succ m =>
        refine ⟨List.replicate pre.length false, ?_, by simp; omega,
          by simp [List.count_replicate]⟩
        rw [List.replicate_succ, bubblePass_replicate_false_true, List.append_assoc,
          ← List.replicate_succ', List.replicate_succ]
    · have hpc : 0 < pre.count true := by rw [hsplit]; simp
      have hlt : s < l.count true := by omega
      have hmin : min (s + 1) (l.count true) = s + 1 := by omega
      have hmin_s : min s (l.count true) = s := by omega
      rw [hmin, hmin_s] at *
      rw [hsplit, List.append_assoc]
      have hstep : bubblePass (List.replicate k false ++ (true :: rest ++ List.replicate s true)) =
          (List.replicate k false ++ rest) ++ List.replicate (s + 1) true := by
        rw [List.cons_append, bubblePass_replicate_false_true]
        simp [List.append_assoc, List.replicate_succ']
      refine ⟨List.replicate k false ++ rest, hstep, ?_, ?_⟩
      · have : pre.length = k + 1 + rest.length := by rw [hsplit]; simp; omega
        simp; omega
      · have : pre.count true = rest.count true + 1 := by
          rw [hsplit]; simp [List.count_replicate]
        simp [List.count_replicate]; omega

/-- After `l.length` passes, `bubblePass` completely sorts any Boolean list. -/
theorem bubblePass_iter_length (l : List Bool) :
    bubblePass^[l.length] l =
      List.replicate (l.length - l.count true) false ++ List.replicate (l.count true) true := by
  obtain ⟨pre, hpre, hlen, hcnt⟩ := bubblePass_iter_suffix l l.length
  have hle : l.count true ≤ l.length := List.count_le_length
  have hmin : min l.length (l.count true) = l.count true := Nat.min_eq_right hle
  rw [hmin] at hpre hlen hcnt
  have hpre0 : pre.count true = 0 := by omega
  have hpreF : pre = List.replicate pre.length false := by
    rcases eq_replicate_or_split pre with h | ⟨k, rest, h⟩
    · exact h
    · rw [h] at hpre0; simp at hpre0
  rw [hpre, hpreF, show pre.length = l.length - l.count true by omega]

/-- Functional specification of a single bubble-sort pass on `Fin K → Bool`: the carry wire
`cur(p)` and outputs `out(p)` match `bubblePass (List.ofFn f)`. -/
def passCarry {K : ℕ} (f : Fin K → Bool) : (p : ℕ) → p < K → Bool
  | 0, h => f ⟨0, h⟩
  | p + 1, h => passCarry f p (by omega) || f ⟨p + 1, h⟩

def passOut {K : ℕ} (hK : 2 ≤ K) (f : Fin K → Bool) (p : Fin K) : Bool :=
  if h : p.val < K - 1 then passCarry f p.val (by omega) && f ⟨p.val + 1, by omega⟩
  else passCarry f (K - 1) (by omega)

theorem bubbleStep_ofFn_drop {K : ℕ} (hK : 2 ≤ K) (f : Fin K → Bool) :
    ∀ (p : ℕ) (hp : p < K),
      bubbleStep (passCarry f p hp) ((List.ofFn f).drop (p + 1)) =
        (List.ofFn (passOut hK f)).drop p := by
  intro p hp
  induction hd : K - 1 - p generalizing p with
  | zero =>
    have hpeq : p = K - 1 := by omega
    subst hpeq
    have hdrop1 : (List.ofFn f).drop (K - 1 + 1) = [] := by
      rw [List.drop_eq_nil_iff, List.length_ofFn]; omega
    rw [hdrop1, bubbleStep]
    refine List.ext_getElem ?_ fun j hj1 _ => ?_
    · simp; omega
    · have hj0 : j = 0 := by simpa using hj1
      subst hj0
      simp [passOut]
  | succ d ih =>
    have hlt : p < K - 1 := by omega
    have hdrop : (List.ofFn f).drop (p + 1) =
        f ⟨p + 1, by omega⟩ :: (List.ofFn f).drop (p + 2) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]
      simp
    rw [hdrop, bubbleStep]
    have hih := ih (p + 1) (by omega) (by omega)
    change (passCarry f p hp && f ⟨p + 1, by omega⟩) ::
        bubbleStep (passCarry f (p + 1) (by omega)) ((List.ofFn f).drop (p + 2)) = _
    rw [hih]
    conv_rhs => rw [List.drop_eq_getElem_cons (by simp; omega)]
    simp [passOut, hlt]

theorem ofFn_passOut {K : ℕ} (hK : 2 ≤ K) (f : Fin K → Bool) :
    List.ofFn (passOut hK f) = bubblePass (List.ofFn f) := by
  have hdrop : List.ofFn f = f ⟨0, by omega⟩ :: (List.ofFn f).drop 1 := by
    rw [← List.drop_zero (l := List.ofFn f), List.drop_eq_getElem_cons (by simp; omega)]
    simp
  rw [hdrop, bubblePass]
  simpa [passCarry] using (bubbleStep_ofFn_drop hK f 0 (by omega)).symm

theorem count_ofFn_eq_card {K : ℕ} (f : Fin K → Bool) (b : Bool) :
    (List.ofFn f).count b = (Finset.univ.filter fun k : Fin K => f k = b).card := by
  have h1 : (List.ofFn f).count b = ((List.finRange K).filter fun k => f k == b).length := by
    rw [List.ofFn_eq_map, List.count_eq_length_filter, List.filter_map, List.length_map]
    rfl
  rw [h1]
  have h2 : (Finset.univ.filter fun k : Fin K => f k = b) =
      ((List.finRange K).filter fun k => f k == b).toFinset := by
    ext k; simp
  rw [h2, List.toFinset_card_of_nodup ((List.nodup_finRange K).filter _)]

theorem ofFn_passOut_iter {K : ℕ} (hK : 2 ≤ K) (f : Fin K → Bool) (s : ℕ) :
    List.ofFn ((passOut hK)^[s] f) = bubblePass^[s] (List.ofFn f) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ofFn_passOut, ih]

/-! ### Stage-by-stage correctness (DFHM24 Lemmas 3.2 to 3.6) -/

section Correctness

variable {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) (I : CircuitInstance N M)

/-- Helper: every gate in `buildGates` is satisfied by a solution `x`. -/
theorem sat_of_mem_buildGates {x : Fin (nNodes N M I.circuit) → Value}
    (hx : (buildInstance hN hM I.circuit).toInstance.IsSolution x)
    {g : Gate (nNodes N M I.circuit)} (hg : g ∈ buildGates hN hM I.circuit) :
    g.Satisfied x :=
  hx g (List.mem_toFinset.mpr hg)

/-! #### Stage 0: unconditional constants `0` and `1` -/

theorem val_const0 {x : Fin (nNodes N M I.circuit) → Value}
    (hx : (buildInstance hN hM I.circuit).toInstance.IsSolution x) :
    x (constNode I.circuit 6) = .zero := by
  have hmem : ∀ g ∈ stage0Gates hN hM I.circuit, g.Satisfied x := fun g hg =>
    sat_of_mem_buildGates hN hM I hx (by simp [buildGates, hg])
  have hp := hmem (.purify (origNode I.circuit ⟨0, by omega⟩ ⟨0, unaryBits_pos hM⟩)
    (constNode I.circuit 0) (constNode I.circuit 1)) (by simp [stage0Gates])
  have hn0 := hmem (.not (constNode I.circuit 0) (constNode I.circuit 2)) (by simp [stage0Gates])
  have hn1 := hmem (.not (constNode I.circuit 1) (constNode I.circuit 3)) (by simp [stage0Gates])
  have ha0 := hmem (.and (constNode I.circuit 0) (constNode I.circuit 2) (constNode I.circuit 4))
    (by simp [stage0Gates])
  have ha1 := hmem (.and (constNode I.circuit 1) (constNode I.circuit 3) (constNode I.circuit 5))
    (by simp [stage0Gates])
  have hac := hmem (.and (constNode I.circuit 4) (constNode I.circuit 5) (constNode I.circuit 6))
    (by simp [stage0Gates])
  simp only [Gate.Satisfied] at hp hn0 hn1 ha0 ha1 hac
  rcases hp.1 with h0 | h1
  · rcases h0 with h0 | h0
    · exact hac.2 (.inl (ha0.2 (.inl h0)))
    · exact hac.2 (.inl (ha0.2 (.inr (hn0.2 h0))))
  · rcases h1 with h1 | h1
    · exact hac.2 (.inr (ha1.2 (.inl h1)))
    · exact hac.2 (.inr (ha1.2 (.inr (hn1.2 h1))))

theorem val_const1 {x : Fin (nNodes N M I.circuit) → Value}
    (hx : (buildInstance hN hM I.circuit).toInstance.IsSolution x) :
    x (constNode I.circuit 7) = .one := by
  have hmem : ∀ g ∈ stage0Gates hN hM I.circuit, g.Satisfied x := fun g hg =>
    sat_of_mem_buildGates hN hM I hx (by simp [buildGates, hg])
  have hn := hmem (.not (constNode I.circuit 6) (constNode I.circuit 7)) (by simp [stage0Gates])
  exact hn.1 (val_const0 hN hM I hx)

/-! #### Stage 1: Purification Lemma (DFHM24 Lemma 3.2) -/

/-- Helper: gate `t` of the purification comb for `(i, j)` is satisfied. -/
theorem sat_stage1Gate {x : Fin (nNodes N M I.circuit) → Value}
    (hx : (buildInstance hN hM I.circuit).toInstance.IsSolution x)
    (i : Fin N) (j : Fin (unaryBits M)) (t : Fin (numCopies N M - 1)) :
    (stage1Gate hN hM I.circuit i j t).Satisfied x := by
  apply sat_of_mem_buildGates hN hM I hx
  simp only [buildGates, List.mem_append, stage1Gates, List.mem_flatMap, List.mem_map,
    List.mem_finRange, true_and]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, j, t, rfl⟩))))

/-- If the chain node at step `t₀` is pure with value `v`, then every leaf `k ≥ t₀` has value
`v`. Here `t₀ = 0` starts from `orig(i, j)` and `t₀ > 0` starts from `mid(i, j, t₀ - 1)`. -/
theorem purification_from_step {x : Fin (nNodes N M I.circuit) → Value}
    (hx : (buildInstance hN hM I.circuit).toInstance.IsSolution x)
    (i : Fin N) (j : Fin (unaryBits M)) {v : Value} (hv : v.IsPure)
    {t₀ : ℕ} (ht₀ : t₀ < numCopies N M - 1)
    (hstart : (if h0 : t₀ = 0 then x (origNode I.circuit i j)
      else x (midNode I.circuit i j ⟨t₀ - 1, by omega⟩)) = v) :
    ∀ (k : Fin (numCopies N M)), t₀ ≤ k.val → x (leafNode I.circuit i j k) = v := by
  have hK := numCopies_ge_six hN hM
  -- Prove by induction on `d` that `mid(t₀ + d - 1)` has value `v` (for `t₀ + d ≤ K - 2`)
  -- and `leaf(t₀ + d)` has value `v`.
  have hmid : ∀ d (hlt : t₀ + d < numCopies N M - 2),
      x (midNode I.circuit i j ⟨t₀ + d, hlt⟩) = v := by
    intro d
    induction d with
    | zero =>
      intro hlt
      have hg := sat_stage1Gate hN hM I hx i j ⟨t₀, by omega⟩
      have hlt0 : t₀ < numCopies N M - 2 := by omega
      simp only [stage1Gate, Gate.Satisfied, hlt0, ↓reduceDIte] at hg
      have hin : x (if h0 : t₀ = 0 then origNode I.circuit i j
          else midNode I.circuit i j ⟨t₀ - 1, by omega⟩) = v := by
        split_ifs with h0 <;> simp_all
      have hres := (hg.2 (hin ▸ hv)).2.trans hin
      convert hres using 2
    | succ d ih =>
      intro hlt
      have hprev := ih (by omega)
      have hg := sat_stage1Gate hN hM I hx i j ⟨t₀ + d + 1, by omega⟩
      have hne : t₀ + d + 1 ≠ 0 := by omega
      have hlt' : t₀ + d + 1 < numCopies N M - 2 := by omega
      simp only [stage1Gate, Gate.Satisfied, hne, ↓reduceDIte, hlt', Nat.add_sub_cancel] at hg
      have hres := (hg.2 (hprev ▸ hv)).2.trans hprev
      convert hres using 2
  intro k hk
  by_cases hlast : k.val < numCopies N M - 1
  · have hg := sat_stage1Gate hN hM I hx i j ⟨k.val, hlast⟩
    simp only [stage1Gate, Gate.Satisfied] at hg
    have hin : x (if h0 : k.val = 0 then origNode I.circuit i j
        else midNode I.circuit i j ⟨k.val - 1, by omega⟩) = v := by
      by_cases heq : k.val = t₀
      · subst heq; split_ifs with h0 <;> simp_all
      · have hne : k.val ≠ 0 := by omega
        simp only [hne, ↓reduceDIte]
        have := hmid (k.val - 1 - t₀) (by omega)
        convert this using 2
        exact congrArg (midNode I.circuit i j) (Fin.ext (by dsimp; omega))
    exact (hg.2 (hin ▸ hv)).1.trans hin
  · have hkeq : k.val = numCopies N M - 1 := by omega
    have hg := sat_stage1Gate hN hM I hx i j ⟨numCopies N M - 2, by omega⟩
    have hne : numCopies N M - 2 ≠ 0 := by omega
    have hnl : ¬ (numCopies N M - 2 < numCopies N M - 2) := Nat.lt_irrefl _
    simp only [stage1Gate, Gate.Satisfied, hne, ↓reduceDIte, hnl] at hg
    have hin : x (midNode I.circuit i j ⟨numCopies N M - 2 - 1, by omega⟩) = v := by
      by_cases heq : t₀ = numCopies N M - 2
      · subst heq; simpa [hne] using hstart
      · have := hmid (numCopies N M - 3 - t₀) (by omega)
        convert this using 2
        exact congrArg (midNode I.circuit i j) (Fin.ext (by dsimp; omega))
    have h2 := (hg.2 (hin ▸ hv)).2.trans hin
    convert h2 using 2
    exact congrArg (leafNode I.circuit i j) (Fin.ext hkeq)

/-- **Purification Lemma, part 2** ([DFHM24, Lemma 3.2(2)]): if the original input `u_{i,j}`
is pure, every leaf copy `u_{i,j}^(k)` equals `u_{i,j}`. -/
theorem purification_pure_of_root {x : Fin (nNodes N M I.circuit) → Value}
    (hx : (buildInstance hN hM I.circuit).toInstance.IsSolution x)
    (i : Fin N) (j : Fin (unaryBits M)) (hpure : (x (origNode I.circuit i j)).IsPure)
    (k : Fin (numCopies N M)) :
    x (leafNode I.circuit i j k) = x (origNode I.circuit i j) := by
  have hK := numCopies_ge_six hN hM
  exact purification_from_step hN hM I hx i j hpure (t₀ := 0) (by omega) (by simp) k (Nat.zero_le _)

/-- **Purification Lemma, key property** ([DFHM24, Lemma 3.2(1)]): in each `(i, j)` tree, at
most one leaf `k` is non-pure (`⊥`). -/
theorem purification_at_most_one_bot {x : Fin (nNodes N M I.circuit) → Value}
    (hx : (buildInstance hN hM I.circuit).toInstance.IsSolution x)
    (i : Fin N) (j : Fin (unaryBits M)) {k₁ k₂ : Fin (numCopies N M)}
    (h1 : ¬ (x (leafNode I.circuit i j k₁)).IsPure)
    (h2 : ¬ (x (leafNode I.circuit i j k₂)).IsPure) : k₁ = k₂ := by
  have hK := numCopies_ge_six hN hM
  suffices hlt : ∀ a b : Fin (numCopies N M), a.val < b.val →
      ¬ (x (leafNode I.circuit i j a)).IsPure → ¬ (x (leafNode I.circuit i j b)).IsPure → False by
    rcases lt_trichotomy k₁.val k₂.val with h | h | h
    · exact absurd (hlt k₁ k₂ h h1 h2) id
    · exact Fin.ext h
    · exact absurd (hlt k₂ k₁ h h2 h1) id
  intro a b hab ha hb
  have hg := sat_stage1Gate hN hM I hx i j ⟨a.val, by omega⟩
  simp only [stage1Gate, Gate.Satisfied] at hg
  by_cases hlast : a.val < numCopies N M - 2
  · simp only [hlast, ↓reduceDIte] at hg
    have hmidPure : (x (midNode I.circuit i j ⟨a.val, hlast⟩)).IsPure :=
      hg.1.resolve_left ha
    have hne : a.val + 1 ≠ 0 := by omega
    have hleaf := purification_from_step hN hM I hx i j hmidPure (t₀ := a.val + 1) (by omega)
      (by simp) b (by omega)
    exact hb (hleaf ▸ hmidPure)
  · simp only [hlast, ↓reduceDIte] at hg
    have hlastPure : (x (leafNode I.circuit i j ⟨numCopies N M - 1, by omega⟩)).IsPure :=
      hg.1.resolve_left ha
    have hbeq : b = ⟨numCopies N M - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    exact hb (hbeq ▸ hlastPure)

/-- A copy `k : Fin K` is *good* if every leaf `leaf(i, j, k)` has a pure bit value
([DFHM24, p. 12]). -/
def IsGoodCopy (x : Fin (nNodes N M I.circuit) → Value) (k : Fin (numCopies N M)) : Prop :=
  ∀ (i : Fin N) (j : Fin (unaryBits M)), (x (leafNode I.circuit i j k)).IsPure

instance (x : Fin (nNodes N M I.circuit) → Value) (k : Fin (numCopies N M)) :
    Decidable (IsGoodCopy I x k) :=
  inferInstanceAs (Decidable (∀ _ _, _))

/-- The set `G` of good copies. -/
def goodCopies (x : Fin (nNodes N M I.circuit) → Value) : Finset (Fin (numCopies N M)) :=
  Finset.univ.filter (IsGoodCopy I x)

/-- **Purification Lemma, part 1** ([DFHM24, Lemma 3.2(1)]): at least `K - N * (M - 1)` copies
are good. -/
theorem card_goodCopies_ge {x : Fin (nNodes N M I.circuit) → Value}
    (hx : (buildInstance hN hM I.circuit).toInstance.IsSolution x) :
    numCopies N M - N * unaryBits M ≤ (goodCopies I x).card := by
  -- Every bad copy `k` has some `(i, j)` with `leaf(i, j, k)` non-pure; by uniqueness per
  -- `(i, j)`, the number of bad copies is at most `N * (M - 1)`.
  let bad : Finset (Fin (numCopies N M)) := Finset.univ.filter (fun k => ¬ IsGoodCopy I x k)
  have hbad_le : bad.card ≤ N * unaryBits M := by
    have hsub : bad ⊆ (Finset.univ : Finset (Fin N × Fin (unaryBits M))).biUnion
        (fun p => Finset.univ.filter fun k => ¬ (x (leafNode I.circuit p.1 p.2 k)).IsPure) := by
      intro k hk
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, IsGoodCopy, not_forall] at hk
      obtain ⟨i, j, hij⟩ := hk
      exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
    calc bad.card
        ≤ ((Finset.univ : Finset (Fin N × Fin (unaryBits M))).biUnion
            (fun p => Finset.univ.filter fun k =>
              ¬ (x (leafNode I.circuit p.1 p.2 k)).IsPure)).card := Finset.card_le_card hsub
      _ ≤ ∑ p : Fin N × Fin (unaryBits M),
            (Finset.univ.filter fun k => ¬ (x (leafNode I.circuit p.1 p.2 k)).IsPure).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p : Fin N × Fin (unaryBits M), 1 := by
          refine Finset.sum_le_sum fun p _ => Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
          exact purification_at_most_one_bot hN hM I hx p.1 p.2 hk₁ hk₂
      _ = N * unaryBits M := by simp
  have hsum : (goodCopies I x).card + bad.card = numCopies N M := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (numCopies N M)))) (p := IsGoodCopy I x)
    simpa [goodCopies, bad] using this
  omega

/-- The unary-decoded coordinate `u_i^(k) ∈ Fin M` of copy `k`: the count of `1`s among
`leaf(i, j, k)` for `j < M - 1`. -/
def coordOfCopy (x : Fin (nNodes N M I.circuit) → Value) (k : Fin (numCopies N M)) (i : Fin N) :
    Fin M :=
  ⟨(Finset.univ.filter fun j : Fin (unaryBits M) =>
      isOne (x (leafNode I.circuit i j k)) = true).card,
    by
      have hle : (Finset.univ.filter fun j : Fin (unaryBits M) =>
          isOne (x (leafNode I.circuit i j k)) = true).card ≤ unaryBits M :=
        (Finset.card_filter_le _ _).trans (by simp)
      have hub : unaryBits M < M := by unfold unaryBits; omega
      exact lt_of_le_of_lt hle hub⟩

/-- The StrongSperner point `u^(k) ∈ [M]^N` represented by copy `k`. -/
def pointOfCopy (x : Fin (nNodes N M I.circuit) → Value) (k : Fin (numCopies N M)) :
    Point N M :=
  fun i => coordOfCopy hM I x k i

/-! #### Stage 2: Unary-to-binary half-adder and Circuit Lemma (DFHM24 Lemma 3.3) -/

/-- Helper: the four gates of half-adder cell `(k, i, j, r)` are satisfied by a solution. -/
theorem sat_stage2a_cell {x : Fin (nNodes N M I.circuit) → Value}
    (hx : (buildInstance hN hM I.circuit).toInstance.IsSolution x)
    (k : Fin (numCopies N M)) (i : Fin N) (j : Fin (unaryBits M)) (r : Fin (width M)) :
    let a : Fin (nNodes N M I.circuit) :=
      ⟨adderInAIdx N M k.val i.val j.val r.val,
        adderInAIdx_lt_total k.isLt i.isLt j.isLt r.isLt⟩
    let c : Fin (nNodes N M I.circuit) :=
      ⟨adderInCIdx N M k.val i.val j.val r.val,
        adderInCIdx_lt_total k.isLt i.isLt j.isLt r.isLt⟩
    (Gate.and a c (adderNode I.circuit k i j r 0)).Satisfied x ∧
    (Gate.or a c (adderNode I.circuit k i j r 1)).Satisfied x ∧
    (Gate.not (adderNode I.circuit k i j r 0) (adderNode I.circuit k i j r 2)).Satisfied x ∧
    (Gate.and (adderNode I.circuit k i j r 1) (adderNode I.circuit k i j r 2)
      (adderNode I.circuit k i j r 3)).Satisfied x := by
  have hmem : ∀ g ∈ stage2aCell I.circuit k i j r, g.Satisfied x := by
    intro g hg
    apply sat_of_mem_buildGates hN hM I hx
    simp only [buildGates, List.mem_append, stage2aGates, List.mem_flatMap,
      List.mem_finRange, true_and]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨k, i, j, r, hg⟩)))
  exact ⟨hmem _ (by simp [stage2aCell]), hmem _ (by simp [stage2aCell]),
    hmem _ (by simp [stage2aCell]), hmem _ (by simp [stage2aCell])⟩

/-- Correctness of the unary-to-binary half-adder chain for a good copy `k`:
after step `j`, the sum bits `adder(k, i, j, r, 3)` equal `(countUpTo b (j + 1)).testBit r`. -/
theorem adder_eval_of_goodCopy {x : Fin (nNodes N M I.circuit) → Value}
    (hx : (buildInstance hN hM I.circuit).toInstance.IsSolution x)
    {k : Fin (numCopies N M)} (hk : IsGoodCopy I x k) (i : Fin N) :
    ∀ (j : Fin (unaryBits M)) (r : Fin (width M)),
      x (adderNode I.circuit k i j r 3) =
        valOfBool ((countUpTo (fun t => isOne (x (leafNode I.circuit i t k)))
          (j.val + 1)).testBit r.val) := by
  set b : Fin (unaryBits M) → Bool := fun t => isOne (x (leafNode I.circuit i t k))
  have hleaf : ∀ t : Fin (unaryBits M), x (leafNode I.circuit i t k) = valOfBool (b t) :=
    fun t => (valOfBool_isOne_of_isPure (hk i t)).symm
  have hc0 : x (constNode I.circuit 6) = valOfBool false := val_const0 hN hM I hx
  intro j
  rcases j with ⟨jv, hjv⟩
  induction jv with
  | zero =>
    have hstep : ∀ (rv : ℕ) (hrv : rv < width M),
        x (adderNode I.circuit k i ⟨0, hjv⟩ ⟨rv, hrv⟩ 0) =
          valOfBool (addCarry 0 (b ⟨0, hjv⟩) (rv + 1)) ∧
        x (adderNode I.circuit k i ⟨0, hjv⟩ ⟨rv, hrv⟩ 3) =
          valOfBool ((countUpTo b 1).testBit rv) := by
      intro rv
      induction rv with
      | zero =>
        intro hrv
        obtain ⟨h1, h2, h3, h4⟩ := sat_stage2a_cell hN hM I hx k i ⟨0, hjv⟩ ⟨0, hrv⟩
        have ha : x ⟨adderInAIdx N M k.val i.val 0 0,
            adderInAIdx_lt_total k.isLt i.isLt hjv hrv⟩ = valOfBool (Nat.testBit 0 0) := by
          simpa [adderInAIdx, const0Idx, constNode] using hc0
        have hc : x ⟨adderInCIdx N M k.val i.val 0 0,
            adderInCIdx_lt_total k.isLt i.isLt hjv hrv⟩ =
            valOfBool (addCarry 0 (b ⟨0, hjv⟩) 0) := by
          simpa [adderInCIdx, addCarry, leafNode] using hleaf ⟨0, hjv⟩
        obtain ⟨hC, hS⟩ := halfAdder_cell_eval ha hc h1 h2 h3 h4
        refine ⟨hC, ?_⟩
        rw [hS, countUpTo, dite_eq_left hjv, countUpTo, testBit_add_bit]
      | succ rv ihr =>
        intro hrv
        have ⟨hprevC, _⟩ := ihr (by omega)
        obtain ⟨h1, h2, h3, h4⟩ := sat_stage2a_cell hN hM I hx k i ⟨0, hjv⟩ ⟨rv + 1, hrv⟩
        have ha : x ⟨adderInAIdx N M k.val i.val 0 (rv + 1),
            adderInAIdx_lt_total k.isLt i.isLt hjv hrv⟩ = valOfBool (Nat.testBit 0 (rv + 1)) := by
          simpa [adderInAIdx, const0Idx, constNode] using hc0
        have hc : x ⟨adderInCIdx N M k.val i.val 0 (rv + 1),
            adderInCIdx_lt_total k.isLt i.isLt hjv hrv⟩ =
            valOfBool (addCarry 0 (b ⟨0, hjv⟩) (rv + 1)) := by
          simpa [adderInCIdx, adderNode] using hprevC
        obtain ⟨hC, hS⟩ := halfAdder_cell_eval ha hc h1 h2 h3 h4
        refine ⟨hC, ?_⟩
        rw [hS, countUpTo, dite_eq_left hjv, countUpTo, testBit_add_bit]
    intro r
    exact (hstep r.val r.isLt).2
  | succ jv ihj =>
    have hprevSum := ihj (by omega)
    set aVal := countUpTo b (jv + 1)
    have hstep : ∀ (rv : ℕ) (hrv : rv < width M),
        x (adderNode I.circuit k i ⟨jv + 1, hjv⟩ ⟨rv, hrv⟩ 0) =
          valOfBool (addCarry aVal (b ⟨jv + 1, hjv⟩) (rv + 1)) ∧
        x (adderNode I.circuit k i ⟨jv + 1, hjv⟩ ⟨rv, hrv⟩ 3) =
          valOfBool ((countUpTo b (jv + 2)).testBit rv) := by
      intro rv
      induction rv with
      | zero =>
        intro hrv
        obtain ⟨h1, h2, h3, h4⟩ := sat_stage2a_cell hN hM I hx k i ⟨jv + 1, hjv⟩ ⟨0, hrv⟩
        have ha : x ⟨adderInAIdx N M k.val i.val (jv + 1) 0,
            adderInAIdx_lt_total k.isLt i.isLt hjv hrv⟩ = valOfBool (aVal.testBit 0) := by
          simpa [adderInAIdx, adderNode, aVal] using hprevSum ⟨0, hrv⟩
        have hc : x ⟨adderInCIdx N M k.val i.val (jv + 1) 0,
            adderInCIdx_lt_total k.isLt i.isLt hjv hrv⟩ =
            valOfBool (addCarry aVal (b ⟨jv + 1, hjv⟩) 0) := by
          simpa [adderInCIdx, addCarry, leafNode] using hleaf ⟨jv + 1, hjv⟩
        obtain ⟨hC, hS⟩ := halfAdder_cell_eval ha hc h1 h2 h3 h4
        refine ⟨hC, ?_⟩
        rw [hS, countUpTo, dite_eq_left hjv, testBit_add_bit]
      | succ rv ihr =>
        intro hrv
        have ⟨hprevC, _⟩ := ihr (by omega)
        obtain ⟨h1, h2, h3, h4⟩ := sat_stage2a_cell hN hM I hx k i ⟨jv + 1, hjv⟩ ⟨rv + 1, hrv⟩
        have ha : x ⟨adderInAIdx N M k.val i.val (jv + 1) (rv + 1),
            adderInAIdx_lt_total k.isLt i.isLt hjv hrv⟩ = valOfBool (aVal.testBit (rv + 1)) := by
          simpa [adderInAIdx, adderNode, aVal] using hprevSum ⟨rv + 1, hrv⟩
        have hc : x ⟨adderInCIdx N M k.val i.val (jv + 1) (rv + 1),
            adderInCIdx_lt_total k.isLt i.isLt hjv hrv⟩ =
            valOfBool (addCarry aVal (b ⟨jv + 1, hjv⟩) (rv + 1)) := by
          simpa [adderInCIdx, adderNode] using hprevC
        obtain ⟨hC, hS⟩ := halfAdder_cell_eval ha hc h1 h2 h3 h4
        refine ⟨hC, ?_⟩
        rw [hS, countUpTo, dite_eq_left hjv, testBit_add_bit]
    intro r
    exact (hstep r.val r.isLt).2

/-- **Circuit Lemma** ([DFHM24, Lemma 3.3]): for every good copy `k ∈ G` and coordinate `i`,
the circuit output node `cout(k, i)` equals `[λ(u^(k))]_i`. -/
theorem circuit_eval_of_goodCopy {x : Fin (nNodes N M I.circuit) → Value}
    (hx : (buildInstance hN hM I.circuit).toInstance.IsSolution x)
    {k : Fin (numCopies N M)} (hk : IsGoodCopy I x k) (i : Fin N) :
    x (coutNode I.circuit k i) = valOfBool (labelling I.circuit (pointOfCopy hM I x k) i) := by
  have hb := unaryBits_pos hM
  have hw := width_pos hM
  set p := pointOfCopy hM I x k
  -- Step 1: input wires of `C` carry `pointBits p`.
  have hinput : ∀ (u : Fin (N * width M)),
      x (wireNode hM I.circuit k (.input u)) = valOfBool (pointBits p u) := by
    intro u
    let qi : Fin N := (finProdFinEquiv.symm u).1
    let qr : Fin (width M) := (finProdFinEquiv.symm u).2
    have huval : u.val = qi.val * width M + qr.val := by
      have h : (finProdFinEquiv (qi, qr)).val = u.val :=
        congrArg Fin.val (Equiv.apply_symm_apply finProdFinEquiv u)
      have h1 : (finProdFinEquiv (qi, qr)).val = qr.val + width M * qi.val := rfl
      rw [h1, Nat.mul_comm] at h
      omega
    have hdiv : u.val / width M = qi.val := by
      rw [huval, Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt qr.isLt, Nat.add_zero]
    have hmod : u.val % width M = qr.val := by
      rw [huval, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt qr.isLt]
    have hwn : wireNode hM I.circuit k (.input u) =
        adderNode I.circuit k qi ⟨unaryBits M - 1, by omega⟩ qr 3 := by
      apply Fin.ext
      simp only [wireNode, wireNodeIdx, Wire.toNat_input, u.isLt, ↓reduceIte, hdiv, hmod,
        adderNode]
      rfl
    rw [hwn]
    have hadd := adder_eval_of_goodCopy hN hM I hx hk qi ⟨unaryBits M - 1, by omega⟩ qr
    have hbm1 : unaryBits M - 1 + 1 = unaryBits M := by omega
    rw [hbm1, countUpTo_full] at hadd
    exact hadd
  -- Step 2: every gate wire `g` of `C.program` carries `C.program.eval ... g`.
  have hgate : ∀ (gv : ℕ) (hgv : gv < I.circuit.size),
      x (cgateNode I.circuit k ⟨gv, hgv⟩) =
        valOfBool (I.circuit.program.eval Boolean.interpretation (pointBits p) ⟨gv, hgv⟩) := by
    intro gv
    induction gv using Nat.strong_induction_on with
    | ind gv ih =>
      intro hgv
      let g : Fin I.circuit.size := ⟨gv, hgv⟩
      have hsat : (stage2bGate hM I.circuit k g).Satisfied x := by
        apply sat_of_mem_buildGates hN hM I hx
        simp only [buildGates, List.mem_append, stage2bGates, List.mem_flatMap, List.mem_map,
          List.mem_finRange, true_and]
        exact Or.inl (Or.inl (Or.inr ⟨k, g, rfl⟩))
      -- Every argument wire of `C.program.lines g` agrees with `C.program.trace`.
      have hwire : ∀ (w : Wire (N * width M) I.circuit.size),
          w.toNat < N * width M + gv →
          x (wireNode hM I.circuit k w) =
            valOfBool (I.circuit.program.trace Boolean.interpretation (pointBits p) w) := by
        intro w hwlt
        cases w with
        | input u => exact hinput u
        | gate g' =>
          have hg'lt : g'.val < gv := by
            rw [Wire.toNat_gate] at hwlt; omega
          have heq : wireNode hM I.circuit k (.gate g') = cgateNode I.circuit k g' := by
            apply Fin.ext
            simp only [wireNode, wireNodeIdx, Wire.toNat_gate, cgateNode]
            have hge : ¬ (N * width M + g'.val < N * width M) := by omega
            simp only [hge, ↓reduceIte, Nat.add_sub_cancel_left]
          rw [heq]
          exact ih g'.val hg'lt g'.isLt
      have hwlt_all : ∀ a, ((I.circuit.program.lines g).wires a).toNat < N * width M + gv :=
        program_lines_wire_lt I.circuit.program g
      have heval : I.circuit.program.eval Boolean.interpretation (pointBits p) g =
          (I.circuit.program.lines g).eval Boolean.interpretation (pointBits p)
            (I.circuit.program.eval Boolean.interpretation (pointBits p)) :=
        (I.circuit.program.lines_eval Boolean.interpretation (pointBits p) g).symm
      rw [heval]
      unfold Line.eval
      have hstep : ∀ (line : Line Boolean.signature (N * width M) I.circuit.size),
          (∀ a, (line.wires a).toNat < N * width M + gv) →
          (match hop : line.op with
            | .const false => Gate.copy (constNode I.circuit 6) (cgateNode I.circuit k g)
            | .const true  => Gate.copy (constNode I.circuit 7) (cgateNode I.circuit k g)
            | .not => Gate.not (wireNode hM I.circuit k (line.wires (hop ▸ (0 : Fin 1))))
                (cgateNode I.circuit k g)
            | .and =>
              let w0 := wireNode hM I.circuit k (line.wires (hop ▸ (0 : Fin 2)))
              let w1 := wireNode hM I.circuit k (line.wires (hop ▸ (1 : Fin 2)))
              if w0 = w1 then Gate.copy w0 (cgateNode I.circuit k g)
              else Gate.and w0 w1 (cgateNode I.circuit k g)
            | .or =>
              let w0 := wireNode hM I.circuit k (line.wires (hop ▸ (0 : Fin 2)))
              let w1 := wireNode hM I.circuit k (line.wires (hop ▸ (1 : Fin 2)))
              if w0 = w1 then Gate.copy w0 (cgateNode I.circuit k g)
              else Gate.or w0 w1 (cgateNode I.circuit k g)).Satisfied x →
          x (cgateNode I.circuit k g) =
            valOfBool (Boolean.interpretation line.op
              (I.circuit.program.trace Boolean.interpretation (pointBits p) ∘ line.wires)) := by
        intro ⟨lop, lw⟩ hwlt hsat'
        dsimp only at hwlt hsat' ⊢
        cases lop with
        | const b =>
          cases b
          · exact hsat'.1 (val_const0 hN hM I hx)
          · exact hsat'.2 (val_const1 hN hM I hx)
        | not =>
          have hw0 := hwire (lw 0) (hwlt 0)
          change x (cgateNode I.circuit k g) =
            valOfBool (!(I.circuit.program.trace Boolean.interpretation (pointBits p) (lw 0)))
          cases hb0 : I.circuit.program.trace Boolean.interpretation (pointBits p) (lw 0)
          · rw [hb0] at hw0; exact hsat'.1 hw0
          · rw [hb0] at hw0; exact hsat'.2 hw0
        | and =>
          dsimp only at hsat'
          have hw0 := hwire (lw 0) (hwlt 0)
          have hw1 := hwire (lw 1) (hwlt 1)
          change x (cgateNode I.circuit k g) =
            valOfBool (I.circuit.program.trace Boolean.interpretation (pointBits p) (lw 0) &&
              I.circuit.program.trace Boolean.interpretation (pointBits p) (lw 1))
          split_ifs at hsat' with heqw
          · have hbe : I.circuit.program.trace Boolean.interpretation (pointBits p) (lw 0) =
                I.circuit.program.trace Boolean.interpretation (pointBits p) (lw 1) :=
              valOfBool_inj.mp (hw0.symm.trans ((congrArg x heqw).trans hw1))
            rw [← hbe]
            cases hb0 : I.circuit.program.trace Boolean.interpretation (pointBits p) (lw 0)
            · rw [hb0] at hw0; exact hsat'.1 hw0
            · rw [hb0] at hw0; exact hsat'.2 hw0
          · cases hb0 : I.circuit.program.trace Boolean.interpretation (pointBits p) (lw 0) <;>
              cases hb1 : I.circuit.program.trace Boolean.interpretation (pointBits p) (lw 1) <;>
              rw [hb0] at hw0 <;> rw [hb1] at hw1
            · exact hsat'.2 (.inl hw0)
            · exact hsat'.2 (.inl hw0)
            · exact hsat'.2 (.inr hw1)
            · exact hsat'.1 ⟨hw0, hw1⟩
        | or =>
          dsimp only at hsat'
          have hw0 := hwire (lw 0) (hwlt 0)
          have hw1 := hwire (lw 1) (hwlt 1)
          change x (cgateNode I.circuit k g) =
            valOfBool (I.circuit.program.trace Boolean.interpretation (pointBits p) (lw 0) ||
              I.circuit.program.trace Boolean.interpretation (pointBits p) (lw 1))
          split_ifs at hsat' with heqw
          · have hbe : I.circuit.program.trace Boolean.interpretation (pointBits p) (lw 0) =
                I.circuit.program.trace Boolean.interpretation (pointBits p) (lw 1) :=
              valOfBool_inj.mp (hw0.symm.trans ((congrArg x heqw).trans hw1))
            rw [← hbe]
            cases hb0 : I.circuit.program.trace Boolean.interpretation (pointBits p) (lw 0)
            · rw [hb0] at hw0; exact hsat'.1 hw0
            · rw [hb0] at hw0; exact hsat'.2 hw0
          · cases hb0 : I.circuit.program.trace Boolean.interpretation (pointBits p) (lw 0) <;>
              cases hb1 : I.circuit.program.trace Boolean.interpretation (pointBits p) (lw 1) <;>
              rw [hb0] at hw0 <;> rw [hb1] at hw1
            · exact hsat'.1 ⟨hw0, hw1⟩
            · exact hsat'.2 (.inr hw1)
            · exact hsat'.2 (.inl hw0)
            · exact hsat'.2 (.inl hw0)
      exact hstep (I.circuit.program.lines g) hwlt_all hsat
  -- Step 3: output COPY gate `stage2cGate` copies `C.outputs i` into `cout(k, i)`.
  have hcopy : (stage2cGate hM I.circuit k i).Satisfied x := by
    apply sat_of_mem_buildGates hN hM I hx
    simp only [buildGates, List.mem_append, stage2cGates, List.mem_flatMap, List.mem_map,
      List.mem_finRange, true_and]
    exact Or.inl (Or.inr ⟨k, i, rfl⟩)
  have hout : x (wireNode hM I.circuit k (I.circuit.outputs i)) =
      valOfBool (labelling I.circuit p i) := by
    unfold labelling Circuit.eval
    simp only [Function.comp_apply]
    cases hw_out : I.circuit.outputs i with
    | input u => exact hinput u
    | gate g' =>
      have heq : wireNode hM I.circuit k (.gate g') = cgateNode I.circuit k g' := by
        apply Fin.ext
        simp only [wireNode, wireNodeIdx, Wire.toNat_gate, cgateNode]
        have hge : ¬ (N * width M + g'.val < N * width M) := by omega
        simp only [hge, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [heq]
      exact hgate g'.val g'.isLt
  simp only [stage2cGate, Gate.Satisfied] at hcopy
  cases hb_out : labelling I.circuit p i
  · rw [hb_out] at hout; exact hcopy.1 hout
  · rw [hb_out] at hout; exact hcopy.2 hout

/-! #### Stage 3: Bubble-sort network and Sorting Lemma (DFHM24 Lemma 3.4) -/

/-- Helper: the `AND` and `OR` gates of sorting comparator `(i, s, p)` are satisfied. -/
theorem sat_stage3_cell {x : Fin (nNodes N M I.circuit) → Value}
    (hx : (buildInstance hN hM I.circuit).toInstance.IsSolution x)
    (i : Fin N) (s : Fin (numCopies N M)) (p : Fin (numCopies N M - 1)) :
    let hK := numCopies_ge_six hN hM
    let cur : Fin (nNodes N M I.circuit) :=
      ⟨sortCurIdx N M I.circuit.size i.val s.val p.val,
        sortCurIdx_lt_total hN hM i.isLt s.isLt p.isLt⟩
    let nxt : Fin (nNodes N M I.circuit) :=
      sortWireNode hN hM I.circuit i s.val (by omega) ⟨p.val + 1, by omega⟩
    (Gate.and cur nxt (sortNode I.circuit i s p 0)).Satisfied x ∧
    (Gate.or cur nxt (sortNode I.circuit i s p 1)).Satisfied x := by
  have hmem : ∀ gt ∈ stage3Cell hN hM I.circuit i s p, gt.Satisfied x := by
    intro gt hgt
    apply sat_of_mem_buildGates hN hM I hx
    simp only [buildGates, List.mem_append, stage3Gates, List.mem_flatMap,
      List.mem_finRange, true_and]
    exact Or.inr ⟨i, s, p, hgt⟩
  exact ⟨hmem _ (by simp [stage3Cell]), hmem _ (by simp [stage3Cell])⟩

/-- Soundness of the sorting network for `0`s: if `f₀(k) = false → x[v_i^(k)] = .zero`, then
after `s` passes `passOut^[s] f₀ p = false → x[sortWire(i, s, p)] = .zero`. -/
theorem sorting_zero_invariant {x : Fin (nNodes N M I.circuit) → Value}
    (hx : (buildInstance hN hM I.circuit).toInstance.IsSolution x)
    (i : Fin N) (f₀ : Fin (numCopies N M) → Bool)
    (hbase : ∀ p, f₀ p = false → x (coutNode I.circuit p i) = .zero) :
    ∀ (s : ℕ) (hs : s ≤ numCopies N M) (p : Fin (numCopies N M)),
      (passOut (by have := numCopies_ge_six hN hM; omega))^[s] f₀ p = false →
      x (sortWireNode hN hM I.circuit i s hs p) = .zero := by
  have hK := numCopies_ge_six hN hM
  have hK2 : 2 ≤ numCopies N M := by omega
  intro s
  induction s with
  | zero =>
    intro hs p hp
    simp only [Function.iterate_zero, id_eq] at hp
    simpa [sortWireNode, sortWireIdx, coutNode] using hbase p hp
  | succ s ih =>
    intro hs p hp
    rw [Function.iterate_succ_apply'] at hp
    set g := (passOut hK2)^[s] f₀
    have hg : ∀ q : Fin (numCopies N M), g q = false →
        x (sortWireNode hN hM I.circuit i s (by omega) q) = .zero := ih (by omega)
    have hcarry : ∀ (r : ℕ) (hr : r < numCopies N M),
        passCarry g r hr = false →
        x (if h0 : r = 0 then sortWireNode hN hM I.circuit i s (by omega) ⟨0, by omega⟩
           else sortNode I.circuit i ⟨s, by omega⟩ ⟨r - 1, by omega⟩ 1) = .zero := by
      intro r
      induction r with
      | zero =>
        intro hr hcr
        simp only [↓reduceDIte]
        exact hg ⟨0, hr⟩ hcr
      | succ r ihr =>
        intro hr hcr
        simp only [passCarry, Bool.or_eq_false_iff] at hcr
        have hprev := ihr (by omega) hcr.1
        have hnext := hg ⟨r + 1, hr⟩ hcr.2
        have ⟨_, hor⟩ := sat_stage3_cell hN hM I hx i ⟨s, by omega⟩ ⟨r, by omega⟩
        simp only [Gate.Satisfied] at hor
        have hcur_eq : x ⟨sortCurIdx N M I.circuit.size i.val s r,
            sortCurIdx_lt_total hN hM i.isLt (by omega) (by omega)⟩ = .zero := by
          unfold sortCurIdx
          split_ifs at hprev ⊢ with h0
          · simpa [sortWireNode] using hprev
          · simpa [sortNode] using hprev
        simpa [Nat.add_sub_cancel] using hor.1 ⟨hcur_eq, hnext⟩
    unfold passOut at hp
    split_ifs at hp with hlt
    · have ⟨hand, _⟩ := sat_stage3_cell hN hM I hx i ⟨s, by omega⟩ ⟨p.val, hlt⟩
      simp only [Gate.Satisfied] at hand
      have hsw : sortWireNode hN hM I.circuit i (s + 1) hs p =
          sortNode I.circuit i ⟨s, by omega⟩ ⟨p.val, hlt⟩ 0 := by
        apply Fin.ext; simp [sortWireNode, sortWireIdx, hlt, sortNode]
      rw [hsw]
      rw [Bool.and_eq_false_iff] at hp
      rcases hp with hcl | hrl
      · have hprev := hcarry p.val p.isLt hcl
        have hcur_eq : x ⟨sortCurIdx N M I.circuit.size i.val s p.val,
            sortCurIdx_lt_total hN hM i.isLt (by omega) hlt⟩ = .zero := by
          unfold sortCurIdx
          split_ifs at hprev ⊢ with h0
          · simpa [sortWireNode] using hprev
          · simpa [sortNode] using hprev
        exact hand.2 (.inl hcur_eq)
      · exact hand.2 (.inr (hg ⟨p.val + 1, by omega⟩ hrl))
    · have hsw : sortWireNode hN hM I.circuit i (s + 1) hs p =
          sortNode I.circuit i ⟨s, by omega⟩ ⟨numCopies N M - 2, by omega⟩ 1 := by
        apply Fin.ext; simp [sortWireNode, sortWireIdx, hlt, sortNode]
      rw [hsw]
      have hc := hcarry (numCopies N M - 1) (by omega) hp
      have hne : numCopies N M - 1 ≠ 0 := by omega
      simp only [hne, ↓reduceDIte] at hc
      convert hc using 2

/-- Soundness of the sorting network for `1`s: if `f₁(k) = true → x[v_i^(k)] = .one`, then
after `s` passes `passOut^[s] f₁ p = true → x[sortWire(i, s, p)] = .one`. -/
theorem sorting_one_invariant {x : Fin (nNodes N M I.circuit) → Value}
    (hx : (buildInstance hN hM I.circuit).toInstance.IsSolution x)
    (i : Fin N) (f₁ : Fin (numCopies N M) → Bool)
    (hbase : ∀ p, f₁ p = true → x (coutNode I.circuit p i) = .one) :
    ∀ (s : ℕ) (hs : s ≤ numCopies N M) (p : Fin (numCopies N M)),
      (passOut (by have := numCopies_ge_six hN hM; omega))^[s] f₁ p = true →
      x (sortWireNode hN hM I.circuit i s hs p) = .one := by
  have hK := numCopies_ge_six hN hM
  have hK2 : 2 ≤ numCopies N M := by omega
  intro s
  induction s with
  | zero =>
    intro hs p hp
    simp only [Function.iterate_zero, id_eq] at hp
    simpa [sortWireNode, sortWireIdx, coutNode] using hbase p hp
  | succ s ih =>
    intro hs p hp
    rw [Function.iterate_succ_apply'] at hp
    set g := (passOut hK2)^[s] f₁
    have hg : ∀ q : Fin (numCopies N M), g q = true →
        x (sortWireNode hN hM I.circuit i s (by omega) q) = .one := ih (by omega)
    have hcarry : ∀ (r : ℕ) (hr : r < numCopies N M),
        passCarry g r hr = true →
        x (if h0 : r = 0 then sortWireNode hN hM I.circuit i s (by omega) ⟨0, by omega⟩
           else sortNode I.circuit i ⟨s, by omega⟩ ⟨r - 1, by omega⟩ 1) = .one := by
      intro r
      induction r with
      | zero =>
        intro hr hcr
        simp only [↓reduceDIte]
        exact hg ⟨0, hr⟩ hcr
      | succ r ihr =>
        intro hr hcr
        simp only [passCarry, Bool.or_eq_true] at hcr
        have ⟨_, hor⟩ := sat_stage3_cell hN hM I hx i ⟨s, by omega⟩ ⟨r, by omega⟩
        simp only [Gate.Satisfied] at hor
        rcases hcr with hcl | hrl
        · have hprev := ihr (by omega) hcl
          have hcur_eq : x ⟨sortCurIdx N M I.circuit.size i.val s r,
              sortCurIdx_lt_total hN hM i.isLt (by omega) (by omega)⟩ = .one := by
            unfold sortCurIdx
            split_ifs at hprev ⊢ with h0
            · simpa [sortWireNode] using hprev
            · simpa [sortNode] using hprev
          simpa [Nat.add_sub_cancel] using hor.2 (.inl hcur_eq)
        · simpa [Nat.add_sub_cancel] using hor.2 (.inr (hg ⟨r + 1, hr⟩ hrl))
    unfold passOut at hp
    split_ifs at hp with hlt
    · have ⟨hand, _⟩ := sat_stage3_cell hN hM I hx i ⟨s, by omega⟩ ⟨p.val, hlt⟩
      simp only [Gate.Satisfied] at hand
      have hsw : sortWireNode hN hM I.circuit i (s + 1) hs p =
          sortNode I.circuit i ⟨s, by omega⟩ ⟨p.val, hlt⟩ 0 := by
        apply Fin.ext; simp [sortWireNode, sortWireIdx, hlt, sortNode]
      rw [hsw]
      rw [Bool.and_eq_true] at hp
      have hprev := hcarry p.val p.isLt hp.1
      have hcur_eq : x ⟨sortCurIdx N M I.circuit.size i.val s p.val,
          sortCurIdx_lt_total hN hM i.isLt (by omega) hlt⟩ = .one := by
        unfold sortCurIdx
        split_ifs at hprev ⊢ with h0
        · simpa [sortWireNode] using hprev
        · simpa [sortNode] using hprev
      exact hand.1 ⟨hcur_eq, hg ⟨p.val + 1, by omega⟩ hp.2⟩
    · have hsw : sortWireNode hN hM I.circuit i (s + 1) hs p =
          sortNode I.circuit i ⟨s, by omega⟩ ⟨numCopies N M - 2, by omega⟩ 1 := by
        apply Fin.ext; simp [sortWireNode, sortWireIdx, hlt, sortNode]
      rw [hsw]
      have hc := hcarry (numCopies N M - 1) (by omega) hp
      have hne : numCopies N M - 1 ≠ 0 := by omega
      simp only [hne, ↓reduceDIte] at hc
      convert hc using 2

/-- Number of `0` outputs among `cout(k, i)` for `k : Fin K`. -/
def countZeroOut (x : Fin (nNodes N M I.circuit) → Value) (i : Fin N) : ℕ :=
  (Finset.univ.filter fun k : Fin (numCopies N M) => x (coutNode I.circuit k i) = .zero).card

/-- Number of `1` outputs among `cout(k, i)` for `k : Fin K`. -/
def countOneOut (x : Fin (nNodes N M I.circuit) → Value) (i : Fin N) : ℕ :=
  (Finset.univ.filter fun k : Fin (numCopies N M) => x (coutNode I.circuit k i) = .one).card

/-- **Sorting Lemma, zeros half** ([DFHM24, Lemma 3.4]): the first `K0` outputs of the `i`-th
sorting gadget are `0`. -/
theorem sorting_zeros {x : Fin (nNodes N M I.circuit) → Value}
    (hx : (buildInstance hN hM I.circuit).toInstance.IsSolution x)
    (i : Fin N) (p : Fin (numCopies N M)) (hp : p.val < countZeroOut I x i) :
    x (sortWireNode hN hM I.circuit i (numCopies N M) le_rfl p) = .zero := by
  have hK := numCopies_ge_six hN hM
  have hK2 : 2 ≤ numCopies N M := by omega
  let f₀ : Fin (numCopies N M) → Bool := fun k => decide (x (coutNode I.circuit k i) ≠ .zero)
  apply sorting_zero_invariant hN hM I hx i f₀
  · intro q hq; simpa [f₀] using hq
  · have hsort := ofFn_passOut_iter hK2 f₀ (numCopies N M)
    have hlen : (List.ofFn f₀).length = numCopies N M := List.length_ofFn
    have hiter := bubblePass_iter_length (List.ofFn f₀)
    rw [hlen] at hiter
    rw [hiter] at hsort
    have hget : ((passOut hK2)^[numCopies N M] f₀ p) =
        (List.replicate (numCopies N M - (List.ofFn f₀).count true) false ++
          List.replicate ((List.ofFn f₀).count true) true)[p.val]'(by
            have := List.count_le_length (a := true) (l := List.ofFn f₀)
            rw [hlen] at this; simp; omega) := by
      have h1 : (List.ofFn ((passOut hK2)^[numCopies N M] f₀))[p.val]'(by simp) =
          (passOut hK2)^[numCopies N M] f₀ p := List.getElem_ofFn (by simp)
      rw [← h1]
      simp only [hsort]
    rw [hget]
    have hcnt : numCopies N M - (List.ofFn f₀).count true = countZeroOut I x i := by
      rw [count_ofFn_eq_card]
      have hadd := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (numCopies N M))))
        (p := fun k : Fin (numCopies N M) => x (coutNode I.circuit k i) = .zero)
      have hconv : (Finset.univ.filter fun k : Fin (numCopies N M) => f₀ k = true) =
          Finset.univ.filter fun k : Fin (numCopies N M) =>
            ¬ x (coutNode I.circuit k i) = .zero := by
        ext k; simp [f₀]
      rw [hconv]
      unfold countZeroOut
      simp only [Finset.card_univ, Fintype.card_fin] at hadd
      omega
    rw [List.getElem_append_left (by rw [List.length_replicate, hcnt]; exact hp)]
    simp

/-- **Sorting Lemma, ones half** ([DFHM24, Lemma 3.4]): the last `K1` outputs of the `i`-th
sorting gadget are `1`. -/
theorem sorting_ones {x : Fin (nNodes N M I.circuit) → Value}
    (hx : (buildInstance hN hM I.circuit).toInstance.IsSolution x)
    (i : Fin N) (p : Fin (numCopies N M)) (hp : numCopies N M - countOneOut I x i ≤ p.val) :
    x (sortWireNode hN hM I.circuit i (numCopies N M) le_rfl p) = .one := by
  have hK := numCopies_ge_six hN hM
  have hK2 : 2 ≤ numCopies N M := by omega
  let f₁ : Fin (numCopies N M) → Bool := fun k => decide (x (coutNode I.circuit k i) = .one)
  apply sorting_one_invariant hN hM I hx i f₁
  · intro q hq; simpa [f₁] using hq
  · have hsort := ofFn_passOut_iter hK2 f₁ (numCopies N M)
    have hlen : (List.ofFn f₁).length = numCopies N M := List.length_ofFn
    have hiter := bubblePass_iter_length (List.ofFn f₁)
    rw [hlen] at hiter
    rw [hiter] at hsort
    have hget : ((passOut hK2)^[numCopies N M] f₁ p) =
        (List.replicate (numCopies N M - (List.ofFn f₁).count true) false ++
          List.replicate ((List.ofFn f₁).count true) true)[p.val]'(by
            have := List.count_le_length (a := true) (l := List.ofFn f₁)
            rw [hlen] at this; simp; omega) := by
      have h1 : (List.ofFn ((passOut hK2)^[numCopies N M] f₁))[p.val]'(by simp) =
          (passOut hK2)^[numCopies N M] f₁ p := List.getElem_ofFn (by simp)
      rw [← h1]
      simp only [hsort]
    rw [hget]
    have hcnt : (List.ofFn f₁).count true = countOneOut I x i := by
      rw [count_ofFn_eq_card]
      unfold countOneOut
      congr 1
    rw [List.getElem_append_right (by rw [List.length_replicate, hcnt]; exact hp)]
    simp

/-! #### Stage 4: Selection Lemma (DFHM24 Lemma 3.5) -/

theorem sat_stage4Gate {x : Fin (nNodes N M I.circuit) → Value}
    (hx : (buildInstance hN hM I.circuit).toInstance.IsSolution x)
    (i : Fin N) (j : Fin (unaryBits M)) :
    (stage4Gate hN hM I.circuit i j).Satisfied x := by
  apply sat_of_mem_buildGates hN hM I hx
  simp only [buildGates, List.mem_append, stage4Gates, List.mem_flatMap, List.mem_map,
    List.mem_finRange, true_and]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, j, rfl⟩)))))

theorem countZero_add_countOne_ge {x : Fin (nNodes N M I.circuit) → Value}
    (hx : (buildInstance hN hM I.circuit).toInstance.IsSolution x) (i : Fin N) :
    numCopies N M - N * unaryBits M ≤ countZeroOut I x i + countOneOut I x i := by
  have hsub : goodCopies I x ⊆
      (Finset.univ.filter fun k : Fin (numCopies N M) => x (coutNode I.circuit k i) = .zero) ∪
      (Finset.univ.filter fun k : Fin (numCopies N M) => x (coutNode I.circuit k i) = .one) := by
    intro k hk
    simp only [goodCopies, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hval := circuit_eval_of_goodCopy hN hM I hx hk i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hlb : labelling I.circuit (pointOfCopy hM I x k) i <;> rw [hlb] at hval
    · exact Or.inl hval
    · exact Or.inr hval
  have hdisj : Disjoint
      (Finset.univ.filter fun k : Fin (numCopies N M) => x (coutNode I.circuit k i) = .zero)
      (Finset.univ.filter fun k : Fin (numCopies N M) => x (coutNode I.circuit k i) = .one) := by
    rw [Finset.disjoint_left]
    intro k h0 h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    rw [h0] at h1
    exact Value.noConfusion h1
  calc numCopies N M - N * unaryBits M
      ≤ (goodCopies I x).card := card_goodCopies_ge hN hM I hx
    _ ≤ _ := Finset.card_le_card hsub
    _ = countZeroOut I x i + countOneOut I x i := Finset.card_union_of_disjoint hdisj

/-- In each coordinate `i`, at most one original input `orig(i, j)` is non-pure. -/
theorem selection_at_most_one_bot {x : Fin (nNodes N M I.circuit) → Value}
    (hx : (buildInstance hN hM I.circuit).toInstance.IsSolution x)
    (i : Fin N) {j₁ j₂ : Fin (unaryBits M)}
    (h1 : ¬ (x (origNode I.circuit i j₁)).IsPure)
    (h2 : ¬ (x (origNode I.circuit i j₂)).IsPure) : j₁ = j₂ := by
  have hsum := countZero_add_countOne_ge hN hM I hx i
  have hsel_nonpure : ∀ j : Fin (unaryBits M),
      ¬ (x (origNode I.circuit i j)).IsPure →
      countZeroOut I x i ≤ selIdx N M j.val ∧
        selIdx N M j.val < numCopies N M - countOneOut I x i := by
    intro j hj
    have hcopy := sat_stage4Gate hN hM I hx i j
    simp only [stage4Gate, Gate.Satisfied] at hcopy
    constructor
    · by_contra hlt
      push Not at hlt
      have hz := sorting_zeros hN hM I hx i ⟨selIdx N M j.val, selIdx_lt j.isLt⟩ hlt
      exact hj (.inl (hcopy.1 hz))
    · by_contra hge
      push Not at hge
      have ho := sorting_ones hN hM I hx i ⟨selIdx N M j.val, selIdx_lt j.isLt⟩ hge
      exact hj (.inr (hcopy.2 ho))
  obtain ⟨ha1, hb1⟩ := hsel_nonpure j₁ h1
  obtain ⟨ha2, hb2⟩ := hsel_nonpure j₂ h2
  rcases lt_trichotomy j₁.val j₂.val with hlt | heq | hgt
  · have hgap : selIdx N M j₁.val + stride N M ≤ selIdx N M j₂.val := by
      unfold selIdx; nlinarith
    unfold stride at hgap; omega
  · exact Fin.ext heq
  · have hgap : selIdx N M j₂.val + stride N M ≤ selIdx N M j₁.val := by
      unfold selIdx; nlinarith
    unfold stride at hgap; omega

/-- **Selection Lemma, part 1** ([DFHM24, Lemma 3.5(1)]): all good copies represent points
within `ℓ∞`-distance `1` of each other. -/
theorem selection_close {x : Fin (nNodes N M I.circuit) → Value}
    (hx : (buildInstance hN hM I.circuit).toInstance.IsSolution x)
    {k₁ k₂ : Fin (numCopies N M)} (_hk₁ : IsGoodCopy I x k₁) (_hk₂ : IsGoodCopy I x k₂)
    (i : Fin N) :
    (pointOfCopy hM I x k₁ i).val ≤ (pointOfCopy hM I x k₂ i).val + 1 := by
  -- Every `j` where `k₁` has `1` and `k₂` has `0` must have `orig(i, j)` non-pure,
  -- so there is at most one such `j`.
  let s1 := Finset.univ.filter fun j : Fin (unaryBits M) =>
    isOne (x (leafNode I.circuit i j k₁)) = true
  let s2 := Finset.univ.filter fun j : Fin (unaryBits M) =>
    isOne (x (leafNode I.circuit i j k₂)) = true
  change s1.card ≤ s2.card + 1
  have hdiff : (s1 \ s2).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
    have hnotpure : ∀ j ∈ s1 \ s2, ¬ (x (origNode I.circuit i j)).IsPure := by
      intro j hj hpure
      simp only [Finset.mem_sdiff, s1, s2, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have heq1 := purification_pure_of_root hN hM I hx i j hpure k₁
      have heq2 := purification_pure_of_root hN hM I hx i j hpure k₂
      rw [heq1] at hj
      rw [heq2] at hj
      exact hj.2 hj.1
    exact selection_at_most_one_bot hN hM I hx i (hnotpure j₁ hj₁) (hnotpure j₂ hj₂)
  have hle : s1.card ≤ s2.card + (s1 \ s2).card := by
    have hsub : s1 ⊆ s2 ∪ (s1 \ s2) := fun j hj => by
      by_cases h : j ∈ s2
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hj, h⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

/-- **Selection Lemma, part 2** ([DFHM24, Lemma 3.5(2)]): if every good copy has the same
Boolean output `b` in coordinate `i`, then every original input `orig(i, j)` equals `b`. -/
theorem selection_agree {x : Fin (nNodes N M I.circuit) → Value}
    (hx : (buildInstance hN hM I.circuit).toInstance.IsSolution x)
    (i : Fin N) (b : Bool)
    (hall : ∀ k ∈ goodCopies I x, x (coutNode I.circuit k i) = valOfBool b)
    (j : Fin (unaryBits M)) :
    x (origNode I.circuit i j) = valOfBool b := by
  have hgood := card_goodCopies_ge hN hM I hx
  have hcopy := sat_stage4Gate hN hM I hx i j
  simp only [stage4Gate, Gate.Satisfied] at hcopy
  cases b
  · have hK0 : numCopies N M - N * unaryBits M ≤ countZeroOut I x i := by
      refine hgood.trans (Finset.card_le_card fun k hk => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hall k hk
    have hlt : selIdx N M j.val < countZeroOut I x i := by
      have hj := j.isLt
      have h1 : selIdx N M j.val ≤ unaryBits M * stride N M := by
        unfold selIdx; exact Nat.mul_le_mul_right _ hj
      have h2 : numCopies N M = unaryBits M * stride N M + stride N M := by
        unfold numCopies; ring
      unfold stride at h1 h2
      omega
    exact hcopy.1 (sorting_zeros hN hM I hx i ⟨selIdx N M j.val, selIdx_lt j.isLt⟩ hlt)
  · have hK1 : numCopies N M - N * unaryBits M ≤ countOneOut I x i := by
      refine hgood.trans (Finset.card_le_card fun k hk => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hall k hk
    have hge : numCopies N M - countOneOut I x i ≤ selIdx N M j.val := by
      have h1 : stride N M ≤ selIdx N M j.val := by
        unfold selIdx; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      unfold stride at h1
      omega
    exact hcopy.2 (sorting_ones hN hM I hx i ⟨selIdx N M j.val, selIdx_lt j.isLt⟩ hge)

/-! #### Solution Lemma (DFHM24 Lemma 3.6) and thinning to `N` points (DFHM22a Lemma 3.1) -/

/-- `goodCopies` is nonempty for any solution `x`. -/
theorem goodCopies_nonempty {x : Fin (nNodes N M I.circuit) → Value}
    (hx : (buildInstance hN hM I.circuit).toInstance.IsSolution x) :
    (goodCopies I x).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hge := card_goodCopies_ge hN hM I hx
  rw [hemp, Finset.card_empty] at hge
  have hb := unaryBits_pos hM
  have hlt : N * unaryBits M < numCopies N M := by
    unfold numCopies stride
    have h1 : 2 ≤ unaryBits M + 1 := by omega
    have h2 : 1 ≤ N * unaryBits M + 1 := Nat.succ_pos _
    nlinarith
  omega

/-- **Solution Lemma, cover property** ([DFHM24, Lemma 3.6]): the points `{u^(k) : k ∈ G}`
cover every coordinate and both signs. -/
theorem goodCopies_cover {x : Fin (nNodes N M I.circuit) → Value}
    (hx : (buildInstance hN hM I.circuit).toInstance.IsSolution x) :
    ∀ (i : Fin N) (l : Bool), ∃ k ∈ goodCopies I x,
      labelling I.circuit (pointOfCopy hM I x k) i = l := by
  intro i l
  by_contra hno
  push Not at hno
  -- Every good copy `k` has label `!l` in coordinate `i`.
  have hall : ∀ k ∈ goodCopies I x, x (coutNode I.circuit k i) = valOfBool (!l) := by
    intro k hk
    have hk' : IsGoodCopy I x k := (Finset.mem_filter.mp hk).2
    have hne : labelling I.circuit (pointOfCopy hM I x k) i ≠ l := hno k hk
    have heq : labelling I.circuit (pointOfCopy hM I x k) i = !l := by
      cases hval : labelling I.circuit (pointOfCopy hM I x k) i <;> cases l <;> simp_all
    rw [circuit_eval_of_goodCopy hN hM I hx hk' i, heq]
  have horig : ∀ j : Fin (unaryBits M), x (origNode I.circuit i j) = valOfBool (!l) :=
    selection_agree hN hM I hx i (!l) hall
  obtain ⟨k₀, hk₀⟩ := goodCopies_nonempty hN hM I hx
  have hleaves : ∀ j : Fin (unaryBits M), x (leafNode I.circuit i j k₀) = valOfBool (!l) := by
    intro j
    rw [purification_pure_of_root hN hM I hx i j (horig j ▸ valOfBool_isPure (!l)) k₀, horig j]
  have hk₀_lbl : labelling I.circuit (pointOfCopy hM I x k₀) i = !l := by
    have hne := hno k₀ hk₀
    cases hval : labelling I.circuit (pointOfCopy hM I x k₀) i <;> cases l <;> simp_all
  cases l
  · -- `!l = true`: all leaves are `1`, so `u_i^(k₀) = M - 1`, contradicting `BoundaryHigh`.
    have hcoord : (pointOfCopy hM I x k₀ i).val = M - 1 := by
      simp only [pointOfCopy, coordOfCopy, hleaves, isOne_valOfBool, Bool.not_false,
        Finset.filter_true]
      rw [Finset.card_univ, Fintype.card_fin]
      rfl
    have hbd := I.high (pointOfCopy hM I x k₀) i hcoord
    rw [hbd] at hk₀_lbl
    exact Bool.false_ne_true hk₀_lbl
  · -- `!l = false`: all leaves are `0`, so `u_i^(k₀) = 0`, contradicting `BoundaryLow`.
    have hcoord : (pointOfCopy hM I x k₀ i).val = 0 := by
      simp only [pointOfCopy, coordOfCopy, hleaves, isOne_valOfBool, Bool.not_true,
        Bool.false_eq_true, Finset.filter_false, Finset.card_empty]
    have hbd := I.low (pointOfCopy hM I x k₀) i hcoord
    rw [hbd] at hk₀_lbl
    exact Bool.false_ne_true hk₀_lbl.symm

/-! ### Back-map: thinning good copies to `N` points ([DFHM22a, Lemma 3.1]) -/

/-- List of all good copy indices `k : Fin K` in increasing order. -/
def goodCopyList (x : Fin (nNodes N M I.circuit) → Value) : List (Fin (numCopies N M)) :=
  (List.finRange (numCopies N M)).filter fun k => decide (IsGoodCopy I x k)

/-- Label read directly from `cout(k, i)` in assignment `x` (matches `labelling I.circuit`
for every good copy of a solution, and needs no circuit evaluation). -/
def labelOfCopy (x : Fin (nNodes N M I.circuit) → Value) (k : Fin (numCopies N M)) : Label N :=
  fun i => isOne (x (coutNode I.circuit k i))

theorem labelOfCopy_eq_labelling {x : Fin (nNodes N M I.circuit) → Value}
    (hx : (buildInstance hN hM I.circuit).toInstance.IsSolution x)
    {k : Fin (numCopies N M)} (hk : IsGoodCopy I x k) (i : Fin N) :
    labelOfCopy I x k i = labelling I.circuit (pointOfCopy hM I x k) i := by
  unfold labelOfCopy
  rw [circuit_eval_of_goodCopy hN hM I hx hk i, isOne_valOfBool]

end Correctness

section Thinning

variable {N M : ℕ}

/-- Thin a list of `(point, label)` pairs (for `N ≥ 2`) down to a `Candidate N M` of `N`
points [DFHM22a, Lemma 3.1]:
1. Pick `p₀` (head of the list, fallback all-zeros point).
2. For each `i < N`, pick `q_i` from the list with opposite sign in coordinate `i`
   (fallback `p₀`).
3. If some coordinate `i₀` has ALL `q_j` agreeing with `!(lbl p₀ i₀)`, replace `q_{i₀}` with
   `p₀`; otherwise keep `(q_0, ..., q_{N-1})`. -/
def thinCandidates (hM : 2 ≤ M) (pairs : List (Point N M × Label N)) : Candidate N M :=
  let fallback : Point N M × Label N := (fun _ => ⟨0, by omega⟩, fun _ => false)
  let p0 := pairs.headD fallback
  let qs : Fin N → Point N M × Label N := fun i =>
    (pairs.find? fun q => q.2 i != p0.2 i).getD p0
  match (List.finRange N).find? fun i0 =>
      (List.finRange N).all fun j => (qs j).2 i0 != p0.2 i0 with
  | none => fun j => (qs j).1
  | some i0 => fun j => if j = i0 then p0.1 else (qs j).1

/-- Correctness of `thinCandidates` for `N ≥ 2`: if `pairs` is nonempty, every pair has the
true label `lam`, every two points in `pairs` are within `ℓ∞`-distance `1`, and `pairs` covers
all labels, then `thinCandidates` returns a valid `StrongSperner` solution of `N` points. -/
theorem isSolution_thinCandidates {lam : Labelling N M} (hN : 2 ≤ N) (hM : 2 ≤ M)
    {pairs : List (Point N M × Label N)} (hne : pairs ≠ [])
    (hlbl : ∀ p ∈ pairs, p.2 = lam p.1)
    (hclose : ∀ p ∈ pairs, ∀ q ∈ pairs, ∀ i : Fin N, (p.1 i).val ≤ (q.1 i).val + 1)
    (hcover : ∀ (i : Fin N) (l : Bool), ∃ p ∈ pairs, lam p.1 i = l) :
    Close (thinCandidates hM pairs) ∧ Cover lam (thinCandidates hM pairs) := by
  let fallback : Point N M × Label N := (fun _ => ⟨0, by omega⟩, fun _ => false)
  let p0 := pairs.headD fallback
  have hp0_mem : p0 ∈ pairs := by
    cases pairs with
    | nil => exact absurd rfl hne
    | cons a as => simp [p0]
  let qs : Fin N → Point N M × Label N := fun i =>
    (pairs.find? fun q => q.2 i != p0.2 i).getD p0
  have hqs_mem : ∀ i : Fin N, qs i ∈ pairs := by
    intro i
    dsimp only [qs]
    cases hfind : pairs.find? fun q => q.2 i != p0.2 i with
    | none => exact hp0_mem
    | some q => exact List.mem_of_find?_eq_some hfind
  have hqs_opp : ∀ i : Fin N, (qs i).2 i = !(p0.2 i) := by
    intro i
    dsimp only [qs]
    cases hfind : pairs.find? fun q => q.2 i != p0.2 i with
    | none =>
      obtain ⟨p, hp, hpl⟩ := hcover i (!(p0.2 i))
      have htest : (p.2 i != p0.2 i) = true := by
        rw [hlbl p hp, hpl]; cases p0.2 i <;> rfl
      have hcontra := List.find?_eq_none.mp hfind p hp
      exact absurd htest hcontra
    | some q =>
      have htest := List.find?_some hfind
      cases hq : q.2 i <;> cases hp : p0.2 i <;> simp_all
  let res := (List.finRange N).find? fun i0 =>
    (List.finRange N).all fun j => (qs j).2 i0 != p0.2 i0
  have hthin_eq : thinCandidates hM pairs =
      match res with
      | none => fun j => (qs j).1
      | some i0 => fun j => if j = i0 then p0.1 else (qs j).1 := rfl
  have hthin_mem : ∀ j : Fin N, ∃ pair ∈ pairs,
      pair.1 = thinCandidates hM pairs j ∧ pair.2 = lam (thinCandidates hM pairs j) := by
    intro j
    rw [hthin_eq]
    cases res with
    | none => exact ⟨qs j, hqs_mem j, rfl, hlbl _ (hqs_mem j)⟩
    | some i0 =>
      dsimp only
      split_ifs with hj
      · exact ⟨p0, hp0_mem, rfl, hlbl _ hp0_mem⟩
      · exact ⟨qs j, hqs_mem j, rfl, hlbl _ (hqs_mem j)⟩
  constructor
  · -- `Close`: every output point comes from `pairs`.
    intro j₁ j₂ i
    obtain ⟨pa, hpa, hpa1, _⟩ := hthin_mem j₁
    obtain ⟨pb, hpb, hpb1, _⟩ := hthin_mem j₂
    rw [← hpa1, ← hpb1]
    exact hclose pa hpa pb hpb i
  · -- `Cover`: split on `res`.
    intro i l
    rw [hthin_eq]
    cases hfind : res with
    | none =>
      dsimp only
      by_cases hl : l = !(p0.2 i)
      · refine ⟨i, ?_⟩
        rw [← hlbl (qs i) (hqs_mem i), hqs_opp i, hl]
      · have hle : l = p0.2 i := by cases l <;> cases h : p0.2 i <;> simp_all
        have hnotall := List.find?_eq_none.mp hfind i (List.mem_finRange i)
        simp only [List.all_eq_true, List.mem_finRange, true_implies, not_forall] at hnotall
        obtain ⟨j, hj⟩ := hnotall
        refine ⟨j, ?_⟩
        rw [← hlbl (qs j) (hqs_mem j), hle]
        cases h1 : (qs j).2 i <;> cases h2 : p0.2 i <;> simp_all
    | some i0 =>
      have hall : ∀ j : Fin N, (qs j).2 i0 = !(p0.2 i0) := by
        have htest := List.find?_some hfind
        simp only [List.all_eq_true, List.mem_finRange, true_implies] at htest
        intro j
        have := htest j
        cases h1 : (qs j).2 i0 <;> cases h2 : p0.2 i0 <;> simp_all
      by_cases hl : l = p0.2 i
      · refine ⟨i0, ?_⟩
        dsimp only
        simp only [↓reduceIte]
        rw [← hlbl p0 hp0_mem, hl]
      · have hlopp : l = !(p0.2 i) := by cases l <;> cases h : p0.2 i <;> simp_all
        by_cases hi : i = i0
        · subst hi
          let j : Fin N := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
          have hji : j ≠ i := by
            dsimp only [j]
            split_ifs with h0
            · intro h; have := congrArg Fin.val h; dsimp at this; omega
            · intro h; have := congrArg Fin.val h; dsimp at this; omega
          refine ⟨j, ?_⟩
          dsimp only
          simp only [hji, ↓reduceIte]
          rw [← hlbl (qs j) (hqs_mem j), hall j, hlopp]
        · refine ⟨i, ?_⟩
          dsimp only
          simp only [hi, ↓reduceIte]
          rw [← hlbl (qs i) (hqs_mem i), hqs_opp i, hlopp]

/-- The back-map of the StrongSperner-to-Pure-Circuit reduction: collect `(pointOfCopy,
labelOfCopy)` over all good copies and thin to `N` points. -/
def backPureCircuit (hM : 2 ≤ M) (I : CircuitInstance N M)
    (x : Fin (nNodes N M I.circuit) → Value) : Candidate N M :=
  thinCandidates hM
    ((goodCopyList I x).map fun k => (pointOfCopy hM I x k, labelOfCopy I x k))

/-- **Solution Lemma** ([DFHM24, Lemma 3.6]): any solution of `buildInstance` maps via
`backPureCircuit` to a valid `StrongSperner` solution of `I`. -/
theorem isSolution_backPureCircuit (hN : 2 ≤ N) (hM : 2 ≤ M) (I : CircuitInstance N M)
    {x : Fin (nNodes N M I.circuit) → Value}
    (hx : (buildInstance hN hM I.circuit).toInstance.IsSolution x) :
    I.toInstance.IsSolution (backPureCircuit hM I x) := by
  have hmem_good : ∀ k : Fin (numCopies N M), k ∈ goodCopyList I x ↔ k ∈ goodCopies I x := by
    intro k; simp [goodCopyList, goodCopies]
  apply isSolution_thinCandidates hN hM
  · obtain ⟨k₀, hk₀⟩ := goodCopies_nonempty hN hM I hx
    intro hemp
    have hnil := List.map_eq_nil_iff.mp hemp
    have : k₀ ∈ ([] : List (Fin (numCopies N M))) := hnil ▸ (hmem_good k₀).mpr hk₀
    simp at this
  · intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    have hkg : IsGoodCopy I x k := (Finset.mem_filter.mp ((hmem_good k).mp hk)).2
    funext i
    exact labelOfCopy_eq_labelling hN hM I hx hkg i
  · intro p hp q hq i
    simp only [List.mem_map] at hp hq
    obtain ⟨k₁, hk₁, rfl⟩ := hp
    obtain ⟨k₂, hk₂, rfl⟩ := hq
    have h1 : IsGoodCopy I x k₁ := (Finset.mem_filter.mp ((hmem_good k₁).mp hk₁)).2
    have h2 : IsGoodCopy I x k₂ := (Finset.mem_filter.mp ((hmem_good k₂).mp hk₂)).2
    exact selection_close hN hM I hx h1 h2 i
  · intro i l
    obtain ⟨k, hk, hkl⟩ := goodCopies_cover hN hM I hx i l
    exact ⟨(pointOfCopy hM I x k, labelOfCopy I x k),
      List.mem_map.mpr ⟨k, (hmem_good k).mpr hk, rfl⟩, hkl⟩

end Thinning

end TfnpLean.StrongSperner.ToPureCircuit
