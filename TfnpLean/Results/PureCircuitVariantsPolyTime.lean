/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.PureCircuitEncoded
public import TfnpLean.Results.PureCircuitVariants
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Result: NOR replaced by OR and NOT, in polynomial time

The reduction of `TfnpLean.Results.PureCircuitVariants` [DFHM24, Corollary 2.2, second
item] on encoded inputs, with both maps polynomial-time computable: the first
polynomial-time reduction between two problems of the library.

## Main definitions

* `PureCircuit.norToPurifyNotOrPolyTime`: the polynomial-time reduction from Pure-Circuit
  with `{NOR, PURIFY}` to Pure-Circuit with `{PURIFY, NOT, OR}`.

## Main statements

* `PureCircuit.reducesTo_purifyNotOr`: the first problem reduces to the second.

## Implementation notes

The maps are those of `PureCircuit.norToPurifyNotOr`, on lists of gates: every gate of
the list is replaced by its two or three gates, in place (`Gate.replaceNorList`), and the
back-map keeps the values of the original nodes.

Polynomial time is proved on the numbers an input is written down as. There the forward
map is `rawRewrite`: it doubles `n` and replaces a gate by its type number, with the
helper node of `w` computed as `n + w`. It is built from pairs, lists, sums of unary
numbers and a test of the type number, and for those cslib-frontier has rules
(`fun_prop`). `rawInstance_replaceNor` says that it is the forward map, read on numbers.

The back-map on bits keeps the first `2 * n` of the `2 * (n + n)` bits: the original
nodes come first and every node has two bits.

## References

* [A. Deligkas, J. Fearnley, A. Hollender, T. Melissourgos, *Pure-Circuit: Tight
  Inapproximability for PPAD*, J. ACM 71(5), 2024, Corollary 2.2, p. 9][DFHM24]
-/

@[expose] public section

namespace TfnpLean.PureCircuit

open Turing.MultiTapeTM

variable {n : ℕ}

/-! ### The forward map on lists of gates -/

/-- The gates that replace one gate, as a list: `Gate.replaceNor` in a fixed order. -/
def Gate.replaceNorList : Gate n → List (Gate (n + n))
  | .nor u v w => [.or (old u) (old v) (helper w), .not (helper w) (old w)]
  | .purify u v w =>
      [.purify (old u) (old v) (old w), .not (old v) (helper v), .not (old w) (helper w)]
  | _ => []

theorem Gate.toFinset_replaceNorList (g : Gate n) :
    g.replaceNorList.toFinset = g.replaceNor := by
  cases g <;> simp [replaceNorList, replaceNor]

theorem ListInstance.toFinset_flatMap_replaceNorList (L : ListInstance norPurify n) :
    (L.gates.flatMap Gate.replaceNorList).toFinset = L.toInstance.replaceNor.gates := by
  ext g
  simp only [List.mem_toFinset, List.mem_flatMap, Instance.replaceNor, toInstance,
    Finset.mem_biUnion, ← Gate.toFinset_replaceNorList]

/-- The rewritten instance, on lists: every gate is replaced in place. It is a way of
writing down `Instance.replaceNor` of the instance the list stands for. -/
def ListInstance.replaceNor (L : ListInstance norPurify n) :
    ListInstance purifyNotOr (n + n) :=
  .ofInstance (L.gates.flatMap Gate.replaceNorList) L.toInstance.replaceNor
    L.toFinset_flatMap_replaceNorList

/-- A solution of the rewritten list is a solution of the rewritten instance. -/
theorem ListInstance.isSolution_replaceNor (L : ListInstance norPurify n)
    (x : Fin (n + n) → Value) :
    L.replaceNor.toInstance.IsSolution x ↔ L.toInstance.replaceNor.IsSolution x :=
  isSolution_ofInstance L.toFinset_flatMap_replaceNorList x

/-! ### The forward map on numbers -/

/-- `Gate.replaceNorList` on a gate as numbers, for an instance on `n` nodes: the original
node `i` keeps its number, its helper node is `n + i`. Type number `0` is NOR, `1` is
PURIFY, `3` is NOT, `4` is OR. -/
def rawReplaceNor (n : ℕ) (r : RawGate) : List RawGate :=
  if r.1 == 0 then
    [(4, r.2.1, r.2.2.1, n + r.2.2.2), (3, n + r.2.2.2, r.2.2.2, 0)]
  else if r.1 == 1 then
    [(1, r.2.1, r.2.2.1, r.2.2.2), (3, r.2.2.1, n + r.2.2.1, 0), (3, r.2.2.2, n + r.2.2.2, 0)]
  else []

theorem Gate.map_toRaw_replaceNorList (g : Gate n) :
    g.replaceNorList.map Gate.toRaw = rawReplaceNor n g.toRaw := by
  cases g <;> simp [replaceNorList, rawReplaceNor, Gate.toRaw, old, helper, Nat.add_comm]

/-- The forward map on an input as numbers. -/
def rawRewrite (q : ℕ × List RawGate) : ℕ × List RawGate :=
  (q.1 + q.1, q.2.flatMap (rawReplaceNor q.1))

/-- `rawRewrite` is the forward map, read on numbers. -/
theorem rawInstance_replaceNor (x : Σ n, ListInstance norPurify n) :
    rawInstance ⟨x.1 + x.1, x.2.replaceNor⟩ = rawRewrite (rawInstance x) := by
  simp only [rawInstance, rawRewrite, ListInstance.replaceNor, ListInstance.ofInstance,
    List.map_flatMap, List.flatMap_map, Gate.map_toRaw_replaceNorList]

theorem rawRewrite_polyTime :
    ComputableInPolyTime rawRewrite encRawInstance encRawInstance := by
  unfold rawRewrite rawReplaceNor
  fun_prop

/-! ### The back-map on bits -/

/-- The bits of the original nodes are the first `2 * n` bits. -/
theorem bitsOf_old (a : Fin (n + n) → Value) :
    bitsOf (fun i => a (old i)) = (bitsOf a).take (2 * n) := by
  have h : List.ofFn a = List.ofFn (fun i => a (old i)) ++ List.ofFn (fun i => a (helper i)) :=
    List.ofFn_add
  simp only [bitsOf, h, List.flatMap_append]
  rw [List.take_left']
  rw [length_flatMap_bits, List.length_ofFn]

/-! ### The reduction -/

/-- Pure-Circuit with `{NOR, PURIFY}` reduces to Pure-Circuit with `{PURIFY, NOT, OR}` in
polynomial time [DFHM24, Corollary 2.2, second item]. -/
def norToPurifyNotOrPolyTime : PolyTimeReduction (encoded norPurify) (encoded purifyNotOr) where
  f x := ⟨x.1 + x.1, x.2.replaceNor⟩
  g _ a := fun i => a (old i)
  correct x a h := x.2.toInstance.isSolution_of_replaceNor
    ((x.2.isSolution_replaceNor a).mp h)
  f_polyTime :=
    computableInPolyTime_of_enc_eq rawInstance rawRewrite_polyTime (fun _ => rfl)
      (fun x => congrArg encRawInstance (rawInstance_replaceNor x))
  g_polyTime := by
    refine ⟨fun p => p.2.take (2 * p.1.1), ?_, fun x a => (bitsOf_old a).symm⟩
    have h : ComputableInPolyTime
        (fun q : (ℕ × List RawGate) × List Bool => q.2.take (2 * q.1.1))
        (encPair encRawInstance encBits) encBits := by fun_prop
    exact computableInPolyTime_of_enc_eq (fun p => (rawInstance p.1, p.2)) h
      (fun _ => rfl) (fun _ => rfl)

/-- Pure-Circuit with `{NOR, PURIFY}` reduces to Pure-Circuit with `{PURIFY, NOT, OR}`. -/
theorem reducesTo_purifyNotOr : ReducesTo (encoded norPurify) (encoded purifyNotOr) :=
  ⟨norToPurifyNotOrPolyTime⟩

end TfnpLean.PureCircuit
