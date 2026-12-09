/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.PureCircuitEncoded
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Result: Pure-Circuit with PURIFY, COPY, NOT, OR and AND reduces to NOR and PURIFY

In [DFHM24, Section 3.2, p. 11], the reduction from StrongSperner to Pure-Circuit uses the
five gate types `PURIFY`, `COPY`, `NOT`, `OR` and `AND`, noting that "all these gates can
easily be simulated using the two gates `PURIFY` and `NOR`, by the arguments in the proof
of Corollary 2.2." This module formalizes that polynomial-time simulation.

## Main definitions

* `PureCircuit.richGates`: the gate set `{PURIFY, COPY, NOT, OR, AND}`.
* `PureCircuit.Gate.replaceRichList`: the list of `NOR` and `PURIFY` gates replacing one
  gate of `richGates`, allocating six helper nodes per original node.
* `PureCircuit.ListInstance.replaceRich`: the rewritten `ListInstance norPurify (7 * n)`.
* `PureCircuit.richToNorPurifyPolyTime`: the polynomial-time reduction from
  `PureCircuit.encoded richGates` to `PureCircuit.encoded norPurify`.

## Main statements

* `PureCircuit.richToNorPurify_reducesTo`: `PureCircuit.encoded richGates` reduces in
  polynomial time to `PureCircuit.encoded norPurify`.

## Implementation notes

An instance on `n` nodes is expanded to `7 * n` nodes: for each original node `i : Fin n`,
slot `0` (`slot 0 i`, value `i`) is the original node itself and slots `1` through `6`
(`slot k i`, value `k * n + i`) are six dedicated helper nodes.

* `PURIFY(u → v, w)` is kept, with three filler `PURIFY` gates for the six helpers of `v`
  and three for the six helpers of `w`.
* `COPY(u → v)` is simulated by `PURIFY(u → v, h1)` (a stronger constraint on `⊥` that
  still implies `COPY`), plus filler gates for the remaining five helpers of `v`.
* `NOT(u → v)` is simulated by `PURIFY(u → h1, h2)` followed by `NOR(h1, h2 → v)`, plus
  filler gates for `h3..h6`.
* `OR(u, v → w)` is simulated by `NOR(u, v → h1)` followed by `NOT(h1 → w)` via `h2, h3`,
  plus filler gates for `h4..h6`.
* `AND(u, v → w)` is simulated by `NOT(u → h3)` via `h1, h2`, `NOT(v → h6)` via `h4, h5`,
  and `NOR(h3, h6 → w)`, using all six helpers of `w`.

Because slot `0` occupies the first `n` indices, restricting an assignment back to the
original nodes takes the first `2 * n` bits of the encoded assignment, as in
`PureCircuitVariantsPolyTime.lean`.

## References

* [A. Deligkas, J. Fearnley, A. Hollender, T. Melissourgos, *Pure-Circuit: Tight
  Inapproximability for PPAD*, J. ACM 71(5), 2024, Corollary 2.2 and Section 3.2, pp. 9
  and 11][DFHM24]
-/

@[expose] public section

namespace TfnpLean.PureCircuit

open Turing.MultiTapeTM

/-- The five gate types used in the StrongSperner reduction [DFHM24, Section 3.2, p. 11]. -/
def richGates : Finset GateType := {.purify, .copy, .not, .or, .and}

namespace RichToNor

/-! ### Gate-level simulation lemmas -/

theorem copy_of_purify {m : ℕ} {x : Fin m → Value} {u v h : Fin m}
    (hp : (Gate.purify u v h).Satisfied x) : (Gate.copy u v).Satisfied x :=
  ⟨fun hu => (hp.2 (.inl hu)).1.trans hu, fun hu => (hp.2 (.inr hu)).1.trans hu⟩

theorem not_of_purify_nor {m : ℕ} {x : Fin m → Value} {u a b v : Fin m}
    (hp : (Gate.purify u a b).Satisfied x) (hn : (Gate.nor a b v).Satisfied x) :
    (Gate.not u v).Satisfied x :=
  ⟨fun hu => by
      obtain ⟨ha, hb⟩ := hp.2 (.inl hu)
      exact hn.1 ⟨ha.trans hu, hb.trans hu⟩,
   fun hu => by
      obtain ⟨ha, _⟩ := hp.2 (.inr hu)
      exact hn.2 (.inl (ha.trans hu))⟩

theorem or_of_nor_not {m : ℕ} {x : Fin m → Value} {u v t a b w : Fin m}
    (hn1 : (Gate.nor u v t).Satisfied x) (hp : (Gate.purify t a b).Satisfied x)
    (hn2 : (Gate.nor a b w).Satisfied x) : (Gate.or u v w).Satisfied x := by
  have hnot := not_of_purify_nor hp hn2
  exact ⟨fun h => hnot.2 (hn1.1 h), fun h => hnot.1 (hn1.2 h)⟩

theorem and_of_nots_nor {m : ℕ} {x : Fin m → Value} {u v a1 a2 nu b1 b2 nv w : Fin m}
    (hpu : (Gate.purify u a1 a2).Satisfied x) (hnu : (Gate.nor a1 a2 nu).Satisfied x)
    (hpv : (Gate.purify v b1 b2).Satisfied x) (hnv : (Gate.nor b1 b2 nv).Satisfied x)
    (hn : (Gate.nor nu nv w).Satisfied x) : (Gate.and u v w).Satisfied x := by
  have hnotu := not_of_purify_nor hpu hnu
  have hnotv := not_of_purify_nor hpv hnv
  refine ⟨fun ⟨hu, hv⟩ => hn.1 ⟨hnotu.2 hu, hnotv.2 hv⟩, fun h => ?_⟩
  rcases h with hu | hv
  · exact hn.2 (.inl (hnotu.1 hu))
  · exact hn.2 (.inr (hnotv.1 hv))

/-! ### Slot layout on `7 * n` nodes -/

variable {n : ℕ}

/-- Slot `k` (`0` for the original node, `1..6` for its six helpers) of original node `i`. -/
def slot (k : Fin 7) (i : Fin n) : Fin (7 * n) :=
  ⟨k.val * n + i.val, by
    have hk : k.val ≤ 6 := by omega
    have hi := i.isLt
    nlinarith⟩

/-- The original node `i` inside `Fin (7 * n)` (slot `0`). -/
abbrev orig (i : Fin n) : Fin (7 * n) := slot 0 i

/-- The original node that a node `j : Fin (7 * n)` belongs to. -/
def base (j : Fin (7 * n)) : Fin n :=
  ⟨j.val % n, Nat.mod_lt _ (by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Fin.elim0 j
    · exact hn)⟩

/-- The slot index `0..6` of a node `j : Fin (7 * n)`. -/
def slotOf (j : Fin (7 * n)) : Fin 7 :=
  ⟨j.val / n, by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Fin.elim0 j
    · exact Nat.div_lt_of_lt_mul (by have := j.isLt; nlinarith)⟩

@[simp] theorem slot_val (k : Fin 7) (i : Fin n) : (slot k i).val = k.val * n + i.val := rfl

@[simp] theorem orig_val (i : Fin n) : (orig i).val = i.val := by simp [orig]

@[simp] theorem base_slot (k : Fin 7) (i : Fin n) : base (slot k i) = i := by
  apply Fin.ext
  simp only [base, slot_val]
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]

@[simp] theorem slotOf_slot (k : Fin 7) (i : Fin n) : slotOf (slot k i) = k := by
  apply Fin.ext
  simp only [slotOf, slot_val]
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
  rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt i.isLt, Nat.add_zero]

theorem slot_slotOf_base (j : Fin (7 * n)) : slot (slotOf j) (base j) = j := by
  apply Fin.ext
  simp only [slot_val, slotOf, base]
  rw [Nat.mul_comm, Nat.div_add_mod]

@[simp] theorem slot_eq_iff {k₁ k₂ : Fin 7} {i₁ i₂ : Fin n} :
    slot k₁ i₁ = slot k₂ i₂ ↔ k₁ = k₂ ∧ i₁ = i₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg slotOf h, by simpa using congrArg base h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-! ### Replacing each gate of `richGates` -/

/-- The list of `NOR` and `PURIFY` gates replacing one gate of `richGates`. -/
def replaceGateList : Gate n → List (Gate (7 * n))
  | .purify u v w =>
      [ .purify (slot 0 u) (slot 0 v) (slot 0 w),
        .purify (slot 0 v) (slot 1 v) (slot 2 v),
        .purify (slot 0 v) (slot 3 v) (slot 4 v),
        .purify (slot 0 v) (slot 5 v) (slot 6 v),
        .purify (slot 0 w) (slot 1 w) (slot 2 w),
        .purify (slot 0 w) (slot 3 w) (slot 4 w),
        .purify (slot 0 w) (slot 5 w) (slot 6 w) ]
  | .copy u v =>
      [ .purify (slot 0 u) (slot 0 v) (slot 1 v),
        .nor (slot 0 v) (slot 1 v) (slot 2 v),
        .purify (slot 0 v) (slot 3 v) (slot 4 v),
        .purify (slot 0 v) (slot 5 v) (slot 6 v) ]
  | .not u v =>
      [ .purify (slot 0 u) (slot 1 v) (slot 2 v),
        .nor (slot 1 v) (slot 2 v) (slot 0 v),
        .purify (slot 0 v) (slot 3 v) (slot 4 v),
        .purify (slot 0 v) (slot 5 v) (slot 6 v) ]
  | .or u v w =>
      [ .nor (slot 0 u) (slot 0 v) (slot 1 w),
        .purify (slot 1 w) (slot 2 w) (slot 3 w),
        .nor (slot 2 w) (slot 3 w) (slot 0 w),
        .nor (slot 0 w) (slot 1 w) (slot 4 w),
        .purify (slot 0 w) (slot 5 w) (slot 6 w) ]
  | .and u v w =>
      [ .purify (slot 0 u) (slot 1 w) (slot 2 w),
        .nor (slot 1 w) (slot 2 w) (slot 3 w),
        .purify (slot 0 v) (slot 4 w) (slot 5 w),
        .nor (slot 4 w) (slot 5 w) (slot 6 w),
        .nor (slot 3 w) (slot 6 w) (slot 0 w) ]
  | _ => []

theorem type_mem_of_mem_replaceGateList {g : Gate n} {g' : Gate (7 * n)}
    (h : g' ∈ replaceGateList g) : g'.type ∈ norPurify := by
  cases g <;> simp only [replaceGateList, List.mem_cons, List.not_mem_nil, or_false] at h
  all_goals rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Gate.type, norPurify]

theorem distinct_of_mem_replaceGateList {g : Gate n} (hd : g.Distinct) {g' : Gate (7 * n)}
    (h : g' ∈ replaceGateList g) : g'.Distinct := by
  cases g <;> simp only [replaceGateList, List.mem_cons, List.not_mem_nil, or_false] at h
  all_goals rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [Gate.Distinct]

theorem base_mem_outputs_of_mem_replaceGateList {g : Gate n} {g' : Gate (7 * n)}
    (h : g' ∈ replaceGateList g) {j : Fin (7 * n)} (hj : j ∈ g'.outputs) :
    base j ∈ g.outputs := by
  cases g <;> simp only [replaceGateList, List.mem_cons, List.not_mem_nil, or_false] at h
  all_goals rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Gate.outputs, Finset.mem_insert, Finset.mem_singleton] at hj ⊢ <;>
    rcases hj with rfl | rfl <;> simp

theorem eq_of_mem_replaceGateList {g : Gate n} {g₁ g₂ : Gate (7 * n)}
    (h₁ : g₁ ∈ replaceGateList g) (h₂ : g₂ ∈ replaceGateList g) {j : Fin (7 * n)}
    (hj₁ : j ∈ g₁.outputs) (hj₂ : j ∈ g₂.outputs) : g₁ = g₂ := by
  have hslot : j = slot (slotOf j) (base j) := (slot_slotOf_base j).symm
  rw [hslot] at hj₁ hj₂
  generalize slotOf j = k at hj₁ hj₂
  generalize base j = b at hj₁ hj₂
  cases g <;> simp only [replaceGateList, List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
  all_goals
    rcases h₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Gate.outputs, Finset.mem_insert, Finset.mem_singleton, slot_eq_iff] at hj₁ hj₂ <;>
    try rfl
  all_goals
    fin_cases k <;> simp_all

theorem exists_mem_replaceGateList {g : Gate n} (ht : g.type ∈ richGates) {j : Fin (7 * n)}
    (hj : base j ∈ g.outputs) : ∃ g' ∈ replaceGateList g, j ∈ g'.outputs := by
  have hslot : j = slot (slotOf j) (base j) := (slot_slotOf_base j).symm
  rw [hslot]
  generalize slotOf j = k
  cases g with
  | purify u v w =>
    simp only [Gate.outputs, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with h | h <;> rw [h] <;>
      fin_cases k <;> simp [replaceGateList, Gate.outputs]
  | copy u v =>
    simp only [Gate.outputs, Finset.mem_singleton] at hj
    rw [hj]; fin_cases k <;> simp [replaceGateList, Gate.outputs]
  | not u v =>
    simp only [Gate.outputs, Finset.mem_singleton] at hj
    rw [hj]; fin_cases k <;> simp [replaceGateList, Gate.outputs]
  | or u v w =>
    simp only [Gate.outputs, Finset.mem_singleton] at hj
    rw [hj]; fin_cases k <;> simp [replaceGateList, Gate.outputs]
  | and u v w =>
    simp only [Gate.outputs, Finset.mem_singleton] at hj
    rw [hj]; fin_cases k <;> simp [replaceGateList, Gate.outputs]
  | nor _ _ _ | nand _ _ _ =>
    simp [Gate.type, richGates] at ht

/-- The rewritten `ListInstance norPurify (7 * n)` for any `ListInstance richGates n`. -/
def replaceListInstance (L : ListInstance richGates n) : ListInstance norPurify (7 * n) where
  gates := L.gates.flatMap replaceGateList
  allowed g' hg' := by
    obtain ⟨g, -, hg'⟩ := List.mem_flatMap.mp hg'
    exact type_mem_of_mem_replaceGateList hg'
  distinct g' hg' := by
    obtain ⟨g, hg, hg'⟩ := List.mem_flatMap.mp hg'
    exact distinct_of_mem_replaceGateList (L.distinct g hg) hg'
  output_unique j := by
    obtain ⟨g, ⟨hg, hi⟩, huniq⟩ := L.output_unique (base j)
    have hgL : g ∈ L.gates := List.mem_toFinset.mp hg
    obtain ⟨g', hg', hj⟩ := exists_mem_replaceGateList (L.allowed g hgL) hi
    refine ⟨g', ⟨List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨g, hgL, hg'⟩), hj⟩, ?_⟩
    rintro g'' ⟨hg'', hj''⟩
    obtain ⟨g₂, hg₂L, hg''⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hg'')
    obtain rfl := huniq g₂ ⟨List.mem_toFinset.mpr hg₂L,
      base_mem_outputs_of_mem_replaceGateList hg'' hj''⟩
    exact eq_of_mem_replaceGateList hg'' hg' hj'' hj

/-- Any solution of `replaceListInstance L`, restricted to slot `0`, solves `L`. -/
theorem isSolution_of_replaceListInstance (L : ListInstance richGates n)
    {x : Fin (7 * n) → Value} (hx : (replaceListInstance L).toInstance.IsSolution x) :
    L.toInstance.IsSolution (fun i => x (orig i)) := by
  intro g hg
  have hgL : g ∈ L.gates := List.mem_toFinset.mp hg
  have hmem : ∀ g' ∈ replaceGateList g, g'.Satisfied x := fun g' hg' =>
    hx g' (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨g, hgL, hg'⟩))
  have ht := L.allowed g hgL
  cases g with
  | purify u v w =>
    exact hmem (.purify (slot 0 u) (slot 0 v) (slot 0 w)) (by simp [replaceGateList])
  | copy u v =>
    have h : (Gate.copy (slot 0 u) (slot 0 v)).Satisfied x :=
      copy_of_purify (hmem (.purify (slot 0 u) (slot 0 v) (slot 1 v)) (by simp [replaceGateList]))
    exact h
  | not u v =>
    have h : (Gate.not (slot 0 u) (slot 0 v)).Satisfied x :=
      not_of_purify_nor
        (hmem (.purify (slot 0 u) (slot 1 v) (slot 2 v)) (by simp [replaceGateList]))
        (hmem (.nor (slot 1 v) (slot 2 v) (slot 0 v)) (by simp [replaceGateList]))
    exact h
  | or u v w =>
    have h : (Gate.or (slot 0 u) (slot 0 v) (slot 0 w)).Satisfied x :=
      or_of_nor_not
        (hmem (.nor (slot 0 u) (slot 0 v) (slot 1 w)) (by simp [replaceGateList]))
        (hmem (.purify (slot 1 w) (slot 2 w) (slot 3 w)) (by simp [replaceGateList]))
        (hmem (.nor (slot 2 w) (slot 3 w) (slot 0 w)) (by simp [replaceGateList]))
    exact h
  | and u v w =>
    have h : (Gate.and (slot 0 u) (slot 0 v) (slot 0 w)).Satisfied x :=
      and_of_nots_nor
        (hmem (.purify (slot 0 u) (slot 1 w) (slot 2 w)) (by simp [replaceGateList]))
        (hmem (.nor (slot 1 w) (slot 2 w) (slot 3 w)) (by simp [replaceGateList]))
        (hmem (.purify (slot 0 v) (slot 4 w) (slot 5 w)) (by simp [replaceGateList]))
        (hmem (.nor (slot 4 w) (slot 5 w) (slot 6 w)) (by simp [replaceGateList]))
        (hmem (.nor (slot 3 w) (slot 6 w) (slot 0 w)) (by simp [replaceGateList]))
    exact h
  | nor _ _ _ | nand _ _ _ =>
    simp [Gate.type, richGates] at ht

/-! ### Forward map on raw numbers and polynomial time -/

/-- Filler raw gates covering slots `1..6` of node `v` on an instance of `n` nodes. -/
def rawFillersSix (n v : ℕ) : List RawGate :=
  [ (1, v, n + v, 2 * n + v),
    (1, v, 3 * n + v, 4 * n + v),
    (1, v, 5 * n + v, 6 * n + v) ]

/-- `replaceGateList` on raw gate tuples `(tag, u, v, w)`. -/
def rawReplaceRich (n : ℕ) (r : RawGate) : List RawGate :=
  let u := r.2.1
  let v := r.2.2.1
  let w := r.2.2.2
  if r.1 == 1 then
    (1, u, v, w) :: (rawFillersSix n v ++ rawFillersSix n w)
  else if r.1 == 2 then
    [ (1, u, v, n + v),
      (0, v, n + v, 2 * n + v),
      (1, v, 3 * n + v, 4 * n + v),
      (1, v, 5 * n + v, 6 * n + v) ]
  else if r.1 == 3 then
    [ (1, u, n + v, 2 * n + v),
      (0, n + v, 2 * n + v, v),
      (1, v, 3 * n + v, 4 * n + v),
      (1, v, 5 * n + v, 6 * n + v) ]
  else if r.1 == 4 then
    [ (0, u, v, n + w),
      (1, n + w, 2 * n + w, 3 * n + w),
      (0, 2 * n + w, 3 * n + w, w),
      (0, w, n + w, 4 * n + w),
      (1, w, 5 * n + w, 6 * n + w) ]
  else if r.1 == 5 then
    [ (1, u, n + w, 2 * n + w),
      (0, n + w, 2 * n + w, 3 * n + w),
      (1, v, 4 * n + w, 5 * n + w),
      (0, 4 * n + w, 5 * n + w, 6 * n + w),
      (0, 3 * n + w, 6 * n + w, w) ]
  else []

theorem map_toRaw_replaceGateList (g : Gate n) :
    (replaceGateList g).map Gate.toRaw = rawReplaceRich n g.toRaw := by
  cases g <;> simp [replaceGateList, rawReplaceRich, rawFillersSix, Gate.toRaw,
    slot_val]

/-- The forward map on raw encoded instances. -/
def rawRewriteRich (q : ℕ × List RawGate) : ℕ × List RawGate :=
  (7 * q.1, q.2.flatMap (rawReplaceRich q.1))

theorem rawInstance_replaceRich (x : Σ n, ListInstance richGates n) :
    rawInstance ⟨7 * x.1, replaceListInstance x.2⟩ = rawRewriteRich (rawInstance x) := by
  simp only [rawInstance, rawRewriteRich, replaceListInstance, List.map_flatMap, List.flatMap_map,
    map_toRaw_replaceGateList]

theorem rawRewriteRich_polyTime :
    ComputableInPolyTime rawRewriteRich encRawInstance encRawInstance := by
  unfold rawRewriteRich rawReplaceRich rawFillersSix
  fun_prop

/-! ### Back-map on bits -/

theorem bitsOf_orig (a : Fin (7 * n) → Value) :
    bitsOf (fun i => a (orig i)) = (bitsOf a).take (2 * n) := by
  have hlen : (List.ofFn a).length = 7 * n := List.length_ofFn
  have htake : (List.ofFn a).take n = List.ofFn (fun i : Fin n => a (orig i)) := by
    refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
    · simp [hlen]; omega
    · have hi : i < n := by simpa using hi2
      simp only [List.getElem_take, List.getElem_ofFn, orig]
      congr 1
      apply Fin.ext
      simp
  have hsplit : List.ofFn a = List.ofFn (fun i : Fin n => a (orig i)) ++ (List.ofFn a).drop n := by
    rw [← htake, List.take_append_drop]
  simp only [bitsOf]
  conv_rhs => rw [hsplit, List.flatMap_append]
  rw [List.take_left']
  rw [length_flatMap_bits, List.length_ofFn]

end RichToNor

/-! ### The polynomial-time reduction -/

/-- Pure-Circuit over `{PURIFY, COPY, NOT, OR, AND}` reduces in polynomial time to
Pure-Circuit over `{NOR, PURIFY}` [DFHM24, Corollary 2.2 and Section 3.2]. -/
def richToNorPurifyPolyTime : PolyTimeReduction (encoded richGates) (encoded norPurify) where
  f x := ⟨7 * x.1, RichToNor.replaceListInstance x.2⟩
  g _ a := fun i => a (RichToNor.orig i)
  correct x _ h := RichToNor.isSolution_of_replaceListInstance x.2 h
  f_polyTime :=
    computableInPolyTime_of_enc_eq rawInstance RichToNor.rawRewriteRich_polyTime (fun _ => rfl)
      (fun x => congrArg encRawInstance (RichToNor.rawInstance_replaceRich x))
  g_polyTime := by
    refine ⟨fun p => p.2.take (2 * p.1.1), ?_, fun x a => (RichToNor.bitsOf_orig a).symm⟩
    have h : ComputableInPolyTime
        (fun q : (ℕ × List RawGate) × List Bool => q.2.take (2 * q.1.1))
        (encPair encRawInstance encBits) encBits := by fun_prop
    exact computableInPolyTime_of_enc_eq (fun p => (rawInstance p.1, p.2)) h
      (fun _ => rfl) (fun _ => rfl)

/-- Pure-Circuit over `{PURIFY, COPY, NOT, OR, AND}` reduces in polynomial time to
Pure-Circuit over `{NOR, PURIFY}`. -/
theorem richToNorPurify_reducesTo : ReducesTo (encoded richGates) (encoded norPurify) :=
  ⟨richToNorPurifyPolyTime⟩

end TfnpLean.PureCircuit
