/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.Problems
public import TfnpLean.Reduction

/-!
# Result: Pure-Circuit with NOR and PURIFY reduces to Pure-Circuit with PURIFY, NOT and OR

The first case of [DFHM24, Corollary 2.2]: "a NOR gate can always be simulated with the
given set of gates. Clearly, NOR can be simulated by first using an OR gate and then a NOT
gate." The reduction goes from the gate set `{NOR, PURIFY}` of Definition 1 to the gate
set `{PURIFY, NOT, OR}`: an instance with NOR gates is rewritten into one without, so
hardness of the first problem carries over to the second.

## Main definitions

* `PureCircuit.purifyNotOr`: the gate set `{PURIFY, NOT, OR}`.
* `PureCircuit.Gate.replaceNor`: the gates that replace one gate.
* `PureCircuit.Instance.replaceNor`: the rewritten instance, on twice as many nodes.
* `PureCircuit.norToPurifyNotOr`: the reduction.

## Main statements

* `PureCircuit.Gate.nor_of_or_not`: if `OR(u, v → t)` and `NOT(t → w)` are satisfied, so
  is `NOR(u, v → w)`. This is the content of the simulation.
* `PureCircuit.Instance.isSolution_of_replaceNor`: a solution of the rewritten instance,
  restricted to the original nodes, solves the original instance.

## Implementation notes

An instance on the nodes `Fin n` is rewritten into one on the nodes `Fin (n + n)`. The
first `n` nodes are the original nodes (`old i`), and every original node `i` has one
helper node `n + i` (`helper i`).

* `NOR(u, v → w)` becomes `OR(u, v → helper w)` and `NOT(helper w → w)`.
* `PURIFY(u → v, w)` is kept, and the helper nodes of its outputs get the filler gates
  `NOT(v → helper v)` and `NOT(w → helper w)`.

The filler gates are not in the paper. They are there because every node has to be the
output of exactly one gate [DFHM24, Definition 1], and a helper node that no NOR gate
uses would be the output of none. A filler gate constrains its helper node only, never an
original node. Giving every node a helper, used or not, avoids numbering the NOR gates
(`docs/DESIGN.md`, D26).

The reduction carries no running time (`TfnpLean.Reduction`); by
`Reduction.nonempty_of_isTotal` its existence alone would say nothing. Its content is the
explicit pair of maps.

## References

* [A. Deligkas, J. Fearnley, A. Hollender, T. Melissourgos, *Pure-Circuit: Tight
  Inapproximability for PPAD*, J. ACM 71(5), 2024, Corollary 2.2][DFHM24]; page numbers
  from arXiv:2209.15149, p. 9.
-/

@[expose] public section

namespace TfnpLean.PureCircuit

/-- The gate set `{PURIFY, NOT, OR}` [DFHM24, Corollary 2.2, second item]. -/
def purifyNotOr : Finset GateType := {.purify, .not, .or}

/-- NOR from OR and NOT [DFHM24, proof of Corollary 2.2]: if `OR(u, v → t)` and
`NOT(t → w)` are satisfied, then `NOR(u, v → w)` is satisfied.

* `x[u] = x[v] = 0`: OR gives `x[t] = 0`, NOT gives `x[w] = 1`.
* `x[u] = 1` or `x[v] = 1`: OR gives `x[t] = 1`, NOT gives `x[w] = 0`. -/
theorem Gate.nor_of_or_not {m : ℕ} {x : Fin m → Value} {u v t w : Fin m}
    (hor : (Gate.or u v t).Satisfied x) (hnot : (Gate.not t w).Satisfied x) :
    (Gate.nor u v w).Satisfied x :=
  ⟨fun h => hnot.1 (hor.1 h), fun h => hnot.2 (hor.2 h)⟩

variable {n : ℕ}

/-- The original node `i` in the rewritten instance: node `i` of `n + n`. -/
def old (i : Fin n) : Fin (n + n) := Fin.castAdd n i

/-- The helper node of the original node `i`: node `n + i` of `n + n`. -/
def helper (i : Fin n) : Fin (n + n) := Fin.natAdd n i

/-- The original node a node of the rewritten instance belongs to: `i` for both `old i`
and `helper i`. -/
def base (j : Fin (n + n)) : Fin n := Fin.addCases id id j

@[simp] theorem base_old (i : Fin n) : base (old i) = i := Fin.addCases_left i

@[simp] theorem base_helper (i : Fin n) : base (helper i) = i := Fin.addCases_right i

@[simp] theorem old_inj {i j : Fin n} : old i = old j ↔ i = j :=
  ⟨fun h => by simpa using congrArg base h, fun h => h ▸ rfl⟩

@[simp] theorem helper_inj {i j : Fin n} : helper i = helper j ↔ i = j :=
  ⟨fun h => by simpa using congrArg base h, fun h => h ▸ rfl⟩

@[simp] theorem old_ne_helper (i j : Fin n) : old i ≠ helper j := by
  intro h
  have := congrArg Fin.val h
  simp only [old, helper, Fin.val_castAdd, Fin.val_natAdd] at this
  omega

@[simp] theorem helper_ne_old (i j : Fin n) : helper i ≠ old j := (old_ne_helper j i).symm

/-- Every node of the rewritten instance is an original node or a helper node. -/
theorem old_or_helper (j : Fin (n + n)) : (∃ i, j = old i) ∨ (∃ i, j = helper i) :=
  Fin.addCases (fun i => .inl ⟨i, rfl⟩) (fun i => .inr ⟨i, rfl⟩) j

/-- The gates that replace one gate [DFHM24, proof of Corollary 2.2]:

* `NOR(u, v → w)` becomes `OR(u, v → helper w)` and `NOT(helper w → w)`;
* `PURIFY(u → v, w)` is kept, with the filler gates `NOT(v → helper v)` and
  `NOT(w → helper w)` for the helper nodes of its outputs;
* a gate of another type is dropped (an instance with gate set `{NOR, PURIFY}` has none). -/
def Gate.replaceNor : Gate n → Finset (Gate (n + n))
  | .nor u v w => {.or (old u) (old v) (helper w), .not (helper w) (old w)}
  | .purify u v w =>
      {.purify (old u) (old v) (old w), .not (old v) (helper v), .not (old w) (helper w)}
  | _ => ∅

theorem Gate.type_mem_of_mem_replaceNor {g : Gate n} {g' : Gate (n + n)}
    (h : g' ∈ g.replaceNor) : g'.type ∈ purifyNotOr := by
  cases g <;> simp only [replaceNor, Finset.mem_insert, Finset.mem_singleton,
    Finset.notMem_empty] at h
  all_goals rcases h with rfl | rfl | rfl <;> simp [Gate.type, purifyNotOr]

theorem Gate.distinct_of_mem_replaceNor {g : Gate n} (hd : g.Distinct) {g' : Gate (n + n)}
    (h : g' ∈ g.replaceNor) : g'.Distinct := by
  cases g <;> simp only [replaceNor, Finset.mem_insert, Finset.mem_singleton,
    Finset.notMem_empty] at h
  all_goals rcases h with rfl | rfl | rfl <;> simp_all [Gate.Distinct]

/-- An output of a replacement gate belongs to an output of the gate it replaces. -/
theorem Gate.base_mem_outputs_of_mem_replaceNor {g : Gate n} {g' : Gate (n + n)}
    (h : g' ∈ g.replaceNor) {j : Fin (n + n)} (hj : j ∈ g'.outputs) : base j ∈ g.outputs := by
  cases g <;> simp only [replaceNor, Finset.mem_insert, Finset.mem_singleton,
    Finset.notMem_empty] at h
  all_goals rcases h with rfl | rfl | rfl <;>
    simp only [Gate.outputs, Finset.mem_insert, Finset.mem_singleton] at hj ⊢ <;>
    rcases hj with rfl | rfl <;> simp

/-- Two replacement gates of the same gate that share an output are the same gate. -/
theorem Gate.eq_of_mem_replaceNor {g : Gate n} {g₁ g₂ : Gate (n + n)}
    (h₁ : g₁ ∈ g.replaceNor) (h₂ : g₂ ∈ g.replaceNor) {j : Fin (n + n)}
    (hj₁ : j ∈ g₁.outputs) (hj₂ : j ∈ g₂.outputs) : g₁ = g₂ := by
  cases g <;> simp only [replaceNor, Finset.mem_insert, Finset.mem_singleton,
    Finset.notMem_empty] at h₁ h₂
  all_goals rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
    simp_all [Gate.outputs]

/-- Every node that belongs to an output of a NOR or PURIFY gate is the output of one of
its replacement gates. -/
theorem Gate.exists_mem_replaceNor {g : Gate n} (ht : g.type ∈ norPurify) {j : Fin (n + n)}
    (hj : base j ∈ g.outputs) : ∃ g' ∈ g.replaceNor, j ∈ g'.outputs := by
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := old_or_helper j <;>
    cases g <;> simp_all [Gate.type, norPurify, Gate.outputs, replaceNor]

/-- The rewritten instance [DFHM24, proof of Corollary 2.2]: every gate is replaced by
`Gate.replaceNor`. It has gate set `{PURIFY, NOT, OR}` and twice as many nodes. -/
def Instance.replaceNor (I : Instance norPurify n) : Instance purifyNotOr (n + n) where
  gates := I.gates.biUnion Gate.replaceNor
  allowed g' hg' := by
    obtain ⟨g, -, hg'⟩ := Finset.mem_biUnion.mp hg'
    exact Gate.type_mem_of_mem_replaceNor hg'
  distinct g' hg' := by
    obtain ⟨g, hg, hg'⟩ := Finset.mem_biUnion.mp hg'
    exact Gate.distinct_of_mem_replaceNor (I.distinct g hg) hg'
  output_unique j := by
    obtain ⟨g, ⟨hg, hi⟩, huniq⟩ := I.output_unique (base j)
    obtain ⟨g', hg', hj⟩ := Gate.exists_mem_replaceNor (I.allowed g hg) hi
    refine ⟨g', ⟨Finset.mem_biUnion.mpr ⟨g, hg, hg'⟩, hj⟩, ?_⟩
    rintro g'' ⟨hg'', hj''⟩
    obtain ⟨g₂, hg₂, hg''⟩ := Finset.mem_biUnion.mp hg''
    obtain rfl := huniq g₂ ⟨hg₂, Gate.base_mem_outputs_of_mem_replaceNor hg'' hj''⟩
    exact Gate.eq_of_mem_replaceNor hg'' hg' hj'' hj

/-- A solution of the rewritten instance, restricted to the original nodes, solves the
original instance. A PURIFY gate is kept as it is; a NOR gate is satisfied because its OR
and NOT gates are (`Gate.nor_of_or_not`). -/
theorem Instance.isSolution_of_replaceNor (I : Instance norPurify n)
    {x : Fin (n + n) → Value} (hx : I.replaceNor.IsSolution x) :
    I.IsSolution (fun i => x (old i)) := by
  intro g hg
  have hmem : ∀ g' ∈ g.replaceNor, g'.Satisfied x := fun g' hg' =>
    hx g' (Finset.mem_biUnion.mpr ⟨g, hg, hg'⟩)
  have ht := I.allowed g hg
  cases g with
  | purify u v w => exact hmem (.purify (old u) (old v) (old w)) (by simp [Gate.replaceNor])
  | nor u v w =>
    have h : (Gate.nor (old u) (old v) (old w)).Satisfied x :=
      Gate.nor_of_or_not (hmem (.or (old u) (old v) (helper w)) (by simp [Gate.replaceNor]))
        (hmem (.not (helper w) (old w)) (by simp [Gate.replaceNor]))
    exact h
  | _ => simp [Gate.type, norPurify] at ht

/-- Pure-Circuit with gate set `{NOR, PURIFY}` reduces to Pure-Circuit with gate set
`{PURIFY, NOT, OR}` [DFHM24, Corollary 2.2]. Forward: replace every NOR gate by an OR gate
and a NOT gate. Back: restrict the assignment to the original nodes. -/
def norToPurifyNotOr : Reduction (problem norPurify) (problem purifyNotOr) where
  f x := ⟨x.1 + x.1, x.2.replaceNor⟩
  g _ a := fun i => a (old i)
  correct x _ h := x.2.isSolution_of_replaceNor h

end TfnpLean.PureCircuit
