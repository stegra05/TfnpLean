/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.PolyTime
public import TfnpLean.Problems
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Pure-Circuit as an encoded problem

Pure-Circuit with its inputs and candidates written down as bit strings, the shape in
which polynomial-time reductions are stated (`docs/DESIGN.md`, D27, D28).

A string has an order and a set of gates has none. So the input that is written down is a
number of nodes `n` and a *list* of gates, valid if the set of its gates is an instance of
`TfnpLean.PureCircuit.Instance`. The same circuit with its gates in another order is
another input with the same solutions (D28).

## Main definitions

* `PureCircuit.ListInstance S n`: a list of gates whose set is an instance with gate set
  `S` on `n` nodes.
* `PureCircuit.listProblem S`: Pure-Circuit on these inputs, as a search problem.
* `PureCircuit.encoded S`: the same with its encoding.

## Main statements

* `PureCircuit.listToSet`, `PureCircuit.setToList`: the problem on lists and the problem
  on sets (`PureCircuit.problem`) reduce to each other with the identity as back-map.

## Implementation notes

How an input is written down. A gate becomes four numbers, the number of its type (NOR 0,
PURIFY 1, COPY 2, NOT 3, OR 4, AND 5, NAND 6) and its nodes `u`, `v`, `w`, with `0` in
the last place for COPY and NOT. Numbers are in unary. The input is the pair of `n` and
the list of gates, in the pair and list encodings of cslib-frontier. Every node is the
output of a gate, so an input on `n` nodes has at least `n / 2` gates, and its length and
`n` are polynomially related: unary costs nothing here.

How a candidate is written down. Two bits per node, in the order of the nodes: `00` for
`0`, `01` for `1`, `10` for `⊥`. An assignment on `n` nodes is a string of `2 * n` bits.

## References

* [A. Deligkas, J. Fearnley, A. Hollender, T. Melissourgos, *Pure-Circuit: Tight
  Inapproximability for PPAD*, J. ACM 71(5), 2024, Definition 1 and Section 2.1][DFHM24]
-/

@[expose] public section

namespace TfnpLean.PureCircuit

open Turing.MultiTapeTM

variable {n : ℕ} {S : Finset GateType}

/-! ### Inputs as lists of gates -/

/-- An instance of Pure-Circuit written as a list of gates: the conditions of
`PureCircuit.Instance` on the set of the gates of the list. A gate may occur twice. -/
structure ListInstance (S : Finset GateType) (n : ℕ) where
  /-- The gates, in the order in which they are written down. -/
  gates : List (Gate n)
  /-- Every gate has a type in `S`. -/
  allowed : ∀ g ∈ gates, g.type ∈ S
  /-- In every gate the nodes are distinct. -/
  distinct : ∀ g ∈ gates, g.Distinct
  /-- Every node is the output of exactly one gate of the set of gates. -/
  output_unique : OutputUnique gates.toFinset

namespace ListInstance

/-- The instance a list of gates stands for: the set of its gates. -/
def toInstance (L : ListInstance S n) : Instance S n where
  gates := L.gates.toFinset
  allowed g hg := L.allowed g (List.mem_toFinset.mp hg)
  distinct g hg := L.distinct g (List.mem_toFinset.mp hg)
  output_unique := L.output_unique

/-- A list with the gates of the instance `I` is a way of writing `I` down. -/
def ofInstance (l : List (Gate n)) (I : Instance S n) (h : l.toFinset = I.gates) :
    ListInstance S n where
  gates := l
  allowed g hg := I.allowed g (h ▸ List.mem_toFinset.mpr hg)
  distinct g hg := I.distinct g (h ▸ List.mem_toFinset.mpr hg)
  output_unique := h ▸ I.output_unique

theorem isSolution_ofInstance {l : List (Gate n)} {I : Instance S n} (h : l.toFinset = I.gates)
    (x : Fin n → Value) : (ofInstance l I h).toInstance.IsSolution x ↔ I.IsSolution x := by
  unfold Instance.IsSolution
  rw [show (ofInstance l I h).toInstance.gates = I.gates from h]

end ListInstance

/-- Pure-Circuit with gate set `S` on inputs written as lists of gates [DFHM24, Definition 1
and Corollary 2.2]: an input is a number of nodes `n` with a list of gates on `n` nodes, a
candidate is an assignment of a value to each node, and it is a solution if it is one for
the set of the gates. -/
def listProblem (S : Finset GateType) : SearchProblem where
  Instance := Σ n, ListInstance S n
  Solution x := Fin x.1 → Value
  IsSolution x a := x.2.toInstance.IsSolution a

/-- From lists to sets: forget the order. -/
def listToSet (S : Finset GateType) : Reduction (listProblem S) (problem S) where
  f x := ⟨x.1, x.2.toInstance⟩
  g _ a := a
  correct _ _ h := h

/-- From sets to lists: write the gates down in some order. -/
noncomputable def setToList (S : Finset GateType) : Reduction (problem S) (listProblem S) where
  f x := ⟨x.1, .ofInstance x.2.gates.toList x.2 (Finset.toList_toFinset _)⟩
  g _ a := a
  correct x a h := (ListInstance.isSolution_ofInstance (Finset.toList_toFinset x.2.gates) a).mp h

/-! ### Inputs as numbers -/

/-- A gate as four numbers: the number of its type and its nodes `u`, `v`, `w`. -/
abbrev RawGate := ℕ × ℕ × ℕ × ℕ

/-- The number a gate type is written down as. -/
def GateType.code : GateType → ℕ
  | .nor => 0
  | .purify => 1
  | .copy => 2
  | .not => 3
  | .or => 4
  | .and => 5
  | .nand => 6

/-- A gate as four numbers. COPY and NOT have two nodes and get `0` in the last place. -/
def Gate.toRaw : Gate n → RawGate
  | .nor u v w => (0, u.val, v.val, w.val)
  | .purify u v w => (1, u.val, v.val, w.val)
  | .copy u v => (2, u.val, v.val, 0)
  | .not u v => (3, u.val, v.val, 0)
  | .or u v w => (4, u.val, v.val, w.val)
  | .and u v w => (5, u.val, v.val, w.val)
  | .nand u v w => (6, u.val, v.val, w.val)

theorem Gate.toRaw_fst (g : Gate n) : g.toRaw.1 = g.type.code := by cases g <;> rfl

theorem Gate.toRaw_injective : Function.Injective (Gate.toRaw (n := n)) := by
  intro g g' h
  cases g <;> cases g' <;> simp_all [Gate.toRaw, Fin.ext_iff]

/-- An input as numbers: the number of nodes and the list of its gates as numbers. -/
def rawInstance (x : Σ n, ListInstance S n) : ℕ × List RawGate :=
  (x.1, x.2.gates.map Gate.toRaw)

theorem rawInstance_injective : Function.Injective (rawInstance (S := S)) := by
  rintro ⟨n, l, h₁, h₂, h₃⟩ ⟨n', l', h₁', h₂', h₃'⟩ h
  simp only [rawInstance, Prod.mk.injEq] at h
  obtain ⟨rfl, hl⟩ := h
  obtain rfl := List.map_injective_iff.mpr Gate.toRaw_injective hl
  rfl

/-- The encoding of a gate as numbers: four numbers in unary. -/
abbrev encRawGate : RawGate ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary encUnary))

/-- The encoding of an input as numbers: `n` in unary and the list of gates. -/
abbrev encRawInstance : ℕ × List RawGate ↪ List Bool := encPair encUnary (encList encRawGate)

/-! ### Candidates as bits -/

/-- The two bits a value is written down as: `00` for `0`, `01` for `1`, `10` for `⊥`. -/
def Value.bits : Value → List Bool
  | .zero => [false, false]
  | .one => [false, true]
  | .bot => [true, false]

/-- An assignment as bits: the two bits of each node, in the order of the nodes. -/
def bitsOf (a : Fin n → Value) : List Bool := (List.ofFn a).flatMap Value.bits

theorem flatMap_bits_injective :
    Function.Injective (fun l : List Value => l.flatMap Value.bits) := by
  intro l
  induction l with
  | nil =>
    intro l' h
    cases l' with
    | nil => rfl
    | cons b t => cases b <;> simp [Value.bits] at h
  | cons a t ih =>
    intro l' h
    cases l' with
    | nil => cases a <;> simp [Value.bits] at h
    | cons b t' =>
      have key : a = b ∧ t.flatMap Value.bits = t'.flatMap Value.bits := by
        cases a <;> cases b <;> simp_all [Value.bits]
      rw [key.1, ih key.2]

theorem bitsOf_injective : Function.Injective (bitsOf (n := n)) := fun _ _ h =>
  List.ofFn_injective (flatMap_bits_injective h)

theorem length_flatMap_bits (l : List Value) : (l.flatMap Value.bits).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => cases a <;> simp [Value.bits, ih] <;> omega

theorem length_bitsOf (a : Fin n → Value) : (bitsOf a).length = 2 * n := by
  rw [bitsOf, length_flatMap_bits, List.length_ofFn]

/-! ### The encoded problem -/

/-- Pure-Circuit with gate set `S` and its encoding: an input is written down as `n` and
its list of gates as numbers, a candidate as two bits per node. -/
def encoded (S : Finset GateType) : EncodedProblem where
  toSearchProblem := listProblem S
  encInstance :=
    (⟨rawInstance, rawInstance_injective⟩ : (Σ n, ListInstance S n) ↪ ℕ × List RawGate).trans
      encRawInstance
  encSolution _ := ⟨bitsOf, bitsOf_injective⟩

end TfnpLean.PureCircuit
