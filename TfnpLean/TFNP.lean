/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.PolyTime

/-!
# FNP, TFNP, and classes defined by a problem

The two cost conditions of a search problem in [DGP09, Section 3.1, p. 201], the total
search problems [MP91], and the way a class is defined from one problem: PPAD is "the
class of all total search problems polynomial-time reducible to" End-of-Line
[DGP09, Section 3.1, p. 202]. The same construction gives PLS from Localopt
(`docs/DESIGN.md`, D14).

## Main definitions

* `TfnpLean.FNP`: the encoded problems whose solutions are short and can be checked in
  polynomial time.
* `TfnpLean.TFNP`: the problems of `FNP` that are total.
* `TfnpLean.classOf C`: the total search problems that reduce to `C`.
* `TfnpLean.Hard`, `TfnpLean.Complete`: hardness and completeness for a class.

## Main statements

* `classOf_subset_TFNP`, `mem_classOf_self`, `hard_classOf_self`, `complete_classOf_self`:
  the defining problem is complete for its class.
* `Hard.of_reducesTo`: hardness travels forwards along a reduction. This is what turns a
  chain of reductions into a hardness result.
* `mem_classOf_of_reducesTo`: membership travels backwards along a reduction.

## Implementation notes

The paper writes `S_x ⊆ Σ^{|x|^k}`. Here the length of an encoded solution is bounded by a
polynomial in the length of the encoded input, the usual reading (polynomially balanced).

A problem that reduces to a total problem is total (`ReducesTo.isTotal`), but it need not
be in `FNP`: reducibility says nothing about checking its solutions. So `classOf` asks for
membership in `TFNP` next to the reduction, as the paper's "total search problems
reducible to" does.

## References

* [C. Daskalakis, P. W. Goldberg, C. H. Papadimitriou, *The complexity of computing a Nash
  equilibrium*, SIAM J. Comput. 39(1), 2009, Section 3.1][DGP09]
* [N. Megiddo, C. H. Papadimitriou, *On total functions, existence theorems and
  computational complexity*, Theoret. Comput. Sci. 81(2), 1991][MP91]
-/

@[expose] public section

namespace TfnpLean

open Turing.MultiTapeTM

namespace EncodedProblem

/-- The solutions are short [DGP09, Section 3.1, p. 201]: the length of an encoded solution
is at most a polynomial in the length of the encoded input. -/
def PolyBalanced (A : EncodedProblem) : Prop :=
  ∃ p : Polynomial ℕ, ∀ x y, A.IsSolution x y →
    (A.encSolution x y).length ≤ p.eval (A.encInstance x).length

/-- The solutions can be checked [DGP09, Section 3.1, p. 201]: "whether `y ∈ S_x` is
decidable in polynomial time". A polynomial-time function `V` on pairs of an input and a
bit string accepts exactly the encoded solutions. -/
def PolyVerifiable (A : EncodedProblem) : Prop :=
  ∃ V : A.Instance × List Bool → Bool,
    ComputableInPolyTime V (encPair A.encInstance encBits) encBool ∧
      ∀ x w, V (x, w) = true ↔ ∃ y, A.encSolution x y = w ∧ A.IsSolution x y

end EncodedProblem

/-- The search problems of [DGP09, Section 3.1, p. 201], "precisely NP with an added
emphasis on finding a witness": solutions are short and can be checked in polynomial
time. -/
def FNP : Set EncodedProblem := {A | A.PolyBalanced ∧ A.PolyVerifiable}

/-- The total search problems [DGP09, Section 3.1, p. 201; MP91]: the problems of `FNP` in
which every input has a solution. -/
def TFNP : Set EncodedProblem := {A | A ∈ FNP ∧ A.IsTotal}

/-- The class defined by the problem `C`: all total search problems polynomial-time
reducible to `C` [DGP09, Section 3.1, p. 202] (D14). -/
def classOf (C : EncodedProblem) : Set EncodedProblem := {A | A ∈ TFNP ∧ ReducesTo A C}

/-- `B` is hard for the class `𝒞`: every problem of `𝒞` reduces to `B`. -/
def Hard (𝒞 : Set EncodedProblem) (B : EncodedProblem) : Prop := ∀ A ∈ 𝒞, ReducesTo A B

/-- `B` is complete for the class `𝒞`: it is in `𝒞` and hard for it. -/
def Complete (𝒞 : Set EncodedProblem) (B : EncodedProblem) : Prop := B ∈ 𝒞 ∧ Hard 𝒞 B

variable {A B B' C : EncodedProblem} {𝒞 : Set EncodedProblem}

theorem classOf_subset_TFNP (C : EncodedProblem) : classOf C ⊆ TFNP := fun _ h => h.1

/-- A problem of `TFNP` is in its own class. -/
theorem mem_classOf_self (hC : C ∈ TFNP) : C ∈ classOf C := ⟨hC, .refl C⟩

/-- The defining problem is hard for its class. -/
theorem hard_classOf_self (C : EncodedProblem) : Hard (classOf C) C := fun _ h => h.2

/-- The defining problem, if it is in `TFNP`, is complete for its class. -/
theorem complete_classOf_self (hC : C ∈ TFNP) : Complete (classOf C) C :=
  ⟨mem_classOf_self hC, hard_classOf_self C⟩

/-- Hardness travels forwards along a reduction: if `B` is hard for `𝒞` and `B` reduces to
`B'`, then `B'` is hard for `𝒞`. -/
theorem Hard.of_reducesTo (h : Hard 𝒞 B) (hBB' : ReducesTo B B') : Hard 𝒞 B' :=
  fun A hA => (h A hA).trans hBB'

/-- Membership travels backwards along a reduction: a total search problem that reduces to
a problem of the class is in the class. -/
theorem mem_classOf_of_reducesTo (hA : A ∈ TFNP) (hAB : ReducesTo A B) (hB : B ∈ classOf C) :
    A ∈ classOf C :=
  ⟨hA, hAB.trans hB.2⟩

/-- A total search problem between the defining problem and itself is complete: if `C`
reduces to `B` and `B` reduces to `C`, then `B` is complete for the class of `C`. -/
theorem complete_classOf_of_reducesTo (hB : B ∈ TFNP) (hCB : ReducesTo C B)
    (hBC : ReducesTo B C) : Complete (classOf C) B :=
  ⟨⟨hB, hBC⟩, (hard_classOf_self C).of_reducesTo hCB⟩

end TfnpLean
