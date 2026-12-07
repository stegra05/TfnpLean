/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime

/-!
# Encoded search problems and polynomial-time reductions

The running-time layer on top of `TfnpLean.SearchProblem` and `TfnpLean.Reduction`
(`docs/DESIGN.md`, D5, D24, D27). The search problems of [DGP09, Section 3.1, p. 201] have
strings as inputs and solutions, and their reductions are pairs of polynomial-time
computable functions. Here a problem is stated on its own types, and this layer adds the
strings: an encoding of the inputs and, for each input, of its candidates.

Polynomial time is `Turing.MultiTapeTM.ComputableInPolyTime` from cslib-frontier, at the
commit pinned in the lakefile (D5): computable by a multi-tape Turing machine in time and
space polynomial in the length of the encoded input.

## Main definitions

* `TfnpLean.EncodedProblem`: a search problem with an encoding of its inputs and of its
  candidates as bit strings.
* `TfnpLean.PolyTimeReduction`: a reduction whose two maps are polynomial-time computable
  on the encodings.
* `TfnpLean.ReducesTo`: there is a polynomial-time reduction.

## Main statements

* `PolyTimeReduction.refl`, `PolyTimeReduction.trans`, `ReducesTo.refl`,
  `ReducesTo.trans`: polynomial-time reducibility is reflexive and transitive.

## Implementation notes

The encoding is part of the problem, not a parameter of each statement: a problem comes
with the way its inputs are written down, and with another way of writing them down it is
another problem (D27).

The back-map `g` of a reduction takes an input `x` and a candidate for `f x`, and the type
of the candidate depends on `x` (D25). A function on bit strings cannot have such a type.
So the condition on `g` is stated through a function `g'` on pairs of an input and a bit
string: `g'` is polynomial-time computable and agrees with `g` on encoded candidates,
`g' (x, enc y) = enc (g x y)`. On bit strings that encode no candidate `g'` may return
anything.

## References

* [C. Daskalakis, P. W. Goldberg, C. H. Papadimitriou, *The complexity of computing a Nash
  equilibrium*, SIAM J. Comput. 39(1), 2009, Section 3.1][DGP09]
-/

@[expose] public section

namespace TfnpLean

open Turing.MultiTapeTM

/-- Polynomial time is a statement about the encoded words only. If the inputs of `f` are
written down as the inputs of `f'` are (`e` names the input of `f'` with the same word),
and the outputs agree as words, then the machine for `f'` computes `f`. This carries a
proof on plain data (numbers, lists) over to a function on the library's own types. -/
theorem computableInPolyTime_of_enc_eq {α α' β β' : Type} {encIn : α ↪ List Bool}
    {encIn' : α' ↪ List Bool} {encOut : β ↪ List Bool} {encOut' : β' ↪ List Bool}
    {f : α → β} {f' : α' → β'} (e : α → α') (h : ComputableInPolyTime f' encIn' encOut')
    (hin : ∀ a, encIn a = encIn' (e a)) (hout : ∀ a, encOut (f a) = encOut' (f' (e a))) :
    ComputableInPolyTime f encIn encOut := by
  obtain ⟨t, s, ht, hs, k, State, hfinite, tm, htm⟩ := h
  exact ⟨t, s, ht, hs, k, State, hfinite, tm, fun a => by
    simpa only [hin a, hout a] using htm (e a)⟩

/-- A search problem together with an encoding of its inputs and, for each input, of its
candidates as bit strings. The length of the encoded input is the input size that
polynomial time is measured in. -/
structure EncodedProblem extends SearchProblem where
  /-- The encoding of the inputs. -/
  encInstance : Instance ↪ List Bool
  /-- The encoding of the candidates for the input `x`. -/
  encSolution : (x : Instance) → Solution x ↪ List Bool

/-- A polynomial-time reduction from `A` to `B` [DGP09, Section 3.1, pp. 201 to 202]: "a
pair `f`, `g` of polynomial-time computable functions" with the correctness condition of
`TfnpLean.Reduction`. -/
structure PolyTimeReduction (A B : EncodedProblem)
    extends Reduction A.toSearchProblem B.toSearchProblem where
  /-- The forward map is polynomial-time computable on the encoded inputs. -/
  f_polyTime : ComputableInPolyTime f A.encInstance B.encInstance
  /-- The back-map is polynomial-time computable: a polynomial-time function `g'` on pairs
  of an input and a bit string agrees with `g` on encoded candidates. -/
  g_polyTime : ∃ g' : A.Instance × List Bool → List Bool,
    ComputableInPolyTime g' (encPair A.encInstance encBits) encBits ∧
      ∀ x y, g' (x, B.encSolution (f x) y) = A.encSolution x (g x y)

namespace PolyTimeReduction

variable {A B C : EncodedProblem}

/-- The identity is a polynomial-time reduction. -/
protected def refl (A : EncodedProblem) : PolyTimeReduction A A where
  toReduction := Reduction.refl A.toSearchProblem
  f_polyTime := .id'
  g_polyTime := ⟨Prod.snd, .snd A.encInstance encBits, fun _ _ => rfl⟩

/-- Polynomial-time reductions compose. -/
protected def trans (r : PolyTimeReduction A B) (s : PolyTimeReduction B C) :
    PolyTimeReduction A C where
  toReduction := r.toReduction.trans s.toReduction
  f_polyTime := s.f_polyTime.comp r.f_polyTime
  g_polyTime := by
    obtain ⟨gr, hgr, hr⟩ := r.g_polyTime
    obtain ⟨gs, hgs, hs⟩ := s.g_polyTime
    have hf := r.f_polyTime
    refine ⟨fun p => gr (p.1, gs (r.f p.1, p.2)), by fun_prop, fun x z => ?_⟩
    exact (congrArg (fun w => gr (x, w)) (hs (r.f x) z)).trans (hr x (s.g (r.f x) z))

end PolyTimeReduction

/-- `A` reduces to `B`: there is a polynomial-time reduction from `A` to `B`. -/
def ReducesTo (A B : EncodedProblem) : Prop := Nonempty (PolyTimeReduction A B)

namespace ReducesTo

variable {A B C : EncodedProblem}

@[refl] theorem refl (A : EncodedProblem) : ReducesTo A A := ⟨.refl A⟩

@[trans] theorem trans (hAB : ReducesTo A B) (hBC : ReducesTo B C) : ReducesTo A C :=
  let ⟨r⟩ := hAB
  let ⟨s⟩ := hBC
  ⟨PolyTimeReduction.trans r s⟩

/-- Totality travels backwards along a reduction. -/
theorem isTotal (h : ReducesTo A B) (hB : B.IsTotal) : A.IsTotal :=
  let ⟨r⟩ := h
  r.toReduction.isTotal hB

end ReducesTo

end TfnpLean
