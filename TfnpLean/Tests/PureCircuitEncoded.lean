/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.Results.PureCircuitVariantsPolyTime
public import Mathlib.Data.Fin.VecNotation

/-!
# Tests: Pure-Circuit written down, on the three-node instance

How the instance `PURIFY(0 → 1, 2)`, `NOR(1, 2 → 0)` and its solution `(⊥, 0, ⊥)` are
written down, and what the polynomial-time reduction `PureCircuit.norToPurifyNotOrPolyTime`
does to them, worked by hand and checked by `decide`, following `docs/CHECKING.md`.

By hand: PURIFY has type number `1` and NOR has `0`, so the two gates are `(1, 0, 1, 2)` and
`(0, 1, 2, 0)`. The rewrite replaces them in place, with `3 + i` the helper of node `i`:
PURIFY stays and gets `NOT(1 → 4)`, `NOT(2 → 5)`; NOR becomes `OR(1, 2 → 3)`, `NOT(3 → 0)`.
NOT has type number `3` and OR has `4`. The solution `(⊥, 0, ⊥)` is `10 00 10`.

* **Example:** the list stands for the three-node instance.
* **Example:** the list as numbers, and its rewrite as numbers.
* **Example:** the forward map of the reduction gives the rewrite.
* **Example:** the solution as bits; the back-map on bits keeps the first six bits.
* **Example:** the same gates in the other order are another input for the same instance.
* **Example:** a gate written twice changes nothing.
* **Must fail:** a list in which node `1` is the output of two gates is not an input.
* **Mutation:** a back-map that keeps `n` bits in place of `2 * n` returns the wrong string.

## References

* [DFHM24, Definition 1 and Corollary 2.2, p. 9].
-/

public section

namespace TfnpLean.PureCircuit.Tests.Encoded

/-- `PURIFY(0 → 1, 2)` and `NOR(1, 2 → 0)`, in this order. -/
def threeNodeList : ListInstance norPurify 3 where
  gates := [.purify 0 1 2, .nor 1 2 0]
  allowed := by decide
  distinct := by decide
  output_unique := by decide

/-- The list stands for the three-node instance. -/
example : threeNodeList.toInstance.gates = ({.purify 0 1 2, .nor 1 2 0} : Finset (Gate 3)) := by
  decide

/-- The list as numbers: `n = 3`, PURIFY is `(1, 0, 1, 2)`, NOR is `(0, 1, 2, 0)`. -/
example : rawInstance ⟨3, threeNodeList⟩ = (3, [(1, 0, 1, 2), (0, 1, 2, 0)]) := by decide

/-- The rewrite as numbers, worked by hand above: six nodes and five gates. -/
example : rawRewrite (3, [(1, 0, 1, 2), (0, 1, 2, 0)]) =
    (6, [(1, 0, 1, 2), (3, 1, 4, 0), (3, 2, 5, 0), (4, 1, 2, 3), (3, 3, 0, 0)]) := by decide

/-- The forward map of the reduction, written down, is that rewrite. -/
example : rawInstance (norToPurifyNotOrPolyTime.f ⟨3, threeNodeList⟩) =
    (6, [(1, 0, 1, 2), (3, 1, 4, 0), (3, 2, 5, 0), (4, 1, 2, 3), (3, 3, 0, 0)]) := by decide

/-- The solution `(⊥, 0, ⊥)` as bits: `10 00 10`. -/
example : bitsOf ![Value.bot, .zero, .bot] = [true, false, false, false, true, false] := by
  decide

/-- The back-map on bits: of the twelve bits of `(⊥, 0, ⊥, ⊥, 1, ⊥)` the first six are the
bits of `(⊥, 0, ⊥)`. -/
example : (bitsOf ![Value.bot, .zero, .bot, .bot, .one, .bot]).take (2 * 3) =
    bitsOf ![Value.bot, .zero, .bot] := by decide

/-- The same gates in the other order. -/
def threeNodeList' : ListInstance norPurify 3 where
  gates := [.nor 1 2 0, .purify 0 1 2]
  allowed := by decide
  distinct := by decide
  output_unique := by decide

/-- The other order is another input, written down differently, for the same instance. -/
example : rawInstance ⟨3, threeNodeList'⟩ ≠ rawInstance ⟨3, threeNodeList⟩ ∧
    threeNodeList'.toInstance.gates = threeNodeList.toInstance.gates := by decide

/-- A gate written twice changes nothing: the condition is on the set of the gates. -/
example : OutputUnique ([.purify 0 1 2, .nor 1 2 0, .nor 1 2 0] : List (Gate 3)).toFinset := by
  decide

/-- **Must fail.** With `NOR(0, 2 → 1)` added, node `1` is the output of two gates: the
list is not an input. -/
example : ¬ OutputUnique ([.purify 0 1 2, .nor 1 2 0, .nor 0 2 1] : List (Gate 3)).toFinset := by
  decide

/-- **Mutation.** A back-map that keeps `n = 3` bits in place of `2 * n = 6` does not
return the bits of `(⊥, 0, ⊥)`. -/
example : (bitsOf ![Value.bot, .zero, .bot, .bot, .one, .bot]).take 3 ≠
    bitsOf ![Value.bot, .zero, .bot] := by decide

end TfnpLean.PureCircuit.Tests.Encoded
