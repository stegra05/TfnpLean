/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.Results.PureCircuitVariants
public import Mathlib.Data.Fin.VecNotation

/-!
# Tests: NOR replaced by OR and NOT, on the three-node instance

The reduction `PureCircuit.norToPurifyNotOr` run on the instance `PURIFY(0 → 1, 2)`,
`NOR(1, 2 → 0)`, worked by hand and checked by `decide`, following `docs/CHECKING.md`.

By hand the rewritten instance is `PURIFY(0 → 1, 2)`, `OR(1, 2 → 3)`, `NOT(3 → 0)` on
four nodes. The library gives every node a helper node, so it has six nodes: `3` is the
helper of `0` and carries the OR gate, `4` and `5` are the helpers of `1` and `2` and
carry the filler gates `NOT(1 → 4)` and `NOT(2 → 5)`.

* **Example:** the gates of the rewritten instance are the five gates above.
* **Example:** the solution `(⊥, 0, ⊥)` extends to `(⊥, 0, ⊥, ⊥, 1, c)` for every `c`, and
  the back-map returns `(⊥, 0, ⊥)`.
* **Must fail:** with node `3` set to `0` or `1` the assignment is not a solution. The NOT
  gate would force node `0` to a pure value. The OR gate forces nothing on `0, ⊥`.
* **Mutation:** with AND in place of OR the simulation is wrong: `AND(u, v → t)` and
  `NOT(t → w)` can be satisfied while `NOR(u, v → w)` is not.

## References

* [DFHM24, Corollary 2.2, p. 9].
-/

public section

namespace TfnpLean.PureCircuit.Tests.Variants

/-- `PURIFY(0 → 1, 2)` and `NOR(1, 2 → 0)`, the three-node instance of
`TfnpLean.Tests.PureCircuit`. -/
def threeNode : Instance norPurify 3 where
  gates := {.purify 0 1 2, .nor 1 2 0}
  allowed := by decide
  distinct := by decide
  output_unique := by decide

/-- The rewritten instance has the gates worked out by hand, with `3` the helper of `0`,
and the filler gates `NOT(1 → 4)` and `NOT(2 → 5)`. -/
example : threeNode.replaceNor.gates =
    ({.purify 0 1 2, .or 1 2 3, .not 3 0, .not 1 4, .not 2 5} : Finset (Gate 6)) := by decide

/-- The forward map of the reduction gives that instance, on six nodes. -/
example : (norToPurifyNotOr.f ⟨3, threeNode⟩).1 = 6 := rfl

/-- The solution `(⊥, 0, ⊥)` of the three-node instance extends to a solution of the
rewritten instance: node `3` is `⊥`, node `4` is `1` (NOT of `0`), node `5` is free. -/
example : ∀ c : Value, threeNode.replaceNor.IsSolution ![.bot, .zero, .bot, .bot, .one, c] := by
  decide

/-- The back-map restricts to the original nodes: it returns `(⊥, 0, ⊥)`, a solution of
the three-node instance. -/
example :
    let a : Fin 3 → Value :=
      norToPurifyNotOr.g ⟨3, threeNode⟩ ![.bot, .zero, .bot, .bot, .one, .bot]
    a 0 = .bot ∧ a 1 = .zero ∧ a 2 = .bot ∧ threeNode.IsSolution ![.bot, .zero, .bot] :=
  ⟨rfl, rfl, rfl, by decide⟩

/-- **Must fail.** Node `3` cannot be pure: `NOT(3 → 0)` would force node `0` to `1` or to
`0`, and node `0` is `⊥`. -/
example : ∀ c : Value, ¬ threeNode.replaceNor.IsSolution ![.bot, .zero, .bot, .zero, .one, c] ∧
    ¬ threeNode.replaceNor.IsSolution ![.bot, .zero, .bot, .one, .one, c] := by decide

/-- It is the NOT gate that forces node `3`, not the OR gate: `OR(1, 2 → 3)` on the inputs
`0, ⊥` accepts every value at node `3`. -/
example : ∀ d : Value, (Gate.or 1 2 3 : Gate 6).Satisfied ![.bot, .zero, .bot, d, .one, .bot] := by
  decide

/-- **Mutation.** With AND in place of OR the simulation fails: on `u = 1`, `v = 0`,
`t = 0`, `w = 1` the gates `AND(u, v → t)` and `NOT(t → w)` are satisfied, and
`NOR(u, v → w)` is not, because `u = 1` asks for `w = 0`. -/
example : (Gate.and 0 1 2 : Gate 4).Satisfied ![.one, .zero, .zero, .one] ∧
    (Gate.not 2 3 : Gate 4).Satisfied ![.one, .zero, .zero, .one] ∧
    ¬ (Gate.nor 0 1 3 : Gate 4).Satisfied ![.one, .zero, .zero, .one] := by decide

end TfnpLean.PureCircuit.Tests.Variants
