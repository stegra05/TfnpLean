import TfnpLean
import Lean

/-!
# Axiom audit

Fails if any declaration defined in a `TfnpLean.*` module depends on an axiom
other than `propext`, `Classical.choice` and `Quot.sound`.

`sorry` is the axiom `sorryAx`. In a theorem it is allowed: a stated theorem
without its proof is the work queue, and the sorry census counts it. Everywhere
else it fails: a definition must not contain a `sorry`, and must not be built
from a theorem that has one. So an unproved arrow is stated as a theorem
(`ReducesTo A B`), and the reduction as an object is defined once its proofs
are there. The audit prints how many theorems rest on `sorry`.

Run with `lake env lean scripts/AxiomAudit.lean`.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut bad : Array String := #[]
  let mut open_ : Array Name := #[]
  for (c, _) in env.constants.map₁.toList do
    if c.isInternal then continue
    let some idx := env.getModuleIdxFor? c | continue
    let modName := env.header.moduleNames[idx.toNat]!
    unless (`TfnpLean).isPrefixOf modName do continue
    checked := checked + 1
    let axioms ← liftCoreM (collectAxioms c)
    let isTheorem := match env.find? c with
      | some (.thmInfo _) => true
      | _ => false
    let mut extra := axioms.filter (fun a => !allowed.contains a)
    if isTheorem && extra.contains ``sorryAx then
      open_ := open_.push c
      extra := extra.filter (· != ``sorryAx)
    if !extra.isEmpty then bad := bad.push s!"{c}: {extra}"
  logInfo m!"axiom audit: {checked} declarations checked, {open_.size} theorems rest on sorry"
  unless open_.isEmpty do
    logInfo m!"theorems resting on sorry:\n{"\n".intercalate (open_.toList.map toString)}"
  unless bad.isEmpty do
    throwError m!"declarations with non-standard axioms:\n{"\n".intercalate bad.toList}"
