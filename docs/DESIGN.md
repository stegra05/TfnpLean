# Design decisions

One entry per decision: the question, the decision (or OPEN), the paper
reference, how it is encoded, the rejected options, why, and the date.
Nothing in the library changes shape without an entry here. Decisions
marked "open", "proposed" or "to confirm" are waiting for the author.
A revised decision keeps its number and records what it replaced.

## Status (2026-11-24)

The entries below are the record and keep their text. This table says where
each one stands today.

| | Decision | Status |
|---|---|---|
| D1 | Base: CSLib on top of Mathlib | decided |
| D2 | Pure-Circuit is a constraint problem, not a CSLib circuit | decided |
| D3 | All gates of Section 2.1 in one type; the gate set is a parameter | decided |
| D4 | Lean module system and CSLib file conventions | decided |
| D5 | Polynomial time behind an interface | decided 2026-11-24, supervisor agrees 2026-11-25: cslib-frontier at a pinned commit; pinned 2026-12-01 to its tag `v4.36.0-rc2`; its definitions are not hand-checked yet |
| D6 | Hardness is stated, not proved | out of date, to revise: the thesis now proves the hardness chain |
| D7 to D11 | Pure-Circuit encoding: values, nodes, gates, instance fields, gate semantics | decided |
| D12 | COPY and NOT are gates on two nodes | decided |
| D13 | Separate circuit types | decided 2026-11-24 |
| D14 | Classes are reduction closures of their canonical problems | decided 2026-11-24: PPAD from the library's own End-of-Line |
| D15 | One variant per problem, cited by page | decided; End-of-Line follows DGP09, Localopt open |
| D16, D17 | End-of-Line vertices and solution condition | decided |
| D18 | The condition on `0^n` is a proof field of `Instance` | decided 2026-11-24 |
| D19 | End-of-Line circuits are CSLib Boolean circuits | decided; placement superseded by D22 |
| D20 | Imports of the End-of-Line module | decided; the file is now `TfnpLean/EndOfLine.lean` (D22) |
| D21 | End-of-Line sanity statements, totality through a sink | decided |
| D22 | One module per problem, classes separate, no empty modules | decided |
| D23 | StrongSperner: points `Fin N → Fin M`, signs as booleans, labelling as a function, boundary conditions as fields | decided 2026-11-24 |
| D24 | Search problems and reductions are the library's own; cslib-frontier gives polynomial time only | decided 2026-12-03; definition in progress; one exception since 2026-12-07: the circuits of D33 |
| D25 | The candidates of a search problem depend on the input; an input carries its size | decided 2026-12-07 |
| D26 | Corollary 2.2, NOR by OR and NOT: one helper node per node, filler gates | decided 2026-12-07 |
| D27 | The running-time layer: encodings are part of the problem; PPAD from the encoded End-of-Line | decided 2026-12-07 |
| D28 | Pure-Circuit is written down as a list of gates; numbers in unary, two bits per value | decided 2026-12-07 |
| D29 | StrongSperner is written down as a circuit, with `M` in binary and in unary | decided 2026-12-07 |
| D30 | StrongSperner with `N = 2` is a problem of its own | decided 2026-12-07 |
| D31 | An unproved arrow is a theorem with `sorry`; the audit allows `sorry` in theorems only | decided 2026-12-07 |
| D32 | StrongSperner inputs have `N ≥ 2` and `M ≥ 2` | decided 2026-12-07 |
| D33 | End-of-Line is reduced to lines on a grid (`GridLines`, working name); the circuits of the reduction come from cslib-frontier's compilation theorem | proved in Lean 2026-12-07; the circuits from the compilation theorem: decided by the author 2026-12-07; target approved by supervisor 2026-12-09 (no standard name known); code check, final name and clause (E3): still to confirm by the author |
| D34 | Lines on a grid to StrongSperner (`N = 2`): three-lane four-label painting on `[4 · 2^m + 2]²`, mod-4 back-map, circuit from cslib-frontier's compilation theorem | proved in Lean 2026-12-09; painting, side length and back-map: proposed by the assistant, to confirm by the author; compilation theorem follows D33 |
| D35 | Snake embedding (`StrongSperner.encodedTwoDim` to `encodedUnary`): 3-stretch fold to side `6`, 1D fold-chain proof without boxes, two-scan 2D back-map, circuit from cslib-frontier's compilation theorem | proved in Lean 2026-12-09; fold layout, side length `6`, 1D chain and back-map: proposed by the assistant, to confirm by the author; compilation theorem follows D33 |
| D36 | StrongSperner (`M` unary) to Pure-Circuit (`{NOR, PURIFY}`): `B = M - 1` unary bits, 8-block layout with constant gadget, comb purification, half-adder conversion, bubble-sort selection, `thinCandidates` back-map, and `{PURIFY, COPY, NOT, OR, AND}` to `{NOR, PURIFY}` simulation | proved in Lean 2026-12-09 (`StrongSperner.unary_reducesTo_pureCircuit` and `PureCircuit.hard_PPAD`); 8-block layout, `B = M - 1` encoding, rich-to-NOR layer, and back-map: proposed by the assistant, to confirm by the author |
| D37 | Bimatrix-Nash (`BimatrixNash`, `BimatrixNashEncoded`, `BimatrixNashFNP`): `ℕ`-matrix non-degenerate bimatrix game, exact best-response equilibrium condition, and polynomial-time `rawVerify` FNP verifier | proved in Lean 2026-12-11 (`BimatrixNash.encoded_mem_FNP`); encoding and verifier choices: proposed by the assistant, to confirm by the author |
| D38 | Pure-Circuit (`{NOR, PURIFY}`) to Bimatrix-Nash (`PureCircuitToBimatrix`, `PureCircuitToBimatrixPolyTime`): DFHM24 §4.1 reduction giving `PureCircuit.reducesTo_bimatrixNash` and `BimatrixNash.hard_PPAD` | proved in Lean 2026-12-11 (`PureCircuit.reducesTo_bimatrixNash`, `BimatrixNash.hard_PPAD`); gadget layout: proposed by the assistant, to confirm by the author |
| D39 | Oriented Lemke-Howson (`LemkeHowsonGraph`, `ShapleyOrientation`, `LemkeHowsonPolytope`, `BimatrixNashToEndOfLinePolyTime`): label-`0` complementary-pivot graph with Shapley orientation reducing `BimatrixNash.encoded` to `EndOfLine.encoded` | proved in Lean 2026-12-11 (`BimatrixNash.reducesTo_endOfLine`); orientation/tableau formalization: proposed by the assistant, to confirm by the author |
| D40 | PPAD-completeness (`PureCircuitInPPAD`): composes `Pure-Circuit → BimatrixNash → EndOfLine` with FNP verifiers for `BimatrixNash.complete_PPAD` and `PureCircuit.complete_PPAD` | proved in Lean 2026-12-11 (`BimatrixNash.complete_PPAD`, `PureCircuit.complete_PPAD`) |

## D1. Base: CSLib on top of Mathlib

- **Question:** Which library does TfnpLean build on?
- **Date:** 2026-10-08
- **Decision:** depend on CSLib (leanprover/cslib), pinned to commit
  `cd48dc2a` of 2026-10-08. Mathlib comes in transitively through CSLib's
  own pin (v4.35.0-rc4), so it is not required separately.
- **Paper reference:** CSLib paper, arXiv:2602.04846.
- **Encoding:** `[[require]] name = "cslib"` with a git URL and a fixed
  `rev` in `lakefile.toml`; `lean-toolchain` copied from CSLib.
- **Rejected:** complexitylib as base. It already has FNP and TFNP over
  `List Bool` relations and a full machine model, but it is mainly one
  author and not community reviewed. It stays a reference for shapes.
  Also rejected: Mathlib only, which would mean writing a machine model.
- **Why:** CSLib has circuits, Turing machines and polynomial time
  (`Cslib.Turing.SingleTapeTM.PolyTimeComputable`) and is reviewed and hosted by the Lean
  organisation. Contributing back is a possible end goal, which fixes
  conventions now: module system, copyright headers, namespace style.
- **Status 2026-12-01:** pins revised by D5: CSLib `98f9a62a`, Lean
  v4.36.0-rc2, and cslib-frontier (formerly complexitylib) added as a
  second dependency at a pinned commit, for polynomial time and the
  reduction layer. CSLib stays the base for circuits and conventions.

## D2. Pure-Circuit is a constraint problem, not a CSLib circuit

- **Question:** Is a Pure-Circuit instance a CSLib circuit?
- **Date:** 2026-10-08
- **Decision:** model a Pure-Circuit instance as a finite node set with gate
  constraints (NOR: two inputs, one output; PURIFY: one input, two outputs)
  where every node is the output of exactly one gate, and a solution as an
  assignment of `0`, `1` or `⊥` to nodes satisfying every gate's relation.
- **Paper reference:** Deligkas, Fearnley, Hollender, Melissourgos,
  Definition 1; Appendix A.1 for why the gate rules cannot be weakened.
- **Encoding:** D7 to D12. Whether End-of-Line and Localopt share this
  core is D13.
- **Rejected:** reusing `Cslib.Circuits.Circuit`. CSLib circuits are
  acyclic straight-line programs with a topological order, functional gate
  semantics and designated outputs. Pure-Circuit allows cycles, its gates
  are relations with free outputs on garbage, and PURIFY has two outputs.
  Forcing it into the circuit model would need either a cyclic variant of
  CSLib's `Program` or a relational interpretation, both further from the
  paper.
- **Why:** the definition stands on its own and only needs basic maths. A definition that reads like Definition 1 is easier to check
  against the paper, which is the central deliverable.

## D3. All gates of Section 2.1 in one gate type; the gate set is a parameter of the instance

- **Question:** How are the gates of Section 2.1 and the gate sets of Corollary 2.2 represented?
- **Date:** 2026-10-15 (until then: NOR and PURIFY only, variants to confirm)
- **Decision:** `Gate n` has a constructor for each of the seven gates
  (COPY, NOT, OR, AND, NAND, NOR, PURIFY). `Instance S n` takes a gate set
  `S : Finset GateType` and requires every gate to have a type in `S`.
  Pure-Circuit as in Definition 1 is `S = {NOR, PURIFY}`; the choices of
  Corollary 2.2 are further values of `S`. Each gate set used in a statement
  is a named `Finset GateType`: `norPurify` for Definition 1; the sets of
  Corollary 2.2 are named together with their statements in
  `Results/PureCircuitVariants.lean`.
- **Paper reference:** Definition 1, Section 2.1 ("More gates"), Corollary 2.2
  ("for any of the following choices of gate types"), Corollary 2.3.
- **Encoding:** `GateType` is a label with one constructor per gate,
  `Gate.type` maps a gate to its label, and the instance field `allowed`
  (D10) restricts the gates. The gates are defined together with
  Definition 1, so `TfnpLean/PureCircuit.lean` is frozen once; the
  reductions between the variants come with the reductions.
- **Rejected:** separate problem definitions per gate set (repeats the
  instance conditions for every variant, and the reductions of Corollary 2.2
  would map between unrelated types); an unrestricted `Instance n` with a
  separate predicate "uses only gates from `S`" (every later definition
  would have to remember it, against D10); the seven-gate instance as the
  main object (not what the paper calls Pure-Circuit; the main object is
  the instance over `{NOR, PURIFY}`); adding the gates with the reductions (the
  instance type changes, so the frozen file would have to be unfrozen);
  `S` written as a literal at each use (`{NOR, PURIFY}` and `{PURIFY, NOR}`
  are equal sets but not definitionally equal terms, so the two instance
  types would need a cast between them).
- **Why:** Corollary 2.2 treats the gate set as a parameter of one problem,
  and so does the encoding. The instance conditions are written once, and a
  reduction between variants maps `Instance S n` to `Instance S' m`. The
  must-fail tests stay sharp because every test fixes its gate set.

## D4. Lean module system and CSLib file conventions

- **Question:** Which file conventions does the library follow?
- **Date:** 2026-10-08
- **Decision:** every file starts with the CSLib copyright header, `module`,
  and `public import` lines; module docstrings use CSLib's `/-! # ... -/`
  style with a References section.
- **Paper reference:** none; CSLib `CONTRIBUTING.md` and `AGENTS.md`.
- **Encoding:** header, `module`, `weak.linter.mathlibStandardSet = true`
  in `lakefile.toml`.
- **Rejected:** `allowNonModules = true` without `module` headers.
- **Why:** Mathlib and CSLib require the module system; adopting it now
  avoids a rewrite if the library is contributed.

## D5. Polynomial time behind an interface (open)

- **Question:** What does "polynomial time" mean in FP, TFNP, reductions
  and the classes?
- **Date:** 2026-10-15 (first decided 2026-10-08)
- **Options:** (a) a concrete machine model, such as
  `Cslib.Turing.SingleTapeTM.PolyTimeComputable` on CSLib's single-tape machines or Mathlib's
  Turing-machine polynomial time; (b) an abstract cost model; (c) polynomial
  time as an explicit hypothesis of each statement.
- **Decision:** search problems, reductions and classes are defined against
  an abstract interface, so that they do not wait for the choice. Which of
  (a) to (c) stands behind it is OPEN, to settle with the supervisor.
- **Paper reference:** Megiddo and Papadimitriou 1991 (FP); CSLib's
  reference is Arora and Barak, Chapter 1.
- **Rejected:** fixing (a) before the classes are written (every class
  would wait on the encodings of gate lists and circuits as tapes).
- **Why:** every class sits above this layer. The options trade
  faithfulness against effort: (a) is closest to the papers but the
  encodings are machine work; (b) and (c) are cheaper but move part of the
  meaning into an assumption that has to be stated honestly.
- **History:** until 2026-10-15 the decision was (a) with (b) rejected;
  reopened because it blocked the classes.
  On 2026-10-15 the `PolyTime.lean` docstring and this file were corrected to
  the real name `Cslib.Turing.SingleTapeTM.PolyTimeComputable`, and the
  `PPAD.lean` docstring to DGP05 Section 3, p. 3 (citations only; files
  unlocked for the edit and locked again).
- **Status 2026-11-24:** decided by the author: option (a), with
  polynomial time and the reduction layer taken from cslib-frontier
  (formerly complexitylib) at a pinned commit, on Lean v4.36. Basis: a
  throwaway test of 2026-11-13 in which the library built unchanged
  against it and the typed End-of-Line reduced to theirs with the
  verifier's running time proved. Definitions imported from there get
  the same hand check as the library's own. Not done yet: the dependency
  in `lakefile.toml`, and the revision of D1, which rejected
  complexitylib as a base.
- **Status 2026-11-25:** the supervisor agrees, on the conditions the
  author set: the commit is fixed and the imported definitions are read
  and checked by hand before anything is built on them.
- **Status 2026-12-01:** the commit is fixed by the author: cslib-frontier
  (github.com/cslib-community/complexitylib) at `7eac41b3`, its tag
  `v4.36.0-rc2` of 2026-11-28, the last commit on that toolchain. With it
  CSLib moves to `98f9a62a` (cslib-frontier's own pin) and the toolchain to
  Lean v4.36.0-rc2; this revises the pins of D1. Why the tag: upstream has
  no releases and changes by about 200 commits a day, so the tag is the
  only commit upstream itself marks. Cost: a release candidate of Lean,
  and a pin that ages quickly. Basis: the library builds unchanged on
  these pins, and the test of 2026-11-13 (typed End-of-Line reduces to
  theirs and lies in their `PPAD`) passes unchanged. Nothing in the
  library imports cslib-frontier yet. Still open: the hand check of
  `SearchReducible`, `ComputableInPolyTime`, `PPAD` and `EndOfLine` at
  this commit, and the reduction signature.

## D6. Hardness is stated, not proved (proposed, to confirm)

- **Question:** Is PPAD-hardness of Pure-Circuit part of the library?
- **Date:** 2026-10-08
- **Decision:** state PPAD-hardness of Pure-Circuit as a theorem next to
  membership, so that PPAD-completeness (Theorem 2.1) is fully stated. It
  stays unproven and is marked as such.
- **Paper reference:** Theorem 2.1; Section 3 for the StrongSperner proof.
- **Encoding:** a theorem with `sorry` in
  `TfnpLean.Results.PureCircuitPPADHard`, counted by the sorry census.
- **Rejected:** leaving hardness out of the library. The library's scope is
  model plus theorem statements; getting the hardness statement right
  (direction of the reduction, which class) is part of that work.
- **Why:** stating it checks that PPAD, reductions and Pure-Circuit fit
  together in the direction the paper uses. Proving it needs the
  StrongSperner construction, which is beyond the thesis.
- **Status (2026-11-12):** out of date. Since 2026-11-04 the thesis proves
  the chain End-of-Line, 2D Sperner, StrongSperner, Pure-Circuit, so
  hardness is a proof target and StrongSperner is defined. This entry
  waits for its revision.

## D7. Node values are a three-constructor inductive

- **Question:** How are the node values `0`, `1`, `⊥` encoded?
- **Date:** by 2026-10-13
- **Decision:** `PureCircuit.Value` with constructors `zero`, `one`, `bot`,
  and `Value.IsPure` for the paper's `x ∈ {0, 1}`.
- **Paper reference:** DFHM24, Definition 1 (`x : V → {0, 1, ⊥}`).
- **Encoding:** `inductive Value` deriving `DecidableEq`; the `Fintype`
  instance is written by hand because the `Fintype` deriving handler fails
  on the pinned toolchain.
- **Rejected:** `Option Bool` with `none` as `⊥`. It gives every instance for
  free, but it does not read like the paper, and Mathlib treats `none` as a
  bottom element (`WithBot`), suggesting an order that Definition 1 does not
  have.
- **Why:** the side-by-side check (CHECKING.md, step 1) compares clause by
  clause; `x u = .bot` maps to `x[u] = ⊥` without translation.

## D8. Nodes are `Fin n`, with `n` a parameter of the instance type

- **Question:** What is the node set of an instance?
- **Date:** by 2026-10-13, amended 2026-10-15 (gate set `S`)
- **Decision:** the node set is `Fin n`; an instance has type `Instance S n`
  (gate set `S`, D3) and an assignment has type `Fin n → Value`.
- **Paper reference:** DFHM24, Definition 1 (`V = [n]`).
- **Encoding:** `Gate n` and `Instance S n` are indexed by `n : ℕ`. Lean counts
  from `0`, the paper from `1`; nodes are shifted by one.
- **Rejected:** any type `V` with `[Fintype V] [DecidableEq V]`. More general,
  but the paper fixes `[n]`, and encoding instances for polynomial time
  (D5) needs a numbering of the nodes anyway.
- **Why:** literal match with the paper, and `decide` checks small instances
  directly. The search-problem layer bundles the size as `Σ n, Instance S n`,
  with `S` fixed per problem.

## D9. A gate is an inductive with one constructor per type; an instance's gates are a `Finset`

- **Question:** How are a gate and the gates of an instance encoded?
- **Date:** by 2026-10-13, amended 2026-10-15 (Section 2.1 gates)
- **Decision:** `Gate n` has constructors `nor (u v w)` and `purify (u v w)`
  for Definition 1, and `copy (u v)`, `not (u v)`, `or (u v w)`,
  `and (u v w)`, `nand (u v w)` for Section 2.1 (D3, D12); an instance holds
  `gates : Finset (Gate n)`.
- **Paper reference:** DFHM24, Definition 1 (`g = (T, u, v, w)`, "a set G of
  gate-constraints").
- **Encoding:** the type `T` is the constructor; the node names `u`, `v`, `w`
  and their roles (NOR: inputs `u`, `v`, output `w`; PURIFY: input `u`,
  outputs `v`, `w`) follow the paper. `Gate.outputs` lists the output nodes.
  `Gate.type : Gate n → GateType` labels a gate for gate sets (D3); the
  semantics still match on the gate itself. `GateType` repeats the seven
  names, but `Gate.type` is an exhaustive match, so a gate without a label
  does not compile.
- **Rejected:** a structure `(T, u, v, w)` with a `GateType` field
  (literal, but the semantics would match on a field instead of the gate,
  and COPY and NOT have only two nodes);
  role names `in₁ in₂ out` and `input out₁ out₂` (self-explaining, but the
  side-by-side would need a renaming); `List (Gate n)` (order and duplicates
  have no meaning in the paper).
- **Why:** usual Lean style for tagged data; a variant gate (Corollary 2.2)
  is one more constructor.

## D10. The instance conditions are proof fields of `Instance`

- **Question:** Where do the conditions on a valid instance live?
- **Date:** 2026-10-13, amended 2026-10-15 (`allowed`)
- **Decision:** `Instance S n` is a structure with `gates`, `allowed : ∀ g ∈
  gates, g.type ∈ S`, `distinct : ∀ g ∈ gates, g.Distinct` and
  `output_unique : OutputUnique gates`, where
  `OutputUnique G := ∀ i, ∃! g, g ∈ G ∧ i ∈ g.outputs`.
- **Paper reference:** DFHM24, Definition 1 ("u, v, w ∈ V are distinct
  nodes", "each node is the output of exactly one gate"); Remark 2 (allowing
  `u = v` changes the definition); Corollary 2.2 for the gate set.
- **Encoding:** `∃!` copies "exactly one". A `Decidable` instance proves it
  equivalent to "the number of gates with output `i` is 1", so `decide`
  checks instances. Distinctness is a predicate on gates, required by the
  instance, not built into `Gate`. The node variable is `i`, because `x`
  names the assignment throughout, as in the paper.
- **Rejected:** a separate `Instance.IsValid` predicate (every later
  definition would have to remember it); the count as the definition (one
  step away from the paper's wording); distinctness inside each gate
  constructor (every gate in a test would need a proof); dropping
  distinctness (Remark 2; and `PURIFY(u → v, v)` would force a pure output on
  garbage input, a stronger gate); a function from nodes to their defining
  gate (PURIFY defines two nodes, so the function needs its own consistency
  condition).
- **Why:** an invalid instance cannot be built. "At most one" is needed for
  totality: `Tests.doubleOutput`, where a node is the output of two gates,
  has no satisfying assignment. "Exactly one" is the shape the paper's
  reductions use: the GCircuit definition (Section 4.1) has the same
  condition, and the game reductions (Section 4.2) treat each node as a
  player governed by its one gate.

## D11. Gate semantics are the paper's implications, PURIFY unconditional

- **Question:** How are the gate constraints written?
- **Date:** by 2026-10-13, amended 2026-10-15 (Section 2.1 gates)
- **Decision:** `Gate.Satisfied g x` is the conjunction of the paper's
  clauses for the gate's type, written as in the paper's left column.
- **Paper reference:** DFHM24, Definition 1, gate constraints for NOR and
  PURIFY; Section 2.1 for COPY, NOT, OR, AND, NAND, which follow the same
  rule.
- **Encoding:** NOR: `x u = 0 ∧ x v = 0 → x w = 1` and `x u = 1 ∨ x v = 1 →
  x w = 0`. PURIFY: `(x v).IsPure ∨ (x w).IsPure` and `(x u).IsPure → x v =
  x u ∧ x w = x u`. Cases no implication names leave the output free.
- **Rejected:** the truth tables of the right column as a `match` (more
  cases, a forgotten row goes unnoticed); PURIFY's first clause guarded by
  `x u = ⊥` (equivalent, proved in the tests, but not the paper's wording).
- **Why:** one Lean clause per paper clause for the side-by-side check. The
  must-fail tests MF1 and MF2 fail when either of the two relaxations of
  Appendix A.1 is applied to these definitions, and MF3 fails when OR, AND
  or NAND is relaxed the same way.

## D12. COPY and NOT are gates on two nodes

- **Question:** How many nodes do COPY and NOT have, and must they differ?
- **Date:** 2026-10-15
- **Decision:** `copy (u v)` and `not (u v)` with input `u` and output `v`;
  `outputs` is `{v}` and `Distinct` is `u ≠ v`.
- **Paper reference:** DFHM24, Section 2.1 (`g = (T, u, v)` for COPY and
  NOT); Definition 1 ("u, v, w ∈ V are distinct nodes").
- **Encoding:** two constructor arguments instead of three, the node names
  as in the paper. `u ≠ v` is our reading: the paper requires distinct nodes
  in Definition 1, and Section 2.1 defines the further gates without
  restating it. Remark 2 treats distinct NOR/NAND inputs as part of the
  definition, which supports carrying the requirement over to every gate.
- **Rejected:** three nodes with an unused `w` (not in the paper, and `w`
  would need a dummy node that is the output of no gate); NOT as
  `NOR(u, u → v)` (Remark 2: repeated inputs change the definition, and D10
  requires distinct nodes); allowing `u = v` for COPY and NOT.
- **Why:** literal match with the paper's `(T, u, v)`. With `u = v`, NOT
  would force `x[u] = ⊥` and COPY would constrain nothing; a gate that pins
  a node to garbage is not among the paper's gates. To confirm with the
  supervisor.

## D13. Separate circuit types: Pure-Circuit constraints, CSLib circuits for End-of-Line (proposed)

- **Question:** Do the three canonical problems share one circuit type?
- **Date:** 2026-10-15
- **Options:** (a) one core, generic in value domain and gate set, used by
  all three; (b) a separate type per problem; (c) the constraint model of
  D2 for Pure-Circuit and CSLib's `Cslib.Circuits.Circuit` for End-of-Line
  and Localopt.
- **Decision:** (c), proposed (2026-10-27, to confirm with the
  supervisor on 2026-10-28). Pure-Circuit keeps the constraint type of D2;
  End-of-Line's `S` and `P` are `Cslib.Circuits.Circuit` over the Boolean
  signature (D19); Localopt is expected to follow End-of-Line.
- **Paper reference:** DFHM24, Definition 1 (constraints on a possibly
  cyclic graph over `{0, 1, ⊥}`, solved by an assignment); Pap94 and DGP05
  Section 3, p. 3 (End-of-Line's `S` and `P` as Boolean circuits that are
  evaluated); FGHS (arXiv:2011.01929) Definition 2 (Localopt's circuits).
- **Why:** with (b), three circuit types drift apart and every reduction
  between the problems translates between them. Against (a): a CSLib
  `Circuit` is an acyclic straight-line program that is evaluated
  (`Circuit.eval`, `Program.trace`); a Pure-Circuit instance is a set of
  constraints on a possibly cyclic graph, solved by an assignment. One type
  for both would either forbid Pure-Circuit's cycles or give End-of-Line a
  circuit it cannot evaluate. Reductions between the two problems translate
  anyway, because the objects differ in the papers too (DFHM24 Definition 1
  versus DGP09 "two circuits S and P"). With (c), End-of-Line reuses CSLib's
  evaluation, composition (`Circuit.comp`, `Circuit.append`) and
  completeness of the basis instead of a second circuit library.
- **History:** until 2026-10-27 OPEN with (a) proposed.

## D14. Classes are reduction closures of their canonical problems (proposed)

- **Question:** How are PPAD and PLS defined?
- **Date:** 2026-10-15
- **Decision:** one generic construction, the closure of a problem under
  the library's reductions, gives PPAD from End-of-Line and PLS from
  Localopt.
- **Paper reference:** Pap94 (PPAD); FGHS Section 3.1 ("the set of all
  TFNP problems that reduce to the problem Localopt").
- **Rejected:** one bespoke definition per class (repeats the construction,
  and the classes could differ in how membership is stated); PLS through the
  three algorithms of Johnson, Papadimitriou and Yannakakis 1988 (equivalent,
  but a second shape next to PPAD's).
- **Why:** if PLS does not fit the construction PPAD used, the abstraction
  is wrong, and that shows early.
- **Status 2026-11-24:** decided by the author for PPAD: the class is
  the closure of the library's own End-of-Line (DGP09, D15). Cost:
  cslib-frontier defines its own `PPAD` from a different End-of-Line (no
  promise, isolated vertices are not solutions), so the two are distinct
  objects in Lean. The library's End-of-Line reduces to theirs (test of
  2026-11-13); the reverse reduction is untested and deferred.

## D15. One variant per problem, cited by page

- **Question:** Which variant of each canonical problem does the library define?
- **Date:** 2026-10-15
- **Decision:** each canonical problem has exactly one Lean definition,
  following one paper's variant, cited with section and page. Other
  variants (for example whether `0^n` must be a source or counts as a
  solution when it is not) are separate definitions related by reductions,
  if needed at all.
  End-of-Line (2026-10-27, to confirm 2026-10-28): DGP09, SIAM J. Comput.
  39(1), Section 3.1, p. 202 (the same text as DGP05, ECCC TR05-115,
  Section 3, p. 3). Rejected for End-of-Line: Pap94 Section 2, p. 506
  (a machine returning a (predecessor, successor) pair, solutions are
  degree-one vertices; further from circuits); FGHS Definition 1, p. 13
  (the same definition on `[2^n]` numbered from 1; an encoding, not a
  different reading); "sinks only", which defines PPADS, not PPAD (DGP09
  p. 202).
- **Rejected:** a definition that merges variants, or one that follows no
  single text.
- **Why:** the variants that define the same class are still different
  Lean definitions, and the side-by-side check (`CHECKING.md`) needs one
  text to compare with. (Not every variant defines the same class: sinks
  only gives PPADS.) DGP09 is the formulation later papers use (FGHS copies
  it), and its solution condition is checked by two circuit evaluations.

## D16. End-of-Line vertices are `Fin n → Bool`

- **Question:** What is the vertex set of an End-of-Line instance?
- **Date:** 2026-10-27
- **Decision:** `EndOfLine.Vertex n := Fin n → Bool`, the paper's `{0, 1}^n`,
  with `EndOfLine.zeros : Vertex n := fun _ => false` for `0^n`.
- **Paper reference:** DGP09, Section 3.1, p. 202 ("each with n input bits
  and n output bits", "x ∈ {0,1}^n").
- **Encoding:** the input and output type of a CSLib `Circuit σ n n` under an
  interpretation in `Bool` is `Fin n → Bool`, so `S.eval` and `P.eval` act on
  vertices without conversion. `DecidableEq` and `Fintype` are inherited;
  `2^n` appears only as `Fintype.card (Vertex n)` in the totality argument,
  never in the definition.
- **Rejected:** `BitVec n` (readable literals, but every circuit call needs a
  conversion in both directions); `Fin (2^n)` (FGHS's `[2^n]`, a numbering
  the paper does not use, and again a conversion to bits).
- **Why:** the composite `P(S(x))` forces one type for the output of `S`, the
  input of `P` and the vertices; taking the circuits' own type makes the
  side-by-side table literal.

## D17. The End-of-Line solution condition is the paper's formula, on functions

- **Question:** Where and how is "x is a solution" written?
- **Date:** 2026-10-27
- **Decision:** two layers. `EndOfLine.IsSolution (S P : Vertex n → Vertex n)
  (x : Vertex n) : Prop := P (S x) ≠ x ∨ (S (P x) ≠ x ∧ x ≠ zeros)` is stated
  on plain functions, as the paper writes it. `Instance.IsSolution` applies
  it to `S.eval` and `P.eval`. The graph reading is defined alongside, not
  instead: `Edge S P x y := S x = y ∧ P y = x`, `IsSink`, `IsSource`, and
  the bridge `IsSolution S P x ↔ IsSink S P x ∨ (IsSource S P x ∧ x ≠ zeros)`
  is a statement in `Results/` (D6 style: stated, proved when asked).
- **Paper reference:** DGP09, Section 3.1, p. 202: the definition ("find an
  input x such that P(S(x)) ≠ x or S(P(x)) ≠ x ≠ 0^n") and the next
  paragraph ("Intuitively ... an edge from x to y whenever both y = S(x) and
  x = P(y)"; "We seek either a sink, or a source other than 0^n").
- **Rejected:** the condition written only inside `Instance` on the circuit
  evaluations (every hand example and the totality argument would then need
  CSLib circuits computing the example tables); defining a solution as "sink
  or source ≠ 0^n" with the formula as a theorem (reads well, but puts the
  paper's definition one unproved theorem away from the Lean definition).
- **Why:** the formula is the paper's definition, so the side-by-side table
  has no divergence row; the edge vocabulary is what the walkthrough uses to
  explain it; the function layer is where examples are checked by `decide`
  and where reductions argue about what their circuits compute. `≠ 0^n`
  stays in the second clause: the instance condition (D18) makes `0^n` a
  source in every instance, so without it `0^n` would always be a solution.

## D18. The condition on `0^n` is a proof field of `Instance` (proposed)

- **Question:** How is "such that P(0^n) = 0^n ≠ S(0^n)" enforced?
- **Date:** 2026-10-27, to confirm with the supervisor on 2026-10-28
- **Decision:** `Instance n` has a field `source : P.eval i zeros = zeros ∧
  S.eval i zeros ≠ zeros` (with `i` the Boolean interpretation), in the
  style of D10.
- **Paper reference:** DGP09, Section 3.1, p. 202 ("such that
  P(0^n) = 0^n ≠ S(0^n)").
- **Rejected:** no field, with a third clause making `0^n` a solution when
  the condition fails ("violations count as solutions"; every pair of
  circuits becomes an instance, but the clause is not in DGP09's text and
  needs a source of its own); enforcing the condition by a circuit
  construction wrapping any pair `(S, P)` (FGHS p. 13, "can be enforced
  syntactically"; a construction with a correctness proof before the first
  instance exists).
- **Why:** it is the paper's "such that", an invalid instance cannot be
  built, and totality is a clean theorem over all instances. The price is
  that a reduction to End-of-Line must produce the proof, which is two
  circuit evaluations. If the TFNP layer later requires every string to be
  an instance, the switch to the rejected first option is local to this
  entry and to `Instance`.

## D19. End-of-Line circuits are CSLib Boolean circuits, `n` a type parameter

- **Question:** What are `S` and `P`, and where does the definition live?
- **Date:** 2026-10-27
- **Decision:** `S P : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature
  n n`, evaluated with `Cslib.Circuits.Boolean.interpretation` (constants,
  NOT, AND, OR). `Instance n` is indexed by `n : ℕ` as in D8. The definitions
  live in `TfnpLean/PPAD.lean`, namespace `TfnpLean.EndOfLine`, next to the
  planned PPAD (D14), which waits on reductions and D5.
- **Paper reference:** DGP09, Section 3.1, p. 202 ("two circuits S and P");
  the basis is not fixed there. Arora and Barak, Section 6.1 (the standard
  Boolean circuit model, which CSLib cites).
- **Rejected:** a generic signature `σ` with an interpretation in `Bool` as a
  parameter of `Instance` (generality without a use); `n` as a field (the
  vertex type depends on it); a separate `EndOfLine.lean` (the plan keeps
  End-of-Line and PPAD together; split when PPAD arrives if the file grows).
- **Why:** the basis does not change which `x` are solutions (D17 depends
  only on the functions computed), and it is complete, so every function on
  `n` bits has a circuit; a change of complete basis changes sizes by a
  constant factor, which the polynomial-time layer (D5) tolerates. Not a
  divergence from the paper, but a choice, so it is logged.
- **Status (2026-11-12):** the placement in `TfnpLean/PPAD.lean` is
  superseded by D22; the encoding stands.

## D20. `PPAD.lean` imports what End-of-Line uses, not the frame

- **Question:** What does `TfnpLean/PPAD.lean` import while it defines only
  End-of-Line?
- **Date:** 2026-11-10
- **Decision:** `Mathlib.Data.Fintype.Pi` and
  `Cslib.Computability.Circuit.Boolean.Basic`. The import of
  `TfnpLean.Reduction` is removed until PPAD itself is defined in this file
  (D14).
- **Paper reference:** none; an engineering decision.
- **Rejected:** keeping `TfnpLean.Reduction` as the only library import.
  `Reduction`, `SearchProblem`, `PolyTime` and `TFNP` have no declarations
  yet, and the file compiled only because that import chain reaches
  `TfnpLean.PureCircuit` and its Mathlib imports: `IsSink` and `IsSource`
  quantify over all vertices, and their `Decidable` instances need
  `Fintype (Fin n → Bool)`. Keeping both imports: an unused import hides
  the next accident of the same kind.
- **Why:** End-of-Line should not depend on Pure-Circuit. The definitions
  did not change; `TfnpLean.Tests.EndOfLine` now builds without
  Pure-Circuit. The import returns with the PPAD definition.
- **Status (2026-11-12):** the file is now `TfnpLean/EndOfLine.lean` (D22)
  with the same two imports; `TfnpLean/PPAD.lean` does not exist until the
  class is defined.

## D21. End-of-Line sanity statements, and totality through a sink

- **Question:** Which statements about End-of-Line does the library carry,
  and how is totality proved?
- **Date:** 2026-11-10
- **Decision:** `TfnpLean/Results/EndOfLineTotal.lean` states and proves, on
  the function layer of D17: out-degree and in-degree at most one; `x` is a
  sink iff `P (S x) ≠ x` and a source iff `S (P x) ≠ x`; the bridge of D17;
  a sink exists whenever `P(0^n) = 0^n ≠ S(0^n)`. On instances: `0^n` is a
  source, every instance has a solution, and there is no instance on zero
  bits. Totality is derived from the existence of a sink.
- **Paper reference:** DGP09, Section 3.1, p. 202 (the intuition paragraph:
  the edges, degrees at most one, "at least one source, namely 0^n, so
  there must be a sink", and the remark that insisting on a sink gives
  PPADS); Pap94, Section 2.
- **Rejected:** proving totality by following the path from `0^n` (the
  paper's wording; needs an iteration and a no-repeat argument in Lean);
  stating totality only for instances (the function statement is what a
  reduction into End-of-Line can use).
- **Why:** these are the sentences of the paper that follow from the
  definition, so proving them tests the definition (`docs/CHECKING.md`,
  sanity theorems). The proof by counting is short: without a sink `P` is a
  left inverse of `S`, so `S` is injective, hence surjective on a finite
  type, and something maps to `0^n`, against the condition on `0^n`. It
  never uses the second clause, which makes the PPADS remark visible in the
  library. The statement proved is the paper's; only the argument differs.

## D22. One module per problem, classes separate, no empty modules

- **Question:** Where do End-of-Line and PPAD live, and what does the
  module tree contain before a layer is written?
- **Date:** 2026-11-10
- **Decision:** End-of-Line moves from `TfnpLean/PPAD.lean` to
  `TfnpLean/EndOfLine.lean` (namespace `TfnpLean.EndOfLine`, unchanged).
  `TfnpLean/PPAD.lean` will hold only the class and imports the frame and
  `TfnpLean.EndOfLine`. Problem modules depend on Mathlib and CSLib only;
  the frame imports no problem. The ten modules that held a module
  docstring and no declaration are removed; their text is in
  `docs/PLANNED.md`, and a module is created when its first declaration
  exists.
- **Paper reference:** none; an engineering decision.
- **Supersedes:** the placement in D19 ("the definitions live in
  `TfnpLean/PPAD.lean` ... split when PPAD arrives if the file grows").
  The definitions and their encoding (D16 to D19) are unchanged.
- **Rejected:** keeping End-of-Line in `PPAD.lean` until PPAD is written
  (a module named after a class it does not define; and once the class is
  added, the problem depends on reductions and polynomial time, unlike
  Pure-Circuit); keeping the docstring-only modules (the import graph then
  shows dependencies that no code has, such as the frame on Pure-Circuit,
  and End-of-Line compiled through one of them by accident, D20).
- **Why:** a frozen file is pinned by its path, so the rename has to come
  before the first freeze. One rule for all problems: a problem is a brick
  that needs no frame.

## D23. StrongSperner points are `Fin N → Fin M`, signs are booleans

- **Question:** How are the grid `[M]^N` and the labels `{-1,+1}^N` of
  StrongSperner represented?
- **Date:** 2026-11-24. The definition was added clause by clause (see the
  commit history); every clause, both hand examples and the must-fail
  cases were worked by the author before Lean ran them.
- **Decision:** A point is `Point N M := Fin N → Fin M`. A label is
  `Label N := Fin N → Bool`, with `true` for `+1` and `false` for `-1`. A
  labelling is `Labelling N M := Point N M → Label N`. The boundary
  conditions are predicates on a labelling (`BoundaryLow`, `BoundaryHigh`).
  A candidate solution is `Candidate N M := Fin N → Point N M`, a list of
  `N` points with no distinctness demanded (the paper: "there is no
  requirement on them being distinct", p. 10). The distance condition is
  `Close xs := ∀ j k i, (xs j i).val ≤ (xs k i).val + 1`: every coordinate
  of every two points differs by at most `1`, written without subtraction
  because both orders of `j`, `k` occur. The cover condition is
  `Cover lam xs := ∀ i l, ∃ j, lam (xs j) i = l`, the paper's "i.e."
  clause: every sign occurs in every coordinate, not every one of the
  `2^N` labels.
- **Paper reference:** [DFHM24, Section 3.1, Definition 2, p. 10].
- **Divergence from the paper text:** coordinate values are `0, ..., M - 1`
  where the paper has `1, ..., M` (the paper's `x_i = 1` is `x i = 0`, its
  `x_i = M` is `x i = M - 1`); coordinates are numbered `0, ..., N - 1`;
  signs are booleans.
- **Rejected:** a subtype of `ℕ` with the bounds `1 ≤ k ≤ M` (matches the
  text, but every point carries two proofs and tests get heavier); signs as
  the units of `ℤ` (reads `1` and `-1` as in the paper and makes the
  opposite label a negation, but a circuit outputs bits, so booleans need
  no conversion later).
- **Why:** the same indexing convention as the nodes of Pure-Circuit (D8)
  and the vertices of End-of-Line (D16).
- **Decided by the author, 2026-11-24:** (1) An instance holds the
  labelling as a function. The paper gives it by a Boolean circuit and
  leaves open how a point is encoded in bits; that encoding is what
  separates the problem with `N = 2` and large `M` (binary) from the
  problem with large `N` and small `M` (unary) [DFHM24, Remark 3], so it is
  added with the layer that defines input size, and one definition serves
  both. Rejected: a CSLib circuit with binary coordinates now (fixes the
  `N = 2` flavour, a second definition would be needed). Cost: until that
  layer exists an `Instance` is not yet the paper's instance, and it looks
  different from End-of-Line, which has circuits. (2) The boundary
  conditions are proof fields of `Instance`, as in D18. Rejected: a promise
  outside the instance. The solution condition is
  `Instance.IsSolution I xs := Close xs ∧ Cover I.lam xs`.

## D24. Search problems and reductions are the library's own (definition in progress)

- **Question:** Does the library take its reduction from cslib-frontier
  (`SearchReducible`) or define it?
- **Date:** 2026-12-03
- **Decision (author):** the library defines search problems and
  reductions itself, following [DGP09, Section 3.1, pp. 201 to 202].
  cslib-frontier is used for polynomial time only (D5). The logical core
  (`TfnpLean.SearchProblem`, `TfnpLean.Reduction`) does not import it; the
  running-time conditions are a layer on top.
- **Paper reference:** DGP09, Section 3.1, pp. 201 to 202.
- **Rejected:** cslib-frontier's `SearchReducible`. It is a statement that
  maps exist, not an object carrying them, so a concrete reduction cannot
  be run on a small instance; its solutions are bit strings, while the
  library's problems have typed solutions; and it would make a moving
  upstream definition a foundation of every result.
- **Why:** the library should be as self-contained as possible, and its
  checking method (examples and must-fail cases on concrete objects) needs
  the maps.
- **Cost:** identity and composition are proved here; cslib-frontier's
  results about its own problems do not apply without a bridge theorem.
- **Encoding, as clauses land:**
  - `SearchProblem`: a type of inputs, for each input a type of
    candidates (D25), and the relation `IsSolution x y` for the paper's
    `y ∈ S_x`. Divergence from
    the paper text: inputs and solutions are types, not strings over an
    alphabet; the strings, the length bound `|x|^k` and the
    polynomial-time decidability of `y ∈ S_x` come with the running-time
    layer.
  - `SearchProblem.IsTotal`: `∀ x, ∃ y, A.IsSolution x y`, the paper's
    "`S_x ≠ ∅` for all `x ∈ I_S`". No divergence.
  - `Reduction`, the pair: `f : A.Instance → B.Instance` and
    `g : (x : A.Instance) → B.Solution (f x) → A.Solution x` (D25). Divergence from [DGP09],
    decided by the author: the back-map receives the original input next
    to the solution, where [DGP09] writes `g(y)`. This is the form of
    [Pap94, Section 2] ("`g (x, y)` is a legal output of problem `A` on
    input `x`") and of [JPY88] ("`g` maps (solution of `f(x)`, `x`) pairs
    to solutions of `x`"). It contains the [DGP09] form (a back-map that
    ignores the input), and back-maps that look a position up in the
    input cannot be written without it. Cost: reducibility with this
    back-map is at least as wide as with `g(y)`, so a class defined as a
    reduction closure is at least as large.
  - `Reduction.correct`: `∀ x y, B.IsSolution (f x) y → A.IsSolution x (g x y)`,
    the paper's "for every `y ∈ T_f(x)`, `g(y) ∈ S_x`", with `g x y` for
    `g(y)` as above. No further divergence.
  - Test M1 (2026-12-04, `TfnpLean/Tests/Reduction.lean`): the pair
    `f x = x`, `g x y = y` from FIRSTMAX to MAXINDEX is not a reduction;
    on `[3, 7, 7]` the solution `3` of `f x` is mapped to a non-solution.
    With "there is a `y`" in place of "every `y`" the pair would pass, by
    `y = 2`. Positions count from `1`, as in the hand calculation.
  - `Reduction.refl` and `Reduction.trans` (2026-12-07): the identity is
    `f x = x`, `g x y = y`; the composite of `r` from `A` to `B` and `s`
    from `B` to `C` is `f x = s.f (r.f x)`,
    `g x z = r.g x (s.g (r.f x) z)`. Because the back-map sees the input,
    the back-map of `s` is given `r.f x`, the input of `B` that `r`
    produced, not `x`. Maps written by the author by hand first.
  - `Reduction.nonempty_of_isTotal` (2026-12-07,
    `TfnpLean/Results/ReductionUntimed.lean`): if `A` is total and `B` has
    an input, a reduction from `A` to `B` exists (`f` constant, `g`
    returns a solution of `x` and ignores `y`). Consequence: classes,
    hardness and every "reduces to" statement of the library are stated
    with the running-time layer, never with the bare `Reduction`; a bare
    `Reduction` is of interest only as an explicit pair of maps.

## D25. The candidates of a search problem depend on the input

- **Question:** `EndOfLine.Instance n`, `StrongSperner.Instance N M` and
  `PureCircuit.Instance S n` are defined for a fixed size, and their
  candidates (`Vertex n`, `Candidate N M`, `Fin n → Value`) have that size
  in the type. A search problem has inputs of every size. What is its type
  of candidates?
- **Date:** 2026-12-07, amended 2026-12-07 (sizes of a StrongSperner input, D32)
- **Decision (author):** `SearchProblem.Solution : Instance → Type`. An
  input of a problem is a size together with an instance of that size
  (`Σ n, EndOfLine.Instance n`), and its candidates are the candidates of
  that size. The back-map of a reduction becomes
  `g : (x : A.Instance) → B.Solution (f x) → A.Solution x`.
- **Paper reference:** DGP09, Section 3.1, p. 201. Divergence: in the
  paper all solutions are strings and a string of the wrong length is not
  in `S_x`; here a candidate of the wrong size cannot be written down.
- **Rejected:** (a) one type of candidates with the size bundled in
  (`Σ m, Vertex m`, a solution only if `m = n`). It is the paper's
  wording and leaves `SearchProblem` unchanged, but every back-map needs a
  size test, a cast and a value for the wrong-size case. (b) One search
  problem per size: input size would be constant and polynomial time
  would mean nothing.
- **Why:** a test on one size-changing reduction in both shapes
  (2026-12-07): with dependent candidates the back-map and its
  correctness proof are one line each; with the size bundled the back-map
  carries the size test and a junk value. The back-map already sees the
  input (D24); with dependent candidates that is forced by the types.
- **Cost:** a second divergence from the paper's text in `SearchProblem`;
  the signature of `Reduction` changes after its first hand check
  (2026-12-04), the correctness clause keeps its shape. Not tested: the
  encoding of dependent candidates as strings for the running-time layer.
- **Encoding:** `TfnpLean/Problems.lean`: `EndOfLine.problem`,
  `StrongSperner.problem`, `PureCircuit.problem S`, and
  `EndOfLine.problem_isTotal` from the totality theorem of D21. `N` and
  `M` are both part of a StrongSperner input; the two regimes of
  [DFHM24, Remark 3] differ in how input size is counted, which belongs to
  the running-time layer.

## D26. Corollary 2.2, NOR by OR and NOT: one helper node per node

- **Question:** [DFHM24, Corollary 2.2] replaces every NOR gate by an OR
  gate and a NOT gate, which needs one new node per NOR gate. How are the
  new nodes numbered?
- **Date:** 2026-12-07
- **Decision (author):** the rewritten instance has `n + n` nodes. Node
  `i` is the original node `i` (`old i`), node `n + i` is its helper
  (`helper i`). `NOR(u, v → w)` becomes `OR(u, v → helper w)` and
  `NOT(helper w → w)`. `PURIFY(u → v, w)` is kept, and the helpers of its
  outputs get the filler gates `NOT(v → helper v)` and
  `NOT(w → helper w)`.
- **Paper reference:** DFHM24, Corollary 2.2 and its proof, p. 9. The
  paper says "first using an OR gate and then a NOT gate" and does not
  number the nodes. Divergence: the filler gates are not in the paper.
- **Rejected:** exactly one new node per NOR gate (`n` plus the number of
  NOR gates). It is the construction as drawn by hand, but the gates are a
  set, and numbering the NOR gates needs an enumeration of that set.
- **Why:** every node has to be the output of exactly one gate
  (Definition 1), so an unused helper needs a gate. A filler gate
  constrains its helper only: no solution on the original nodes is lost or
  added. The instance stays of linear size.
- **Direction:** the reduction goes from `{NOR, PURIFY}` to
  `{PURIFY, NOT, OR}`. It carries hardness to the variant. Membership of
  the variant needs the opposite direction and is not in the proof of the
  corollary.
- **Encoding:** `TfnpLean/Results/PureCircuitVariants.lean`:
  `Gate.replaceNor`, `Instance.replaceNor`, `Gate.nor_of_or_not`,
  `norToPurifyNotOr`. Tests on the three-node instance in
  `TfnpLean/Tests/PureCircuitVariants.lean`, with a mutation (AND in place
  of OR).
- **Open:** the other gate sets of the corollary (NAND; NOT with AND).

## D27. The running-time layer: encodings are part of the problem

- **Question:** `SearchProblem` and `Reduction` are stated on types
  (D24, D25). Polynomial time is measured on bit strings (D5). Where do
  the strings come from, and how is "the back-map is polynomial-time
  computable" said when the type of its argument depends on the input?
- **Date:** 2026-12-07
- **Decision (author, 2026-12-07, on a proposal written as a draft):**
  - `EncodedProblem` extends `SearchProblem` by `encInstance`, an
    injective map from inputs to bit strings, and `encSolution x`, an
    injective map from the candidates of `x` to bit strings. The length of
    `encInstance x` is the input size.
  - `PolyTimeReduction A B` extends `Reduction` by: `f` is
    `ComputableInPolyTime` on the encoded inputs, and there is a
    polynomial-time `g'` on pairs of an input and a bit string with
    `g' (x, enc y) = enc (g x y)`. On strings that encode no candidate
    `g'` is free.
  - `FNP`: solutions are short (`PolyBalanced`) and checkable
    (`PolyVerifiable`), the two cost conditions of [DGP09, p. 201].
    `TFNP`: `FNP` and total.
  - `classOf C`: the problems of `TFNP` that reduce to `C`; `Hard`,
    `Complete`. `PPAD := classOf EndOfLine.encoded` (D14).
  - End-of-Line is encoded as the number of bits in unary and the codes
    of the two circuits (`EndOfLine.encCode`, written out in the library
    since 2026-12-07; the same words as cslib-frontier's `encEndOfLine`);
    a vertex as its list of bits.
- **Paper reference:** DGP09, Section 3.1, pp. 201 to 202. Divergences:
  the paper's `S_x ⊆ Σ^{|x|^k}` is read as "length at most a polynomial";
  the paper's problems are sets of strings, here the strings are the
  images of the encodings.
- **Alternative:** the encoding as a parameter of every statement, as in
  cslib-frontier (`FNP enc`, `PPAD enc`). One problem can then be studied
  under several encodings, at the price of an encoding argument in every
  statement.
- **Why:** with another encoding a problem has another
  input size and is another problem (StrongSperner with `M` in unary or
  in binary); making the encoding part of the problem says so, and
  statements read `ReducesTo A B`.
- **Cost and open points:**
  - The encoding of End-of-Line uses cslib-frontier's circuit codes. That
    is more than "polynomial time only" (D24) from that library.
  - cslib-frontier's `SearchReducible` asks in addition that `f` maps
    inputs with a solution to inputs with a solution. [DGP09] does not,
    and neither does `PolyTimeReduction`; for total problems the two
    agree.
  - `ComputableInPolyTime` is not yet hand-checked by the author (D5).
  - Encodings: Pure-Circuit D28, StrongSperner D29. StrongSperner
    needs the labelling as a circuit (D23), and the choice of how `N` and
    `M` are written down decides which regime of [DFHM24, Remark 3] an
    instance belongs to.
  - That End-of-Line is in `FNP` is not proved; `EndOfLine.complete_PPAD`
    takes it as a hypothesis.
  - No tests yet for the classes; the first reduction with running time
    and its tests are D28.
  - From cslib-frontier the library imports the machine modules
    (polynomial time, encoders and their rules) and the circuit codes,
    and none of its problems, reductions or classes (author, 2026-12-07:
    as little of it as sensibly possible).

## D28. Pure-Circuit is written down as a list of gates

- **Question:** An input of Pure-Circuit is a set of gates
  (`PureCircuit.Instance`, frozen). A bit string has an order. What is
  the input that is written down, and how are gates and values written?
- **Date:** 2026-12-07
- **Decision (author, 2026-12-07):** the input is a number of nodes `n`
  and a list of gates (`ListInstance`), valid if the set of its gates is
  an instance. The same gates in another order are another input with
  the same solutions. Chosen by the author's defaults, on a proposal: a
  gate is four numbers in unary (type number, `u`, `v`, `w`; `0` in the
  last place for COPY and NOT), an assignment is two bits per node.
- **Paper reference:** DFHM24, Definition 1. The paper does not say how
  an instance is written down.
- **Alternative:** one input per set, its gates in a fixed sorted order.
  Every reduction would then have to output sorted lists and prove that
  in polynomial time.
- **Why:** a reduction rewrites the list gate by gate, and for maps over
  lists cslib-frontier has rules, so the running time of the first case
  of Corollary 2.2 is one line (`rawRewrite_polyTime`). Unary costs
  nothing: every node is the output of a gate, so an input on `n` nodes
  has at least `n / 2` gates.
- **Cost:** two inputs for one circuit; `listToSet` and `setToList` say
  that the problem on lists and the problem on sets reduce to each other
  with the identity as back-map (without running time: a set has no
  canonical order to compute).
- **Checked by:** `Tests/PureCircuitEncoded.lean`, the three-node instance
  written down by hand. Not yet read by the author.

## D29. StrongSperner is written down as a circuit, in two ways

- **Question:** `StrongSperner.Instance` (frozen, D23) has the labelling
  as a function. The paper's input is "a Boolean circuit computing a
  labeling" [DFHM24, Definition 2, p. 10], and a function on `[M]^N` has
  no short description. What is written down, and how do `N` and `M`
  count towards the input size?
- **Date:** 2026-12-07, amended 2026-12-07 (sizes of a StrongSperner input, D32)
- **Decision (author, 2026-12-07, on a proposal written as a draft,
  accepted on its summary):**
  1. `CircuitInstance N M`: a circuit with `N * width M` inputs and `N`
     outputs whose labelling satisfies both boundary conditions. The
     labelling is the output of the circuit on the bits of a point. The
     frozen definition is untouched; `toInstance` maps onto it.
  2. `width M` is the least `b` with `M ≤ 2 ^ b`. Bit `j`, lowest first,
     of coordinate `i` is input `i * width M + j`.
  3. The boundary conditions are proof fields of the input, as the
     condition on `0^n` is for End-of-Line (D18). The paper says
     "satisfying"; it does not say that the conditions can be checked.
  4. Two encoded problems on the one search problem (D27):
     `encodedBinary` with `M` in binary and `encodedUnary` with `M` in
     unary. In each the coordinates of a candidate are written as `M` is.
     `N` is in unary in both.
- **Paper reference:** DFHM24, Definition 2 and Theorem 3.1, p. 10
  ("even when `M` is only polynomially large (or equivalently, it is
  given in unary in the input)"), Remark 3 and Section 3.2, p. 11.
- **Alternatives:** (2) the width as a field of the input instead of a
  function of `M`; highest bit first. (3) every circuit is an input and
  the labelling is overwritten on the boundary, so that no promise is
  needed. (4) one encoding and a side condition `M ≤ p(|x|)` in the
  statements about small `M`.
- **Why:** (1) follows the paper and leaves the frozen definition alone.
  (2) a fixed width keeps the input free of a number that carries no
  information. (3) is the paper's wording and the End-of-Line precedent.
  (4) is D27: another way of writing down is another problem, and the
  two regimes of Remark 3 become two named problems that arrows can
  start from and end in.
- **Cost and open points:**
  - (3) makes the set of valid inputs a promise: no polynomial-time test
    is known to the library for "this circuit satisfies the boundary
    conditions". `PolyVerifiable` only speaks about valid inputs, so
    membership in `FNP` is not affected.
  - Not stated: `encodedUnary` reduces to `encodedBinary` (rewrite `M`
    and the coordinates). Not stated: totality. For `N = 1` the problem
    has no solution, in the paper's wording too: one point cannot carry
    both signs.
  - The back-map condition of D27 asks for a function on all bit
    strings. With coordinates as encoded lists of numbers a back-map has
    to decode its argument; untested.
- **Checked by:** `Tests/StrongSpernerEncoded.lean`. Not read by the
  author.

## D30. StrongSperner with `N = 2` is a problem of its own

- **Question:** `encodedBinary` (D29) contains every dimension `N`. The
  reduction from End-of-Line ends in dimension two, and the snake
  embedding starts from dimension two [DFHM24, Remark 3, p. 11]. A
  reduction *from* `encodedBinary` would have to handle every `N`. What
  is the problem between these two arrows?
- **Date:** 2026-12-07, amended 2026-12-07 (sizes of a StrongSperner input, D32)
- **Decision (author, 2026-12-07):** a third named problem,
  `StrongSperner.encodedTwoDim`: inputs are `M` and a circuit for a
  labelling of `[M]^2`, with `M` in binary. Chosen by the assistant's
  defaults: `N` is the literal `2` in the types and is not written down;
  candidates are written as in `encodedBinary`.
- **Paper reference:** DFHM24, Remark 3, p. 11: "End-of-Line can be
  reduced to StrongSperner with `N = 2` and exponentially large `M`".
- **Alternative:** a general restriction of an encoded problem to the
  inputs with a property (`N = 2` as a proof). The candidates would then
  have the type `Candidate N M` with `N = 2` only known by a proof, and
  every map of the two arrows would carry that proof along.
- **Why:** the two arrows build and take apart two-dimensional instances
  point by point; with the literal `2` no casts are needed.
- **Cost:** one more problem. `twoDim_reducesTo_binary` ties it to
  `encodedBinary`: it is a special case, so its hardness gives the
  hardness of `encodedBinary`.
- **Checked by:** `Tests/StrongSpernerEncoded.lean` (the square `[2]^2`).
  Not read by the author.

## D31. An unproved arrow is a theorem with `sorry`

- **Question:** Statements come first and proofs later (`CLAUDE.md`,
  rule 3: "`sorry` is allowed in statements as the work queue, never
  hidden in a definition"). `scripts/AxiomAudit.lean` failed on every
  `sorry`, in theorems too. How is an arrow stated before it is proved?
- **Date:** 2026-12-07
- **Decision (author, 2026-12-07):** the audit allows `sorryAx` in
  theorems and prints the theorems that rest on it; in every other
  declaration it still fails. A reduction is an object with data, so an
  unproved arrow is stated as the theorem `ReducesTo A B` with `sorry`,
  and the `PolyTimeReduction` is defined when its proofs exist.
- **Why:** the audit now does what its docstring and rule 3 already said.
  A definition built from an unproved theorem still fails, so no `sorry`
  can hide in data.
- **Cost:** a theorem proved from an unproved theorem passes the audit;
  the audit lists both, and the sorry census counts the source.

## D32. StrongSperner inputs have `N ≥ 2` and `M ≥ 2`

- **Question:** Definition 2 gives no range for `N` and `M`. Read
  literally on the definitions of D23, some sizes have inputs without a
  solution: with `M = 0` and `N ≥ 1` the grid is empty, so the boundary
  conditions hold for every labelling and there is no candidate; with
  `N = 1` a candidate is one point, and one point shows one sign. (With
  `M = 1` and `N ≥ 1` there is no instance: the one coordinate value
  would need both signs. With `N = 0` the empty candidate solves the one
  instance.) Pure-Circuit is total and a reduction carries totality
  backwards (`ReducesTo.isTotal`), so on these inputs StrongSperner would
  reduce to nothing total and the reductions the library is built for
  would be false as statements. Which sizes are inputs?
- **Date:** 2026-12-07
- **Decision (author, 2026-12-07):** an input has `N ≥ 2` and `M ≥ 2`.
  Chosen by the assistant: the condition is on the input of the search
  problems (`StrongSperner.problem`, `circuitProblem`, `twoDimProblem`),
  as a subtype of the pairs "sizes and instance" (D25). The instance for
  fixed `N`, `M` (`StrongSperner.Instance`, `CircuitInstance`) is
  unchanged. For `twoDimProblem` the condition is `M ≥ 2` only.
- **Paper reference:** DFHM24, Definition 2, p. 10, states no range. The
  note after it ("the requirement that a solution should consist of
  exactly `N` points is without loss of generality") and Theorem 3.1 need
  a solution to exist, so the paper reads its definition on sizes where
  one does. This is an added condition, not a quotation.
- **Alternatives:** (a) fields `2 ≤ N`, `2 ≤ M` in the instance: the
  file of D23 is frozen and the condition is about the sizes, which only
  become part of an input in the search problem; (b) leave the problems
  as they are and state each reduction on a restricted source: every
  statement would then repeat the condition.
- **Why:** the sizes excluded are exactly the degenerate ones: `N = 0`
  (trivial), `N = 1` and `M = 0` (no solution), `M = 1` (no instance for
  `N ≥ 1`). That every input with `N ≥ 2` and `M ≥ 2` has a solution is
  the content of the Sperner-type lemma behind Definition 2; it is not
  stated or proved in the library.
- **Cost:** an input is a pair of the sizes with the instance and a
  proof, so its parts are read through one more projection. The codes of
  inputs (D29, D30) are unchanged.
- **Checked by:** `Tests/Problems.lean` (an instance with `M = 0` and no
  candidate; no instance with `N = 1` has a solution; no instance with
  `M = 1`), `Tests/StrongSpernerEncoded.lean`. Not read by the author.

## D33. End-of-Line is reduced to lines on a grid (in part proposed)

- **Question:** The hardness chain starts with "End-of-Line can be
  reduced to StrongSperner with `N = 2`" [DFHM24, Remark 3, p. 11], which
  the literature takes in two steps: from End-of-Line to a problem about
  lines drawn on a planar grid, and from there to Sperner in two
  dimensions [CD06]. What is the problem in the middle, how is the
  End-of-Line graph drawn on the grid, and where do the two circuits of
  the drawing come from?
- **Date:** 2026-12-07
- **Status:** proved in Lean (`EndOfLine.reducesTo_gridLines`, no
  `sorry`, standard axioms only). Decisions 1 and 2 are proposed by the
  assistant and are to be confirmed by the author, who has not read the
  definitions or the proof. Decision 3 was taken by the assistant and
  confirmed by the author on 2026-12-07, on the summary of its cost.
  **Supervisor review 2026-12-09:** Abheek liked `GridLines` as the middle
  problem and agreed to proceed with it (no standard name known to him;
  follows existing ideas). Code check, final name and clause (E3) remain
  to be confirmed by the author.
- **Decision 1, the target problem** (`TfnpLean/GridLines.lean`, working
  name `GridLines`): End-of-Line on the points of a `2^m` by `2^m` grid.
  Two circuits `S'`, `P'` on `m + m` bits. There is an edge `u → v` if
  (E1) `S'(u) = v` and `P'(v) = u`, (E2) `v - u` is a unit step along an
  axis, (E3) not both `S'(v) = u` and `P'(u) = v`. A solution is a leaf
  other than the origin `o`: a point with exactly one edge, counted in
  and out. An instance satisfies `P'(o) = o`, `S'(o) = e₁`,
  `P'(e₁) = o`, so `o` is a leaf and `m ≥ 1`.
  - (E3) is in the definition: no grid segment carries an edge in both
    directions. The next step, to StrongSperner in two dimensions, reads
    the graph segment by segment and needs this. The other places for it
    are a promise on the instance, or the next reduction.
  - Solutions are leaves, as in [CD06, Definition 8], and not the formula
    of End-of-Line (D17): with that formula every point without an edge
    would be a solution.
  - "No successor" is the point itself, as for End-of-Line; (E2) discards
    it.
  - A point is written as the `m` bits of its first coordinate, lowest
    first, then the `m` bits of its second coordinate. An input is
    written down as `m` in unary and the two circuit codes
    (`TfnpLean/GridLinesEncoded.lean`), as End-of-Line is (D27).
  - The equations `S'(o) = e₁` and `P'(e₁) = o` are stated as: `S'(o)`
    has the coordinates `1` and `0`, and `P'(S'(o)) = o`. This is the same
    condition and needs no name for `e₁`, which is not a point for
    `m = 0`.
- **Decision 2, the drawing** (`TfnpLean/Results/GridDrawing.lean`): an
  End-of-Line instance on `n` bits is drawn on the grid of side
  `2^(n+2)`. The vertex `z`, read as a number with its lowest bit first,
  sits at `(4z + 1, 4z + 1)`. The edge `z → z'` is an L: along the row of
  `z` to the column of `z'`, then along that column. A feeder
  `(0,0) → (1,0) → (1,1)` leads from the origin into the vertex `0`.
  Where the run of a row and the run of a column cross, each entrance is
  joined to the exit of the other run around a corner [CD06, Figure 2,
  p. 6]. The back-map drops the two lowest bits of the first coordinate.
  - The drawing is defined by two rule tables (`outRule`, `inRule`) that
    answer for one point from two questions about the lines: where does
    the row of my cell run to, and where does the column of my cell come
    from. There is no global picture in Lean that the tables are compared
    with: the tables are the definition, and correctness is proved from
    local facts about them (`GridDrawing.inDir_move`,
    `GridDrawing.exists_center_of_isSome_ne`) without following a line.
  - The lines are read on numbers, with "no edge" as "the vertex itself"
    (`EndOfLine.outLine`, `EndOfLine.innLine`). A self-loop of the
    End-of-Line graph is not drawn.
- **Decision 3, the circuits (author, 2026-12-07)**
  (`TfnpLean/Results/EndOfLineToGridLinesPolyTime.lean`): the two
  circuits of the drawing are not written down gate by gate. Each
  candidate of the drawing is shown to be a polynomial-time function of
  the code of the input and the bits of a point, and cslib-frontier's
  compilation theorem
  `Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily` turns such a
  function into circuits whose codes are polynomial-time computable from
  the code of the input. The circuits are chosen from that theorem
  (`succCircuit`, `predCircuit`).
- **Paper reference:** DFHM24, Remark 3, p. 11 (the step is cited, not
  described). CD06 (ECCC TR06-037; its numbering is used throughout, the
  journal version was not consulted): Definition 8, p. 6 (RLEAFD), Section
  4 and Figure 2, pp. 6 to 7 (the plan of the step and the crossing
  gadget), Lemma 4, p. 7. The target is not RLEAFD and the layout is not
  theirs, so nothing here is a quotation; what is taken from CD06 is the
  plan of the step and the rewiring at a crossing. The L-shaped routes
  with the vertices on the diagonal are described in the module
  documentation of cslib-frontier's `SpernerHardness.lean`; only that
  description was read, not its proof.
- **Alternatives:**
  - Target: RLEAFD as in [CD06, Definition 8], the subgraphs of one fixed
    planar grid graph. Then the layout is part of the problem, and the
    report leaves the check of its hardness proof to the reader
    [CD06, Lemma 4, p. 7].
    `GridLines` restricts the edges by two local conditions and contains
    no layout.
  - Target: no problem in the middle, End-of-Line straight to
    StrongSperner with `N = 2`. One longer proof instead of two.
  - Layout: spacing 3 as in [CD06], with the vertex `0` at the origin.
    With cells of side 4 the cell of a point is its high bits, the side of
    the grid is exactly `2^(n+2)`, and the feeder removes the case "the
    vertex `0` has no outgoing edge".
  - Circuits: built by hand from two copies each of `S` and `P` and
    wiring linear in `n`. That gives a bound on the number of gates and a
    computable forward map; it needs a library of circuit gadgets
    (comparison, addition of one, selection) and their correctness proofs,
    which does not exist here.
- **Why:** the compilation theorem replaces all gate-level work by one
  running-time argument on numbers, which `fun_prop` closes from the rule
  tables. The statement proved is the one the frame asks for (D27):
  both maps of the reduction are polynomial-time computable on codes.
- **Cost:**
  - The forward map is noncomputable (`Classical.choose` on the
    compilation theorem), so no instance of the reduction can be
    evaluated; the tests run the rule tables and the back-map, not the
    circuits.
  - No bound on the number of gates of `S'`, `P'` is stated.
  - The reduction now rests on more of cslib-frontier than polynomial
    time (D5, D24): the compilation theorem under
    `Problems/CircuitValue` and the circuit evaluator. These
    definitions are not hand-checked.
  - `GridLines` has nothing to cite for its own hardness or totality.
    Totality is not stated in Lean and is not needed for this step.
  - One more problem and a working name.
- **Checked by:** `Tests/GridLines.lean` (G1 to G4 and controls in
  `docs/CHECKING.md`), `Tests/EndOfLineToGridLines.lean` (two worked
  drawings on the 16 by 16 grid, D1 to D3). Not read by the author.

## D34. Lines on a grid to StrongSperner (`N = 2`): three-lane four-label painting (proposed)

- **Question:** How is an instance of `GridLines` on `{0, …, 2^m - 1}²`
  (D33) reduced in polynomial time to two-dimensional `StrongSperner`
  (`N = 2`, `M` in binary, labels in `{-1, +1}²`, D23, D29, D30, D32),
  replacing Chen and Deng's three-colour triangle painting [CD06, Section 5]?
- **Date:** 2026-12-09
- **Status:** proved in Lean (`TfnpLean.GridLines.reducesTo_strongSpernerTwoDim`,
  no `sorry`, standard axioms only), across
  `TfnpLean/Results/ThreeLaneLabelling.lean`,
  `TfnpLean/Results/GridLinesToStrongSperner.lean`, and
  `TfnpLean/Results/GridLinesToStrongSpernerPolyTime.lean`.
  The compilation theorem follows D33 (decision 3). The painting, side
  length, 0-indexed coordinates, and mod-4 back-map are proposed by the
  assistant; none of the files have been read or checked by the author.
- **Decision (proposed):**
  1. **Scale-4 grid embedding (`TfnpLean/Results/ThreeLaneLabelling.lean`):**
     a `GridLines` graph on `{0, …, K - 1}²` (`K = 2^m`) is painted onto
     `{0, …, 4K + 1}²` (`M = 4 · 2^m + 2`, so `StrongSperner.width M = m + 3`),
     with vertex `u = (u₁, u₂)` at `φ(u) = (4u₁ + 3, 4u₂ + 3)`. This is the
     0-indexed shift of the 1-indexed layout `{1, …, 4K + 2}²` in the
     working note so it matches frozen `StrongSperner.lean`. Each edge
     becomes a length-4 road segment, and a fixed feeder
     `(0,0),(0,1),(0,2),(0,3),(1,3),(2,3)` leads from the bottom-left
     corner into `φ(0,0) = (3,3)`.
  2. **Four-label three-lane painting:** road points get `α = (+, +)`,
     points immediately left of a road (and off the road) get
     `β = (+, -)`, points immediately right get `δ = (-, +)`, the
     remaining left wall (`x = 0`) gets `β`, the remaining bottom wall
     (`y = 0`) gets `δ`, and all other points get `γ = (-, -)`. Because
     every road point has coordinates at most `4K - 1`, `BoundaryHigh`
     holds by arithmetic alone; on `x = 0` or `y = 0`, only the feeder
     lies within distance 1, giving `BoundaryLow`.
  3. **Back-map without circuit queries
     (`TfnpLean/Results/GridLinesToStrongSperner.lean`,
     `TfnpLean/Results/GridLinesToStrongSpernerPolyTime.lean`):**
     a `StrongSperner` solution `(xs 0, xs 1)` has `ℓ∞`-distance at most
     `1` and opposite labels in both coordinates. By finite window checks
     (`decide` on the `6 × 6` corner region and `21` admissible `5 × 5`
     vertex windows), no `{β, δ}` pair occurs anywhere and an `{α, γ}`
     pair contains `φ(u)` for a leaf `u ≠ (0, 0)`. Since no two points at
     `ℓ∞`-distance `1` both satisfy `x % 4 = 3 ∧ y % 4 = 3`,
     `backStrongSperner` picks whichever of the two points is congruent to
     `(3, 3) mod 4` and divides both coordinates by `4`, with no circuit
     evaluation. On raw bit strings, `backStrongSpernerBits` decodes the
     encoded candidate list via cslib-frontier's total polynomial-time
     decoder `Turing.MultiTapeTM.Decoder.nat.list.list` (settling D29's
     open question on decoding list-of-list candidates in polynomial time).
  4. **Labelling circuit from cslib-frontier's compilation theorem
     (`TfnpLean/Results/GridLinesToStrongSpernerPolyTime.lean`):**
     following D33 decision 3, the polynomial-time bit-level evaluator
     `labelBits` is compiled to a Boolean circuit via
     `Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily`. As in
     arrow a, this makes the forward map `f` noncomputable and leaves an
     explicit gate bound unproved, while avoiding hand-wiring a gate-level
     simulator of `P` and `S` over the `3 × 3` neighbourhood.
- **Paper reference:** DFHM24, Definition 2 and Remark 3, pp. 10 to 11
  (sketched only); CD06, Section 5 (three-colour painting, replaced here
  by the four-label version). No paper writes out this construction.
- **Rejected alternative:** Chen and Deng's three-colour painting on a
  triangulated simplex followed by a separate reduction from 2D-SPERNER
  to StrongSperner (`N = 2`), which adds an extra intermediate problem
  and boundary conversion. Also rejected: smaller scale factor (scale 3
  leaves adjacent roads and side lanes too close to separate `{β, δ}`
  cleanly across turns), and circuit-querying back-maps (unnecessary once
  the vertex image is recoverable mod 4).
- **Why:** the three-lane painting directly targets `StrongSperner` with
  `N = 2`, depends only on the four local properties `GridLines` provides
  by definition (`ThreeLane.IsGridGraph`), and gives a pure arithmetic
  back-map.
- **Checked by:** `Tests/GridLinesToStrongSperner.lean` (worked examples
  on `[10]²` and `[18]²`, parallel-road lane separation, and must-fail
  mutations TL1 and TL2 in `docs/CHECKING.md`). Not read by the author.
- **Open:** the author's review and confirmation of the three-lane
  painting, side length, and back-map.

## D35. Snake embedding (`StrongSperner.encodedTwoDim` to `encodedUnary`, proposed)

- **Question:** How is two-dimensional `StrongSperner` with `M` in binary
  (`StrongSperner.encodedTwoDim`, D30, D32) reduced in polynomial time to
  high-dimensional `StrongSperner` with `M` in unary
  (`StrongSperner.encodedUnary`, D29, D32), realizing arrow c of the
  hardness chain [DFHM24, Remark 3, p. 11]?
- **Date:** 2026-12-09
- **Status:** proved in Lean (`TfnpLean.StrongSperner.twoDim_reducesTo_unary`,
  no `sorry`, standard axioms only), across
  `TfnpLean/Results/SnakeEmbedding.lean` and
  `TfnpLean/Results/SnakeEmbeddingPolyTime.lean`.
  The compilation theorem follows D33 (decision 3). The fold layout,
  target side length `6`, 1D fold-chain proof structure, and two-scan
  back-map are proposed by the assistant; none of the files have been
  read or checked by the author.
- **Decision (proposed):**
  1. **Three-stretch fold to side `6` (`TfnpLean/Results/SnakeEmbedding.lean`):**
     a single fold shrinks a coordinate of side `r` to side `a` (with
     `a ≥ 5` and `2 ≤ r ≤ 3a - 8`) while adding one new coordinate of
     side `6`. In 0-indexed coordinates matching frozen `StrongSperner.lean`,
     `phi0 a r x y` decrees `0` on the left wall `x = 0` and `r - 1` on
     the right wall `x = a - 1`, and cuts `tau0 a x y` at `r - 1`
     elsewhere (rows `0, 1` eastwards, `2, 3` westwards with a waiting
     column at `a - 3`, rows `4, 5` eastwards with a waiting column at
     `1`). The bank sign `sigma0 a x y` is `true` on row `0`, `false` on
     row `5`, and switches at `x ≥ a - 2` (rows `1, 2`) and `x ≥ 2`
     (rows `3, 4`), keeping width-2 caps away from the decreed walls.
  2. **Schedule and 1D fold chain without a box problem:**
     starting from `r_0 = max M 6`, `nextSide r = max 6 ((r + 10) / 3)`
     shrinks to `6` in `k = foldSteps M ≤ ⌈log_3 (M - 5)⌉ ≤ Nat.clog 2 M`
     steps (computed via `Nat.clog 2 M` iterations of `foldStepsStep`),
     giving target dimension `N' = 2 + 2k` and fixed side length `M' = 6`.
     Because StrongSperner's boundary conditions hold coordinate by
     coordinate and the two source coordinates fold independently, the
     proof works directly on the 1-dimensional fold list `unfoldList`
     over `scheduleList M` rather than adding a new unequal-side box
     problem definition to the library. Padding for `M < 6` is undone by
     cutting the unfolded coordinates with `min · (M - 1)`.
  3. **Two-scan 2D back-map (`pickOpposite`, `backSnakeList`):**
     on raw bit strings, `backSnakeList` decodes the target candidate
     via cslib-frontier's total polynomial-time decoder
     `Turing.MultiTapeTM.Decoder.unary.list.list`, unfolds each of the
     `N'` points into `[M]^2` using `unfoldList`, evaluates the source
     circuit `C` via `evalCircuitOutputs`, and runs `pickOpposite` (two
     single-pass `List.find?` scans implementing Lemma 13 in dimension 2)
     to output two opposite-labelled points in binary (`encList (encList encNat)`).
  4. **Labelling circuit from cslib-frontier's compilation theorem
     (`TfnpLean/Results/SnakeEmbeddingPolyTime.lean`):**
     following D33 decision 3, the polynomial-time bit-level evaluator
     `snakeLabelBits` is compiled to `snakeCircuit` via
     `Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily`. As in
     arrows a and b, `f` is noncomputable and no explicit gate bound is
     stated.
- **Paper reference:** DFHM24, Definition 2 and Remark 3, pp. 10 to 11
  (sketched only); CDT09, Section 7, Lemma 7.3 (single-coordinate snake
  folding); DFHM22a, Section 4.2 (two-row-thick three-stretch snake for
  `{-1, +1}^N` labels). No paper writes out this boundary adaptation for
  StrongSperner.
- **Rejected alternative:** introducing an explicit unequal-side box
  StrongSperner problem and thinning by one point at every intermediate
  fold (adds a new problem definition and dependent dimension casts when
  both coordinates fold independently and 2D thinning at the end needs
  only two linear scans); wiring the arithmetic of `phi0`/`sigma0` as
  explicit ripple-carry Boolean circuits (would give a computable `f` and
  gate bound at the cost of a circuit-gadget library not present here).
- **Why:** keeps frozen `StrongSperner.lean` and `StrongSpernerEncoded.lean`
  untouched, avoids intermediate box types, shares the exact same
  `unfoldList` combinator between correctness and polynomial-time proofs,
  and reuses `exists_uniformCircuitFamily` consistently with D33 and D34.
- **Checked by:** `Tests/SnakeEmbedding.lean` (schedule controls up to
  `M = 100`, the `a = 5, r = 7` tables and `7 × 2` worked example, full
  boundary and back-map checks on `M = 2, 5, 7`, and must-fail mutations
  SE1 to SE3 in `docs/CHECKING.md`). Not read by the author.
- **Open:** the author's review and confirmation of the fold layout,
  side length `6`, 1D proof structure, and back-map.

## D36. StrongSperner (`M` unary) to Pure-Circuit (`{NOR, PURIFY}`, proposed)

- **Question:** How is arrow d (`StrongSperner.encodedUnary` to
  `PureCircuit.encoded norPurify`, [DFHM24, Section 3.2, pp. 11 to 15])
  structured in Lean?
- **Date:** 2026-12-09.
- **Status:** proved in Lean (`TfnpLean.StrongSperner.unary_reducesTo_pureCircuit`,
  `TfnpLean.PureCircuit.hard_PPAD`, `TfnpLean.StrongSperner.hard_PPAD_unary`,
  no `sorry`, standard axioms only), across
  `TfnpLean/Results/PureCircuitRichToNor.lean`,
  `TfnpLean/Results/StrongSpernerToPureCircuit.lean`,
  `TfnpLean/Results/StrongSpernerToPureCircuitPolyTime.lean`, and
  `TfnpLean/Results/PureCircuitPPADHard.lean`. Proposed by the assistant;
  none of the files have been read or checked by the author.
- **Decision (proposed):**
  1. **Rich-gate intermediate layer (`TfnpLean/Results/PureCircuitRichToNor.lean`):**
     reduce `PureCircuit.encoded richGates` (`{PURIFY, COPY, NOT, OR, AND}`) to
     `PureCircuit.encoded norPurify` in polynomial time (`7 * n` nodes, slot `0`
     original and slots `1..6` helpers with filler `PURIFY`/`NOR` gates for
     `OutputUnique`, back-map `bits.take (2 * n)`).
  2. **8-block StrongSperner construction (`TfnpLean/Results/StrongSpernerToPureCircuit.lean`):**
     encode each coordinate `0, ..., M - 1` by the count of `1`s in `B = M - 1 ≥ 1`
     unary bits (avoiding the `0^M` special case), build an unconditional 8-node
     constant-`0`/constant-`1` gadget rooted at `orig(0, 0)`, purify
     `K = (B + 1)(N · B + 1)` copies through a right-leaning `PURIFY` comb, convert
     unary to `width M` binary bits via 4-gate half-adders, evaluate `K` copies of
     `C` (emitting `COPY` when an `AND`/`OR` gate repeats a wire, preserving
     `Gate.Distinct`), bubble-sort the `K` output bits per coordinate via `K` passes
     of `AND`/`OR` comparators, and close the loop by copying position
     `(j + 1) * (N * B + 1)` back into `orig(i, j)`.
  3. **Directly computable polynomial-time forward and back maps
     (`TfnpLean/Results/StrongSpernerToPureCircuitPolyTime.lean`):**
     unlike arrows a to c, no circuit compilation theorem is needed. `rawBuild`
     emits the `RawGate` list directly from `(N, M, C.code)` (capping binary wire
     indices into unary via `binary_min_unary'`). `backRaw` reads pure/one flags
     directly from `PureCircuit.bitsOf` (`2 * u` and `2 * u + 1`) on `leafNode`
     and `coutNode`, needing no circuit evaluation, and runs `rawThin` (mirroring
     `thinCandidates`, [DFHM22a, Lemma 3.1]) to return `N` points in unary.
  4. **PPAD-hardness corollary (`TfnpLean/Results/PureCircuitPPADHard.lean`):**
     composes arrows a, b, c, and d with `hard_classOf_self EndOfLine.encoded` and
     `Hard.of_reducesTo` to prove `StrongSperner.hard_PPAD_unary`,
     `StrongSperner.hard_PPAD_binary`, `PureCircuit.hard_PPAD`, and
     `PureCircuit.hard_PPAD_purifyNotOr`.
- **Paper reference:** DFHM24 Section 3.2, Lemmas 3.2 to 3.6 (pp. 11 to 15),
  using the `M - 1` unary representation noted on p. 12; DFHM22a Lemma 3.1 for
  thinning to `N` points; DFHM24 Theorem 2.1, Corollary 2.2, and Theorem 3.1.
- **Rejected:** `M`-bit unary representation with a special case for `0^M`
  (extra case split in unary-to-binary conversion), or direct synthesis into
  `{NOR, PURIFY}` without the rich-gate intermediate layer (duplicates gate
  simulation logic across every block).
- **Why:** follows DFHM24's p. 12 note cleanly, keeps frozen `PureCircuit.lean`
  and `StrongSperner.lean` untouched, preserves `Gate.Distinct` across repeated
  wire reads via `COPY`, and gives a 100% computable arrow d reduction.
- **Checked by:** `Tests/StrongSpernerToPureCircuit.lean` (parameter controls,
  Stage 0 constant gadget over all inputs, rich-to-NOR check, bubble-sort tests,
  both branches of `thinCandidates`/`rawThin`, full 222-node `N = 2, M = 2`
  fixed-point solution verified gate-by-gate, and must-fail mutations SP1 and
  SP2 in `docs/CHECKING.md`). Not read by the author.
- **Open:** the author's review and confirmation of the 8-block layout,
  `B = M - 1` encoding, rich-to-NOR layer, and back-map.

## Open

- Namespace: `TfnpLean` for now; a CSLib contribution would use `Cslib`.
- Polynomial time (D5).
- The circuit core (D13) and the `0^n` condition (D18): proposed, to
  confirm with the supervisor.
- Hardness as a proof target (D6): entry to revise.
- The reduction (D24): definition in progress.
- Which text Localopt follows (D15).
- Lines on a grid (D33): the target problem and its name, the place of
  clause (E3), and how the layout is attributed. Proposed, to confirm by
  the author.
- Three-lane painting for arrow b (D34): painting, side length, and
  back-map. Proposed, to confirm by the author.
- Snake embedding for arrow c (D35): fold layout, side length `6`, 1D
  fold-chain structure, and back-map. Proposed, to confirm by the author.
- StrongSperner to Pure-Circuit for arrow d (D36): 8-block layout, `B = M - 1`
  encoding, and back-map. Proposed, to confirm by the author.
- Bimatrix-Nash, Pure-Circuit to Bimatrix-Nash, and oriented Lemke-Howson (D37–D39):
  encoding, gadget construction, and tableau/orientation layout. Proposed, to confirm by
  the author.
