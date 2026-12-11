# Checking a definition

Correct definitions are the central part of this library. A proof going
through only shows that the definitions fit together, not that they mean the
right thing. Every definition goes through the four steps below before it is
used by anything else, and the outcome is recorded in `PAPER_MAP.md`.

## The four steps

1. **Paper side by side.** Write the Lean definition next to the paper's
   text (section, definition number). Every clause in the paper maps to a
   clause in Lean, and every clause in Lean maps back. Anything added or
   dropped is a decision and goes into `DESIGN.md`.
2. **Examples by hand.** Work two or three tiny instances on paper first,
   then state them in `TfnpLean/Tests/` and let Lean confirm the hand
   result (`decide` or an explicit witness).
3. **Must-fail tests.** For each definition, a case that the definition
   must reject. If the test unexpectedly passes, the definition is too
   weak. These are the tests that catch the errors a passing proof hides.
4. **Sign-off.** When the author has worked steps 1 to 3 himself, he
   freezes the file (`scripts/freeze.py`). Questions about what a
   definition should mean are discussed with the supervisor; the code is
   not reviewed by anyone else.

## Must-fail cases

### MF1. Pure-Circuit: all-garbage is not a solution when PURIFY is present

Instance: any instance containing at least one PURIFY gate, for example the
three-node instance PURIFY(1 → 2, 3), NOR(2, 3 → 1).
Assignment: every node gets `⊥`.
Expected: not a solution, because PURIFY on input `⊥` needs at least one
output in `{0, 1}`.
Control: the same assignment on an instance with only NOR gates is a
solution. Without PURIFY the problem is trivial (paper, Section 2 and
Appendix A.1), so a definition where MF1 passes has lost PURIFY's meaning.

### MF2. Pure-Circuit: NOR is robust

Instance: NOR(u, v → w). Assignment: `x[u] = 1`, `x[v] = ⊥`, `x[w] = 1`.
Expected: not a solution. One input `1` forces output `0` even if the other
input is garbage. A definition that only constrains NOR on pure inputs
passes this test wrongly and, by Appendix A.1, defines a polynomial-time
problem.

### MF3. Pure-Circuit: OR, AND and NAND are robust

Gates: OR(u, v → w), AND(u, v → w), NAND(u, v → w) [DFHM24, Section 2.1].
Assignment: one input decides the result (`1` for OR, `0` for AND and
NAND), the other input is `⊥`, in either position.
Expected: the output is forced (`1`, `0`, `1`); every other output is
rejected. The analogue of MF2 for the gates of Section 2.1.
Control: OR on `0, ⊥`, AND and NAND on `1, ⊥` accept every output.

### MF4. Pure-Circuit: the gate set is enforced

Gate set: NOT(0 → 1), NOT(1 → 0). It is a valid instance over `{NOT}`.
Expected: there is no instance over `norPurify` with these gates. The
field `allowed` is the only condition that rejects them, so a definition
where MF4 passes has lost the restriction to the gates of Definition 1.

### Must-hold controls

- The three-node instance has exactly the solutions `(⊥, 0, ⊥)` and
  `(⊥, ⊥, 0)` (worked by hand).
- PURIFY on a pure input copies it to both outputs.
- COPY and NOT force their output exactly on a pure input.
- A cycle of three NOT gates has exactly the all-`⊥` solution.
- PURIFY followed by NAND on its two outputs acts exactly as NOT, and OR
  followed by NOT acts exactly as NOR (the gadgets of the proof of
  Corollary 2.2).

### E1. End-of-Line: `0^n` is not a solution while it keeps its out-edge

Instance: example 1, the line `00 → 01 → 11 → 10` (tables `S₁`, `P₁` in
`TfnpLean/Tests/EndOfLine.lean`). Candidate: `x = 00`.
Expected: not a solution. `P(S(00)) = 00`, and the second clause requires
`x ≠ 0^n`. The instance condition makes `0^n` a source in every instance,
so a definition without `≠ 0^n` would accept `0^n` always: a trivial
problem [DGP09, p. 202, "a source other than 0^n"].

### E2. End-of-Line: an edge needs `S` and `P` to agree

Instance: example 1. `S(10) = 00` but `P(00) = 00 ≠ 10`.
Expected: no edge `10 → 00`, and `10` is a sink. A definition with edges
from `S` alone would read example 1 as a cycle without ends, and the
problem would not be total.

### E3. End-of-Line: the condition on `0^n` is needed

Instance: `S = P = id`.
Expected: not an instance (the field `source` cannot be proved); as
functions, no vertex is a solution. A definition without the condition
would have instances without solutions.

### E4. End-of-Line, control: `0^n` can lose its out-edge

Instance: example 1 with `P(01) = 11`. Condition on `0^n` still holds.
Expected: `00` is a solution by the first clause, `P(S(00)) ≠ 00`. The
`≠ 0^n` is only in the second clause.

### Must-hold controls, End-of-Line

- Example 1 has exactly the solution `10`, a sink; example 2 (`00 → 01`,
  `10 → 11`) has exactly the solutions `01`, `11` (sinks) and `10` (a
  source other than `0^n`); both worked by hand on 2026-10-27.
- On both examples the formula agrees with "a sink, or a source other than
  `0^n`" (the bridge of D17, checked by `decide` for `n = 2`).
- The one-bit instance `S = NOT`, `P = 0` built from CSLib circuits
  satisfies the condition on `0^n` by `decide` and has exactly the solution
  `1`.
- In example 2, `10` is a source and not a sink, and `11` is a sink and not
  a source: the two notions are not interchangeable.
- Example 3 (the line `00 → 01`, the vertex `10` without any edge, the loop
  `11 → 11`) has exactly the solutions `01` and `10`. `10` satisfies both
  clauses and is a sink and a source at once; `11` has an in-edge and an
  out-edge and is not a solution.
- E4 on circuits: the one-bit instance `S = NOT`, `P = id` has no edges, and
  both vertices are solutions, `0` by the first clause.
- Example 1 as an instance: circuits with one and two gates compute the
  tables of example 1, and the instance has exactly the solution `10`.

The last four were added on 2026-11-10 after a mutation check: each of
seven wrong variants of the definition (a clause dropped or misplaced, `S`
and `P` swapped in the formula, in the condition on `0^n` or at the
instance, edges from `S` alone, source defined as sink) is now rejected by
at least two tests.

### SS1. StrongSperner: without the boundary conditions there need not be a solution

The labelling of `[3]^2` that gives every point `(+1, +1)` violates the high
boundary condition, so it is not an instance. As a bare labelling it has no
covering candidate: `¬ ∃ xs, Cover lamAllPlus xs`. [DFHM24, Definition 2]

### SS2. StrongSperner: without the distance condition every instance is trivial

In example 1 the far corners `(1,1)` and `(3,3)` cover all labels and are
not close, so they are not a solution.

### SS3. StrongSperner: a boundary condition that forces the whole label

If `x_i = 1` forced every sign to `+1`, no labelling of `[3]^2` could satisfy
both boundary conditions: the corner `(1,3)` would need its second sign to
be `+1` and `-1`.

### SS4. StrongSperner: cover is per coordinate and sign

Reading "cover all labels" as "every one of the `2^N` labels occurs" is too
strong: for `N = 2` no two labels are all four. The labels `(+1,+1)` and
`(-1,+1)` do not cover, because `-1` is missing in the second coordinate.

### SS5. StrongSperner: distance needs both orders

`(1,1)` and `(3,1)` are not close; the inequality that fails is the one
with the larger value on the left.

### Must-hold controls, StrongSperner

- Grid and label counts: `[3]^2` has 9 points, `[2]^3` has 8; there are 4
  labels for `N = 2` and 8 for `N = 3`.
- Example 1 (`[3]^2`, sign `i` is `+1` unless coordinate `i` is the high
  value) satisfies both boundary conditions and has exactly the solutions
  `(2,2), (3,3)` and `(2,3), (3,2)`, each in both orders: four candidates
  out of 81.
- Example 2 (`[2]^3`): the boundary conditions fix the labelling, proved
  for all labellings; `(1,1,1), (2,2,2), (1,1,1)` is a solution with a
  repeated point, `(1,1,1), (1,1,2), (1,2,1)` is not.
- A diagonal step is close, and a point is close to itself.
- Pitfall recorded as a test: at type `Fin 3` the numeral `3` is `0`.

All of these were predicted or worked by the author on 2026-11-24 before
Lean ran them, clause by clause (points are named here as in the paper,
counted from 1).

### G1. Lines on a grid: the origin is not a solution

Instance: example 1 on the grid `{0,1}²`, the line
`(0,0) → (1,0) → (1,1)` (tables `S₁`, `P₁` in
`TfnpLean/Tests/GridLines.lean`). Candidate: the origin.
Expected: a leaf, and not a solution. The three equations at the origin
make it a leaf in every instance, so a definition without "other than the
origin" would be trivial.

### G2. Lines on a grid: a leaf has exactly one edge

Example 1. `(0,1)` has no edge and `(1,0)` has two.
Expected: neither is a solution. With the formula of End-of-Line (D17) in
place of "leaf", every point without an edge would be a solution.

### G3. Lines on a grid: an edge is a unit step, (E2)

Example 2: `S'(1,0) = (0,1)` and `P'(0,1) = (1,0)`.
Expected: (E1) holds, the step is diagonal, there is no edge, and `(1,0)`
is the only solution.

### G4. Lines on a grid: no edge with an edge running back, (E3)

Example 3: `(1,1)` and `(0,1)` propose each other in both directions.
Expected: (E1) and (E2) hold both ways and neither is an edge; `(1,0)` is
the only solution. Without (E3) both points would have two edges, which
changes no solution here; the clause is for the next reduction, which
needs every grid segment to carry at most one edge (D33).

### Must-hold controls, lines on a grid

- Example 1 has exactly the edges `(0,0) → (1,0)` and `(1,0) → (1,1)` and
  exactly the solution `(1,1)`.
- On example 1 "leaf" agrees with "exactly one of the edge to `S'(u)` and
  the edge from `P'(u)`" (`GridLines.isLeaf_iff`).
- A point is written first coordinate first: `(1,0)` is `10` and `(0,1)`
  is `01`; reading the bits gives the point back.
- The instance built from the CSLib circuits `(x, y) ↦ (1, y)` and
  `(x, y) ↦ (0, y)` satisfies the three equations at the origin and has
  the three other points as solutions; with `S' = P' = id` the equations
  fail.

### D1 to D3. The drawing of an End-of-Line graph on the grid

Two End-of-Line graphs on four vertices, drawn on the 16 by 16 grid by
the rule tables (`TfnpLean/Tests/EndOfLineToGridLines.lean`). The vertex
`z` sits at `(4z + 1, 4z + 1)`.

- Drawing 1, the line `0 → 1 → 3 → 2` (example 1 of End-of-Line): the
  line from the origin reaches `(9,9)`, the place of the vertex `2`, after
  34 steps. The points with exactly one edge are the origin and `(9,9)`.
- Drawing 2, the line `0 → 2 → 1 → 3`: the runs of two edges cross at
  `(9,5)`. After the rewiring the line from the origin reaches `(13,13)`,
  the place of the vertex `3`, after 26 steps, and the places of the
  vertices `1` and `2` lie on a cycle of 16 steps. The points with exactly
  one edge are the origin and `(13,13)`.
- D1, must fail: the centre of the crossing, `(9,5)`, has no edge. A
  drawing without the rule for crossings has four edges there.
- D2, must fail: the place of a vertex that is not an end of its line is
  not a leaf (drawing 1, the vertex `1` at `(5,5)` has both edges).
- D3, control: the two tables describe the same edges: wherever a point
  has an outgoing edge, the predecessor candidate of its successor
  candidate is the point itself.
- The feeder: `(0,0) → (1,0) → (1,1)`.
- On the grid of drawing 1 as maps of points (`S'₁`, `P'₁`) the only
  solution of lines on a grid is `(9,9)`, and the back-map sends `(9,9)`
  to the vertex `2` and `(13,13)` to the vertex `3`.
- From the tables of End-of-Line: a vertex is read as a number with its
  lowest bit first, and the string `ab` of the End-of-Line tests has `a`
  at index `0`. So example 1 of End-of-Line (`00 → 01 → 11 → 10`) is the
  line `0 → 2 → 3 → 1` on numbers, a third drawing. Its only leaf other
  than the origin is `(5,5)`, the place of the vertex `1`, and the
  back-map returns `10`, the one solution of example 1.

None of G1 to G4 or D1 to D3 was predicted or worked by the author; the
expected values are the assistant's (D33).

### TL1 to TL2. Three-lane painting to StrongSperner (`N = 2`)

Worked examples and mutations for `TfnpLean.Results.ThreeLaneLabelling` and
`TfnpLean.Results.GridLinesToStrongSperner`, checked by `decide` in
`TfnpLean/Tests/GridLinesToStrongSperner.lean` (D34):

- Example 1 (`m = 1`, `M = 10`): the bent path `(0,0) → (1,0) → (1,1)` on
  `{0,1}²`. Both boundary conditions hold, lanes are disjoint everywhere,
  and the unordered solution pairs are precisely the three pairs at
  `φ(1,1) = (7,7)` (`(6,8)`, `(7,8)`, `(8,8)`). `backStrongSperner` sends
  every pair in both orders to `(1,1)`.
- Example 2 (`m = 2`, `M = 18`, Figure 1 of the working note):
  `(0,0) → (1,0) → (1,1)` together with `(2,1) → (2,0)`. Both boundary
  conditions hold, and all opposite adjacent pairs sit exclusively at
  `φ(1,1) = (7,7)`, `φ(2,1) = (11,7)` and `φ(2,0) = (11,3)`, three pairs at
  each leaf.
- Example 3 (`m = 2`, `M = 18`, opposing lanes): parallel north segments
  `(1,0) → (1,1)` and `(2,0) → (2,1)` separate right lane `δ` (`x = 8`) from
  left lane `β` (`x = 10`) by open land `γ` (`x = 9`), preventing a
  `{β, δ}` solution.
- TL1, must fail (drop outer corner of a turn): without the diagonal outer
  corner point in `isLeftOffset`/`isRightOffset`, a right turn `(east → south)`
  leaves `(1,1)` labelled `γ` next to `(0,0)` labelled `α`, producing a false
  solution at a non-leaf vertex.
- TL2, must fail (drop left-wall rule): without the fallback `p₁ = 0 → β`,
  `(0,5)` gets `γ = (false, false)`, violating `BoundaryLow`.

None of these examples or mutations was worked by the author; they are the
assistant's (D34).

### SE1 to SE3. Snake embedding for StrongSperner

Worked examples and mutations for `TfnpLean.Results.SnakeEmbedding`,
checked by `decide` in `TfnpLean/Tests/SnakeEmbedding.lean` (D35):

- Schedule controls: `foldSteps`, `targetDim` and `scheduleList` on
  `M = 2, 5, 6, 7, 10, 11, 100` (e.g. `100 → 36 → 15 → 8 → 6`, `k = 4`,
  `N' = 10`).
- Example 1 (worked fold `a = 5, r = 7`, 0-indexed): full `6 × 5` tables
  of `phi0 5 7` and `sigma0 5`, and the `7 × 2` worked instance folded to
  `5 × 2 × 6`; the 3-point turn solution `(2, 0, 1), (2, 1, 2), (3, 0, 1)`
  maps via `phi0 5 7` and `pickOpposite` back to `((2, 0), (3, 1))`.
- Example 2 (padding `M = 2` and `M = 5`, `k = 0`, `N' = 2`): both
  boundary conditions hold on `[6]^2`, and a concrete `[6]^2` solution
  maps back via `backSnake` to a solution on `[5]^2`.
- Example 3 (full fold `M = 7`, `k = 1`, `N' = 4`, grid `[6]^4`): both
  boundary conditions hold across all `1296` points of `[6]^4`, and a
  concrete 4-point solution maps back via `backSnake` to a valid 2-point
  solution on `[7]^2`.
- SE1, must fail (no waiting column at the first turn): using
  `2 * a - 4 - x` in rows `2, 3` gives spread `2` on the mixed square
  `Q_{2, 1}` (`2` at `(2, 1)`, `4` at `(2, 2)`) and sends the 3-point
  solution of example 1 back to `((2, 0), (4, 1))` at distance `2`.
- SE2, must fail (width-1 cap at the left turn): switching rows `3, 4` at
  `x ≥ 1` instead of `x ≥ 2` makes square `Q_{0, 3}` mixed against the
  left wall `x = 0`, where `phi0 5 7` jumps from `0` to `4`.
- SE3, must fail (drop right-wall decree): removing `x = a - 1 → r - 1`
  maps `(4, 0)` to `4` instead of `6`, violating `BoundaryHigh`.

None of these examples or mutations was worked by the author; they are the
assistant's (D35).

### SP1 to SP2. StrongSperner (unary `M`) to Pure-Circuit

Worked examples and mutations for `TfnpLean.Results.PureCircuitRichToNor`,
`TfnpLean.Results.StrongSpernerToPureCircuit`,
`TfnpLean.Results.StrongSpernerToPureCircuitPolyTime`, and
`TfnpLean.Results.PureCircuitPPADHard`, checked by `decide` in
`TfnpLean/Tests/StrongSpernerToPureCircuit.lean` (D36):

- Parameter controls: `unaryBits`, `stride`, `numCopies`, `selIdx`, `width`,
  and `totalNodes` on `(N = 2, M = 2, G = 2)` (`222` nodes) and
  `(N = 2, M = 6, G = 0)` (`66` copies).
- Stage 0 constant gadget: checked over all `r, p0, p1 ∈ Value` satisfying
  `PURIFY(r → p0, p1)` that the subsequent `NOT`/`AND` gates deterministically
  produce `c0 = 0` and `c1 = 1`.
- Rich-to-NOR translation: a 4-node `{PURIFY, NOT, AND}` instance translates
  via `replaceListInstance` to a 28-node, 16-gate `{NOR, PURIFY}` instance
  whose raw encoding matches `rawRewriteRich`.
- Stage 3 bubble-sort network: 6 passes of `bubblePass` sort concrete Boolean
  lists of length 6, and 6 passes of the 3-valued sorter carry
  `[1, 1, ⊥, 0, 0, 0]` to `[0, 0, 0, ⊥, 1, 1]`.
- Thinning (`thinCandidates` and `rawThin`): Example A (`N = 2, M = 3`,
  `none` branch) and Example B (`N = 3, M = 2`, `some 0` branch, replacing
  `q_0` with `p0`) both satisfy `Close ∧ Cover` and match `rawThin`.
- End-to-end `N = 2, M = 2` worked instance: `instEx` (two `NOT` gates)
  compiles to the 222-node `buildInstance`; `rawBuild` equals `rawInstance`;
  the concrete fixed-point assignment `xEx` with `orig = (⊥, ⊥)` satisfies all
  gates of `buildGates` and maps via both `backPureCircuit` and `backRaw` to
  the valid `StrongSperner` solution `[[0, 0], [1, 1]]`.
- SP1, must fail (insufficient stride): for `N = 2, M = 3`, there are at most
  `4` bad copies. With the true stride `5`, no 4-element garbage window covers
  both selected positions `5` and `10`. With mutated stride `3`, selected
  positions `3` and `6` both fall inside the 4-element window `[3, 6]`,
  allowing both unary bits of a coordinate to be `⊥` and producing good copies
  at distance `2` (violating `Close`).
- SP2, must fail (naive thinning without the `some i0` replacement): always
  returning `fun j => (qs j).1` on Example B leaves all three points with
  label `false` in coordinate `0`, violating `Cover`, while true
  `thinCandidates` replaces `q_0` with `p0` and satisfies `Cover`.

None of these examples or mutations was worked by the author; they are the
assistant's (D36).

### BM1 to BM4. Bimatrix-Nash

Worked examples and must-fail cases checked by `norm_num` and `linarith` in
`TfnpLean/Tests/BimatrixNash.lean` (D37):

- **Example 1 (Matching Pennies):** `2 × 2` zero-sum game `matchingPennies`
  accepts `(![1 / 2, 1 / 2], ![1 / 2, 1 / 2])` and proves it is the unique
  equilibrium (`matchingPennies_unique`).
- **Example 2 (Prisoner's Dilemma):** `prisonersDilemma` accepts pure
  equilibrium `(![1, 0], ![1, 0])`.
- **Example 3 (Battle of the Sexes):** `battleOfSexes` accepts both pure
  equilibria `(![1, 0], ![1, 0])` and `(![0, 1], ![0, 1])` plus the mixed
  equilibrium `(![2 / 3, 1 / 3], ![1 / 3, 2 / 3])`.
- **Example 4 (Degenerate all-zeros game):** `zeroGame` accepts arbitrary
  rational mixed strategies `(![1 / 7, 6 / 7], ![2 / 5, 3 / 5])`.
- BM1, must fail (non-best-response): `(![1, 0], ![1, 0])` is rejected on
  `matchingPennies`.
- BM2, must fail (negative probability): `(![-1 / 2, 3 / 2])` is rejected by
  `IsMixedStrategy` despite summing to `1`.
- BM3, must fail (sum ≠ 1): `(![1 / 3, 1 / 3])` is rejected by
  `IsMixedStrategy`.
- BM4, must fail (strictly dominated action): `prisonersDilemma_dominated`
  proves that Cooperate (`1`) must receive weight `0` in any equilibrium.

### PCBM. Pure-Circuit to Bimatrix-Nash

Worked example and mutation checked in
`TfnpLean/Tests/PureCircuitToBimatrix.lean` (D38):

- **3-node cycle (`cycleInstance`):** `PURIFY(0 -> 1, 2)` and `NOR(1, 2 -> 0)`
  reduces to the `6 × 6` game `toBimatrixInstance ⟨3, cycleInstance⟩`, admits
  the concrete rational equilibrium `(xEq, yEq)`, and decodes via
  `backPureCircuit` to `(⊥, ⊥, 0)` satisfying all gates.
- PCBM, must fail (weak shift `M = 1`): `weakShiftGame` (replacing shift
  `M = 10n` by `1`) admits pure equilibrium `(![0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 1, 0])` whose decoded assignment violates the `NOR` gate.

### LH. Oriented Lemke-Howson walk

Worked examples checked by `decide` and `norm_num` in
`TfnpLean/Tests/LemkeHowson.lean` (D39):

- **Matching Pennies (`rawMP`):** `rawPredBits` fixes `originBits22`,
  `rawSuccBits` steps away, and `followLH rawMP 12 originBits22` terminates at a
  fixed point whose `rawExtractNash` equals `([1/2, 1/2], [1/2, 1/2])` and
  satisfies `instMP.IsSolution`.
- **Battle of the Sexes (`rawBoS`):** `followLH rawBoS 12 originBits22`
  terminates at a non-origin sink extracting to a valid pure equilibrium
  (`([0, 1], [0, 1])` or `([1, 0], [1, 0])`) of `instBoS`.
- **Degenerate constant game (`rawDeg`):** `[[1, 1], [1, 1]]` breaks ties
  lexicographically without stalling and terminates at `([0, 1], [0, 1])`,
  satisfying `instDeg.IsSolution`.

None of these examples or mutations was worked by the author; they are the
assistant's (D37–D39).

## Later definitions

Each of search problems, TFNP, reductions, Localopt, PPAD and PLS gets its
own must-fail cases here before it is written. Candidates: a search problem
that is not total is not in TFNP; a reduction whose solution map is not
polynomial time is not a reduction.

## Validating the library

The four steps check one definition at a time. Four further checks test
the library as a whole:

1. **Sanity theorems.** Small proofs that must hold if the definitions are
   right: End-of-Line is total (parity argument), reductions compose, the
   identity is a reduction, PPAD is contained in TFNP. These are the proofs
   the library does carry, because they are evidence that the statements
   mean what the papers mean.
2. **Executable instances.** Tiny Pure-Circuit and End-of-Line instances,
   evaluated with `decide` and compared with solutions worked out by hand
   (step 2 above, kept for every problem).
3. **Reference oracle.** Plain Python implementations of each problem, run
   against the Lean definitions on generated instances. A disagreement
   points at one side or the other.
4. **Restating papers.** The main theorems of the Pure-Circuit paper and of
   the sparse win-lose paper (Batziou, Fearnley, Ghosh, Savani 2026),
   written with library primitives only. Needing a new primitive means the
   library has a gap.
