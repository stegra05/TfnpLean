---
name: define
description: Formalize one paper definition or statement as a guided session in which Steffen checks every clause himself (predict, compare with the paper, test a mutation), with a map of what is done and his sign-off at the end. Use when asked to define, formalize, encode or state a paper item.
---

# Define one paper item

One paper item per invocation (a definition, or one theorem statement). You
write the Lean; Steffen verifies it against the paper and decides what it
means. The session is built so that his check is the path, not a step that
comes afterwards: he predicts each clause before he sees it, and he
predicts each test result before Lean runs it.

A choice that changes what the item means, or departs from the paper text,
waits for his answer. Any other encoding choice goes ahead on your
recommendation and is logged as proposed.

## Before the session

1. **Gate.** If the target file is frozen (`docs/frozen.json`), stop: only
   Steffen unfreezes.
2. **Understanding.** If he cannot yet say what an instance is, what a
   solution is and why one exists, the item is not ready to be defined.
   Say so and stop; the author's workspace has a teaching skill for that.
3. **Prepare, without showing it.** Read the paper item (PDF in
   `../thesis/material/papers/`, section and number from
   `docs/PAPER_MAP.md`; read the page image when symbols matter). Split it
   into clauses. Decide the encoding choices and write the full Lean draft
   and the tests in your head or in a scratch file, not in the library.
   Fix, for every question you will ask, the correct answer and why.

## The map

The session runs on the author's learn method (teaching skill and
learn-graph server, both outside this repository; if the server is
missing, show the map as a mermaid block and say once that nothing
persists). Topic name `thesis: define <item>`.

`plan_set` once, before any clause is shown. Nodes, in this order:

- one node per clause of the paper text (label: the clause in three or
  four words);
- `choices`: encoding choices;
- one node per hand example (at least two);
- one node per must-fail case (at least one);
- `sign-off`.

Edges: a clause that uses another comes after it; all clauses before
`choices`; `choices` before the examples; examples before the must-fail
cases; everything before `sign-off`. Present the map with two sentences on
the order, ask him to confirm, end the turn. Prompts starting with `Map:`
come from the map's buttons and are his choice of what comes next.

## One clause, one cycle

`plan_focus` the node, then, one question per turn:

Give him a frame to answer in. He thinks in Python: state once what he has
access to (the sizes, a point as a list, the labelling as a function, the
paper's notation next to each Python expression) and ask for the clause as
a small Python check or, once he has seen a neighbouring clause in Lean,
as the Lean line itself. Translate every new Lean line into plain words
once. Paper notation he has not met (an index in brackets, a raised name)
is explained before the question that uses it.

1. **Predict.** Show the paper clause, quoted with page. Ask what the Lean
   has to say for it, or what goes wrong without it. Free recall for
   anything he will have to explain in a meeting; multiple choice with a
   confidence question otherwise. End the turn.
2. **Side by side.** Resolve his prediction: what he said, what the Lean
   says, and where they differ. Show the paper clause next to the Lean
   clause, two columns; a third column "divergence" for anything that
   differs from the paper text (indexing, distinctness, representation).
   Now the clause goes into the library file.
3. **Check by mutation.** Change the clause (drop it, flip a sign, shift
   an index) and ask what a small instance would now do. He answers, then
   Lean runs it. A mutation that changes nothing means the clause is dead
   or the test is too weak: say which.

With the first clause that enters the library, open the `docs/DESIGN.md`
entry (marked "definition in progress") and the `docs/PAPER_MAP.md` row
(status `drafted`), and keep both current as clauses land: the rationale
gate checks them at every turn's end, not only at sign-off.

Commit after every node (`define: <item>, <node> (<paper ref>)`), so the
history shows the definition growing clause by clause and test by test.
No push unless asked.

Count the time honestly when proposing a session: about ten minutes per
clause node and five per example or must-fail node (the first run, seven
clauses and six further nodes, took close to two hours).

A wrong prediction that shows a plausible misreading of the paper becomes
a must-fail test: the definition should reject the misreading, and the
test says so in its docstring.

A wrong prediction is information about the definition as often as about
him. If his reading of the paper differs from the draft, stop and settle
which one the paper says before continuing; a draft that turns out not to
say what the paper says gets a row in the author's divergence log.

## Choices

At the `choices` node: each encoding choice with at least one alternative
(inductive vs `Option Bool`, `Fin n` vs `Fintype`, field vs proposition,
...), what each costs later, and a recommendation. He decides the ones
that touch meaning; the rest are logged as proposed.

## Hand examples and must-fail cases

Each is its own node. Hand him the instance, with a picture or a tool to
work in where that helps, and the calculation left to him. He gives his
result, then the `example` in `TfnpLean/Tests/` runs (`decide` or an
explicit witness) and the two are compared. Never show the answer key
first. For a must-fail case (`example : ¬ ...`, see `docs/CHECKING.md`) he
predicts that it fails and why. If it unexpectedly holds, the definition is
too weak: go back to the clause, do not weaken the test.

## Draft rules

Docstring citing the paper item (`[DFHM24, Definition 1]` style), CSLib
conventions, no `sorry` in a definition. A statement ends in `sorry` and
that is fine.

## Sign-off

The last node. It is reached only when every other node has been visited
with his own answer on it. Then:

1. **Record.** `docs/DESIGN.md`: new entry (question, decision or OPEN,
   paper reference, encoding, rejected options, why, date) plus a
   divergence row for every difference from the paper text.
   `docs/PAPER_MAP.md`: declaration name, file, status. `docs/CHECKING.md`:
   section for the item with the examples and must-fail cases listed.
2. **Build and check.** `lake build`, `python3 scripts/check_paper_map.py`.
3. **His record.** Write the session record into the author's workspace
   (hand examples with his results, his predictions in his words, verdict
   per node, weak spots). It is a record of what he did, not an
   explanation written for him.
4. **Log.** `python3 scripts/log_interaction.py --task definition` (or
   `statement`) with the exact model id and honest outcome.
5. **Commit** as `define: <item> (<paper ref>)` or `state: ...`.
6. **Status and freeze.** `checked` when he has answered every node
   himself. He then freezes the file with `scripts/freeze.py`, and the
   status becomes `frozen`. The freeze is his own sign-off; there is no
   review step by anyone else. If nodes are open, the status stays
   `drafted`, the map shows which, and you say so plainly.

`session_end` with where he got to, wrong predictions and whether they
were repaired, and what is open.

## Voice

As in the learn method: no praise, no softening of a wrong answer, one
question per turn, the material decides the length.
