# TfnpLean

Checked definitions and theorem statements for total search problems, in
Lean 4. Bachelor's thesis at TUM, Chair of Decision Sciences & Systems.
Author: Steffen Grabert. Supervisor: Dr. Abheek Ghosh.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/images/map-dark.svg">
  <img alt="Map of the thesis: the reductions from End-of-Line to Pure-Circuit as one loop, with the status of each" src="docs/images/map-light.svg">
</picture>

The thesis is one loop. Pure-Circuit is PPAD-complete (DFHM24, Theorem 2.1)
once the loop closes: the line from End-of-Line to Pure-Circuit gives
hardness, the way back gives membership. A segment opens when Lean has proved
the reduction and the author has checked that its statement says what the
paper says. The map is drawn from [`docs/PAPER_MAP.md`](docs/PAPER_MAP.md) by
`scripts/readme_map.py`, and CI fails when it is out of date.

## Why

Complexity classes for total search problems are usually defined in prose,
and small encoding choices decide whether a formal definition means what the
paper means: which inputs a gate constrains, what counts as a solution, what
"polynomial time" is measured on. TfnpLean writes each definition next to its
paper item, records every encoding choice, and tests it with worked examples
and must-fail cases before anything is proved about it. Theorem statements
from the literature then act as a second test: if a known result cannot be
stated cleanly, a definition is wrong.

Lean checks the proofs. It cannot check that a statement means what the paper
means: that check is the author's, and the map keeps the two apart. Proofs
are secondary: an unproved statement may stay `sorry` as the work queue, a
definition never does.

## What is in the library

| Layer | Modules | Content |
|---|---|---|
| Problems | `PureCircuit`, `EndOfLine`, `StrongSperner`, `GridLines` | each problem as its paper defines it; Mathlib and CSLib only |
| Frame | `SearchProblem`, `Reduction`, `Problems` | search problems, reductions with identity and composition, the problems in that shape |
| Running time | `PolyTime`, `TFNP`, `PPAD`, `*Encoded` | encodings, polynomial-time reductions, FNP and TFNP, PPAD as the class of End-of-Line |
| Results | `Results/` | the reductions, and the statements that test the definitions |
| Tests | `Tests/` | worked examples and must-fail cases |

Per-item status with paper and page: [`docs/PAPER_MAP.md`](docs/PAPER_MAP.md).
Every encoding choice with the rejected alternatives:
[`docs/DESIGN.md`](docs/DESIGN.md). What is planned and not yet written:
[`docs/PLANNED.md`](docs/PLANNED.md).

## How a definition is checked

Four steps, described in [`docs/CHECKING.md`](docs/CHECKING.md):

1. **Paper side by side.** Every clause of the paper maps to a clause in Lean
   and back; anything added or dropped is a decision in `DESIGN.md`.
2. **Examples by hand.** Small instances worked on paper, then stated in
   `TfnpLean/Tests/` for Lean to confirm.
3. **Must-fail cases.** Weakened variants of the definition that the tests
   must reject.
4. **Sign-off.** The author freezes the file (`scripts/freeze.py`); CI fails
   if a frozen file changes.

## Build

```
lake exe cache get   # Mathlib cache, once after clone
lake build
```

Built on [CSLib](https://github.com/leanprover/cslib) and Mathlib, with
polynomial time from cslib-frontier; both are pinned in `lakefile.toml`, and
the toolchain follows them.

## Checks

```
bash scripts/sorry_census.sh            # sorries per file
lake env lean scripts/AxiomAudit.lean   # no non-standard axioms
python3 scripts/freeze.py --check       # frozen files unchanged
python3 scripts/check_paper_map.py      # paper map consistent with tests
python3 scripts/readme_map.py --check   # map in this README up to date
```

CI runs the build and all five checks on every push. Commit messages follow
`define:`, `state:`, `test:`, `prove:`, `design:`, `infra:`, `docs:`; enable
the check with `git config core.hooksPath .githooks`.

## AI-assisted workflow

Parts of this library are written with Claude Code. The repository keeps the
configuration that constrains it, so the process can be inspected:

- `CLAUDE.md`: the working rules (never weaken a definition to make a proof
  pass, every design choice logged, no new axioms).
- `.claude/settings.json` and `scripts/hooks.py`: hooks that refuse edits to
  frozen files and block a session from ending when a definition changed
  without a `docs/DESIGN.md` entry.
- `.claude/skills/`: the procedures for defining one paper item, closing one
  `sorry`, and logging an interaction.
- `scripts/log_interaction.py`, `scripts/summary.py`: one record per task
  (model, outcome, repair attempts, whether a definition changed). The logs
  themselves are kept outside the repository.

What a definition or theorem statement means is decided and checked by the
author against the paper; the AI writes the Lean code, the tests and the
proofs.

## References

- A. Deligkas, J. Fearnley, A. Hollender, T. Melissourgos. Pure-Circuit:
  Tight Inapproximability for PPAD. J. ACM 71(5), 2024. arXiv:2209.15149.
- C. Daskalakis, P. W. Goldberg, C. H. Papadimitriou. The complexity of
  computing a Nash equilibrium. ECCC TR05-115, 2005; SIAM J. Comput. 39(1),
  2009.
- X. Chen, X. Deng. On the complexity of 2D discrete fixed point problem.
  ECCC TR06-037, 2006.
- X. Chen, X. Deng, S.-H. Teng. Settling the complexity of computing
  two-player Nash equilibria. J. ACM 56(3), 2009.
- N. Megiddo, C. H. Papadimitriou. On total functions, existence theorems
  and computational complexity. Theoretical Computer Science 81(2), 1991.
- C. H. Papadimitriou. On the complexity of the parity argument and other
  inefficient proofs of existence. JCSS 48(3), 1994.
- D. S. Johnson, C. H. Papadimitriou, M. Yannakakis. How easy is local
  search? JCSS 37(1), 1988.
- J. Fearnley, P. W. Goldberg, A. Hollender, R. Savani. The complexity of
  gradient descent: CLS = PPAD ∩ PLS. J. ACM 70(1), 2023. arXiv:2011.01929.
- E. Batziou, J. Fearnley, A. Ghosh, R. Savani. The Complexity of Sparse
  Win-Lose Bimatrix Games. arXiv:2602.18380, 2026.

## License

Apache 2.0, see [`LICENSE`](LICENSE).
