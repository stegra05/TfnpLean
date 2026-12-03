# Paper map

Paper item to Lean declaration to status. Status values, in order:
`planned` (no declaration yet; plan in `PLANNED.md`), `on paper` (written next to the paper, examples
by hand), `drafted` (Lean exists, tests exist), `checked` (four-step check
done by me), `frozen` (my sign-off; file frozen with
`scripts/freeze.py`). For theorems the proof state is noted after a comma:
`sorry` or `proved`. `scripts/check_paper_map.py` enforces that `checked`
and `frozen` rows name a declaration that appears in `TfnpLean/Tests/`.

Paper keys: DFHM24 = Pure-Circuit (arXiv:2209.15149), MP91 = Megiddo and
Papadimitriou 1991, Pap94 = Papadimitriou 1994, DGP05 = Daskalakis, Goldberg,
Papadimitriou ECCC TR05-115, BFGS26 = Batziou, Fearnley, Ghosh, Savani
(arXiv:2602.18380), DGP09 = Daskalakis, Goldberg, Papadimitriou, SIAM J.
Comput. 39(1), 2009, JPY88 = Johnson, Papadimitriou, Yannakakis 1988,
FGHS23 = Fearnley, Goldberg, Hollender, Savani, J. ACM 70(1), 2023
(arXiv:2011.01929), HR23 = Hollender and Rubinstein, four-agent envy-free
cake cutting, CD06 = Chen and Deng, ECCC TR06-037, CDT09 = Chen, Deng, Teng,
J. ACM 56(3), 2009.

| Paper item | Lean declaration | File | Status |
|---|---|---|---|
| DFHM24 Def. 1: node values 0, 1, ⊥ | `TfnpLean.PureCircuit.Value` | `TfnpLean/PureCircuit.lean` | drafted |
| DFHM24 Def. 1: gate (NOR, PURIFY) | `TfnpLean.PureCircuit.Gate` | `TfnpLean/PureCircuit.lean` | drafted |
| DFHM24 Def. 1: instance (gate set, distinct nodes and exactly-one rule as fields) | `TfnpLean.PureCircuit.Instance` | `TfnpLean/PureCircuit.lean` | drafted |
| DFHM24 Def. 1: every node output of exactly one gate | `TfnpLean.PureCircuit.OutputUnique` | `TfnpLean/PureCircuit.lean` | drafted |
| DFHM24 Def. 1: NOR satisfied | `TfnpLean.PureCircuit.Gate.Satisfied` | `TfnpLean/PureCircuit.lean` | drafted |
| DFHM24 Def. 1: PURIFY satisfied | `TfnpLean.PureCircuit.Gate.Satisfied` | `TfnpLean/PureCircuit.lean` | drafted |
| DFHM24 Def. 1: solution | `TfnpLean.PureCircuit.Instance.IsSolution` | `TfnpLean/PureCircuit.lean` | drafted |
| DFHM24 §2.1: gates COPY, NOT, OR, AND, NAND | `TfnpLean.PureCircuit.Gate` | `TfnpLean/PureCircuit.lean` | drafted |
| DFHM24 §2.1: COPY, NOT, OR, AND, NAND satisfied | `TfnpLean.PureCircuit.Gate.Satisfied` | `TfnpLean/PureCircuit.lean` | drafted |
| DFHM24 Cor. 2.2: choice of gate types | `TfnpLean.PureCircuit.GateType`, `TfnpLean.PureCircuit.norPurify`, field `Instance.allowed` | `TfnpLean/PureCircuit.lean` | drafted |
| DFHM24 Cor. 2.2 proof: NOT from PURIFY and NAND, NOR from OR and NOT | `TfnpLean.PureCircuit.Tests.notGadget`, `TfnpLean.PureCircuit.Tests.norGadget` | `TfnpLean/Tests/PureCircuit.lean` | drafted |
| DFHM24 Cor. 2.2: variants reduce to NOR + PURIFY | | `TfnpLean/Results/PureCircuitVariants.lean` | planned |
| DFHM24 Thm. 2.1: Pure-Circuit in PPAD | | `TfnpLean/Results/PureCircuitInPPAD.lean` | planned, proof through ε-GCircuit (rows below) |
| DFHM24 Thm. 2.1: Pure-Circuit PPAD-hard | | `TfnpLean/Results/PureCircuitPPADHard.lean` | planned, proof along the chain below (D6 to revise) |
| DFHM24 Cor. 2.3: structural restrictions | | | out of scope |
| DFHM24 Def. 2 (§3.1, p. 10): StrongSperner, grid, labelling and boundary conditions | `TfnpLean.StrongSperner.BoundaryHigh` | `TfnpLean/StrongSperner.lean` | frozen, D23 |
| DFHM24 Def. 2 (§3.1, p. 10): StrongSperner, output of N points | `TfnpLean.StrongSperner.Candidate` | `TfnpLean/StrongSperner.lean` | frozen, D23 |
| DFHM24 Def. 2 (§3.1, p. 10): StrongSperner, distance condition | `TfnpLean.StrongSperner.Close` | `TfnpLean/StrongSperner.lean` | frozen, D23 |
| DFHM24 Def. 2 (§3.1, p. 10): StrongSperner, cover condition | `TfnpLean.StrongSperner.Cover` | `TfnpLean/StrongSperner.lean` | frozen, D23 |
| DFHM24 Def. 2 (§3.1, p. 10): StrongSperner instance (labelling as a function, boundary conditions as fields; circuit open, D23) | `TfnpLean.StrongSperner.Instance` | `TfnpLean/StrongSperner.lean` | frozen, D23 |
| DFHM24 Def. 2 (§3.1, p. 10): solution of a StrongSperner instance | `TfnpLean.StrongSperner.Instance.IsSolution` | `TfnpLean/StrongSperner.lean` | frozen, D23 |
| DFHM24 Remark 3 (p. 11), CD06: End-of-Line reduces to 2D Sperner | | | planned, own definition or StrongSperner with N = 2 open |
| DFHM24 Remark 3 (p. 11), CDT09: 2D Sperner reduces to StrongSperner (snake embedding) | | | planned |
| DFHM24 §3.2, Lemmas 3.2 to 3.6: StrongSperner reduces to Pure-Circuit | | | planned |
| DFHM24 Def. 3: ε-GCircuit | | | planned |
| DFHM24 §4.1: Pure-Circuit reduces to ε-GCircuit | | | planned |
| CDT09 Lemma 5.7, Pap94: ε-GCircuit in PPAD | | | planned, proved or cited open |
| DFHM24 App. A.1: all-garbage not a solution with PURIFY | `TfnpLean.PureCircuit.Tests.norCycle` | `TfnpLean/Tests/PureCircuit.lean` | drafted (MF1) |
| DGP09 §3.1 p. 201: search problem (inputs, solution sets; types in place of strings, D24) | `TfnpLean.SearchProblem` | `TfnpLean/SearchProblem.lean` | drafted |
| MP91 §1: total search problem | | `TfnpLean/SearchProblem.lean` | planned |
| MP91 §1: FP | | `TfnpLean/PolyTime.lean` | planned, model open (D5) |
| MP91 §1: TFNP | | `TfnpLean/TFNP.lean` | planned |
| Pap94 §2: polynomial-time reduction | | `TfnpLean/Reduction.lean` | planned |
| Sanity: reductions compose, the identity is a reduction | | `TfnpLean/Reduction.lean` | planned |
| DGP09 §3.1 p. 202: vertices {0,1}^n, 0^n | `TfnpLean.EndOfLine.Vertex`, `TfnpLean.EndOfLine.zeros` | `TfnpLean/EndOfLine.lean` | checked |
| DGP09 §3.1 p. 202: End-of-Line solution condition (on functions) | `TfnpLean.EndOfLine.IsSolution` | `TfnpLean/EndOfLine.lean` | checked |
| DGP09 §3.1 p. 202: edge x → y iff y = S(x) and x = P(y); sink, source | `TfnpLean.EndOfLine.Edge`, `TfnpLean.EndOfLine.IsSink`, `TfnpLean.EndOfLine.IsSource` | `TfnpLean/EndOfLine.lean` | checked |
| DGP09 §3.1 p. 202: End-of-Line instance (two circuits, P(0^n) = 0^n ≠ S(0^n) as a field) | `TfnpLean.EndOfLine.Instance` | `TfnpLean/EndOfLine.lean` | checked, D13 and D18 proposed |
| DGP09 §3.1 p. 202: solution of an instance | `TfnpLean.EndOfLine.Instance.IsSolution` | `TfnpLean/EndOfLine.lean` | checked |
| DGP09 §3.1 p. 202: indegree and outdegree at most 1 | `TfnpLean.EndOfLine.edge_out_unique`, `TfnpLean.EndOfLine.edge_in_unique` | `TfnpLean/Results/EndOfLineTotal.lean` | drafted, proved |
| DGP09 §3.1 p. 202: "a sink, or a source other than 0^n" equals the formula | `TfnpLean.EndOfLine.isSink_iff`, `TfnpLean.EndOfLine.isSource_iff`, `TfnpLean.EndOfLine.isSolution_iff_isSink_or_isSource` | `TfnpLean/Results/EndOfLineTotal.lean` | drafted, proved (D17 bridge) |
| DGP09 §3.1 p. 202: 0^n is a source | `TfnpLean.EndOfLine.Instance.isSource_zeros` | `TfnpLean/Results/EndOfLineTotal.lean` | drafted, proved |
| Pap94 §2: PPAD, PPAD-hard, PPAD-complete | | `TfnpLean/PPAD.lean` | planned, as a reduction closure (D14) |
| DGP09 §3.1 p. 202, Pap94 §2: End-of-Line is total | `TfnpLean.EndOfLine.exists_isSink`, `TfnpLean.EndOfLine.Instance.exists_isSolution` | `TfnpLean/Results/EndOfLineTotal.lean` | drafted, proved (D21) |
| Folklore: circuit evaluation in polynomial time | | `TfnpLean/Results/CircuitEvalPolyTime.lean` | planned, depends on D5 |
| Pap94: PPAD ⊆ TFNP | | `TfnpLean/Results/PPADSubsetTFNP.lean` | planned |
| Pap94: Sperner in PPAD (statement) | | | planned |
| FGHS23 Def. 2 (p. 13): Localopt | | | planned, stretch, variant to choose (D15) |
| JPY88 §2, FGHS23 §3.1: PLS | | | planned, stretch, as a reduction closure (D14) |
| Pap94: PPA, PPP, PPADS; FGHS23: CLS | | | planned, stretch |
| BFGS26: main theorem restated with library primitives | | `TfnpLean/Validation/SparseWinLose.lean` | planned, stretch (application) |
| HR23: envy-free cake cutting | | | out of scope (query model, not an input-based search problem) |
