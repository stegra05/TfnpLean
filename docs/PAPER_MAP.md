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
| DFHM24 Def. 1: node values 0, 1, ⊥ | `TfnpLean.PureCircuit.Value` | `TfnpLean/PureCircuit.lean` | frozen |
| DFHM24 Def. 1: gate (NOR, PURIFY) | `TfnpLean.PureCircuit.Gate` | `TfnpLean/PureCircuit.lean` | frozen |
| DFHM24 Def. 1: instance (gate set, distinct nodes and exactly-one rule as fields) | `TfnpLean.PureCircuit.Instance` | `TfnpLean/PureCircuit.lean` | frozen |
| DFHM24 Def. 1: every node output of exactly one gate | `TfnpLean.PureCircuit.OutputUnique` | `TfnpLean/PureCircuit.lean` | frozen |
| DFHM24 Def. 1: NOR satisfied | `TfnpLean.PureCircuit.Gate.Satisfied` | `TfnpLean/PureCircuit.lean` | frozen |
| DFHM24 Def. 1: PURIFY satisfied | `TfnpLean.PureCircuit.Gate.Satisfied` | `TfnpLean/PureCircuit.lean` | frozen |
| DFHM24 Def. 1: solution | `TfnpLean.PureCircuit.Instance.IsSolution` | `TfnpLean/PureCircuit.lean` | frozen |
| DFHM24 §2.1: gates COPY, NOT, OR, AND, NAND | `TfnpLean.PureCircuit.Gate` | `TfnpLean/PureCircuit.lean` | frozen |
| DFHM24 §2.1: COPY, NOT, OR, AND, NAND satisfied | `TfnpLean.PureCircuit.Gate.Satisfied` | `TfnpLean/PureCircuit.lean` | frozen |
| DFHM24 Cor. 2.2: choice of gate types | `TfnpLean.PureCircuit.GateType`, `TfnpLean.PureCircuit.norPurify`, field `Instance.allowed` | `TfnpLean/PureCircuit.lean` | frozen |
| DFHM24 Cor. 2.2 proof: NOT from PURIFY and NAND, NOR from OR and NOT | `TfnpLean.PureCircuit.Tests.notGadget`, `TfnpLean.PureCircuit.Tests.norGadget` | `TfnpLean/Tests/PureCircuit.lean` | drafted |
| DFHM24 Cor. 2.2, first case: NOR + PURIFY reduces to PURIFY + NOT + OR (D26) | `TfnpLean.PureCircuit.norToPurifyNotOr`, `TfnpLean.PureCircuit.Instance.replaceNor` | `TfnpLean/Results/PureCircuitVariants.lean` | drafted, proved (no running time) |
| DFHM24 Cor. 2.2 proof: NOR from OR and NOT | `TfnpLean.PureCircuit.Gate.nor_of_or_not` | `TfnpLean/Results/PureCircuitVariants.lean` | drafted, proved |
| DFHM24 Cor. 2.2: NOR + PURIFY reduces to the other gate sets (NAND; NOT with AND) | | `TfnpLean/Results/PureCircuitVariants.lean` | planned |
| DFHM24 Thm. 2.1: Pure-Circuit in PPAD | `PureCircuit.complete_PPAD` | `TfnpLean/Results/PureCircuitInPPAD.lean` | drafted, proved |
| DFHM24 §4.1: Pure-Circuit to Bimatrix-Nash | `PureCircuit.reducesTo_bimatrixNash` | `TfnpLean/Results/PureCircuitToBimatrixPolyTime.lean` | drafted, proved |
| CD06 / LH64: Bimatrix-Nash to End-of-Line (oriented Lemke-Howson) | `BimatrixNash.reducesTo_endOfLine` | `TfnpLean/Results/BimatrixNashToEndOfLinePolyTime.lean` | drafted, proved |
| Bimatrix-Nash PPAD-completeness | `BimatrixNash.complete_PPAD` | `TfnpLean/Results/PureCircuitInPPAD.lean` | drafted, proved |
| DFHM24 Thm. 2.1: Pure-Circuit PPAD-hard | `TfnpLean.PureCircuit.endOfLine_reducesTo_pureCircuit`, `TfnpLean.PureCircuit.hard_PPAD`, `TfnpLean.PureCircuit.hard_PPAD_purifyNotOr` | `TfnpLean/Results/PureCircuitPPADHard.lean` | drafted, proved |
| DFHM24 Thm. 3.1: StrongSperner (`M` unary and binary) PPAD-hard | `TfnpLean.StrongSperner.endOfLine_reducesTo_unary`, `TfnpLean.StrongSperner.hard_PPAD_unary`, `TfnpLean.StrongSperner.hard_PPAD_binary` | `TfnpLean/Results/PureCircuitPPADHard.lean` | drafted, proved |
| DFHM24 Cor. 2.3: structural restrictions | | | out of scope |
| DFHM24 Def. 2 (§3.1, p. 10): StrongSperner, grid, labelling and boundary conditions | `TfnpLean.StrongSperner.BoundaryHigh` | `TfnpLean/StrongSperner.lean` | frozen, D23 |
| DFHM24 Def. 2 (§3.1, p. 10): StrongSperner, output of N points | `TfnpLean.StrongSperner.Candidate` | `TfnpLean/StrongSperner.lean` | frozen, D23 |
| DFHM24 Def. 2 (§3.1, p. 10): StrongSperner, distance condition | `TfnpLean.StrongSperner.Close` | `TfnpLean/StrongSperner.lean` | frozen, D23 |
| DFHM24 Def. 2 (§3.1, p. 10): StrongSperner, cover condition | `TfnpLean.StrongSperner.Cover` | `TfnpLean/StrongSperner.lean` | frozen, D23 |
| DFHM24 Def. 2 (§3.1, p. 10): StrongSperner instance (labelling as a function, boundary conditions as fields; circuit open, D23) | `TfnpLean.StrongSperner.Instance` | `TfnpLean/StrongSperner.lean` | frozen, D23 |
| DFHM24 Def. 2 (§3.1, p. 10): solution of a StrongSperner instance | `TfnpLean.StrongSperner.Instance.IsSolution` | `TfnpLean/StrongSperner.lean` | frozen, D23 |
| DFHM24 Remark 3 (p. 11), CD06 Def. 8 (p. 6): the problem between End-of-Line and Sperner in two dimensions, as lines on a grid (own definition, not RLEAFD; D33, proposed) | `TfnpLean.GridLines.Edge`, `TfnpLean.GridLines.IsLeaf`, `TfnpLean.GridLines.IsSolution`, `TfnpLean.GridLines.Instance`, `TfnpLean.GridLines.Instance.IsSolution` | `TfnpLean/GridLines.lean` | drafted |
| Sanity: reading the bits of a grid point gives the point back | `TfnpLean.GridLines.bitsPoint_pointBits`, `TfnpLean.GridLines.pointBits_injective` | `TfnpLean/GridLines.lean` | drafted, proved |
| Lines on a grid as a search problem and written down (D25, D27, D33) | `TfnpLean.GridLines.problem`, `TfnpLean.GridLines.encoded` | `TfnpLean/Problems.lean`, `TfnpLean/GridLinesEncoded.lean` | drafted |
| Sanity: a point of the grid has at most one edge out and one edge in; a leaf has exactly one of the two | `TfnpLean.GridLines.outDegree_eq`, `TfnpLean.GridLines.inDegree_eq`, `TfnpLean.GridLines.isLeaf_iff` | `TfnpLean/Results/GridLinesDegree.lean` | drafted, proved |
| CD06 §4 and Fig. 2 (pp. 6 to 7): an End-of-Line graph drawn on a grid, crossings rewired (own layout: cells of side 4, vertices on the diagonal, L-shaped routes, feeder; D33) | `TfnpLean.GridDrawing.outRule`, `TfnpLean.GridDrawing.inRule`, `TfnpLean.GridDrawing.succ`, `TfnpLean.GridDrawing.pred` | `TfnpLean/Results/GridDrawing.lean` | drafted |
| The drawing: both tables describe the same edges; a point with exactly one edge is the place of a vertex with exactly one edge | `TfnpLean.GridDrawing.inDir_move`, `TfnpLean.GridDrawing.outDir_opp_move`, `TfnpLean.GridDrawing.succ_ne_pred`, `TfnpLean.GridDrawing.exists_center_of_isSome_ne` | `TfnpLean/Results/GridDrawing.lean` | drafted, proved |
| DFHM24 Remark 3 (p. 11), CD06 §4: End-of-Line reduces to lines on a grid, correctness of the back-map | `TfnpLean.GridLines.IsDrawing`, `TfnpLean.EndOfLine.back`, `TfnpLean.EndOfLine.isSolution_back` | `TfnpLean/Results/EndOfLineToGridLines.lean` | drafted, proved |
| DFHM24 Remark 3 (p. 11), CD06 §4: End-of-Line reduces to lines on a grid in polynomial time (circuits from cslib-frontier's compilation theorem, D33) | `TfnpLean.EndOfLine.toGridLines`, `TfnpLean.EndOfLine.reducesTo_gridLines` | `TfnpLean/Results/EndOfLineToGridLinesPolyTime.lean` | drafted, proved |
| DFHM24 Remark 3 (p. 11), CD06 §5 (redone for `{-1, +1}²`): three-lane four-label painting on `[4K + 2]²`, boundary conditions, disjoint side lanes, opposite pair only at a leaf (D34, proposed) | `TfnpLean.ThreeLane.IsGridGraph`, `TfnpLean.ThreeLane.road`, `TfnpLean.ThreeLane.label`, `TfnpLean.ThreeLane.not_inLeft_and_inRight`, `TfnpLean.ThreeLane.exists_leaf_of_opposite` | `TfnpLean/Results/ThreeLaneLabelling.lean` | drafted, proved |
| DFHM24 Remark 3 (p. 11), CD06 §5 (redone): lines on a grid reduce to StrongSperner with `N = 2`, correctness of the painting and mod-4 back-map (D34, proposed) | `TfnpLean.GridLines.isGridGraph_of_start`, `TfnpLean.GridLines.threeLaneLabelling`, `TfnpLean.GridLines.backStrongSperner`, `TfnpLean.GridLines.isSolution_backStrongSperner` | `TfnpLean/Results/GridLinesToStrongSperner.lean` | drafted, proved |
| DFHM24 Remark 3 (p. 11), CD06 §5 (redone): lines on a grid reduce to StrongSperner with `N = 2` in polynomial time (circuit from cslib-frontier's compilation theorem, D34, proposed) | `TfnpLean.GridLines.toStrongSpernerTwoDim`, `TfnpLean.GridLines.reducesTo_strongSpernerTwoDim` | `TfnpLean/Results/GridLinesToStrongSpernerPolyTime.lean` | drafted, proved |
| DFHM24 Remark 3 (p. 11), CDT09 §7, DFHM22a §4.2: three-stretch snake fold to side `6`, square property, schedule, 1D fold chain, boundary conditions and 2D back-map correctness (D35, proposed) | `TfnpLean.StrongSperner.Snake.phi0`, `TfnpLean.StrongSperner.Snake.sigma0`, `TfnpLean.StrongSperner.Snake.phi0_close_of_mixed`, `TfnpLean.StrongSperner.Snake.snakeLabelling`, `TfnpLean.StrongSperner.Snake.isSolution_backSnake` | `TfnpLean/Results/SnakeEmbedding.lean` | drafted, proved |
| DFHM24 Remark 3 (p. 11), CDT09 §7, DFHM22a §4.2: StrongSperner (`N = 2`, `M` binary) reduces to StrongSperner (`M = 6` unary) in polynomial time by snake embedding (circuit from cslib-frontier's compilation theorem, D35, proposed) | `TfnpLean.StrongSperner.toUnary`, `TfnpLean.StrongSperner.twoDim_reducesTo_unary` | `TfnpLean/Results/SnakeEmbeddingPolyTime.lean` | drafted, proved |
| DFHM24 §2.1, Cor. 2.2: Pure-Circuit over `{PURIFY, COPY, NOT, OR, AND}` reduces to `{NOR, PURIFY}` in polynomial time (D36, proposed) | `TfnpLean.PureCircuit.richGates`, `TfnpLean.PureCircuit.richToNorPurifyPolyTime`, `TfnpLean.PureCircuit.richToNorPurify_reducesTo` | `TfnpLean/Results/PureCircuitRichToNor.lean` | drafted, proved |
| DFHM24 §3.2, Lemmas 3.2 to 3.6: StrongSperner reduces to Pure-Circuit (construction and correctness, D36, proposed) | `TfnpLean.StrongSperner.ToPureCircuit.selection_close`, `TfnpLean.StrongSperner.ToPureCircuit.goodCopies_cover`, `TfnpLean.StrongSperner.ToPureCircuit.backPureCircuit`, `TfnpLean.StrongSperner.ToPureCircuit.isSolution_backPureCircuit` | `TfnpLean/Results/StrongSpernerToPureCircuit.lean` | drafted, proved |
| DFHM24 §3.2, Lemmas 3.2 to 3.6: StrongSperner (`M` unary) reduces to Pure-Circuit (`{NOR, PURIFY}`) in polynomial time (D36, proposed) | `TfnpLean.StrongSperner.toPureCircuitRich`, `TfnpLean.StrongSperner.toPureCircuit`, `TfnpLean.StrongSperner.unary_reducesTo_pureCircuit` | `TfnpLean/Results/StrongSpernerToPureCircuitPolyTime.lean` | drafted, proved |
| DFHM24 Def. 3: ε-GCircuit | | | planned |
| DFHM24 §4.1: Pure-Circuit reduces to ε-GCircuit | | | planned |
| CDT09 Lemma 5.7, Pap94: ε-GCircuit in PPAD | | | planned, proved or cited open |
| DFHM24 App. A.1: all-garbage not a solution with PURIFY | `TfnpLean.PureCircuit.Tests.norCycle` | `TfnpLean/Tests/PureCircuit.lean` | drafted (MF1) |
| DGP09 §3.1 p. 201: search problem (inputs, solution sets; types in place of strings, D24; candidates depend on the input, D25) | `TfnpLean.SearchProblem` | `TfnpLean/SearchProblem.lean` | drafted |
| DGP09 §3.1 p. 201 (MP91 §1): total search problem | `TfnpLean.SearchProblem.IsTotal` | `TfnpLean/SearchProblem.lean` | drafted |
| DGP09 §3.1 pp. 201 to 202 (Pap94 §2): reduction, the pair f, g and correctness (back-map sees the input, D24; its type names f(x), D25) | `TfnpLean.Reduction` | `TfnpLean/Reduction.lean` | drafted |
| DGP09 §3.1 p. 202: correctness asks for every solution of f(x), not one | `TfnpLean.Reduction.Tests.no_reduction_with_identity_maps` | `TfnpLean/Tests/Reduction.lean` | drafted (M1) |
| Sanity: without a bound on the maps, every total problem reduces to every problem with an input | `TfnpLean.Reduction.nonempty_of_isTotal` | `TfnpLean/Results/ReductionUntimed.lean` | drafted, proved |
| DGP09 §3.1 p. 202: End-of-Line as a search problem, inputs of every size (D25) | `TfnpLean.EndOfLine.problem` | `TfnpLean/Problems.lean` | drafted |
| DGP09 §3.1 p. 202: End-of-Line is a total search problem | `TfnpLean.EndOfLine.problem_isTotal` | `TfnpLean/Problems.lean` | drafted, proved |
| DFHM24 Def. 2 (p. 10): StrongSperner as a search problem, N ≥ 2 and M ≥ 2 part of the input (D25, D32) | `TfnpLean.StrongSperner.problem` | `TfnpLean/Problems.lean` | drafted |
| DFHM24 Def. 1, Cor. 2.2: Pure-Circuit with gate set S as a search problem (D25) | `TfnpLean.PureCircuit.problem` | `TfnpLean/Problems.lean` | drafted |
| MP91 §1: FP | | `TfnpLean/PolyTime.lean` | planned, model open (D5) |
| DGP09 §3.1 p. 201: the two cost conditions of a search problem (short solutions, checkable in polynomial time) | `TfnpLean.EncodedProblem.PolyBalanced`, `TfnpLean.EncodedProblem.PolyVerifiable`, `TfnpLean.FNP` | `TfnpLean/TFNP.lean` | drafted (D27) |
| DGP09 §3.1 p. 201, MP91 §1: TFNP | `TfnpLean.TFNP` | `TfnpLean/TFNP.lean` | drafted (D27) |
| DGP09 §3.1 p. 202: a class as the total search problems reducible to one problem; hard, complete (D14) | `TfnpLean.classOf`, `TfnpLean.Hard`, `TfnpLean.Complete` | `TfnpLean/TFNP.lean` | drafted |
| Sanity: the defining problem is complete for its class; hardness travels forwards, membership backwards | `TfnpLean.complete_classOf_self`, `TfnpLean.Hard.of_reducesTo`, `TfnpLean.mem_classOf_of_reducesTo` | `TfnpLean/TFNP.lean` | drafted, proved |
| DFHM24 Def. 2 p. 10: StrongSperner with the labelling given by a Boolean circuit (D29, D32) | `TfnpLean.StrongSperner.CircuitInstance`, `TfnpLean.StrongSperner.labelling`, `TfnpLean.StrongSperner.circuitProblem` | `TfnpLean/StrongSpernerEncoded.lean` | drafted |
| DFHM24 Thm. 3.1 and Remark 3: `M` in binary and `M` in unary as two problems (D29) | `TfnpLean.StrongSperner.encodedBinary`, `TfnpLean.StrongSperner.encodedUnary` | `TfnpLean/StrongSpernerEncoded.lean` | drafted |
| DFHM24 Remark 3 p. 11: StrongSperner with `N = 2`, `M ≥ 2` and `M` in binary (D30, D32) | `TfnpLean.StrongSperner.twoDimProblem`, `TfnpLean.StrongSperner.encodedTwoDim` | `TfnpLean/StrongSpernerEncoded.lean` | drafted |
| Sanity: the two-dimensional problem is a special case of `M` in binary | `TfnpLean.StrongSperner.twoDimToBinary`, `TfnpLean.StrongSperner.twoDim_reducesTo_binary` | `TfnpLean/StrongSpernerEncoded.lean` | drafted, proved |
| Sanity: different points are written differently; circuits to functions | `TfnpLean.StrongSperner.pointBits_injective`, `TfnpLean.StrongSperner.circuitToFunction` | `TfnpLean/StrongSpernerEncoded.lean` | drafted, proved |
| DFHM24 Thm. 3.1: StrongSperner with `M` in unary reduces to `M` in binary | | `TfnpLean/StrongSpernerEncoded.lean` | planned |
| DFHM24 Def. 1, Cor. 2.2: Pure-Circuit written down, inputs as lists of gates (D28) | `TfnpLean.PureCircuit.ListInstance`, `TfnpLean.PureCircuit.listProblem`, `TfnpLean.PureCircuit.encoded` | `TfnpLean/PureCircuitEncoded.lean` | drafted |
| Sanity: Pure-Circuit on lists and on sets reduce to each other | `TfnpLean.PureCircuit.listToSet`, `TfnpLean.PureCircuit.setToList` | `TfnpLean/PureCircuitEncoded.lean` | drafted, proved (no running time) |
| DFHM24 Cor. 2.2, first case, in polynomial time (D26, D28) | `TfnpLean.PureCircuit.norToPurifyNotOrPolyTime`, `TfnpLean.PureCircuit.reducesTo_purifyNotOr` | `TfnpLean/Results/PureCircuitVariantsPolyTime.lean` | drafted, proved |
| DGP09 §3.1 pp. 201 to 202 (Pap94 §2): polynomial-time reduction, on encoded problems (D27) | `TfnpLean.EncodedProblem`, `TfnpLean.PolyTimeReduction`, `TfnpLean.ReducesTo` | `TfnpLean/PolyTime.lean` | drafted |
| Sanity: polynomial-time reductions compose, the identity is one; totality travels backwards | `TfnpLean.PolyTimeReduction.trans`, `TfnpLean.PolyTimeReduction.refl`, `TfnpLean.ReducesTo.isTotal` | `TfnpLean/PolyTime.lean` | drafted, proved |
| Sanity: reductions compose, the identity is a reduction | `TfnpLean.Reduction.trans`, `TfnpLean.Reduction.refl` | `TfnpLean/Reduction.lean` | drafted |
| DGP09 §3.1 p. 202: vertices {0,1}^n, 0^n | `TfnpLean.EndOfLine.Vertex`, `TfnpLean.EndOfLine.zeros` | `TfnpLean/EndOfLine.lean` | frozen |
| DGP09 §3.1 p. 202: End-of-Line solution condition (on functions) | `TfnpLean.EndOfLine.IsSolution` | `TfnpLean/EndOfLine.lean` | frozen |
| DGP09 §3.1 p. 202: edge x → y iff y = S(x) and x = P(y); sink, source | `TfnpLean.EndOfLine.Edge`, `TfnpLean.EndOfLine.IsSink`, `TfnpLean.EndOfLine.IsSource` | `TfnpLean/EndOfLine.lean` | frozen |
| DGP09 §3.1 p. 202: End-of-Line instance (two circuits, P(0^n) = 0^n ≠ S(0^n) as a field) | `TfnpLean.EndOfLine.Instance` | `TfnpLean/EndOfLine.lean` | frozen |
| DGP09 §3.1 p. 202: solution of an instance | `TfnpLean.EndOfLine.Instance.IsSolution` | `TfnpLean/EndOfLine.lean` | frozen |
| DGP09 §3.1 p. 202: indegree and outdegree at most 1 | `TfnpLean.EndOfLine.edge_out_unique`, `TfnpLean.EndOfLine.edge_in_unique` | `TfnpLean/Results/EndOfLineTotal.lean` | drafted, proved |
| DGP09 §3.1 p. 202: "a sink, or a source other than 0^n" equals the formula | `TfnpLean.EndOfLine.isSink_iff`, `TfnpLean.EndOfLine.isSource_iff`, `TfnpLean.EndOfLine.isSolution_iff_isSink_or_isSource` | `TfnpLean/Results/EndOfLineTotal.lean` | drafted, proved (D17 bridge) |
| DGP09 §3.1 p. 202: 0^n is a source | `TfnpLean.EndOfLine.Instance.isSource_zeros` | `TfnpLean/Results/EndOfLineTotal.lean` | drafted, proved |
| DGP09 §3.1 p. 202 (Pap94 §2): PPAD, the total search problems reducible to End-of-Line (D14) | `TfnpLean.PPAD`, `TfnpLean.EndOfLine.encoded` | `TfnpLean/PPAD.lean` | drafted (D27) |
| DGP09 §3.1 p. 202: End-of-Line is in FNP (short solutions, checkable by evaluating the circuits) | `EndOfLine.encoded_mem_FNP` | `TfnpLean/Results/EndOfLineFNP.lean` | drafted, proved |
| End-of-Line is PPAD-complete | `TfnpLean.EndOfLine.complete_PPAD` | `TfnpLean/PPAD.lean` | drafted, proved under the hypothesis of the row above |
| DGP09 §3.1 p. 202, Pap94 §2: End-of-Line is total | `TfnpLean.EndOfLine.exists_isSink`, `TfnpLean.EndOfLine.Instance.exists_isSolution` | `TfnpLean/Results/EndOfLineTotal.lean` | drafted, proved (D21) |
| Folklore: circuit evaluation in polynomial time | | `TfnpLean/Results/CircuitEvalPolyTime.lean` | planned, depends on D5 |
| Pap94: PPAD ⊆ TFNP | `TfnpLean.PPAD_subset_TFNP` | `TfnpLean/PPAD.lean` | drafted, proved (by definition of the class) |
| Pap94: Sperner in PPAD (statement) | | | planned |
| FGHS23 Def. 2 (p. 13): Localopt | | | planned, stretch, variant to choose (D15) |
| JPY88 §2, FGHS23 §3.1: PLS | | | planned, stretch, as a reduction closure (D14) |
| Pap94: PPA, PPP, PPADS; FGHS23: CLS | | | planned, stretch |
| BFGS26: main theorem restated with library primitives | | `TfnpLean/Validation/SparseWinLose.lean` | planned, stretch (application) |
| HR23: envy-free cake cutting | | | out of scope (query model, not an input-based search problem) |
