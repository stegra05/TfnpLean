/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.PPAD
public import TfnpLean.Results.EndOfLineToGridLinesPolyTime
public import TfnpLean.Results.GridLinesToStrongSpernerPolyTime
public import TfnpLean.Results.SnakeEmbeddingPolyTime
public import TfnpLean.Results.StrongSpernerToPureCircuitPolyTime
public import TfnpLean.Results.PureCircuitVariantsPolyTime

/-!
# Result: Pure-Circuit is PPAD-hard

Composes the four polynomial-time reductions of the hardness chain:

1. Arrow a (`EndOfLine.reducesTo_gridLines`): End-of-Line reduces to lines on a grid
   [CD06, Section 4].
2. Arrow b (`GridLines.reducesTo_strongSpernerTwoDim`): lines on a grid reduce to
   StrongSperner in two dimensions with `M` in binary [CD06, Section 5, redone for
   `{-1, +1}²`].
3. Arrow c (`StrongSperner.twoDim_reducesTo_unary`): StrongSperner with `N = 2` and `M` in
   binary reduces to StrongSperner with `M` in unary via the snake embedding [DFHM24,
   Remark 3; CDT09, Section 7; DFHM22a, Section 4.2].
4. Arrow d (`StrongSperner.unary_reducesTo_pureCircuit`): StrongSperner with `M` in unary
   reduces to Pure-Circuit over `{NOR, PURIFY}` [DFHM24, Section 3.2].

By `TfnpLean.hard_classOf_self` and `TfnpLean.Hard.of_reducesTo`, End-of-Line is hard for
`PPAD` unconditionally, and hardness travels along the chain to StrongSperner (both binary
and unary `M`, [DFHM24, Theorem 3.1]) and Pure-Circuit over `{NOR, PURIFY}` ([DFHM24,
Theorem 2.1, hardness half]) as well as `{PURIFY, NOT, OR}` ([DFHM24, Corollary 2.2, first
case]).

## Main statements

* `StrongSperner.endOfLine_reducesTo_twoDim`, `StrongSperner.hard_PPAD_twoDim`,
  `StrongSperner.hard_PPAD_binary`: PPAD-hardness of two-dimensional and binary-`M`
  StrongSperner.
* `StrongSperner.endOfLine_reducesTo_unary`, `StrongSperner.hard_PPAD_unary`:
  PPAD-hardness of unary-`M` StrongSperner [DFHM24, Theorem 3.1].
* `PureCircuit.endOfLine_reducesTo_pureCircuit`, `PureCircuit.hard_PPAD`:
  PPAD-hardness of Pure-Circuit over `{NOR, PURIFY}` [DFHM24, Theorem 2.1].
* `PureCircuit.hard_PPAD_purifyNotOr`: PPAD-hardness of Pure-Circuit over
  `{PURIFY, NOT, OR}` [DFHM24, Corollary 2.2].

## References

* [A. Deligkas, J. Fearnley, A. Hollender, T. Melissourgos, *Pure-Circuit: Tight
  Inapproximability for PPAD*, J. ACM 71(5), 2024, Theorem 2.1, Corollary 2.2,
  Theorem 3.1 and Section 3][DFHM24]
-/

@[expose] public section

namespace TfnpLean.StrongSperner

/-- End-of-Line reduces in polynomial time to StrongSperner with `N = 2` and `M` in binary
(arrows a and b). -/
theorem endOfLine_reducesTo_twoDim :
    ReducesTo EndOfLine.encoded encodedTwoDim :=
  EndOfLine.reducesTo_gridLines.trans GridLines.reducesTo_strongSpernerTwoDim

/-- StrongSperner with `N = 2` and `M` in binary is PPAD-hard [DFHM24, Remark 3]. -/
theorem hard_PPAD_twoDim : Hard PPAD encodedTwoDim :=
  (hard_classOf_self EndOfLine.encoded).of_reducesTo endOfLine_reducesTo_twoDim

/-- StrongSperner with `M` in binary is PPAD-hard [DFHM24, Theorem 3.1]. -/
theorem hard_PPAD_binary : Hard PPAD encodedBinary :=
  hard_PPAD_twoDim.of_reducesTo twoDim_reducesTo_binary

/-- End-of-Line reduces in polynomial time to StrongSperner with `M` in unary
(arrows a, b and c). -/
theorem endOfLine_reducesTo_unary :
    ReducesTo EndOfLine.encoded encodedUnary :=
  endOfLine_reducesTo_twoDim.trans twoDim_reducesTo_unary

/-- StrongSperner with `M` in unary is PPAD-hard [DFHM24, Theorem 3.1, p. 10]. -/
theorem hard_PPAD_unary : Hard PPAD encodedUnary :=
  (hard_classOf_self EndOfLine.encoded).of_reducesTo endOfLine_reducesTo_unary

end TfnpLean.StrongSperner

namespace TfnpLean.PureCircuit

/-- End-of-Line reduces in polynomial time to Pure-Circuit over `{NOR, PURIFY}`
(arrows a, b, c and d). -/
theorem endOfLine_reducesTo_pureCircuit :
    ReducesTo EndOfLine.encoded (encoded norPurify) :=
  StrongSperner.endOfLine_reducesTo_unary.trans StrongSperner.unary_reducesTo_pureCircuit

/-- Pure-Circuit over `{NOR, PURIFY}` is PPAD-hard [DFHM24, Theorem 2.1, hardness half]. -/
theorem hard_PPAD : Hard PPAD (encoded norPurify) :=
  (hard_classOf_self EndOfLine.encoded).of_reducesTo endOfLine_reducesTo_pureCircuit

/-- Pure-Circuit over `{PURIFY, NOT, OR}` is PPAD-hard
[DFHM24, Corollary 2.2, first case]. -/
theorem hard_PPAD_purifyNotOr : Hard PPAD (encoded purifyNotOr) :=
  hard_PPAD.of_reducesTo reducesTo_purifyNotOr

end TfnpLean.PureCircuit
