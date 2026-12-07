/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.EndOfLine
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Lines on a grid

The problem that End-of-Line is reduced to on the way to StrongSperner in two dimensions
[DFHM24, Remark 3, p. 11]: End-of-Line on the points of a `2^m` by `2^m` grid, where an
edge counts only if it is a unit step along one of the two axes and has no edge running
back along it, and a solution is a point with exactly one edge, other than the origin.

Chen and Deng take this step with the problem RLEAFD [CD06, Definition 8, p. 6], whose graphs
are the subgraphs of one fixed planar grid graph. The problem of this module restricts the
edges by two local conditions only and contains no layout; the layout is part of the
reduction (`TfnpLean.Results.EndOfLineToGridLines`). The name `GridLines` is a working
name (`docs/DESIGN.md`, D33).

Two Boolean circuits `S'` and `P'`, each with `2m` input bits and `2m` output bits, are
read as maps on the grid `V_m = {0, …, 2^m - 1}²`, with `P'(o) = o`, `S'(o) = e₁` and
`P'(e₁) = o` for the origin `o = (0, 0)` and `e₁ = (1, 0)`. The graph has an edge `u → v`
whenever

* (E1) `S'(u) = v` and `P'(v) = u`,
* (E2) `v - u` is one of `e₁, -e₁, e₂, -e₂`,
* (E3) not both `S'(v) = u` and `P'(u) = v`.

A solution is a leaf other than `o`: a point `u ≠ o` whose number of incoming edges plus
number of outgoing edges is exactly `1`.

## Main definitions

* `GridLines.Point`: the grid points, as pairs of numbers below `2^m`.
* `GridLines.Edge`: the edge condition (E1) to (E3), on maps of the grid.
* `GridLines.inDegree`, `GridLines.outDegree`, `GridLines.IsLeaf`.
* `GridLines.IsSolution`: a leaf other than the origin.
* `GridLines.pointBits`, `GridLines.bitsPoint`, `GridLines.pointFn`: a point as bits, and
  the map on points a circuit computes.
* `GridLines.Instance`: two circuits with the three equations at the origin.
* `GridLines.Instance.IsSolution`: the solution condition applied to the circuits.

## Main statements

* `GridLines.bitsPoint_pointBits`: reading the bits of a point gives the point back.

## Implementation notes

As for End-of-Line, the conditions are stated on plain maps `S P : Point m → Point m` and
an instance applies them to what its circuits compute (D17). A circuit that proposes no
successor returns the point itself; (E2) discards that proposal.

A point is written as `m + m` bits: the `m` bits of the first coordinate, lowest bit
first, then the `m` bits of the second coordinate.

The equations `S'(o) = e₁` and `P'(e₁) = o` are stated as: `S'(o)` has the coordinates
`1` and `0`, and `P'(S'(o)) = o`. This is the same condition and needs no name for `e₁`,
which is not a point of the grid for `m = 0`. So the condition forces `m ≥ 1`, as the
condition on `0^n` forces `n ≥ 1` for End-of-Line.

## References

* [A. Deligkas, J. Fearnley, A. Hollender, T. Melissourgos, *Pure-Circuit: Tight
  Inapproximability for PPAD*, J. ACM 71(5), 2024, Remark 3][DFHM24]
* [X. Chen, X. Deng, *On the complexity of 2D discrete fixed point problem*, ECCC
  TR06-037, 2006, Definition 8, p. 6][CD06]
* [C. Daskalakis, P. W. Goldberg, C. H. Papadimitriou, *The complexity of computing a Nash
  equilibrium*, SIAM J. Comput. 39(1), 2009, Section 3.1, p. 202][DGP09] (End-of-Line)
-/

@[expose] public section

namespace TfnpLean.GridLines

open Cslib.Circuits
open EndOfLine (Vertex BoolCircuit)

variable {m : ℕ}

/-- A point of the grid `V_m = {0, …, 2^m - 1}²`. -/
abbrev Point (m : ℕ) := Fin (2 ^ m) × Fin (2 ^ m)

/-- The origin `o = (0, 0)`. -/
def origin : Point m := (0, 0)

/-- The four unit directions `e₁, -e₁, e₂, -e₂`. -/
def directions : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}

/-- (E2): `v - u` is one of the four unit directions. The points `u` and `v` are
neighbours on a grid line. -/
def IsStep (u v : Point m) : Prop :=
  (((v.1 : ℕ) : ℤ) - ((u.1 : ℕ) : ℤ), ((v.2 : ℕ) : ℤ) - ((u.2 : ℕ) : ℤ)) ∈ directions

instance (u v : Point m) : Decidable (IsStep u v) :=
  inferInstanceAs (Decidable (_ ∈ directions))

/-- The edge `u → v` of the graph `G_{S',P'}`: (E1) `S'(u) = v` and `P'(v) = u`, (E2)
`v - u` is a unit direction, (E3) not both `S'(v) = u` and `P'(u) = v`. -/
def Edge (S P : Point m → Point m) (u v : Point m) : Prop :=
  (S u = v ∧ P v = u) ∧ IsStep u v ∧ ¬ (S v = u ∧ P u = v)

instance (S P : Point m → Point m) (u v : Point m) : Decidable (Edge S P u v) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The number of incoming edges of `u`. -/
def inDegree (S P : Point m → Point m) (u : Point m) : ℕ :=
  (Finset.univ.filter fun w => Edge S P w u).card

/-- The number of outgoing edges of `u`. -/
def outDegree (S P : Point m → Point m) (u : Point m) : ℕ :=
  (Finset.univ.filter fun v => Edge S P u v).card

/-- `u` is a leaf: its number of incoming edges plus its number of outgoing edges is
exactly `1`. -/
def IsLeaf (S P : Point m → Point m) (u : Point m) : Prop :=
  inDegree S P u + outDegree S P u = 1

instance (S P : Point m → Point m) (u : Point m) : Decidable (IsLeaf S P u) :=
  inferInstanceAs (Decidable (_ = _))

/-- `u` is a solution for the maps `S` and `P`: a leaf other than the origin. -/
def IsSolution (S P : Point m → Point m) (u : Point m) : Prop :=
  u ≠ origin ∧ IsLeaf S P u

instance (S P : Point m → Point m) (u : Point m) : Decidable (IsSolution S P u) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-! ### Points as bits, instances as circuits -/

/-- A point as `m + m` bits: the bits of the first coordinate, lowest first, then the bits
of the second coordinate. -/
def pointBits (u : Point m) : Vertex (m + m) :=
  Fin.append (fun i : Fin m => (u.1 : ℕ).testBit i) (fun i : Fin m => (u.2 : ℕ).testBit i)

/-- The point that `m + m` bits stand for. -/
def bitsPoint (b : Vertex (m + m)) : Point m :=
  (⟨Nat.ofBits fun i : Fin m => b (Fin.castAdd m i), Nat.ofBits_lt_two_pow _⟩,
    ⟨Nat.ofBits fun i : Fin m => b (Fin.natAdd m i), Nat.ofBits_lt_two_pow _⟩)

/-- Reading the bits of a point gives the point back. So every map on the grid is the
reading of a map on bit strings. -/
theorem bitsPoint_pointBits (u : Point m) : bitsPoint (pointBits u) = u := by
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · simp only [bitsPoint, pointBits, Fin.append_left]
    rw [Nat.ofBits_testBit, Nat.mod_eq_of_lt u.1.isLt]
  · simp only [bitsPoint, pointBits, Fin.append_right]
    rw [Nat.ofBits_testBit, Nat.mod_eq_of_lt u.2.isLt]

theorem pointBits_injective : Function.Injective (pointBits (m := m)) :=
  Function.LeftInverse.injective bitsPoint_pointBits

/-- The map on the grid a circuit with `m + m` input and output bits computes: write the
point as bits, evaluate, read the output bits as a point. -/
def pointFn (C : BoolCircuit (m + m)) : Point m → Point m :=
  fun u => bitsPoint (C.fn (pointBits u))

/-- An instance: two circuits `S'` and `P'`, each with `2m` input bits and `2m` output
bits, such that `P'(o) = o`, `S'(o) = e₁` and `P'(e₁) = o`. -/
structure Instance (m : ℕ) where
  /-- The successor candidate circuit `S'`. -/
  S : BoolCircuit (m + m)
  /-- The predecessor candidate circuit `P'`. -/
  P : BoolCircuit (m + m)
  /-- `P'(o) = o`; `S'(o) = e₁`, as the coordinates `1` and `0`; `P'(S'(o)) = o`. The
  origin has no incoming edge and its outgoing edge goes to `e₁`. -/
  start : pointFn P origin = origin ∧
    (((pointFn S origin).1 : ℕ) = 1 ∧ ((pointFn S origin).2 : ℕ) = 0) ∧
    pointFn P (pointFn S origin) = origin

/-- `u` is a solution of the instance: the solution condition on the maps its circuits
compute. -/
def Instance.IsSolution (I : Instance m) (u : Point m) : Prop :=
  GridLines.IsSolution (pointFn I.S) (pointFn I.P) u

instance (I : Instance m) (u : Point m) : Decidable (I.IsSolution u) :=
  inferInstanceAs (Decidable (GridLines.IsSolution _ _ _))

end TfnpLean.GridLines
