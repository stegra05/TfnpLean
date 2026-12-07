/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import Mathlib.Tactic.SplitIfs
public import Mathlib.Data.Nat.Basic

/-!
# The drawing of an End-of-Line graph on a grid

The combinatorial core of the reduction from End-of-Line to lines on a grid
(`TfnpLean.Results.EndOfLineToGridLines`). An End-of-Line graph on the vertices
`0, …, N - 1` is drawn on the points of a grid of side `4N`:

* the vertex `z` sits at the point `(4z + 1, 4z + 1)` on the diagonal;
* the edge `z → z'` is an L: along the row of `z` to the column of `z'`, then along that
  column;
* a feeder `(0, 0) → (1, 0) → (1, 1)` leads from the origin into the vertex `0`;
* where the run of a row and the run of a column cross, each of the two entrances is joined
  to the exit of the other run around a corner [CD06, Figure 2, p. 6].

The drawing is given by two rule tables that answer for one point: the direction of the
edge that leaves it and the direction of the edge that enters it. This file proves the
local facts about the tables that the reduction needs; no line is ever followed.

## Main definitions

* `GridDrawing.Dir`, `GridDrawing.Dir.move`, `GridDrawing.Dir.opp`: the four unit
  directions.
* `GridDrawing.outRule`, `GridDrawing.inRule`: the rule tables, as functions of the cell of
  a point, its place in the cell, and the two answers about the lines.
* `GridDrawing.IsLines`: what is assumed of the lines.
* `GridDrawing.outDir`, `GridDrawing.inDir`: the tables at a point.
* `GridDrawing.succ`, `GridDrawing.pred`: the two maps on points the tables define.
* `GridDrawing.Adj`: two points are one unit step apart.
* `GridDrawing.line`: the lines two candidate functions define, with "no edge" as "the
  vertex itself".

## Main statements

* `GridDrawing.inDir_move`, `GridDrawing.outDir_opp_move`: the two tables describe the
  same edges, seen from the start and from the end of an edge.
* `GridDrawing.pred_succ`, `GridDrawing.succ_pred`: so the two maps undo each other along
  an edge.
* `GridDrawing.succ_ne_pred`: no point is entered and left along the same segment.
* `GridDrawing.isSome_outDir_eq_isSome_inDir`: away from the origin and the places of the
  vertices, a point has an outgoing edge exactly if it has an incoming edge.
* `GridDrawing.isSome_outDir_center`, `GridDrawing.isSome_inDir_center`: at the place of
  the vertex `z` the drawing has the edges the vertex has, and the feeder at `z = 0`.
* `GridDrawing.exists_center_of_isSome_ne`: a point other than the origin with exactly one
  of the two edges is the place of a vertex with exactly one of its two edges, the feeder
  counted as an edge into the vertex `0`.
* `GridDrawing.succ_lt`, `GridDrawing.pred_lt`: the maps stay inside the grid.
* `GridDrawing.isLines_line`: the lines of two candidate functions are lines.

## Implementation notes

Vertices are numbers, and the lines are given by two functions `out inn : ℕ → ℕ`: `out z`
is the end of the edge that leaves `z` and `inn z` the start of the edge that enters `z`,
and each is `z` itself where there is no such edge. A run from a place to itself has no
edges, so "no edge" needs no case of its own in the tables.

A point is `(4X + a, 4Y + b)` with `a, b < 4`: `(X, Y)` is its cell and `(a, b)` its place
in the cell. The tables read `y = out Y`, where the row of the cell runs to, and
`x = inn X`, where the column of the cell comes from. A table is a list of rules and the
first rule that applies gives the answer.

The proofs fix the place `(a, b)` in the cell, which leaves a table of a few rules, and
finish by linear arithmetic.

## References

* [X. Chen, X. Deng, *On the complexity of 2D discrete fixed point problem*, ECCC
  TR06-037, 2006, Section 4 and Figure 2, pp. 6 to 7][CD06]
-/

@[expose] public section

namespace TfnpLean.GridDrawing

/-- A direction of a unit step on the grid. -/
inductive Dir where
  /-- One step in the first coordinate, upwards. -/
  | east
  /-- One step in the first coordinate, downwards. -/
  | west
  /-- One step in the second coordinate, upwards. -/
  | north
  /-- One step in the second coordinate, downwards. -/
  | south
  deriving DecidableEq, Repr

namespace Dir

/-- The opposite direction. -/
def opp : Dir → Dir
  | east => west
  | west => east
  | north => south
  | south => north

/-- One step from `p` in the direction `d`. Subtraction is cut off at zero; the tables
never ask for a step that leaves the grid. -/
def move : Dir → ℕ × ℕ → ℕ × ℕ
  | east, p => (p.1 + 1, p.2)
  | west, p => (p.1 - 1, p.2)
  | north, p => (p.1, p.2 + 1)
  | south, p => (p.1, p.2 - 1)

theorem opp_opp (d : Dir) : d.opp.opp = d := by cases d <;> rfl

end Dir

/-! ### The rule tables -/

/-- The direction of the edge that leaves the point `(4X + a, 4Y + b)`, or `none`. Here
`y` is where the row of the cell runs to and `x` is where the column of the cell comes
from. The first rule that applies gives the answer:

* the feeder `(0, 0) → (1, 0) → (1, 1)`;
* at a crossing, where the row run and the column run both pass the centre
  `(4X + 1, 4Y + 1)`: eastwards and northwards if `Y < X`, westwards and southwards if
  `X < Y`. The centre has no edge, each entrance turns to a corner of the block, and the
  corner turns to the exit of the other run;
* the column run, from the row of `x` to the row of `X`;
* the row run, from the column of `Y` to the column of `y`. -/
def outRule (X Y a b x y : ℕ) : Option Dir :=
  if X = 0 ∧ Y = 0 ∧ a = 0 ∧ b = 0 then some .east
  else if X = 0 ∧ Y = 0 ∧ a = 1 ∧ b = 0 then some .north
  else if (Y < X ∧ X < y ∧ x < Y) ∧ a = 0 ∧ b = 1 then some .north
  else if (Y < X ∧ X < y ∧ x < Y) ∧ a = 1 ∧ b = 1 then none
  else if (Y < X ∧ X < y ∧ x < Y) ∧ a = 1 ∧ b = 0 then some .east
  else if (Y < X ∧ X < y ∧ x < Y) ∧ a = 0 ∧ b = 2 then some .east
  else if (Y < X ∧ X < y ∧ x < Y) ∧ a = 2 ∧ b = 0 then some .north
  else if (X < Y ∧ y < X ∧ Y < x) ∧ a = 2 ∧ b = 1 then some .south
  else if (X < Y ∧ y < X ∧ Y < x) ∧ a = 1 ∧ b = 1 then none
  else if (X < Y ∧ y < X ∧ Y < x) ∧ a = 1 ∧ b = 2 then some .west
  else if (X < Y ∧ y < X ∧ Y < x) ∧ a = 2 ∧ b = 0 then some .west
  else if (X < Y ∧ y < X ∧ Y < x) ∧ a = 0 ∧ b = 2 then some .south
  else if a = 1 ∧ 4 * x + 1 ≤ 4 * Y + b ∧ 4 * Y + b < 4 * X + 1 then some .north
  else if a = 1 ∧ 4 * X + 1 < 4 * Y + b ∧ 4 * Y + b ≤ 4 * x + 1 then some .south
  else if b = 1 ∧ 4 * Y + 1 ≤ 4 * X + a ∧ 4 * X + a < 4 * y + 1 then some .east
  else if b = 1 ∧ 4 * y + 1 < 4 * X + a ∧ 4 * X + a ≤ 4 * Y + 1 then some .west
  else none

/-- The direction of the edge that enters the point `(4X + a, 4Y + b)`, or `none`: the
direction in which that edge runs, so the edge comes from the point one step back. The
rules are those of `outRule`, read at the end of each edge. -/
def inRule (X Y a b x y : ℕ) : Option Dir :=
  if X = 0 ∧ Y = 0 ∧ a = 1 ∧ b = 0 then some .east
  else if X = 0 ∧ Y = 0 ∧ a = 1 ∧ b = 1 then some .north
  else if (Y < X ∧ X < y ∧ x < Y) ∧ a = 1 ∧ b = 1 then none
  else if (Y < X ∧ X < y ∧ x < Y) ∧ a = 2 ∧ b = 1 then some .north
  else if (Y < X ∧ X < y ∧ x < Y) ∧ a = 1 ∧ b = 2 then some .east
  else if (Y < X ∧ X < y ∧ x < Y) ∧ a = 0 ∧ b = 2 then some .north
  else if (Y < X ∧ X < y ∧ x < Y) ∧ a = 2 ∧ b = 0 then some .east
  else if (X < Y ∧ y < X ∧ Y < x) ∧ a = 1 ∧ b = 1 then none
  else if (X < Y ∧ y < X ∧ Y < x) ∧ a = 0 ∧ b = 1 then some .south
  else if (X < Y ∧ y < X ∧ Y < x) ∧ a = 1 ∧ b = 0 then some .west
  else if (X < Y ∧ y < X ∧ Y < x) ∧ a = 2 ∧ b = 0 then some .south
  else if (X < Y ∧ y < X ∧ Y < x) ∧ a = 0 ∧ b = 2 then some .west
  else if a = 1 ∧ 4 * x + 1 < 4 * Y + b ∧ 4 * Y + b ≤ 4 * X + 1 then some .north
  else if a = 1 ∧ 4 * X + 1 ≤ 4 * Y + b ∧ 4 * Y + b < 4 * x + 1 then some .south
  else if b = 1 ∧ 4 * Y + 1 < 4 * X + a ∧ 4 * X + a ≤ 4 * y + 1 then some .east
  else if b = 1 ∧ 4 * y + 1 ≤ 4 * X + a ∧ 4 * X + a < 4 * Y + 1 then some .west
  else none

/-! ### The tables at a fixed place of a cell

Each proof below fixes the place `(a, b)` of the point in its cell. The tests of a table
on `a` and `b` are then decided, a table of a few rules is left, and each of its cases is
closed by linear arithmetic. -/

/-- Unfolds the rule tables and decides their tests on the place in the cell. -/
local macro "rule_table" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp +decide only [outRule, inRule, Dir.opp, and_false, false_and, and_true, true_and,
    ite_false, reduceCtorEq, false_or, or_false, not_false_eq_true, Option.isSome_some,
    Option.isSome_none] $[$loc]?)

/-- Goes through the rules that are left. -/
local macro "rule_cases" : tactic => `(tactic|
  (split_ifs <;> first | (simp; done) | omega))

/-- Fixes the place `(a, b)` in the cell. -/
local macro "fix_place" a:ident b:ident : tactic => `(tactic|
  (have ha' : $a = 0 ∨ $a = 1 ∨ $a = 2 ∨ $a = 3 := by omega
   have hb' : $b = 0 ∨ $b = 1 ∨ $b = 2 ∨ $b = 3 := by omega
   rcases ha' with ha' | ha' | ha' | ha' <;> rcases hb' with hb' | hb' | hb' | hb' <;>
     (subst ha'; subst hb')))

variable {X Y a b x y X' Y' a' b' x' y' : ℕ}

/-- An eastward edge between two neighbours in a row: the table of outgoing edges at the
left point agrees with the table of incoming edges at the right point. The two points may
lie in neighbouring cells. -/
theorem outRule_east_iff (ha : a < 4) (ha' : a' < 4) (hb : b < 4)
    (hstep : 4 * X' + a' = 4 * X + a + 1) (hx : X' = X → x' = x)
    (hv : X ≠ Y → (y = X ↔ x = Y)) (hv' : X' ≠ Y → (y = X' ↔ x' = Y))
    (h0 : X = 0 → x = 0) (h0' : X' = 0 → x' = 0) :
    outRule X Y a b x y = some .east ↔ inRule X' Y a' b x' y = some .east := by
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  have hcase : (X' = X ∧ ((a = 0 ∧ a' = 1) ∨ (a = 1 ∧ a' = 2) ∨ (a = 2 ∧ a' = 3))) ∨
      (X' = X + 1 ∧ a = 3 ∧ a' = 0) := by omega
  rcases hcase with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl, rfl⟩
  all_goals try obtain rfl := hx rfl
  all_goals rcases hb' with rfl | rfl | rfl | rfl <;> rule_table <;> rule_cases

/-- A westward edge between two neighbours in a row. -/
theorem outRule_west_iff (ha : a < 4) (ha' : a' < 4) (hb : b < 4)
    (hstep : 4 * X' + a' = 4 * X + a + 1) (hx : X' = X → x' = x)
    (hv : X ≠ Y → (y = X ↔ x = Y)) (hv' : X' ≠ Y → (y = X' ↔ x' = Y))
    (h0 : X = 0 → x = 0) (h0' : X' = 0 → x' = 0) :
    outRule X' Y a' b x' y = some .west ↔ inRule X Y a b x y = some .west := by
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  have hcase : (X' = X ∧ ((a = 0 ∧ a' = 1) ∨ (a = 1 ∧ a' = 2) ∨ (a = 2 ∧ a' = 3))) ∨
      (X' = X + 1 ∧ a = 3 ∧ a' = 0) := by omega
  rcases hcase with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl, rfl⟩
  all_goals try obtain rfl := hx rfl
  all_goals rcases hb' with rfl | rfl | rfl | rfl <;> rule_table <;> rule_cases

/-- A northward edge between two neighbours in a column: the table of outgoing edges at
the lower point agrees with the table of incoming edges at the upper point. -/
theorem outRule_north_iff (ha : a < 4) (hb : b < 4) (hb' : b' < 4)
    (hstep : 4 * Y' + b' = 4 * Y + b + 1) (hy : Y' = Y → y' = y)
    (hv : X ≠ Y → (y = X ↔ x = Y)) (hv' : X ≠ Y' → (y' = X ↔ x = Y')) :
    outRule X Y a b x y = some .north ↔ inRule X Y' a b' x y' = some .north := by
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hcase : (Y' = Y ∧ ((b = 0 ∧ b' = 1) ∨ (b = 1 ∧ b' = 2) ∨ (b = 2 ∧ b' = 3))) ∨
      (Y' = Y + 1 ∧ b = 3 ∧ b' = 0) := by omega
  rcases hcase with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl, rfl⟩
  all_goals try obtain rfl := hy rfl
  all_goals rcases ha' with rfl | rfl | rfl | rfl <;> rule_table <;> rule_cases

/-- A southward edge between two neighbours in a column. -/
theorem outRule_south_iff (ha : a < 4) (hb : b < 4) (hb' : b' < 4)
    (hstep : 4 * Y' + b' = 4 * Y + b + 1) (hy : Y' = Y → y' = y)
    (hv : X ≠ Y → (y = X ↔ x = Y)) (hv' : X ≠ Y' → (y' = X ↔ x = Y'))
    (h0 : X = 0 → x = 0) :
    outRule X Y' a b' x y' = some .south ↔ inRule X Y a b x y = some .south := by
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hcase : (Y' = Y ∧ ((b = 0 ∧ b' = 1) ∨ (b = 1 ∧ b' = 2) ∨ (b = 2 ∧ b' = 3))) ∨
      (Y' = Y + 1 ∧ b = 3 ∧ b' = 0) := by omega
  rcases hcase with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl, rfl⟩
  all_goals try obtain rfl := hy rfl
  all_goals rcases ha' with rfl | rfl | rfl | rfl <;> rule_table <;> rule_cases

/-- A westward edge does not leave the first column of the grid. -/
theorem pos_of_outRule_west (ha : a < 4) (hb : b < 4)
    (h : outRule X Y a b x y = some .west) : 0 < 4 * X + a := by
  fix_place a b <;> rule_table at h <;> (split_ifs at h <;> first | omega | cases h)

/-- A southward edge does not leave the first row of the grid. -/
theorem pos_of_outRule_south (ha : a < 4) (hb : b < 4)
    (h : outRule X Y a b x y = some .south) : 0 < 4 * Y + b := by
  fix_place a b <;> rule_table at h <;> (split_ifs at h <;> first | omega | cases h)

/-- An eastward edge does not enter the first column of the grid. -/
theorem pos_of_inRule_east (ha : a < 4) (hb : b < 4)
    (h : inRule X Y a b x y = some .east) : 0 < 4 * X + a := by
  fix_place a b <;> rule_table at h <;> (split_ifs at h <;> omega)

/-- A northward edge does not enter the first row of the grid. -/
theorem pos_of_inRule_north (ha : a < 4) (hb : b < 4)
    (h : inRule X Y a b x y = some .north) : 0 < 4 * Y + b := by
  fix_place a b <;> rule_table at h <;> (split_ifs at h <;> first | omega | cases h)

/-- No point is entered and left along the same segment. -/
theorem outRule_ne_opp (ha : a < 4) (hb : b < 4) {d : Dir}
    (h : inRule X Y a b x y = some d) : outRule X Y a b x y ≠ some d.opp := by
  intro h'
  fix_place a b <;> rule_table at h h' <;> split_ifs at h <;> cases h <;>
    rule_table at h' <;> split_ifs at h' <;> first | omega | cases h'

/-- The origin has an outgoing edge, to the east. -/
theorem outRule_origin : outRule 0 0 0 0 x y = some .east := by rule_table

/-- The origin has no incoming edge. -/
theorem inRule_origin : inRule 0 0 0 0 x y = none := by rule_table

/-- Away from the origin and from the places of the vertices, a point has an outgoing edge
exactly if it has an incoming edge. -/
theorem isSome_outRule_eq_isSome_inRule (ha : a < 4) (hb : b < 4)
    (hv : X ≠ Y → (y = X ↔ x = Y)) (h0 : X = 0 → x = 0)
    (ho : ¬ (X = 0 ∧ Y = 0 ∧ a = 0 ∧ b = 0)) (hc : ¬ (X = Y ∧ a = 1 ∧ b = 1)) :
    (outRule X Y a b x y).isSome = (inRule X Y a b x y).isSome := by
  fix_place a b <;> rule_table <;> rule_cases

/-- At the place of the vertex `X` there is an outgoing edge exactly if the vertex has
one. -/
theorem isSome_outRule_center : (outRule X X 1 1 x y).isSome = true ↔ y ≠ X := by
  rule_table
  split_ifs <;> simp <;> omega

/-- At the place of the vertex `X` there is an incoming edge exactly if the vertex has
one, or the vertex is `0`, where the feeder arrives. -/
theorem isSome_inRule_center : (inRule X X 1 1 x y).isSome = true ↔ x ≠ X ∨ X = 0 := by
  rule_table
  split_ifs <;> simp <;> omega

/-! ### The tables stay inside a grid of side `4N` -/

section Bounds

variable {N : ℕ}

theorem lt_of_outRule_east (ha : a < 4) (hb : b < 4) (hX : X < N) (hy : y < N)
    (h : outRule X Y a b x y = some .east) : 4 * X + a + 1 < 4 * N := by
  fix_place a b <;> rule_table at h <;> (split_ifs at h <;> first | omega | cases h)

theorem lt_of_outRule_north (ha : a < 4) (hb : b < 4) (hX : X < N) (hY : Y < N)
    (h : outRule X Y a b x y = some .north) : 4 * Y + b + 1 < 4 * N := by
  fix_place a b <;> rule_table at h <;> (split_ifs at h <;> first | omega | cases h)

theorem lt_of_inRule_west (ha : a < 4) (hb : b < 4) (hX : X < N) (hY : Y < N)
    (h : inRule X Y a b x y = some .west) : 4 * X + a + 1 < 4 * N := by
  fix_place a b <;> rule_table at h <;> (split_ifs at h <;> first | omega | cases h)

theorem lt_of_inRule_south (ha : a < 4) (hb : b < 4) (hY : Y < N) (hx : x < N)
    (h : inRule X Y a b x y = some .south) : 4 * Y + b + 1 < 4 * N := by
  fix_place a b <;> rule_table at h <;> (split_ifs at h <;> first | omega | cases h)

end Bounds

/-! ### The tables at a point

The lines are now two functions on vertices, and a point is a pair of numbers. -/

/-- What the drawing assumes of the lines: `out` and `inn` describe the same edges, and no
edge enters the vertex `0`. -/
structure IsLines (out inn : ℕ → ℕ) : Prop where
  /-- `z → z'` is an edge for `out` exactly if it is one for `inn`. -/
  edge : ∀ z z', z ≠ z' → (out z = z' ↔ inn z' = z)
  /-- No edge enters the vertex `0`. -/
  inn_zero : inn 0 = 0

/-- The direction of the edge that leaves the point `p`, or `none`. -/
def outDir (out inn : ℕ → ℕ) (p : ℕ × ℕ) : Option Dir :=
  outRule (p.1 / 4) (p.2 / 4) (p.1 % 4) (p.2 % 4) (inn (p.1 / 4)) (out (p.2 / 4))

/-- The direction of the edge that enters the point `p`, or `none`. -/
def inDir (out inn : ℕ → ℕ) (p : ℕ × ℕ) : Option Dir :=
  inRule (p.1 / 4) (p.2 / 4) (p.1 % 4) (p.2 % 4) (inn (p.1 / 4)) (out (p.2 / 4))

/-- The successor candidate of the drawing: the end of the edge that leaves `p`, and `p`
itself if no edge leaves `p`. -/
def succ (out inn : ℕ → ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  match outDir out inn p with
  | some d => d.move p
  | none => p

/-- The predecessor candidate of the drawing: the start of the edge that enters `p`, and
`p` itself if no edge enters `p`. -/
def pred (out inn : ℕ → ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  match inDir out inn p with
  | some d => d.opp.move p
  | none => p

/-- `q` is one step from `p` along one of the two axes. -/
def Adj (p q : ℕ × ℕ) : Prop :=
  (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (p.1 = q.1 + 1 ∧ q.2 = p.2) ∨
    (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨ (q.1 = p.1 ∧ p.2 = q.2 + 1)

variable {out inn : ℕ → ℕ} {p : ℕ × ℕ} {d e : Dir}

theorem succ_of_outDir (h : outDir out inn p = some d) : succ out inn p = d.move p := by
  simp only [succ, h]

theorem succ_of_outDir_eq_none (h : outDir out inn p = none) : succ out inn p = p := by
  simp only [succ, h]

theorem pred_of_inDir (h : inDir out inn p = some d) : pred out inn p = d.opp.move p := by
  simp only [pred, h]

theorem pred_of_inDir_eq_none (h : inDir out inn p = none) : pred out inn p = p := by
  simp only [pred, h]

private theorem mod_four_lt (k : ℕ) : k % 4 < 4 := Nat.mod_lt _ (by decide)

/-- The origin has an outgoing edge, to the east. -/
theorem outDir_origin : outDir out inn (0, 0) = some .east := outRule_origin

/-- The origin has no incoming edge. -/
theorem inDir_origin : inDir out inn (0, 0) = none := inRule_origin

/-- An edge that leaves `p` to the west or to the south has room for its step. -/
theorem pos_of_outDir (h : outDir out inn p = some d) :
    (d = .west → 0 < p.1) ∧ (d = .south → 0 < p.2) := by
  refine ⟨fun hd => ?_, fun hd => ?_⟩ <;> subst hd
  · have := pos_of_outRule_west (mod_four_lt _) (mod_four_lt _) h
    omega
  · have := pos_of_outRule_south (mod_four_lt _) (mod_four_lt _) h
    omega

/-- An edge that enters `p` from the west or from the south has room for its step. -/
theorem pos_of_inDir (h : inDir out inn p = some d) :
    (d = .east → 0 < p.1) ∧ (d = .north → 0 < p.2) := by
  refine ⟨fun hd => ?_, fun hd => ?_⟩ <;> subst hd
  · have := pos_of_inRule_east (mod_four_lt _) (mod_four_lt _) h
    omega
  · have := pos_of_inRule_north (mod_four_lt _) (mod_four_lt _) h
    omega

/-- A step with room for it leads to a neighbour. -/
theorem adj_move (h1 : d = .west → 0 < p.1) (h2 : d = .south → 0 < p.2) :
    Adj p (d.move p) := by
  cases d
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨show p.1 = p.1 - 1 + 1 by have := h1 rfl; omega, rfl⟩)
  · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
  · exact .inr (.inr (.inr ⟨rfl, show p.2 = p.2 - 1 + 1 by have := h2 rfl; omega⟩))

theorem adj_move_of_outDir (h : outDir out inn p = some d) : Adj p (d.move p) :=
  adj_move (pos_of_outDir h).1 (pos_of_outDir h).2

theorem adj_opp_move_of_inDir (h : inDir out inn p = some d) : Adj (d.opp.move p) p := by
  have h1 := (pos_of_inDir h).1
  have h2 := (pos_of_inDir h).2
  cases d
  · exact .inl ⟨show p.1 = p.1 - 1 + 1 by have := h1 rfl; omega, rfl⟩
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inr (.inl ⟨rfl, show p.2 = p.2 - 1 + 1 by have := h2 rfl; omega⟩))
  · exact .inr (.inr (.inr ⟨rfl, rfl⟩))

theorem ne_of_adj {q : ℕ × ℕ} (h : Adj p q) : q ≠ p := by
  rintro rfl
  simp only [Adj] at h
  omega

/-- The step of an edge that leaves `p`, taken back. -/
theorem opp_move_move (h1 : d = .west → 0 < p.1) (h2 : d = .south → 0 < p.2) :
    d.opp.move (d.move p) = p := by
  cases d
  · rfl
  · exact Prod.ext (show p.1 - 1 + 1 = p.1 by have := h1 rfl; omega) rfl
  · rfl
  · exact Prod.ext rfl (show p.2 - 1 + 1 = p.2 by have := h2 rfl; omega)

/-- The step of an edge that enters `p`, taken forth again. -/
theorem move_opp_move (h1 : d = .east → 0 < p.1) (h2 : d = .north → 0 < p.2) :
    d.move (d.opp.move p) = p := by
  cases d
  · exact Prod.ext (show p.1 - 1 + 1 = p.1 by have := h1 rfl; omega) rfl
  · rfl
  · exact Prod.ext rfl (show p.2 - 1 + 1 = p.2 by have := h2 rfl; omega)
  · rfl

/-! ### The two tables describe the same edges -/

section Lines

variable (hl : IsLines out inn)
include hl

/-- An edge that leaves `p` in the direction `d` enters the next point in the direction
`d`. -/
theorem inDir_move (h : outDir out inn p = some d) : inDir out inn (d.move p) = some d := by
  have hv : ∀ X Y, X ≠ Y → (out Y = X ↔ inn X = Y) := fun X Y hXY => hl.edge Y X hXY.symm
  have h0 : ∀ X, X = 0 → inn X = 0 := fun X hX => hX ▸ hl.inn_zero
  have hp := pos_of_outDir h
  cases d
  · refine (outRule_east_iff (mod_four_lt _) (mod_four_lt _) (mod_four_lt _) ?_ ?_
      (hv _ _) (hv _ _) (h0 _) (h0 _)).1 h
    · change 4 * ((p.1 + 1) / 4) + (p.1 + 1) % 4 = 4 * (p.1 / 4) + p.1 % 4 + 1
      omega
    · exact fun e => congrArg inn e
  · have := hp.1 rfl
    refine (outRule_west_iff (mod_four_lt _) (mod_four_lt _) (mod_four_lt _) ?_ ?_
      (hv _ _) (hv _ _) (h0 _) (h0 _)).1 h
    · change 4 * (p.1 / 4) + p.1 % 4 = 4 * ((p.1 - 1) / 4) + (p.1 - 1) % 4 + 1
      omega
    · exact fun e => congrArg inn e
  · refine (outRule_north_iff (mod_four_lt _) (mod_four_lt _) (mod_four_lt _) ?_ ?_
      (hv _ _) (hv _ _)).1 h
    · change 4 * ((p.2 + 1) / 4) + (p.2 + 1) % 4 = 4 * (p.2 / 4) + p.2 % 4 + 1
      omega
    · exact fun e => congrArg out e
  · have := hp.2 rfl
    refine (outRule_south_iff (mod_four_lt _) (mod_four_lt _) (mod_four_lt _) ?_ ?_
      (hv _ _) (hv _ _) (h0 _)).1 h
    · change 4 * (p.2 / 4) + p.2 % 4 = 4 * ((p.2 - 1) / 4) + (p.2 - 1) % 4 + 1
      omega
    · exact fun e => congrArg out e

/-- An edge that enters `p` in the direction `d` leaves the point before in the direction
`d`. -/
theorem outDir_opp_move (h : inDir out inn p = some d) :
    outDir out inn (d.opp.move p) = some d := by
  have hv : ∀ X Y, X ≠ Y → (out Y = X ↔ inn X = Y) := fun X Y hXY => hl.edge Y X hXY.symm
  have h0 : ∀ X, X = 0 → inn X = 0 := fun X hX => hX ▸ hl.inn_zero
  have hp := pos_of_inDir h
  cases d
  · have := hp.1 rfl
    refine (outRule_east_iff (mod_four_lt _) (mod_four_lt _) (mod_four_lt _) ?_ ?_
      (hv _ _) (hv _ _) (h0 _) (h0 _)).2 h
    · change 4 * (p.1 / 4) + p.1 % 4 = 4 * ((p.1 - 1) / 4) + (p.1 - 1) % 4 + 1
      omega
    · exact fun e => congrArg inn e
  · refine (outRule_west_iff (mod_four_lt _) (mod_four_lt _) (mod_four_lt _) ?_ ?_
      (hv _ _) (hv _ _) (h0 _) (h0 _)).2 h
    · change 4 * ((p.1 + 1) / 4) + (p.1 + 1) % 4 = 4 * (p.1 / 4) + p.1 % 4 + 1
      omega
    · exact fun e => congrArg inn e
  · have := hp.2 rfl
    refine (outRule_north_iff (mod_four_lt _) (mod_four_lt _) (mod_four_lt _) ?_ ?_
      (hv _ _) (hv _ _)).2 h
    · change 4 * (p.2 / 4) + p.2 % 4 = 4 * ((p.2 - 1) / 4) + (p.2 - 1) % 4 + 1
      omega
    · exact fun e => congrArg out e
  · refine (outRule_south_iff (mod_four_lt _) (mod_four_lt _) (mod_four_lt _) ?_ ?_
      (hv _ _) (hv _ _) (h0 _)).2 h
    · change 4 * ((p.2 + 1) / 4) + (p.2 + 1) % 4 = 4 * (p.2 / 4) + p.2 % 4 + 1
      omega
    · exact fun e => congrArg out e

/-- The predecessor candidate of the end of an edge is its start. -/
theorem pred_succ (h : outDir out inn p = some d) :
    pred out inn (succ out inn p) = p := by
  rw [succ_of_outDir h, pred_of_inDir (inDir_move hl h)]
  exact opp_move_move (pos_of_outDir h).1 (pos_of_outDir h).2

/-- The successor candidate of the start of an edge is its end. -/
theorem succ_pred (h : inDir out inn p = some d) :
    succ out inn (pred out inn p) = p := by
  rw [pred_of_inDir h, succ_of_outDir (outDir_opp_move hl h)]
  exact move_opp_move (pos_of_inDir h).1 (pos_of_inDir h).2

/-- Away from the origin and from the places of the vertices, a point has an outgoing edge
exactly if it has an incoming edge. -/
theorem isSome_outDir_eq_isSome_inDir (ho : p ≠ (0, 0))
    (hc : ¬ (p.1 / 4 = p.2 / 4 ∧ p.1 % 4 = 1 ∧ p.2 % 4 = 1)) :
    (outDir out inn p).isSome = (inDir out inn p).isSome := by
  refine isSome_outRule_eq_isSome_inRule (mod_four_lt _) (mod_four_lt _)
    (fun hXY => hl.edge _ _ hXY.symm) (fun hX => hX ▸ hl.inn_zero) (fun h => ho ?_) hc
  exact Prod.ext (show p.1 = 0 by omega) (show p.2 = 0 by omega)

end Lines

/-- Two steps from `p` in different directions, each with room for it, end at different
points. -/
theorem move_ne_move (hne : d ≠ e) (hd1 : d = .west → 0 < p.1) (hd2 : d = .south → 0 < p.2)
    (he1 : e = .west → 0 < p.1) (he2 : e = .south → 0 < p.2) : d.move p ≠ e.move p := by
  intro h
  have h1 : (d.move p).1 = (e.move p).1 := congrArg Prod.fst h
  have h2 : (d.move p).2 = (e.move p).2 := congrArg Prod.snd h
  cases d <;> cases e <;> first
    | exact hne rfl
    | (simp only [Dir.move] at h1 h2
       have := hd1; have := hd2; have := he1; have := he2
       simp only [reduceCtorEq, false_imp_iff, forall_const] at *
       omega)

/-- No point is entered and left along the same segment: where the drawing has an edge at
`p`, the two candidates of `p` differ. -/
theorem succ_ne_pred (h : (outDir out inn p).isSome ∨ (inDir out inn p).isSome) :
    succ out inn p ≠ pred out inn p := by
  cases ho : outDir out inn p with
  | none =>
    cases hi : inDir out inn p with
    | none => simp [ho, hi] at h
    | some e =>
      rw [succ_of_outDir_eq_none ho, pred_of_inDir hi]
      exact ne_of_adj (adj_opp_move_of_inDir hi)
  | some d =>
    cases hi : inDir out inn p with
    | none =>
      rw [succ_of_outDir ho, pred_of_inDir_eq_none hi]
      exact ne_of_adj (adj_move_of_outDir ho)
    | some e =>
      rw [succ_of_outDir ho, pred_of_inDir hi]
      have hne : d ≠ e.opp := fun hde =>
        outRule_ne_opp (mod_four_lt _) (mod_four_lt _) hi (by rw [← hde]; exact ho)
      have hopp : ∀ {c : Dir}, e.opp = c → e = c.opp := fun hc => by
        rw [← hc, Dir.opp_opp]
      exact move_ne_move hne (pos_of_outDir ho).1 (pos_of_outDir ho).2
        (fun hc => (pos_of_inDir hi).1 (hopp hc)) (fun hc => (pos_of_inDir hi).2 (hopp hc))

/-- At the place of the vertex `z` there is an outgoing edge exactly if the vertex has
one. -/
theorem isSome_outDir_center (z : ℕ) :
    (outDir out inn (4 * z + 1, 4 * z + 1)).isSome = true ↔ out z ≠ z := by
  have h1 : (4 * z + 1) / 4 = z := by omega
  have h2 : (4 * z + 1) % 4 = 1 := by omega
  simp only [outDir, h1, h2]
  exact isSome_outRule_center

/-- At the place of the vertex `z` there is an incoming edge exactly if the vertex has
one, or the vertex is `0`, where the feeder arrives. -/
theorem isSome_inDir_center (z : ℕ) :
    (inDir out inn (4 * z + 1, 4 * z + 1)).isSome = true ↔ inn z ≠ z ∨ z = 0 := by
  have h1 : (4 * z + 1) / 4 = z := by omega
  have h2 : (4 * z + 1) % 4 = 1 := by omega
  simp only [inDir, h1, h2]
  exact isSome_inRule_center

/-- The degree count. A point other than the origin that has exactly one of the two edges
is the place of a vertex `z`, and `z` is an end of its line: it has an outgoing edge, no
incoming edge and is not `0`, or it has no outgoing edge and has an incoming edge or is
`0`. -/
theorem exists_center_of_isSome_ne (hl : IsLines out inn) (ho : p ≠ (0, 0))
    (h : (outDir out inn p).isSome ≠ (inDir out inn p).isSome) :
    ∃ z, p = (4 * z + 1, 4 * z + 1) ∧
      ((out z ≠ z ∧ inn z = z ∧ z ≠ 0) ∨ (out z = z ∧ (inn z ≠ z ∨ z = 0))) := by
  by_cases hc : p.1 / 4 = p.2 / 4 ∧ p.1 % 4 = 1 ∧ p.2 % 4 = 1
  · obtain ⟨z, hz⟩ : ∃ z, p = (4 * z + 1, 4 * z + 1) :=
      ⟨p.1 / 4, Prod.ext (show p.1 = _ by omega) (show p.2 = _ by omega)⟩
    subst hz
    refine ⟨z, rfl, ?_⟩
    have h1 := isSome_outDir_center (out := out) (inn := inn) z
    have h2 := isSome_inDir_center (out := out) (inn := inn) z
    by_cases ha : out z = z
    · refine .inr ⟨ha, h2.1 ?_⟩
      by_contra hB
      exact h ((Bool.eq_false_iff.2 fun hA => h1.1 hA ha).trans (Bool.eq_false_iff.2 hB).symm)
    · refine .inl ⟨ha, ?_⟩
      have hB : ¬ (inn z ≠ z ∨ z = 0) := fun hB => h ((h1.2 ha).trans (h2.2 hB).symm)
      exact ⟨not_not.1 fun hi => hB (.inl hi), fun hz => hB (.inr hz)⟩
  · exact absurd (isSome_outDir_eq_isSome_inDir hl ho hc) h

/-! ### The candidates stay inside a grid of side `4N` -/

section Bounds

variable {N : ℕ}

theorem succ_lt (hout : ∀ z < N, out z < N) (h1 : p.1 < 4 * N) (h2 : p.2 < 4 * N) :
    (succ out inn p).1 < 4 * N ∧ (succ out inn p).2 < 4 * N := by
  have hX : p.1 / 4 < N := by omega
  have hY : p.2 / 4 < N := by omega
  cases h : outDir out inn p with
  | none => rw [succ_of_outDir_eq_none h]; exact ⟨h1, h2⟩
  | some d =>
    rw [succ_of_outDir h]
    cases d
    · have := lt_of_outRule_east (mod_four_lt _) (mod_four_lt _) hX (hout _ hY) h
      exact ⟨show p.1 + 1 < 4 * N by omega, h2⟩
    · exact ⟨show p.1 - 1 < 4 * N by omega, h2⟩
    · have := lt_of_outRule_north (mod_four_lt _) (mod_four_lt _) hX hY h
      exact ⟨h1, show p.2 + 1 < 4 * N by omega⟩
    · exact ⟨h1, show p.2 - 1 < 4 * N by omega⟩

theorem pred_lt (hinn : ∀ z < N, inn z < N) (h1 : p.1 < 4 * N) (h2 : p.2 < 4 * N) :
    (pred out inn p).1 < 4 * N ∧ (pred out inn p).2 < 4 * N := by
  have hX : p.1 / 4 < N := by omega
  have hY : p.2 / 4 < N := by omega
  cases h : inDir out inn p with
  | none => rw [pred_of_inDir_eq_none h]; exact ⟨h1, h2⟩
  | some d =>
    rw [pred_of_inDir h]
    cases d
    · exact ⟨show p.1 - 1 < 4 * N by omega, h2⟩
    · have := lt_of_inRule_west (mod_four_lt _) (mod_four_lt _) hX hY h
      exact ⟨show p.1 + 1 < 4 * N by omega, h2⟩
    · exact ⟨h1, show p.2 - 1 < 4 * N by omega⟩
    · have := lt_of_inRule_south (mod_four_lt _) (mod_four_lt _) hY (hinn _ hX) h
      exact ⟨h1, show p.2 + 1 < 4 * N by omega⟩

end Bounds

/-! ### Lines from two candidate functions -/

section Line

variable {N : ℕ} {F G : ℕ → ℕ} {z : ℕ}

/-- The end of the edge that leaves `a` in the graph of the candidate functions `F` and
`G` on the vertices below `N`: `F a` if `G` leads back from it, and `a` itself if not. With
the roles of `F` and `G` exchanged this is the start of the edge that enters `a`. -/
def line (N : ℕ) (F G : ℕ → ℕ) (a : ℕ) : ℕ :=
  if a < N ∧ G (F a) = a then F a else a

theorem line_lt (hF : ∀ a, F a < N) (hz : z < N) : line N F G z < N := by
  unfold line
  split_ifs
  exacts [hF z, hz]

theorem line_eq_self_of_eq (h : F z = z) : line N F G z = z := by
  unfold line
  split_ifs
  exacts [h, rfl]

/-- A vertex with an outgoing edge and no incoming edge: `F` does not lead back from
`G z`. -/
theorem ne_of_line_ne (hz : z < N) (h1 : line N F G z ≠ z) (h2 : line N G F z = z) :
    F (G z) ≠ z := by
  intro h
  have hG : G z = z := by
    unfold line at h2
    rwa [ite_eq_left ⟨hz, h⟩] at h2
  rw [hG] at h
  exact h1 (line_eq_self_of_eq h)

/-- A vertex without an outgoing edge from which `G` leads back after `F`: both candidates
are the vertex itself. -/
theorem eq_of_line_eq (hz : z < N) (h1 : line N F G z = z) (h : G (F z) = z) :
    F z = z ∧ G z = z := by
  have hF : F z = z := by
    unfold line at h1
    rwa [ite_eq_left ⟨hz, h⟩] at h1
  exact ⟨hF, by rw [hF] at h; exact h⟩

/-- The two lines of a pair of candidate functions describe the same edges. -/
theorem isLines_line (hF : ∀ a, F a < N) (hG : ∀ a, G a < N) (h0 : G 0 = 0) :
    IsLines (line N F G) (line N G F) where
  edge z z' hne := by
    constructor
    · intro h
      unfold line at h ⊢
      split_ifs at h with hz
      · subst h
        rw [ite_eq_left ⟨hF z, by rw [hz.2]⟩, hz.2]
      · exact absurd h hne
    · intro h
      unfold line at h ⊢
      split_ifs at h with hz
      · subst h
        rw [ite_eq_left ⟨hG z', by rw [hz.2]⟩, hz.2]
      · exact absurd h.symm hne
  inn_zero := by
    unfold line
    split_ifs
    exacts [h0, rfl]

end Line

end TfnpLean.GridDrawing
