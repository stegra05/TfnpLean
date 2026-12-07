/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.Results.GridDrawing
public import TfnpLean.Results.GridLinesDegree

/-!
# From End-of-Line to lines on a grid: correctness

The reduction from End-of-Line to lines on a grid draws the graph of an End-of-Line
instance on `n` bits on the grid of side `2^(n+2)` (`TfnpLean.GridDrawing`) and maps a
solution back by dropping the two lowest bits of its first coordinate. This file proves
that the back-map is correct, for any two maps on the grid that compute the two candidates
of the drawing. Circuits for these maps, and polynomial time, are in
`TfnpLean.Results.EndOfLineToGridLinesPolyTime`.

## Main definitions

* `EndOfLine.vertexNat`, `EndOfLine.natVertex`: a vertex as a number, lowest bit first.
* `EndOfLine.outLine`, `EndOfLine.innLine`: the lines of an instance, on numbers.
* `GridLines.IsDrawing`: two maps on the grid compute the candidates of a drawing.
* `EndOfLine.back`: the back-map.

## Main statements

* `GridLines.IsDrawing.edge_succ_iff`, `GridLines.IsDrawing.edge_pred_iff`: the graph of
  the two maps has exactly the edges of the drawing.
* `EndOfLine.isSolution_back`: a leaf of the drawing other than the origin is the place
  of a vertex that solves the End-of-Line instance.

## Implementation notes

The proof follows no line. A leaf other than the origin has exactly one of its two edges
(`GridLines.isLeaf_iff`), the graph of the two maps has exactly the edges of the drawing,
and the drawing has a point with exactly one edge only at the place of a vertex with
exactly one edge (`GridDrawing.exists_center_of_isSome_ne`). Dropping the two lowest bits
of the first coordinate of the point `(4z + 1, 4z + 1)` gives `z`.

The lines of an instance are read on numbers: `outLine z` is `S z` if `P (S z) = z`, and
`z` itself otherwise, and the same for `innLine` with the two circuits exchanged. A line
from a vertex to itself is no edge, so a self-loop of the End-of-Line graph is not drawn;
a vertex with a self-loop is no solution on either side.

## References

* [X. Chen, X. Deng, *On the complexity of 2D discrete fixed point problem*, ECCC
  TR06-037, 2006, Section 4, pp. 6 to 7][CD06]
* [C. Daskalakis, P. W. Goldberg, C. H. Papadimitriou, *The complexity of computing a Nash
  equilibrium*, SIAM J. Comput. 39(1), 2009, Section 3.1, p. 202][DGP09]
-/

@[expose] public section

namespace TfnpLean

open GridDrawing

namespace GridLines

variable {m : ℕ} {out inn : ℕ → ℕ} {S' P' : Point m → Point m}

/-- The two coordinates of a point as numbers. -/
def coords (u : Point m) : ℕ × ℕ := (u.1, u.2)

theorem coords_injective : Function.Injective (coords (m := m)) := fun _ _ h =>
  Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

theorem coords_origin : coords (origin : Point m) = (0, 0) := rfl

/-- (E2) on numbers. -/
theorem isStep_iff_adj {u v : Point m} : IsStep u v ↔ Adj (coords u) (coords v) := by
  simp only [IsStep, directions, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Adj,
    coords]
  omega

/-- The maps `S'` and `P'` on the grid compute the two candidates of the drawing of the
lines `out` and `inn`. -/
structure IsDrawing (out inn : ℕ → ℕ) (S' P' : Point m → Point m) : Prop where
  /-- `S'` computes the successor candidate of the drawing. -/
  succ : ∀ u, coords (S' u) = GridDrawing.succ out inn (coords u)
  /-- `P'` computes the predecessor candidate of the drawing. -/
  pred : ∀ u, coords (P' u) = GridDrawing.pred out inn (coords u)

namespace IsDrawing

variable (hd : IsDrawing out inn S' P') (hl : IsLines out inn)
include hd hl

/-- The graph of the two maps has the edge from `u` to `S'(u)` exactly if the drawing has
an edge that leaves `u`. -/
theorem edge_succ_iff (u : Point m) :
    Edge S' P' u (S' u) ↔ (outDir out inn (coords u)).isSome = true := by
  constructor
  · intro hE
    by_contra hnone
    have hS : S' u = u := coords_injective <| by
      rw [hd.succ, succ_of_outDir_eq_none (Option.not_isSome_iff_eq_none.1 hnone)]
    have hstep := hE.2.1
    rw [hS, isStep_iff_adj] at hstep
    exact ne_of_adj hstep rfl
  · intro h
    obtain ⟨d, hdir⟩ := Option.isSome_iff_exists.1 h
    refine ⟨⟨rfl, coords_injective ?_⟩, isStep_iff_adj.2 ?_, fun hE3 => ?_⟩
    · rw [hd.pred, hd.succ, pred_succ hl hdir]
    · rw [hd.succ, succ_of_outDir hdir]
      exact adj_move_of_outDir hdir
    · refine succ_ne_pred (.inl h) ?_
      rw [← hd.succ, ← hd.pred, hE3.2]

/-- The graph of the two maps has the edge from `P'(u)` to `u` exactly if the drawing has
an edge that enters `u`. -/
theorem edge_pred_iff (u : Point m) :
    Edge S' P' (P' u) u ↔ (inDir out inn (coords u)).isSome = true := by
  constructor
  · intro hE
    by_contra hnone
    have hP : P' u = u := coords_injective <| by
      rw [hd.pred, pred_of_inDir_eq_none (Option.not_isSome_iff_eq_none.1 hnone)]
    have hstep := hE.2.1
    rw [hP, isStep_iff_adj] at hstep
    exact ne_of_adj hstep rfl
  · intro h
    obtain ⟨d, hdir⟩ := Option.isSome_iff_exists.1 h
    refine ⟨⟨coords_injective ?_, rfl⟩, isStep_iff_adj.2 ?_, fun hE3 => ?_⟩
    · rw [hd.succ, hd.pred, succ_pred hl hdir]
    · rw [hd.pred, pred_of_inDir hdir]
      exact adj_opp_move_of_inDir hdir
    · refine succ_ne_pred (.inr h) ?_
      rw [← hd.succ, ← hd.pred, hE3.1]

/-- At a leaf the drawing has exactly one of the two edges. -/
theorem isSome_ne_of_isLeaf {u : Point m} (h : IsLeaf S' P' u) :
    (outDir out inn (coords u)).isSome ≠ (inDir out inn (coords u)).isSome := by
  rw [isLeaf_iff, hd.edge_succ_iff hl, hd.edge_pred_iff hl] at h
  intro heq
  rw [heq] at h
  exact (iff_not_self h).elim

/-- The three equations at the origin: no edge enters the origin, and the edge that leaves
it goes one step east. -/
theorem start : P' origin = origin ∧
    (((S' origin).1 : ℕ) = 1 ∧ ((S' origin).2 : ℕ) = 0) ∧ P' (S' origin) = origin := by
  have hS : coords (S' origin) = (1, 0) := by
    rw [hd.succ, coords_origin, succ_of_outDir outDir_origin]
    rfl
  refine ⟨coords_injective ?_, ⟨congrArg Prod.fst hS, congrArg Prod.snd hS⟩,
    coords_injective ?_⟩
  · rw [hd.pred, coords_origin, pred_of_inDir_eq_none inDir_origin]
  · rw [hd.pred, hd.succ, coords_origin, pred_succ hl outDir_origin]

end IsDrawing

end GridLines

namespace EndOfLine

open GridLines

variable {n : ℕ}

/-- The number a vertex stands for, lowest bit first. -/
def vertexNat (v : Vertex n) : ℕ := Nat.ofBits v

/-- The vertex on `n` bits that stands for the number `z`: its `n` lowest bits. -/
def natVertex (n : ℕ) (z : ℕ) : Vertex n := fun i => z.testBit i

theorem vertexNat_lt (v : Vertex n) : vertexNat v < 2 ^ n := Nat.ofBits_lt_two_pow v

theorem natVertex_vertexNat (v : Vertex n) : natVertex n (vertexNat v) = v :=
  funext fun i => Nat.testBit_ofBits_lt v i i.isLt

theorem vertexNat_natVertex {z : ℕ} (hz : z < 2 ^ n) : vertexNat (natVertex n z) = z := by
  unfold vertexNat natVertex
  rw [Nat.ofBits_testBit, Nat.mod_eq_of_lt hz]

theorem vertexNat_injective : Function.Injective (vertexNat (n := n)) :=
  Function.LeftInverse.injective natVertex_vertexNat

theorem natVertex_zero : natVertex n 0 = zeros := funext fun i => Nat.zero_testBit i

theorem vertexNat_zeros : vertexNat (zeros : Vertex n) = 0 := by
  rw [← natVertex_zero, vertexNat_natVertex (Nat.two_pow_pos n)]

/-- A function on vertices as a function on numbers. -/
def natFn (F : Vertex n → Vertex n) (a : ℕ) : ℕ := vertexNat (F (natVertex n a))

theorem natFn_lt (F : Vertex n → Vertex n) (a : ℕ) : natFn F a < 2 ^ n := vertexNat_lt _

theorem natFn_vertexNat (F : Vertex n → Vertex n) (v : Vertex n) :
    natFn F (vertexNat v) = vertexNat (F v) := by
  rw [natFn, natVertex_vertexNat]

/-- Where the line leaves the vertex `z`: the successor candidate, if the predecessor
candidate leads back from it, and `z` itself if not. -/
def outLine (S P : Vertex n → Vertex n) : ℕ → ℕ := line (2 ^ n) (natFn S) (natFn P)

/-- Where the line enters the vertex `z` from. -/
def innLine (S P : Vertex n → Vertex n) : ℕ → ℕ := line (2 ^ n) (natFn P) (natFn S)

theorem isLines_outLine_innLine {S P : Vertex n → Vertex n} (hP : P zeros = zeros) :
    IsLines (outLine S P) (innLine S P) :=
  isLines_line (natFn_lt S) (natFn_lt P) <| by
    rw [natFn, natVertex_zero, hP, vertexNat_zeros]

/-- The back-map: the vertex whose number is the first coordinate without its two lowest
bits. -/
def back (u : Point (n + 2)) : Vertex n := natVertex n ((u.1 : ℕ) / 4)

/-- Correctness of the back-map, on maps. If `S'` and `P'` compute the two candidates of
the drawing of an End-of-Line instance, every solution of lines on a grid for them is
mapped back to a solution of the instance: a leaf other than the origin is the place of a
vertex, and that vertex is a sink, or a source other than `0^n`. -/
theorem isSolution_back {S P : Vertex n → Vertex n} (hP : P zeros = zeros)
    (hS : S zeros ≠ zeros) {S' P' : Point (n + 2) → Point (n + 2)}
    (hd : IsDrawing (outLine S P) (innLine S P) S' P') {u : Point (n + 2)}
    (hu : GridLines.IsSolution S' P' u) : EndOfLine.IsSolution S P (back u) := by
  have hl := isLines_outLine_innLine (S := S) hP
  obtain ⟨hne, hleaf⟩ := hu
  have hp : coords u ≠ (0, 0) := fun h => hne (coords_injective (h.trans coords_origin.symm))
  obtain ⟨z, hz, hend⟩ := exists_center_of_isSome_ne hl hp (hd.isSome_ne_of_isLeaf hl hleaf)
  have hu1 : (u.1 : ℕ) = 4 * z + 1 := congrArg Prod.fst hz
  have hzlt : z < 2 ^ n := by
    have h4 : 2 ^ (n + 2) = 2 ^ n * 2 * 2 := by rw [pow_succ, pow_succ]
    have := u.1.isLt
    omega
  have hback : back u = natVertex n z := by
    unfold back
    rw [show (u.1 : ℕ) / 4 = z by omega]
  rw [hback]
  have hv : vertexNat (natVertex n z) = z := vertexNat_natVertex hzlt
  have hSP : natFn P (natFn S z) = z ↔ P (S (natVertex n z)) = natVertex n z := by
    rw [natFn, natFn, natVertex_vertexNat]
    exact ⟨fun h => vertexNat_injective (h.trans hv.symm), fun h => by rw [h, hv]⟩
  have hPS : natFn S (natFn P z) = z ↔ S (P (natVertex n z)) = natVertex n z := by
    rw [natFn, natFn, natVertex_vertexNat]
    exact ⟨fun h => vertexNat_injective (h.trans hv.symm), fun h => by rw [h, hv]⟩
  rcases hend with ⟨ho, hi, hz0⟩ | ⟨ho, hi⟩
  · refine .inr ⟨fun h => ne_of_line_ne hzlt ho hi (hPS.2 h), fun h => hz0 ?_⟩
    rw [← hv, h, vertexNat_zeros]
  · refine .inl fun h => ?_
    obtain ⟨hSz, hPz⟩ := eq_of_line_eq hzlt ho (hSP.2 h)
    rcases hi with hi | hz0
    · exact hi (line_eq_self_of_eq hPz)
    · subst hz0
      refine hS (vertexNat_injective ?_)
      rw [vertexNat_zeros, ← natVertex_zero]
      exact hSz

end EndOfLine

end TfnpLean
