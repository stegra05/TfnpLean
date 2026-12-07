/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.GridLines

/-!
# Degrees in the graph of lines on a grid

In the graph `G_{S',P'}` of `TfnpLean.GridLines` every point has at most one outgoing edge,
to `S'(u)`, and at most one incoming edge, from `P'(u)`. So a degree is `1` or `0`, and a
leaf is a point with exactly one of these two edges.

## Main statements

* `GridLines.outDegree_eq`, `GridLines.inDegree_eq`: a degree is `1` if the edge to the
  successor candidate, or from the predecessor candidate, is there, and `0` if not.
* `GridLines.isLeaf_iff`: a leaf has exactly one of the two edges.
-/

@[expose] public section

namespace TfnpLean.GridLines

variable {m : ℕ} {S P : Point m → Point m} {u v : Point m}

/-- The only candidate for an outgoing edge of `u` is the edge to `S'(u)`. -/
theorem outDegree_eq (S P : Point m → Point m) (u : Point m) :
    outDegree S P u = if Edge S P u (S u) then 1 else 0 := by
  unfold outDegree
  split_ifs with h
  · rw [Finset.card_eq_one]
    refine ⟨S u, Finset.ext fun v => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hv => hv.1.1.symm, fun hv => hv ▸ h⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _ hv
    have hSu : S u = v := hv.1.1
    rw [← hSu] at hv
    exact h hv

/-- The only candidate for an incoming edge of `u` is the edge from `P'(u)`. -/
theorem inDegree_eq (S P : Point m → Point m) (u : Point m) :
    inDegree S P u = if Edge S P (P u) u then 1 else 0 := by
  unfold inDegree
  split_ifs with h
  · rw [Finset.card_eq_one]
    refine ⟨P u, Finset.ext fun w => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hw => hw.1.2.symm, fun hw => hw ▸ h⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ hw
    have hPu : P u = w := hw.1.2
    rw [← hPu] at hw
    exact h hw

/-- A leaf has exactly one of its two possible edges. -/
theorem isLeaf_iff (S P : Point m → Point m) (u : Point m) :
    IsLeaf S P u ↔ (Edge S P u (S u) ↔ ¬ Edge S P (P u) u) := by
  unfold IsLeaf
  rw [outDegree_eq, inDegree_eq]
  split_ifs <;> simp [*]

end TfnpLean.GridLines
