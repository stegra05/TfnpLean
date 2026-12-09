/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Fin.Basic

/-!
# Three-lane labelling of lines on a grid

The combinatorial core of the reduction from lines on a grid (`TfnpLean.GridLines`) to
StrongSperner in two dimensions (`TfnpLean.StrongSperner`, `N = 2`), replacing Chen and
Deng's three-colour painting [CD06, Section 5] by a four-label painting for the signs
`{-1, +1}²` [DFHM24, Remark 3, p. 11].

A directed graph on the vertex grid `{0, …, K - 1}²` with unit-step edges, in-degree and
out-degree at most `1`, no antiparallel edges, and only the outgoing edge `(0, 0) → (1, 0)`
at the origin is painted onto the grid `{0, …, 4K + 1}²`:

* the vertex `u = (u₁, u₂)` sits at `φ(u) = (4u₁ + 3, 4u₂ + 3)`;
* every edge becomes a road segment of length `4`, and a fixed feeder
  `(0, 0), (0, 1), (0, 2), (0, 3), (1, 3), (2, 3)` leads from the bottom-left corner into
  `φ(0, 0) = (3, 3)`;
* road points get `α = (true, true)`, points immediately to the left of a road (and outside
  the road) get `β = (true, false)`, points immediately to the right get `δ = (false, true)`,
  the remaining left wall gets `β`, the remaining bottom wall gets `δ`, and all other points
  get `γ = (false, false)`.

In two dimensions a StrongSperner solution is a pair of points within `ℓ∞`-distance `1`
whose labels are opposite in both coordinates (`{α, γ}` or `{β, δ}`). Every adjacent pair in
`{0, …, 4K + 1}²` lies in the corner region `{0, …, 5}²`, in one of the two margins, or in
the `5 × 5` window around `φ(u)` for some `u ≠ (0, 0)`. Finite checks on the corner region
and the `21` admissible window types show that no `{β, δ}` pair occurs anywhere and an
`{α, γ}` pair occurs only at `φ(u)` for a leaf `u ≠ (0, 0)`.

## Main definitions

* `ThreeLane.Dir`: the four unit directions, with `opp`, `left`, `right`, `move`, and
  integer vectors.
* `ThreeLane.IsGridGraph`: the four properties assumed of the source graph on `{0, …, K - 1}²`.
* `ThreeLane.feederRoad`, `ThreeLane.road`: road points and their arrival/departure
  directions.
* `ThreeLane.inLeft`, `ThreeLane.inRight`, `ThreeLane.label`: the three-lane labelling.
* `ThreeLane.windowRoad`, `ThreeLane.windowLabel`, `ThreeLane.cornerRoad`,
  `ThreeLane.cornerLabel`: local models on `5 × 5` windows and on the `6 × 6` corner region.

## Main statements

* `ThreeLane.label_boundaryLow_fst`, `ThreeLane.label_boundaryLow_snd`,
  `ThreeLane.label_boundaryHigh_fst`, `ThreeLane.label_boundaryHigh_snd`: the labelling
  satisfies StrongSperner's boundary conditions on `{0, …, 4K + 1}²`.
* `ThreeLane.not_inLeft_and_inRight`: the left and right lanes are disjoint everywhere on
  `{0, …, 4K + 1}²`.
* `ThreeLane.exists_leaf_of_opposite`: any adjacent pair in `{0, …, 4K + 1}²` with opposite
  labels contains `φ(u)` for a leaf `u ≠ (0, 0)` of the source graph.

## Implementation notes

Coordinates are `0`-indexed (`0, …, 4K + 1`), matching `TfnpLean.StrongSperner` (D23).
The `5 × 5` window around `φ(u)` depends only on `(inG u, outG u)`, and the `6 × 6` corner
region is fixed. Both finite checks are closed by `decide`.

## References

* [A. Deligkas, J. Fearnley, A. Hollender, T. Melissourgos, *Pure-Circuit: Tight
  Inapproximability for PPAD*, J. ACM 71(5), 2024, Definition 2 and Remark 3][DFHM24]
* [X. Chen, X. Deng, *On the complexity of 2D discrete fixed point problem*, ECCC
  TR06-037, 2006, Section 5][CD06]
-/

@[expose] public section

namespace TfnpLean.ThreeLane

/-! ### Directions -/

/-- A unit direction on the integer grid. -/
inductive Dir where
  /-- `+e₁ = (1, 0)`. -/
  | east
  /-- `-e₁ = (-1, 0)`. -/
  | west
  /-- `+e₂ = (0, 1)`. -/
  | north
  /-- `-e₂ = (0, -1)`. -/
  | south
  deriving DecidableEq, Repr

namespace Dir

/-- The opposite direction `-d`. -/
def opp : Dir → Dir
  | east => west
  | west => east
  | north => south
  | south => north

/-- The `90°` counter-clockwise turn `l(d) = (-d₂, d₁)`. -/
def left : Dir → Dir
  | east => north
  | north => west
  | west => south
  | south => east

/-- The `90°` clockwise turn `r(d) = (d₂, -d₁)`. -/
def right : Dir → Dir
  | east => south
  | south => west
  | west => north
  | north => east

/-- The signed unit vector of a direction. -/
def vec : Dir → ℤ × ℤ
  | east => (1, 0)
  | west => (-1, 0)
  | north => (0, 1)
  | south => (0, -1)

/-- One unit step from `u` in direction `d` (truncated at `0` on underflow). -/
def move : Dir → ℕ × ℕ → ℕ × ℕ
  | east, u => (u.1 + 1, u.2)
  | west, u => (u.1 - 1, u.2)
  | north, u => (u.1, u.2 + 1)
  | south, u => (u.1, u.2 - 1)

theorem opp_opp (d : Dir) : d.opp.opp = d := by cases d <;> rfl

/-- All four directions as a list. -/
def all : List Dir := [.east, .west, .north, .south]

theorem mem_all (d : Dir) : d ∈ all := by cases d <;> simp [all]

end Dir

instance : DecidablePred (fun p : Option Dir => p.isSome) := inferInstance

/-- Universal quantification over `Option Dir` is decidable. -/
instance {P : Option Dir → Prop} [DecidablePred P] : Decidable (∀ o : Option Dir, P o) :=
  decidable_of_iff (P none ∧ P (some .east) ∧ P (some .west) ∧ P (some .north) ∧ P (some .south))
    ⟨fun ⟨h0, h1, h2, h3, h4⟩ o => by
      rcases o with _ | d
      · exact h0
      · cases d <;> assumption,
     fun h => ⟨h none, h (some .east), h (some .west), h (some .north), h (some .south)⟩⟩

/-- Universal quantification over `Dir` is decidable. -/
instance {P : Dir → Prop} [DecidablePred P] : Decidable (∀ d : Dir, P d) :=
  decidable_of_iff (P .east ∧ P .west ∧ P .north ∧ P .south)
    ⟨fun ⟨h1, h2, h3, h4⟩ d => by cases d <;> assumption,
     fun h => ⟨h .east, h .west, h .north, h .south⟩⟩

/-! ### Source graph interface -/

/-- The four properties of a directed grid graph on `{0, …, K - 1}²` used by the three-lane
painting: unit-step edges inside the grid, degrees at most `1` (`inG` and `outG` give the
travel direction of the unique incoming and outgoing edge at each vertex), no antiparallel
pair, and at the origin `(0, 0)` no incoming edge and outgoing edge east. -/
structure IsGridGraph (K : ℕ) (inG outG : ℕ × ℕ → Option Dir) : Prop where
  /-- Every outgoing edge starts inside `{0, …, K - 1}²` and stays inside it. -/
  out_bounds : ∀ u d, outG u = some d →
    u.1 < K ∧ u.2 < K ∧
    (d = .east → u.1 + 1 < K) ∧ (d = .west → 0 < u.1) ∧
    (d = .north → u.2 + 1 < K) ∧ (d = .south → 0 < u.2)
  /-- An outgoing edge from `u` in direction `d` is an incoming edge at `d.move u`. -/
  out_in : ∀ u d, outG u = some d → inG (d.move u) = some d
  /-- Every incoming edge arrives from inside `{0, …, K - 1}²` and matches `outG` there. -/
  in_out : ∀ u d, inG u = some d →
    u.1 < K ∧ u.2 < K ∧
    (d = .east → 0 < u.1) ∧ (d = .west → u.1 + 1 < K) ∧
    (d = .north → 0 < u.2) ∧ (d = .south → u.2 + 1 < K) ∧
    outG (d.opp.move u) = some d
  /-- No pair of antiparallel edges: an outgoing edge in direction `d` cannot meet an
  incoming edge in direction `-d`. -/
  no_anti : ∀ u d, outG u = some d → inG u ≠ some d.opp
  /-- The origin `(0, 0)` has no incoming edge and its outgoing edge goes east. -/
  origin : inG (0, 0) = none ∧ outG (0, 0) = some .east

namespace IsGridGraph

variable {K : ℕ} {inG outG : ℕ × ℕ → Option Dir}

theorem two_le (hG : IsGridGraph K inG outG) : 2 ≤ K := by
  have hb := (hG.out_bounds (0, 0) .east hG.origin.2).2.2.1 rfl
  omega

theorem out_eq_east_iff (hG : IsGridGraph K inG outG) (u : ℕ × ℕ) :
    outG u = some .east ↔ inG (u.1 + 1, u.2) = some .east := by
  constructor
  · intro h; exact hG.out_in u .east h
  · intro h
    have hi := hG.in_out (u.1 + 1, u.2) .east h
    simpa [Dir.opp, Dir.move] using hi.2.2.2.2.2.2

theorem out_eq_west_iff (hG : IsGridGraph K inG outG) (u : ℕ × ℕ) :
    outG (u.1 + 1, u.2) = some .west ↔ inG u = some .west := by
  constructor
  · intro h
    simpa [Dir.move] using hG.out_in (u.1 + 1, u.2) .west h
  · intro h
    have hi := hG.in_out u .west h
    simpa [Dir.opp, Dir.move] using hi.2.2.2.2.2.2

theorem out_eq_north_iff (hG : IsGridGraph K inG outG) (u : ℕ × ℕ) :
    outG u = some .north ↔ inG (u.1, u.2 + 1) = some .north := by
  constructor
  · intro h; exact hG.out_in u .north h
  · intro h
    have hi := hG.in_out (u.1, u.2 + 1) .north h
    simpa [Dir.opp, Dir.move] using hi.2.2.2.2.2.2

theorem out_eq_south_iff (hG : IsGridGraph K inG outG) (u : ℕ × ℕ) :
    outG (u.1, u.2 + 1) = some .south ↔ inG u = some .south := by
  constructor
  · intro h
    simpa [Dir.move] using hG.out_in (u.1, u.2 + 1) .south h
  · intro h
    have hi := hG.in_out u .south h
    simpa [Dir.opp, Dir.move] using hi.2.2.2.2.2.2

theorem out_eq_none_of_ge (hG : IsGridGraph K inG outG) {u : ℕ × ℕ}
    (hu : K ≤ u.1 ∨ K ≤ u.2) : outG u = none := by
  cases h : outG u with
  | none => rfl
  | some d =>
    have hb := hG.out_bounds u d h
    omega

theorem in_eq_none_of_ge (hG : IsGridGraph K inG outG) {u : ℕ × ℕ}
    (hu : K ≤ u.1 ∨ K ≤ u.2) : inG u = none := by
  cases h : inG u with
  | none => rfl
  | some d =>
    have hb := hG.in_out u d h
    omega

end IsGridGraph

/-! ### Road points and lanes -/

/-- Arrival and departure directions on the fixed feeder from `(0, 0)` to `φ(0, 0) = (3, 3)`. -/
def feederRoad : ℕ × ℕ → Option (Option Dir × Option Dir)
  | (0, 0) => some (none, some .north)
  | (0, 1) => some (some .north, some .north)
  | (0, 2) => some (some .north, some .north)
  | (0, 3) => some (some .north, some .east)
  | (1, 3) => some (some .east, some .east)
  | (2, 3) => some (some .east, some .east)
  | _ => none

theorem feederRoad_eq_none {q : ℕ × ℕ} (h : 3 ≤ q.1 ∨ 4 ≤ q.2) : feederRoad q = none := by
  rcases q with ⟨qx, qy⟩
  rcases qx with _ | _ | _ | qx <;> rcases qy with _ | _ | _ | _ | qy <;>
    simp_all [feederRoad]

/-- The arrival and departure directions of a grid point `q` if it lies on the road, or `none`
otherwise. Vertices sit at `φ(u) = (4u₁ + 3, 4u₂ + 3)`. -/
def road (inG outG : ℕ × ℕ → Option Dir) (q : ℕ × ℕ) : Option (Option Dir × Option Dir) :=
  if q.1 < 3 ∨ q.2 < 3 then
    feederRoad q
  else
    let ux := (q.1 - 3) / 4
    let rx := (q.1 - 3) % 4
    let uy := (q.2 - 3) / 4
    let ry := (q.2 - 3) % 4
    if rx = 0 ∧ ry = 0 then
      if ux = 0 ∧ uy = 0 then
        some (some .east, outG (0, 0))
      else
        let din := inG (ux, uy)
        let dout := outG (ux, uy)
        if din.isNone ∧ dout.isNone then none else some (din, dout)
    else if ry = 0 then
      if outG (ux, uy) = some .east then some (some .east, some .east)
      else if outG (ux + 1, uy) = some .west then some (some .west, some .west)
      else none
    else if rx = 0 then
      if outG (ux, uy) = some .north then some (some .north, some .north)
      else if outG (ux, uy + 1) = some .south then some (some .south, some .south)
      else none
    else
      none

/-- Whether the offset `(dx, dy) = p - q` places `p` in `Left(q)` for a road point `q` with
directions `info = (din, dout)`. -/
def isLeftOffset (info : Option Dir × Option Dir) (dx dy : ℤ) : Bool :=
  (match info.1 with | some d => d.left.vec == (dx, dy) | none => false) ||
  (match info.2 with | some d => d.left.vec == (dx, dy) | none => false) ||
  (match info.1, info.2 with
    | some d₁, some d₂ =>
      d₁ != d₂ && (d₁.left.vec.1 + d₂.left.vec.1 == dx) &&
        (d₁.left.vec.2 + d₂.left.vec.2 == dy)
    | _, _ => false)

/-- Whether the offset `(dx, dy) = p - q` places `p` in `Right(q)` for a road point `q` with
directions `info = (din, dout)`. -/
def isRightOffset (info : Option Dir × Option Dir) (dx dy : ℤ) : Bool :=
  (match info.1 with | some d => d.right.vec == (dx, dy) | none => false) ||
  (match info.2 with | some d => d.right.vec == (dx, dy) | none => false) ||
  (match info.1, info.2 with
    | some d₁, some d₂ =>
      d₁ != d₂ && (d₁.right.vec.1 + d₂.right.vec.1 == dx) &&
        (d₁.right.vec.2 + d₂.right.vec.2 == dy)
    | _, _ => false)

/-- Check one neighbour `q = p + (ox, oy)` (with `ox, oy ∈ {-1, 0, 1}`) against `pred` on the
offset `p - q = (-ox, -oy)`. Out-of-grid neighbours (`q < 0`) return `false`. -/
def checkNbr (r : ℕ × ℕ → Option (Option Dir × Option Dir))
    (pred : Option Dir × Option Dir → ℤ → ℤ → Bool) (p : ℕ × ℕ) (ox oy : ℤ) : Bool :=
  if (ox < 0 ∧ p.1 = 0) ∨ (oy < 0 ∧ p.2 = 0) then false
  else
    let qx : ℕ := if ox < 0 then p.1 - 1 else if ox > 0 then p.1 + 1 else p.1
    let qy : ℕ := if oy < 0 then p.2 - 1 else if oy > 0 then p.2 + 1 else p.2
    match r (qx, qy) with
    | none => false
    | some info => pred info (-ox) (-oy)

/-- Whether any of the eight king-neighbours of `p` puts `p` in its side set (`pred`). -/
def hasSideNbr (r : ℕ × ℕ → Option (Option Dir × Option Dir))
    (pred : Option Dir × Option Dir → ℤ → ℤ → Bool) (p : ℕ × ℕ) : Bool :=
  checkNbr r pred p (-1) (-1) || checkNbr r pred p (-1) 0 || checkNbr r pred p (-1) 1 ||
  checkNbr r pred p 0 (-1) || checkNbr r pred p 0 1 ||
  checkNbr r pred p 1 (-1) || checkNbr r pred p 1 0 || checkNbr r pred p 1 1

/-- Whether `p` lies in the left lane `Lf` (adjacent to a road point on its left, and not
itself on the road). -/
def inLeft (inG outG : ℕ × ℕ → Option Dir) (p : ℕ × ℕ) : Bool :=
  !(road inG outG p).isSome && hasSideNbr (road inG outG) isLeftOffset p

/-- Whether `p` lies in the right lane `Rt`. -/
def inRight (inG outG : ℕ × ℕ → Option Dir) (p : ℕ × ℕ) : Bool :=
  !(road inG outG p).isSome && hasSideNbr (road inG outG) isRightOffset p

/-- The three-lane labelling `λ(p) ∈ {false, true}²`:
`α = (true, true)` on the road, `β = (true, false)` on the left lane and left wall,
`δ = (false, true)` on the right lane and bottom wall, `γ = (false, false)` elsewhere. -/
def label (inG outG : ℕ × ℕ → Option Dir) (p : ℕ × ℕ) : Bool × Bool :=
  if (road inG outG p).isSome then (true, true)
  else if hasSideNbr (road inG outG) isLeftOffset p then (true, false)
  else if hasSideNbr (road inG outG) isRightOffset p then (false, true)
  else if p.1 = 0 then (true, false)
  else if p.2 = 0 then (false, true)
  else (false, false)

/-- Two labels are opposite in both coordinates (the StrongSperner solution condition for
`N = 2`). -/
def isOpposite (l₁ l₂ : Bool × Bool) : Bool :=
  (l₁.1 != l₂.1) && (l₁.2 != l₂.2)

/-! ### Boundary conditions -/

/-- No road point has a coordinate `≥ 4K`. -/
theorem road_eq_none_of_ge {K : ℕ} {inG outG : ℕ × ℕ → Option Dir}
    (hG : IsGridGraph K inG outG) {q : ℕ × ℕ} (hq : 4 * K ≤ q.1 ∨ 4 * K ≤ q.2) :
    road inG outG q = none := by
  have hK : 2 ≤ K := hG.two_le
  dsimp only [road]
  split_ifs with hlt h00 h00' hnn hry hE hW hrx hN hS
  · exact feederRoad_eq_none (by omega)
  · exfalso; omega
  · rfl
  · exfalso
    have : K ≤ (q.1 - 3) / 4 ∨ K ≤ (q.2 - 3) / 4 := by omega
    have hi := hG.in_eq_none_of_ge (u := ((q.1 - 3) / 4, (q.2 - 3) / 4)) this
    have ho := hG.out_eq_none_of_ge (u := ((q.1 - 3) / 4, (q.2 - 3) / 4)) this
    simp [hi, ho] at hnn
  · exfalso
    have hb := (hG.out_bounds ((q.1 - 3) / 4, (q.2 - 3) / 4) .east hE)
    have h1 := hb.2.2.1 rfl
    omega
  · exfalso
    have hb := hG.out_bounds ((q.1 - 3) / 4 + 1, (q.2 - 3) / 4) .west hW
    omega
  · rfl
  · exfalso
    have hb := hG.out_bounds ((q.1 - 3) / 4, (q.2 - 3) / 4) .north hN
    have h1 := hb.2.2.2.2.1 rfl
    omega
  · exfalso
    have hb := hG.out_bounds ((q.1 - 3) / 4, (q.2 - 3) / 4 + 1) .south hS
    omega
  · rfl
  · rfl

private theorem hasSideNbr_congr {r₁ r₂ : ℕ × ℕ → Option (Option Dir × Option Dir)}
    {pred : Option Dir × Option Dir → ℤ → ℤ → Bool} {p : ℕ × ℕ}
    (h : ∀ q : ℕ × ℕ, q.1 ≤ p.1 + 1 → p.1 ≤ q.1 + 1 → q.2 ≤ p.2 + 1 → p.2 ≤ q.2 + 1 →
      r₁ q = r₂ q) :
    hasSideNbr r₁ pred p = hasSideNbr r₂ pred p := by
  have hnbr : ∀ ox oy : ℤ, (-1 ≤ ox ∧ ox ≤ 1) → (-1 ≤ oy ∧ oy ≤ 1) →
      checkNbr r₁ pred p ox oy = checkNbr r₂ pred p ox oy := by
    intro ox oy hox hoy
    dsimp only [checkNbr]
    split_ifs <;> first | rfl | rw [h _ (by omega) (by omega) (by omega) (by omega)]
  simp only [hasSideNbr,
    hnbr (-1) (-1) (by omega) (by omega), hnbr (-1) 0 (by omega) (by omega),
    hnbr (-1) 1 (by omega) (by omega), hnbr 0 (-1) (by omega) (by omega),
    hnbr 0 1 (by omega) (by omega), hnbr 1 (-1) (by omega) (by omega),
    hnbr 1 0 (by omega) (by omega), hnbr 1 1 (by omega) (by omega)]

private theorem hasSideNbr_eq_false_of_road_none
    {r : ℕ × ℕ → Option (Option Dir × Option Dir)}
    {pred : Option Dir × Option Dir → ℤ → ℤ → Bool} {p : ℕ × ℕ}
    (h : ∀ q : ℕ × ℕ, q.1 ≤ p.1 + 1 → p.1 ≤ q.1 + 1 → q.2 ≤ p.2 + 1 → p.2 ≤ q.2 + 1 →
      r q = none) :
    hasSideNbr r pred p = false := by
  rw [hasSideNbr_congr (r₂ := fun _ => none) h]
  simp only [hasSideNbr, checkNbr]
  split_ifs <;> rfl

/-- On the right boundary `p₁ = 4K + 1`, the first sign is `false` (`-1`). -/
theorem label_boundaryHigh_fst {K : ℕ} {inG outG : ℕ × ℕ → Option Dir}
    (hG : IsGridGraph K inG outG) {p : ℕ × ℕ} (hp : p.1 = 4 * K + 1) :
    (label inG outG p).1 = false := by
  have hK : 2 ≤ K := hG.two_le
  have hr : road inG outG p = none := road_eq_none_of_ge hG (.inl (by omega))
  have hnone : ∀ q : ℕ × ℕ, q.1 ≤ p.1 + 1 → p.1 ≤ q.1 + 1 → q.2 ≤ p.2 + 1 → p.2 ≤ q.2 + 1 →
      road inG outG q = none := fun q _ h1 _ _ => road_eq_none_of_ge hG (.inl (by omega))
  unfold label
  rw [hr, hasSideNbr_eq_false_of_road_none hnone, hasSideNbr_eq_false_of_road_none hnone]
  have hne : p.1 ≠ 0 := by omega
  simp [hne]
  split_ifs <;> rfl

/-- On the top boundary `p₂ = 4K + 1`, the second sign is `false` (`-1`). -/
theorem label_boundaryHigh_snd {K : ℕ} {inG outG : ℕ × ℕ → Option Dir}
    (hG : IsGridGraph K inG outG) {p : ℕ × ℕ} (hp : p.2 = 4 * K + 1) :
    (label inG outG p).2 = false := by
  have hK : 2 ≤ K := hG.two_le
  have hr : road inG outG p = none := road_eq_none_of_ge hG (.inr (by omega))
  have hnone : ∀ q : ℕ × ℕ, q.1 ≤ p.1 + 1 → p.1 ≤ q.1 + 1 → q.2 ≤ p.2 + 1 → p.2 ≤ q.2 + 1 →
      road inG outG q = none := fun q _ _ _ h2 => road_eq_none_of_ge hG (.inr (by omega))
  unfold label
  rw [hr, hasSideNbr_eq_false_of_road_none hnone, hasSideNbr_eq_false_of_road_none hnone]
  have hne : p.2 ≠ 0 := by omega
  simp [hne]
  split_ifs <;> rfl

/-- On the left boundary `p₁ = 0`, the first sign is `true` (`+1`). -/
theorem label_boundaryLow_fst {inG outG : ℕ × ℕ → Option Dir} {p : ℕ × ℕ} (hp : p.1 = 0) :
    (label inG outG p).1 = true := by
  have hR : (road inG outG p).isSome = false →
      hasSideNbr (road inG outG) isRightOffset p = false := by
    intro hnot
    rcases p with ⟨px, py⟩
    simp only at hp
    subst hp
    rw [hasSideNbr_congr (r₂ := feederRoad) (fun q h1 _ _ _ => by
      simp [road, show q.1 < 3 by omega])]
    by_cases hpy : py < 6
    · have hnot' : (feederRoad (0, py)).isSome = false := by
        simpa [road] using hnot
      interval_cases py <;> simp_all [feederRoad, hasSideNbr, checkNbr, isRightOffset, Dir.right,
        Dir.vec]
    · exact hasSideNbr_eq_false_of_road_none fun q _ _ _ h2 => feederRoad_eq_none (by omega)
  unfold label
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · exfalso
    have := hR (by simp [h1])
    simp [this] at h3
  · rfl

/-- On the bottom boundary `p₂ = 0`, the second sign is `true` (`+1`). -/
theorem label_boundaryLow_snd {inG outG : ℕ × ℕ → Option Dir} {p : ℕ × ℕ} (hp : p.2 = 0) :
    (label inG outG p).2 = true := by
  have hL : hasSideNbr (road inG outG) isLeftOffset p = false := by
    rcases p with ⟨px, py⟩
    simp only at hp
    subst hp
    rw [hasSideNbr_congr (r₂ := feederRoad) (fun q _ _ h2 _ => by
      simp [road, show q.2 < 3 by omega])]
    by_cases hpx : px < 4
    · interval_cases px <;> decide
    · exact hasSideNbr_eq_false_of_road_none fun q _ h1 _ _ => feederRoad_eq_none (by omega)
  unfold label
  simp only [hL, Bool.false_eq_true, ↓reduceIte]
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · exfalso
    rcases p with ⟨px, py⟩
    simp only at hp h3
    subst hp; subst h3
    simp [road, feederRoad] at h1
  · rfl

/-! ### Local structure: windows, corner region, and margins -/

/-- The road on the `7 × 7` neighbourhood `c + (dx, dy)` (`-3 ≤ dx, dy ≤ 3`) of a vertex
image `c = φ(u)` (`u ≠ (0, 0)`), determined solely by `(din, dout) = (inG u, outG u)`. -/
def windowRoad (din dout : Option Dir) (dx dy : ℤ) : Option (Option Dir × Option Dir) :=
  if dx = 0 ∧ dy = 0 then
    if din.isNone ∧ dout.isNone then none else some (din, dout)
  else if dy = 0 ∧ 0 < dx then
    if dout = some .east then some (some .east, some .east)
    else if din = some .west then some (some .west, some .west)
    else none
  else if dy = 0 ∧ dx < 0 then
    if din = some .east then some (some .east, some .east)
    else if dout = some .west then some (some .west, some .west)
    else none
  else if dx = 0 ∧ 0 < dy then
    if dout = some .north then some (some .north, some .north)
    else if din = some .south then some (some .south, some .south)
    else none
  else if dx = 0 ∧ dy < 0 then
    if din = some .north then some (some .north, some .north)
    else if dout = some .south then some (some .south, some .south)
    else none
  else
    none

/-- Whether `(a, b)` in the `5 × 5` window (`-2 ≤ a, b ≤ 2`) lies in the side set `pred`
of one of its eight neighbours in `windowRoad din dout`. -/
def windowHasSide (din dout : Option Dir) (pred : Option Dir × Option Dir → ℤ → ℤ → Bool)
    (a b : ℤ) : Bool :=
  let chk (ox oy : ℤ) : Bool :=
    match windowRoad din dout (a + ox) (b + oy) with
    | none => false
    | some info => pred info (-ox) (-oy)
  chk (-1) (-1) || chk (-1) 0 || chk (-1) 1 ||
  chk 0 (-1) || chk 0 1 ||
  chk 1 (-1) || chk 1 0 || chk 1 1

/-- The label at offset `(a, b)` (`-2 ≤ a, b ≤ 2`) in the `5 × 5` window of a vertex with
directions `(din, dout)`. -/
def windowLabel (din dout : Option Dir) (a b : ℤ) : Bool × Bool :=
  if (windowRoad din dout a b).isSome then (true, true)
  else if windowHasSide din dout isLeftOffset a b then (true, false)
  else if windowHasSide din dout isRightOffset a b then (false, true)
  else (false, false)

/-- On the `7 × 7` neighbourhood of `φ(u)` (`u ≠ (0, 0)`), `road` agrees with `windowRoad`. -/
theorem road_window {K : ℕ} {inG outG : ℕ × ℕ → Option Dir} (hG : IsGridGraph K inG outG)
    {u : ℕ × ℕ} (hu0 : u ≠ (0, 0)) {dx dy : ℤ}
    (hdx : -3 ≤ dx ∧ dx ≤ 3) (hdy : -3 ≤ dy ∧ dy ≤ 3) :
    road inG outG ((4 * u.1 + 3 + dx).toNat, (4 * u.2 + 3 + dy).toNat) =
      windowRoad (inG u) (outG u) dx dy := by
  set qx : ℕ := (4 * u.1 + 3 + dx).toNat
  set qy : ℕ := (4 * u.2 + 3 + dy).toNat
  have hqx : (qx : ℤ) = 4 * u.1 + 3 + dx := by omega
  have hqy : (qy : ℤ) = 4 * u.2 + 3 + dy := by omega
  by_cases hlt : qx < 3 ∨ qy < 3
  · -- Only possible if `u.1 = 0 ∧ dx < 0` or `u.2 = 0 ∧ dy < 0`.
    have hfeed : road inG outG (qx, qy) = feederRoad (qx, qy) := by simp [road, hlt]
    rw [hfeed]
    have hnotfeed : feederRoad (qx, qy) = none := by
      have hu : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
        by_contra h
        exact hu0 (Prod.ext (by omega) (by omega))
      exact feederRoad_eq_none (by omega)
    rw [hnotfeed]
    symm
    rcases hlt with hlt | hlt
    · have hu1 : u.1 = 0 := by omega
      have hdxneg : dx < 0 := by omega
      have hnoW : outG u ≠ some .west := fun h => by
        have := (hG.out_bounds u .west h).2.2.2.1 rfl; omega
      have hnoE : inG u ≠ some .east := fun h => by
        have := (hG.in_out u .east h).2.2.1 rfl; omega
      simp only [windowRoad, hnoW, hnoE, ↓reduceIte]
      split_ifs <;> first | rfl | omega
    · have hu2 : u.2 = 0 := by omega
      have hdyneg : dy < 0 := by omega
      have hnoS : outG u ≠ some .south := fun h => by
        have := (hG.out_bounds u .south h).2.2.2.2.2 rfl; omega
      have hnoN : inG u ≠ some .north := fun h => by
        have := (hG.in_out u .north h).2.2.2.2.1 rfl; omega
      simp only [windowRoad, hnoS, hnoN, ↓reduceIte]
      split_ifs <;> first | rfl | omega
  · -- Both `qx ≥ 3` and `qy ≥ 3`.
    push Not at hlt
    have hroad : road inG outG (qx, qy) =
        let ux := (qx - 3) / 4
        let rx := (qx - 3) % 4
        let uy := (qy - 3) / 4
        let ry := (qy - 3) % 4
        if rx = 0 ∧ ry = 0 then
          if ux = 0 ∧ uy = 0 then some (some .east, outG (0, 0))
          else
            let din := inG (ux, uy)
            let dout := outG (ux, uy)
            if din.isNone ∧ dout.isNone then none else some (din, dout)
        else if ry = 0 then
          if outG (ux, uy) = some .east then some (some .east, some .east)
          else if outG (ux + 1, uy) = some .west then some (some .west, some .west)
          else none
        else if rx = 0 then
          if outG (ux, uy) = some .north then some (some .north, some .north)
          else if outG (ux, uy + 1) = some .south then some (some .south, some .south)
          else none
        else none := by
      unfold road
      simp [show ¬ (qx < 3 ∨ qy < 3) by omega]
    rw [hroad]
    by_cases hdx0 : dx = 0
    · by_cases hdy0 : dy = 0
      · -- Center `(0, 0)`
        have hux : (qx - 3) / 4 = u.1 := by omega
        have hrx : (qx - 3) % 4 = 0 := by omega
        have huy : (qy - 3) / 4 = u.2 := by omega
        have hry : (qy - 3) % 4 = 0 := by omega
        have hne0 : ¬ (u.1 = 0 ∧ u.2 = 0) := fun h => hu0 (Prod.ext h.1 h.2)
        simp [windowRoad, hdx0, hdy0, hux, hrx, huy, hry, hne0]
      · by_cases hdypos : 0 < dy
        · -- North arm `dx = 0, dy ∈ {1, 2, 3}`
          have hux : (qx - 3) / 4 = u.1 := by omega
          have hrx : (qx - 3) % 4 = 0 := by omega
          have huy : (qy - 3) / 4 = u.2 := by omega
          have hry : (qy - 3) % 4 ≠ 0 := by omega
          simp only [windowRoad, hdx0, hdy0, hdypos, hux, hrx, huy, hry, and_false,
            false_and, and_true, ↓reduceIte, hG.out_eq_south_iff u]
        · -- South arm `dx = 0, dy ∈ {-3, -2, -1}`
          have hdyneg : dy < 0 := by omega
          have hu2 : 1 ≤ u.2 := by omega
          have hux : (qx - 3) / 4 = u.1 := by omega
          have hrx : (qx - 3) % 4 = 0 := by omega
          have huy : (qy - 3) / 4 = u.2 - 1 := by omega
          have hry : (qy - 3) % 4 ≠ 0 := by omega
          have hu2' : (u.1, u.2 - 1 + 1) = u := Prod.ext rfl (by omega)
          have hN : outG (u.1, u.2 - 1) = some .north ↔ inG u = some .north := by
            rw [hG.out_eq_north_iff, hu2']
          simp only [windowRoad, hdx0, hdy0, hdypos, hdyneg, hux, hrx, huy, hry, and_false,
            false_and, and_true, ↓reduceIte, hu2', hN]
    · by_cases hdy0 : dy = 0
      · by_cases hdxpos : 0 < dx
        · -- East arm `dx ∈ {1, 2, 3}, dy = 0`
          have hux : (qx - 3) / 4 = u.1 := by omega
          have hrx : (qx - 3) % 4 ≠ 0 := by omega
          have huy : (qy - 3) / 4 = u.2 := by omega
          have hry : (qy - 3) % 4 = 0 := by omega
          simp only [windowRoad, hdx0, hdy0, hdxpos, hux, hrx, huy, hry, false_and,
            true_and, ↓reduceIte, hG.out_eq_west_iff u]
        · -- West arm `dx ∈ {-3, -2, -1}, dy = 0`
          have hdxneg : dx < 0 := by omega
          have hu1 : 1 ≤ u.1 := by omega
          have hux : (qx - 3) / 4 = u.1 - 1 := by omega
          have hrx : (qx - 3) % 4 ≠ 0 := by omega
          have huy : (qy - 3) / 4 = u.2 := by omega
          have hry : (qy - 3) % 4 = 0 := by omega
          have hu1' : (u.1 - 1 + 1, u.2) = u := Prod.ext (by omega) rfl
          have hE : outG (u.1 - 1, u.2) = some .east ↔ inG u = some .east := by
            rw [hG.out_eq_east_iff, hu1']
          simp only [windowRoad, hdx0, hdy0, hdxpos, hdxneg, hux, hrx, huy, hry, false_and,
            true_and, ↓reduceIte, hu1', hE]
      · -- Off-axis `dx ≠ 0 ∧ dy ≠ 0`
        have hrx : (qx - 3) % 4 ≠ 0 := by omega
        have hry : (qy - 3) % 4 ≠ 0 := by omega
        simp [windowRoad, hdx0, hdy0, hrx, hry]

/-- On the `5 × 5` window of `u ≠ (0, 0)`, `hasSideNbr` agrees with `windowHasSide`. -/
theorem hasSideNbr_window {K : ℕ} {inG outG : ℕ × ℕ → Option Dir} (hG : IsGridGraph K inG outG)
    {u : ℕ × ℕ} (hu0 : u ≠ (0, 0)) (pred : Option Dir × Option Dir → ℤ → ℤ → Bool)
    {a b : ℤ} (ha : -2 ≤ a ∧ a ≤ 2) (hb : -2 ≤ b ∧ b ≤ 2) :
    hasSideNbr (road inG outG) pred ((4 * u.1 + 3 + a).toNat, (4 * u.2 + 3 + b).toNat) =
      windowHasSide (inG u) (outG u) pred a b := by
  have hstep : ∀ ox oy : ℤ, (-1 ≤ ox ∧ ox ≤ 1) → (-1 ≤ oy ∧ oy ≤ 1) →
      checkNbr (road inG outG) pred ((4 * u.1 + 3 + a).toNat, (4 * u.2 + 3 + b).toNat) ox oy =
        match windowRoad (inG u) (outG u) (a + ox) (b + oy) with
        | none => false
        | some info => pred info (-ox) (-oy) := by
    intro ox oy hox hoy
    have hp1 : 1 ≤ (4 * u.1 + 3 + a).toNat := by omega
    have hp2 : 1 ≤ (4 * u.2 + 3 + b).toNat := by omega
    dsimp only [checkNbr]
    simp only [show ¬ ((ox < 0 ∧ (4 * u.1 + 3 + a).toNat = 0) ∨
      (oy < 0 ∧ (4 * u.2 + 3 + b).toNat = 0)) by omega, ↓reduceIte]
    have hq1 : (if ox < 0 then (4 * u.1 + 3 + a).toNat - 1
        else if ox > 0 then (4 * u.1 + 3 + a).toNat + 1
        else (4 * u.1 + 3 + a).toNat) = (4 * u.1 + 3 + (a + ox)).toNat := by
      split_ifs <;> omega
    have hq2 : (if oy < 0 then (4 * u.2 + 3 + b).toNat - 1
        else if oy > 0 then (4 * u.2 + 3 + b).toNat + 1
        else (4 * u.2 + 3 + b).toNat) = (4 * u.2 + 3 + (b + oy)).toNat := by
      split_ifs <;> omega
    rw [hq1, hq2, road_window hG hu0 (by omega) (by omega)]
  simp only [hasSideNbr, windowHasSide,
    hstep (-1) (-1) (by omega) (by omega), hstep (-1) 0 (by omega) (by omega),
    hstep (-1) 1 (by omega) (by omega), hstep 0 (-1) (by omega) (by omega),
    hstep 0 1 (by omega) (by omega), hstep 1 (-1) (by omega) (by omega),
    hstep 1 0 (by omega) (by omega), hstep 1 1 (by omega) (by omega)]

/-- On the `5 × 5` window of `u ≠ (0, 0)`, `label` agrees with `windowLabel`. -/
theorem label_window {K : ℕ} {inG outG : ℕ × ℕ → Option Dir} (hG : IsGridGraph K inG outG)
    {u : ℕ × ℕ} (hu0 : u ≠ (0, 0)) {a b : ℤ}
    (ha : -2 ≤ a ∧ a ≤ 2) (hb : -2 ≤ b ∧ b ≤ 2) :
    label inG outG ((4 * u.1 + 3 + a).toNat, (4 * u.2 + 3 + b).toNat) =
      windowLabel (inG u) (outG u) a b := by
  unfold label windowLabel
  rw [road_window hG hu0 (by omega) (by omega),
    hasSideNbr_window hG hu0 isLeftOffset ha hb,
    hasSideNbr_window hG hu0 isRightOffset ha hb]
  have hp1 : (4 * u.1 + 3 + a).toNat ≠ 0 := by omega
  have hp2 : (4 * u.2 + 3 + b).toNat ≠ 0 := by omega
  simp [hp1, hp2]

/-- Finite check over all `21` admissible window types: left and right lanes never overlap
inside any window. -/
theorem window_disjoint :
    ∀ (din dout : Option Dir),
      (∀ d, dout = some d → din ≠ some d.opp) →
      ∀ a b : Fin 5,
        (windowRoad din dout ((a.val : ℤ) - 2) ((b.val : ℤ) - 2)).isSome = false →
        ¬ (windowHasSide din dout isLeftOffset ((a.val : ℤ) - 2) ((b.val : ℤ) - 2) = true ∧
           windowHasSide din dout isRightOffset ((a.val : ℤ) - 2) ((b.val : ℤ) - 2) = true) := by
  decide

/-- Finite check over all `21` admissible window types: an adjacent pair with opposite labels
occurs only in a leaf window (`din.isSome ≠ dout.isSome`), and one of its two points is the
window centre `(0, 0)`. -/
theorem window_opposite_center :
    ∀ (din dout : Option Dir),
      (∀ d, dout = some d → din ≠ some d.opp) →
      ∀ a₁ b₁ a₂ b₂ : Fin 5,
        a₁.val ≤ a₂.val + 1 → a₂.val ≤ a₁.val + 1 →
        b₁.val ≤ b₂.val + 1 → b₂.val ≤ b₁.val + 1 →
        isOpposite
          (windowLabel din dout ((a₁.val : ℤ) - 2) ((b₁.val : ℤ) - 2))
          (windowLabel din dout ((a₂.val : ℤ) - 2) ((b₂.val : ℤ) - 2)) = true →
        din.isSome ≠ dout.isSome ∧
          ((a₁.val = 2 ∧ b₁.val = 2) ∨ (a₂.val = 2 ∧ b₂.val = 2)) := by
  decide

/-! ### Corner region `{0, …, 5}²` -/

/-- The fixed road on `{0, …, 6}²`: the feeder plus the horizontal segment from `(3, 3)`
eastwards to `(6, 3)`. -/
def cornerRoad (q : ℕ × ℕ) : Option (Option Dir × Option Dir) :=
  if q.1 < 3 ∨ q.2 < 3 then feederRoad q
  else if q.2 = 3 then some (some .east, some .east)
  else none

/-- The fixed label on the corner region `{0, …, 5}²`. -/
def cornerLabel (p : ℕ × ℕ) : Bool × Bool :=
  if (cornerRoad p).isSome then (true, true)
  else if hasSideNbr cornerRoad isLeftOffset p then (true, false)
  else if hasSideNbr cornerRoad isRightOffset p then (false, true)
  else if p.1 = 0 then (true, false)
  else if p.2 = 0 then (false, true)
  else (false, false)

/-- On `{0, …, 6}²`, `road` does not depend on the instance and equals `cornerRoad`. -/
theorem road_corner {K : ℕ} {inG outG : ℕ × ℕ → Option Dir} (hG : IsGridGraph K inG outG)
    {q : ℕ × ℕ} (hq1 : q.1 ≤ 6) (hq2 : q.2 ≤ 6) :
    road inG outG q = cornerRoad q := by
  dsimp only [road, cornerRoad]
  by_cases hlt : q.1 < 3 ∨ q.2 < 3
  · simp [hlt]
  · push Not at hlt
    have hux : (q.1 - 3) / 4 = 0 := by omega
    have huy : (q.2 - 3) / 4 = 0 := by omega
    have hrx : (q.1 - 3) % 4 = 0 ↔ q.1 = 3 := by omega
    have hry : (q.2 - 3) % 4 = 0 ↔ q.2 = 3 := by omega
    have hnoS : outG (0, 1) ≠ some .south := fun h => by
      have := hG.out_in (0, 1) .south h
      simp [Dir.move, hG.origin.1] at this
    simp only [show ¬ (q.1 < 3 ∨ q.2 < 3) by omega, ↓reduceIte, hux, huy, hrx, hry,
      hG.origin.2, hnoS, true_and]
    split_ifs <;> first | rfl | omega | contradiction

/-- On `{0, …, 5}²`, `hasSideNbr` agrees with `cornerRoad`. -/
theorem hasSideNbr_corner {K : ℕ} {inG outG : ℕ × ℕ → Option Dir} (hG : IsGridGraph K inG outG)
    (pred : Option Dir × Option Dir → ℤ → ℤ → Bool) {p : ℕ × ℕ}
    (hp1 : p.1 ≤ 5) (hp2 : p.2 ≤ 5) :
    hasSideNbr (road inG outG) pred p = hasSideNbr cornerRoad pred p :=
  hasSideNbr_congr fun _ h1 _ h2 _ => road_corner hG (by omega) (by omega)

/-- On `{0, …, 5}²`, `label` agrees with `cornerLabel`. -/
theorem label_corner {K : ℕ} {inG outG : ℕ × ℕ → Option Dir} (hG : IsGridGraph K inG outG)
    {p : ℕ × ℕ} (hp1 : p.1 ≤ 5) (hp2 : p.2 ≤ 5) :
    label inG outG p = cornerLabel p := by
  unfold label cornerLabel
  rw [road_corner hG (by omega) (by omega),
    hasSideNbr_corner hG isLeftOffset hp1 hp2,
    hasSideNbr_corner hG isRightOffset hp1 hp2]

/-- Finite check on the corner region `{0, …, 5}²`: left and right lanes never overlap. -/
theorem corner_disjoint :
    ∀ x y : Fin 6, (cornerRoad (x.val, y.val)).isSome = false →
      ¬ (hasSideNbr cornerRoad isLeftOffset (x.val, y.val) = true ∧
         hasSideNbr cornerRoad isRightOffset (x.val, y.val) = true) := by
  decide

/-- Finite check on the corner region `{0, …, 5}²`: no adjacent pair has opposite labels. -/
theorem corner_no_opposite :
    ∀ x₁ y₁ x₂ y₂ : Fin 6,
      x₁.val ≤ x₂.val + 1 → x₂.val ≤ x₁.val + 1 →
      y₁.val ≤ y₂.val + 1 → y₂.val ≤ y₁.val + 1 →
      isOpposite (cornerLabel (x₁.val, y₁.val)) (cornerLabel (x₂.val, y₂.val)) = false := by
  decide

/-! ### Margins -/

/-- In the left margin `p₁ ≤ 1, p₂ ≥ 5`, there are no road or lane points, so the second
sign is `false`. -/
theorem label_leftMargin {inG outG : ℕ × ℕ → Option Dir} {p : ℕ × ℕ}
    (hp1 : p.1 ≤ 1) (hp2 : 5 ≤ p.2) :
    (label inG outG p).2 = false := by
  have hnone : ∀ q : ℕ × ℕ, q.1 ≤ p.1 + 1 → p.1 ≤ q.1 + 1 → q.2 ≤ p.2 + 1 → p.2 ≤ q.2 + 1 →
      road inG outG q = none := by
    intro q h1 _ _ h2
    have hq : road inG outG q = feederRoad q := by simp [road, show q.1 < 3 by omega]
    rw [hq]
    exact feederRoad_eq_none (by omega)
  have hr := hnone p (by omega) (by omega) (by omega) (by omega)
  unfold label
  rw [hr, hasSideNbr_eq_false_of_road_none hnone, hasSideNbr_eq_false_of_road_none hnone]
  have hne : p.2 ≠ 0 := by omega
  simp [hne]
  split_ifs <;> rfl

/-- In the bottom margin `p₁ ≥ 5, p₂ ≤ 1`, there are no road or lane points, so the first
sign is `false`. -/
theorem label_bottomMargin {inG outG : ℕ × ℕ → Option Dir} {p : ℕ × ℕ}
    (hp1 : 5 ≤ p.1) (hp2 : p.2 ≤ 1) :
    (label inG outG p).1 = false := by
  have hnone : ∀ q : ℕ × ℕ, q.1 ≤ p.1 + 1 → p.1 ≤ q.1 + 1 → q.2 ≤ p.2 + 1 → p.2 ≤ q.2 + 1 →
      road inG outG q = none := by
    intro q _ h1 h2 _
    have hq : road inG outG q = feederRoad q := by simp [road, show q.2 < 3 by omega]
    rw [hq]
    exact feederRoad_eq_none (by omega)
  have hr := hnone p (by omega) (by omega) (by omega) (by omega)
  unfold label
  rw [hr, hasSideNbr_eq_false_of_road_none hnone, hasSideNbr_eq_false_of_road_none hnone]
  have hne : p.1 ≠ 0 := by omega
  simp [hne]
  split_ifs <;> rfl

/-! ### Cover lemma and main theorem -/

/-- Any two close integers in `{1, …, 4K + 1}` lie together in `[4i + 1, 4i + 5]` for some
`i < K`. -/
private theorem exists_block_of_close {K a b : ℕ} (hK : 1 ≤ K)
    (ha1 : 1 ≤ a) (ha2 : a ≤ 4 * K + 1) (hb1 : 1 ≤ b) (hb2 : b ≤ 4 * K + 1)
    (hab : a ≤ b + 1) (hba : b ≤ a + 1) :
    ∃ i < K, 4 * i + 1 ≤ a ∧ a ≤ 4 * i + 5 ∧ 4 * i + 1 ≤ b ∧ b ≤ 4 * i + 5 := by
  set m := min a b
  by_cases hm : 4 * K - 2 ≤ m
  · exact ⟨K - 1, by omega, by omega, by omega, by omega, by omega⟩
  · exact ⟨(m - 1) / 4, by omega, by omega, by omega, by omega, by omega⟩

/-- The left and right lanes are disjoint at every point of `{0, …, 4K + 1}²`. -/
theorem not_inLeft_and_inRight {K : ℕ} {inG outG : ℕ × ℕ → Option Dir}
    (hG : IsGridGraph K inG outG) {p : ℕ × ℕ} (hp1 : p.1 ≤ 4 * K + 1) (hp2 : p.2 ≤ 4 * K + 1) :
    ¬ (inLeft inG outG p = true ∧ inRight inG outG p = true) := by
  have hK : 2 ≤ K := hG.two_le
  rintro ⟨hL, hR⟩
  simp only [inLeft, inRight, Bool.and_eq_true, Bool.not_eq_true'] at hL hR
  by_cases hpos : 1 ≤ p.1 ∧ 1 ≤ p.2
  · obtain ⟨i, hi, ha1, ha2, _, _⟩ :=
      exists_block_of_close (by omega) hpos.1 hp1 hpos.1 hp1 (by omega) (by omega)
    obtain ⟨j, hj, hb1, hb2, _, _⟩ :=
      exists_block_of_close (by omega) hpos.2 hp2 hpos.2 hp2 (by omega) (by omega)
    by_cases hij : (i, j) = (0, 0)
    · have hi0 : i = 0 := congrArg Prod.fst hij
      have hj0 : j = 0 := congrArg Prod.snd hij
      subst hi0; subst hj0
      have hr : (cornerRoad p).isSome = false := by
        rw [← road_corner hG (by omega) (by omega)]; exact hL.1
      have hL' : hasSideNbr cornerRoad isLeftOffset p = true := by
        rw [← hasSideNbr_corner hG isLeftOffset (by omega) (by omega)]; exact hL.2
      have hR' : hasSideNbr cornerRoad isRightOffset p = true := by
        rw [← hasSideNbr_corner hG isRightOffset (by omega) (by omega)]; exact hR.2
      exact corner_disjoint ⟨p.1, by omega⟩ ⟨p.2, by omega⟩ hr ⟨hL', hR'⟩
    · set a : Fin 5 := ⟨p.1 - (4 * i + 1), by omega⟩
      set b : Fin 5 := ⟨p.2 - (4 * j + 1), by omega⟩
      have hav : a.val = p.1 - (4 * i + 1) := rfl
      have hbv : b.val = p.2 - (4 * j + 1) := rfl
      have hp_eq : p = ((4 * i + 3 + ((a.val : ℤ) - 2)).toNat,
          (4 * j + 3 + ((b.val : ℤ) - 2)).toNat) := Prod.ext (by omega) (by omega)
      have hr : (windowRoad (inG (i, j)) (outG (i, j)) ((a.val : ℤ) - 2)
          ((b.val : ℤ) - 2)).isSome = false := by
        rw [← road_window hG hij (by omega) (by omega), ← hp_eq]; exact hL.1
      have hL' : windowHasSide (inG (i, j)) (outG (i, j)) isLeftOffset
          ((a.val : ℤ) - 2) ((b.val : ℤ) - 2) = true := by
        rw [← hasSideNbr_window hG hij isLeftOffset (by omega) (by omega), ← hp_eq]; exact hL.2
      have hR' : windowHasSide (inG (i, j)) (outG (i, j)) isRightOffset
          ((a.val : ℤ) - 2) ((b.val : ℤ) - 2) = true := by
        rw [← hasSideNbr_window hG hij isRightOffset (by omega) (by omega), ← hp_eq]; exact hR.2
      exact window_disjoint (inG (i, j)) (outG (i, j)) (hG.no_anti (i, j)) a b hr ⟨hL', hR'⟩
  · -- `p.1 = 0` or `p.2 = 0`: either in `Q` or in a margin
    by_cases hq : p.1 ≤ 5 ∧ p.2 ≤ 5
    · have hr : (cornerRoad p).isSome = false := by
        rw [← road_corner hG (by omega) (by omega)]; exact hL.1
      have hL' : hasSideNbr cornerRoad isLeftOffset p = true := by
        rw [← hasSideNbr_corner hG isLeftOffset hq.1 hq.2]; exact hL.2
      have hR' : hasSideNbr cornerRoad isRightOffset p = true := by
        rw [← hasSideNbr_corner hG isRightOffset hq.1 hq.2]; exact hR.2
      exact corner_disjoint ⟨p.1, by omega⟩ ⟨p.2, by omega⟩ hr ⟨hL', hR'⟩
    · have hnone : ∀ q : ℕ × ℕ, q.1 ≤ p.1 + 1 → p.1 ≤ q.1 + 1 → q.2 ≤ p.2 + 1 → p.2 ≤ q.2 + 1 →
          road inG outG q = none := by
        intro q h1 h2 h3 h4
        have : q.1 < 3 ∨ q.2 < 3 := by omega
        have hrf : road inG outG q = feederRoad q := by simp [road, this]
        rw [hrf]
        exact feederRoad_eq_none (by omega)
      rw [hasSideNbr_eq_false_of_road_none hnone] at hL
      exact Bool.false_ne_true hL.2

/-- **Main combinatorial theorem.** If `p₁, p₂ ∈ {0, …, 4K + 1}²` are within `ℓ∞`-distance `1`
and carry opposite labels under the three-lane painting of a grid graph `G`, then one of `p₁`
and `p₂` is `φ(u) = (4u₁ + 3, 4u₂ + 3)` for a vertex `u ∈ {0, …, K - 1}²`, `u ≠ (0, 0)`,
that has exactly one of its incoming and outgoing edges (a leaf). -/
theorem exists_leaf_of_opposite {K : ℕ} {inG outG : ℕ × ℕ → Option Dir}
    (hG : IsGridGraph K inG outG) {p₁ p₂ : ℕ × ℕ}
    (hp₁x : p₁.1 ≤ 4 * K + 1) (hp₁y : p₁.2 ≤ 4 * K + 1)
    (hp₂x : p₂.1 ≤ 4 * K + 1) (hp₂y : p₂.2 ≤ 4 * K + 1)
    (hx1 : p₁.1 ≤ p₂.1 + 1) (hx2 : p₂.1 ≤ p₁.1 + 1)
    (hy1 : p₁.2 ≤ p₂.2 + 1) (hy2 : p₂.2 ≤ p₁.2 + 1)
    (hopp : isOpposite (label inG outG p₁) (label inG outG p₂) = true) :
    ∃ u : ℕ × ℕ, u.1 < K ∧ u.2 < K ∧ u ≠ (0, 0) ∧
      (inG u).isSome ≠ (outG u).isSome ∧
      (p₁ = (4 * u.1 + 3, 4 * u.2 + 3) ∨ p₂ = (4 * u.1 + 3, 4 * u.2 + 3)) := by
  have hK : 2 ≤ K := hG.two_le
  -- Helper: no opposite pair can lie inside `{0, …, 5}²`.
  have no_corner : p₁.1 ≤ 5 → p₁.2 ≤ 5 → p₂.1 ≤ 5 → p₂.2 ≤ 5 → False := by
    intro h1 h2 h3 h4
    rw [label_corner hG h1 h2, label_corner hG h3 h4] at hopp
    have hno := corner_no_opposite ⟨p₁.1, by omega⟩ ⟨p₁.2, by omega⟩
      ⟨p₂.1, by omega⟩ ⟨p₂.2, by omega⟩ hx1 hx2 hy1 hy2
    simp [hno] at hopp
  by_cases hpos : 1 ≤ p₁.1 ∧ 1 ≤ p₂.1 ∧ 1 ≤ p₁.2 ∧ 1 ≤ p₂.2
  · obtain ⟨i, hi, ha₁1, ha₁2, ha₂1, ha₂2⟩ :=
      exists_block_of_close (by omega) hpos.1 hp₁x hpos.2.1 hp₂x hx1 hx2
    obtain ⟨j, hj, hb₁1, hb₁2, hb₂1, hb₂2⟩ :=
      exists_block_of_close (by omega) hpos.2.2.1 hp₁y hpos.2.2.2 hp₂y hy1 hy2
    by_cases hij : (i, j) = (0, 0)
    · have hi0 : i = 0 := congrArg Prod.fst hij
      have hj0 : j = 0 := congrArg Prod.snd hij
      subst hi0; subst hj0
      exact (no_corner (by omega) (by omega) (by omega) (by omega)).elim
    · set a₁ : Fin 5 := ⟨p₁.1 - (4 * i + 1), by omega⟩
      set b₁ : Fin 5 := ⟨p₁.2 - (4 * j + 1), by omega⟩
      set a₂ : Fin 5 := ⟨p₂.1 - (4 * i + 1), by omega⟩
      set b₂ : Fin 5 := ⟨p₂.2 - (4 * j + 1), by omega⟩
      have ha₁v : a₁.val = p₁.1 - (4 * i + 1) := rfl
      have hb₁v : b₁.val = p₁.2 - (4 * j + 1) := rfl
      have ha₂v : a₂.val = p₂.1 - (4 * i + 1) := rfl
      have hb₂v : b₂.val = p₂.2 - (4 * j + 1) := rfl
      have hp₁_eq : p₁ = ((4 * i + 3 + ((a₁.val : ℤ) - 2)).toNat,
          (4 * j + 3 + ((b₁.val : ℤ) - 2)).toNat) := Prod.ext (by omega) (by omega)
      have hp₂_eq : p₂ = ((4 * i + 3 + ((a₂.val : ℤ) - 2)).toNat,
          (4 * j + 3 + ((b₂.val : ℤ) - 2)).toNat) := Prod.ext (by omega) (by omega)
      have hopp' : isOpposite
          (windowLabel (inG (i, j)) (outG (i, j)) ((a₁.val : ℤ) - 2) ((b₁.val : ℤ) - 2))
          (windowLabel (inG (i, j)) (outG (i, j)) ((a₂.val : ℤ) - 2) ((b₂.val : ℤ) - 2)) =
          true := by
        rw [← label_window hG hij (by omega) (by omega),
          ← label_window hG hij (by omega) (by omega), ← hp₁_eq, ← hp₂_eq]
        exact hopp
      obtain ⟨hleaf, hctr⟩ := window_opposite_center (inG (i, j)) (outG (i, j))
        (hG.no_anti (i, j)) a₁ b₁ a₂ b₂ (by omega) (by omega) (by omega) (by omega) hopp'
      refine ⟨(i, j), hi, hj, hij, hleaf, ?_⟩
      rcases hctr with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact .inl (Prod.ext (by omega) (by omega))
      · exact .inr (Prod.ext (by omega) (by omega))
  · exfalso
    by_cases hx0 : p₁.1 = 0 ∨ p₂.1 = 0
    · by_cases hy5 : p₁.2 ≤ 5 ∧ p₂.2 ≤ 5
      · exact no_corner (by omega) hy5.1 (by omega) hy5.2
      · have h1 := label_leftMargin (inG := inG) (outG := outG) (p := p₁) (by omega) (by omega)
        have h2 := label_leftMargin (inG := inG) (outG := outG) (p := p₂) (by omega) (by omega)
        simp [isOpposite, h1, h2] at hopp
    · by_cases hx5 : p₁.1 ≤ 5 ∧ p₂.1 ≤ 5
      · exact no_corner hx5.1 (by omega) hx5.2 (by omega)
      · have h1 := label_bottomMargin (inG := inG) (outG := outG) (p := p₁) (by omega) (by omega)
        have h2 := label_bottomMargin (inG := inG) (outG := outG) (p := p₂) (by omega) (by omega)
        simp [isOpposite, h1, h2] at hopp

end TfnpLean.ThreeLane
