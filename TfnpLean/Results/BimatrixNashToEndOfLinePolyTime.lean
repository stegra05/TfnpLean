/-
Copyright (c) 2026 Steffen Grabert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Grabert
-/
module

public import TfnpLean.PPAD
public import TfnpLean.BimatrixNashEncoded
public import TfnpLean.Results.LemkeHowsonPolytope
public import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
public import CslibFrontier.Computability.Circuit.Rational.Runtime.Determinant
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.PolyTime.Int.Table

/-!
# Result: BimatrixNash reduces to End-of-Line in polynomial time

Compiles the self-contained oriented Lemke-Howson walk (`TfnpLean.Results.LemkeHowsonPolytope`
and `TfnpLean.Results.ShapleyOrientation`) into Boolean circuits via cslib-frontier's
compilation theorem `Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily` and establishes
`BimatrixNash.reducesTo_endOfLine`.

## Main definitions

* `BimatrixNash.decodeVertex`, `BimatrixNash.encodeVertex`: XOR-with-origin bit encoding of
  basis pairs on `2 * (m + n)` bits sending `0^(2*(m+n))` to `(originB₁, originB₂)`.
* `BimatrixNash.rawNorm`, `BimatrixNash.rawSuccBits`, `BimatrixNash.rawPredBits`: polynomial-time
  raw Lemke-Howson transition maps on bit strings.
* `BimatrixNash.rawExtractNash`: polynomial-time raw rational Cramer equilibrium extractor.
* `BimatrixNash.toEndOfLine`: polynomial-time reduction
  `BimatrixNash.encoded ≤ₚ EndOfLine.encoded`.

## Main statements

* `BimatrixNash.rawSuccBits_polyTime`, `BimatrixNash.rawPredBits_polyTime`
* `BimatrixNash.rawExtractNash_polyTime`
* `BimatrixNash.reducesTo_endOfLine`: `ReducesTo BimatrixNash.encoded EndOfLine.encoded`.

## References

* [C. E. Lemke, J. T. Howson, *Equilibrium points of bimatrix games*, J. SIAM 12(2), 1964][LH64]
* [L. S. Shapley, *A note on the Lemke-Howson algorithm*, Math. Prog. Study 1, 1974][Sha74]
* [C. H. Papadimitriou, *On the complexity of the parity argument*, JCSS 48(3), 1994][Pap94]
-/

@[expose] public section

namespace TfnpLean.BimatrixNash

open Cslib
open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Rational
open Cslib.Complexity (CircuitCode)
open Turing.MultiTapeTM ComputableInPolyTime
open TfnpLean.LemkeHowson

/-! ### XOR-with-origin vertex encoding -/

section VertexEncoding

/-- Decode `2 * (m + n)` bits into a pair of label subsets `(B₁, B₂)` via XOR with the
canonical origin `(originB₁, originB₂)` so that `EndOfLine.zeros` decodes to `origin`. -/
def decodeVertex (m n : ℕ) (v : EndOfLine.Vertex (2 * (m + n))) :
    Finset (Fin (m + n)) × Finset (Fin (m + n)) :=
  (Finset.univ.filter fun k : Fin (m + n) => xor (v ⟨k.val, by omega⟩) (decide (k.val < m)),
   Finset.univ.filter fun k : Fin (m + n) =>
     xor (v ⟨(m + n) + k.val, by omega⟩) (decide (m ≤ k.val)))

/-- Encode a label subset pair `(B₁, B₂)` into `2 * (m + n)` bits via XOR with the origin. -/
def encodeVertex (m n : ℕ) (p : Finset (Fin (m + n)) × Finset (Fin (m + n))) :
    EndOfLine.Vertex (2 * (m + n)) :=
  fun j =>
    if hj : j.val < m + n then
      xor (decide (⟨j.val, hj⟩ ∈ p.1)) (decide (j.val < m))
    else
      xor (decide (⟨j.val - (m + n), by omega⟩ ∈ p.2)) (decide (m ≤ j.val - (m + n)))

private theorem xor_xor_cancel (a b : Bool) : xor (xor a b) b = a := by
  cases a <;> cases b <;> rfl

theorem decodeVertex_encodeVertex (m n : ℕ)
    (p : Finset (Fin (m + n)) × Finset (Fin (m + n))) :
    decodeVertex m n (encodeVertex m n p) = p := by
  ext k <;> simp [decodeVertex, encodeVertex, Nat.not_lt.mpr (Nat.le_add_right _ _)]

theorem encodeVertex_decodeVertex (m n : ℕ) (v : EndOfLine.Vertex (2 * (m + n))) :
    encodeVertex m n (decodeVertex m n v) = v := by
  funext j
  by_cases hj : j.val < m + n
  · simp only [decodeVertex, encodeVertex, hj, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ,
      true_and, Bool.decide_coe, xor_xor_cancel]
  · have hsub : (m + n) + (j.val - (m + n)) = j.val := by omega
    simp only [decodeVertex, encodeVertex, hj, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ,
      true_and, Bool.decide_coe, hsub, xor_xor_cancel]

theorem encodeVertex_injective (m n : ℕ) :
    Function.Injective (encodeVertex m n) := by
  intro p₁ p₂ h
  have h' := congrArg (decodeVertex m n) h
  simpa only [decodeVertex_encodeVertex] using h'

theorem decodeVertex_zeros {m n : ℕ} (I : Instance m n) :
    decodeVertex m n (EndOfLine.zeros (n := 2 * (m + n))) = origin (lhSetup I) := by
  ext k <;> simp [decodeVertex, EndOfLine.zeros, origin, originB₁, originB₂]

theorem encodeVertex_origin {m n : ℕ} (I : Instance m n) :
    encodeVertex m n (origin (lhSetup I)) = EndOfLine.zeros (n := 2 * (m + n)) := by
  rw [← decodeVertex_zeros I, encodeVertex_decodeVertex]

/-- Typed Lemke-Howson successor map on `2 * (m + n)`-bit vertices. -/
noncomputable def lhVertexSucc {m n : ℕ} (I : Instance m n)
    (v : EndOfLine.Vertex (2 * (m + n))) : EndOfLine.Vertex (2 * (m + n)) :=
  encodeVertex m n (lhSucc (lhSetup I) (decodeVertex m n v))

/-- Typed Lemke-Howson predecessor map on `2 * (m + n)`-bit vertices. -/
noncomputable def lhVertexPred {m n : ℕ} (I : Instance m n)
    (v : EndOfLine.Vertex (2 * (m + n))) : EndOfLine.Vertex (2 * (m + n)) :=
  encodeVertex m n (lhPred (lhSetup I) (decodeVertex m n v))

theorem lhVertexPred_zeros {m n : ℕ} (I : Instance m n) :
    lhVertexPred I (EndOfLine.zeros (n := 2 * (m + n))) =
      EndOfLine.zeros (n := 2 * (m + n)) := by
  rw [lhVertexPred, decodeVertex_zeros I, lhPred_origin, encodeVertex_origin]

theorem lhVertexSucc_zeros_ne {m n : ℕ} (I : Instance m n) :
    lhVertexSucc I (EndOfLine.zeros (n := 2 * (m + n))) ≠
      EndOfLine.zeros (n := 2 * (m + n)) := by
  rw [lhVertexSucc, decodeVertex_zeros I, ← encodeVertex_origin I]
  intro heq
  exact lhSucc_origin_ne (lhSetup I) (encodeVertex_injective m n heq)

theorem isSolution_of_eol {m n : ℕ} (I : Instance m n) {v : EndOfLine.Vertex (2 * (m + n))}
    (hv : EndOfLine.IsSolution (lhVertexSucc I) (lhVertexPred I) v) :
    let p := decodeVertex m n v
    IsCL (lhSetup I) p ∧ p ≠ origin (lhSetup I) := by
  refine lh_endOfLine_solution (lhSetup I) ?_
  rcases hv with h | ⟨h1, h2⟩
  · left
    intro heq
    apply h
    rw [lhVertexPred, lhVertexSucc, decodeVertex_encodeVertex, heq]
    exact encodeVertex_decodeVertex m n v
  · right
    refine ⟨?_, ?_⟩
    · intro heq
      apply h1
      rw [lhVertexSucc, lhVertexPred, decodeVertex_encodeVertex, heq]
      exact encodeVertex_decodeVertex m n v
    · intro heq
      apply h2
      rw [← encodeVertex_origin I, ← heq, encodeVertex_decodeVertex]

end VertexEncoding

/-! ### Total computable raw Lemke-Howson arithmetic -/

section RawOps

private theorem map_range_eq_ofFn {α : Type*} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn fun i : Fin n => f i.val :=
  List.ext_getElem (by simp) fun i hi _ => by simp

private theorem pairwise_lt_eq_of_mem_iff :
    ∀ {l₁ l₂ : List ℕ}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: t₂, _, _, hm => absurd ((hm b).mpr List.mem_cons_self) (by simp)
  | a :: t₁, [], _, _, hm => absurd ((hm a).mp List.mem_cons_self) (by simp)
  | a :: t₁, b :: t₂, h₁, h₂, hm => by
    rw [List.pairwise_cons] at h₁ h₂
    have ha_mem : a ∈ b :: t₂ := (hm a).mp List.mem_cons_self
    have hb_mem : b ∈ a :: t₁ := (hm b).mpr List.mem_cons_self
    have hab : a = b := by
      rcases List.mem_cons.mp ha_mem with rfl | ha2
      · rfl
      · rcases List.mem_cons.mp hb_mem with rfl | hb1
        · rfl
        · exact absurd (Nat.lt_trans (h₁.1 b hb1) (h₂.1 a ha2)) (Nat.lt_irrefl _)
    subst hab
    have ht : ∀ x, x ∈ t₁ ↔ x ∈ t₂ := fun x => by
      have hx := hm x
      simp only [List.mem_cons] at hx
      constructor
      · intro hxt
        rcases hx.mp (Or.inr hxt) with rfl | hxt2
        · exact absurd (h₁.1 x hxt) (Nat.lt_irrefl _)
        · exact hxt2
      · intro hxt2
        rcases hx.mpr (Or.inr hxt2) with rfl | hxt
        · exact absurd (h₂.1 x hxt2) (Nat.lt_irrefl _)
        · exact hxt
    exact congrArg (a :: ·) (pairwise_lt_eq_of_mem_iff h₁.2 h₂.2 ht)

private theorem sum_map_range {β : Type*} [AddCommMonoid β] (n : ℕ) (f : ℕ → β) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  rw [map_range_eq_ofFn, List.sum_ofFn]

private theorem find?_mem_and_spec {α : Type*} {p : α → Bool} :
    ∀ (l : List α) {a : α}, l.find? p = some a → a ∈ l ∧ p a = true
  | [], _, h => by simp at h
  | x :: xs, a, h => by
    simp only [List.find?_cons] at h
    by_cases hx : p x = true
    · simp only [hx, Option.some.injEq] at h
      subst h
      exact ⟨List.mem_cons_self, hx⟩
    · simp only [hx] at h
      obtain ⟨hm, hp⟩ := find?_mem_and_spec xs h
      exact ⟨List.mem_cons_of_mem _ hm, hp⟩

/-- Number of row actions of a raw bimatrix instance. -/
def rawM (raw : RawBimatrix) : ℕ :=
  raw.1.length

/-- Number of column actions of a raw bimatrix instance. -/
def rawN (raw : RawBimatrix) : ℕ :=
  (raw.1.getD 0 []).length

/-- Total circuit bit width `2 * (m + n)` of a raw bimatrix instance. -/
def rawWidth (raw : RawBimatrix) : ℕ :=
  2 * (rawM raw + rawN raw)

theorem rawWidth_rawInstance (x : Σ m n, Instance m n) :
    rawWidth (rawInstance x) = 2 * (x.1 + x.2.1) := by
  rcases x with ⟨m, n, I⟩
  have hm : 0 < m := I.hm
  simp [rawWidth, rawM, rawN, rawInstance, List.getD_eq_getElem?_getD, hm]

/-- Normalized integer payoff tables `((m, n), (Apos, Bpos))`. -/
abbrev RawNorm := (ℕ × ℕ) × (List (List ℤ) × List (List ℤ))

/-- Bit encoding for normalized payoff tables: dimensions in unary, tables in `encIntTable`. -/
abbrev encRawNorm : RawNorm ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encPair encIntTable encIntTable)

/-- Compute integer-scaled strictly positive payoff matrices `((m, n), (Apos, Bpos))`
from a raw bimatrix instance. -/
def rawNorm (raw : RawBimatrix) : RawNorm :=
  let m := rawM raw
  let n := rawN raw
  let dA := (raw.1.flatten.map Rat.den).prod
  let dB := (raw.2.flatten.map Rat.den).prod
  let intA := tabulateTable m n fun i j =>
    let q := (raw.1.getD i []).getD j 0
    q.num * ((dA / q.den : ℕ) : ℤ)
  let intB := tabulateTable m n fun i j =>
    let q := (raw.2.getD i []).getD j 0
    q.num * ((dB / q.den : ℕ) : ℤ)
  let sA : ℤ := 1 + ((intA.flatten.map fun z => (z.natAbs : ℤ)).sum)
  let sB : ℤ := 1 + ((intB.flatten.map fun z => (z.natAbs : ℤ)).sum)
  let posA := tabulateTable m n fun i j => rowEntry intA i j + sA
  let posB := tabulateTable m n fun i j => rowEntry intB i j + sB
  ((m, n), (posA, posB))

theorem rawNorm_dims {m n : ℕ} (I : Instance m n) :
    (rawNorm (rawInstance ⟨m, n, I⟩)).1 = (m, n) := by
  have hm : 0 < m := I.hm
  simp [rawNorm, rawM, rawN, rawInstance, List.getD_eq_getElem?_getD, hm]

private theorem flatten_tabulateTable_eq {m n : ℕ} (f : Fin m → Fin n → ℤ)
    (g : ℕ → ℕ → ℤ) (h : ∀ (i : Fin m) (j : Fin n), g i.val j.val = f i j) :
    (tabulateTable m n g).flatten =
      (List.ofFn fun i : Fin m => List.ofFn fun j : Fin n => f i j).flatten := by
  congr 1
  simp only [tabulateTable]
  rw [map_range_eq_ofFn]
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [map_range_eq_ofFn]
  exact congrArg List.ofFn (funext fun j => h i j)

theorem rawNorm_entries {m n : ℕ} (I : Instance m n) :
    let norm := rawNorm (rawInstance ⟨m, n, I⟩)
    (∀ (i : Fin m) (j : Fin n), rowEntry norm.2.1 i.val j.val = posA I i j) ∧
    (∀ (i : Fin m) (j : Fin n), rowEntry norm.2.2 i.val j.val = posB I i j) := by
  have hm : 0 < m := I.hm
  have hm_eq : rawM (rawInstance ⟨m, n, I⟩) = m := by simp [rawM, rawInstance]
  have hn_eq : rawN (rawInstance ⟨m, n, I⟩) = n := by
    simp [rawN, rawInstance, List.getD_eq_getElem?_getD, hm]
  have hdA : ((rawInstance ⟨m, n, I⟩).1.flatten.map Rat.den).prod = DA I := by
    simp [rawInstance, DA, List.map_flatten, List.map_ofFn, Function.comp_def]
  have hdB : ((rawInstance ⟨m, n, I⟩).2.flatten.map Rat.den).prod = DB I := by
    simp [rawInstance, DB, List.map_flatten, List.map_ofFn, Function.comp_def]
  have hintA_eq : ∀ (i : Fin m) (j : Fin n),
      let q := ((rawInstance ⟨m, n, I⟩).1.getD i.val []).getD j.val 0
      q.num * ((DA I / q.den : ℕ) : ℤ) = intEntryA I i j := fun i j => by
    have hq : ((rawInstance ⟨m, n, I⟩).1.getD i.val []).getD j.val 0 = I.A i j := by
      simp [rawInstance, List.getD_eq_getElem?_getD, i.isLt, j.isLt]
    rw [hq, intEntryA]
  have hintB_eq : ∀ (i : Fin m) (j : Fin n),
      let q := ((rawInstance ⟨m, n, I⟩).2.getD i.val []).getD j.val 0
      q.num * ((DB I / q.den : ℕ) : ℤ) = intEntryB I i j := fun i j => by
    have hq : ((rawInstance ⟨m, n, I⟩).2.getD i.val []).getD j.val 0 = I.B i j := by
      simp [rawInstance, List.getD_eq_getElem?_getD, i.isLt, j.isLt]
    rw [hq, intEntryB]
  constructor <;> intro i j
  · dsimp only [rawNorm]
    rw [hm_eq, hn_eq, hdA, rowEntry_tabulateTable_of_lt _ i.isLt j.isLt,
      rowEntry_tabulateTable_of_lt _ i.isLt j.isLt, hintA_eq i j]
    have hflat : ((tabulateTable m n fun r c =>
        let q := ((rawInstance ⟨m, n, I⟩).1.getD r []).getD c 0
        q.num * ((DA I / q.den : ℕ) : ℤ)).flatten.map fun z => (z.natAbs : ℤ)) =
        ((List.ofFn fun r : Fin m =>
          List.ofFn fun c : Fin n => ((intEntryA I r c).natAbs : ℤ)).flatten) := by
      rw [flatten_tabulateTable_eq (fun r c => intEntryA I r c) _ hintA_eq]
      simp [List.map_flatten, List.map_ofFn, Function.comp_def]
    rw [hflat]
    rfl
  · dsimp only [rawNorm]
    rw [hm_eq, hn_eq, hdB, rowEntry_tabulateTable_of_lt _ i.isLt j.isLt,
      rowEntry_tabulateTable_of_lt _ i.isLt j.isLt, hintB_eq i j]
    have hflat : ((tabulateTable m n fun r c =>
        let q := ((rawInstance ⟨m, n, I⟩).2.getD r []).getD c 0
        q.num * ((DB I / q.den : ℕ) : ℤ)).flatten.map fun z => (z.natAbs : ℤ)) =
        ((List.ofFn fun r : Fin m =>
          List.ofFn fun c : Fin n => ((intEntryB I r c).natAbs : ℤ)).flatten) := by
      rw [flatten_tabulateTable_eq (fun r c => intEntryB I r c) _ hintB_eq]
      simp [List.map_flatten, List.map_ofFn, Function.comp_def]
    rw [hflat]
    rfl

/-- Boolean membership of a natural number in a list. -/
def rawMem (l : List ℕ) (k : ℕ) : Bool :=
  l.any (· == k)

/-- Decode the row player's sorted basis indices from bit list `bits`. -/
def rawDecodeB1 (m n : ℕ) (bits : List Bool) : List ℕ :=
  (List.range (m + n)).filter fun k => xor (bits.getD k false) (decide (k < m))

/-- Decode the column player's sorted basis indices from bit list `bits`. -/
def rawDecodeB2 (m n : ℕ) (bits : List Bool) : List ℕ :=
  (List.range (m + n)).filter fun k => xor (bits.getD ((m + n) + k) false) (decide (m ≤ k))

/-- Re-encode a pair of basis index lists back into `2 * (m + n)` XOR-with-origin bits. -/
def rawEncodeVertex (m n : ℕ) (b1 b2 : List ℕ) : List Bool :=
  (List.range (2 * (m + n))).map fun j =>
    if j < m + n then xor (rawMem b1 j) (decide (j < m))
    else xor (rawMem b2 (j - (m + n))) (decide (m ≤ j - (m + n)))

private theorem filter_range_eq_ofFn_sortedBasis {N d : ℕ} (S : Finset (Fin N))
    (hS : S.card = d) :
    (List.range N).filter (fun k => if hk : k < N then decide (⟨k, hk⟩ ∈ S) else false) =
      List.ofFn fun r : Fin d => (Polyhedron.sortedBasis S hS r).val := by
  let lhs := (List.range N).filter
    (fun k => if hk : k < N then decide (⟨k, hk⟩ ∈ S) else false)
  let rhs := List.ofFn fun r : Fin d => (Polyhedron.sortedBasis S hS r).val
  have hl_sorted : lhs.Pairwise (· < ·) :=
    (List.pairwise_lt_range).filter _
  have hr_sorted : rhs.Pairwise (· < ·) := by
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
    simp only [rhs, List.length_ofFn] at hi hj
    simp only [rhs, List.getElem_ofFn]
    exact (Polyhedron.sortedBasis S hS).strictMono (Fin.mk_lt_mk.mpr hij)
  have hmem : ∀ x, x ∈ lhs ↔ x ∈ rhs := by
    intro x
    simp only [lhs, rhs, List.mem_filter, List.mem_range, List.mem_ofFn]
    constructor
    · rintro ⟨hx, hdet⟩
      simp only [hx, ↓reduceDIte, decide_eq_true_eq] at hdet
      obtain ⟨r, hr⟩ := (Polyhedron.mem_iff_exists_sortedBasis S hS ⟨x, hx⟩).mp hdet
      exact ⟨r, congrArg Fin.val hr⟩
    · rintro ⟨r, rfl⟩
      refine ⟨(Polyhedron.sortedBasis S hS r).isLt, ?_⟩
      simp only [(Polyhedron.sortedBasis S hS r).isLt, ↓reduceDIte, decide_eq_true_eq]
      exact Polyhedron.sortedBasis_mem S hS r
  exact pairwise_lt_eq_of_mem_iff hl_sorted hr_sorted hmem

theorem rawDecodeB1_eq {m n : ℕ} (v : EndOfLine.Vertex (2 * (m + n))) :
    let B₁ := (decodeVertex m n v).1
    ∀ (d : ℕ) (hB : B₁.card = d),
      rawDecodeB1 m n (List.ofFn v) =
        List.ofFn fun r : Fin d => (Polyhedron.sortedBasis B₁ hB r).val := by
  intro B₁ d hB
  rw [← filter_range_eq_ofFn_sortedBasis B₁ hB]
  refine List.filter_congr fun k hk => ?_
  have hkN : k < m + n := List.mem_range.mp hk
  have hk2 : k < 2 * (m + n) := by omega
  simp only [B₁, decodeVertex, hkN, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and,
    List.getD_eq_getElem?_getD, hk2, List.getElem?_ofFn, Option.getD_some, Bool.decide_coe]

theorem rawDecodeB2_eq {m n : ℕ} (v : EndOfLine.Vertex (2 * (m + n))) :
    let B₂ := (decodeVertex m n v).2
    ∀ (d : ℕ) (hB : B₂.card = d),
      rawDecodeB2 m n (List.ofFn v) =
        List.ofFn fun r : Fin d => (Polyhedron.sortedBasis B₂ hB r).val := by
  intro B₂ d hB
  rw [← filter_range_eq_ofFn_sortedBasis B₂ hB]
  refine List.filter_congr fun k hk => ?_
  have hkN : k < m + n := List.mem_range.mp hk
  have hk2 : (m + n) + k < 2 * (m + n) := by omega
  simp only [B₂, decodeVertex, hkN, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and,
    List.getD_eq_getElem?_getD, hk2, List.getElem?_ofFn, Option.getD_some, Bool.decide_coe]

theorem rawDecodeB1_length {m n : ℕ} (v : EndOfLine.Vertex (2 * (m + n))) :
    (rawDecodeB1 m n (List.ofFn v)).length = (decodeVertex m n v).1.card := by
  rw [rawDecodeB1_eq v _ rfl, List.length_ofFn]

theorem rawDecodeB2_length {m n : ℕ} (v : EndOfLine.Vertex (2 * (m + n))) :
    (rawDecodeB2 m n (List.ofFn v)).length = (decodeVertex m n v).2.card := by
  rw [rawDecodeB2_eq v _ rfl, List.length_ofFn]

theorem rawMem_rawDecodeB1 {m n : ℕ} (v : EndOfLine.Vertex (2 * (m + n)))
    (k : Fin (m + n)) :
    rawMem (rawDecodeB1 m n (List.ofFn v)) k.val = decide (k ∈ (decodeVertex m n v).1) := by
  rw [Bool.eq_iff_iff]
  simp only [rawMem, rawDecodeB1, List.any_eq_true, List.mem_filter, List.mem_range, beq_iff_eq,
    decide_eq_true_eq]
  constructor
  · rintro ⟨a, ⟨_, hxor⟩, rfl⟩
    simp only [decodeVertex, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [List.getD_eq_getElem?_getD, show k.val < 2 * (m + n) by omega] using hxor
  · intro hk
    refine ⟨k.val, ⟨k.isLt, ?_⟩, rfl⟩
    simp only [decodeVertex, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simpa [List.getD_eq_getElem?_getD, show k.val < 2 * (m + n) by omega] using hk

theorem rawMem_rawDecodeB2 {m n : ℕ} (v : EndOfLine.Vertex (2 * (m + n)))
    (k : Fin (m + n)) :
    rawMem (rawDecodeB2 m n (List.ofFn v)) k.val = decide (k ∈ (decodeVertex m n v).2) := by
  rw [Bool.eq_iff_iff]
  simp only [rawMem, rawDecodeB2, List.any_eq_true, List.mem_filter, List.mem_range, beq_iff_eq,
    decide_eq_true_eq]
  constructor
  · rintro ⟨a, ⟨_, hxor⟩, rfl⟩
    simp only [decodeVertex, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [List.getD_eq_getElem?_getD, show (m + n) + k.val < 2 * (m + n) by omega] using hxor
  · intro hk
    refine ⟨k.val, ⟨k.isLt, ?_⟩, rfl⟩
    simp only [decodeVertex, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simpa [List.getD_eq_getElem?_getD, show (m + n) + k.val < 2 * (m + n) by omega] using hk

theorem rawEncodeVertex_eq_ofFn {m n : ℕ}
    (p : Finset (Fin (m + n)) × Finset (Fin (m + n))) (b1 b2 : List ℕ)
    (hb1 : ∀ k : Fin (m + n), rawMem b1 k.val = decide (k ∈ p.1))
    (hb2 : ∀ k : Fin (m + n), rawMem b2 k.val = decide (k ∈ p.2)) :
    rawEncodeVertex m n b1 b2 = List.ofFn (encodeVertex m n p) := by
  apply List.ext_getElem
  · simp [rawEncodeVertex]
  · intro j hj _
    simp only [rawEncodeVertex, List.length_map, List.length_range] at hj
    simp only [rawEncodeVertex, List.getElem_map, List.getElem_range, List.getElem_ofFn,
      encodeVertex]
    by_cases hjm : j < m + n
    · simp [hjm, hb1 ⟨j, hjm⟩]
    · simp [hjm, hb2 ⟨j - (m + n), by omega⟩]

/-- Raw entry `(k, c)` of row player's integer constraint matrix `M₁Int`. -/
def rawM1Entry (m : ℕ) (Bpos : List (List ℤ)) (k c : ℕ) : ℤ :=
  if k < m then (if k = c then -1 else 0)
  else rowEntry Bpos c (k - m)

/-- Raw entry `(k, c)` of column player's integer constraint matrix `M₂Int`. -/
def rawM2Entry (m : ℕ) (Apos : List (List ℤ)) (k c : ℕ) : ℤ :=
  if k < m then rowEntry Apos k c
  else (if k = m + c then -1 else 0)

theorem rawM1Entry_eq {m n : ℕ} (I : Instance m n) (k : Fin (m + n)) (c : Fin m) :
    rawM1Entry m (rawNorm (rawInstance ⟨m, n, I⟩)).2.2 k.val c.val = M₁Int I k c := by
  by_cases hk : k.val < m
  · simp [rawM1Entry, M₁Int, hk]
  · simp only [rawM1Entry, M₁Int, hk, ↓reduceDIte, ↓reduceIte]
    exact (rawNorm_entries I).2 c ⟨k.val - m, by omega⟩

theorem rawM2Entry_eq {m n : ℕ} (I : Instance m n) (k : Fin (m + n)) (c : Fin n) :
    rawM2Entry m (rawNorm (rawInstance ⟨m, n, I⟩)).2.1 k.val c.val = M₂Int I k c := by
  by_cases hk : k.val < m
  · simp only [rawM2Entry, M₂Int, hk, ↓reduceDIte, ↓reduceIte]
    exact (rawNorm_entries I).1 ⟨k.val, hk⟩ c
  · simp [rawM2Entry, M₂Int, hk]

/-- Determinant `d₀₁ = det (M₁Int_B)` on raw basis index list `b1`. -/
def rawBasisDet1 (m : ℕ) (Bpos : List (List ℤ)) (b1 : List ℕ) : ℤ :=
  detRows (tabulateTable m m fun r c => rawM1Entry m Bpos (b1.getD r 0) c)

/-- Determinant `d₀₂ = det (M₂Int_B)` on raw basis index list `b2`. -/
def rawBasisDet2 (n m : ℕ) (Apos : List (List ℤ)) (b2 : List ℕ) : ℤ :=
  detRows (tabulateTable n n fun s c => rawM2Entry m Apos (b2.getD s 0) c)

theorem rawBasisDet1_eq {m n : ℕ} (I : Instance m n) {B₁ : Finset (Fin (m + n))}
    (hB₁ : B₁.card = m) {b1 : List ℕ}
    (hb1 : b1 = List.ofFn fun r : Fin m => (Polyhedron.sortedBasis B₁ hB₁ r).val) :
    rawBasisDet1 m (rawNorm (rawInstance ⟨m, n, I⟩)).2.2 b1 =
      (basisMatrixInt₁ I B₁ hB₁).det := by
  refine detRows_eq_det_of_rowEntry _ (length_tabulateTable _ _ _) fun r c => ?_
  rw [rowEntry_tabulateTable_of_lt _ r.isLt c.isLt, hb1]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, ↓reduceDIte,
    Option.getD_some, Fin.eta]
  exact rawM1Entry_eq I (Polyhedron.sortedBasis B₁ hB₁ r) c

theorem rawBasisDet2_eq {m n : ℕ} (I : Instance m n) {B₂ : Finset (Fin (m + n))}
    (hB₂ : B₂.card = n) {b2 : List ℕ}
    (hb2 : b2 = List.ofFn fun s : Fin n => (Polyhedron.sortedBasis B₂ hB₂ s).val) :
    rawBasisDet2 n m (rawNorm (rawInstance ⟨m, n, I⟩)).2.1 b2 =
      (basisMatrixInt₂ I B₂ hB₂).det := by
  refine detRows_eq_det_of_rowEntry _ (length_tabulateTable _ _ _) fun s c => ?_
  rw [rowEntry_tabulateTable_of_lt _ s.isLt c.isLt, hb2]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, s.isLt, ↓reduceDIte,
    Option.getD_some, Fin.eta]
  exact rawM2Entry_eq I (Polyhedron.sortedBasis B₂ hB₂ s) c

/-- Raw polynomial coefficient tuple for row player's constraint `k`. -/
def rawSlackTuple1 (m n : ℕ) (Bpos : List (List ℤ)) (b1 : List ℕ) (d0 : ℤ) (k : ℕ) :
    List ℤ :=
  let deltas := (List.range m).map fun r =>
    detRows (tabulateTable m m fun i j =>
      if i = r then rawM1Entry m Bpos k j else rawM1Entry m Bpos (b1.getD i 0) j)
  let head := (if m ≤ k then d0 else 0) -
    ((List.range m).map fun r => if m ≤ b1.getD r 0 then deltas.getD r 0 else 0).sum
  let tail := (List.range n).map fun s =>
    (if k = m + s then d0 else 0) -
      ((List.range m).map fun r => if b1.getD r 0 = m + s then deltas.getD r 0 else 0).sum
  head :: tail

/-- Raw polynomial coefficient tuple for column player's constraint `k`. -/
def rawSlackTuple2 (m n : ℕ) (Apos : List (List ℤ)) (b2 : List ℕ) (d0 : ℤ) (k : ℕ) :
    List ℤ :=
  let deltas := (List.range n).map fun s =>
    detRows (tabulateTable n n fun i j =>
      if i = s then rawM2Entry m Apos k j else rawM2Entry m Apos (b2.getD i 0) j)
  let head := (if k < m then d0 else 0) -
    ((List.range n).map fun s => if b2.getD s 0 < m then deltas.getD s 0 else 0).sum
  let tail := (List.range m).map fun r =>
    (if k = r then d0 else 0) -
      ((List.range n).map fun s => if b2.getD s 0 = r then deltas.getD s 0 else 0).sum
  head :: tail

theorem rawSlackTuple1_eq {m n : ℕ} (I : Instance m n) {B₁ : Finset (Fin (m + n))}
    (hB₁ : B₁.card = m) {b1 : List ℕ}
    (hb1 : b1 = List.ofFn fun r : Fin m => (Polyhedron.sortedBasis B₁ hB₁ r).val)
    (k : Fin (m + n)) :
    rawSlackTuple1 m n (rawNorm (rawInstance ⟨m, n, I⟩)).2.2 b1
        (rawBasisDet1 m (rawNorm (rawInstance ⟨m, n, I⟩)).2.2 b1) k.val =
      slackTuple₁ I B₁ hB₁ k := by
  have hd0 := rawBasisDet1_eq I hB₁ hb1
  have hb_get : ∀ r : Fin m, b1.getD r.val 0 = (Polyhedron.sortedBasis B₁ hB₁ r).val :=
    fun r => by simp [hb1, List.getD_eq_getElem?_getD, r.isLt]
  have hdelta : ∀ r : Fin m,
      detRows (tabulateTable m m fun i j =>
        if i = r.val then rawM1Entry m (rawNorm (rawInstance ⟨m, n, I⟩)).2.2 k.val j
        else rawM1Entry m (rawNorm (rawInstance ⟨m, n, I⟩)).2.2 (b1.getD i 0) j) =
      ((basisMatrixInt₁ I B₁ hB₁).updateRow r (M₁Int I k)).det := fun r => by
    refine detRows_eq_det_of_rowEntry _ (length_tabulateTable _ _ _) fun i j => ?_
    rw [rowEntry_tabulateTable_of_lt _ i.isLt j.isLt]
    by_cases hi : i = r
    · subst hi
      simp only [↓reduceIte, Matrix.updateRow_self]
      exact rawM1Entry_eq I k j
    · have hne : i.val ≠ r.val := fun h => hi (Fin.ext h)
      simp only [hne, ↓reduceIte, Matrix.updateRow_ne hi, basisMatrixInt₁, hb_get i]
      exact rawM1Entry_eq I (Polyhedron.sortedBasis B₁ hB₁ i) j
  dsimp only [rawSlackTuple1, slackTuple₁]
  rw [hd0]
  congr 1
  · congr 1
    rw [sum_map_range m fun r =>
      if m ≤ b1.getD r 0 then
        (((List.range m).map fun r' => detRows (tabulateTable m m fun i j =>
          if i = r' then rawM1Entry m (rawNorm (rawInstance ⟨m, n, I⟩)).2.2 k.val j
          else rawM1Entry m (rawNorm (rawInstance ⟨m, n, I⟩)).2.2 (b1.getD i 0) j)).getD r 0)
      else 0]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hb_get r, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range r.isLt]
    simp only [Option.map_some, Option.getD_some]
    rw [hdelta r]
  · rw [map_range_eq_ofFn]
    refine congrArg List.ofFn (funext fun s => ?_)
    congr 1
    rw [sum_map_range m fun r =>
      if b1.getD r 0 = m + s.val then
        (((List.range m).map fun r' => detRows (tabulateTable m m fun i j =>
          if i = r' then rawM1Entry m (rawNorm (rawInstance ⟨m, n, I⟩)).2.2 k.val j
          else rawM1Entry m (rawNorm (rawInstance ⟨m, n, I⟩)).2.2 (b1.getD i 0) j)).getD r 0)
      else 0]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hb_get r, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range r.isLt]
    simp only [Option.map_some, Option.getD_some]
    rw [hdelta r]

theorem rawSlackTuple2_eq {m n : ℕ} (I : Instance m n) {B₂ : Finset (Fin (m + n))}
    (hB₂ : B₂.card = n) {b2 : List ℕ}
    (hb2 : b2 = List.ofFn fun s : Fin n => (Polyhedron.sortedBasis B₂ hB₂ s).val)
    (k : Fin (m + n)) :
    rawSlackTuple2 m n (rawNorm (rawInstance ⟨m, n, I⟩)).2.1 b2
        (rawBasisDet2 n m (rawNorm (rawInstance ⟨m, n, I⟩)).2.1 b2) k.val =
      slackTuple₂ I B₂ hB₂ k := by
  have hd0 := rawBasisDet2_eq I hB₂ hb2
  have hb_get : ∀ s : Fin n, b2.getD s.val 0 = (Polyhedron.sortedBasis B₂ hB₂ s).val :=
    fun s => by simp [hb2, List.getD_eq_getElem?_getD, s.isLt]
  have hdelta : ∀ s : Fin n,
      detRows (tabulateTable n n fun i j =>
        if i = s.val then rawM2Entry m (rawNorm (rawInstance ⟨m, n, I⟩)).2.1 k.val j
        else rawM2Entry m (rawNorm (rawInstance ⟨m, n, I⟩)).2.1 (b2.getD i 0) j) =
      ((basisMatrixInt₂ I B₂ hB₂).updateRow s (M₂Int I k)).det := fun s => by
    refine detRows_eq_det_of_rowEntry _ (length_tabulateTable _ _ _) fun i j => ?_
    rw [rowEntry_tabulateTable_of_lt _ i.isLt j.isLt]
    by_cases hi : i = s
    · subst hi
      simp only [↓reduceIte, Matrix.updateRow_self]
      exact rawM2Entry_eq I k j
    · have hne : i.val ≠ s.val := fun h => hi (Fin.ext h)
      simp only [hne, ↓reduceIte, Matrix.updateRow_ne hi, basisMatrixInt₂, hb_get i]
      exact rawM2Entry_eq I (Polyhedron.sortedBasis B₂ hB₂ i) j
  dsimp only [rawSlackTuple2, slackTuple₂]
  rw [hd0]
  congr 1
  · congr 1
    rw [sum_map_range n fun s =>
      if b2.getD s 0 < m then
        (((List.range n).map fun s' => detRows (tabulateTable n n fun i j =>
          if i = s' then rawM2Entry m (rawNorm (rawInstance ⟨m, n, I⟩)).2.1 k.val j
          else rawM2Entry m (rawNorm (rawInstance ⟨m, n, I⟩)).2.1 (b2.getD i 0) j)).getD s 0)
      else 0]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hb_get s, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range s.isLt]
    simp only [Option.map_some, Option.getD_some]
    rw [hdelta s]
  · rw [map_range_eq_ofFn]
    refine congrArg List.ofFn (funext fun r => ?_)
    congr 1
    rw [sum_map_range n fun s =>
      if b2.getD s 0 = r.val then
        (((List.range n).map fun s' => detRows (tabulateTable n n fun i j =>
          if i = s' then rawM2Entry m (rawNorm (rawInstance ⟨m, n, I⟩)).2.1 k.val j
          else rawM2Entry m (rawNorm (rawInstance ⟨m, n, I⟩)).2.1 (b2.getD i 0) j)).getD s 0)
      else 0]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hb_get s, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range s.isLt]
    simp only [Option.map_some, Option.getD_some]
    rw [hdelta s]

/-- Check whether raw index list `b1` forms a valid basis for the perturbed polytope `P₁`. -/
def rawIsValidBasis1 (norm : RawNorm) (b1 : List ℕ) : Bool :=
  let m := norm.1.1
  let n := norm.1.2
  let Bpos := norm.2.2
  if b1.length == m then
    let d0 := rawBasisDet1 m Bpos b1
    !decide (d0 = 0) &&
      (List.range (m + n)).all fun k =>
        lexNonneg ((rawSlackTuple1 m n Bpos b1 d0 k).map (Int.sign d0 * ·))
  else false

/-- Check whether raw index list `b2` forms a valid basis for the perturbed polytope `P₂`. -/
def rawIsValidBasis2 (norm : RawNorm) (b2 : List ℕ) : Bool :=
  let m := norm.1.1
  let n := norm.1.2
  let Apos := norm.2.1
  if b2.length == n then
    let d0 := rawBasisDet2 n m Apos b2
    !decide (d0 = 0) &&
      (List.range (m + n)).all fun k =>
        lexNonneg ((rawSlackTuple2 m n Apos b2 d0 k).map (Int.sign d0 * ·))
  else false

private theorem signInt_eq_intSign (z : ℤ) : signInt z = Int.sign z := by
  rcases lt_trichotomy z 0 with h | rfl | h
  · have hn : ¬ 0 < z := by omega
    simp [signInt, hn, h, Int.sign_eq_neg_one_of_neg h]
  · simp [signInt]
  · simp [signInt, h, Int.sign_eq_one_of_pos h]

open Classical in
theorem rawIsValidBasis1_eq {m n : ℕ} (I : Instance m n) {B₁ : Finset (Fin (m + n))}
    {b1 : List ℕ}
    (hb1 : ∀ (hB : B₁.card = m),
      b1 = List.ofFn fun r : Fin m => (Polyhedron.sortedBasis B₁ hB r).val)
    (hlen : b1.length = B₁.card) :
    rawIsValidBasis1 (rawNorm (rawInstance ⟨m, n, I⟩)) b1 =
      decide ((P₁ I).IsValidBasis B₁) := by
  have hm : (rawNorm (rawInstance ⟨m, n, I⟩)).1.1 = m := congrArg Prod.fst (rawNorm_dims I)
  have hn : (rawNorm (rawInstance ⟨m, n, I⟩)).1.2 = n := congrArg Prod.snd (rawNorm_dims I)
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  dsimp only [rawIsValidBasis1]
  rw [hm, hn, hlen, isValidBasis₁_iff_lex]
  simp only [signInt_eq_intSign]
  by_cases hcard : B₁.card = m
  · have hb1' := hb1 hcard
    have hd0 := rawBasisDet1_eq I hcard hb1'
    have hst : ∀ k : Fin (m + n),
        rawSlackTuple1 m n (rawNorm (rawInstance ⟨m, n, I⟩)).2.2 b1
          (rawBasisDet1 m (rawNorm (rawInstance ⟨m, n, I⟩)).2.2 b1) k.val =
          slackTuple₁ I B₁ hcard k := fun k => rawSlackTuple1_eq I hcard hb1' k
    have hbeq : (B₁.card == m) = true := beq_iff_eq.mpr hcard
    rw [hbeq]
    simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.all_eq_true, List.mem_range]
    constructor
    · rintro ⟨hd_ne, hall⟩
      refine ⟨hcard, hd0 ▸ hd_ne, fun k => ?_⟩
      have hk := hall k.val k.isLt
      rw [hst k, hd0] at hk
      exact hk
    · rintro ⟨_, hd_ne, hall⟩
      refine ⟨hd0 ▸ hd_ne, fun k hk => ?_⟩
      have hk' := hall ⟨k, hk⟩
      rw [← hst ⟨k, hk⟩, ← hd0] at hk'
      exact hk'
  · simp [hcard]

open Classical in
theorem rawIsValidBasis2_eq {m n : ℕ} (I : Instance m n) {B₂ : Finset (Fin (m + n))}
    {b2 : List ℕ}
    (hb2 : ∀ (hB : B₂.card = n),
      b2 = List.ofFn fun s : Fin n => (Polyhedron.sortedBasis B₂ hB s).val)
    (hlen : b2.length = B₂.card) :
    rawIsValidBasis2 (rawNorm (rawInstance ⟨m, n, I⟩)) b2 =
      decide ((P₂ I).IsValidBasis B₂) := by
  have hm : (rawNorm (rawInstance ⟨m, n, I⟩)).1.1 = m := congrArg Prod.fst (rawNorm_dims I)
  have hn : (rawNorm (rawInstance ⟨m, n, I⟩)).1.2 = n := congrArg Prod.snd (rawNorm_dims I)
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  dsimp only [rawIsValidBasis2]
  rw [hm, hn, hlen, isValidBasis₂_iff_lex]
  simp only [signInt_eq_intSign]
  by_cases hcard : B₂.card = n
  · have hb2' := hb2 hcard
    have hd0 := rawBasisDet2_eq I hcard hb2'
    have hst : ∀ k : Fin (m + n),
        rawSlackTuple2 m n (rawNorm (rawInstance ⟨m, n, I⟩)).2.1 b2
          (rawBasisDet2 n m (rawNorm (rawInstance ⟨m, n, I⟩)).2.1 b2) k.val =
          slackTuple₂ I B₂ hcard k := fun k => rawSlackTuple2_eq I hcard hb2' k
    have hbeq : (B₂.card == n) = true := beq_iff_eq.mpr hcard
    rw [hbeq]
    simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.all_eq_true, List.mem_range]
    constructor
    · rintro ⟨hd_ne, hall⟩
      refine ⟨hcard, hd0 ▸ hd_ne, fun k => ?_⟩
      have hk := hall k.val k.isLt
      rw [hst k, hd0] at hk
      exact hk
    · rintro ⟨_, hd_ne, hall⟩
      refine ⟨hd0 ▸ hd_ne, fun k hk => ?_⟩
      have hk' := hall ⟨k, hk⟩
      rw [← hst ⟨k, hk⟩, ← hd0] at hk'
      exact hk'
  · simp [hcard]

/-- Sorted basis list obtained by replacing `dropIdx` with `enterIdx` in `b`. -/
def rawSwapBasis (N : ℕ) (b : List ℕ) (dropIdx enterIdx : ℕ) : List ℕ :=
  (List.range N).filter fun x => (x != dropIdx && rawMem b x) || x == enterIdx

private theorem rawSwapBasis_eq {N d : ℕ} (S : Finset (Fin N)) (_hS : S.card = d)
    {b : List ℕ} (hb : ∀ k : Fin N, rawMem b k.val = decide (k ∈ S))
    {ℓ k : Fin N} (_hℓ : ℓ ∈ S) (_hk : k ∉ S)
    (hcard : ((S.erase ℓ) ∪ {k}).card = d) :
    rawSwapBasis N b ℓ.val k.val =
      List.ofFn fun r : Fin d => (Polyhedron.sortedBasis ((S.erase ℓ) ∪ {k}) hcard r).val := by
  rw [← filter_range_eq_ofFn_sortedBasis ((S.erase ℓ) ∪ {k}) hcard]
  refine List.filter_congr fun x hx => ?_
  have hxN : x < N := List.mem_range.mp hx
  rw [Bool.eq_iff_iff]
  simp only [hxN, ↓reduceDIte, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne,
    beq_iff_eq, hb ⟨x, hxN⟩, decide_eq_true_eq, Finset.mem_union, Finset.mem_erase,
    Finset.mem_singleton]
  constructor
  · rintro (⟨hne, hxS⟩ | rfl)
    · left; exact ⟨fun h => hne (congrArg Fin.val h), hxS⟩
    · right; rfl
  · rintro (⟨hne, hxS⟩ | h)
    · left; exact ⟨fun h => hne (Fin.ext h), hxS⟩
    · right; exact congrArg Fin.val h

/-- Raw pivot on row player's polytope by scanning `0 .. m + n - 1` for the unique valid
entering basis label. -/
def rawPivot1 (norm : RawNorm) (b1 : List ℕ) (dropIdx : ℕ) : List ℕ :=
  let N := norm.1.1 + norm.1.2
  Option.elim
    ((List.range N).find? fun k =>
      !rawMem b1 k && rawIsValidBasis1 norm (rawSwapBasis N b1 dropIdx k))
    b1 (fun k => rawSwapBasis N b1 dropIdx k)

/-- Raw pivot on column player's polytope by scanning `0 .. m + n - 1` for the unique valid
entering basis label. -/
def rawPivot2 (norm : RawNorm) (b2 : List ℕ) (dropIdx : ℕ) : List ℕ :=
  let N := norm.1.1 + norm.1.2
  Option.elim
    ((List.range N).find? fun k =>
      !rawMem b2 k && rawIsValidBasis2 norm (rawSwapBasis N b2 dropIdx k))
    b2 (fun k => rawSwapBasis N b2 dropIdx k)

open Classical in
theorem rawPivot1_eq {m n : ℕ} (I : Instance m n) {B₁ : Finset (Fin (m + n))}
    (hV₁ : (P₁ I).IsValidBasis B₁) {ℓ : Fin (m + n)} (hℓ : ℓ ∈ B₁)
    {b1 : List ℕ} (hb_mem : ∀ k : Fin (m + n), rawMem b1 k.val = decide (k ∈ B₁)) :
    let ℓ' := pivotLabel (lhSetup I).nd₁ (lhSetup I).bnd₁ hV₁ hℓ
    let B₁' := (B₁.erase ℓ) ∪ {ℓ'}
    (∀ k : Fin (m + n),
      rawMem (rawPivot1 (rawNorm (rawInstance ⟨m, n, I⟩)) b1 ℓ.val) k.val =
        decide (k ∈ B₁')) ∧
      rawPivot1 (rawNorm (rawInstance ⟨m, n, I⟩)) b1 ℓ.val =
        List.ofFn fun r : Fin m =>
          (Polyhedron.sortedBasis B₁'
            (pivotLabel_valid (lhSetup I).nd₁ (lhSetup I).bnd₁ hV₁ hℓ).choose r).val := by
  intro ℓ' B₁'
  have hm : (rawNorm (rawInstance ⟨m, n, I⟩)).1.1 = m := congrArg Prod.fst (rawNorm_dims I)
  have hn : (rawNorm (rawInstance ⟨m, n, I⟩)).1.2 = n := congrArg Prod.snd (rawNorm_dims I)
  have hcard : B₁.card = m := hV₁.choose
  have hV₁' : (P₁ I).IsValidBasis B₁' :=
    pivotLabel_valid (lhSetup I).nd₁ (lhSetup I).bnd₁ hV₁ hℓ
  have hℓ'_not : ℓ' ∉ B₁ :=
    pivotLabel_notMem (lhSetup I).nd₁ (lhSetup I).bnd₁ hV₁ hℓ
  have hcard' : B₁'.card = m := hV₁'.choose
  have hex : ∃ k ∈ List.range (m + n),
      (!rawMem b1 k && rawIsValidBasis1 (rawNorm (rawInstance ⟨m, n, I⟩))
        (rawSwapBasis (m + n) b1 ℓ.val k)) = true := by
    refine ⟨ℓ'.val, List.mem_range.mpr ℓ'.isLt, ?_⟩
    have hswap := rawSwapBasis_eq B₁ hcard hb_mem hℓ hℓ'_not hcard'
    have hval := rawIsValidBasis1_eq I (B₁ := B₁') (fun _ => hswap)
      (by rw [hswap, List.length_ofFn, hcard'])
    have hnot : rawMem b1 ℓ'.val = false := by simp [hb_mem ℓ', hℓ'_not]
    simp [hnot, hval, hV₁']
  obtain ⟨k₀, hfind⟩ : ∃ k₀, ((List.range (m + n)).find? fun k =>
      !rawMem b1 k && rawIsValidBasis1 (rawNorm (rawInstance ⟨m, n, I⟩))
        (rawSwapBasis (m + n) b1 ℓ.val k)) = some k₀ := by
    rcases hex with ⟨x, hx, hp⟩
    cases hf : (List.range (m + n)).find? _ with
    | none => exact absurd (List.find?_eq_none.mp hf x hx) (by simp [hp])
    | some k₀ => exact ⟨k₀, rfl⟩
  obtain ⟨hk₀_mem, hmem_find⟩ := find?_mem_and_spec _ hfind
  have hk₀_lt : k₀ < m + n := List.mem_range.mp hk₀_mem
  let kfin : Fin (m + n) := ⟨k₀, hk₀_lt⟩
  obtain ⟨hb1, hb2⟩ := (Bool.and_eq_true _ _).mp hmem_find
  have hk_not : kfin ∉ B₁ := by
    cases hbm : rawMem b1 k₀ <;> simp [hbm] at hb1
    rw [hb_mem kfin] at hbm
    simpa using hbm
  have hcard_k : ((B₁.erase ℓ) ∪ {kfin}).card = m := by
    have hpos : 0 < B₁.card := Finset.card_pos.mpr ⟨ℓ, hℓ⟩
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr
      (fun h => hk_not (Finset.mem_erase.mp h).2)),
      Finset.card_erase_of_mem hℓ, Finset.card_singleton]
    omega
  have hswap_k := rawSwapBasis_eq B₁ hcard hb_mem hℓ hk_not hcard_k
  have hval_k := rawIsValidBasis1_eq I (B₁ := (B₁.erase ℓ) ∪ {kfin}) (fun _ => hswap_k)
    (by rw [hswap_k, List.length_ofFn, hcard_k])
  have hVk : (P₁ I).IsValidBasis ((B₁.erase ℓ) ∪ {kfin}) := by
    rw [hval_k, decide_eq_true_eq] at hb2
    exact hb2
  have hk_eq : kfin = ℓ' :=
    pivotLabel_unique (lhSetup I).nd₁ (lhSetup I).bnd₁ hV₁ hℓ hk_not hVk
  have hpiv : rawPivot1 (rawNorm (rawInstance ⟨m, n, I⟩)) b1 ℓ.val =
      List.ofFn fun r : Fin m => (Polyhedron.sortedBasis B₁' hcard' r).val := by
    dsimp only [rawPivot1]
    rw [hm, hn, hfind]
    have hk_val : k₀ = ℓ'.val := congrArg Fin.val hk_eq
    rw [hk_val]
    exact rawSwapBasis_eq B₁ hcard hb_mem hℓ hℓ'_not hcard'
  refine ⟨fun k => ?_, hpiv⟩
  rw [hpiv, Bool.eq_iff_iff]
  simp only [rawMem, List.any_eq_true, List.mem_ofFn, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨r, hr⟩, rfl⟩
    rw [← Fin.ext hr]
    exact Polyhedron.sortedBasis_mem B₁' hcard' r
  · intro hk
    obtain ⟨r, hr⟩ := (Polyhedron.mem_iff_exists_sortedBasis B₁' hcard' k).mp hk
    exact ⟨k.val, ⟨r, congrArg Fin.val hr⟩, rfl⟩

open Classical in
theorem rawPivot2_eq {m n : ℕ} (I : Instance m n) {B₂ : Finset (Fin (m + n))}
    (hV₂ : (P₂ I).IsValidBasis B₂) {ℓ : Fin (m + n)} (hℓ : ℓ ∈ B₂)
    {b2 : List ℕ} (hb_mem : ∀ k : Fin (m + n), rawMem b2 k.val = decide (k ∈ B₂)) :
    let ℓ' := pivotLabel (lhSetup I).nd₂ (lhSetup I).bnd₂ hV₂ hℓ
    let B₂' := (B₂.erase ℓ) ∪ {ℓ'}
    (∀ k : Fin (m + n),
      rawMem (rawPivot2 (rawNorm (rawInstance ⟨m, n, I⟩)) b2 ℓ.val) k.val =
        decide (k ∈ B₂')) ∧
      rawPivot2 (rawNorm (rawInstance ⟨m, n, I⟩)) b2 ℓ.val =
        List.ofFn fun s : Fin n =>
          (Polyhedron.sortedBasis B₂'
            (pivotLabel_valid (lhSetup I).nd₂ (lhSetup I).bnd₂ hV₂ hℓ).choose s).val := by
  intro ℓ' B₂'
  have hm : (rawNorm (rawInstance ⟨m, n, I⟩)).1.1 = m := congrArg Prod.fst (rawNorm_dims I)
  have hn : (rawNorm (rawInstance ⟨m, n, I⟩)).1.2 = n := congrArg Prod.snd (rawNorm_dims I)
  have hcard : B₂.card = n := hV₂.choose
  have hV₂' : (P₂ I).IsValidBasis B₂' :=
    pivotLabel_valid (lhSetup I).nd₂ (lhSetup I).bnd₂ hV₂ hℓ
  have hℓ'_not : ℓ' ∉ B₂ :=
    pivotLabel_notMem (lhSetup I).nd₂ (lhSetup I).bnd₂ hV₂ hℓ
  have hcard' : B₂'.card = n := hV₂'.choose
  have hex : ∃ k ∈ List.range (m + n),
      (!rawMem b2 k && rawIsValidBasis2 (rawNorm (rawInstance ⟨m, n, I⟩))
        (rawSwapBasis (m + n) b2 ℓ.val k)) = true := by
    refine ⟨ℓ'.val, List.mem_range.mpr ℓ'.isLt, ?_⟩
    have hswap := rawSwapBasis_eq B₂ hcard hb_mem hℓ hℓ'_not hcard'
    have hval := rawIsValidBasis2_eq I (B₂ := B₂') (fun _ => hswap)
      (by rw [hswap, List.length_ofFn, hcard'])
    have hnot : rawMem b2 ℓ'.val = false := by simp [hb_mem ℓ', hℓ'_not]
    simp [hnot, hval, hV₂']
  obtain ⟨k₀, hfind⟩ : ∃ k₀, ((List.range (m + n)).find? fun k =>
      !rawMem b2 k && rawIsValidBasis2 (rawNorm (rawInstance ⟨m, n, I⟩))
        (rawSwapBasis (m + n) b2 ℓ.val k)) = some k₀ := by
    rcases hex with ⟨x, hx, hp⟩
    cases hf : (List.range (m + n)).find? _ with
    | none => exact absurd (List.find?_eq_none.mp hf x hx) (by simp [hp])
    | some k₀ => exact ⟨k₀, rfl⟩
  obtain ⟨hk₀_mem, hmem_find⟩ := find?_mem_and_spec _ hfind
  have hk₀_lt : k₀ < m + n := List.mem_range.mp hk₀_mem
  let kfin : Fin (m + n) := ⟨k₀, hk₀_lt⟩
  obtain ⟨hb1, hb2⟩ := (Bool.and_eq_true _ _).mp hmem_find
  have hk_not : kfin ∉ B₂ := by
    cases hbm : rawMem b2 k₀ <;> simp [hbm] at hb1
    rw [hb_mem kfin] at hbm
    simpa using hbm
  have hcard_k : ((B₂.erase ℓ) ∪ {kfin}).card = n := by
    have hpos : 0 < B₂.card := Finset.card_pos.mpr ⟨ℓ, hℓ⟩
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr
      (fun h => hk_not (Finset.mem_erase.mp h).2)),
      Finset.card_erase_of_mem hℓ, Finset.card_singleton]
    omega
  have hswap_k := rawSwapBasis_eq B₂ hcard hb_mem hℓ hk_not hcard_k
  have hval_k := rawIsValidBasis2_eq I (B₂ := (B₂.erase ℓ) ∪ {kfin}) (fun _ => hswap_k)
    (by rw [hswap_k, List.length_ofFn, hcard_k])
  have hVk : (P₂ I).IsValidBasis ((B₂.erase ℓ) ∪ {kfin}) := by
    rw [hval_k, decide_eq_true_eq] at hb2
    exact hb2
  have hk_eq : kfin = ℓ' :=
    pivotLabel_unique (lhSetup I).nd₂ (lhSetup I).bnd₂ hV₂ hℓ hk_not hVk
  have hpiv : rawPivot2 (rawNorm (rawInstance ⟨m, n, I⟩)) b2 ℓ.val =
      List.ofFn fun s : Fin n => (Polyhedron.sortedBasis B₂' hcard' s).val := by
    dsimp only [rawPivot2]
    rw [hm, hn, hfind]
    have hk_val : k₀ = ℓ'.val := congrArg Fin.val hk_eq
    rw [hk_val]
    exact rawSwapBasis_eq B₂ hcard hb_mem hℓ hℓ'_not hcard'
  refine ⟨fun k => ?_, hpiv⟩
  rw [hpiv, Bool.eq_iff_iff]
  simp only [rawMem, List.any_eq_true, List.mem_ofFn, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨s, hs⟩, rfl⟩
    rw [← Fin.ext hs]
    exact Polyhedron.sortedBasis_mem B₂' hcard' s
  · intro hk
    obtain ⟨s, hs⟩ := (Polyhedron.mem_iff_exists_sortedBasis B₂' hcard' k).mp hk
    exact ⟨k.val, ⟨s, congrArg Fin.val hs⟩, rfl⟩

/-- Raw CL predicate on decoded basis lists. -/
def rawIsCL (norm : RawNorm) (b1 b2 : List ℕ) : Bool :=
  rawIsValidBasis1 norm b1 && rawIsValidBasis2 norm b2 &&
    (List.range (norm.1.1 + norm.1.2)).all fun k => rawMem b1 k || rawMem b2 k

/-- Raw ACL predicate on decoded basis lists. -/
def rawIsACL (norm : RawNorm) (b1 b2 : List ℕ) : Bool :=
  rawIsValidBasis1 norm b1 && rawIsValidBasis2 norm b2 &&
    !rawMem b1 0 && !rawMem b2 0 &&
    (List.range (norm.1.1 + norm.1.2)).all fun k => k == 0 || rawMem b1 k || rawMem b2 k

/-- Find the unique duplicate label `ℓ ∈ B₁ ∩ B₂` on an ACL node. -/
def rawAclDup (norm : RawNorm) (b1 b2 : List ℕ) : ℕ :=
  Option.elim
    ((List.range (norm.1.1 + norm.1.2)).find? fun k => rawMem b1 k && rawMem b2 k)
    0 (fun k => k)

/-- Raw label permutation function matching `halfEdgeFun` on `0 .. m + n - 1`. -/
def rawHalfEdgeFun (norm : RawNorm) (b1 b2 : List ℕ) (isACL : Bool) (dup : ℕ) (side : Bool)
    (q : ℕ) : ℕ :=
  let m := norm.1.1
  if q < m then
    let ℓ := b1.getD q 0
    if isACL && !side && ℓ == dup then 0 else ℓ
  else
    let ℓ := b2.getD (q - m) 0
    if isACL && side && ℓ == dup then 0 else ℓ

/-- Sign of the permutation `rawHalfEdgeFun` computed via determinant of its `(m+n)×(m+n)`
permutation matrix (`detRows`). -/
def rawPermSign (norm : RawNorm) (b1 b2 : List ℕ) (isACL : Bool) (dup : ℕ) (side : Bool) :
    ℤ :=
  let N := norm.1.1 + norm.1.2
  detRows (tabulateTable N N fun i j =>
    if rawHalfEdgeFun norm b1 b2 isACL dup side i == j then 1 else 0)

/-- Shapley orientation sign of the half-edge `(b1, b2, side)` in `{-1, +1}`. -/
def rawHalfEdgeSign (norm : RawNorm) (b1 b2 : List ℕ) (isACL : Bool) (dup : ℕ)
    (side : Bool) : ℤ :=
  let N := norm.1.1 + norm.1.2
  let par : ℤ := if N % 2 == 0 then 1 else -1
  par * rawPermSign norm b1 b2 isACL dup side *
    Int.sign (rawBasisDet1 norm.1.1 norm.2.2 b1) *
    Int.sign (rawBasisDet2 norm.1.2 norm.1.1 norm.2.1 b2)

private theorem det_permMatrix {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    (Matrix.of fun i j : Fin N => if σ i = j then (1 : ℤ) else 0).det =
      (Equiv.Perm.sign σ : ℤ) := by
  rw [Matrix.det_apply]
  simp only [Matrix.of_apply]
  have hsingle : (∑ τ : Equiv.Perm (Fin N), Equiv.Perm.sign τ •
      ∏ i : Fin N, (if σ (τ i) = i then (1 : ℤ) else 0)) =
      Equiv.Perm.sign (σ⁻¹) •
        ∏ i : Fin N, (if σ (σ⁻¹ i) = i then (1 : ℤ) else 0) := by
    refine Finset.sum_eq_single σ⁻¹ ?_ (fun h => absurd (Finset.mem_univ _) h)
    intro τ _ hτ
    have hex : ∃ i : Fin N, σ (τ i) ≠ i := by
      by_contra h
      push Not at h
      apply hτ
      apply Equiv.ext
      intro i
      exact σ.injective (by simpa using h i)
    obtain ⟨i₀, hi₀⟩ := hex
    have hzero : (∏ i : Fin N, (if σ (τ i) = i then (1 : ℤ) else 0)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    simp [hzero]
  rw [hsingle, Equiv.Perm.sign_inv]
  simp [Units.smul_def, Equiv.apply_symm_apply]

open Classical in
theorem rawIsCL_eq {m n : ℕ} (I : Instance m n) (v : EndOfLine.Vertex (2 * (m + n))) :
    let norm := rawNorm (rawInstance ⟨m, n, I⟩)
    let p := decodeVertex m n v
    rawIsCL norm (rawDecodeB1 m n (List.ofFn v)) (rawDecodeB2 m n (List.ofFn v)) =
      decide (IsCL (lhSetup I) p) := by
  intro norm p
  have hm : norm.1.1 = m := congrArg Prod.fst (rawNorm_dims I)
  have hn : norm.1.2 = n := congrArg Prod.snd (rawNorm_dims I)
  have hV1 : rawIsValidBasis1 norm (rawDecodeB1 m n (List.ofFn v)) =
      decide ((P₁ I).IsValidBasis p.1) :=
    rawIsValidBasis1_eq I (fun hB => rawDecodeB1_eq v m hB) (rawDecodeB1_length v)
  have hV2 : rawIsValidBasis2 norm (rawDecodeB2 m n (List.ofFn v)) =
      decide ((P₂ I).IsValidBasis p.2) :=
    rawIsValidBasis2_eq I (fun hB => rawDecodeB2_eq v n hB) (rawDecodeB2_length v)
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  dsimp only [rawIsCL]
  rw [hm, hn, hV1, hV2]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, hall⟩
    refine ⟨h1, h2, Finset.eq_univ_iff_forall.mpr fun k => ?_⟩
    rcases hall k.val k.isLt with hk | hk
    · exact Finset.mem_union_left _ (by simpa [rawMem_rawDecodeB1 v k] using hk)
    · exact Finset.mem_union_right _ (by simpa [rawMem_rawDecodeB2 v k] using hk)
  · rintro ⟨h1, h2, hcov⟩
    refine ⟨⟨h1, h2⟩, fun k hk => ?_⟩
    have hmem : (⟨k, hk⟩ : Fin (m + n)) ∈ p.1 ∪ p.2 := by rw [hcov]; exact Finset.mem_univ _
    rcases Finset.mem_union.mp hmem with h | h
    · left; simpa [rawMem_rawDecodeB1 v ⟨k, hk⟩] using h
    · right; simpa [rawMem_rawDecodeB2 v ⟨k, hk⟩] using h

open Classical in
theorem rawIsACL_eq {m n : ℕ} (I : Instance m n) (v : EndOfLine.Vertex (2 * (m + n))) :
    let norm := rawNorm (rawInstance ⟨m, n, I⟩)
    let p := decodeVertex m n v
    rawIsACL norm (rawDecodeB1 m n (List.ofFn v)) (rawDecodeB2 m n (List.ofFn v)) =
      decide (IsACL (lhSetup I) p) := by
  intro norm p
  have hm : norm.1.1 = m := congrArg Prod.fst (rawNorm_dims I)
  have hn : norm.1.2 = n := congrArg Prod.snd (rawNorm_dims I)
  have hV1 : rawIsValidBasis1 norm (rawDecodeB1 m n (List.ofFn v)) =
      decide ((P₁ I).IsValidBasis p.1) :=
    rawIsValidBasis1_eq I (fun hB => rawDecodeB1_eq v m hB) (rawDecodeB1_length v)
  have hV2 : rawIsValidBasis2 norm (rawDecodeB2 m n (List.ofFn v)) =
      decide ((P₂ I).IsValidBasis p.2) :=
    rawIsValidBasis2_eq I (fun hB => rawDecodeB2_eq v n hB) (rawDecodeB2_length v)
  have hk0₁ := rawMem_rawDecodeB1 v (k₀ (lhSetup I))
  have hk0₂ := rawMem_rawDecodeB2 v (k₀ (lhSetup I))
  have hk0_val : (k₀ (lhSetup I)).val = 0 := rfl
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  dsimp only [rawIsACL]
  rw [hm, hn, hV1, hV2, ← hk0_val, hk0₁, hk0₂]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, hk1⟩, hk2⟩, hall⟩
    refine ⟨h1, h2, hk1, hk2, ?_⟩
    ext k
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
    constructor
    · rintro (hk | hk) <;> intro heq <;> subst heq <;> contradiction
    · intro hne
      rcases hall k.val k.isLt with (h0 | hk) | hk
      · exact absurd (Fin.ext h0) hne
      · left; simpa [rawMem_rawDecodeB1 v k] using hk
      · right; simpa [rawMem_rawDecodeB2 v k] using hk
  · rintro ⟨h1, h2, hk1, hk2, hcov⟩
    refine ⟨⟨⟨⟨h1, h2⟩, hk1⟩, hk2⟩, fun k hk => ?_⟩
    by_cases h0 : k = 0
    · exact Or.inl (Or.inl h0)
    · have hne : (⟨k, hk⟩ : Fin (m + n)) ≠ k₀ (lhSetup I) :=
        fun he => h0 (congrArg Fin.val he)
      have hmem : (⟨k, hk⟩ : Fin (m + n)) ∈ p.1 ∪ p.2 := by
        rw [hcov]; exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
      rcases Finset.mem_union.mp hmem with h | h
      · exact Or.inl (Or.inr (by simpa [rawMem_rawDecodeB1 v ⟨k, hk⟩] using h))
      · exact Or.inr (by simpa [rawMem_rawDecodeB2 v ⟨k, hk⟩] using h)

theorem rawAclDup_eq {m n : ℕ} (I : Instance m n) {v : EndOfLine.Vertex (2 * (m + n))}
    (hACL : IsACL (lhSetup I) (decodeVertex m n v)) :
    let norm := rawNorm (rawInstance ⟨m, n, I⟩)
    rawAclDup norm (rawDecodeB1 m n (List.ofFn v)) (rawDecodeB2 m n (List.ofFn v)) =
      (aclDup (lhSetup I) hACL).val := by
  intro norm
  set p := decodeVertex m n v
  set d := aclDup (lhSetup I) hACL
  have hm : norm.1.1 = m := congrArg Prod.fst (rawNorm_dims I)
  have hn : norm.1.2 = n := congrArg Prod.snd (rawNorm_dims I)
  have hd1 : d ∈ p.1 := aclDup_mem_left (lhSetup I) hACL
  have hd2 : d ∈ p.2 := aclDup_mem_right (lhSetup I) hACL
  have hex : ∃ k ∈ List.range (m + n),
      (rawMem (rawDecodeB1 m n (List.ofFn v)) k &&
        rawMem (rawDecodeB2 m n (List.ofFn v)) k) = true := by
    refine ⟨d.val, List.mem_range.mpr d.isLt, ?_⟩
    rw [rawMem_rawDecodeB1 v d, rawMem_rawDecodeB2 v d]
    exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hd1, decide_eq_true hd2⟩
  obtain ⟨k₀', hfind⟩ : ∃ k₀', ((List.range (m + n)).find? fun k =>
      rawMem (rawDecodeB1 m n (List.ofFn v)) k &&
        rawMem (rawDecodeB2 m n (List.ofFn v)) k) = some k₀' := by
    rcases hex with ⟨x, hx, hp⟩
    cases hf : (List.range (m + n)).find? _ with
    | none => exact absurd (List.find?_eq_none.mp hf x hx) (by simp [hp])
    | some k₀' => exact ⟨k₀', rfl⟩
  obtain ⟨hk₀'_mem, hmem⟩ := find?_mem_and_spec _ hfind
  have hlt : k₀' < m + n := List.mem_range.mp hk₀'_mem
  let kf : Fin (m + n) := ⟨k₀', hlt⟩
  obtain ⟨hb1, hb2⟩ := (Bool.and_eq_true _ _).mp hmem
  have hk1 : kf ∈ p.1 := by
    rw [rawMem_rawDecodeB1 v kf, decide_eq_true_eq] at hb1
    exact hb1
  have hk2 : kf ∈ p.2 := by
    rw [rawMem_rawDecodeB2 v kf, decide_eq_true_eq] at hb2
    exact hb2
  have hkeq : kf = d := eq_aclDup_of_mem_inter (lhSetup I) hACL hk1 hk2
  dsimp only [rawAclDup]
  rw [hm, hn, hfind]
  exact congrArg Fin.val hkeq

private theorem neg_one_pow_eq_ite (N : ℕ) :
    ((-1 : ℤ) ^ N) = if N % 2 == 0 then (1 : ℤ) else -1 := by
  by_cases he : Even N
  · obtain ⟨k, rfl⟩ := he
    rw [← two_mul, pow_mul]
    simp [show (2 * k) % 2 = 0 by omega]
  · have ho := Nat.not_even_iff_odd.mp he
    obtain ⟨k, rfl⟩ := ho
    rw [pow_succ, pow_mul]
    simp

private theorem signOf_cast_int (z : ℤ) : signOf (z : ℚ) = Int.sign z := by
  rcases lt_trichotomy z 0 with h | rfl | h
  · have hq : (z : ℚ) < 0 := Int.cast_lt_zero.mpr h
    have hn : ¬ (0 : ℚ) < (z : ℚ) := not_lt.mpr hq.le
    simp [signOf, hn, hq, Int.sign_eq_neg_one_of_neg h]
  · simp [signOf]
  · have hq : (0 : ℚ) < (z : ℚ) := Int.cast_pos.mpr h
    simp [signOf, hq, Int.sign_eq_one_of_pos h]

open Classical in
theorem rawHalfEdgeSign_eq {m n : ℕ} (I : Instance m n) {v : EndOfLine.Vertex (2 * (m + n))}
    (hv : IsNode (lhSetup I) (decodeVertex m n v)) (isACL : Bool) (dup : ℕ) (side : Bool)
    (hACL_eq : isACL = decide (IsACL (lhSetup I) (decodeVertex m n v)))
    (hdup_eq : ∀ h : IsACL (lhSetup I) (decodeVertex m n v),
      dup = (aclDup (lhSetup I) h).val) :
    let norm := rawNorm (rawInstance ⟨m, n, I⟩)
    rawHalfEdgeSign norm (rawDecodeB1 m n (List.ofFn v)) (rawDecodeB2 m n (List.ofFn v))
      isACL dup side =
      halfEdgeSign (lhSetup I) (decodeVertex m n v) side := by
  intro norm
  classical
  set p := decodeVertex m n v
  set b1 := rawDecodeB1 m n (List.ofFn v)
  set b2 := rawDecodeB2 m n (List.ofFn v)
  have hm : norm.1.1 = m := congrArg Prod.fst (rawNorm_dims I)
  have hn : norm.1.2 = n := congrArg Prod.snd (rawNorm_dims I)
  have hc1 := isNode_card₁ (lhSetup I) hv
  have hc2 := isNode_card₂ (lhSetup I) hv
  have hb1 : b1 = List.ofFn fun r : Fin m => (Polyhedron.sortedBasis p.1 hc1 r).val :=
    rawDecodeB1_eq v m hc1
  have hb2 : b2 = List.ofFn fun s : Fin n => (Polyhedron.sortedBasis p.2 hc2 s).val :=
    rawDecodeB2_eq v n hc2
  have hfun : ∀ q : Fin (m + n),
      rawHalfEdgeFun norm b1 b2 isACL dup side q.val =
        (halfEdgePerm (lhSetup I) p side q).val := fun q => by
    have hperm_val : halfEdgePerm (lhSetup I) p side q = halfEdgeFun (lhSetup I) p side q := rfl
    rw [hperm_val]
    dsimp only [rawHalfEdgeFun, halfEdgeFun]
    simp only [hm, hv, ↓reduceDIte]
    rcases hsymm : finSumFinEquiv.symm q with r | s
    · have hq : q = finSumFinEquiv (Sum.inl r) :=
        finSumFinEquiv.symm.injective (by simp [hsymm])
      have hqv : q.val = r.val := by simp [hq]
      simp only [hqv, r.isLt, ↓reduceIte]
      have hget : b1.getD r.val 0 = (Polyhedron.sortedBasis p.1 hc1 r).val := by
        simp [hb1, List.getD_eq_getElem?_getD, r.isLt]
      rw [hget]
      by_cases hA : IsACL (lhSetup I) p
      · have his : isACL = true := by simp [hACL_eq, hA]
        have hd : dup = (aclDup (lhSetup I) hA).val := hdup_eq hA
        simp only [his, hA, ↓reduceDIte, hd]
        by_cases hside : side = false
        · by_cases heq : Polyhedron.sortedBasis p.1 hc1 r = aclDup (lhSetup I) hA
          · simp [hside, heq, k₀]
          · have hne : (Polyhedron.sortedBasis p.1 hc1 r).val ≠ (aclDup (lhSetup I) hA).val :=
              fun h => heq (Fin.ext h)
            simp [hside, heq, hne]
        · have hs_t : side = true := Bool.eq_true_of_not_eq_false hside
          simp [hs_t]
      · have his : isACL = false := by simp [hACL_eq, hA]
        simp [his, hA]
    · have hq : q = finSumFinEquiv (Sum.inr s) :=
        finSumFinEquiv.symm.injective (by simp [hsymm])
      have hqv : q.val = m + s.val := by simp [hq]
      have hnot : ¬ m + s.val < m := by omega
      simp only [hqv, hnot, ↓reduceIte, Nat.add_sub_cancel_left]
      have hget : b2.getD s.val 0 = (Polyhedron.sortedBasis p.2 hc2 s).val := by
        simp [hb2, List.getD_eq_getElem?_getD, s.isLt]
      rw [hget]
      by_cases hA : IsACL (lhSetup I) p
      · have his : isACL = true := by simp [hACL_eq, hA]
        have hd : dup = (aclDup (lhSetup I) hA).val := hdup_eq hA
        simp only [his, hA, ↓reduceDIte, hd]
        by_cases hside : side = true
        · by_cases heq : Polyhedron.sortedBasis p.2 hc2 s = aclDup (lhSetup I) hA
          · simp [hside, heq, k₀]
          · have hne : (Polyhedron.sortedBasis p.2 hc2 s).val ≠ (aclDup (lhSetup I) hA).val :=
              fun h => heq (Fin.ext h)
            simp [hside, heq, hne]
        · have hs_f : side = false := Bool.eq_false_of_not_eq_true hside
          simp [hs_f]
      · have his : isACL = false := by simp [hACL_eq, hA]
        simp [his, hA]
  have hperm_sign : rawPermSign norm b1 b2 isACL dup side =
      (Equiv.Perm.sign (halfEdgePerm (lhSetup I) p side) : ℤ) := by
    rw [rawPermSign, hm, hn]
    rw [← det_permMatrix (halfEdgePerm (lhSetup I) p side)]
    refine detRows_eq_det_of_rowEntry _ (length_tabulateTable _ _ _) fun i j => ?_
    rw [rowEntry_tabulateTable_of_lt _ i.isLt j.isLt]
    simp only [hfun i, Matrix.of_apply, Fin.val_eq_val, beq_iff_eq]
  have hd1 : rawBasisDet1 m norm.2.2 b1 = (basisMatrixInt₁ I p.1 hc1).det :=
    rawBasisDet1_eq I hc1 hb1
  have hd2 : rawBasisDet2 n m norm.2.1 b2 = (basisMatrixInt₂ I p.2 hc2).det :=
    rawBasisDet2_eq I hc2 hb2
  have hsgn1 : signOf ((lhSetup I).P₁.basisMatrix p.1 hc1).det =
      Int.sign (basisMatrixInt₁ I p.1 hc1).det := by
    change signOf ((P₁ I).basisMatrix p.1 hc1).det = _
    rw [basisMatrix_eq_cast₁, ← Int.cast_det]
    exact signOf_cast_int _
  have hsgn2 : signOf ((lhSetup I).P₂.basisMatrix p.2 hc2).det =
      Int.sign (basisMatrixInt₂ I p.2 hc2).det := by
    change signOf ((P₂ I).basisMatrix p.2 hc2).det = _
    rw [basisMatrix_eq_cast₂, ← Int.cast_det]
    exact signOf_cast_int _
  dsimp only [rawHalfEdgeSign, halfEdgeSign]
  simp only [hm, hn, hv, ↓reduceDIte]
  rw [hperm_sign, hd1, hd2, ← hsgn1, ← hsgn2, neg_one_pow_eq_ite]

/-- Parameterized raw Lemke-Howson transition map on `(raw, bits)`: `targetSign = 1` gives
`lhSucc`, `targetSign = -1` gives `lhPred`. -/
def rawStepBits (targetSign : ℤ) (q : RawBimatrix × List Bool) : List Bool :=
  let norm := rawNorm q.1
  let m := norm.1.1
  let n := norm.1.2
  let b1 := rawDecodeB1 m n q.2
  let b2 := rawDecodeB2 m n q.2
  if rawIsCL norm b1 b2 then
    let side := rawMem b2 0
    if rawHalfEdgeSign norm b1 b2 false 0 side == targetSign then
      if side then rawEncodeVertex m n b1 (rawPivot2 norm b2 0)
      else rawEncodeVertex m n (rawPivot1 norm b1 0) b2
    else rawEncodeVertex m n b1 b2
  else if rawIsACL norm b1 b2 then
    let dup := rawAclDup norm b1 b2
    if rawHalfEdgeSign norm b1 b2 true dup false == targetSign then
      rawEncodeVertex m n (rawPivot1 norm b1 dup) b2
    else
      rawEncodeVertex m n b1 (rawPivot2 norm b2 dup)
  else
    rawEncodeVertex m n b1 b2

/-- Polynomial-time raw successor bit map. -/
def rawSuccBits (q : RawBimatrix × List Bool) : List Bool :=
  rawStepBits 1 q

/-- Polynomial-time raw predecessor bit map. -/
def rawPredBits (q : RawBimatrix × List Bool) : List Bool :=
  rawStepBits (-1) q

open Classical in
theorem rawStepBits_eq_succ {m n : ℕ} (I : Instance m n)
    (v : EndOfLine.Vertex (2 * (m + n))) :
    rawSuccBits (rawInstance ⟨m, n, I⟩, List.ofFn v) =
      List.ofFn (lhVertexSucc I v) := by
  have hm : (rawNorm (rawInstance ⟨m, n, I⟩)).1.1 = m := congrArg Prod.fst (rawNorm_dims I)
  have hn : (rawNorm (rawInstance ⟨m, n, I⟩)).1.2 = n := congrArg Prod.snd (rawNorm_dims I)
  dsimp only [rawSuccBits, rawStepBits, lhVertexSucc, lhSucc]
  rw [hm, hn]
  set norm := rawNorm (rawInstance ⟨m, n, I⟩)
  set b1 := rawDecodeB1 m n (List.ofFn v)
  set b2 := rawDecodeB2 m n (List.ofFn v)
  set p := decodeVertex m n v
  have hmem1 : ∀ k : Fin (m + n), rawMem b1 k.val = decide (k ∈ p.1) := rawMem_rawDecodeB1 v
  have hmem2 : ∀ k : Fin (m + n), rawMem b2 k.val = decide (k ∈ p.2) := rawMem_rawDecodeB2 v
  have hCL_eq : rawIsCL norm b1 b2 = decide (IsCL (lhSetup I) p) := rawIsCL_eq I v
  have hACL_eq : rawIsACL norm b1 b2 = decide (IsACL (lhSetup I) p) := rawIsACL_eq I v
  by_cases hCL : IsCL (lhSetup I) p
  · have hCL_t : rawIsCL norm b1 b2 = true := hCL_eq.trans (decide_eq_true hCL)
    have hv : IsNode (lhSetup I) p := Or.inl hCL
    have hnotACL : ¬ IsACL (lhSetup I) p := isCL_not_isACL (lhSetup I) hCL
    have hside_eq : rawMem b2 0 = decide (k₀ (lhSetup I) ∈ p.2) := hmem2 (k₀ (lhSetup I))
    have hsgn_eq : rawHalfEdgeSign norm b1 b2 false 0 (decide (k₀ (lhSetup I) ∈ p.2)) =
        halfEdgeSign (lhSetup I) p (decide (k₀ (lhSetup I) ∈ p.2)) := by
      have hraw := rawHalfEdgeSign_eq I hv false 0 (rawMem b2 0)
        (decide_eq_false hnotACL).symm (fun hA => absurd hA hnotACL)
      rw [hside_eq] at hraw
      exact hraw
    simp only [hCL_t, ↓reduceIte, hCL, ↓reduceDIte, hside_eq]
    rw [hsgn_eq]
    by_cases hsgn : halfEdgeSign (lhSetup I) p (decide (k₀ (lhSetup I) ∈ p.2)) = 1
    · simp only [hsgn, beq_self_eq_true, ↓reduceIte]
      have hact : IsActiveHalfEdge (lhSetup I) p (decide (k₀ (lhSetup I) ∈ p.2)) :=
        Or.inr ⟨hCL, rfl⟩
      by_cases hs : decide (k₀ (lhSetup I) ∈ p.2) = true
      · have hact_t : IsActiveHalfEdge (lhSetup I) p true := hs ▸ hact
        have hmem_k0 : k₀ (lhSetup I) ∈ p.2 := decide_eq_true_eq.mp hs
        have hdrop : dropLabel (lhSetup I) p true = k₀ (lhSetup I) := by
          simp only [dropLabel, hnotACL, ↓reduceDIte]
        have hpiv := (rawPivot2_eq I hCL.2.1 hmem_k0 hmem2).1
        simp only [hs, ↓reduceIte, pivotNeighbor, hact_t, ↓reduceDIte, hdrop]
        refine rawEncodeVertex_eq_ofFn _ b1 _ hmem1 (fun k => ?_)
        have hk := hpiv k
        simpa [k₀] using hk
      · have hsf : decide (k₀ (lhSetup I) ∈ p.2) = false := Bool.eq_false_of_not_eq_true hs
        have hact_f : IsActiveHalfEdge (lhSetup I) p false := hsf ▸ hact
        have hmem_k0 : k₀ (lhSetup I) ∈ p.1 := by
          have hnot2 : k₀ (lhSetup I) ∉ p.2 := by simpa using hsf
          have huniv : k₀ (lhSetup I) ∈ p.1 ∪ p.2 := by rw [hCL.2.2]; exact Finset.mem_univ _
          exact (Finset.mem_union.mp huniv).resolve_right hnot2
        have hdrop : dropLabel (lhSetup I) p false = k₀ (lhSetup I) := by
          simp only [dropLabel, hnotACL, ↓reduceDIte]
        have hpiv := (rawPivot1_eq I hCL.1 hmem_k0 hmem1).1
        simp only [hsf, Bool.false_eq_true, ↓reduceIte, pivotNeighbor, hact_f, ↓reduceDIte,
          hdrop]
        refine rawEncodeVertex_eq_ofFn _ _ b2 (fun k => ?_) hmem2
        have hk := hpiv k
        simpa [k₀] using hk
    · simp only [hsgn, beq_iff_eq, ↓reduceIte]
      exact rawEncodeVertex_eq_ofFn p b1 b2 hmem1 hmem2
  · have hCL_f : rawIsCL norm b1 b2 = false := hCL_eq.trans (decide_eq_false hCL)
    simp only [hCL_f, Bool.false_eq_true, ↓reduceIte, hCL, ↓reduceDIte]
    by_cases hACL : IsACL (lhSetup I) p
    · have hACL_t : rawIsACL norm b1 b2 = true := hACL_eq.trans (decide_eq_true hACL)
      have hv : IsNode (lhSetup I) p := Or.inr hACL
      have hdup := rawAclDup_eq I hACL
      have hsgn_eq : rawHalfEdgeSign norm b1 b2 true (rawAclDup norm b1 b2) false =
          halfEdgeSign (lhSetup I) p false :=
        rawHalfEdgeSign_eq I hv true (rawAclDup norm b1 b2) false
          (decide_eq_true hACL).symm (fun _ => hdup)
      simp only [hACL_t, ↓reduceIte, hACL, ↓reduceDIte]
      rw [hsgn_eq]
      by_cases hsgn : halfEdgeSign (lhSetup I) p false = 1
      · have hact_f : IsActiveHalfEdge (lhSetup I) p false := Or.inl hACL
        have hmem_d : aclDup (lhSetup I) hACL ∈ p.1 := aclDup_mem_left (lhSetup I) hACL
        have hdrop : dropLabel (lhSetup I) p false = aclDup (lhSetup I) hACL := by
          simp only [dropLabel, hACL, ↓reduceDIte]
        have hpiv := (rawPivot1_eq I hACL.1 hmem_d hmem1).1
        rw [hdup]
        simp only [hsgn, beq_self_eq_true, ↓reduceIte, pivotNeighbor, hact_f, ↓reduceDIte,
          hdrop]
        refine rawEncodeVertex_eq_ofFn _ _ b2 (fun k => ?_) hmem2
        exact hpiv k
      · have hact_t : IsActiveHalfEdge (lhSetup I) p true := Or.inl hACL
        have hmem_d : aclDup (lhSetup I) hACL ∈ p.2 := aclDup_mem_right (lhSetup I) hACL
        have hdrop : dropLabel (lhSetup I) p true = aclDup (lhSetup I) hACL := by
          simp only [dropLabel, hACL, ↓reduceDIte]
        have hpiv := (rawPivot2_eq I hACL.2.1 hmem_d hmem2).1
        rw [hdup]
        simp only [hsgn, beq_iff_eq, ↓reduceIte, pivotNeighbor, hact_t, ↓reduceDIte, hdrop]
        refine rawEncodeVertex_eq_ofFn _ b1 _ hmem1 (fun k => ?_)
        exact hpiv k
    · have hACL_f : rawIsACL norm b1 b2 = false := hACL_eq.trans (decide_eq_false hACL)
      simp only [hACL_f, Bool.false_eq_true, ↓reduceIte, hACL, ↓reduceDIte]
      exact rawEncodeVertex_eq_ofFn p b1 b2 hmem1 hmem2

open Classical in
theorem rawStepBits_eq_pred {m n : ℕ} (I : Instance m n)
    (v : EndOfLine.Vertex (2 * (m + n))) :
    rawPredBits (rawInstance ⟨m, n, I⟩, List.ofFn v) =
      List.ofFn (lhVertexPred I v) := by
  have hm : (rawNorm (rawInstance ⟨m, n, I⟩)).1.1 = m := congrArg Prod.fst (rawNorm_dims I)
  have hn : (rawNorm (rawInstance ⟨m, n, I⟩)).1.2 = n := congrArg Prod.snd (rawNorm_dims I)
  dsimp only [rawPredBits, rawStepBits, lhVertexPred, lhPred]
  rw [hm, hn]
  set norm := rawNorm (rawInstance ⟨m, n, I⟩)
  set b1 := rawDecodeB1 m n (List.ofFn v)
  set b2 := rawDecodeB2 m n (List.ofFn v)
  set p := decodeVertex m n v
  have hmem1 : ∀ k : Fin (m + n), rawMem b1 k.val = decide (k ∈ p.1) := rawMem_rawDecodeB1 v
  have hmem2 : ∀ k : Fin (m + n), rawMem b2 k.val = decide (k ∈ p.2) := rawMem_rawDecodeB2 v
  have hCL_eq : rawIsCL norm b1 b2 = decide (IsCL (lhSetup I) p) := rawIsCL_eq I v
  have hACL_eq : rawIsACL norm b1 b2 = decide (IsACL (lhSetup I) p) := rawIsACL_eq I v
  by_cases hCL : IsCL (lhSetup I) p
  · have hCL_t : rawIsCL norm b1 b2 = true := hCL_eq.trans (decide_eq_true hCL)
    have hv : IsNode (lhSetup I) p := Or.inl hCL
    have hnotACL : ¬ IsACL (lhSetup I) p := isCL_not_isACL (lhSetup I) hCL
    have hside_eq : rawMem b2 0 = decide (k₀ (lhSetup I) ∈ p.2) := hmem2 (k₀ (lhSetup I))
    have hsgn_eq : rawHalfEdgeSign norm b1 b2 false 0 (decide (k₀ (lhSetup I) ∈ p.2)) =
        halfEdgeSign (lhSetup I) p (decide (k₀ (lhSetup I) ∈ p.2)) := by
      have hraw := rawHalfEdgeSign_eq I hv false 0 (rawMem b2 0)
        (decide_eq_false hnotACL).symm (fun hA => absurd hA hnotACL)
      rw [hside_eq] at hraw
      exact hraw
    simp only [hCL_t, ↓reduceIte, hCL, ↓reduceDIte, hside_eq]
    rw [hsgn_eq]
    by_cases hsgn : halfEdgeSign (lhSetup I) p (decide (k₀ (lhSetup I) ∈ p.2)) = -1
    · simp only [hsgn, beq_self_eq_true, ↓reduceIte]
      have hact : IsActiveHalfEdge (lhSetup I) p (decide (k₀ (lhSetup I) ∈ p.2)) :=
        Or.inr ⟨hCL, rfl⟩
      by_cases hs : decide (k₀ (lhSetup I) ∈ p.2) = true
      · have hact_t : IsActiveHalfEdge (lhSetup I) p true := hs ▸ hact
        have hmem_k0 : k₀ (lhSetup I) ∈ p.2 := decide_eq_true_eq.mp hs
        have hdrop : dropLabel (lhSetup I) p true = k₀ (lhSetup I) := by
          simp only [dropLabel, hnotACL, ↓reduceDIte]
        have hpiv := (rawPivot2_eq I hCL.2.1 hmem_k0 hmem2).1
        simp only [hs, ↓reduceIte, pivotNeighbor, hact_t, ↓reduceDIte, hdrop]
        refine rawEncodeVertex_eq_ofFn _ b1 _ hmem1 (fun k => ?_)
        have hk := hpiv k
        simpa [k₀] using hk
      · have hsf : decide (k₀ (lhSetup I) ∈ p.2) = false := Bool.eq_false_of_not_eq_true hs
        have hact_f : IsActiveHalfEdge (lhSetup I) p false := hsf ▸ hact
        have hmem_k0 : k₀ (lhSetup I) ∈ p.1 := by
          have hnot2 : k₀ (lhSetup I) ∉ p.2 := by simpa using hsf
          have huniv : k₀ (lhSetup I) ∈ p.1 ∪ p.2 := by rw [hCL.2.2]; exact Finset.mem_univ _
          exact (Finset.mem_union.mp huniv).resolve_right hnot2
        have hdrop : dropLabel (lhSetup I) p false = k₀ (lhSetup I) := by
          simp only [dropLabel, hnotACL, ↓reduceDIte]
        have hpiv := (rawPivot1_eq I hCL.1 hmem_k0 hmem1).1
        simp only [hsf, Bool.false_eq_true, ↓reduceIte, pivotNeighbor, hact_f, ↓reduceDIte,
          hdrop]
        refine rawEncodeVertex_eq_ofFn _ _ b2 (fun k => ?_) hmem2
        have hk := hpiv k
        simpa [k₀] using hk
    · simp only [hsgn, beq_iff_eq, ↓reduceIte]
      exact rawEncodeVertex_eq_ofFn p b1 b2 hmem1 hmem2
  · have hCL_f : rawIsCL norm b1 b2 = false := hCL_eq.trans (decide_eq_false hCL)
    simp only [hCL_f, Bool.false_eq_true, ↓reduceIte, hCL, ↓reduceDIte]
    by_cases hACL : IsACL (lhSetup I) p
    · have hACL_t : rawIsACL norm b1 b2 = true := hACL_eq.trans (decide_eq_true hACL)
      have hv : IsNode (lhSetup I) p := Or.inr hACL
      have hdup := rawAclDup_eq I hACL
      have hsgn_eq : rawHalfEdgeSign norm b1 b2 true (rawAclDup norm b1 b2) false =
          halfEdgeSign (lhSetup I) p false :=
        rawHalfEdgeSign_eq I hv true (rawAclDup norm b1 b2) false
          (decide_eq_true hACL).symm (fun _ => hdup)
      simp only [hACL_t, ↓reduceIte, hACL, ↓reduceDIte]
      rw [hsgn_eq]
      by_cases hsgn : halfEdgeSign (lhSetup I) p false = -1
      · have hact_f : IsActiveHalfEdge (lhSetup I) p false := Or.inl hACL
        have hmem_d : aclDup (lhSetup I) hACL ∈ p.1 := aclDup_mem_left (lhSetup I) hACL
        have hdrop : dropLabel (lhSetup I) p false = aclDup (lhSetup I) hACL := by
          simp only [dropLabel, hACL, ↓reduceDIte]
        have hpiv := (rawPivot1_eq I hACL.1 hmem_d hmem1).1
        rw [hdup]
        simp only [hsgn, beq_self_eq_true, ↓reduceIte, pivotNeighbor, hact_f, ↓reduceDIte,
          hdrop]
        refine rawEncodeVertex_eq_ofFn _ _ b2 (fun k => ?_) hmem2
        exact hpiv k
      · have hact_t : IsActiveHalfEdge (lhSetup I) p true := Or.inl hACL
        have hmem_d : aclDup (lhSetup I) hACL ∈ p.2 := aclDup_mem_right (lhSetup I) hACL
        have hdrop : dropLabel (lhSetup I) p true = aclDup (lhSetup I) hACL := by
          simp only [dropLabel, hACL, ↓reduceDIte]
        have hpiv := (rawPivot2_eq I hACL.2.1 hmem_d hmem2).1
        rw [hdup]
        simp only [hsgn, beq_iff_eq, ↓reduceIte, pivotNeighbor, hact_t, ↓reduceDIte, hdrop]
        refine rawEncodeVertex_eq_ofFn _ b1 _ hmem1 (fun k => ?_)
        exact hpiv k
    · have hACL_f : rawIsACL norm b1 b2 = false := hACL_eq.trans (decide_eq_false hACL)
      simp only [hACL_f, Bool.false_eq_true, ↓reduceIte, hACL, ↓reduceDIte]
      exact rawEncodeVertex_eq_ofFn p b1 b2 hmem1 hmem2

/-- Raw polynomial-time Nash equilibrium extractor from `(rawInstance x, bits)`. -/
def rawExtractNash (q : RawBimatrix × List Bool) : RawCandidate :=
  let norm := rawNorm q.1
  let m := norm.1.1
  let n := norm.1.2
  let b1 := rawDecodeB1 m n q.2
  let b2 := rawDecodeB2 m n q.2
  let xs : List ℚ :=
    if b1.length == m then
      let nums1 := (List.range m).map fun i =>
        detRows (tabulateTable m m fun r j =>
          if j = i then (if m ≤ b1.getD r 0 then 1 else 0)
          else rawM1Entry m norm.2.2 (b1.getD r 0) j)
      let den1 := nums1.sum
      nums1.map fun a => Rat.divInt a den1
    else List.replicate m 0
  let ys : List ℚ :=
    if b2.length == n then
      let nums2 := (List.range n).map fun j =>
        detRows (tabulateTable n n fun s i =>
          if i = j then (if b2.getD s 0 < m then 1 else 0)
          else rawM2Entry m norm.2.1 (b2.getD s 0) i)
      let den2 := nums2.sum
      nums2.map fun a => Rat.divInt a den2
    else List.replicate n 0
  (xs, ys)

theorem rawExtractNash_eq {m n : ℕ} (I : Instance m n)
    (v : EndOfLine.Vertex (2 * (m + n))) :
    let p := decodeVertex m n v
    rawExtractNash (rawInstance ⟨m, n, I⟩, List.ofFn v) =
      rawCandidate (extractCandidate I p.1 p.2) := by
  dsimp only
  have hm : (rawNorm (rawInstance ⟨m, n, I⟩)).1.1 = m := congrArg Prod.fst (rawNorm_dims I)
  have hn : (rawNorm (rawInstance ⟨m, n, I⟩)).1.2 = n := congrArg Prod.snd (rawNorm_dims I)
  have hlen1 : (rawDecodeB1 m n (List.ofFn v)).length = (decodeVertex m n v).1.card :=
    rawDecodeB1_length v
  have hlen2 : (rawDecodeB2 m n (List.ofFn v)).length = (decodeVertex m n v).2.card :=
    rawDecodeB2_length v
  dsimp only [rawExtractNash, rawCandidate, extractCandidate]
  rw [hm, hn]
  refine Prod.ext ?_ ?_
  · by_cases hB₁ : (decodeVertex m n v).1.card = m
    · have hb1 := rawDecodeB1_eq v m hB₁
      have hnum : ∀ i : Fin m,
          detRows (tabulateTable m m fun r j =>
            if j = i.val then
              (if m ≤ (rawDecodeB1 m n (List.ofFn v)).getD r 0 then 1 else 0)
            else rawM1Entry m (rawNorm (rawInstance ⟨m, n, I⟩)).2.2
              ((rawDecodeB1 m n (List.ofFn v)).getD r 0) j) =
            cramerNum₁ I (decodeVertex m n v).1 hB₁ i := fun i => by
        refine detRows_eq_det_of_rowEntry _ (length_tabulateTable _ _ _) fun r j => ?_
        rw [rowEntry_tabulateTable_of_lt _ r.isLt j.isLt]
        have hbr : (rawDecodeB1 m n (List.ofFn v)).getD r.val 0 =
            (Polyhedron.sortedBasis (decodeVertex m n v).1 hB₁ r).val := by
          rw [hb1]
          simp [List.getD_eq_getElem?_getD, r.isLt]
        by_cases hj : j = i
        · subst hj
          rw [hbr]
          simp [Matrix.updateCol_self]
        · have hjv : j.val ≠ i.val := fun h => hj (Fin.ext h)
          simp only [hjv, ↓reduceIte, Matrix.updateCol_ne hj, basisMatrixInt₁]
          rw [hbr]
          exact rawM1Entry_eq I (Polyhedron.sortedBasis (decodeVertex m n v).1 hB₁ r) j
      have hnums_eq : ((List.range m).map fun i =>
          detRows (tabulateTable m m fun r j =>
            if j = i then
              (if m ≤ (rawDecodeB1 m n (List.ofFn v)).getD r 0 then 1 else 0)
            else rawM1Entry m (rawNorm (rawInstance ⟨m, n, I⟩)).2.2
              ((rawDecodeB1 m n (List.ofFn v)).getD r 0) j)) =
          List.ofFn (cramerNum₁ I (decodeVertex m n v).1 hB₁) := by
        rw [map_range_eq_ofFn]
        exact congrArg List.ofFn (funext hnum)
      have hbeq : ((rawDecodeB1 m n (List.ofFn v)).length == m) = true :=
        beq_iff_eq.mpr (hlen1.trans hB₁)
      rw [hbeq]
      simp only [↓reduceIte, hB₁, ↓reduceDIte, hnums_eq, List.map_ofFn, List.sum_ofFn]
      rfl
    · have hbeq : ((rawDecodeB1 m n (List.ofFn v)).length == m) = false :=
        Bool.eq_false_iff.mpr (fun h => hB₁ (hlen1.symm.trans (beq_iff_eq.mp h)))
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, hB₁, ↓reduceDIte]
      exact List.ext_getElem (by simp) (by simp)
  · by_cases hB₂ : (decodeVertex m n v).2.card = n
    · have hb2 := rawDecodeB2_eq v n hB₂
      have hnum : ∀ j : Fin n,
          detRows (tabulateTable n n fun s i =>
            if i = j.val then
              (if (rawDecodeB2 m n (List.ofFn v)).getD s 0 < m then 1 else 0)
            else rawM2Entry m (rawNorm (rawInstance ⟨m, n, I⟩)).2.1
              ((rawDecodeB2 m n (List.ofFn v)).getD s 0) i) =
            cramerNum₂ I (decodeVertex m n v).2 hB₂ j := fun j => by
        refine detRows_eq_det_of_rowEntry _ (length_tabulateTable _ _ _) fun s i => ?_
        rw [rowEntry_tabulateTable_of_lt _ s.isLt i.isLt]
        have hbs : (rawDecodeB2 m n (List.ofFn v)).getD s.val 0 =
            (Polyhedron.sortedBasis (decodeVertex m n v).2 hB₂ s).val := by
          rw [hb2]
          simp [List.getD_eq_getElem?_getD, s.isLt]
        by_cases hi : i = j
        · subst hi
          rw [hbs]
          simp [Matrix.updateCol_self]
        · have hiv : i.val ≠ j.val := fun h => hi (Fin.ext h)
          simp only [hiv, ↓reduceIte, Matrix.updateCol_ne hi, basisMatrixInt₂]
          rw [hbs]
          exact rawM2Entry_eq I (Polyhedron.sortedBasis (decodeVertex m n v).2 hB₂ s) i
      have hnums_eq : ((List.range n).map fun j =>
          detRows (tabulateTable n n fun s i =>
            if i = j then
              (if (rawDecodeB2 m n (List.ofFn v)).getD s 0 < m then 1 else 0)
            else rawM2Entry m (rawNorm (rawInstance ⟨m, n, I⟩)).2.1
              ((rawDecodeB2 m n (List.ofFn v)).getD s 0) i)) =
          List.ofFn (cramerNum₂ I (decodeVertex m n v).2 hB₂) := by
        rw [map_range_eq_ofFn]
        exact congrArg List.ofFn (funext hnum)
      have hbeq : ((rawDecodeB2 m n (List.ofFn v)).length == n) = true :=
        beq_iff_eq.mpr (hlen2.trans hB₂)
      rw [hbeq]
      simp only [↓reduceIte, hB₂, ↓reduceDIte, hnums_eq, List.map_ofFn, List.sum_ofFn]
      rfl
    · have hbeq : ((rawDecodeB2 m n (List.ofFn v)).length == n) = false :=
        Bool.eq_false_iff.mpr (fun h => hB₂ (hlen2.symm.trans (beq_iff_eq.mp h)))
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, hB₂, ↓reduceDIte]
      exact List.ext_getElem (by simp) (by simp)

end RawOps

/-! ### Polynomial-time certificates -/

section PolyTime

private theorem iteProp' {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    (p : α → Prop) [DecidablePred p] {f g : α → β}
    (hp : ComputableInPolyTime (fun x => decide (p x)) enc encBool)
    (hf : ComputableInPolyTime f enc encB)
    (hg : ComputableInPolyTime g enc encB) :
    ComputableInPolyTime (fun x => if p x then f x else g x) enc encB :=
  (ComputableInPolyTime.ite' hp hf hg).of_enc_eq fun x => by
    by_cases h : p x <;> simp [h]

private theorem bool_not' {α : Type} {enc : α ↪ List Bool} {a : α → Bool}
    (ha : ComputableInPolyTime a enc encBool) :
    ComputableInPolyTime (fun x => !a x) enc encBool :=
  (bool_not.comp ha).of_enc_eq fun _ => rfl

private theorem bool_and' {α : Type} {enc : α ↪ List Bool} {a b : α → Bool}
    (ha : ComputableInPolyTime a enc encBool) (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun x => a x && b x) enc encBool :=
  (bool_and.comp (ha.prod hb)).of_enc_eq fun _ => rfl

private theorem bool_xor' {α : Type} {enc : α ↪ List Bool} {a b : α → Bool}
    (ha : ComputableInPolyTime a enc encBool) (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun x => xor (a x) (b x)) enc encBool :=
  (ComputableInPolyTime.ite' ha (bool_not' hb) hb).of_enc_eq fun x => by
    cases a x <;> cases b x <;> simp

private theorem unary_bne' {α : Type} {enc : α ↪ List Bool} {a b : α → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => a x != b x) enc encBool :=
  (bool_not' (unary_eq' ha hb)).of_enc_eq fun x =>
    congrArg encBool (by by_cases h : a x = b x <;> simp [h])

private theorem intBin_beq' {α : Type} {enc : α ↪ List Bool} {a b : α → ℤ}
    (ha : ComputableInPolyTime a enc encIntBin) (hb : ComputableInPolyTime b enc encIntBin) :
    ComputableInPolyTime (fun x => a x == b x) enc encBool :=
  (intBin_isZero.comp (intBin_sub' ha hb)).of_enc_eq fun x =>
    congrArg encBool (by rw [Bool.eq_iff_iff]; simp [beq_iff_eq, sub_eq_zero])

private theorem unary_le' {α : Type} {enc : α ↪ List Bool} {a b : α → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => decide (a x ≤ b x)) enc encBool :=
  (unary_eq' (unary_sub' ha hb) (const 0)).of_enc_eq fun x =>
    congrArg encBool (by simp [Nat.sub_eq_zero_iff_le])

private theorem unary_lt' {α : Type} {enc : α ↪ List Bool} {a b : α → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => decide (a x < b x)) enc encBool :=
  (bool_not' (unary_eq' (unary_sub' hb ha) (const 0))).of_enc_eq fun x =>
    congrArg encBool (by by_cases h : a x < b x <;> simp [h, Nat.sub_eq_zero_iff_le]; omega)

private theorem intBin_eq' {α : Type} {enc : α ↪ List Bool} {a b : α → ℤ}
    (ha : ComputableInPolyTime a enc encIntBin) (hb : ComputableInPolyTime b enc encIntBin) :
    ComputableInPolyTime (fun x => decide (a x = b x)) enc encBool :=
  (intBin_isZero.comp (intBin_sub' ha hb)).of_enc_eq fun x =>
    congrArg encBool (by simp [sub_eq_zero])

private theorem listAllWithInput {α β : Type} {encIn : α ↪ List Bool} {encA : β ↪ List Bool}
    {list : α → List β} {test : α → β → Bool}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (htest : ComputableInPolyTime (fun p : α × β => test p.1 p.2)
      (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (list x).all (test x)) encIn encBool :=
  (bool_not' (anyWithInput (test := fun x a => !test x a) hlist
    ((bool_not' htest).of_enc_eq (g := fun p : α × β => !test p.1 p.2) fun _ => rfl))).of_enc_eq
    fun x => congrArg encBool (by rw [List.all_eq_not_any_not])

private theorem rawM_polyTime : ComputableInPolyTime rawM encRawBimatrix encUnary :=
  (ComputableInPolyTime.length (encList encRat)).comp (fst _ _)

private theorem rawN_polyTime : ComputableInPolyTime rawN encRawBimatrix encUnary :=
  (ComputableInPolyTime.length encRat).comp
    ((listGetD (encA := encList encRat) []).comp ((fst _ _).prod (const 0)))

theorem rawWidth_polyTime : ComputableInPolyTime rawWidth encRawBimatrix encUnary :=
  unary_mul' (const 2) (unary_add' rawM_polyTime rawN_polyTime)

private theorem rawNorm_polyTime : ComputableInPolyTime rawNorm encRawBimatrix encRawNorm := by
  have hm : ComputableInPolyTime rawM encRawBimatrix encUnary := rawM_polyTime
  have hn : ComputableInPolyTime rawN encRawBimatrix encUnary := rawN_polyTime
  have hdA : ComputableInPolyTime (fun r : RawBimatrix => (r.1.flatten.map Rat.den).prod)
      encRawBimatrix encNat :=
    binary_prod.comp
      ((ComputableInPolyTime.map rat_den).comp
        ((ComputableInPolyTime.flatten encRat).comp (fst _ _)))
  have hdB : ComputableInPolyTime (fun r : RawBimatrix => (r.2.flatten.map Rat.den).prod)
      encRawBimatrix encNat :=
    binary_prod.comp
      ((ComputableInPolyTime.map rat_den).comp
        ((ComputableInPolyTime.flatten encRat).comp (snd _ _)))
  have hqA : ComputableInPolyTime
      (fun p : TableIndex RawBimatrix => (p.ctx.1.getD p.row []).getD p.col 0)
      (encPair (encPair encRawBimatrix encUnary) encUnary) encRat :=
    listGetDWithInput
      (listGetDWithInput (ComputableInPolyTime.fst _ _ |>.comp (fst _ _) |>.comp (fst _ _))
        ((snd _ _).comp (fst _ _)) [])
      (snd _ _) 0
  have hqB : ComputableInPolyTime
      (fun p : TableIndex RawBimatrix => (p.ctx.2.getD p.row []).getD p.col 0)
      (encPair (encPair encRawBimatrix encUnary) encUnary) encRat :=
    listGetDWithInput
      (listGetDWithInput (ComputableInPolyTime.snd _ _ |>.comp (fst _ _) |>.comp (fst _ _))
        ((snd _ _).comp (fst _ _)) [])
      (snd _ _) 0
  have hintA_entry : ComputableInPolyTime
      (fun p : TableIndex RawBimatrix =>
        let q := (p.ctx.1.getD p.row []).getD p.col 0
        q.num * (((p.ctx.1.flatten.map Rat.den).prod / q.den : ℕ) : ℤ))
      (encPair (encPair encRawBimatrix encUnary) encUnary) encIntBin :=
    intBin_mul' (rat_num.comp hqA)
      (intBin_natCast.comp
        (binary_div' (hdA.comp ((fst _ _).comp (fst _ _))) (rat_den.comp hqA)))
  have hintB_entry : ComputableInPolyTime
      (fun p : TableIndex RawBimatrix =>
        let q := (p.ctx.2.getD p.row []).getD p.col 0
        q.num * (((p.ctx.2.flatten.map Rat.den).prod / q.den : ℕ) : ℤ))
      (encPair (encPair encRawBimatrix encUnary) encUnary) encIntBin :=
    intBin_mul' (rat_num.comp hqB)
      (intBin_natCast.comp
        (binary_div' (hdB.comp ((fst _ _).comp (fst _ _))) (rat_den.comp hqB)))
  have hintA : ComputableInPolyTime
      (fun r : RawBimatrix => tabulateTable (rawM r) (rawN r) fun i j =>
        let q := (r.1.getD i []).getD j 0
        q.num * (((r.1.flatten.map Rat.den).prod / q.den : ℕ) : ℤ))
      encRawBimatrix encIntTable :=
    computableInPolyTime_tabulateTable hm hn hintA_entry
  have hintB : ComputableInPolyTime
      (fun r : RawBimatrix => tabulateTable (rawM r) (rawN r) fun i j =>
        let q := (r.2.getD i []).getD j 0
        q.num * (((r.2.flatten.map Rat.den).prod / q.den : ℕ) : ℤ))
      encRawBimatrix encIntTable :=
    computableInPolyTime_tabulateTable hm hn hintB_entry
  have hsA : ComputableInPolyTime
      (fun r : RawBimatrix => 1 + ((tabulateTable (rawM r) (rawN r) fun i j =>
        let q := (r.1.getD i []).getD j 0
        q.num * (((r.1.flatten.map Rat.den).prod / q.den : ℕ) : ℤ)).flatten.map
          fun z => (z.natAbs : ℤ)).sum)
      encRawBimatrix encIntBin :=
    intBin_add' (const 1)
      (intBin_sum.comp
        ((ComputableInPolyTime.map (intBin_natCast.comp intBin_natAbs)).comp
          ((ComputableInPolyTime.flatten encIntBin).comp hintA)))
  have hsB : ComputableInPolyTime
      (fun r : RawBimatrix => 1 + ((tabulateTable (rawM r) (rawN r) fun i j =>
        let q := (r.2.getD i []).getD j 0
        q.num * (((r.2.flatten.map Rat.den).prod / q.den : ℕ) : ℤ)).flatten.map
          fun z => (z.natAbs : ℤ)).sum)
      encRawBimatrix encIntBin :=
    intBin_add' (const 1)
      (intBin_sum.comp
        ((ComputableInPolyTime.map (intBin_natCast.comp intBin_natAbs)).comp
          ((ComputableInPolyTime.flatten encIntBin).comp hintB)))
  have hposA : ComputableInPolyTime
      (fun r : RawBimatrix => (rawNorm r).2.1) encRawBimatrix encIntTable :=
    computableInPolyTime_tabulateTable hm hn
      (intBin_add'
        (computableInPolyTime_rowEntry (hintA.comp ((fst _ _).comp (fst _ _)))
          ((snd _ _).comp (fst _ _)) (snd _ _))
        (hsA.comp ((fst _ _).comp (fst _ _))))
  have hposB : ComputableInPolyTime
      (fun r : RawBimatrix => (rawNorm r).2.2) encRawBimatrix encIntTable :=
    computableInPolyTime_tabulateTable hm hn
      (intBin_add'
        (computableInPolyTime_rowEntry (hintB.comp ((fst _ _).comp (fst _ _)))
          ((snd _ _).comp (fst _ _)) (snd _ _))
        (hsB.comp ((fst _ _).comp (fst _ _))))
  exact (hm.prod hn).prod (hposA.prod hposB)

private theorem rawMem_polyTime {α : Type} {enc : α ↪ List Bool}
    {l : α → List ℕ} {k : α → ℕ}
    (hl : ComputableInPolyTime l enc (encList encUnary))
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => rawMem (l x) (k x)) enc encBool :=
  anyWithInput hl (unary_beq' (snd _ _) (hk.comp (fst _ _)))

private theorem rawDecodeB1_polyTime {α : Type} {enc : α ↪ List Bool}
    {m n : α → ℕ} {bits : α → List Bool}
    (hm : ComputableInPolyTime m enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary)
    (hbits : ComputableInPolyTime bits enc encBits) :
    ComputableInPolyTime (fun x => rawDecodeB1 (m x) (n x) (bits x))
      enc (encList encUnary) := by
  refine filterWithInput (range.comp (unary_add' hm hn)) ?_
  have hb := bitsGetDWithInput (hbits.comp (fst _ _)) (snd _ _) false
  have hlt := unary_lt' (snd _ _) (hm.comp (fst _ _))
  exact bool_xor' hb hlt

private theorem rawDecodeB2_polyTime {α : Type} {enc : α ↪ List Bool}
    {m n : α → ℕ} {bits : α → List Bool}
    (hm : ComputableInPolyTime m enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary)
    (hbits : ComputableInPolyTime bits enc encBits) :
    ComputableInPolyTime (fun x => rawDecodeB2 (m x) (n x) (bits x))
      enc (encList encUnary) := by
  refine filterWithInput (range.comp (unary_add' hm hn)) ?_
  have hidx := unary_add' (unary_add' (hm.comp (fst _ _)) (hn.comp (fst _ _))) (snd _ _)
  have hb := bitsGetDWithInput (hbits.comp (fst _ _)) hidx false
  have hle := unary_le' (hm.comp (fst _ _)) (snd _ _)
  exact bool_xor' hb hle

private theorem rawEncodeVertex_polyTime {α : Type} {enc : α ↪ List Bool}
    {m n : α → ℕ} {b1 b2 : α → List ℕ}
    (hm : ComputableInPolyTime m enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary)
    (hb1 : ComputableInPolyTime b1 enc (encList encUnary))
    (hb2 : ComputableInPolyTime b2 enc (encList encUnary)) :
    ComputableInPolyTime (fun x => rawEncodeVertex (m x) (n x) (b1 x) (b2 x)) enc encBits := by
  refine (bits_encList_polyTime encBool).2.comp
    (mapWithInput (range.comp (unary_mul' (const 2) (unary_add' hm hn))) ?_)
  have hmn : ComputableInPolyTime (fun p : α × ℕ => m p.1 + n p.1)
      (encPair enc encUnary) encUnary :=
    unary_add' (hm.comp (fst _ _)) (hn.comp (fst _ _))
  have hm1 := rawMem_polyTime (hb1.comp (fst _ _)) (snd _ _)
  have hm2 := rawMem_polyTime (hb2.comp (fst _ _)) (unary_sub' (snd _ _) hmn)
  have hb1_x := bool_xor' hm1 (unary_lt' (snd _ _) (hm.comp (fst _ _)))
  have hb2_x := bool_xor' hm2 (unary_le' (hm.comp (fst _ _)) (unary_sub' (snd _ _) hmn))
  exact iteProp' (fun p : α × ℕ => p.2 < m p.1 + n p.1)
    (unary_lt' (snd _ _) hmn) hb1_x hb2_x

private theorem rawM1Entry_polyTime {α : Type} {enc : α ↪ List Bool}
    {m k c : α → ℕ} {Bpos : α → List (List ℤ)}
    (hm : ComputableInPolyTime m enc encUnary)
    (hB : ComputableInPolyTime Bpos enc encIntTable)
    (hk : ComputableInPolyTime k enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => rawM1Entry (m x) (Bpos x) (k x) (c x)) enc encIntBin :=
  iteProp' (fun x => k x < m x) (unary_lt' hk hm)
    (iteProp' (fun x => k x = c x) (unary_eq' hk hc) (const (-1)) (const 0))
    (computableInPolyTime_rowEntry hB hc (unary_sub' hk hm))

private theorem rawM2Entry_polyTime {α : Type} {enc : α ↪ List Bool}
    {m k c : α → ℕ} {Apos : α → List (List ℤ)}
    (hm : ComputableInPolyTime m enc encUnary)
    (hA : ComputableInPolyTime Apos enc encIntTable)
    (hk : ComputableInPolyTime k enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => rawM2Entry (m x) (Apos x) (k x) (c x)) enc encIntBin :=
  iteProp' (fun x => k x < m x) (unary_lt' hk hm)
    (computableInPolyTime_rowEntry hA hk hc)
    (iteProp' (fun x => k x = m x + c x) (unary_eq' hk (unary_add' hm hc))
      (const (-1)) (const 0))

private theorem rawBasisDet1_polyTime {α : Type} {enc : α ↪ List Bool}
    {m : α → ℕ} {Bpos : α → List (List ℤ)} {b1 : α → List ℕ}
    (hm : ComputableInPolyTime m enc encUnary)
    (hB : ComputableInPolyTime Bpos enc encIntTable)
    (hb1 : ComputableInPolyTime b1 enc (encList encUnary)) :
    ComputableInPolyTime (fun x => rawBasisDet1 (m x) (Bpos x) (b1 x)) enc encIntBin := by
  refine detRows_polytime.comp (computableInPolyTime_tabulateTable hm hm ?_)
  exact rawM1Entry_polyTime
    (hm.comp ((fst _ _).comp (fst _ _)))
    (hB.comp ((fst _ _).comp (fst _ _)))
    (listGetDWithInput (hb1.comp ((fst _ _).comp (fst _ _))) ((snd _ _).comp (fst _ _)) 0)
    (snd _ _)

private theorem rawBasisDet2_polyTime {α : Type} {enc : α ↪ List Bool}
    {n m : α → ℕ} {Apos : α → List (List ℤ)} {b2 : α → List ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hA : ComputableInPolyTime Apos enc encIntTable)
    (hb2 : ComputableInPolyTime b2 enc (encList encUnary)) :
    ComputableInPolyTime (fun x => rawBasisDet2 (n x) (m x) (Apos x) (b2 x)) enc encIntBin := by
  refine detRows_polytime.comp (computableInPolyTime_tabulateTable hn hn ?_)
  exact rawM2Entry_polyTime
    (hm.comp ((fst _ _).comp (fst _ _)))
    (hA.comp ((fst _ _).comp (fst _ _)))
    (listGetDWithInput (hb2.comp ((fst _ _).comp (fst _ _))) ((snd _ _).comp (fst _ _)) 0)
    (snd _ _)

private theorem rawSlackTuple1_polyTime {α : Type} {enc : α ↪ List Bool}
    {m n k : α → ℕ} {Bpos : α → List (List ℤ)} {b1 : α → List ℕ} {d0 : α → ℤ}
    (hm : ComputableInPolyTime m enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary)
    (hB : ComputableInPolyTime Bpos enc encIntTable)
    (hb1 : ComputableInPolyTime b1 enc (encList encUnary))
    (hd0 : ComputableInPolyTime d0 enc encIntBin)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime
      (fun x => rawSlackTuple1 (m x) (n x) (Bpos x) (b1 x) (d0 x) (k x))
      enc (encList encIntBin) := by
  let deltas (x : α) : List ℤ := (List.range (m x)).map fun r =>
    detRows (tabulateTable (m x) (m x) fun i j =>
      if i = r then rawM1Entry (m x) (Bpos x) (k x) j
      else rawM1Entry (m x) (Bpos x) ((b1 x).getD i 0) j)
  have hdeltas : ComputableInPolyTime deltas enc (encList encIntBin) := by
    refine mapWithInput (range.comp hm) ?_
    refine detRows_polytime.comp (computableInPolyTime_tabulateTable
      (hm.comp (fst _ _)) (hm.comp (fst _ _)) ?_)
    exact iteProp' (fun q : TableIndex (α × ℕ) => q.row = q.ctx.2)
      (unary_eq' ((snd _ _).comp (fst _ _)) ((snd _ _).comp ((fst _ _).comp (fst _ _))))
      (rawM1Entry_polyTime
        (hm.comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
        (hB.comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
        (hk.comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
        (snd _ _))
      (rawM1Entry_polyTime
        (hm.comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
        (hB.comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
        (listGetDWithInput (hb1.comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
          ((snd _ _).comp (fst _ _)) 0)
        (snd _ _))
  have hhead : ComputableInPolyTime (fun x =>
      (if m x ≤ k x then d0 x else 0) -
        ((List.range (m x)).map fun r =>
          if m x ≤ (b1 x).getD r 0 then (deltas x).getD r 0 else 0).sum) enc encIntBin := by
    refine intBin_sub'
      (iteProp' (fun x => m x ≤ k x) (unary_le' hm hk) hd0 (const 0)) ?_
    refine intBin_sum.comp (mapWithInput (range.comp hm) ?_)
    exact iteProp' (fun p : α × ℕ => m p.1 ≤ (b1 p.1).getD p.2 0)
      (unary_le' (hm.comp (fst _ _))
        (listGetDWithInput (hb1.comp (fst _ _)) (snd _ _) 0))
      (listGetDWithInput (hdeltas.comp (fst _ _)) (snd _ _) 0)
      (const 0)
  have htail : ComputableInPolyTime (fun x => (List.range (n x)).map fun s =>
      (if k x = m x + s then d0 x else 0) -
        ((List.range (m x)).map fun r =>
          if (b1 x).getD r 0 = m x + s then (deltas x).getD r 0 else 0).sum)
      enc (encList encIntBin) := by
    refine mapWithInput (range.comp hn) ?_
    refine intBin_sub'
      (iteProp' (fun p : α × ℕ => k p.1 = m p.1 + p.2)
        (unary_eq' (hk.comp (fst _ _)) (unary_add' (hm.comp (fst _ _)) (snd _ _)))
        (hd0.comp (fst _ _)) (const 0))
      (intBin_sum.comp (mapWithInput (range.comp (hm.comp (fst _ _))) ?_))
    exact iteProp' (fun p : (α × ℕ) × ℕ => (b1 p.1.1).getD p.2 0 = m p.1.1 + p.1.2)
      (unary_eq'
        (listGetDWithInput (hb1.comp ((fst _ _).comp (fst _ _))) (snd _ _) 0)
        (unary_add' (hm.comp ((fst _ _).comp (fst _ _))) ((snd _ _).comp (fst _ _))))
      (listGetDWithInput (hdeltas.comp ((fst _ _).comp (fst _ _))) (snd _ _) 0)
      (const 0)
  exact ((ComputableInPolyTime.cons encIntBin).comp (hhead.prod htail))

private theorem rawSlackTuple2_polyTime {α : Type} {enc : α ↪ List Bool}
    {m n k : α → ℕ} {Apos : α → List (List ℤ)} {b2 : α → List ℕ} {d0 : α → ℤ}
    (hm : ComputableInPolyTime m enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary)
    (hA : ComputableInPolyTime Apos enc encIntTable)
    (hb2 : ComputableInPolyTime b2 enc (encList encUnary))
    (hd0 : ComputableInPolyTime d0 enc encIntBin)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime
      (fun x => rawSlackTuple2 (m x) (n x) (Apos x) (b2 x) (d0 x) (k x))
      enc (encList encIntBin) := by
  let deltas (x : α) : List ℤ := (List.range (n x)).map fun s =>
    detRows (tabulateTable (n x) (n x) fun i j =>
      if i = s then rawM2Entry (m x) (Apos x) (k x) j
      else rawM2Entry (m x) (Apos x) ((b2 x).getD i 0) j)
  have hdeltas : ComputableInPolyTime deltas enc (encList encIntBin) := by
    refine mapWithInput (range.comp hn) ?_
    refine detRows_polytime.comp (computableInPolyTime_tabulateTable
      (hn.comp (fst _ _)) (hn.comp (fst _ _)) ?_)
    exact iteProp' (fun q : TableIndex (α × ℕ) => q.row = q.ctx.2)
      (unary_eq' ((snd _ _).comp (fst _ _)) ((snd _ _).comp ((fst _ _).comp (fst _ _))))
      (rawM2Entry_polyTime
        (hm.comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
        (hA.comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
        (hk.comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
        (snd _ _))
      (rawM2Entry_polyTime
        (hm.comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
        (hA.comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
        (listGetDWithInput (hb2.comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
          ((snd _ _).comp (fst _ _)) 0)
        (snd _ _))
  have hhead : ComputableInPolyTime (fun x =>
      (if k x < m x then d0 x else 0) -
        ((List.range (n x)).map fun s =>
          if (b2 x).getD s 0 < m x then (deltas x).getD s 0 else 0).sum) enc encIntBin := by
    refine intBin_sub'
      (iteProp' (fun x => k x < m x) (unary_lt' hk hm) hd0 (const 0)) ?_
    refine intBin_sum.comp (mapWithInput (range.comp hn) ?_)
    exact iteProp' (fun p : α × ℕ => (b2 p.1).getD p.2 0 < m p.1)
      (unary_lt' (listGetDWithInput (hb2.comp (fst _ _)) (snd _ _) 0)
        (hm.comp (fst _ _)))
      (listGetDWithInput (hdeltas.comp (fst _ _)) (snd _ _) 0)
      (const 0)
  have htail : ComputableInPolyTime (fun x => (List.range (m x)).map fun r =>
      (if k x = r then d0 x else 0) -
        ((List.range (n x)).map fun s =>
          if (b2 x).getD s 0 = r then (deltas x).getD s 0 else 0).sum)
      enc (encList encIntBin) := by
    refine mapWithInput (range.comp hm) ?_
    refine intBin_sub'
      (iteProp' (fun p : α × ℕ => k p.1 = p.2)
        (unary_eq' (hk.comp (fst _ _)) (snd _ _))
        (hd0.comp (fst _ _)) (const 0))
      (intBin_sum.comp (mapWithInput (range.comp (hn.comp (fst _ _))) ?_))
    exact iteProp' (fun p : (α × ℕ) × ℕ => (b2 p.1.1).getD p.2 0 = p.1.2)
      (unary_eq'
        (listGetDWithInput (hb2.comp ((fst _ _).comp (fst _ _))) (snd _ _) 0)
        ((snd _ _).comp (fst _ _)))
      (listGetDWithInput (hdeltas.comp ((fst _ _).comp (fst _ _))) (snd _ _) 0)
      (const 0)
  exact ((ComputableInPolyTime.cons encIntBin).comp (hhead.prod htail))

private theorem lexNonneg_polyTime :
    ComputableInPolyTime lexNonneg (encList encIntBin) encBool := by
  have htest : ComputableInPolyTime (fun p : List ℤ × ℤ => decide (p.2 ≠ 0))
      (encPair (encList encIntBin) encIntBin) encBool :=
    (bool_not' (intBin_isZero.comp (snd _ _))).of_enc_eq fun p =>
      congrArg encBool (by by_cases h : p.2 = 0 <;> simp [h])
  have hfind : ComputableInPolyTime
      (fun l : List ℤ => l.find? fun z => decide (z ≠ 0))
      (encList encIntBin) (encOption encIntBin) :=
    findWithInput id' htest
  have hpos : ComputableInPolyTime (fun p : List ℤ × ℤ => decide (0 < p.2))
      (encPair (encList encIntBin) encIntBin) encBool :=
    (intBin_isPos.comp (snd _ _)).of_enc_eq fun _ => rfl
  have helim : ComputableInPolyTime
      (fun l : List ℤ =>
        Option.elim (l.find? fun z => decide (z ≠ 0)) true fun z => decide (0 < z))
      (encList encIntBin) encBool := by
    refine optionElimWithInput hfind (const true) ?_
    exact hpos
  exact helim.of_enc_eq fun l =>
    congrArg encBool (by simp only [lexNonneg])

private theorem rawIsValidBasis1_polyTime {α : Type} {enc : α ↪ List Bool}
    {norm : α → RawNorm} {b1 : α → List ℕ}
    (hnorm : ComputableInPolyTime norm enc encRawNorm)
    (hb1 : ComputableInPolyTime b1 enc (encList encUnary)) :
    ComputableInPolyTime (fun x => rawIsValidBasis1 (norm x) (b1 x)) enc encBool := by
  let hm := ((fst _ _).comp (fst _ _)).comp hnorm
  let hn := ((snd _ _).comp (fst _ _)).comp hnorm
  let hB := ((snd _ _).comp (snd _ _)).comp hnorm
  let hd0 := rawBasisDet1_polyTime hm hB hb1
  have hcond := unary_beq' ((ComputableInPolyTime.length encUnary).comp hb1) hm
  have hne := bool_not' (intBin_isZero.comp hd0)
  have hall : ComputableInPolyTime (fun x => (List.range ((norm x).1.1 + (norm x).1.2)).all
      fun k => lexNonneg ((rawSlackTuple1 (norm x).1.1 (norm x).1.2 (norm x).2.2 (b1 x)
        (rawBasisDet1 (norm x).1.1 (norm x).2.2 (b1 x)) k).map
        (Int.sign (rawBasisDet1 (norm x).1.1 (norm x).2.2 (b1 x)) * ·))) enc encBool := by
    refine listAllWithInput (range.comp (unary_add' hm hn)) ?_
    have hst := rawSlackTuple1_polyTime (hm.comp (fst _ _)) (hn.comp (fst _ _))
      (hB.comp (fst _ _)) (hb1.comp (fst _ _)) (hd0.comp (fst _ _)) (snd _ _)
    have hmap : ComputableInPolyTime (fun p : α × ℕ =>
        (rawSlackTuple1 (norm p.1).1.1 (norm p.1).1.2 (norm p.1).2.2 (b1 p.1)
          (rawBasisDet1 (norm p.1).1.1 (norm p.1).2.2 (b1 p.1)) p.2).map
          (Int.sign (rawBasisDet1 (norm p.1).1.1 (norm p.1).2.2 (b1 p.1)) * ·))
        (encPair enc encUnary) (encList encIntBin) :=
      mapWithInput hst
        (intBin_mul' (intBin_sign.comp (hd0.comp ((fst _ _).comp (fst _ _)))) (snd _ _))
    exact lexNonneg_polyTime.comp hmap
  exact ComputableInPolyTime.ite' hcond (bool_and' hne hall) (const false)

private theorem rawIsValidBasis2_polyTime {α : Type} {enc : α ↪ List Bool}
    {norm : α → RawNorm} {b2 : α → List ℕ}
    (hnorm : ComputableInPolyTime norm enc encRawNorm)
    (hb2 : ComputableInPolyTime b2 enc (encList encUnary)) :
    ComputableInPolyTime (fun x => rawIsValidBasis2 (norm x) (b2 x)) enc encBool := by
  let hm := ((fst _ _).comp (fst _ _)).comp hnorm
  let hn := ((snd _ _).comp (fst _ _)).comp hnorm
  let hA := ((fst _ _).comp (snd _ _)).comp hnorm
  let hd0 := rawBasisDet2_polyTime hn hm hA hb2
  have hcond := unary_beq' ((ComputableInPolyTime.length encUnary).comp hb2) hn
  have hne := bool_not' (intBin_isZero.comp hd0)
  have hall : ComputableInPolyTime (fun x => (List.range ((norm x).1.1 + (norm x).1.2)).all
      fun k => lexNonneg ((rawSlackTuple2 (norm x).1.1 (norm x).1.2 (norm x).2.1 (b2 x)
        (rawBasisDet2 (norm x).1.2 (norm x).1.1 (norm x).2.1 (b2 x)) k).map
        (Int.sign (rawBasisDet2 (norm x).1.2 (norm x).1.1 (norm x).2.1 (b2 x)) * ·)))
      enc encBool := by
    refine listAllWithInput (range.comp (unary_add' hm hn)) ?_
    have hst := rawSlackTuple2_polyTime (hm.comp (fst _ _)) (hn.comp (fst _ _))
      (hA.comp (fst _ _)) (hb2.comp (fst _ _)) (hd0.comp (fst _ _)) (snd _ _)
    have hmap : ComputableInPolyTime (fun p : α × ℕ =>
        (rawSlackTuple2 (norm p.1).1.1 (norm p.1).1.2 (norm p.1).2.1 (b2 p.1)
          (rawBasisDet2 (norm p.1).1.2 (norm p.1).1.1 (norm p.1).2.1 (b2 p.1)) p.2).map
          (Int.sign (rawBasisDet2 (norm p.1).1.2 (norm p.1).1.1 (norm p.1).2.1 (b2 p.1)) * ·))
        (encPair enc encUnary) (encList encIntBin) :=
      mapWithInput hst
        (intBin_mul' (intBin_sign.comp (hd0.comp ((fst _ _).comp (fst _ _)))) (snd _ _))
    exact lexNonneg_polyTime.comp hmap
  exact ComputableInPolyTime.ite' hcond (bool_and' hne hall) (const false)

private theorem rawSwapBasis_polyTime {α : Type} {enc : α ↪ List Bool}
    {N d enterIdx : α → ℕ} {b : α → List ℕ}
    (hN : ComputableInPolyTime N enc encUnary)
    (hb : ComputableInPolyTime b enc (encList encUnary))
    (hd : ComputableInPolyTime d enc encUnary)
    (he : ComputableInPolyTime enterIdx enc encUnary) :
    ComputableInPolyTime (fun x => rawSwapBasis (N x) (b x) (d x) (enterIdx x))
      enc (encList encUnary) := by
  refine filterWithInput (range.comp hN) ?_
  have h1 := unary_bne' (snd _ _) (hd.comp (fst _ _))
  have h2 := rawMem_polyTime (hb.comp (fst _ _)) (snd _ _)
  have h3 := unary_beq' (snd _ _) (he.comp (fst _ _))
  exact bool_or' (bool_and' h1 h2) h3

private theorem rawPivot1_polyTime {α : Type} {enc : α ↪ List Bool}
    {norm : α → RawNorm} {b1 : α → List ℕ} {d : α → ℕ}
    (hnorm : ComputableInPolyTime norm enc encRawNorm)
    (hb1 : ComputableInPolyTime b1 enc (encList encUnary))
    (hd : ComputableInPolyTime d enc encUnary) :
    ComputableInPolyTime (fun x => rawPivot1 (norm x) (b1 x) (d x))
      enc (encList encUnary) := by
  let hN := unary_add' (((fst _ _).comp (fst _ _)).comp hnorm)
    (((snd _ _).comp (fst _ _)).comp hnorm)
  have hfind : ComputableInPolyTime (fun x =>
      (List.range ((norm x).1.1 + (norm x).1.2)).find? fun k =>
        !rawMem (b1 x) k &&
          rawIsValidBasis1 (norm x) (rawSwapBasis ((norm x).1.1 + (norm x).1.2) (b1 x) (d x) k))
      enc (encOption encUnary) := by
    refine findWithInput (range.comp hN) ?_
    have hnot := bool_not' (rawMem_polyTime (hb1.comp (fst _ _)) (snd _ _))
    have hval := rawIsValidBasis1_polyTime (hnorm.comp (fst _ _))
      (rawSwapBasis_polyTime (hN.comp (fst _ _)) (hb1.comp (fst _ _)) (hd.comp (fst _ _))
        (snd _ _))
    exact bool_and' hnot hval
  exact optionElimWithInput hfind hb1
    (rawSwapBasis_polyTime (hN.comp (fst _ _)) (hb1.comp (fst _ _)) (hd.comp (fst _ _))
      (snd _ _))

private theorem rawPivot2_polyTime {α : Type} {enc : α ↪ List Bool}
    {norm : α → RawNorm} {b2 : α → List ℕ} {d : α → ℕ}
    (hnorm : ComputableInPolyTime norm enc encRawNorm)
    (hb2 : ComputableInPolyTime b2 enc (encList encUnary))
    (hd : ComputableInPolyTime d enc encUnary) :
    ComputableInPolyTime (fun x => rawPivot2 (norm x) (b2 x) (d x))
      enc (encList encUnary) := by
  let hN := unary_add' (((fst _ _).comp (fst _ _)).comp hnorm)
    (((snd _ _).comp (fst _ _)).comp hnorm)
  have hfind : ComputableInPolyTime (fun x =>
      (List.range ((norm x).1.1 + (norm x).1.2)).find? fun k =>
        !rawMem (b2 x) k &&
          rawIsValidBasis2 (norm x) (rawSwapBasis ((norm x).1.1 + (norm x).1.2) (b2 x) (d x) k))
      enc (encOption encUnary) := by
    refine findWithInput (range.comp hN) ?_
    have hnot := bool_not' (rawMem_polyTime (hb2.comp (fst _ _)) (snd _ _))
    have hval := rawIsValidBasis2_polyTime (hnorm.comp (fst _ _))
      (rawSwapBasis_polyTime (hN.comp (fst _ _)) (hb2.comp (fst _ _)) (hd.comp (fst _ _))
        (snd _ _))
    exact bool_and' hnot hval
  exact optionElimWithInput hfind hb2
    (rawSwapBasis_polyTime (hN.comp (fst _ _)) (hb2.comp (fst _ _)) (hd.comp (fst _ _))
      (snd _ _))

private theorem rawIsCL_polyTime {α : Type} {enc : α ↪ List Bool}
    {norm : α → RawNorm} {b1 b2 : α → List ℕ}
    (hnorm : ComputableInPolyTime norm enc encRawNorm)
    (hb1 : ComputableInPolyTime b1 enc (encList encUnary))
    (hb2 : ComputableInPolyTime b2 enc (encList encUnary)) :
    ComputableInPolyTime (fun x => rawIsCL (norm x) (b1 x) (b2 x)) enc encBool := by
  let hN := unary_add' (((fst _ _).comp (fst _ _)).comp hnorm)
    (((snd _ _).comp (fst _ _)).comp hnorm)
  have h1 := rawIsValidBasis1_polyTime hnorm hb1
  have h2 := rawIsValidBasis2_polyTime hnorm hb2
  have hall : ComputableInPolyTime
      (fun x => (List.range ((norm x).1.1 + (norm x).1.2)).all fun k =>
        rawMem (b1 x) k || rawMem (b2 x) k) enc encBool := by
    refine listAllWithInput (range.comp hN) ?_
    exact (bool_or' (rawMem_polyTime (hb1.comp (fst _ _)) (snd _ _))
      (rawMem_polyTime (hb2.comp (fst _ _)) (snd _ _))).of_enc_eq fun _ => rfl
  exact bool_and' (bool_and' h1 h2) hall

private theorem rawIsACL_polyTime {α : Type} {enc : α ↪ List Bool}
    {norm : α → RawNorm} {b1 b2 : α → List ℕ}
    (hnorm : ComputableInPolyTime norm enc encRawNorm)
    (hb1 : ComputableInPolyTime b1 enc (encList encUnary))
    (hb2 : ComputableInPolyTime b2 enc (encList encUnary)) :
    ComputableInPolyTime (fun x => rawIsACL (norm x) (b1 x) (b2 x)) enc encBool := by
  let hN := unary_add' (((fst _ _).comp (fst _ _)).comp hnorm)
    (((snd _ _).comp (fst _ _)).comp hnorm)
  have h1 := rawIsValidBasis1_polyTime hnorm hb1
  have h2 := rawIsValidBasis2_polyTime hnorm hb2
  have hk1 := bool_not' (rawMem_polyTime hb1 (const 0))
  have hk2 := bool_not' (rawMem_polyTime hb2 (const 0))
  have hall : ComputableInPolyTime
      (fun x => (List.range ((norm x).1.1 + (norm x).1.2)).all fun k =>
        k == 0 || rawMem (b1 x) k || rawMem (b2 x) k) enc encBool := by
    refine listAllWithInput (range.comp hN) ?_
    exact (bool_or' (bool_or' (unary_beq' (snd _ _) (const 0))
      (rawMem_polyTime (hb1.comp (fst _ _)) (snd _ _)))
      (rawMem_polyTime (hb2.comp (fst _ _)) (snd _ _))).of_enc_eq fun _ => rfl
  exact bool_and' (bool_and' (bool_and' (bool_and' h1 h2) hk1) hk2) hall

private theorem rawAclDup_polyTime {α : Type} {enc : α ↪ List Bool}
    {norm : α → RawNorm} {b1 b2 : α → List ℕ}
    (hnorm : ComputableInPolyTime norm enc encRawNorm)
    (hb1 : ComputableInPolyTime b1 enc (encList encUnary))
    (hb2 : ComputableInPolyTime b2 enc (encList encUnary)) :
    ComputableInPolyTime (fun x => rawAclDup (norm x) (b1 x) (b2 x)) enc encUnary := by
  let hN := unary_add' (((fst _ _).comp (fst _ _)).comp hnorm)
    (((snd _ _).comp (fst _ _)).comp hnorm)
  have hfind : ComputableInPolyTime
      (fun x => (List.range ((norm x).1.1 + (norm x).1.2)).find? fun k =>
        rawMem (b1 x) k && rawMem (b2 x) k) enc (encOption encUnary) := by
    refine findWithInput (range.comp hN) ?_
    exact (bool_and' (rawMem_polyTime (hb1.comp (fst _ _)) (snd _ _))
      (rawMem_polyTime (hb2.comp (fst _ _)) (snd _ _))).of_enc_eq fun _ => rfl
  exact optionElimWithInput hfind (const 0) (snd _ _)

private theorem rawHalfEdgeSign_polyTime {α : Type} {enc : α ↪ List Bool}
    {norm : α → RawNorm} {b1 b2 : α → List ℕ} {isACL side : α → Bool} {dup : α → ℕ}
    (hnorm : ComputableInPolyTime norm enc encRawNorm)
    (hb1 : ComputableInPolyTime b1 enc (encList encUnary))
    (hb2 : ComputableInPolyTime b2 enc (encList encUnary))
    (his : ComputableInPolyTime isACL enc encBool)
    (hdup : ComputableInPolyTime dup enc encUnary)
    (hs : ComputableInPolyTime side enc encBool) :
    ComputableInPolyTime
      (fun x => rawHalfEdgeSign (norm x) (b1 x) (b2 x) (isACL x) (dup x) (side x))
      enc encIntBin := by
  let hm := ((fst _ _).comp (fst _ _)).comp hnorm
  let hn := ((snd _ _).comp (fst _ _)).comp hnorm
  let hA := ((fst _ _).comp (snd _ _)).comp hnorm
  let hB := ((snd _ _).comp (snd _ _)).comp hnorm
  let hN := unary_add' hm hn
  have hpar : ComputableInPolyTime
      (fun x => if ((norm x).1.1 + (norm x).1.2) % 2 == 0 then (1 : ℤ) else -1)
      enc encIntBin :=
    ComputableInPolyTime.ite' (unary_beq' (unary_mod' hN (const 2)) (const 0))
      (const 1) (const (-1))
  have hhef : ComputableInPolyTime (fun p : α × ℕ =>
      rawHalfEdgeFun (norm p.1) (b1 p.1) (b2 p.1) (isACL p.1) (dup p.1) (side p.1) p.2)
      (encPair enc encUnary) encUnary := by
    have hlt := unary_lt' (snd _ _) (hm.comp (fst _ _))
    have hleft : ComputableInPolyTime (fun p : α × ℕ =>
        let ℓ := (b1 p.1).getD p.2 0
        if isACL p.1 && !(side p.1) && ℓ == dup p.1 then 0 else ℓ)
        (encPair enc encUnary) encUnary := by
      have hℓ := listGetDWithInput (hb1.comp (fst _ _)) (snd _ _) 0
      have hc := bool_and'
        (bool_and' (his.comp (fst _ _)) (bool_not' (hs.comp (fst _ _))))
        (unary_beq' hℓ (hdup.comp (fst _ _)))
      exact ComputableInPolyTime.ite' hc (const 0) hℓ
    have hright : ComputableInPolyTime (fun p : α × ℕ =>
        let ℓ := (b2 p.1).getD (p.2 - (norm p.1).1.1) 0
        if isACL p.1 && side p.1 && ℓ == dup p.1 then 0 else ℓ)
        (encPair enc encUnary) encUnary := by
      have hℓ := listGetDWithInput (hb2.comp (fst _ _))
        (unary_sub' (snd _ _) (hm.comp (fst _ _))) 0
      have hc := bool_and'
        (bool_and' (his.comp (fst _ _)) (hs.comp (fst _ _)))
        (unary_beq' hℓ (hdup.comp (fst _ _)))
      exact ComputableInPolyTime.ite' hc (const 0) hℓ
    exact iteProp' (fun p : α × ℕ => p.2 < (norm p.1).1.1) hlt hleft hright
  have hperm : ComputableInPolyTime
      (fun x => rawPermSign (norm x) (b1 x) (b2 x) (isACL x) (dup x) (side x))
      enc encIntBin := by
    refine detRows_polytime.comp (computableInPolyTime_tabulateTable hN hN ?_)
    exact ComputableInPolyTime.ite'
      (unary_beq' (hhef.comp (fst _ _)) (snd _ _)) (const 1) (const 0)
  have hd1 := intBin_sign.comp (rawBasisDet1_polyTime hm hB hb1)
  have hd2 := intBin_sign.comp (rawBasisDet2_polyTime hn hm hA hb2)
  exact intBin_mul' (intBin_mul' (intBin_mul' hpar hperm) hd1) hd2

theorem rawStepBits_polyTime (targetSign : ℤ) :
    ComputableInPolyTime (rawStepBits targetSign) (encPair encRawBimatrix encBits) encBits := by
  let hnorm : ComputableInPolyTime (fun q : RawBimatrix × List Bool => rawNorm q.1)
      (encPair encRawBimatrix encBits) encRawNorm :=
    rawNorm_polyTime.comp (fst _ _)
  let hm := ((fst _ _).comp (fst _ _)).comp hnorm
  let hn := ((snd _ _).comp (fst _ _)).comp hnorm
  let hbits : ComputableInPolyTime (fun q : RawBimatrix × List Bool => q.2)
      (encPair encRawBimatrix encBits) encBits := snd _ _
  let hb1 := rawDecodeB1_polyTime hm hn hbits
  let hb2 := rawDecodeB2_polyTime hm hn hbits
  have hstay := rawEncodeVertex_polyTime hm hn hb1 hb2
  have hCL_b : ComputableInPolyTime (fun q : RawBimatrix × List Bool =>
      rawIsCL (rawNorm q.1) (rawDecodeB1 (rawNorm q.1).1.1 (rawNorm q.1).1.2 q.2)
        (rawDecodeB2 (rawNorm q.1).1.1 (rawNorm q.1).1.2 q.2))
      (encPair encRawBimatrix encBits) encBool := rawIsCL_polyTime hnorm hb1 hb2
  have hACL_b : ComputableInPolyTime (fun q : RawBimatrix × List Bool =>
      rawIsACL (rawNorm q.1) (rawDecodeB1 (rawNorm q.1).1.1 (rawNorm q.1).1.2 q.2)
        (rawDecodeB2 (rawNorm q.1).1.1 (rawNorm q.1).1.2 q.2))
      (encPair encRawBimatrix encBits) encBool := rawIsACL_polyTime hnorm hb1 hb2
  have hside := rawMem_polyTime hb2 (const 0)
  have hdup := rawAclDup_polyTime hnorm hb1 hb2
  have hsgn_cl := rawHalfEdgeSign_polyTime hnorm hb1 hb2 (const false) (const 0) hside
  have hsgn_acl := rawHalfEdgeSign_polyTime hnorm hb1 hb2 (const true) hdup (const false)
  have hcl_branch := ComputableInPolyTime.ite'
    (intBin_beq' hsgn_cl (const targetSign))
    (ComputableInPolyTime.ite' hside
      (rawEncodeVertex_polyTime hm hn hb1 (rawPivot2_polyTime hnorm hb2 (const 0)))
      (rawEncodeVertex_polyTime hm hn (rawPivot1_polyTime hnorm hb1 (const 0)) hb2))
    hstay
  have hacl_branch := ComputableInPolyTime.ite'
    (intBin_beq' hsgn_acl (const targetSign))
    (rawEncodeVertex_polyTime hm hn (rawPivot1_polyTime hnorm hb1 hdup) hb2)
    (rawEncodeVertex_polyTime hm hn hb1 (rawPivot2_polyTime hnorm hb2 hdup))
  exact ComputableInPolyTime.ite' hCL_b hcl_branch
    (ComputableInPolyTime.ite' hACL_b hacl_branch hstay)

theorem rawSuccBits_polyTime :
    ComputableInPolyTime rawSuccBits (encPair encRawBimatrix encBits) encBits :=
  rawStepBits_polyTime 1

theorem rawPredBits_polyTime :
    ComputableInPolyTime rawPredBits (encPair encRawBimatrix encBits) encBits :=
  rawStepBits_polyTime (-1)

theorem rawExtractNash_polyTime :
    ComputableInPolyTime rawExtractNash
      (encPair encRawBimatrix encBits) encRawCandidate := by
  let hnorm : ComputableInPolyTime (fun q : RawBimatrix × List Bool => rawNorm q.1)
      (encPair encRawBimatrix encBits) encRawNorm :=
    rawNorm_polyTime.comp (fst _ _)
  let hm := ((fst _ _).comp (fst _ _)).comp hnorm
  let hn := ((snd _ _).comp (fst _ _)).comp hnorm
  let hA := ((fst _ _).comp (snd _ _)).comp hnorm
  let hB := ((snd _ _).comp (snd _ _)).comp hnorm
  let hbits : ComputableInPolyTime (fun q : RawBimatrix × List Bool => q.2)
      (encPair encRawBimatrix encBits) encBits := snd _ _
  let hb1 := rawDecodeB1_polyTime hm hn hbits
  let hb2 := rawDecodeB2_polyTime hm hn hbits
  have hnums1 : ComputableInPolyTime (fun q : RawBimatrix × List Bool =>
      (List.range (rawNorm q.1).1.1).map fun i =>
        detRows (tabulateTable (rawNorm q.1).1.1 (rawNorm q.1).1.1 fun r j =>
          if j = i then
            if (rawNorm q.1).1.1 ≤ (rawDecodeB1 (rawNorm q.1).1.1
              (rawNorm q.1).1.2 q.2).getD r 0 then 1 else 0
          else rawM1Entry (rawNorm q.1).1.1 (rawNorm q.1).2.2
            ((rawDecodeB1 (rawNorm q.1).1.1 (rawNorm q.1).1.2 q.2).getD r 0) j))
      (encPair encRawBimatrix encBits) (encList encIntBin) := by
    refine mapWithInput (range.comp hm) ?_
    refine detRows_polytime.comp (computableInPolyTime_tabulateTable
      (hm.comp (fst _ _)) (hm.comp (fst _ _)) ?_)
    have hctx := ((fst _ _).comp (fst _ _)).comp
      (fst (encPair (encPair (encPair encRawBimatrix encBits) encUnary) encUnary) encUnary)
    have hb_r := listGetDWithInput (hb1.comp hctx) ((snd _ _).comp (fst _ _)) 0
    have hif := iteProp' (encB := encIntBin)
      (fun q : TableIndex ((RawBimatrix × List Bool) × ℕ) =>
        (rawNorm q.ctx.1.1).1.1 ≤
          (rawDecodeB1 (rawNorm q.ctx.1.1).1.1 (rawNorm q.ctx.1.1).1.2 q.ctx.1.2).getD q.row 0)
      (unary_le' (hm.comp hctx) hb_r)
      (const (1 : ℤ)) (const (0 : ℤ))
    have helse := rawM1Entry_polyTime (hm.comp hctx) (hB.comp hctx) hb_r (snd _ _)
    exact iteProp' (fun q : TableIndex ((RawBimatrix × List Bool) × ℕ) => q.col = q.ctx.2)
      (unary_eq' (snd _ _) ((snd _ _).comp ((fst _ _).comp (fst _ _)))) hif helse
  have hxs : ComputableInPolyTime (fun q => (rawExtractNash q).1)
      (encPair encRawBimatrix encBits) (encList encRat) := by
    refine ComputableInPolyTime.ite'
      (unary_beq' ((ComputableInPolyTime.length encUnary).comp hb1) hm) ?_
      (ComputableInPolyTime.replicate hm (const (0 : ℚ)))
    exact mapWith (rat_divInt' (snd _ _) (fst _ _)) (intBin_sum.comp hnums1) hnums1
  have hnums2 : ComputableInPolyTime (fun q : RawBimatrix × List Bool =>
      (List.range (rawNorm q.1).1.2).map fun j =>
        detRows (tabulateTable (rawNorm q.1).1.2 (rawNorm q.1).1.2 fun s i =>
          if i = j then
            if (rawDecodeB2 (rawNorm q.1).1.1 (rawNorm q.1).1.2 q.2).getD s 0 <
              (rawNorm q.1).1.1 then 1 else 0
          else rawM2Entry (rawNorm q.1).1.1 (rawNorm q.1).2.1
            ((rawDecodeB2 (rawNorm q.1).1.1 (rawNorm q.1).1.2 q.2).getD s 0) i))
      (encPair encRawBimatrix encBits) (encList encIntBin) := by
    refine mapWithInput (range.comp hn) ?_
    refine detRows_polytime.comp (computableInPolyTime_tabulateTable
      (hn.comp (fst _ _)) (hn.comp (fst _ _)) ?_)
    have hctx2 := ((fst _ _).comp (fst _ _)).comp
      (fst (encPair (encPair (encPair encRawBimatrix encBits) encUnary) encUnary) encUnary)
    have hb_s := listGetDWithInput (hb2.comp hctx2) ((snd _ _).comp (fst _ _)) 0
    have hif := iteProp' (encB := encIntBin)
      (fun q : TableIndex ((RawBimatrix × List Bool) × ℕ) =>
        (rawDecodeB2 (rawNorm q.ctx.1.1).1.1 (rawNorm q.ctx.1.1).1.2 q.ctx.1.2).getD q.row 0 <
          (rawNorm q.ctx.1.1).1.1)
      (unary_lt' hb_s (hm.comp hctx2))
      (const (1 : ℤ)) (const (0 : ℤ))
    have helse := rawM2Entry_polyTime (hm.comp hctx2) (hA.comp hctx2) hb_s (snd _ _)
    exact iteProp' (fun q : TableIndex ((RawBimatrix × List Bool) × ℕ) => q.col = q.ctx.2)
      (unary_eq' (snd _ _) ((snd _ _).comp ((fst _ _).comp (fst _ _)))) hif helse
  have hys : ComputableInPolyTime (fun q => (rawExtractNash q).2)
      (encPair encRawBimatrix encBits) (encList encRat) := by
    refine ComputableInPolyTime.ite'
      (unary_beq' ((ComputableInPolyTime.length encUnary).comp hb2) hn) ?_
      (ComputableInPolyTime.replicate hn (const (0 : ℚ)))
    exact mapWith (rat_divInt' (snd _ _) (fst _ _)) (intBin_sum.comp hnums2) hnums2
  exact hxs.prod hys

end PolyTime

/-! ### Circuit compilation and polynomial-time reduction to End-of-Line -/

section Reduction

/-- Existential compilation of `rawSuccBits` and `rawPredBits` into uniform polynomial-time
Boolean circuit families. -/
theorem exists_lhCircuits :
    ∃ Sc Pc : (raw : RawBimatrix) → EndOfLine.BoolCircuit (rawWidth raw),
      ComputableInPolyTime (fun raw => (Sc raw).code) encRawBimatrix Boolean.encCode ∧
      ComputableInPolyTime (fun raw => (Pc raw).code) encRawBimatrix Boolean.encCode ∧
      (∀ raw v j, (Sc raw).fn v j = (rawSuccBits (raw, List.ofFn v)).getD j.val false) ∧
      (∀ raw v j, (Pc raw).fn v j = (rawPredBits (raw, List.ofFn v)).getD j.val false) := by
  obtain ⟨Sc, hSc, hScSem⟩ := Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily
    rawWidth_polyTime rawWidth_polyTime rawSuccBits_polyTime
  obtain ⟨Pc, hPc, hPcSem⟩ := Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily
    rawWidth_polyTime rawWidth_polyTime rawPredBits_polyTime
  exact ⟨Sc, Pc, hSc, hPc, hScSem, hPcSem⟩

/-- Compiled Lemke-Howson successor circuit for raw bimatrix input `raw`. -/
noncomputable def lhSuccCircuit (raw : RawBimatrix) : EndOfLine.BoolCircuit (rawWidth raw) :=
  exists_lhCircuits.choose raw

/-- Compiled Lemke-Howson predecessor circuit for raw bimatrix input `raw`. -/
noncomputable def lhPredCircuit (raw : RawBimatrix) : EndOfLine.BoolCircuit (rawWidth raw) :=
  exists_lhCircuits.choose_spec.choose raw

theorem polyTime_lhSuccCircuit :
    ComputableInPolyTime (fun raw => (lhSuccCircuit raw).code)
      encRawBimatrix Boolean.encCode :=
  exists_lhCircuits.choose_spec.choose_spec.1

theorem polyTime_lhPredCircuit :
    ComputableInPolyTime (fun raw => (lhPredCircuit raw).code)
      encRawBimatrix Boolean.encCode :=
  exists_lhCircuits.choose_spec.choose_spec.2.1

theorem lhSuccCircuit_fn (raw : RawBimatrix)
    (v : EndOfLine.Vertex (rawWidth raw)) (j : Fin (rawWidth raw)) :
    (lhSuccCircuit raw).fn v j = (rawSuccBits (raw, List.ofFn v)).getD j.val false :=
  exists_lhCircuits.choose_spec.choose_spec.2.2.1 raw v j

theorem lhPredCircuit_fn (raw : RawBimatrix)
    (v : EndOfLine.Vertex (rawWidth raw)) (j : Fin (rawWidth raw)) :
    (lhPredCircuit raw).fn v j = (rawPredBits (raw, List.ofFn v)).getD j.val false :=
  exists_lhCircuits.choose_spec.choose_spec.2.2.2 raw v j

def castVertex {k₁ k₂ : ℕ} (h : k₁ = k₂) (v : EndOfLine.Vertex k₁) :
    EndOfLine.Vertex k₂ :=
  fun j => v (Fin.cast h.symm j)

private theorem castVertex_cast {k₁ k₂ : ℕ} (h : k₁ = k₂) (v : EndOfLine.Vertex k₁)
    (j : Fin k₁) :
    castVertex h v (Fin.cast h j) = v j := by
  subst h
  rfl

theorem castVertex_zeros {k₁ k₂ : ℕ} (h : k₁ = k₂) :
    castVertex h (EndOfLine.zeros (n := k₁)) = EndOfLine.zeros (n := k₂) := rfl

theorem list_ofFn_castVertex {k₁ k₂ : ℕ} (h : k₁ = k₂) (v : EndOfLine.Vertex k₁) :
    List.ofFn (castVertex h v) = List.ofFn v := by
  subst h
  rfl

theorem lhSuccCircuit_fn_eq (x : Σ m n, Instance m n)
    (v : EndOfLine.Vertex (rawWidth (rawInstance x))) :
    castVertex (rawWidth_rawInstance x) ((lhSuccCircuit (rawInstance x)).fn v) =
      lhVertexSucc x.2.2 (castVertex (rawWidth_rawInstance x) v) := by
  funext j
  let j0 : Fin (rawWidth (rawInstance x)) := Fin.cast (rawWidth_rawInstance x).symm j
  have hj0 : j0.val = j.val := rfl
  change (lhSuccCircuit (rawInstance x)).fn v j0 = _
  rw [lhSuccCircuit_fn, ← list_ofFn_castVertex (rawWidth_rawInstance x) v,
    rawStepBits_eq_succ, hj0]
  simp [List.getD_eq_getElem?_getD]

theorem lhPredCircuit_fn_eq (x : Σ m n, Instance m n)
    (v : EndOfLine.Vertex (rawWidth (rawInstance x))) :
    castVertex (rawWidth_rawInstance x) ((lhPredCircuit (rawInstance x)).fn v) =
      lhVertexPred x.2.2 (castVertex (rawWidth_rawInstance x) v) := by
  funext j
  let j0 : Fin (rawWidth (rawInstance x)) := Fin.cast (rawWidth_rawInstance x).symm j
  have hj0 : j0.val = j.val := rfl
  change (lhPredCircuit (rawInstance x)).fn v j0 = _
  rw [lhPredCircuit_fn, ← list_ofFn_castVertex (rawWidth_rawInstance x) v,
    rawStepBits_eq_pred, hj0]
  simp [List.getD_eq_getElem?_getD]

/-- Forward map sending a bimatrix game `⟨m, n, I⟩` to an End-of-Line instance on
`2 * (m + n)` bits computing the oriented Lemke-Howson path. -/
noncomputable def toEndOfLineInstance (x : Σ m n, Instance m n) : Σ k, EndOfLine.Instance k :=
  ⟨rawWidth (rawInstance x),
    { S := lhSuccCircuit (rawInstance x)
      P := lhPredCircuit (rawInstance x)
      source := by
        refine ⟨?_, ?_⟩
        · have hp := lhPredCircuit_fn_eq x EndOfLine.zeros
          rw [castVertex_zeros, lhVertexPred_zeros] at hp
          funext j
          have hpj := congrFun hp (Fin.cast (rawWidth_rawInstance x) j)
          simpa [castVertex_cast, EndOfLine.zeros] using hpj
        · intro h0
          have hs := lhSuccCircuit_fn_eq x EndOfLine.zeros
          rw [h0, castVertex_zeros] at hs
          exact lhVertexSucc_zeros_ne x.2.2 hs.symm }⟩

/-- Back-map decoding an End-of-Line solution vertex to a Nash equilibrium candidate. -/
def backNash (x : Σ m n, Instance m n) (v : EndOfLine.Vertex (toEndOfLineInstance x).1) :
    Candidate x.1 x.2.1 :=
  let p := decodeVertex x.1 x.2.1 (castVertex (rawWidth_rawInstance x) v)
  extractCandidate x.2.2 p.1 p.2

theorem isSolution_backNash (x : Σ m n, Instance m n)
    {v : EndOfLine.Vertex (toEndOfLineInstance x).1}
    (hv : (toEndOfLineInstance x).2.IsSolution v) :
    BimatrixNash.encoded.IsSolution x (backNash x v) := by
  have hv' : EndOfLine.IsSolution (lhVertexSucc x.2.2) (lhVertexPred x.2.2)
      (castVertex (rawWidth_rawInstance x) v) := by
    rcases hv with h | ⟨h1, h2⟩
    · left
      intro heq
      apply h
      have hs := lhSuccCircuit_fn_eq x v
      have hp := lhPredCircuit_fn_eq x ((lhSuccCircuit (rawInstance x)).fn v)
      rw [hs, heq] at hp
      funext j
      exact congrFun hp (Fin.cast (rawWidth_rawInstance x) j)
    · right
      refine ⟨?_, ?_⟩
      · intro heq
        apply h1
        have hp := lhPredCircuit_fn_eq x v
        have hs := lhSuccCircuit_fn_eq x ((lhPredCircuit (rawInstance x)).fn v)
        rw [hp, heq] at hs
        funext j
        exact congrFun hs (Fin.cast (rawWidth_rawInstance x) j)
      · intro heq
        apply h2
        funext j
        exact congrFun heq (Fin.cast (rawWidth_rawInstance x) j)
  obtain ⟨hCL, hne⟩ := isSolution_of_eol x.2.2 hv'
  exact ⟨isSolution_extractCandidate x.2.2 hCL hne,
    extractCandidate_length_le_witnessBound x.2.2 hCL hne⟩

/-- BimatrixNash reduces to End-of-Line in polynomial time via oriented Lemke-Howson
[LH64; Sha74; Pap94]. -/
noncomputable def toEndOfLine :
    PolyTimeReduction BimatrixNash.encoded EndOfLine.encoded where
  f := toEndOfLineInstance
  g := backNash
  correct x _ hv := isSolution_backNash x hv
  f_polyTime := by
    have hs := polyTime_lhSuccCircuit
    have hp := polyTime_lhPredCircuit
    have hw := rawWidth_polyTime
    have hraw : ComputableInPolyTime
        (fun r : RawBimatrix => (rawWidth r, (lhPredCircuit r).code, (lhSuccCircuit r).code))
        encRawBimatrix EndOfLine.encCode := hw.prod (hp.prod hs)
    exact computableInPolyTime_of_enc_eq rawInstance hraw (fun _ => rfl) (fun _ => rfl)
  g_polyTime := by
    refine ⟨fun q => encRawCandidate (rawExtractNash (rawInstance q.1, q.2)), ?_, fun x v => ?_⟩
    · have hfst : ComputableInPolyTime
          (fun q : (Σ m n, Instance m n) × List Bool => rawInstance q.1)
          (encPair BimatrixNash.encoded.encInstance encBits) encRawBimatrix :=
        (ComputableInPolyTime.of_eq (f := rawInstance)
          (encIn := BimatrixNash.encoded.encInstance) (encOut := encRawBimatrix)
          fun _ => rfl).comp (fst _ _)
      exact (ComputableInPolyTime.encoding_comp rawExtractNash_polyTime).comp
        (hfst.prod (snd _ _))
    · let v' : EndOfLine.Vertex (rawWidth (rawInstance x)) := v
      change encRawCandidate (rawExtractNash (rawInstance x, List.ofFn v')) =
        encRawCandidate (rawCandidate (backNash x v'))
      rw [← list_ofFn_castVertex (rawWidth_rawInstance x) v']
      exact congrArg encRawCandidate
        (rawExtractNash_eq x.2.2 (castVertex (rawWidth_rawInstance x) v'))

/-- `BimatrixNash.encoded` reduces in polynomial time to `EndOfLine.encoded`. -/
theorem reducesTo_endOfLine : ReducesTo BimatrixNash.encoded EndOfLine.encoded :=
  ⟨toEndOfLine⟩

end Reduction

end TfnpLean.BimatrixNash

