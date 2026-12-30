/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1GeneralPlanarity.OddRoseLoop

/-!
# Family 2B: Automatic Planarity, Disjoint Enclosures, and Large-`N` Limits for Odd `m`-Petal Rose Loops

From the pure `ImmersedPiecewiseC1Loop` `γ := oddRoseImmersedLoop k A hA` (`m = 2k + 1 ≥ 1`,
zero graph or rotation-system input), derives automatically from `γ.toPlaneGraph` and its
tangent-angle rotation system `(α, σ_ccw, σ, φ)`:

1. **Automatic Planarity (`oddRosePlanarMap`):**
   `V = 1, E = 2k + 1, F = 2k + 2`, `1 - (2k + 1) + (2k + 2) = 2`, and
   `faceSignedArea (petalFace i) = A (oddRoseSector k i) > 0`.
2. **Pairwise-Disjoint Open Polar `FaceEnclosure`s (`oddRoseFaceEnclosure`):**
   `2k + 1` pairwise-disjoint open polar regions `Ω_i` with `frontier Ω_i = faceBoundaryImage f_i`
   and `volume Ω_i = ENNReal.ofReal (A (oddRoseSector k i))`.
3. **Exact `U(N)` and `SU(N)` Large-`N` Limits (`oddRose_masterField_limit`):**
   proves `⟨W_γ⟩_N → exp(-(∑ j, A j) / 2)` as `N → ∞` for EVERY `k : ℕ` and EVERY positive
   `A : Fin (2k + 1) → ℝ`, plus the concrete `m = 3` (`k = 1`) three-leaf clover witness
   `oddRose3_clover_witness`.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1GeneralPlanarity

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.PiecewiseSmoothLoops
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.LevyMasterField
open SymmetryPhysics.YangMills2D.PlanarGraphReduction
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

noncomputable section

private lemma oddRose_numPieces (k : ℕ) (A : Fin (2 * k + 1) → ℝ) (hA : ∀ j, 0 < A j) :
    (oddRoseImmersedLoop k A hA).numPieces = 2 * k + 1 := by
  change (oddRoseKnots k).length - 1 = 2 * k + 1
  simp [oddRoseKnots]

/-- Canonical equivalence between the edge type of `oddRoseImmersedLoop k A hA` and `Fin (2k + 1)`. -/
def oddRoseEdgeEquiv (k : ℕ) (A : Fin (2 * k + 1) → ℝ) (hA : ∀ j, 0 < A j) :
    (oddRoseImmersedLoop k A hA).Edge ≃ Fin (2 * k + 1) :=
  finCongr (oddRose_numPieces k A hA)

private lemma oddRose_pos_knotStart (k : ℕ) (A : Fin (2 * k + 1) → ℝ) (hA : ∀ j, 0 < A j)
    (i : (oddRoseImmersedLoop k A hA).Edge) :
    (oddRoseImmersedLoop k A hA).pos ((oddRoseImmersedLoop k A hA).knotStart i) = (0, 0) := by
  have hm_pos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  have hi_lt : i.1 < 2 * k + 1 := by
    have := i.isLt; have := oddRose_numPieces k A hA; omega
  have hks : (oddRoseImmersedLoop k A hA).knotStart i = (i.1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by
    change (oddRoseKnots k)[i.1]'_ = _
    simp [oddRoseKnots]
  have hico : 0 ≤ (i.1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ∧ (i.1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) < 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hm_pos.le, (div_lt_one hm_pos).mpr (by exact_mod_cast hi_lt)⟩
  rw [hks]
  change (if h : 0 ≤ (i.1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ∧ (i.1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) < 1
    then _ else (0, 0)) = (0, 0)
  rw [dif_pos hico]
  have hmul : ((2 * k + 1 : ℕ) : ℝ) * ((i.1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) = (i.1 : ℝ) :=
    mul_div_cancel₀ _ hm_pos.ne'
  simp only [hmul, Nat.floor_natCast, sub_self]
  exact petalArc_pos_zero (by omega) _ _

lemma oddRose_card_vertex (k : ℕ) (A : Fin (2 * k + 1) → ℝ) (hA : ∀ j, 0 < A j) :
    Fintype.card (oddRoseImmersedLoop k A hA).Vertex = 1 := by
  have hsub : Subsingleton (oddRoseImmersedLoop k A hA).Vertex := ⟨fun a b => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp a.2
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp b.2
    rw [oddRose_pos_knotStart k A hA i] at hi
    rw [oddRose_pos_knotStart k A hA j] at hj
    exact Subtype.ext (hi.symm.trans hj)⟩
  exact Fintype.card_eq_one_iff.mpr
    ⟨(oddRoseImmersedLoop k A hA).vertexOfKnot ⟨0, (oddRoseImmersedLoop k A hA).numPieces_pos⟩,
      fun x => Subsingleton.elim x _⟩

private lemma oddRose_pieceArc_pos_vel (k : ℕ) (A : Fin (2 * k + 1) → ℝ) (hA : ∀ j, 0 < A j)
    (i : (oddRoseImmersedLoop k A hA).Edge) (s : ℝ) :
    let m := 2 * k + 1
    let idx := oddRoseEdgeEquiv k A hA i
    let a := petalArc m (by omega) (oddRoseSector k idx) (A (oddRoseSector k idx)) (hA _)
    ((oddRoseImmersedLoop k A hA).pieceArc i).pos s = a.pos s ∧
    ((oddRoseImmersedLoop k A hA).pieceArc i).vel s = a.vel s := by
  intro m idx a
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hks : (oddRoseImmersedLoop k A hA).knotStart i = (i.1 : ℝ) / (m : ℝ) := by
    change (oddRoseKnots k)[i.1]'_ = _; simp [oddRoseKnots, m]
  have hke : (oddRoseImmersedLoop k A hA).knotEnd i = ((i.1 + 1 : ℕ) : ℝ) / (m : ℝ) := by
    change (oddRoseKnots k)[i.1 + 1]'_ = _; simp [oddRoseKnots, m]
  have hdiff : (oddRoseImmersedLoop k A hA).knotEnd i - (oddRoseImmersedLoop k A hA).knotStart i =
      1 / (m : ℝ) := by
    rw [hks, hke]; push_cast; field_simp [hm_pos.ne']; ring
  have hparam : (m : ℝ) * (oddRoseImmersedLoop k A hA).pieceParam i s - (i.1 : ℝ) = s := by
    unfold ImmersedPiecewiseC1Loop.pieceParam
    rw [hdiff, hks]; field_simp [hm_pos.ne']; ring
  constructor
  · change (petalArc m (by omega) (oddRoseSector k idx) (A (oddRoseSector k idx)) (hA _)).pos
      ((m : ℝ) * (oddRoseImmersedLoop k A hA).pieceParam i s - (i.1 : ℝ)) = a.pos s
    rw [hparam]
  · change (((oddRoseImmersedLoop k A hA).knotEnd i - (oddRoseImmersedLoop k A hA).knotStart i) *
        ((m : ℝ) * (a.vel ((m : ℝ) * (oddRoseImmersedLoop k A hA).pieceParam i s - (i.1 : ℝ))).1),
      ((oddRoseImmersedLoop k A hA).knotEnd i - (oddRoseImmersedLoop k A hA).knotStart i) *
        ((m : ℝ) * (a.vel ((m : ℝ) * (oddRoseImmersedLoop k A hA).pieceParam i s - (i.1 : ℝ))).2)) =
      a.vel s
    rw [hdiff, hparam]
    exact Prod.ext (by field_simp [hm_pos.ne']) (by field_simp [hm_pos.ne'])

private lemma oddRose_dartAngle (k : ℕ) (A : Fin (2 * k + 1) → ℝ) (hA : ∀ j, 0 < A j)
    (d : (oddRoseImmersedLoop k A hA).Edge × Bool) :
    (oddRoseImmersedLoop k A hA).toPlaneGraph.dartAngle d =
      if d.2 then bouquetStart (2 * k + 1) (oddRoseSector k (oddRoseEdgeEquiv k A hA d.1))
      else bouquetEnd (2 * k + 1) (oddRoseSector k (oddRoseEdgeEquiv k A hA d.1)) := by
  rcases d with ⟨i, b⟩
  cases b
  · change tangentAngle (-(((oddRoseImmersedLoop k A hA).pieceArc i).vel 1).1,
      -(((oddRoseImmersedLoop k A hA).pieceArc i).vel 1).2) = _
    rw [(oddRose_pieceArc_pos_vel k A hA i 1).2]
    exact petalArc_angle_one_neg (by omega) _ _
  · change tangentAngle (((oddRoseImmersedLoop k A hA).pieceArc i).vel 0) = _
    rw [(oddRose_pieceArc_pos_vel k A hA i 0).2]
    exact petalArc_angle_zero (by omega) _ _

/-- Unique vertex `(0, 0)` of `oddRoseImmersedLoop k A hA`. -/
def oddRoseVertex0 (k : ℕ) (A : Fin (2 * k + 1) → ℝ) (hA : ∀ j, 0 < A j) :
    (oddRoseImmersedLoop k A hA).Vertex :=
  (oddRoseImmersedLoop k A hA).vertexOfKnot ⟨0, (oddRoseImmersedLoop k A hA).numPieces_pos⟩

private lemma oddRose_vertex_eq (k : ℕ) (A : Fin (2 * k + 1) → ℝ) (hA : ∀ j, 0 < A j)
    (v : (oddRoseImmersedLoop k A hA).Vertex) : v = oddRoseVertex0 k A hA := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp v.2
  rw [oddRose_pos_knotStart k A hA i] at hi
  apply Subtype.ext
  exact hi.symm.trans (oddRose_pos_knotStart k A hA _).symm

/-- Angle-sorted dart list around `(0, 0)` for `oddRoseImmersedLoop k A hA`. -/
private def oddRoseDartAt (k : ℕ) (A : Fin (2 * k + 1) → ℝ) (hA : ∀ j, 0 < A j)
    (r : Fin (2 * (2 * k + 1))) : (oddRoseImmersedLoop k A hA).Edge × Bool :=
  let sector : Fin (2 * k + 1) := ⟨r.1 / 2, by omega⟩
  ((oddRoseEdgeEquiv k A hA).symm ((oddRoseSectorEquiv k).symm sector), decide (r.1 % 2 = 0))

private def oddRoseDartList (k : ℕ) (A : Fin (2 * k + 1) → ℝ) (hA : ∀ j, 0 < A j) :
    List ((oddRoseImmersedLoop k A hA).Edge × Bool) :=
  (List.finRange (2 * (2 * k + 1))).map (oddRoseDartAt k A hA)

private lemma oddRose_fiberList (k : ℕ) (A : Fin (2 * k + 1) → ℝ) (hA : ∀ j, 0 < A j) :
    (oddRoseImmersedLoop k A hA).toPlaneGraph.fiberList (oddRoseVertex0 k A hA) =
      oddRoseDartList k A hA := by
  let G := (oddRoseImmersedLoop k A hA).toPlaneGraph
  refine list_eq_of_pairwise_lt (f := G.dartAngle) (G.fiberList_pairwise_lt _) ?_ ?_
  · rw [oddRoseDartList, List.pairwise_map]
    refine List.pairwise_iff_getElem.mpr fun a b ha hb hab => ?_
    simp only [List.length_finRange] at ha hb
    rw [oddRose_dartAngle k A hA, oddRose_dartAngle k A hA]
    have ha_eq : (List.finRange (2 * (2 * k + 1)))[a]'(by simp; exact ha) = ⟨a, ha⟩ := by
      apply Fin.ext; simp
    have hb_eq : (List.finRange (2 * (2 * k + 1)))[b]'(by simp; exact hb) = ⟨b, hb⟩ := by
      apply Fin.ext; simp
    rw [ha_eq, hb_eq]
    dsimp only [oddRoseDartAt]
    simp only [Equiv.apply_symm_apply]
    change (if decide (a % 2 = 0) = true then bouquetStart (2 * k + 1) ((oddRoseSectorEquiv k) ((oddRoseSectorEquiv k).symm ⟨a / 2, _⟩))
      else bouquetEnd (2 * k + 1) ((oddRoseSectorEquiv k) ((oddRoseSectorEquiv k).symm ⟨a / 2, _⟩))) <
      (if decide (b % 2 = 0) = true then bouquetStart (2 * k + 1) ((oddRoseSectorEquiv k) ((oddRoseSectorEquiv k).symm ⟨b / 2, _⟩))
      else bouquetEnd (2 * k + 1) ((oddRoseSectorEquiv k) ((oddRoseSectorEquiv k).symm ⟨b / 2, _⟩)))
    simp only [Equiv.apply_symm_apply]
    by_cases hdiv : a / 2 = b / 2
    · have ha0 : a % 2 = 0 := by omega
      have hb1 : b % 2 = 1 := by omega
      simp only [ha0, hb1, decide_true, ↓reduceIte, Nat.one_ne_zero, decide_false, Bool.false_eq_true]
      have hfin : (⟨a / 2, by omega⟩ : Fin (2 * k + 1)) = ⟨b / 2, by omega⟩ := Fin.ext hdiv
      rw [hfin]; exact bouquetStart_lt_bouquetEnd (by omega) _
    · have hlt_fin : (⟨a / 2, by omega⟩ : Fin (2 * k + 1)) < ⟨b / 2, by omega⟩ := by
        change a / 2 < b / 2; omega
      have hgap := bouquetEnd_lt_bouquetStart_of_lt (by omega) hlt_fin
      have h1 := bouquetStart_lt_bouquetEnd (by omega) (⟨a / 2, by omega⟩ : Fin (2 * k + 1))
      have h2 := bouquetStart_lt_bouquetEnd (by omega) (⟨b / 2, by omega⟩ : Fin (2 * k + 1))
      by_cases ha0 : a % 2 = 0 <;> by_cases hb0 : b % 2 = 0 <;>
        simp only [ha0, hb0, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;>
        linarith
  · intro ⟨i, b⟩
    rw [G.mem_fiberList_iff]
    refine ⟨fun _ => ?_, fun _ => oddRose_vertex_eq k A hA _⟩
    rw [oddRoseDartList, List.mem_map]
    let j := oddRoseSector k (oddRoseEdgeEquiv k A hA i)
    cases b
    · refine ⟨⟨2 * j.1 + 1, by omega⟩, List.mem_finRange _, ?_⟩
      apply Prod.ext
      · dsimp only [oddRoseDartAt]
        have hdiv : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin (2 * k + 1)) = j := Fin.ext (by dsimp only; omega)
        rw [hdiv]
        change (oddRoseEdgeEquiv k A hA).symm ((oddRoseSectorEquiv k).symm (oddRoseSectorEquiv k (oddRoseEdgeEquiv k A hA i))) = i
        simp
      · dsimp only [oddRoseDartAt]; simp [Nat.add_mod]
    · refine ⟨⟨2 * j.1, by omega⟩, List.mem_finRange _, ?_⟩
      apply Prod.ext
      · dsimp only [oddRoseDartAt]
        have hdiv : (⟨(2 * j.1) / 2, by omega⟩ : Fin (2 * k + 1)) = j := Fin.ext (by dsimp only; omega)
        rw [hdiv]
        change (oddRoseEdgeEquiv k A hA).symm ((oddRoseSectorEquiv k).symm (oddRoseSectorEquiv k (oddRoseEdgeEquiv k A hA i))) = i
        simp
      · dsimp only [oddRoseDartAt]; simp

/-- Predecessor edge in sector order (`j ↦ (j + m - 1) % m`). -/
private def oddRosePrevSectorEdge (k : ℕ) (A : Fin (2 * k + 1) → ℝ) (hA : ∀ j, 0 < A j)
    (i : (oddRoseImmersedLoop k A hA).Edge) : (oddRoseImmersedLoop k A hA).Edge :=
  let m := 2 * k + 1
  let j := oddRoseSector k (oddRoseEdgeEquiv k A hA i)
  let jPrev : Fin m := ⟨(j.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
  (oddRoseEdgeEquiv k A hA).symm ((oddRoseSectorEquiv k).symm jPrev)

lemma oddRose_φ (k : ℕ) (A : Fin (2 * k + 1) → ℝ) (hA : ∀ j, 0 < A j) :
    (∀ i : (oddRoseImmersedLoop k A hA).Edge,
      (oddRoseImmersedLoop k A hA).toPlaneGraph.φ (i, true) = (i, true)) ∧
    (∀ i : (oddRoseImmersedLoop k A hA).Edge,
      (oddRoseImmersedLoop k A hA).toPlaneGraph.φ (i, false) =
        (oddRosePrevSectorEdge k A hA i, false)) := by
  let G := (oddRoseImmersedLoop k A hA).toPlaneGraph
  let m := 2 * k + 1
  have hnd : (oddRoseDartList k A hA).Nodup := by
    rw [← oddRose_fiberList k A hA]; exact G.fiberList_nodup _
  have hlen : (oddRoseDartList k A hA).length = 2 * m := by simp [oddRoseDartList, m]
  have hget : ∀ (r : ℕ) (hr : r < 2 * m),
      (oddRoseDartList k A hA)[r]'(by omega) = oddRoseDartAt k A hA ⟨r, hr⟩ := fun r hr => by
    simp [oddRoseDartList]
  have hσ_true : ∀ i : (oddRoseImmersedLoop k A hA).Edge, G.σ_ccw (i, true) = (i, false) := fun i => by
    change cycleOfList (G.fiberList (G.dartVertex (i, true))) (i, true) = (i, false)
    rw [oddRose_vertex_eq k A hA (G.dartVertex (i, true)), oddRose_fiberList k A hA]
    let j := oddRoseSector k (oddRoseEdgeEquiv k A hA i)
    have hidx : (oddRoseDartList k A hA)[2 * j.1]'(by omega) = (i, true) := by
      rw [hget (2 * j.1) (by omega)]
      apply Prod.ext
      · dsimp only [oddRoseDartAt]
        have hdiv : (⟨(2 * j.1) / 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
        rw [hdiv]
        change (oddRoseEdgeEquiv k A hA).symm ((oddRoseSectorEquiv k).symm (oddRoseSectorEquiv k (oddRoseEdgeEquiv k A hA i))) = i
        simp
      · simp [oddRoseDartAt]
    rw [← hidx, cycleOfList_getElem hnd (2 * j.1) (by omega)]
    have hmod : (2 * j.1 + 1) % (oddRoseDartList k A hA).length = 2 * j.1 + 1 := by
      rw [hlen, Nat.mod_eq_of_lt (by omega)]
    simp only [hmod]
    rw [hget (2 * j.1 + 1) (by omega)]
    apply Prod.ext
    · dsimp only [oddRoseDartAt]
      have hdiv : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
      rw [hdiv]
      change (oddRoseEdgeEquiv k A hA).symm ((oddRoseSectorEquiv k).symm (oddRoseSectorEquiv k (oddRoseEdgeEquiv k A hA i))) = i
      simp
    · simp [oddRoseDartAt, Nat.add_mod]
  have hσ_false : ∀ i : (oddRoseImmersedLoop k A hA).Edge,
      G.σ_ccw (oddRosePrevSectorEdge k A hA i, false) = (i, true) := fun i => by
    change cycleOfList (G.fiberList (G.dartVertex _)) _ = (i, true)
    rw [oddRose_vertex_eq k A hA (G.dartVertex _), oddRose_fiberList k A hA]
    let j := oddRoseSector k (oddRoseEdgeEquiv k A hA i)
    let jPrev : Fin m := ⟨(j.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    have hidx : (oddRoseDartList k A hA)[2 * jPrev.1 + 1]'(by omega) =
        (oddRosePrevSectorEdge k A hA i, false) := by
      rw [hget (2 * jPrev.1 + 1) (by omega)]
      apply Prod.ext
      · dsimp only [oddRoseDartAt, oddRosePrevSectorEdge]
        have hdiv : (⟨(2 * jPrev.1 + 1) / 2, by omega⟩ : Fin m) = jPrev := Fin.ext (by dsimp only; omega)
        rw [hdiv]
      · simp [oddRoseDartAt, Nat.add_mod]
    rw [← hidx, cycleOfList_getElem hnd (2 * jPrev.1 + 1) (by omega)]
    have hsucc : (jPrev.1 + 1) % m = j.1 := by
      dsimp only [jPrev]
      by_cases h0 : j.1 = 0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
          show m - 1 + 1 = m by omega, Nat.mod_self]
      · rw [show j.1 + m - 1 = (j.1 - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : j.1 - 1 < m), show j.1 - 1 + 1 = j.1 by omega,
          Nat.mod_eq_of_lt j.isLt]
    have hmod : (2 * jPrev.1 + 1 + 1) % (oddRoseDartList k A hA).length = 2 * j.1 := by
      rw [hlen, ← hsucc]
      by_cases hlast : jPrev.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hlast, Nat.mod_eq_of_lt (by omega)]; omega
      · have heq : jPrev.1 + 1 = m := by omega
        rw [heq, Nat.mod_self, mul_zero, show 2 * jPrev.1 + 1 + 1 = 2 * m by omega, Nat.mod_self]
    simp only [hmod]
    rw [hget (2 * j.1) (by omega)]
    apply Prod.ext
    · dsimp only [oddRoseDartAt]
      have hdiv : (⟨(2 * j.1) / 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
      rw [hdiv]
      change (oddRoseEdgeEquiv k A hA).symm ((oddRoseSectorEquiv k).symm (oddRoseSectorEquiv k (oddRoseEdgeEquiv k A hA i))) = i
      simp
    · simp [oddRoseDartAt]
  constructor
  · intro i
    change G.σ (i, false) = (i, true)
    rw [EmbeddedPiecewiseC1Graph.σ, Equiv.Perm.inv_eq_iff_eq]; exact (hσ_true i).symm
  · intro i
    change G.σ (i, true) = (oddRosePrevSectorEdge k A hA i, false)
    rw [EmbeddedPiecewiseC1Graph.σ, Equiv.Perm.inv_eq_iff_eq]; exact (hσ_false i).symm

private lemma oddRose_φ_pow_false (k : ℕ) (A : Fin (2 * k + 1) → ℝ) (hA : ∀ j, 0 < A j)
    (i : (oddRoseImmersedLoop k A hA).Edge) (n : ℕ) :
    let m := 2 * k + 1
    let j := oddRoseSector k (oddRoseEdgeEquiv k A hA i)
    let jn : Fin m := ⟨(j.1 + n * (m - 1)) % m, Nat.mod_lt _ (by omega)⟩
    ((oddRoseImmersedLoop k A hA).toPlaneGraph.φ ^ n) (i, false) =
      ((oddRoseEdgeEquiv k A hA).symm ((oddRoseSectorEquiv k).symm jn), false) := by
  induction n with
  | zero =>
    dsimp only
    refine Prod.ext ?_ rfl
    have h0 : (⟨((oddRoseSector k (oddRoseEdgeEquiv k A hA i)).1 + 0 * (2 * k + 1 - 1)) % (2 * k + 1),
        Nat.mod_lt _ (by omega)⟩ : Fin (2 * k + 1)) = oddRoseSector k (oddRoseEdgeEquiv k A hA i) :=
      Fin.ext (by simp [Nat.mod_eq_of_lt (oddRoseSector k _).isLt])
    rw [h0]
    change i = (oddRoseEdgeEquiv k A hA).symm ((oddRoseSectorEquiv k).symm (oddRoseSectorEquiv k (oddRoseEdgeEquiv k A hA i)))
    simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, (oddRose_φ k A hA).2]
    refine Prod.ext ?_ rfl
    dsimp only [oddRosePrevSectorEdge]
    congr 2
    apply Fin.ext
    dsimp only
    change ((oddRoseSectorEquiv k ((oddRoseSectorEquiv k).symm _)).1 + (2 * k + 1) - 1) % (2 * k + 1) = _
    rw [Equiv.apply_symm_apply]
    dsimp only
    have hm : 1 ≤ 2 * k + 1 := by omega
    have h1 : ((oddRoseSector k (oddRoseEdgeEquiv k A hA i)).1 + n * (2 * k + 1 - 1)) % (2 * k + 1) +
        (2 * k + 1) - 1 =
        ((oddRoseSector k (oddRoseEdgeEquiv k A hA i)).1 + n * (2 * k + 1 - 1)) % (2 * k + 1) +
        (2 * k + 1 - 1) := by omega
    rw [h1, Nat.mod_add_mod]
    congr 1; ring

lemma oddRose_card_face (k : ℕ) (A : Fin (2 * k + 1) → ℝ) (hA : ∀ j, 0 < A j) :
    Nat.card (oddRoseImmersedLoop k A hA).toPlaneGraph.Face = 2 * k + 2 := by
  let G := (oddRoseImmersedLoop k A hA).toPlaneGraph
  let m := 2 * k + 1
  let label : (oddRoseImmersedLoop k A hA).Edge × Bool → Fin (m + 1) := fun d =>
    if d.2 then ⟨d.1.1, by have := d.1.isLt; have := oddRose_numPieces k A hA; omega⟩ else ⟨m, by omega⟩
  rw [natCard_permOrbit_of_label G.φ label
    (fun r => by
      by_cases hr : r.1 < m
      · exact ⟨(⟨r.1, by rw [oddRose_numPieces]; exact hr⟩, true), by simp [label]⟩
      · have heq : r.1 = m := by omega
        exact ⟨(⟨0, (oddRoseImmersedLoop k A hA).numPieces_pos⟩, false), by apply Fin.ext; simp [label, heq]⟩)
    (fun ⟨i, b⟩ => by
      cases b
      · rw [(oddRose_φ k A hA).2]; simp [label]
      · rw [(oddRose_φ k A hA).1])
    (fun ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h => by
      cases b₁ <;> cases b₂
      · set j₁ := oddRoseSector k (oddRoseEdgeEquiv k A hA i₁)
        set j₂ := oddRoseSector k (oddRoseEdgeEquiv k A hA i₂)
        refine ⟨(j₁.1 + m - j₂.1) % m, ?_⟩
        rw [oddRose_φ_pow_false k A hA]
        refine Prod.ext ?_ rfl
        have hcong : (⟨(j₁.1 + ((j₁.1 + m - j₂.1) % m) * (m - 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j₂ := by
          apply Fin.ext; dsimp only
          zify [show 0 ≤ m by omega, show j₂.1 ≤ j₁.1 + m by omega, show 1 ≤ m by omega]
          have hmod : (((j₁.1 : ℤ) + (m : ℤ) - (j₂.1 : ℤ)) % (m : ℤ)) ≡
              (j₁.1 : ℤ) - (j₂.1 : ℤ) [ZMOD (m : ℤ)] := by
            rw [Int.ModEq, Int.emod_emod, show (j₁.1 : ℤ) + (m : ℤ) - (j₂.1 : ℤ) =
              ((j₁.1 : ℤ) - (j₂.1 : ℤ)) + (m : ℤ) by ring, Int.add_emod_right]
          have hmul : ((j₁.1 : ℤ) + (((j₁.1 : ℤ) + (m : ℤ) - (j₂.1 : ℤ)) % (m : ℤ)) * ((m : ℤ) - 1)) ≡
              (j₂.1 : ℤ) [ZMOD (m : ℤ)] := by
            refine (hmod.mul_right ((m : ℤ) - 1)).add_left (j₁.1 : ℤ) |>.trans ?_
            rw [Int.ModEq]
            have hrew : (j₁.1 : ℤ) + ((j₁.1 : ℤ) - (j₂.1 : ℤ)) * ((m : ℤ) - 1) =
                (j₂.1 : ℤ) + ((j₁.1 : ℤ) - (j₂.1 : ℤ)) * (m : ℤ) := by ring
            rw [hrew, Int.add_mul_emod_self_right]
          rw [Int.ModEq] at hmul
          rw [hmul, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [hcong]
        change (oddRoseEdgeEquiv k A hA).symm ((oddRoseSectorEquiv k).symm (oddRoseSectorEquiv k (oddRoseEdgeEquiv k A hA i₂))) = i₂
        simp
      · exfalso; simp only [label, Bool.false_eq_true, ↓reduceIte] at h
        have := congrArg Fin.val h; dsimp only at this
        have := i₂.isLt; have := oddRose_numPieces k A hA; omega
      · exfalso; simp only [label, Bool.false_eq_true, ↓reduceIte] at h
        have := congrArg Fin.val h; dsimp only at this
        have := i₁.isLt; have := oddRose_numPieces k A hA; omega
      · simp only [label, ↓reduceIte] at h
        have hi : i₁ = i₂ := Fin.ext (by simpa using congrArg Fin.val h)
        subst hi; exact ⟨0, rfl⟩)]
  simp [m]

lemma oddRose_faceSignedArea (k : ℕ) (A : Fin (2 * k + 1) → ℝ) (hA : ∀ j, 0 < A j)
    (i : (oddRoseImmersedLoop k A hA).Edge) :
    (oddRoseImmersedLoop k A hA).toPlaneGraph.faceSignedArea
      (permOrbitMk (oddRoseImmersedLoop k A hA).toPlaneGraph.φ (i, true)) =
      A (oddRoseSector k (oddRoseEdgeEquiv k A hA i)) := by
  classical
  let G := (oddRoseImmersedLoop k A hA).toPlaneGraph
  unfold EmbeddedPiecewiseC1Graph.faceSignedArea
  have hfilt : Finset.univ.filter (fun d' : (oddRoseImmersedLoop k A hA).Edge × Bool =>
      permOrbitMk G.φ d' = permOrbitMk G.φ (i, true)) = {(i, true)} := by
    ext d'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      permOrbitMk_eq_iff]
    constructor
    · intro hreach
      rcases permReach_symm G.φ hreach with ⟨n, hn⟩
      have hfix : ∀ r : ℕ, (G.φ ^ r) (i, true) = (i, true) := fun r => by
        induction r with
        | zero => rfl
        | succ r ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, (oddRose_φ k A hA).1 i]
      rw [hfix n] at hn; exact hn.symm
    · intro heq; subst heq; exact ⟨0, rfl⟩
  rw [hfilt, Finset.sum_singleton]
  change arcGreenIntegral ((oddRoseImmersedLoop k A hA).pieceArc i) = _
  have heq_int : arcGreenIntegral ((oddRoseImmersedLoop k A hA).pieceArc i) =
      arcGreenIntegral (petalArc (2 * k + 1) (by omega)
        (oddRoseSector k (oddRoseEdgeEquiv k A hA i))
        (A (oddRoseSector k (oddRoseEdgeEquiv k A hA i)))
        (hA (oddRoseSector k (oddRoseEdgeEquiv k A hA i)))) := by
    unfold arcGreenIntegral; congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [(oddRose_pieceArc_pos_vel k A hA i s).1, (oddRose_pieceArc_pos_vel k A hA i s).2]
  rw [heq_int, arcGreenIntegral_petalArc]

/-- **Automatic Planar Map for Every Odd `(2k + 1)`-Petal Immersed Rose Loop:**
proves `V = 1, E = 2k + 1, F = 2k + 2` (`1 - (2k + 1) + (2k + 2) = 2`) and strict positivity of
every bounded petal face area directly from `γ := oddRoseImmersedLoop k A hA`. -/
def oddRosePlanarMap (k : ℕ) (A : Fin (2 * k + 1) → ℝ) (hA : ∀ j, 0 < A j) :
    PlanarPiecewiseC1Map (oddRoseImmersedLoop k A hA).Vertex (oddRoseImmersedLoop k A hA).Edge where
  toEmbeddedPiecewiseC1Graph := (oddRoseImmersedLoop k A hA).toPlaneGraph
  euler_planar := by
    have hE : Fintype.card (oddRoseImmersedLoop k A hA).Edge = 2 * k + 1 := by
      rw [Fintype.card_fin, oddRose_numPieces k A hA]
    rw [oddRose_card_vertex k A hA, hE, oddRose_card_face k A hA]
    push_cast; ring
  outerFace := permOrbitMk (oddRoseImmersedLoop k A hA).toPlaneGraph.φ
    (⟨0, (oddRoseImmersedLoop k A hA).numPieces_pos⟩, false)
  boundedFace_area_pos := by
    intro f hf
    let G := (oddRoseImmersedLoop k A hA).toPlaneGraph
    obtain ⟨⟨i, b⟩, rfl⟩ := permOrbitMk_surjective G.φ f
    cases b
    · exfalso; apply hf
      rw [permOrbitMk_eq_iff]
      set j := oddRoseSector k (oddRoseEdgeEquiv k A hA i)
      refine ⟨j.1, ?_⟩
      rw [oddRose_φ_pow_false k A hA]
      refine Prod.ext ?_ rfl
      have h0 : (⟨(j.1 + j.1 * (2 * k + 1 - 1)) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k + 1)) =
          oddRoseSector k (oddRoseEdgeEquiv k A hA ⟨0, (oddRoseImmersedLoop k A hA).numPieces_pos⟩) := by
        apply Fin.ext
        dsimp only
        have hrew : j.1 + j.1 * (2 * k + 1 - 1) = j.1 * (2 * k + 1) := by
          have hsub : 2 * k + 1 - 1 = 2 * k := rfl
          rw [hsub]; ring
        rw [hrew, Nat.mul_mod_left]; simp [oddRoseSector, oddRoseEdgeEquiv]
      rw [h0]
      change (oddRoseEdgeEquiv k A hA).symm ((oddRoseSectorEquiv k).symm (oddRoseSectorEquiv k (oddRoseEdgeEquiv k A hA _))) = _
      simp
    · rw [oddRose_faceSignedArea k A hA i]; exact hA _

/-- **Automatic Polar `FaceEnclosure` for Petal `i` of `oddRoseImmersedLoop k A hA`.** -/
def oddRoseFaceEnclosure (k : ℕ) (A : Fin (2 * k + 1) → ℝ) (hA : ∀ j, 0 < A j)
    (i : (oddRoseImmersedLoop k A hA).Edge) :
    (oddRoseImmersedLoop k A hA).toPlaneGraph.FaceEnclosure
      (permOrbitMk (oddRoseImmersedLoop k A hA).toPlaneGraph.φ (i, true)) where
  region := petalRegion (2 * k + 1) (oddRoseSector k (oddRoseEdgeEquiv k A hA i))
    (A (oddRoseSector k (oddRoseEdgeEquiv k A hA i)))
  isOpen := isOpen_petalRegion (by omega) _ _
  frontier_eq := by
    rw [frontier_petalRegion (by omega) _ (hA _)]
    ext p
    simp only [Set.mem_ofPred_eq, EmbeddedPiecewiseC1Graph.faceBoundaryImage]
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨(i, true), rfl, s, hs, ?_⟩
      exact (oddRose_pieceArc_pos_vel k A hA i s).1
    · rintro ⟨d, hd, s, hs, rfl⟩
      have hd_eq : d = (i, true) := by
        rcases permReach_symm _ ((permOrbitMk_eq_iff _).mp hd) with ⟨n, hn⟩
        have hfix : ∀ r : ℕ, ((oddRoseImmersedLoop k A hA).toPlaneGraph.φ ^ r) (i, true) = (i, true) :=
          fun r => Nat.rec rfl (fun _ ih => by rw [pow_succ', Equiv.Perm.mul_apply, ih, (oddRose_φ k A hA).1 i]) r
        rw [hfix n] at hn; exact hn.symm
      subst hd_eq
      exact ⟨s, hs, (oddRose_pieceArc_pos_vel k A hA i s).1.symm⟩
  area_eq := by
    rw [volume_petalRegion (by omega) _ (hA _), oddRose_faceSignedArea k A hA i]

/-- **Family 2B Headline Theorem — Corner-Free Odd `(2k + 1)`-Petal Immersed Rose Loops:**
for EVERY `k : ℕ` and EVERY positive area vector `A : Fin (2k + 1) → ℝ`, proves automatically from
`γ := oddRoseImmersedLoop k A hA`:
- `2k + 1` pairwise-disjoint open polar `FaceEnclosure`s with `volume Ω_i = ENNReal.ofReal (A (s i))`;
- exact `U(N)` and `SU(N)` large-`N` master-field limit `⟨W_γ⟩_N → exp(-(∑ j, A j) / 2)`. -/
theorem oddRose_masterField_limit (k : ℕ) (A : Fin (2 * k + 1) → ℝ) (hA : ∀ j, 0 < A j) :
    let γ := oddRoseImmersedLoop k A hA
    let P := oddRosePlanarMap k A hA
    (∀ i₁ i₂ : γ.Edge, i₁ ≠ i₂ →
      Disjoint (oddRoseFaceEnclosure k A hA i₁).region (oddRoseFaceEnclosure k A hA i₂).region) ∧
    (∀ i : γ.Edge, volume (oddRoseFaceEnclosure k A hA i).region =
      ENNReal.ofReal (A (oddRoseSector k (oddRoseEdgeEquiv k A hA i)))) ∧
    P.masterField γ.canonicalWalk = Real.exp (-(∑ j : Fin (2 * k + 1), A j) / 2) ∧
    Tendsto (fun N : ℕ => P.uNLoopExpect N [γ.canonicalWalk]) atTop
      (nhds (Real.exp (-(∑ j : Fin (2 * k + 1), A j) / 2) : ℂ)) ∧
    Tendsto (fun N : ℕ => if h2 : 2 ≤ N then P.suNLoopExpect N h2 [γ.canonicalWalk] else 0) atTop
      (nhds (Real.exp (-(∑ j : Fin (2 * k + 1), A j) / 2) : ℂ)) := by
  classical
  intro γ P
  let G := γ.toPlaneGraph
  let M := P.toCombinatorialPlanarMap
  let Γ := P.toPlanarGraph
  have hfix : ∀ i : γ.Edge, ∀ r : ℕ, (G.φ ^ r) (i, true) = (i, true) := fun i r =>
    Nat.rec rfl (fun _ ih => by rw [pow_succ', Equiv.Perm.mul_apply, ih, (oddRose_φ k A hA).1 i]) r
  have hne_out : ∀ i : γ.Edge, permOrbitMk G.φ (i, true) ≠ P.outerFace := fun i h => by
    rcases (permOrbitMk_eq_iff _).mp h with ⟨n, hn⟩
    rw [hfix i n] at hn; simp at hn
  let fIdx : γ.Edge → Fin (M.numFaces - 1) := fun i =>
    M.boundedFaceEquiv.symm ⟨permOrbitMk G.φ (i, true), hne_out i⟩
  have hfIdx_face : ∀ i : γ.Edge, (M.peeledFace (fIdx i)).1 = permOrbitMk G.φ (i, true) := fun i =>
    congrArg Subtype.val (M.boundedFaceEquiv.apply_symm_apply _)
  have hfIdx_inj : Function.Injective fIdx := fun i₁ i₂ h => by
    have h1 : permOrbitMk G.φ (i₁, true) = permOrbitMk G.φ (i₂, true) := by
      rw [← hfIdx_face i₁, h, hfIdx_face i₂]
    rcases (permOrbitMk_eq_iff _).mp h1 with ⟨n, hn⟩
    rw [hfix i₁ n] at hn; exact congrArg Prod.fst hn
  have hstep : ∀ i : γ.Edge, Γ.loopToFaceWord [M.dartToFinStep (i, true)] = [(fIdx i, true)] :=
    fun i => single_dart_face_word P (fIdx i) (i, true) ((oddRose_φ k A hA).1 i) (hfIdx_face i)
  have hword_gen : ∀ L : List γ.Edge,
      Γ.loopToFaceWord (P.cycleToFinWalk (L.map fun i => (i, true))) =
        L.map fun i => (fIdx i, true) := fun L => by
    induction L with
    | nil => rfl
    | cons i rest ih =>
      change Γ.loopToFaceWord ([M.dartToFinStep (i, true)] ++
        P.cycleToFinWalk (rest.map fun r => (r, true))) = _
      rw [Γ.loopToFaceWord_append, hstep i, ih]; rfl
  have hword : Γ.loopToFaceWord (P.cycleToFinWalk γ.canonicalWalk) =
      (List.finRange γ.numPieces).map fun i => (fIdx i, true) := hword_gen _
  have harea : ∀ i : γ.Edge, Γ.area (fIdx i) = A (oddRoseSector k (oddRoseEdgeEquiv k A hA i)) := fun i => by
    change G.faceSignedArea (M.peeledFace (fIdx i)).1 = _
    rw [hfIdx_face i, oddRose_faceSignedArea k A hA i]
  have hno_rep : ∀ p q : Fin (((List.finRange γ.numPieces).map fun i => (fIdx i, true)).length),
      p < q → (((List.finRange γ.numPieces).map fun i => (fIdx i, true))[p]).1 ≠
        (((List.finRange γ.numPieces).map fun i => (fIdx i, true))[q]).1 := by
    intro p q hpq heq
    have hp_lt : p.1 < γ.numPieces := by simpa using p.isLt
    have hq_lt : q.1 < γ.numPieces := by simpa using q.isLt
    have hp_el : (((List.finRange γ.numPieces).map fun i => (fIdx i, true))[p]).1 = fIdx ⟨p.1, hp_lt⟩ := by
      simp [List.getElem_finRange]
    have hq_el : (((List.finRange γ.numPieces).map fun i => (fIdx i, true))[q]).1 = fIdx ⟨q.1, hq_lt⟩ := by
      simp [List.getElem_finRange]
    rw [hp_el, hq_el] at heq
    have : p.1 = q.1 := by simpa using congrArg Fin.val (hfIdx_inj heq)
    exact (ne_of_lt hpq) (Fin.ext this)
  have hsum_area : wordArea ((List.finRange γ.numPieces).map fun i => (fIdx i, true)) Γ.area =
      ∑ j : Fin (2 * k + 1), A j := by
    unfold wordArea
    rw [List.map_map]
    have hcomp : ((fun l : Fin (M.numFaces - 1) × Bool => Γ.area l.1) ∘
        fun i : γ.Edge => (fIdx i, true)) =
        fun i => A ((oddRoseSectorEquiv k) (oddRoseEdgeEquiv k A hA i)) := funext harea
    rw [hcomp, ← (Fin.sum_univ_def (fun i : γ.Edge => A ((oddRoseSectorEquiv k) (oddRoseEdgeEquiv k A hA i))))]
    exact Fintype.sum_equiv ((oddRoseEdgeEquiv k A hA).trans (oddRoseSectorEquiv k)) _ A (fun _ => rfl)
  have hmf : P.masterField γ.canonicalWalk = Real.exp (-(∑ j : Fin (2 * k + 1), A j) / 2) := by
    unfold PlanarPiecewiseC1Map.masterField
    change levyMasterField (Γ.loopToFaceWord (P.cycleToFinWalk γ.canonicalWalk)) Γ.area = _
    rw [hword, levyMasterField_no_repeat _ _ hno_rep, hsum_area]
  have hlim := (P.driver_reduction_and_levy_factorization [γ.canonicalWalk]
    (fun c hc => by
      rw [List.mem_singleton.mp hc]
      exact ⟨_, γ.canonicalWalk_isClosedCycle⟩)).2.2
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hmf] at hlim
  refine ⟨fun i₁ i₂ hne => petalRegion_disjoint (by omega) (fun hs =>
      hne ((oddRoseEdgeEquiv k A hA).injective ((oddRoseSectorEquiv k).injective hs))) _ _,
    fun i => volume_petalRegion (by omega) _ (hA _), hmf, hlim.1, hlim.2⟩

/-- Concrete `m = 3` (`k = 1`) corner-free three-leaf clover immersed loop witness with arbitrary
petal areas `A₀, A₁, A₂ > 0`, `V = 1, E = 3, F = 4`, `3` pairwise-disjoint polar `FaceEnclosure`s,
and `U(N)`/`SU(N)` large-`N` limit `exp(-(A₀ + A₁ + A₂) / 2)`. -/
theorem oddRose3_clover_witness {A₀ A₁ A₂ : ℝ} (h0 : 0 < A₀) (h1 : 0 < A₁) (h2 : 0 < A₂) :
    let A : Fin 3 → ℝ := ![A₀, A₁, A₂]
    have hA : ∀ j : Fin 3, 0 < A j := fun j => by fin_cases j <;> assumption
    let γ := oddRoseImmersedLoop 1 A hA
    let P := oddRosePlanarMap 1 A hA
    P.masterField γ.canonicalWalk = Real.exp (-(A₀ + A₁ + A₂) / 2) ∧
    Tendsto (fun N : ℕ => P.uNLoopExpect N [γ.canonicalWalk]) atTop
      (nhds (Real.exp (-(A₀ + A₁ + A₂) / 2) : ℂ)) ∧
    Tendsto (fun N : ℕ => if h2 : 2 ≤ N then P.suNLoopExpect N h2 [γ.canonicalWalk] else 0) atTop
      (nhds (Real.exp (-(A₀ + A₁ + A₂) / 2) : ℂ)) := by
  intro A hA γ P
  obtain ⟨_, _, hmf, hu, hsu⟩ := oddRose_masterField_limit 1 A hA
  have hsum : ∑ j : Fin 3, A j = A₀ + A₁ + A₂ := by
    rw [Fin.sum_univ_three]; simp [A]
  rw [hsum] at hmf hu hsu
  exact ⟨hmf, hu, hsu⟩

end

end SymmetryPhysics.YangMills2D.PiecewiseC1GeneralPlanarity
