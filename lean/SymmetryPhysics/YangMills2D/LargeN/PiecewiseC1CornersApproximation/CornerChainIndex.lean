/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1CornersApproximation.InscribedCornerPolygon
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1CornersApproximation.PiecewiseC1PlaneGraph

/-!
# Fine-Partition Data, Piece-Local Arc Index Bounds, and Crossing Rotation Match

Packages the output of `exists_inscribedPolygon_generic` into `FinePartitionData γ part hcert`,
establishes exact sub-segment multiplicities (`numSub_crSeg`, `numSub_uncrossed`), piece-local
arc index bounds (`loIdx`, `hiIdx`, `seg_uncrossed_of_strict_between`), and exact 4-cycle crossing
rotation compatibility `D.crossing_σ_match` at every crossing vertex `v : Fin γ.crossings.length`.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation

open scoped BigOperators Real
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
open SymmetryPhysics.YangMills2D.CurvedC1Approximation

noncomputable section

open Classical

namespace GenericPiecewiseC1Loop

/-- Packaged certificate for a fine admissible corner-preserving inscribed polygon
`P := γ.inscribedPolygon part hcert` produced by `exists_inscribedPolygon_generic`. -/
structure FinePartitionData (γ : GenericPiecewiseC1Loop)
    (part : CornerPreservingPartition γ.numPieces)
    (hcert : γ.InscribedGenericCert part) where
  hseg_inj : ∀ p₁ ∈ γ.crossingParams, ∀ p₂ ∈ γ.crossingParams,
    γ.crossingSegIdx part p₁ = γ.crossingSegIdx part p₂ → p₁ = p₂
  hnot_corner : ∀ p ∈ γ.crossingParams,
    let q := part.vertexEquiv.symm (γ.crossingSegIdx part p)
    q.1 = p.1 ∧ 0 < q.2.1 ∧ q.2.1 + 1 < part.subCount p.1
  hcr_iff : ∀ i j : Fin part.totalVertices,
    (γ.inscribedPolygon part hcert).Crosses i j ↔
      ∃ c ∈ γ.crossings,
        (i = γ.crossingSegIdx part c.1 ∧ j = γ.crossingSegIdx part c.2) ∨
        (i = γ.crossingSegIdx part c.2 ∧ j = γ.crossingSegIdx part c.1)
  hsign : ∀ c ∈ γ.crossings,
    0 < cross2 (γ.pieceVel c.1.1 c.1.2) (γ.pieceVel c.2.1 c.2.2) *
      cross2 ((γ.inscribedPolygon part hcert).segVec (γ.crossingSegIdx part c.1))
             ((γ.inscribedPolygon part hcert).segVec (γ.crossingSegIdx part c.2))
  v_max : ℝ
  hv_max : 0 < v_max
  hdist : ∀ c ∈ γ.crossings,
    dist ((γ.inscribedPolygon part hcert).crossingPoint (γ.crossingSegIdx part c.1)
            (γ.crossingSegIdx part c.2))
         (γ.piecePos c.1.1 c.1.2) ≤ 2 * v_max * part.mesh γ.numPieces_pos
  hcard_V : Fintype.card (γ.inscribedPolygon part hcert).Vertex =
    part.totalVertices + γ.crossings.length
  hcard_E : Fintype.card (γ.inscribedPolygon part hcert).Edge =
    part.totalVertices + 2 * γ.crossings.length
  hcard_F : Nat.card (γ.inscribedPolygon part hcert).toStraightLineGraph.Face =
    γ.crossings.length + 2

namespace FinePartitionData

variable {γ : GenericPiecewiseC1Loop} {part : CornerPreservingPartition γ.numPieces}
  {hcert : γ.InscribedGenericCert part}

/-- Shorthand for the corner-preserving inscribed `GenericPolygonalLoop`. -/
abbrev poly (_D : FinePartitionData γ part hcert) : GenericPolygonalLoop :=
  γ.inscribedPolygon part hcert

/-! ### 1. Crossing Sub-Segment Multiplicities -/

lemma crosses_crSeg_iff (D : FinePartitionData γ part hcert)
    {c : (Fin γ.numPieces × ℝ) × (Fin γ.numPieces × ℝ)} (hc : c ∈ γ.crossings) :
    (∀ j : Fin part.totalVertices,
      D.poly.Crosses (γ.crossingSegIdx part c.1) j ↔ j = γ.crossingSegIdx part c.2) ∧
    (∀ j : Fin part.totalVertices,
      D.poly.Crosses (γ.crossingSegIdx part c.2) j ↔ j = γ.crossingSegIdx part c.1) := by
  constructor
  · intro j; rw [D.hcr_iff]; constructor
    · rintro ⟨c', hc', ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
      · have hce := γ.crossings_fst_inj hc hc'
          (D.hseg_inj _ ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inl rfl⟩)
            _ ((γ.mem_crossingParams_iff _).mpr ⟨c', hc', Or.inl rfl⟩) h1)
        rw [hce]
      · exact absurd (D.hseg_inj _ ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inl rfl⟩)
          _ ((γ.mem_crossingParams_iff _).mpr ⟨c', hc', Or.inr rfl⟩) h1)
          (γ.crossings_fst_ne_snd hc hc')
    · rintro rfl; exact ⟨c, hc, Or.inl ⟨rfl, rfl⟩⟩
  · intro j; rw [D.hcr_iff]; constructor
    · rintro ⟨c', hc', ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
      · exact absurd (D.hseg_inj _ ((γ.mem_crossingParams_iff _).mpr ⟨c', hc', Or.inl rfl⟩)
          _ ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inr rfl⟩) h1.symm)
          (γ.crossings_fst_ne_snd hc' hc)
      · have hce := γ.crossings_snd_inj hc hc'
          (D.hseg_inj _ ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inr rfl⟩)
            _ ((γ.mem_crossingParams_iff _).mpr ⟨c', hc', Or.inr rfl⟩) h1)
        rw [hce]
    · rintro rfl; exact ⟨c, hc, Or.inr ⟨rfl, rfl⟩⟩

lemma numSub_crSeg (D : FinePartitionData γ part hcert) {p : Fin γ.numPieces × ℝ}
    (hp : p ∈ γ.crossingParams) : D.poly.numSub (γ.crossingSegIdx part p) = 2 := by
  rcases (γ.mem_crossingParams_iff p).mp hp with ⟨c, hc, rfl | rfl⟩
  · have hcr : D.poly.Crosses (γ.crossingSegIdx part c.1) (γ.crossingSegIdx part c.2) :=
      ((D.crosses_crSeg_iff hc).1 _).mpr rfl
    have hl := D.poly.crossingParamsList_eq_singleton _ _ hcr rfl
      (fun j hj => ((D.crosses_crSeg_iff hc).1 j).mp hj)
    unfold GenericPolygonalLoop.numSub; rw [hl]; rfl
  · have hcr : D.poly.Crosses (γ.crossingSegIdx part c.2) (γ.crossingSegIdx part c.1) :=
      ((D.crosses_crSeg_iff hc).2 _).mpr rfl
    have hl := D.poly.crossingParamsList_eq_singleton _ _ hcr rfl
      (fun j hj => ((D.crosses_crSeg_iff hc).2 j).mp hj)
    unfold GenericPolygonalLoop.numSub; rw [hl]; rfl

lemma numSub_uncrossed (D : FinePartitionData γ part hcert) {u : Fin part.totalVertices}
    (hu : ∀ p ∈ γ.crossingParams, u ≠ γ.crossingSegIdx part p) : D.poly.numSub u = 1 := by
  have hno : ∀ j : Fin part.totalVertices, ¬ D.poly.Crosses u j := by
    intro j hcr
    rcases (D.hcr_iff u j).mp hcr with ⟨c, hc, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
    · exact hu c.1 ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inl rfl⟩) rfl
    · exact hu c.2 ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inr rfl⟩) rfl
  unfold GenericPolygonalLoop.numSub
  rw [D.poly.crossingParamsList_eq_nil u hno]; rfl

/-! ### 2. Piece-Local Arc Bounds `loIdx` and `hiIdx` -/

/-- Starting sub-interval index on piece `(γ.knot r).1` for arc `r`. -/
def loIdx (_D : FinePartitionData γ part hcert) (r : Fin γ.numArcs) : ℕ :=
  if (γ.knot r).2 = 0 then 0
  else (part.vertexEquiv.symm (γ.crossingSegIdx part (γ.knot r))).2.1

/-- Ending sub-interval index (inclusive) on piece `(γ.knot r).1` for arc `r`. -/
def hiIdx (_D : FinePartitionData γ part hcert) (r : Fin γ.numArcs) : ℕ :=
  if γ.arcEnd r = 1 then part.subCount (γ.knot r).1 - 1
  else (part.vertexEquiv.symm (γ.crossingSegIdx part ((γ.knot r).1, γ.arcEnd r))).2.1

lemma loIdx_lt_subCount (D : FinePartitionData γ part hcert) (r : Fin γ.numArcs) :
    D.loIdx r < part.subCount (γ.knot r).1 := by
  unfold loIdx; split_ifs with h0
  · exact part.subCount_pos _
  · obtain ⟨j, hj, _⟩ := γ.crossingSegIdx_spec part (γ.knot_mem_Ico r).1 (γ.knot_mem_Ico r).2
    have hq : part.vertexEquiv.symm (γ.crossingSegIdx part (γ.knot r)) = ⟨(γ.knot r).1, j⟩ := by
      rw [hj]; exact part.vertexEquiv.symm_apply_apply _
    rw [hq]; exact j.2

lemma hiIdx_lt_subCount (D : FinePartitionData γ part hcert) (r : Fin γ.numArcs) :
    D.hiIdx r < part.subCount (γ.knot r).1 := by
  unfold hiIdx; split_ifs with h1
  · exact Nat.sub_lt (part.subCount_pos _) Nat.zero_lt_one
  · have hlt1 : γ.arcEnd r < 1 := lt_of_le_of_ne (γ.arcEnd_le_one r) h1
    obtain ⟨j, hj, _⟩ := γ.crossingSegIdx_spec part (p := ((γ.knot r).1, γ.arcEnd r))
      ((γ.knot_mem_Ico r).1.trans (γ.knot_lt_arcEnd r).le) hlt1
    have hq : part.vertexEquiv.symm (γ.crossingSegIdx part ((γ.knot r).1, γ.arcEnd r)) = ⟨(γ.knot r).1, j⟩ := by
      rw [hj]; exact part.vertexEquiv.symm_apply_apply _
    rw [hq]; exact j.2

lemma loIdx_of_eq_zero (D : FinePartitionData γ part hcert) {r : Fin γ.numArcs}
    (h0 : (γ.knot r).2 = 0) : D.loIdx r = 0 := by
  unfold loIdx; rw [if_pos h0]

lemma hiIdx_of_eq_one (D : FinePartitionData γ part hcert) {r : Fin γ.numArcs}
    (h1 : γ.arcEnd r = 1) : D.hiIdx r = part.subCount (γ.knot r).1 - 1 := by
  unfold hiIdx; rw [if_pos h1]

lemma loIdx_of_ne_zero (D : FinePartitionData γ part hcert) {r : Fin γ.numArcs}
    (h0 : (γ.knot r).2 ≠ 0) :
    0 < D.loIdx r ∧ D.loIdx r + 1 < part.subCount (γ.knot r).1 ∧
    γ.knot r ∈ γ.crossingParams ∧
    part.toLinearIdx ⟨(γ.knot r).1, ⟨D.loIdx r, D.loIdx_lt_subCount r⟩⟩ = γ.crossingSegIdx part (γ.knot r) ∧
    part.node (γ.knot r).1 ⟨D.loIdx r, by have := D.loIdx_lt_subCount r; omega⟩ ≤ (γ.knot r).2 ∧
    (γ.knot r).2 < part.node (γ.knot r).1 ⟨D.loIdx r + 1, by have := D.loIdx_lt_subCount r; omega⟩ := by
  have hcr : γ.knot r ∈ γ.crossingParams :=
    ((γ.mem_allKnotsList_iff _).mp (γ.knot_mem_allKnotsList r)).resolve_left h0
  have hnc := D.hnot_corner (γ.knot r) hcr
  obtain ⟨j, hj, hlo, hhi⟩ := γ.crossingSegIdx_spec part (γ.knot_mem_Ico r).1 (γ.knot_mem_Ico r).2
  have hq : part.vertexEquiv.symm (γ.crossingSegIdx part (γ.knot r)) = ⟨(γ.knot r).1, j⟩ := by
    rw [hj]; exact part.vertexEquiv.symm_apply_apply _
  have hlo_eq : D.loIdx r = j.1 := by unfold loIdx; rw [if_neg h0, hq]
  have hj_pos : 0 < j.1 := by rw [hq] at hnc; exact hnc.2.1
  have hj_lt : j.1 + 1 < part.subCount (γ.knot r).1 := by rw [hq] at hnc; exact hnc.2.2
  refine ⟨by omega, by omega, hcr, ?_, ?_, ?_⟩
  · rw [hj]; congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext hlo_eq))
  · convert hlo using 2; exact Fin.ext hlo_eq
  · convert hhi using 2; exact Fin.ext (by simp [hlo_eq])

lemma hiIdx_of_lt_one (D : FinePartitionData γ part hcert) {r : Fin γ.numArcs}
    (hlt1 : γ.arcEnd r < 1) :
    0 < D.hiIdx r ∧ D.hiIdx r + 1 < part.subCount (γ.knot r).1 ∧
    ((γ.knot r).1, γ.arcEnd r) ∈ γ.crossingParams ∧
    part.toLinearIdx ⟨(γ.knot r).1, ⟨D.hiIdx r, D.hiIdx_lt_subCount r⟩⟩ =
      γ.crossingSegIdx part ((γ.knot r).1, γ.arcEnd r) ∧
    part.node (γ.knot r).1 ⟨D.hiIdx r, by have := D.hiIdx_lt_subCount r; omega⟩ ≤ γ.arcEnd r ∧
    γ.arcEnd r < part.node (γ.knot r).1 ⟨D.hiIdx r + 1, by have := D.hiIdx_lt_subCount r; omega⟩ := by
  have hne1 : γ.arcEnd r ≠ 1 := hlt1.ne
  obtain ⟨_, hfn, hk_eq, ht_eq⟩ := (γ.knot_finNext_of_arcEnd_eq_one r).1 hlt1
  have hp_eq : ((γ.knot r).1, γ.arcEnd r) = γ.knot (finNext γ.numArcs_pos r) := by
    rw [hfn]; exact Prod.ext hk_eq.symm ht_eq.symm
  have hcr : ((γ.knot r).1, γ.arcEnd r) ∈ γ.crossingParams := by
    rw [hp_eq]
    refine ((γ.mem_allKnotsList_iff _).mp (γ.knot_mem_allKnotsList _)).resolve_left ?_
    rw [← hp_eq]; dsimp only; linarith only [(γ.knot_mem_Ico r).1, γ.knot_lt_arcEnd r]
  have hnc := D.hnot_corner ((γ.knot r).1, γ.arcEnd r) hcr
  obtain ⟨j, hj, hlo, hhi⟩ := γ.crossingSegIdx_spec part (p := ((γ.knot r).1, γ.arcEnd r))
    ((γ.knot_mem_Ico r).1.trans (γ.knot_lt_arcEnd r).le) hlt1
  have hq : part.vertexEquiv.symm (γ.crossingSegIdx part ((γ.knot r).1, γ.arcEnd r)) = ⟨(γ.knot r).1, j⟩ := by
    rw [hj]; exact part.vertexEquiv.symm_apply_apply _
  have hhi_eq : D.hiIdx r = j.1 := by unfold hiIdx; rw [if_neg hne1, hq]
  have hj_pos : 0 < j.1 := by rw [hq] at hnc; exact hnc.2.1
  have hj_lt : j.1 + 1 < part.subCount (γ.knot r).1 := by rw [hq] at hnc; exact hnc.2.2
  refine ⟨by omega, by omega, hcr, ?_, ?_, ?_⟩
  · rw [hj]; congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext hhi_eq))
  · convert hlo using 2; exact Fin.ext hhi_eq
  · convert hhi using 2; exact Fin.ext (by simp [hhi_eq])

lemma loIdx_le_hiIdx (D : FinePartitionData γ part hcert) (r : Fin γ.numArcs) :
    D.loIdx r ≤ D.hiIdx r := by
  by_cases h0 : (γ.knot r).2 = 0
  · rw [D.loIdx_of_eq_zero h0]; exact Nat.zero_le _
  · rcases eq_or_lt_of_le (γ.arcEnd_le_one r) with heq1 | hlt1
    · rw [D.hiIdx_of_eq_one heq1]; have := (D.loIdx_of_ne_zero h0).2.1; omega
    · have hl := D.loIdx_of_ne_zero h0; have hh := D.hiIdx_of_lt_one hlt1
      by_contra hgt; push Not at hgt
      have hlt_node : part.node (γ.knot r).1 ⟨D.hiIdx r + 1, by have := D.hiIdx_lt_subCount r; omega⟩ ≤
          part.node (γ.knot r).1 ⟨D.loIdx r, by have := D.loIdx_lt_subCount r; omega⟩ :=
        (part.node_strictMono _).monotone (Fin.le_def.mpr (by dsimp; omega))
      linarith only [hl.2.2.2.2.1, hh.2.2.2.2.2, hlt_node, γ.knot_lt_arcEnd r]

lemma loIdx_lt_hiIdx_of_crossing (D : FinePartitionData γ part hcert) (r : Fin γ.numArcs)
    (h : (γ.knot r).2 ≠ 0 ∨ γ.arcEnd r < 1) : D.loIdx r < D.hiIdx r := by
  have hle := D.loIdx_le_hiIdx r
  by_cases h0 : (γ.knot r).2 = 0
  · have hlt1 : γ.arcEnd r < 1 := h.resolve_left (not_not.mpr h0)
    rw [D.loIdx_of_eq_zero h0]; exact (D.hiIdx_of_lt_one hlt1).1
  · rcases eq_or_lt_of_le (γ.arcEnd_le_one r) with heq1 | hlt1
    · rw [D.hiIdx_of_eq_one heq1]; have := (D.loIdx_of_ne_zero h0).2.1; omega
    · refine lt_of_le_of_ne hle fun heq => ?_
      have hl := D.loIdx_of_ne_zero h0; have hh := D.hiIdx_of_lt_one hlt1
      have hseg_eq : γ.crossingSegIdx part (γ.knot r) = γ.crossingSegIdx part ((γ.knot r).1, γ.arcEnd r) := by
        rw [← hl.2.2.2.1, ← hh.2.2.2.1]; congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext heq))
      have hp_eq := D.hseg_inj _ hl.2.2.1 _ hh.2.2.1 hseg_eq
      linarith only [congrArg Prod.snd hp_eq, γ.knot_lt_arcEnd r]

lemma numSub_loIdx_of_ne_zero (D : FinePartitionData γ part hcert) (r : Fin γ.numArcs)
    (h0 : (γ.knot r).2 ≠ 0) :
    D.poly.numSub (part.toLinearIdx ⟨(γ.knot r).1, ⟨D.loIdx r, D.loIdx_lt_subCount r⟩⟩) = 2 := by
  have hl := D.loIdx_of_ne_zero h0
  rw [hl.2.2.2.1]; exact D.numSub_crSeg hl.2.2.1

lemma seg_uncrossed_of_strict_between (D : FinePartitionData γ part hcert) (r : Fin γ.numArcs)
    (j : Fin (part.subCount (γ.knot r).1))
    (hlo' : (γ.knot r).2 ≠ 0 → D.loIdx r < j.1)
    (hhi : γ.arcEnd r < 1 → j.1 < D.hiIdx r) :
    ∀ p ∈ γ.crossingParams, part.toLinearIdx ⟨(γ.knot r).1, j⟩ ≠ γ.crossingSegIdx part p := by
  intro ⟨pk, pt⟩ hp heq
  have hnc := D.hnot_corner (pk, pt) hp
  have hq : part.vertexEquiv.symm (γ.crossingSegIdx part (pk, pt)) = ⟨(γ.knot r).1, j⟩ := by
    rw [← heq]; exact part.vertexEquiv.symm_apply_apply _
  have hpk : pk = (γ.knot r).1 := by simpa [hq] using hnc.1.symm
  subst hpk
  have hp_ico : 0 ≤ pt ∧ pt < 1 := by
    rcases (γ.mem_crossingParams_iff ((γ.knot r).1, pt)).mp hp with ⟨c, hc, h1 | h2⟩
    · rw [show pt = c.1.2 from congrArg Prod.snd h1]; exact ⟨(γ.crossings_spec c hc).1.le, (γ.crossings_spec c hc).2.1⟩
    · rw [show pt = c.2.2 from congrArg Prod.snd h2]; exact ⟨(γ.crossings_spec c hc).2.2.1.le, (γ.crossings_spec c hc).2.2.2.1⟩
  obtain ⟨j', hj', hnode_lo, hnode_hi⟩ := γ.crossingSegIdx_spec part (p := ((γ.knot r).1, pt)) hp_ico.1 hp_ico.2
  have hjj' : (⟨(γ.knot r).1, j⟩ : Σ k, Fin (part.subCount k)) = ⟨(γ.knot r).1, j'⟩ :=
    part.toLinearIdx_injective (heq.trans hj')
  have hje : j = j' := eq_of_heq (Sigma.mk.inj hjj').2
  subst hje
  have hlo_p : (γ.knot r).2 < pt := by
    by_cases h0 : (γ.knot r).2 = 0
    · rw [h0]
      rcases (γ.mem_crossingParams_iff ((γ.knot r).1, pt)).mp hp with ⟨c, hc, h1 | h2⟩
      · rw [show pt = c.1.2 from congrArg Prod.snd h1]; exact (γ.crossings_spec c hc).1
      · rw [show pt = c.2.2 from congrArg Prod.snd h2]; exact (γ.crossings_spec c hc).2.2.1
    · have hl := D.loIdx_of_ne_zero h0
      have hj_gt : D.loIdx r + 1 ≤ j.1 := hlo' h0
      have hmono : part.node (γ.knot r).1 ⟨D.loIdx r + 1, by have := D.loIdx_lt_subCount r; omega⟩ ≤
          part.node (γ.knot r).1 j.castSucc :=
        (part.node_strictMono _).monotone (Fin.le_def.mpr hj_gt)
      exact (lt_of_lt_of_le hl.2.2.2.2.2 hmono).trans_le hnode_lo
  have hhi_p : pt < γ.arcEnd r := by
    rcases eq_or_lt_of_le (γ.arcEnd_le_one r) with heq1 | hlt1
    · rw [heq1]; exact hp_ico.2
    · have hh := D.hiIdx_of_lt_one hlt1
      have hj_lt : j.1 + 1 ≤ D.hiIdx r := hhi hlt1
      have hmono : part.node (γ.knot r).1 j.succ ≤
          part.node (γ.knot r).1 ⟨D.hiIdx r, by have := D.hiIdx_lt_subCount r; omega⟩ :=
        (part.node_strictMono _).monotone (Fin.le_def.mpr hj_lt)
      exact lt_of_lt_of_le hnode_hi (hmono.trans hh.2.2.2.2.1)
  exact γ.no_knot_in_open_arc r ⟨hlo_p, hhi_p⟩ ((γ.mem_allKnotsList_iff ((γ.knot r).1, pt)).mpr (Or.inr hp))

/-! ### 3. Exact 4-Cycle Crossing Rotation Match `crossing_σ_match` -/

lemma crossing_σ_match (D : FinePartitionData γ part hcert) (v : Fin γ.crossings.length) :
    let P := D.poly
    let G := P.toStraightLineGraph
    let c := γ.crossings[v.1]'v.2
    let i₁ : Fin P.numVertices := γ.crossingSegIdx part c.1
    let i₂ : Fin P.numVertices := γ.crossingSegIdx part c.2
    let hc := List.getElem_mem v.2
    let p1p : P.Edge × Bool := (⟨i₁, ⟨1, by rw [D.numSub_crSeg ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inl rfl⟩)]; omega⟩⟩, true)
    let p1m : P.Edge × Bool := (⟨i₁, ⟨0, Nat.succ_pos _⟩⟩, false)
    let p2p : P.Edge × Bool := (⟨i₂, ⟨1, by rw [D.numSub_crSeg ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inr rfl⟩)]; omega⟩⟩, true)
    let p2m : P.Edge × Bool := (⟨i₂, ⟨0, Nat.succ_pos _⟩⟩, false)
    (0 < cross2 (γ.pieceVel c.1.1 c.1.2) (γ.pieceVel c.2.1 c.2.2) →
      G.σ p2p = p1p ∧ G.σ p1m = p2p ∧ G.σ p2m = p1m ∧ G.σ p1p = p2m) ∧
    (cross2 (γ.pieceVel c.1.1 c.1.2) (γ.pieceVel c.2.1 c.2.2) < 0 →
      G.σ p2m = p1p ∧ G.σ p1m = p2m ∧ G.σ p2p = p1m ∧ G.σ p1p = p2p) := by
  intro P G c i₁ i₂ hc p1p p1m p2p p2m
  have hcr : P.Crosses i₁ i₂ := ((D.crosses_crSeg_iff hc).1 i₂).mpr rfl
  have hsp := P.crossing_spec hcr
  let vc : P.Vertex := ⟨P.crossingPoint i₁ i₂, Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i₁, Finset.mem_univ i₁,
      Finset.mem_image.mpr ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, hcr⟩, rfl⟩⟩)⟩
  have hkl1 : P.knotList i₁ = [0, P.crossingParam i₁ i₂, 1] := by
    unfold GenericPolygonalLoop.knotList
    rw [P.crossingParamsList_eq_singleton i₁ i₂ hcr rfl (fun k hk => ((D.crosses_crSeg_iff hc).1 k).mp hk)]; rfl
  have hkl2 : P.knotList i₂ = [0, P.crossingParam i₂ i₁, 1] := by
    unfold GenericPolygonalLoop.knotList
    rw [P.crossingParamsList_eq_singleton i₂ i₁ (P.crosses_symm hcr) rfl (fun k hk => ((D.crosses_crSeg_iff hc).2 k).mp hk)]; rfl
  have hlen1 : (P.knotList i₁).length = 3 := by rw [hkl1]; rfl
  have hlen2 : (P.knotList i₂).length = 3 := by rw [hkl2]; rfl
  have hsub1 : P.numSub i₁ = 2 := D.numSub_crSeg ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inl rfl⟩)
  have hsub2 : P.numSub i₂ = 2 := D.numSub_crSeg ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inr rfl⟩)
  have hmem : ∀ d : P.Edge × Bool, G.dartVertex d = vc ↔ d = p1p ∨ d = p2p ∨ d = p1m ∨ d = p2m := by
    intro ⟨⟨e_seg, k⟩, b⟩
    have hdeg := (P.degree_crossing_vertex hcr).2 (⟨e_seg, k⟩, b)
    constructor
    · intro hdv
      rcases (hdeg hdv).1 with rfl | rfl
      · have hk2 : k.1 < 2 := hsub1 ▸ k.2
        have hp_eq : (G.dartVertex (⟨i₁, k⟩, b)).1 = P.crossingPoint i₁ i₂ := congrArg Subtype.val hdv
        cases b
        · have hk0 : k.1 = 0 := by
            by_contra hk1; have : k.1 = 1 := by omega
            have h1 : (P.knotList i₁)[k.1 + 1]'(by rw [hlen1]; omega) = 1 := by simp [hkl1, this]
            change segPos _ _ ((P.knotList i₁)[k.1 + 1]'_) = segPos _ _ (P.crossingParam i₁ i₂) at hp_eq
            rw [h1] at hp_eq; linarith only [P.segPos_inj_on_seg i₁ hp_eq, hsp.2.1]
          right; right; left; exact Prod.ext (Sigma.ext rfl (heq_of_eq (Fin.ext hk0))) rfl
        · have hk1 : k.1 = 1 := by
            by_contra hk0; have : k.1 = 0 := by omega
            have h0 : (P.knotList i₁)[k.1]'(by rw [hlen1]; omega) = 0 := by simp [hkl1, this]
            change segPos _ _ ((P.knotList i₁)[k.1]'_) = segPos _ _ (P.crossingParam i₁ i₂) at hp_eq
            rw [h0] at hp_eq; linarith only [P.segPos_inj_on_seg i₁ hp_eq, hsp.1]
          left; exact Prod.ext (Sigma.ext rfl (heq_of_eq (Fin.ext hk1))) rfl
      · have hk2 : k.1 < 2 := hsub2 ▸ k.2
        have hsp2 := P.crossing_spec (P.crosses_symm hcr)
        have hp_eq : (G.dartVertex (⟨i₂, k⟩, b)).1 = P.crossingPoint i₂ i₁ :=
          (congrArg Subtype.val hdv).trans hsp.2.2.1
        cases b
        · have hk0 : k.1 = 0 := by
            by_contra hk1; have : k.1 = 1 := by omega
            have h1 : (P.knotList i₂)[k.1 + 1]'(by rw [hlen2]; omega) = 1 := by simp [hkl2, this]
            change segPos _ _ ((P.knotList i₂)[k.1 + 1]'_) = segPos _ _ (P.crossingParam i₂ i₁) at hp_eq
            rw [h1] at hp_eq; linarith only [P.segPos_inj_on_seg i₂ hp_eq, hsp2.2.1]
          right; right; right; exact Prod.ext (Sigma.ext rfl (heq_of_eq (Fin.ext hk0))) rfl
        · have hk1 : k.1 = 1 := by
            by_contra hk0; have : k.1 = 0 := by omega
            have h0 : (P.knotList i₂)[k.1]'(by rw [hlen2]; omega) = 0 := by simp [hkl2, this]
            change segPos _ _ ((P.knotList i₂)[k.1]'_) = segPos _ _ (P.crossingParam i₂ i₁) at hp_eq
            rw [h0] at hp_eq; linarith only [P.segPos_inj_on_seg i₂ hp_eq, hsp2.1]
          right; left; exact Prod.ext (Sigma.ext rfl (heq_of_eq (Fin.ext hk1))) rfl
    · rintro (h | h | h | h) <;> rw [h] <;> apply Subtype.ext
      · dsimp only [p1p, vc]; change segPos _ _ ((P.knotList i₁)[1]'_) = _; simp [hkl1, GenericPolygonalLoop.crossingPoint]
      · dsimp only [p2p, vc]; change segPos _ _ ((P.knotList i₂)[1]'_) = _; simp [hkl2]; exact hsp.2.2.1.symm
      · dsimp only [p1m, vc]; change segPos _ _ ((P.knotList i₁)[1]'_) = _; simp [hkl1, GenericPolygonalLoop.crossingPoint]
      · dsimp only [p2m, vc]; change segPos _ _ ((P.knotList i₂)[1]'_) = _; simp [hkl2]; exact hsp.2.2.1.symm
  set w₁ := P.segVec i₁
  set w₂ := P.segVec i₂
  have hsp2 := P.crossing_spec (P.crosses_symm hcr)
  have hv1p : ∃ s > 0, G.dartVel p1p = smul2 s w₁ := ⟨1 - P.crossingParam i₁ i₂, sub_pos.mpr hsp.2.1, by
    change sub2 (segPos _ _ ((P.knotList i₁)[2]'_)) (segPos _ _ ((P.knotList i₁)[1]'_)) = _
    simp only [hkl1, List.getElem_cons_succ, List.getElem_cons_zero]
    ext <;> (dsimp only [w₁, GenericPolygonalLoop.segVec, sub2, smul2, segPos]; ring)⟩
  have hv1m : ∃ s > 0, G.dartVel p1m = smul2 s (-w₁.1, -w₁.2) := ⟨P.crossingParam i₁ i₂, hsp.1, by
    change sub2 (segPos _ _ ((P.knotList i₁)[0]'_)) (segPos _ _ ((P.knotList i₁)[1]'_)) = _
    simp only [hkl1, List.getElem_cons_succ, List.getElem_cons_zero]
    ext <;> (dsimp only [w₁, GenericPolygonalLoop.segVec, sub2, smul2, segPos]; ring)⟩
  have hv2p : ∃ s > 0, G.dartVel p2p = smul2 s w₂ := ⟨1 - P.crossingParam i₂ i₁, sub_pos.mpr hsp2.2.1, by
    change sub2 (segPos _ _ ((P.knotList i₂)[2]'_)) (segPos _ _ ((P.knotList i₂)[1]'_)) = _
    simp only [hkl2, List.getElem_cons_succ, List.getElem_cons_zero]
    ext <;> (dsimp only [w₂, GenericPolygonalLoop.segVec, sub2, smul2, segPos]; ring)⟩
  have hv2m : ∃ s > 0, G.dartVel p2m = smul2 s (-w₂.1, -w₂.2) := ⟨P.crossingParam i₂ i₁, hsp2.1, by
    change sub2 (segPos _ _ ((P.knotList i₂)[0]'_)) (segPos _ _ ((P.knotList i₂)[1]'_)) = _
    simp only [hkl2, List.getElem_cons_succ, List.getElem_cons_zero]
    ext <;> (dsimp only [w₂, GenericPolygonalLoop.segVec, sub2, smul2, segPos]; ring)⟩
  have hsg := D.hsign c hc
  constructor
  · intro hpos
    have hw_pos : 0 < cross2 w₁ w₂ := pos_of_mul_pos_right hsg hpos.le
    exact G.σ_of_four_cross_pos hw_pos hmem hv1p hv2p hv1m hv2m
  · intro hneg
    have hw_neg : cross2 w₁ w₂ < 0 := neg_of_mul_pos_right hsg hneg.le
    have hw_pos' : 0 < cross2 w₁ (-w₂.1, -w₂.2) := by
      have : cross2 w₁ (-w₂.1, -w₂.2) = -cross2 w₁ w₂ := by unfold cross2; ring
      linarith only [this, hw_neg]
    have hmem' : ∀ d, G.dartVertex d = vc ↔ d = p1p ∨ d = p2m ∨ d = p1m ∨ d = p2p := fun d => by rw [hmem]; tauto
    exact G.σ_of_four_cross_pos hw_pos' hmem' hv1p hv2m hv1m (by simpa only [neg_neg] using hv2p)

end FinePartitionData

end GenericPiecewiseC1Loop

end

end SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation
