/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1CornersApproximation.PieceCrossingWindow
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalPlanarity

/-!
# Inscribed-Polygon Threshold Setup and Chord-Intersection Dichotomy

Defines:
1. `crossingSegIdx` (unique polygonal segment index containing a parameter `(k, t)`),
2. `InscribedGenericCert` and `γ.inscribedPolygon part hcert` (definitionally having
   `numVertices = part.totalVertices` and `vertex = γ.inscribedPolygonVertices part`),
3. `FinePartitionSetup γ c_gap` bundling the analytic thresholds `(v_min, v_max, δ_c, c_sep, D_min,
   gap_cr, δ_uc, δ_loc, η, δ₀)` and proving their existence (`exists_finePartitionSetup`),
4. The master chord-intersection dichotomy (`chord_meet_dichotomy`) and crossing-existence lemma
   (`crossing_exists_seg`) for any `c_gap`-admissible corner-preserving partition with `mesh < δ₀`.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation

open scoped BigOperators Real
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
open SymmetryPhysics.YangMills2D.CurvedC1Approximation

noncomputable section

open Classical

namespace GenericPiecewiseC1Loop

variable (γ : GenericPiecewiseC1Loop)

/-! ### 1. Crossing Segment Index and Inscribed Generic Certificate -/

/-- Unique polygonal segment index in `Fin part.totalVertices` containing `(k, t)` (`0 ≤ t < 1`). -/
def crossingSegIdx (part : CornerPreservingPartition γ.numPieces)
    (p : Fin γ.numPieces × ℝ) : Fin part.totalVertices :=
  if h : 0 ≤ p.2 ∧ p.2 < 1 then
    part.toLinearIdx ⟨p.1, Classical.choose (part.exists_unique_subInterval p.1 h.1 h.2)⟩
  else
    ⟨0, part.totalVertices_pos γ.numPieces_pos⟩

lemma crossingSegIdx_spec (part : CornerPreservingPartition γ.numPieces)
    {p : Fin γ.numPieces × ℝ} (hp0 : 0 ≤ p.2) (hp1 : p.2 < 1) :
    ∃ j : Fin (part.subCount p.1),
      γ.crossingSegIdx part p = part.toLinearIdx ⟨p.1, j⟩ ∧
      part.node p.1 j.castSucc ≤ p.2 ∧ p.2 < part.node p.1 j.succ := by
  unfold crossingSegIdx
  rw [dif_pos ⟨hp0, hp1⟩]
  exact ⟨_, rfl, (Classical.choose_spec (part.exists_unique_subInterval p.1 hp0 hp1)).1⟩

lemma crossingSegIdx_eq_of_mem (part : CornerPreservingPartition γ.numPieces)
    {p : Fin γ.numPieces × ℝ} {j : Fin (part.subCount p.1)}
    (hlo : part.node p.1 j.castSucc ≤ p.2) (hhi : p.2 < part.node p.1 j.succ) :
    γ.crossingSegIdx part p = part.toLinearIdx ⟨p.1, j⟩ := by
  have hp0 : 0 ≤ p.2 := (part.node_mem_Icc p.1 j.castSucc).1.trans hlo
  have hp1 : p.2 < 1 := lt_of_lt_of_le hhi (part.node_mem_Icc p.1 j.succ).2
  unfold crossingSegIdx; rw [dif_pos ⟨hp0, hp1⟩]
  exact congrArg (fun x : Fin (part.subCount p.1) => part.toLinearIdx ⟨p.1, x⟩)
    ((Classical.choose_spec (part.exists_unique_subInterval p.1 hp0 hp1)).2 j ⟨hlo, hhi⟩).symm

/-- Certificate that `γ.inscribedPolygonVertices part` satisfies all six `GenericPolygonalLoop`
hypotheses. -/
structure InscribedGenericCert (part : CornerPreservingPartition γ.numPieces) : Prop where
  numVertices_ge : 3 ≤ part.totalVertices
  seg_nondegenerate : ∀ i : Fin part.totalVertices,
    γ.inscribedPolygonVertices part (finNext (by omega) i) ≠ γ.inscribedPolygonVertices part i
  no_foldback : ∀ i : Fin part.totalVertices,
    let u := sub2 (γ.inscribedPolygonVertices part (finNext (by omega) i))
                  (γ.inscribedPolygonVertices part i)
    let v := sub2 (γ.inscribedPolygonVertices part (finPrev (by omega) i))
                  (γ.inscribedPolygonVertices part i)
    cross2 u v = 0 → dot2 u v < 0
  vertex_not_on_other_seg : ∀ v i : Fin part.totalVertices,
    v ≠ i → v ≠ finNext (by omega) i →
    γ.inscribedPolygonVertices part v ∉
      closedSeg (γ.inscribedPolygonVertices part i)
                (γ.inscribedPolygonVertices part (finNext (by omega) i))
  transverse_intersections : ∀ i j : Fin part.totalVertices,
    i ≠ j → j ≠ finNext (by omega) i → i ≠ finNext (by omega) j →
    (∃ p, p ∈ closedSeg (γ.inscribedPolygonVertices part i)
                        (γ.inscribedPolygonVertices part (finNext (by omega) i)) ∧
          p ∈ closedSeg (γ.inscribedPolygonVertices part j)
                        (γ.inscribedPolygonVertices part (finNext (by omega) j))) →
    cross2 (sub2 (γ.inscribedPolygonVertices part (finNext (by omega) i))
                 (γ.inscribedPolygonVertices part i))
           (sub2 (γ.inscribedPolygonVertices part (finNext (by omega) j))
                 (γ.inscribedPolygonVertices part j)) ≠ 0
  simple_crossings : ∀ i j k : Fin part.totalVertices,
    i ≠ j → j ≠ k → i ≠ k →
    ∀ p : ℝ × ℝ,
      p ∈ openSeg (γ.inscribedPolygonVertices part i)
                  (γ.inscribedPolygonVertices part (finNext (by omega) i)) →
      p ∈ openSeg (γ.inscribedPolygonVertices part j)
                  (γ.inscribedPolygonVertices part (finNext (by omega) j)) →
      p ∈ openSeg (γ.inscribedPolygonVertices part k)
                  (γ.inscribedPolygonVertices part (finNext (by omega) k)) → False

/-- The corner-preserving inscribed `GenericPolygonalLoop` with `numVertices = part.totalVertices`
and `vertex = γ.inscribedPolygonVertices part` definitionally. -/
def inscribedPolygon (part : CornerPreservingPartition γ.numPieces)
    (hcert : γ.InscribedGenericCert part) : GenericPolygonalLoop where
  numVertices := part.totalVertices
  numVertices_ge := hcert.numVertices_ge
  vertex := γ.inscribedPolygonVertices part
  seg_nondegenerate := hcert.seg_nondegenerate
  no_foldback := hcert.no_foldback
  vertex_not_on_other_seg := hcert.vertex_not_on_other_seg
  transverse_intersections := hcert.transverse_intersections
  simple_crossings := hcert.simple_crossings

/-! ### 2. Analytic Threshold Setup -/

private lemma exists_list_min_pos {α : Type*} (l : List α) (f : α → ℝ)
    (hpos : ∀ a ∈ l, 0 < f a) : ∃ m : ℝ, 0 < m ∧ ∀ a ∈ l, m ≤ f a := by
  induction l with
  | nil => exact ⟨1, zero_lt_one, fun _ h => by cases h⟩
  | cons x xs ih =>
    obtain ⟨m, hm, hle⟩ := ih fun a ha => hpos a (List.mem_cons_of_mem x ha)
    refine ⟨min (f x) m, lt_min (hpos x (List.mem_cons_self ..)) hm, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | hxs
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hle a hxs)

/-- Packaged analytic thresholds for a `GenericPiecewiseC1Loop` `γ` and crossing margin `c_gap > 0`. -/
structure FinePartitionSetup (γ : GenericPiecewiseC1Loop) (c_gap : ℝ) where
  hc_pos : 0 < c_gap
  v_min : ℝ
  v_max : ℝ
  hv_min : 0 < v_min
  hv_le : v_min ≤ v_max
  hbnd : ∀ (k : Fin γ.numPieces) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
    v_min ^ 2 ≤ normSq2 (γ.pieceVel k t) ∧ normSq2 (γ.pieceVel k t) ≤ v_max ^ 2
  δ_c : ℝ
  c_sep : ℝ
  hδ_c : 0 < δ_c
  hδ_c_le : δ_c ≤ 1 / 4
  hc_sep : 0 < c_sep
  hcor_sep : ∀ k : Fin γ.numPieces,
    (∀ t : ℝ, 0 ≤ t → t ≤ δ_c →
      c_sep * t ≤ dot2 (γ.cornerSepNormal k) (sub2 (γ.piecePos k t) (γ.corner k))) ∧
    (∀ s : ℝ, 1 - δ_c ≤ s → s ≤ 1 →
      dot2 (γ.cornerSepNormal k) (sub2 (γ.piecePos (finPrev γ.numPieces_pos k) s) (γ.corner k)) ≤
        -c_sep * (1 - s))
  D_min : ℝ
  gap_cr : ℝ
  hD_min : 0 < D_min
  hgap_cr : 0 < gap_cr
  hD_spec : ∀ c ∈ γ.crossings, D_min ≤ |cross2 (γ.pieceVel c.1.1 c.1.2) (γ.pieceVel c.2.1 c.2.2)|
  hgap_end : ∀ p ∈ γ.crossingParams, gap_cr ≤ p.2 ∧ gap_cr ≤ 1 - p.2
  hgap_pair : ∀ p ∈ γ.crossingParams, ∀ q ∈ γ.crossingParams, p ≠ q → p.1 = q.1 → gap_cr ≤ |p.2 - q.2|
  δ_uc : ℝ
  hδ_uc : 0 < δ_uc
  huc : ∀ (k : Fin γ.numPieces) (s t : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
    |s - t| ≤ δ_uc →
      |(γ.pieceVel k s).1 - (γ.pieceVel k t).1| <
        min (v_min ^ 2 / (16 * v_max)) (D_min * min (1 / 8) (c_gap / 16) / (2 * v_max)) ∧
      |(γ.pieceVel k s).2 - (γ.pieceVel k t).2| <
        min (v_min ^ 2 / (16 * v_max)) (D_min * min (1 / 8) (c_gap / 16) / (2 * v_max))
  δ_loc : ℝ
  hδ_loc : 0 < δ_loc
  hδ_loc_c : δ_loc ≤ δ_c
  hδ_loc_uc : δ_loc ≤ δ_uc
  hδ_loc_gap : δ_loc ≤ gap_cr / 4
  η : ℝ
  hη_pos : 0 < η
  hsep : ∀ (k₁ k₂ : Fin γ.numPieces) (t₁ t₂ : ℝ),
    t₁ ∈ Set.Icc (0 : ℝ) 1 → t₂ ∈ Set.Icc (0 : ℝ) 1 →
    (k₁ = k₂ → δ_loc / 2 ≤ |t₁ - t₂|) →
    (k₂ = finNext γ.numPieces_pos k₁ → t₁ ≤ 1 - δ_loc / 2 ∨ δ_loc / 2 ≤ t₂) →
    (k₁ = finNext γ.numPieces_pos k₂ → t₂ ≤ 1 - δ_loc / 2 ∨ δ_loc / 2 ≤ t₁) →
    (∀ c ∈ γ.crossings,
      ((k₁ = c.1.1 → δ_loc / 2 ≤ |t₁ - c.1.2|) ∨ (k₂ = c.2.1 → δ_loc / 2 ≤ |t₂ - c.2.2|)) ∧
      ((k₁ = c.2.1 → δ_loc / 2 ≤ |t₁ - c.2.2|) ∨ (k₂ = c.1.1 → δ_loc / 2 ≤ |t₂ - c.1.2|))) →
    η ≤ dist (γ.piecePos k₁ t₁) (γ.piecePos k₂ t₂)
  δ₀ : ℝ
  hδ₀_pos : 0 < δ₀
  hδ₀_loc : δ₀ ≤ δ_loc / 4
  hδ₀_η : δ₀ ≤ η / (4 * v_max)
  hδ₀_4 : δ₀ ≤ 1 / 4

/-- Existence of `FinePartitionSetup γ c_gap` for any `γ` and `c_gap > 0`. -/
lemma exists_finePartitionSetup {c_gap : ℝ} (hc_pos : 0 < c_gap) :
    Nonempty (FinePartitionSetup γ c_gap) := by
  obtain ⟨v_min, v_max, hv_min, hv_le, hbnd⟩ := γ.exists_vel_bounds
  have hv_max : 0 < v_max := lt_of_lt_of_le hv_min hv_le
  obtain ⟨δ_c, c_sep, hδ_c, hδ_c_le, hc_sep, hcor_sep⟩ := γ.exists_corner_linear_separation
  obtain ⟨D_min, hD_pos, hD_le⟩ := exists_list_min_pos γ.crossings
    (fun c => |cross2 (γ.pieceVel c.1.1 c.1.2) (γ.pieceVel c.2.1 c.2.2)|)
    (fun c hc => abs_pos.mpr (γ.crossings_spec c hc).2.2.2.2.2.2)
  obtain ⟨g₁, hg₁_pos, hg₁_le⟩ := exists_list_min_pos γ.crossingParams
    (fun p => min p.2 (1 - p.2))
    (fun p hp => lt_min (γ.crossingParams_mem_Ioo hp).1 (sub_pos.mpr (γ.crossingParams_mem_Ioo hp).2))
  let pairs := (γ.crossingParams.flatMap fun p => γ.crossingParams.map fun q => (p, q)).filter
    fun pq => decide (pq.1 ≠ pq.2 ∧ pq.1.1 = pq.2.1)
  obtain ⟨g₂, hg₂_pos, hg₂_le⟩ := exists_list_min_pos pairs (fun pq => |pq.1.2 - pq.2.2|)
    (fun pq hpq => by
      have hne : pq.1 ≠ pq.2 ∧ pq.1.1 = pq.2.1 := of_decide_eq_true (List.mem_filter.mp hpq).2
      exact abs_pos.mpr (sub_ne_zero.mpr fun ht => hne.1 (Prod.ext hne.2 ht)))
  let gap_cr := min g₁ g₂
  have hgap_cr : 0 < gap_cr := lt_min hg₁_pos hg₂_pos
  have hC_pos : 0 < min (1 / 8 : ℝ) (c_gap / 16) := lt_min (by norm_num) (by positivity)
  let ε₀ : ℝ := min (v_min ^ 2 / (16 * v_max)) (D_min * min (1 / 8) (c_gap / 16) / (2 * v_max))
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
  obtain ⟨δ_uc, hδ_uc, huc⟩ := γ.uniformContinuous_pieceVel (ε := ε₀) hε₀_pos
  let δ_loc := min (min δ_c δ_uc) (min (1 / 4) (gap_cr / 4))
  have hδ_loc : 0 < δ_loc := lt_min (lt_min hδ_c hδ_uc) (lt_min (by norm_num) (by positivity))
  obtain ⟨η, hη_pos, hsep⟩ := γ.exists_global_sep (δ := δ_loc / 2) (by positivity)
  let δ₀ := min (min (δ_loc / 4) (η / (4 * v_max))) (1 / 4)
  exact ⟨{
    hc_pos := hc_pos, v_min := v_min, v_max := v_max, hv_min := hv_min, hv_le := hv_le, hbnd := hbnd
    δ_c := δ_c, c_sep := c_sep, hδ_c := hδ_c, hδ_c_le := hδ_c_le, hc_sep := hc_sep, hcor_sep := hcor_sep
    D_min := D_min, gap_cr := gap_cr, hD_min := hD_pos, hgap_cr := hgap_cr, hD_spec := hD_le
    hgap_end := fun p hp => ⟨(min_le_left _ _).trans ((hg₁_le p hp).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((hg₁_le p hp).trans (min_le_right _ _))⟩
    hgap_pair := fun p hp q hq hne hk => (min_le_right _ _).trans (hg₂_le (p, q) (List.mem_filter.mpr
      ⟨List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨q, hq, rfl⟩⟩, decide_eq_true ⟨hne, hk⟩⟩))
    δ_uc := δ_uc, hδ_uc := hδ_uc, huc := huc
    δ_loc := δ_loc, hδ_loc := hδ_loc
    hδ_loc_c := (min_le_left _ _).trans (min_le_left _ _)
    hδ_loc_uc := (min_le_left _ _).trans (min_le_right _ _)
    hδ_loc_gap := (min_le_right _ _).trans (min_le_right _ _)
    η := η, hη_pos := hη_pos, hsep := hsep
    δ₀ := δ₀, hδ₀_pos := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
    hδ₀_loc := (min_le_left _ _).trans (min_le_left _ _)
    hδ₀_η := (min_le_left _ _).trans (min_le_right _ _)
    hδ₀_4 := min_le_right _ _ }⟩

/-! ### 3. Core Consequences of `FinePartitionSetup` -/

namespace FinePartitionSetup

variable {γ} {c_gap : ℝ} (S : FinePartitionSetup γ c_gap)

lemma hv_max : 0 < S.v_max := lt_of_lt_of_le S.hv_min S.hv_le

lemma crossing_not_corner {part : CornerPreservingPartition γ.numPieces}
    (hmesh : part.mesh γ.numPieces_pos < S.δ₀) (p : Fin γ.numPieces × ℝ) (hp : p ∈ γ.crossingParams) :
    let q := part.vertexEquiv.symm (γ.crossingSegIdx part p)
    q.1 = p.1 ∧ 0 < q.2.1 ∧ q.2.1 + 1 < part.subCount p.1 := by
  have hio := γ.crossingParams_mem_Ioo hp
  obtain ⟨j, hjeq, hlo, hhi⟩ := γ.crossingSegIdx_spec part hio.1.le hio.2
  have hq : part.vertexEquiv.symm (γ.crossingSegIdx part p) = ⟨p.1, j⟩ := by
    rw [hjeq]; exact part.vertexEquiv.left_inv ⟨p.1, j⟩
  rw [hq]; dsimp only
  have hlen : part.node p.1 j.succ - part.node p.1 j.castSucc ≤ part.mesh γ.numPieces_pos :=
    part.segLen_le_mesh _ p.1 j
  have hH_loc : part.mesh γ.numPieces_pos < S.δ_loc / 4 := lt_of_lt_of_le hmesh S.hδ₀_loc
  have hg := S.hgap_end p hp
  refine ⟨rfl, ?_, ?_⟩
  · by_contra h0; push Not at h0
    have hj0 : j.castSucc = 0 := Fin.ext (by simp; omega)
    rw [hj0, part.node_zero] at hlen; linarith only [hhi, hlen, hg.1, hH_loc, S.hδ_loc_gap, S.hgap_cr]
  · by_contra hlast; push Not at hlast
    have hjl : j.succ = Fin.last (part.subCount p.1) := Fin.ext (by have := j.2; simp; omega)
    rw [hjl, part.node_last] at hlen; linarith only [hlo, hlen, hg.2, hH_loc, S.hδ_loc_gap, S.hgap_cr]

lemma crossingSegIdx_inj {part : CornerPreservingPartition γ.numPieces}
    (hmesh : part.mesh γ.numPieces_pos < S.δ₀)
    {p₁ p₂ : Fin γ.numPieces × ℝ} (hp₁ : p₁ ∈ γ.crossingParams) (hp₂ : p₂ ∈ γ.crossingParams)
    (heq : γ.crossingSegIdx part p₁ = γ.crossingSegIdx part p₂) : p₁ = p₂ := by
  by_contra hne
  have hio₁ := γ.crossingParams_mem_Ioo hp₁; have hio₂ := γ.crossingParams_mem_Ioo hp₂
  obtain ⟨j₁, hj₁, hlo₁, hhi₁⟩ := γ.crossingSegIdx_spec part hio₁.1.le hio₁.2
  obtain ⟨j₂, hj₂, hlo₂, hhi₂⟩ := γ.crossingSegIdx_spec part hio₂.1.le hio₂.2
  have hpair := part.toLinearIdx_injective (hj₁.symm.trans (heq.trans hj₂))
  have hk : p₁.1 = p₂.1 := congrArg Sigma.fst hpair
  have hlen : part.node p₁.1 j₁.succ - part.node p₁.1 j₁.castSucc ≤ part.mesh γ.numPieces_pos :=
    part.segLen_le_mesh _ p₁.1 j₁
  have hg := S.hgap_pair p₁ hp₁ p₂ hp₂ hne hk
  have hH_loc : part.mesh γ.numPieces_pos < S.δ_loc / 4 := lt_of_lt_of_le hmesh S.hδ₀_loc
  cases p₁ with | mk k₁ t₁ => cases p₂ with | mk k₂ t₂ =>
    dsimp only at hk hpair hlo₁ hhi₁ hlo₂ hhi₂ hg hlen; subst hk
    have hjeq : j₁ = j₂ := eq_of_heq (Sigma.mk.inj hpair).2
    subst hjeq
    have habs : |t₁ - t₂| ≤ part.mesh γ.numPieces_pos :=
      abs_le.mpr ⟨by linarith only [hlo₁, hhi₂, hlen], by linarith only [hlo₂, hhi₁, hlen]⟩
    linarith only [habs, hg, hH_loc, S.hδ_loc_gap, S.hgap_cr]

lemma crossing_vel_var {c : (Fin γ.numPieces × ℝ) × (Fin γ.numPieces × ℝ)} (hc : c ∈ γ.crossings) :
    (∀ τ ∈ Set.Icc (0 : ℝ) 1, |τ - c.1.2| ≤ S.δ_loc →
      |(γ.pieceVel c.1.1 τ).1 - (γ.pieceVel c.1.1 c.1.2).1| ≤
        |cross2 (γ.pieceVel c.1.1 c.1.2) (γ.pieceVel c.2.1 c.2.2)| * min (1 / 8) (c_gap / 16) / (2 * S.v_max) ∧
      |(γ.pieceVel c.1.1 τ).2 - (γ.pieceVel c.1.1 c.1.2).2| ≤
        |cross2 (γ.pieceVel c.1.1 c.1.2) (γ.pieceVel c.2.1 c.2.2)| * min (1 / 8) (c_gap / 16) / (2 * S.v_max)) ∧
    (∀ τ ∈ Set.Icc (0 : ℝ) 1, |τ - c.2.2| ≤ S.δ_loc →
      |(γ.pieceVel c.2.1 τ).1 - (γ.pieceVel c.2.1 c.2.2).1| ≤
        |cross2 (γ.pieceVel c.1.1 c.1.2) (γ.pieceVel c.2.1 c.2.2)| * min (1 / 8) (c_gap / 16) / (2 * S.v_max) ∧
      |(γ.pieceVel c.2.1 τ).2 - (γ.pieceVel c.2.1 c.2.2).2| ≤
        |cross2 (γ.pieceVel c.1.1 c.1.2) (γ.pieceVel c.2.1 c.2.2)| * min (1 / 8) (c_gap / 16) / (2 * S.v_max)) := by
  have hsp := γ.crossings_spec c hc
  have hC_pos : 0 < min (1 / 8 : ℝ) (c_gap / 16) := lt_min (by norm_num) (by have := S.hc_pos; positivity)
  have hvmax := S.hv_max
  have hD_le : S.D_min * min (1 / 8) (c_gap / 16) / (2 * S.v_max) ≤
      |cross2 (γ.pieceVel c.1.1 c.1.2) (γ.pieceVel c.2.1 c.2.2)| * min (1 / 8) (c_gap / 16) / (2 * S.v_max) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (S.hD_spec c hc) hC_pos.le) (by positivity)
  have hε_le := (min_le_right (S.v_min ^ 2 / (16 * S.v_max)) _).trans hD_le
  refine ⟨fun τ hτ hdist => ?_, fun τ hτ hdist => ?_⟩
  · have hu := S.huc c.1.1 τ c.1.2 hτ ⟨hsp.1.le, hsp.2.1.le⟩ (hdist.trans S.hδ_loc_uc)
    exact ⟨hu.1.le.trans hε_le, hu.2.le.trans hε_le⟩
  · have hu := S.huc c.2.1 τ c.2.2 hτ ⟨hsp.2.2.1.le, hsp.2.2.2.1.le⟩ (hdist.trans S.hδ_loc_uc)
    exact ⟨hu.1.le.trans hε_le, hu.2.le.trans hε_le⟩

lemma seg_chord_ne_zero {part : CornerPreservingPartition γ.numPieces}
    (hmesh : part.mesh γ.numPieces_pos < S.δ₀) (k : Fin γ.numPieces) (j : Fin (part.subCount k)) :
    γ.piecePos k (part.node k j.succ) ≠ γ.piecePos k (part.node k j.castSucc) := by
  intro h0
  have hH_loc : part.mesh γ.numPieces_pos < S.δ_loc / 4 := lt_of_lt_of_le hmesh S.hδ₀_loc
  have hge := γ.piece_dot2_chord_vel_ge k S.hv_min S.hv_le
    (part.node_mem_Icc k j.castSucc) (part.node_mem_Icc k j.succ)
    (part.node_strictMono k Fin.castSucc_lt_succ).le
    (S.hbnd k _ (part.node_mem_Icc k j.castSucc)).1 (S.hbnd k _ (part.node_mem_Icc k j.castSucc)).2 le_rfl
    fun τ hτ => by
      have hlen : part.node k j.succ - part.node k j.castSucc ≤ part.mesh γ.numPieces_pos :=
        part.segLen_le_mesh γ.numPieces_pos k j
      have hu := S.huc k τ (part.node k j.castSucc)
        (Set.Icc_subset_Icc (part.node_mem_Icc k j.castSucc).1 (part.node_mem_Icc k j.succ).2 hτ)
        (part.node_mem_Icc k j.castSucc)
        (by rw [abs_of_nonneg (sub_nonneg.mpr hτ.1)]
            linarith only [hτ.2, hlen, hH_loc, S.hδ_loc_uc, S.hδ_loc])
      exact ⟨hu.1.le.trans (min_le_left _ _), hu.2.le.trans (min_le_left _ _)⟩
  rw [h0] at hge; unfold sub2 dot2 at hge
  have hpos : 0 < (3 / 4 : ℝ) * S.v_min ^ 2 * (part.node k j.succ - part.node k j.castSucc) :=
    mul_pos (by have := S.hv_min; positivity) (part.segLen_pos k j)
  linarith only [hge, hpos]

private lemma corner_endpoint_forced {k : Fin γ.numPieces} {a₁ b₁ a₂ b₂ s s' : ℝ}
    (ha₁ : a₁ ∈ Set.Icc (0 : ℝ) 1) (hb₁ : b₁ ∈ Set.Icc (0 : ℝ) 1) (h1_lt : a₁ < b₁)
    (ha₂ : a₂ ∈ Set.Icc (0 : ℝ) 1) (hb₂ : b₂ ∈ Set.Icc (0 : ℝ) 1) (h2_lt : a₂ < b₂)
    (ha1_ge : 1 - S.δ_c ≤ a₁) (hb2_le : b₂ ≤ S.δ_c)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs' : s' ∈ Set.Icc (0 : ℝ) 1)
    (hmeet : segPos (γ.piecePos (finPrev γ.numPieces_pos k) a₁)
                    (γ.piecePos (finPrev γ.numPieces_pos k) b₁) s =
             segPos (γ.piecePos k a₂) (γ.piecePos k b₂) s') :
    a₂ = 0 ∧ b₁ = 1 ∧ s = 1 ∧ s' = 0 := by
  have hp_cor := γ.corner_chords_meet_only_at_corner S.hc_sep k (S.hcor_sep k).1 (S.hcor_sep k).2
    ha₂.1 h2_lt hb2_le ha1_ge h1_lt hb₁.2 ⟨s', hs', hmeet.symm⟩ ⟨s, hs, rfl⟩
  have h0_lhs : dot2 (γ.cornerSepNormal k) (sub2 (γ.corner k) (γ.corner k)) = 0 := by unfold sub2 dot2; ring
  have hlin : ∀ (p q : ℝ × ℝ) (t : ℝ),
      dot2 (γ.cornerSepNormal k) (sub2 (segPos p q t) (γ.corner k)) =
        (1 - t) * dot2 (γ.cornerSepNormal k) (sub2 p (γ.corner k)) +
        t * dot2 (γ.cornerSepNormal k) (sub2 q (γ.corner k)) := by
    intro p q t; unfold dot2 sub2 segPos; ring
  have hs1 : s = 1 := by
    by_contra hns1
    have h1s : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hns1)
    have hneg := (S.hcor_sep k).2 a₁ ha1_ge ha₁.2
    have h0_eq : dot2 (γ.cornerSepNormal k) (sub2 (γ.piecePos (finPrev γ.numPieces_pos k) b₁) (γ.corner k)) = 0 := by
      rw [hp_cor.2.1, γ.piece_join, finNext_finPrev]; exact h0_lhs
    have hl := hlin (γ.piecePos (finPrev γ.numPieces_pos k) a₁) (γ.piecePos (finPrev γ.numPieces_pos k) b₁) s
    rw [hp_cor.2.2, h0_eq, mul_zero, add_zero, h0_lhs] at hl
    have h1a : 0 < 1 - a₁ := by linarith only [h1_lt, hb₁.2]
    have hmul : (1 - s) * dot2 (γ.cornerSepNormal k) (sub2 (γ.piecePos (finPrev γ.numPieces_pos k) a₁) (γ.corner k)) ≤
        (1 - s) * (-S.c_sep * (1 - a₁)) := mul_le_mul_of_nonneg_left hneg h1s.le
    have hneg_p : (1 - s) * (-S.c_sep * (1 - a₁)) < 0 := by
      have := mul_pos h1s (mul_pos S.hc_sep h1a); linarith only [this]
    linarith only [hl, hmul, hneg_p]
  have hs'0 : s' = 0 := by
    by_contra hns'0
    have hs'p : 0 < s' := lt_of_le_of_ne hs'.1 (Ne.symm hns'0)
    have hpos := (S.hcor_sep k).1 b₂ hb₂.1 hb2_le
    have h0_eq : dot2 (γ.cornerSepNormal k) (sub2 (γ.piecePos k a₂) (γ.corner k)) = 0 := by
      rw [hp_cor.1]; exact h0_lhs
    have hl := hlin (γ.piecePos k a₂) (γ.piecePos k b₂) s'
    rw [← hmeet, hp_cor.2.2, h0_eq, mul_zero, zero_add, h0_lhs] at hl
    have hb2p : 0 < b₂ := by linarith only [h2_lt, ha₂.1]
    have hmul : s' * (S.c_sep * b₂) ≤ s' * dot2 (γ.cornerSepNormal k) (sub2 (γ.piecePos k b₂) (γ.corner k)) :=
      mul_le_mul_of_nonneg_left hpos hs'p.le
    have hpos_p : 0 < s' * (S.c_sep * b₂) := mul_pos hs'p (mul_pos S.hc_sep hb2p)
    linarith only [hl, hmul, hpos_p]
  exact ⟨hp_cor.1, hp_cor.2.1, hs1, hs'0⟩

/-- **Master Chord-Intersection Dichotomy:** any two distinct chords `i ≠ j` of a fine admissible
corner-preserving polygon either meet only at their shared endpoint (if adjacent) or are a unique
matching crossing pair meeting strictly in their open interiors within `2 * v_max * mesh`. -/
theorem chord_meet_dichotomy {part : CornerPreservingPartition γ.numPieces}
    (hmesh : part.mesh γ.numPieces_pos < S.δ₀) (hadm : γ.IsAdmissiblePartition c_gap part)
    {i j : Fin part.totalVertices} (hij : i ≠ j) {s s' : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs' : s' ∈ Set.Icc (0 : ℝ) 1)
    (hmeet : segPos (γ.inscribedPolygonVertices part i)
                    (γ.inscribedPolygonVertices part (finNext (part.totalVertices_pos γ.numPieces_pos) i)) s =
             segPos (γ.inscribedPolygonVertices part j)
                    (γ.inscribedPolygonVertices part (finNext (part.totalVertices_pos γ.numPieces_pos) j)) s') :
    let hm := part.totalVertices_pos γ.numPieces_pos
    (j = finNext hm i ∧ s = 1 ∧ s' = 0) ∨
    (i = finNext hm j ∧ s = 0 ∧ s' = 1) ∨
    (∃ c ∈ γ.crossings,
      ((i = γ.crossingSegIdx part c.1 ∧ j = γ.crossingSegIdx part c.2) ∨
       (i = γ.crossingSegIdx part c.2 ∧ j = γ.crossingSegIdx part c.1)) ∧
      0 < s ∧ s < 1 ∧ 0 < s' ∧ s' < 1 ∧
      dist (segPos (γ.inscribedPolygonVertices part i)
                   (γ.inscribedPolygonVertices part (finNext hm i)) s)
           (γ.piecePos c.1.1 c.1.2) ≤ 2 * S.v_max * part.mesh γ.numPieces_pos) := by
  intro hm
  set H := part.mesh γ.numPieces_pos
  have hH_pos : 0 < H := part.mesh_pos γ.numPieces_pos
  have hH_loc : H < S.δ_loc / 4 := lt_of_lt_of_le hmesh S.hδ₀_loc
  have hH_η : H < S.η / (4 * S.v_max) := lt_of_lt_of_le hmesh S.hδ₀_η
  have hvmax := S.hv_max
  obtain ⟨⟨k₁, j₁⟩, hi⟩ := part.vertexEquiv.surjective i
  obtain ⟨⟨k₂, j₂⟩, hj⟩ := part.vertexEquiv.surjective j
  change part.toLinearIdx ⟨k₁, j₁⟩ = i at hi; change part.toLinearIdx ⟨k₂, j₂⟩ = j at hj
  subst hi; subst hj
  rw [γ.inscribedPolygonVertices_apply, γ.inscribedPolygonVertices_next,
    γ.inscribedPolygonVertices_apply, γ.inscribedPolygonVertices_next] at hmeet
  set a₁ := part.node k₁ j₁.castSucc; set b₁ := part.node k₁ j₁.succ
  set a₂ := part.node k₂ j₂.castSucc; set b₂ := part.node k₂ j₂.succ
  have ha₁ := part.node_mem_Icc k₁ j₁.castSucc; have hb₁ := part.node_mem_Icc k₁ j₁.succ
  have ha₂ := part.node_mem_Icc k₂ j₂.castSucc; have hb₂ := part.node_mem_Icc k₂ j₂.succ
  have h1_lt : a₁ < b₁ := part.node_strictMono k₁ Fin.castSucc_lt_succ
  have h2_lt : a₂ < b₂ := part.node_strictMono k₂ Fin.castSucc_lt_succ
  have h1_le : b₁ - a₁ ≤ H := part.segLen_le_mesh _ k₁ j₁
  have h2_le : b₂ - a₂ ≤ H := part.segLen_le_mesh _ k₂ j₂
  have hd_a : dist (γ.piecePos k₁ a₁) (γ.piecePos k₂ a₂) < S.η := by
    set p := segPos (γ.piecePos k₁ a₁) (γ.piecePos k₁ b₁) s
    have hstep : ∀ (k : Fin γ.numPieces) {a b : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
        a < b → b - a ≤ H → dist (γ.piecePos k b) (γ.piecePos k a) < S.η / 2 := by
      intro k a b ha hb hlt hle
      have hlip := γ.piece_dist_le k hvmax.le (fun t ht => (S.hbnd k t ht).2) hb ha
      rw [abs_of_pos (sub_pos.mpr hlt)] at hlip
      have h1' : S.v_max * (b - a) ≤ S.v_max * H := mul_le_mul_of_nonneg_left hle hvmax.le
      have h2' : S.v_max * H < S.η / 4 := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * S.v_max)).mp hH_η; linarith only [this]
      linarith only [hlip, h1', h2', S.hη_pos]
    have hp1 : dist p (γ.piecePos k₁ a₁) < S.η / 2 :=
      dist_closedSeg_lt (by rw [dist_self]; exact half_pos S.hη_pos) (hstep k₁ ha₁ hb₁ h1_lt h1_le) ⟨s, hs, rfl⟩
    have hp2 : dist p (γ.piecePos k₂ a₂) < S.η / 2 :=
      dist_closedSeg_lt (by rw [dist_self]; exact half_pos S.hη_pos) (hstep k₂ ha₂ hb₂ h2_lt h2_le) ⟨s', hs', hmeet.symm⟩
    calc dist (γ.piecePos k₁ a₁) (γ.piecePos k₂ a₂)
        ≤ dist (γ.piecePos k₁ a₁) p + dist p (γ.piecePos k₂ a₂) := dist_triangle _ _ _
      _ < S.η / 2 + S.η / 2 := by rw [dist_comm (γ.piecePos k₁ a₁) p]; linarith only [hp1, hp2]
      _ = S.η := by ring
  have hseg_pt_eq : ∀ {p q : ℝ × ℝ} {t : ℝ}, q ≠ p →
      (segPos p q t = p → t = 0) ∧ (segPos p q t = q → t = 1) := by
    intro p q t hne; constructor
    · intro h; by_contra ht0; apply hne; ext
      · have hx := congrArg Prod.fst h; unfold segPos at hx
        have : t * (q.1 - p.1) = 0 := by linarith only [hx]
        linarith only [(mul_eq_zero.mp this).resolve_left ht0]
      · have hy := congrArg Prod.snd h; unfold segPos at hy
        have : t * (q.2 - p.2) = 0 := by linarith only [hy]
        linarith only [(mul_eq_zero.mp this).resolve_left ht0]
    · intro h; by_contra ht1; have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
      apply hne; ext
      · have hx := congrArg Prod.fst h; unfold segPos at hx
        have : (1 - t) * (p.1 - q.1) = 0 := by linarith only [hx]
        linarith only [(mul_eq_zero.mp this).resolve_left h1t]
      · have hy := congrArg Prod.snd h; unfold segPos at hy
        have : (1 - t) * (p.2 - q.2) = 0 := by linarith only [hy]
        linarith only [(mul_eq_zero.mp this).resolve_left h1t]
  by_cases hsame : k₁ = k₂ ∧ |a₁ - a₂| < S.δ_loc / 2
  · rcases hsame with ⟨rfl, hdist_a⟩
    have hj_ne : j₁ ≠ j₂ := fun h => hij (by rw [h])
    have hvar_m : ∀ {lo hi : ℝ}, lo ∈ Set.Icc (0 : ℝ) 1 → hi ∈ Set.Icc (0 : ℝ) 1 → hi - lo ≤ S.δ_uc →
        ∀ τ ∈ Set.Icc lo hi, |(γ.pieceVel k₁ τ).1 - (γ.pieceVel k₁ lo).1| ≤ S.v_min ^ 2 / (16 * S.v_max) ∧
          |(γ.pieceVel k₁ τ).2 - (γ.pieceVel k₁ lo).2| ≤ S.v_min ^ 2 / (16 * S.v_max) := by
      intro lo hi hlo hhi hsp τ hτ
      have hu := S.huc k₁ τ lo (Set.Icc_subset_Icc hlo.1 hhi.2 hτ) hlo
        (by rw [abs_of_nonneg (sub_nonneg.mpr hτ.1)]; linarith only [hτ.2, hsp])
      exact ⟨hu.1.le.trans (min_le_left _ _), hu.2.le.trans (min_le_left _ _)⟩
    rcases lt_or_gt_of_ne hj_ne with hlt | hgt
    · have hle12 : b₁ ≤ a₂ := (part.node_strictMono k₁).monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hlt))
      have hspan : b₂ - a₁ ≤ S.δ_uc := by
        have hab : a₂ - a₁ < S.δ_loc / 2 := by rw [abs_sub_comm, abs_of_nonneg (by linarith only [h1_lt, hle12])] at hdist_a; exact hdist_a
        linarith only [hab, h2_le, hH_loc, S.hδ_loc_uc, S.hδ_loc]
      obtain ⟨hba, hp_eq⟩ := γ.piece_local_chords_disjoint k₁ S.hv_min S.hv_le ha₁ hb₂ h1_lt hle12 h2_lt
        (S.hbnd k₁ a₁ ha₁).1 (S.hbnd k₁ a₁ ha₁).2 le_rfl (hvar_m ha₁ hb₂ hspan) ⟨s, hs, rfl⟩ ⟨s', hs', hmeet.symm⟩
      have hj_next : j₁.1 + 1 = j₂.1 := congrArg Fin.val ((part.node_strictMono k₁).injective hba)
      have hnext_eq : part.toLinearIdx ⟨k₁, j₂⟩ = finNext hm (part.toLinearIdx ⟨k₁, j₁⟩) := by
        rw [part.toLinearIdx_next γ.numPieces_pos k₁ j₁, dif_pos (by have := j₂.2; omega)]
        exact congrArg (fun x => part.toLinearIdx ⟨k₁, x⟩) (Fin.ext hj_next.symm)
      exact Or.inl ⟨hnext_eq, (hseg_pt_eq (S.seg_chord_ne_zero hmesh k₁ j₁)).2 hp_eq,
        (hseg_pt_eq (S.seg_chord_ne_zero hmesh k₁ j₂)).1
          ((hmeet.symm.trans hp_eq).trans (congrArg (γ.piecePos k₁) hba))⟩
    · have hle21 : b₂ ≤ a₁ := (part.node_strictMono k₁).monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hgt))
      have hspan : b₁ - a₂ ≤ S.δ_uc := by
        have hab : a₁ - a₂ < S.δ_loc / 2 := by rw [abs_of_nonneg (by linarith only [h2_lt, hle21])] at hdist_a; exact hdist_a
        linarith only [hab, h1_le, hH_loc, S.hδ_loc_uc, S.hδ_loc]
      obtain ⟨hba, hp_eq⟩ := γ.piece_local_chords_disjoint k₁ S.hv_min S.hv_le ha₂ hb₁ h2_lt hle21 h1_lt
        (S.hbnd k₁ a₂ ha₂).1 (S.hbnd k₁ a₂ ha₂).2 le_rfl (hvar_m ha₂ hb₁ hspan) ⟨s', hs', hmeet.symm⟩ ⟨s, hs, rfl⟩
      have hj_next : j₂.1 + 1 = j₁.1 := congrArg Fin.val ((part.node_strictMono k₁).injective hba)
      have hnext_eq : part.toLinearIdx ⟨k₁, j₁⟩ = finNext hm (part.toLinearIdx ⟨k₁, j₂⟩) := by
        rw [part.toLinearIdx_next γ.numPieces_pos k₁ j₂, dif_pos (by have := j₁.2; omega)]
        exact congrArg (fun x => part.toLinearIdx ⟨k₁, x⟩) (Fin.ext hj_next.symm)
      exact Or.inr (Or.inl ⟨hnext_eq,
        (hseg_pt_eq (S.seg_chord_ne_zero hmesh k₁ j₁)).1
          (hp_eq.trans (congrArg (γ.piecePos k₁) hba)),
        (hseg_pt_eq (S.seg_chord_ne_zero hmesh k₁ j₂)).2 (hmeet.symm.trans hp_eq)⟩)
  · by_cases hcor1 : k₂ = finNext γ.numPieces_pos k₁ ∧ 1 - S.δ_loc / 2 < a₁ ∧ a₂ < S.δ_loc / 2
    · rcases hcor1 with ⟨hk2, ha1_hi, ha2_lo⟩
      have hk1_prev : k₁ = finPrev γ.numPieces_pos k₂ := by rw [hk2, finPrev_finNext]
      have hmeet' : segPos (γ.piecePos (finPrev γ.numPieces_pos k₂) a₁)
          (γ.piecePos (finPrev γ.numPieces_pos k₂) b₁) s = segPos (γ.piecePos k₂ a₂) (γ.piecePos k₂ b₂) s' := by
        rw [← hk1_prev]; exact hmeet
      obtain ⟨ha2_0, hb1_1, hs1, hs'0⟩ := S.corner_endpoint_forced ha₁ hb₁ h1_lt ha₂ hb₂ h2_lt
        (by linarith only [ha1_hi, S.hδ_loc_c, S.hδ_loc]) (by linarith only [ha2_lo, h2_le, hH_loc, S.hδ_loc_c, S.hδ_loc])
        hs hs' hmeet'
      have hj2_0 : j₂ = ⟨0, part.subCount_pos k₂⟩ := by
        have h := congrArg Fin.val ((part.node_strictMono k₂).injective (ha2_0.trans (part.node_zero k₂).symm))
        exact Fin.ext (by simpa using h)
      have hj1_last : j₁.1 + 1 = part.subCount k₁ :=
        congrArg Fin.val ((part.node_strictMono k₁).injective (hb1_1.trans (part.node_last k₁).symm))
      have hnext_eq : part.toLinearIdx ⟨k₂, j₂⟩ = finNext hm (part.toLinearIdx ⟨k₁, j₁⟩) := by
        rw [part.toLinearIdx_next γ.numPieces_pos k₁ j₁, dif_neg (by omega), ← hk2, hj2_0]
      exact Or.inl ⟨hnext_eq, hs1, hs'0⟩
    · by_cases hcor2 : k₁ = finNext γ.numPieces_pos k₂ ∧ 1 - S.δ_loc / 2 < a₂ ∧ a₁ < S.δ_loc / 2
      · rcases hcor2 with ⟨hk1, ha2_hi, ha1_lo⟩
        have hk2_prev : k₂ = finPrev γ.numPieces_pos k₁ := by rw [hk1, finPrev_finNext]
        have hmeet' : segPos (γ.piecePos (finPrev γ.numPieces_pos k₁) a₂)
            (γ.piecePos (finPrev γ.numPieces_pos k₁) b₂) s' = segPos (γ.piecePos k₁ a₁) (γ.piecePos k₁ b₁) s := by
          rw [← hk2_prev]; exact hmeet.symm
        obtain ⟨ha1_0, hb2_1, hs'1, hs0⟩ := S.corner_endpoint_forced ha₂ hb₂ h2_lt ha₁ hb₁ h1_lt
          (by linarith only [ha2_hi, S.hδ_loc_c, S.hδ_loc]) (by linarith only [ha1_lo, h1_le, hH_loc, S.hδ_loc_c, S.hδ_loc])
          hs' hs hmeet'
        have hj1_0 : j₁ = ⟨0, part.subCount_pos k₁⟩ := by
          have h := congrArg Fin.val ((part.node_strictMono k₁).injective (ha1_0.trans (part.node_zero k₁).symm))
          exact Fin.ext (by simpa using h)
        have hj2_last : j₂.1 + 1 = part.subCount k₂ :=
          congrArg Fin.val ((part.node_strictMono k₂).injective (hb2_1.trans (part.node_last k₂).symm))
        have hnext_eq : part.toLinearIdx ⟨k₁, j₁⟩ = finNext hm (part.toLinearIdx ⟨k₂, j₂⟩) := by
          rw [part.toLinearIdx_next γ.numPieces_pos k₂ j₂, dif_neg (by omega), ← hk1, hj1_0]
        exact Or.inr (Or.inl ⟨hnext_eq, hs0, hs'1⟩)
      · have hcr_ex : ∃ c ∈ γ.crossings,
            (k₁ = c.1.1 ∧ |a₁ - c.1.2| < S.δ_loc / 2 ∧ k₂ = c.2.1 ∧ |a₂ - c.2.2| < S.δ_loc / 2) ∨
            (k₁ = c.2.1 ∧ |a₁ - c.2.2| < S.δ_loc / 2 ∧ k₂ = c.1.1 ∧ |a₂ - c.1.2| < S.δ_loc / 2) := by
          by_contra hno; push Not at hno
          have hge := S.hsep k₁ k₂ a₁ a₂ ha₁ ha₂
            (fun hk => by by_contra hlt; push Not at hlt; exact hsame ⟨hk, hlt⟩)
            (fun hk => by by_contra h; push Not at h; exact hcor1 ⟨hk, h.1, h.2⟩)
            (fun hk => by by_contra h; push Not at h; exact hcor2 ⟨hk, h.1, h.2⟩)
            (fun c hc => by
              have hc' := hno c hc
              constructor
              · by_contra h; push Not at h; linarith only [hc'.1 h.1.1 h.1.2 h.2.1, h.2.2]
              · by_contra h; push Not at h; linarith only [hc'.2 h.1.1 h.1.2 h.2.1, h.2.2])
          linarith only [hd_a, hge]
        obtain ⟨c, hc, hwin⟩ := hcr_ex
        have hsp := γ.crossings_spec c hc
        have hcv := S.crossing_vel_var hc
        have hwin_in : ∀ {a b t : ℝ}, a < b → b - a ≤ H → |a - t| < S.δ_loc / 2 →
            |a - t| ≤ S.δ_loc ∧ |b - t| ≤ S.δ_loc := by
          intro a b t hlt hle hd
          refine ⟨by linarith only [hd, S.hδ_loc], ?_⟩
          have h1 := abs_add_le (b - a) (a - t)
          have h2 : (b - a) + (a - t) = b - t := by ring
          rw [h2, abs_of_pos (sub_pos.mpr hlt)] at h1
          linarith only [h1, hle, hH_loc, hd, S.hδ_loc]
        rcases hwin with ⟨rfl, hd1, rfl, hd2⟩ | ⟨rfl, hd1, rfl, hd2⟩
        · have hu := γ.piece_crossing_window_unique hvmax (fun k t ht => (S.hbnd k t ht).2)
            ⟨hsp.1.le, hsp.2.1.le⟩ ⟨hsp.2.2.1.le, hsp.2.2.2.1.le⟩ hsp.2.2.2.2.2.1 hsp.2.2.2.2.2.2
            S.hc_pos hH_pos hcv.1 hcv.2 ha₁ hb₁ h1_lt h1_le ha₂ hb₂ h2_lt h2_le
            (hwin_in h1_lt h1_le hd1) (hwin_in h2_lt h2_le hd2)
            ⟨hadm c.1 ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inl rfl⟩) j₁.castSucc,
             hadm c.1 ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inl rfl⟩) j₁.succ⟩
            ⟨hadm c.2 ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inr rfl⟩) j₂.castSucc,
             hadm c.2 ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inr rfl⟩) j₂.succ⟩
            hs hs' hmeet
          refine Or.inr (Or.inr ⟨c, hc, Or.inl ⟨(γ.crossingSegIdx_eq_of_mem part hu.1.le hu.2.1).symm,
            (γ.crossingSegIdx_eq_of_mem part hu.2.2.1.le hu.2.2.2.1).symm⟩,
            hu.2.2.2.2.1, hu.2.2.2.2.2.1, hu.2.2.2.2.2.2.1, hu.2.2.2.2.2.2.2.1, ?_⟩)
          rw [γ.inscribedPolygonVertices_apply, γ.inscribedPolygonVertices_next]; exact hu.2.2.2.2.2.2.2.2
        · have hu := γ.piece_crossing_window_unique hvmax (fun k t ht => (S.hbnd k t ht).2)
            ⟨hsp.1.le, hsp.2.1.le⟩ ⟨hsp.2.2.1.le, hsp.2.2.2.1.le⟩ hsp.2.2.2.2.2.1 hsp.2.2.2.2.2.2
            S.hc_pos hH_pos hcv.1 hcv.2 ha₂ hb₂ h2_lt h2_le ha₁ hb₁ h1_lt h1_le
            (hwin_in h2_lt h2_le hd2) (hwin_in h1_lt h1_le hd1)
            ⟨hadm c.1 ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inl rfl⟩) j₂.castSucc,
             hadm c.1 ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inl rfl⟩) j₂.succ⟩
            ⟨hadm c.2 ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inr rfl⟩) j₁.castSucc,
             hadm c.2 ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inr rfl⟩) j₁.succ⟩
            hs' hs hmeet.symm
          refine Or.inr (Or.inr ⟨c, hc, Or.inr ⟨(γ.crossingSegIdx_eq_of_mem part hu.2.2.1.le hu.2.2.2.1).symm,
            (γ.crossingSegIdx_eq_of_mem part hu.1.le hu.2.1).symm⟩,
            hu.2.2.2.2.2.2.1, hu.2.2.2.2.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2.1, ?_⟩)
          rw [γ.inscribedPolygonVertices_apply, γ.inscribedPolygonVertices_next, hmeet]
          exact hu.2.2.2.2.2.2.2.2

end FinePartitionSetup

end GenericPiecewiseC1Loop

end

end SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation
