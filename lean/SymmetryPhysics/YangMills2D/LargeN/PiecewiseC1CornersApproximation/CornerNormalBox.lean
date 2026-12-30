/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1CornersApproximation.CornerNormalBoxGeom

/-!
# Piece-Local Tubular Normal-Box Theorem and Uniform Bounded-Face Area Lower Bound

Proves `GenericPiecewiseC1Loop.exists_uniform_bounded_face_lower_bound`: for EVERY
`γ : GenericPiecewiseC1Loop`, there exist `c₀ > 0` and `δ_box > 0` (depending ONLY on `γ`) such
that for EVERY fine admissible corner-preserving inscribed polygon `P := γ.inscribedPolygon part hcert`
with `part.mesh < δ_box`, EVERY non-outer polygonal face has area at least `c₀ > 0`:
`c₀ ≤ P.toStraightLineGraph.faceShoelaceArea (D.faceEquiv f)`.

The construction places fixed open normal squares `Q_+, Q_-` of side `2 r > 0` on opposite normal
sides of the interior midpoint `t_star = ((γ.knot r).2 + γ.arcEnd r) / 2` of each smooth curved
arc `r : Fin γ.numArcs`, staying strictly away from all corners and crossings.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation

open scoped BigOperators Real
open MeasureTheory
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
open SymmetryPhysics.YangMills2D.CurvedC1Approximation

noncomputable section

open Classical

namespace GenericPiecewiseC1Loop

/-! ### 1. Piece-Local Tubular Normal-Box Theorem -/

/-- Piece-local tubular normal-box lemma: around an interior point `t_star ∈ (0, 1)` of piece `k_r`
that is positively separated from the rest of `γ`, there exist fixed open squares `Q_+, Q_-` of
side `2 r_box > 0` lying in the left/right face regions of the uncrossed polygonal segment containing
`t_star` for EVERY sufficiently fine corner-preserving inscribed polygon. -/
theorem piece_normalBox_subset_faceRegion (γ : GenericPiecewiseC1Loop)
    (k_r : Fin γ.numPieces) {v_min v_max δ₁ η₁ t_star : ℝ}
    (hv_min : 0 < v_min) (hv_le : v_min ≤ v_max)
    (hbnd : ∀ (k : Fin γ.numPieces) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      v_min ^ 2 ≤ normSq2 (γ.pieceVel k t) ∧ normSq2 (γ.pieceVel k t) ≤ v_max ^ 2)
    (hδ₁_pos : 0 < δ₁)
    (ht_in : δ₁ ≤ t_star ∧ t_star ≤ 1 - δ₁)
    (hvar : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |τ - t_star| ≤ δ₁ →
      |(γ.pieceVel k_r τ).1 - (γ.pieceVel k_r t_star).1| ≤ v_min ^ 2 / (32 * v_max) ∧
      |(γ.pieceVel k_r τ).2 - (γ.pieceVel k_r t_star).2| ≤ v_min ^ 2 / (32 * v_max))
    (hη₁_pos : 0 < η₁)
    (hfar : ∀ (k : Fin γ.numPieces) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      (k ≠ k_r ∨ δ₁ / 2 ≤ |t - t_star|) →
      η₁ ≤ dist (γ.piecePos k t) (γ.piecePos k_r t_star)) :
    ∃ (ρ r_box : ℝ), 0 < ρ ∧ 0 < r_box ∧
      let p₀ := γ.piecePos k_r t_star
      let n₀ := (-(γ.pieceVel k_r t_star).2, (γ.pieceVel k_r t_star).1)
      let qP := add2 p₀ (smul2 ρ n₀)
      let qM := add2 p₀ (smul2 (-ρ) n₀)
      let QP := Set.Ioo (qP.1 - r_box) (qP.1 + r_box) ×ˢ Set.Ioo (qP.2 - r_box) (qP.2 + r_box)
      let QM := Set.Ioo (qM.1 - r_box) (qM.1 + r_box) ×ˢ Set.Ioo (qM.2 - r_box) (qM.2 + r_box)
      ∀ (part : CornerPreservingPartition γ.numPieces) (hcert : γ.InscribedGenericCert part)
        (j₀ : Fin (part.subCount k_r)),
        let P := γ.inscribedPolygon part hcert
        let u₀ : Fin P.numVertices := part.toLinearIdx ⟨k_r, j₀⟩
        P.numSub u₀ = 1 →
        part.mesh γ.numPieces_pos < min (min (δ₁ / 8) (η₁ / (16 * v_max)))
          (min (r_box / (4 * v_max)) (ρ * v_min ^ 2 / (32 * v_max ^ 2))) →
        part.node k_r j₀.castSucc ≤ t_star ∧ t_star < part.node k_r j₀.succ →
        let G := P.toStraightLineGraph
        let hconn := P.toStraightLineGraph_isConnected
        let hne := P.toStraightLineGraph_nonempty
        let e₀ : P.Edge := ⟨u₀, ⟨0, Nat.succ_pos _⟩⟩
        QP ⊆ G.faceRegion hconn hne (permOrbitMk G.φ (e₀, true)) ∧
        QM ⊆ G.faceRegion hconn hne (permOrbitMk G.φ (e₀, false)) := by
  have hv_max : 0 < v_max := lt_of_lt_of_le hv_min hv_le
  have ht_icc : t_star ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith only [ht_in.1, hδ₁_pos], by linarith only [ht_in.2, hδ₁_pos]⟩
  set p₀ := γ.piecePos k_r t_star
  set v₀ := γ.pieceVel k_r t_star
  set n₀ := (-v₀.2, v₀.1)
  have hnorm_v0 := hbnd k_r t_star ht_icc
  have hv0_c1 : |v₀.1| ≤ v_max := abs_fst_le_of_normSq2_le hv_max.le hnorm_v0.2
  have hv0_c2 : |v₀.2| ≤ v_max := abs_snd_le_of_normSq2_le hv_max.le hnorm_v0.2
  let ρ : ℝ := η₁ / (16 * v_max)
  have hρ_pos : 0 < ρ := by positivity
  let r_box : ℝ := ρ * v_min ^ 2 / (16 * v_max)
  have hr_pos : 0 < r_box := by positivity
  refine ⟨ρ, r_box, hρ_pos, hr_pos, ?_⟩
  dsimp only
  intro part hcert j₀ hu₀_sub hmesh hj₀_in
  set P := γ.inscribedPolygon part hcert
  set u₀ : Fin P.numVertices := part.toLinearIdx ⟨k_r, j₀⟩
  set G := P.toStraightLineGraph
  set hconn := P.toStraightLineGraph_isConnected
  set hne := P.toStraightLineGraph_nonempty
  set H := part.mesh γ.numPieces_pos
  have hH_pos : 0 < H := part.mesh_pos γ.numPieces_pos
  let e₀ : P.Edge := ⟨u₀, ⟨0, Nat.succ_pos _⟩⟩
  have hH_δ : H < δ₁ / 8 := lt_of_lt_of_le hmesh ((min_le_left _ _).trans (min_le_left _ _))
  have hH_η : H < η₁ / (16 * v_max) := lt_of_lt_of_le hmesh ((min_le_left _ _).trans (min_le_right _ _))
  have hH_r : H < r_box / (4 * v_max) := lt_of_lt_of_le hmesh ((min_le_right _ _).trans (min_le_left _ _))
  have hH_ρ : H < ρ * v_min ^ 2 / (32 * v_max ^ 2) := lt_of_lt_of_le hmesh ((min_le_right _ _).trans (min_le_right _ _))
  have hρv : ρ * v_max = η₁ / 16 := by dsimp only [ρ]; field_simp [hv_max.ne']
  have h2rv : 2 * r_box * v_max = (1 / 8 : ℝ) * ρ * v_min ^ 2 := by
    dsimp only [r_box]; field_simp [hv_max.ne']; ring
  have hr_le_η : r_box ≤ η₁ / 16 := by
    have hvsq : v_min ^ 2 ≤ v_max ^ 2 := by nlinarith only [hv_min, hv_le]
    have h1 : 2 * r_box * v_max ≤ (1 / 8 : ℝ) * ρ * v_max ^ 2 := by nlinarith only [h2rv, hvsq, hρ_pos]
    have h2 : (1 / 8 : ℝ) * ρ * v_max ^ 2 = (1 / 8 : ℝ) * (η₁ / 16) * v_max := by
      calc (1 / 8 : ℝ) * ρ * v_max ^ 2 = (1 / 8 : ℝ) * (ρ * v_max) * v_max := by ring
        _ = (1 / 8 : ℝ) * (η₁ / 16) * v_max := by rw [hρv]
    nlinarith only [h1, h2, hv_max, hη₁_pos]
  set t₀ := part.node k_r j₀.castSucc
  set t₁ := part.node k_r j₀.succ
  have ht0_icc := part.node_mem_Icc k_r j₀.castSucc
  have ht1_icc := part.node_mem_Icc k_r j₀.succ
  have ht0_lt_t1 : t₀ < t₁ := part.node_strictMono k_r Fin.castSucc_lt_succ
  have ht1_sub_t0 : t₁ - t₀ ≤ H := part.segLen_le_mesh γ.numPieces_pos k_r j₀
  have ht₀_near : |t₀ - t_star| ≤ H := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hj₀_in.1)]; linarith only [hj₀_in.2, ht1_sub_t0]
  have ht₁_near : |t₁ - t_star| ≤ H := by
    rw [abs_of_pos (sub_pos.mpr hj₀_in.2)]; linarith only [hj₀_in.1, ht1_sub_t0]
  have hP_pos_u₀ : P.vertex u₀ = γ.piecePos k_r t₀ := γ.inscribedPolygonVertices_apply part k_r j₀
  have hP_pos_u₀1 : P.vertex (P.nextIdx u₀) = γ.piecePos k_r t₁ := γ.inscribedPolygonVertices_next part k_r j₀
  have hsrc_e0 : G.pos (G.src e₀) = P.vertex u₀ := congrArg Subtype.val (P.knotVertex_zero u₀)
  have hu₀_sub' : P.numSub u₀ = 1 := hu₀_sub
  have htgt_e0 : G.pos (G.tgt e₀) = P.vertex (P.nextIdx u₀) := by
    have heq : P.knotVertex u₀ 1 (by rw [P.knotList_length]; omega) =
        P.knotVertex u₀ (P.numSub u₀) (by rw [P.knotList_length]; omega) := by congr 1; exact hu₀_sub'.symm
    exact congrArg Subtype.val (heq.trans (P.knotVertex_last u₀))
  let m_n := G.dartMid (e₀, true)
  have hm_n_eq : m_n = segPos (P.vertex u₀) (P.vertex (P.nextIdx u₀)) (1 / 2) := by
    change segPos (G.pos (G.src e₀)) (G.pos (G.tgt e₀)) (1 / 2) = _; rw [hsrc_e0, htgt_e0]
  have hε_le : v_min ^ 2 / (32 * v_max) ≤ v_min ^ 2 / (16 * v_max) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [hv_max])
  have hΔf_pos : 0 < dot2 (sub2 (P.vertex (P.nextIdx u₀)) (P.vertex u₀)) v₀ := by
    rw [hP_pos_u₀, hP_pos_u₀1]
    have h := γ.piece_dot2_chord_vel_ge k_r hv_min hv_le ht0_icc ht1_icc ht0_lt_t1.le
      hnorm_v0.1 hnorm_v0.2 hε_le fun s hs => hvar s (Set.Icc_subset_Icc ht0_icc.1 ht1_icc.2 hs) (by
        have h1 := abs_le.mp ht₀_near; have h2 := abs_le.mp ht₁_near
        exact abs_le.mpr ⟨by linarith only [h1.1, hs.1, hH_δ, hδ₁_pos], by linarith only [h2.2, hs.2, hH_δ, hδ₁_pos]⟩)
    have hpos : 0 < (3 / 4 : ℝ) * v_min ^ 2 * (t₁ - t₀) := mul_pos (by positivity) (sub_pos.mpr ht0_lt_t1)
    linarith only [h, hpos]
  have hm_n_coords : |m_n.1 - p₀.1| ≤ 2 * v_max * H ∧ |m_n.2 - p₀.2| ≤ 2 * v_max * H := by
    have hlip0 := γ.piece_dist_le k_r hv_max.le (fun t ht => (hbnd k_r t ht).2) ht0_icc ht_icc
    have hlip1 := γ.piece_dist_le k_r hv_max.le (fun t ht => (hbnd k_r t ht).2) ht1_icc ht_icc
    have h0_le : dist (γ.piecePos k_r t₀) p₀ ≤ 2 * v_max * H :=
      hlip0.trans ((mul_le_mul_of_nonneg_left ht₀_near hv_max.le).trans (by nlinarith only [hv_max, hH_pos]))
    have h1_le : dist (γ.piecePos k_r t₁) p₀ ≤ 2 * v_max * H :=
      hlip1.trans ((mul_le_mul_of_nonneg_left ht₁_near hv_max.le).trans (by nlinarith only [hv_max, hH_pos]))
    have h12_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    rw [hm_n_eq, hP_pos_u₀, hP_pos_u₀1]
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at h0_le h1_le
    exact ⟨by rw [show (segPos (γ.piecePos k_r t₀) (γ.piecePos k_r t₁) (1 / 2)).1 - p₀.1 =
                (1 - 1 / 2 : ℝ) * ((γ.piecePos k_r t₀).1 - p₀.1) + (1 / 2 : ℝ) * ((γ.piecePos k_r t₁).1 - p₀.1) by unfold segPos; ring]
              exact abs_convex_le h12_mem h0_le.1 h1_le.1,
           by rw [show (segPos (γ.piecePos k_r t₀) (γ.piecePos k_r t₁) (1 / 2)).2 - p₀.2 =
                (1 - 1 / 2 : ℝ) * ((γ.piecePos k_r t₀).2 - p₀.2) + (1 / 2 : ℝ) * ((γ.piecePos k_r t₁).2 - p₀.2) by unfold segPos; ring]
              exact abs_convex_le h12_mem h0_le.2 h1_le.2⟩
  have h2vH_η : 2 * v_max * H < η₁ / 8 := by linarith only [(lt_div_iff₀ (by positivity : (0 : ℝ) < 16 * v_max)).mp hH_η]
  have h2vH_r : 2 * v_max * H < r_box / 2 := by linarith only [(lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * v_max)).mp hH_r]
  have h4H_ρ : 4 * v_max ^ 2 * H < (1 / 8 : ℝ) * ρ * v_min ^ 2 := by linarith only [(lt_div_iff₀ (by positivity : (0 : ℝ) < 32 * v_max ^ 2)).mp hH_ρ]
  have hm_n_dist : dist m_n p₀ < η₁ / 8 := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by rw [Real.dist_eq]; linarith only [hm_n_coords.1, h2vH_η], by rw [Real.dist_eq]; linarith only [hm_n_coords.2, h2vH_η]⟩
  have hboth : ∀ b : Bool,
      let sgn : ℝ := if b then 1 else -1; let qS := add2 p₀ (smul2 (sgn * ρ) n₀)
      let QS := Set.Ioo (qS.1 - r_box) (qS.1 + r_box) ×ˢ Set.Ioo (qS.2 - r_box) (qS.2 + r_box)
      QS ⊆ G.faceRegion hconn hne (permOrbitMk G.φ (e₀, b)) := by
    intro b sgn qS QS z hz
    have hsgn_sq : sgn ^ 2 = 1 := by cases b <;> norm_num [sgn]
    have hsgn_abs : |sgn| = 1 := by cases b <;> norm_num [sgn]
    let d : P.Edge × Bool := (e₀, b); let p_mid := add2 m_n (smul2 (sgn * ρ) n₀)
    set Δf := dot2 (sub2 (P.vertex (P.nextIdx u₀)) (P.vertex u₀)) v₀
    let ε_t := min (G.dartEps d) (min (Δf / (4 * (v_max + 1))) (η₁ / 16))
    have hε_t_pos : 0 < ε_t := lt_min (G.dartEps_pos d) (lt_min (by positivity) (by positivity))
    have hpath1 : G.PolyPathDisjoint (G.dartLeftPt d) (G.leftOffset d ε_t) :=
      G.polyPath_leftOffset_scale (G.dartEps_pos d) le_rfl hε_t_pos (min_le_left _ _)
    have hln : |(G.leftNormal d).1| ≤ 1 ∧ |(G.leftNormal d).2| ≤ 1 := by
      have hsq : (G.leftNormal d).1 ^ 2 + (G.leftNormal d).2 ^ 2 = 1 := by
        have := G.dartUnit_norm_sq d; unfold StraightLineGraph.leftNormal; dsimp only; linarith only [this]
      exact ⟨abs_le_one_iff_mul_self_le_one.mpr (by nlinarith only [hsq, sq_nonneg (G.leftNormal d).2]),
             abs_le_one_iff_mul_self_le_one.mpr (by nlinarith only [hsq, sq_nonneg (G.leftNormal d).1])⟩
    have hρn_dist : dist p_mid m_n ≤ η₁ / 16 := by
      rw [Prod.dist_eq, max_le_iff]
      have h1 : p_mid.1 - m_n.1 = sgn * ρ * (-v₀.2) := by dsimp only [p_mid, add2, smul2, n₀]; ring
      have h2 : p_mid.2 - m_n.2 = sgn * ρ * v₀.1 := by dsimp only [p_mid, add2, smul2, n₀]; ring
      exact ⟨by rw [Real.dist_eq, h1, abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos hρ_pos, abs_neg]; nlinarith only [hv0_c2, hρ_pos, hρv],
             by rw [Real.dist_eq, h2, abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos hρ_pos]; nlinarith only [hv0_c1, hρ_pos, hρv]⟩
    have hlo_dist : dist (G.leftOffset d ε_t) m_n ≤ η₁ / 16 := by
      have hmid_eq : G.dartMid d = m_n := G.dartMid_eq_edgeMid d
      have hε_η : ε_t ≤ η₁ / 16 := (min_le_right _ _).trans (min_le_right _ _)
      rw [Prod.dist_eq, max_le_iff]
      exact ⟨by rw [Real.dist_eq]; dsimp only [StraightLineGraph.leftOffset, add2, smul2]; rw [hmid_eq,
                  show m_n.1 + ε_t * (G.leftNormal d).1 - m_n.1 = ε_t * (G.leftNormal d).1 by ring, abs_mul, abs_of_pos hε_t_pos]
                nlinarith only [hln.1, hε_η, hε_t_pos],
             by rw [Real.dist_eq]; dsimp only [StraightLineGraph.leftOffset, add2, smul2]; rw [hmid_eq,
                  show m_n.2 + ε_t * (G.leftNormal d).2 - m_n.2 = ε_t * (G.leftNormal d).2 by ring, abs_mul, abs_of_pos hε_t_pos]
                nlinarith only [hln.2, hε_η, hε_t_pos]⟩
    have hp_mid_dist : dist p_mid p₀ < η₁ / 2 := by linarith only [dist_triangle p_mid m_n p₀, hρn_dist, hm_n_dist, hη₁_pos]
    have hlo_p₀_dist : dist (G.leftOffset d ε_t) p₀ < η₁ / 2 := by linarith only [dist_triangle (G.leftOffset d ε_t) m_n p₀, hlo_dist, hm_n_dist, hη₁_pos]
    have hz_p₀_dist : dist z p₀ < η₁ / 2 := by
      have hzq : dist z qS < r_box := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨by rw [Real.dist_eq, abs_lt]; constructor <;> linarith only [hz.1.1, hz.1.2],
               by rw [Real.dist_eq, abs_lt]; constructor <;> linarith only [hz.2.1, hz.2.2]⟩
      have hqp : dist qS p₀ ≤ η₁ / 16 := by
        have h1 : qS.1 - p₀.1 = p_mid.1 - m_n.1 := by dsimp only [qS, p_mid, add2, smul2]; ring
        have h2 : qS.2 - p₀.2 = p_mid.2 - m_n.2 := by dsimp only [qS, p_mid, add2, smul2]; ring
        simpa [Prod.dist_eq, Real.dist_eq, h1, h2] using hρn_dist
      linarith only [dist_triangle z qS p₀, hzq, hqp, hr_le_η, hη₁_pos]
    have hpath2 : G.PolyPathDisjoint (G.leftOffset d ε_t) p_mid := by
      refine StraightLineGraph.PolyPathDisjoint.seg ?_
      rw [P.graphImage_eq_loopImage, Set.disjoint_left]
      rintro x hxP hxseg
      rcases Set.mem_iUnion.mp hxP with ⟨u, hxu⟩
      have hu_surj : ∃ q : Σ k : Fin γ.numPieces, Fin (part.subCount k), part.toLinearIdx q = u :=
        part.vertexEquiv.surjective u
      rcases hu_surj with ⟨⟨k, j⟩, rfl⟩
      by_cases hfar_kj : k ≠ k_r ∨ δ₁ / 2 ≤ |part.node k j.castSucc - t_star|
      · have h1 : P.vertex (part.toLinearIdx ⟨k, j⟩) = γ.piecePos k (part.node k j.castSucc) :=
          γ.inscribedPolygonVertices_apply part k j
        have h2 : P.vertex (P.nextIdx (part.toLinearIdx ⟨k, j⟩)) = γ.piecePos k (part.node k j.succ) :=
          γ.inscribedPolygonVertices_next part k j
        have hxu' : x ∈ closedSeg (γ.piecePos k (part.node k j.castSucc)) (γ.piecePos k (part.node k j.succ)) := by
          unfold GenericPolygonalLoop.segClosed at hxu; rwa [h1, h2] at hxu
        exact γ.piece_normalBox_far_miss k_r hv_max (fun k' t ht => (hbnd k' t ht).2) hfar
          part h2vH_η k j x hfar_kj (dist_closedSeg_lt hlo_p₀_dist hp_mid_dist hxseg) hxu'
      · push Not at hfar_kj
        rcases hfar_kj with ⟨rfl, hj_near⟩
        by_cases hj0 : j = j₀
        · subst hj0
          have hcr_lo : 0 < cross2 (G.dartVel d) (sub2 (G.leftOffset d ε_t) (G.pos (G.dartVertex d))) := by
            have h1 : sub2 (G.leftOffset d ε_t) (G.pos (G.dartVertex d)) =
                add2 (smul2 (1 / 2) (G.dartVel d)) (smul2 ε_t (G.leftNormal d)) := by
              unfold StraightLineGraph.leftOffset StraightLineGraph.dartMid segPos add2 smul2
                StraightLineGraph.dartVel sub2; ext <;> ring
            rw [h1, show cross2 (G.dartVel d) (add2 (smul2 (1 / 2) (G.dartVel d)) (smul2 ε_t (G.leftNormal d))) =
                ε_t * cross2 (G.dartVel d) (G.leftNormal d) by unfold cross2 add2 smul2; ring,
              G.cross2_dartVel_leftNormal d]
            exact mul_pos hε_t_pos (G.dartLen_pos d)
          have hcr_mid : 0 < cross2 (G.dartVel d) (sub2 p_mid (G.pos (G.dartVertex d))) := by
            have hdv_eq : G.dartVel d = smul2 sgn (sub2 (P.vertex (P.nextIdx u₀)) (P.vertex u₀)) := by
              cases b <;>
                (dsimp only [d, sgn, StraightLineGraph.dartVel, StraightLineGraph.dartVertex,
                   StraightLineGraph.dartTarget]
                 simp only [Bool.false_eq_true, ↓reduceIte, hsrc_e0, htgt_e0]
                 unfold sub2 smul2; ext <;> ring)
            have hsub_mid : sub2 p_mid (G.pos (G.dartVertex d)) =
                add2 (smul2 (1 / 2) (G.dartVel d)) (smul2 (sgn * ρ) n₀) := by
              have hmid_eq : m_n = G.dartMid d := (G.dartMid_eq_edgeMid d).symm
              dsimp only [p_mid]; rw [hmid_eq]
              unfold StraightLineGraph.dartMid segPos add2 smul2 StraightLineGraph.dartVel sub2; ext <;> ring
            rw [hsub_mid, show cross2 (G.dartVel d) (add2 (smul2 (1 / 2) (G.dartVel d)) (smul2 (sgn * ρ) n₀)) =
                (sgn * ρ) * cross2 (G.dartVel d) n₀ by unfold cross2 add2 smul2; ring, hdv_eq,
              show cross2 (smul2 sgn (sub2 (P.vertex (P.nextIdx u₀)) (P.vertex u₀))) n₀ = sgn * Δf by
                unfold cross2 smul2; dsimp only [Δf, dot2, n₀]; ring,
              show sgn * ρ * (sgn * Δf) = sgn ^ 2 * (ρ * Δf) by ring, hsgn_sq, one_mul]
            exact mul_pos hρ_pos hΔf_pos
          rcases hxseg with ⟨u, hu, rfl⟩
          have hcr_x_pos : 0 < cross2 (G.dartVel d) (sub2 (segPos (G.leftOffset d ε_t) p_mid u) (G.pos (G.dartVertex d))) := by
            rw [show cross2 (G.dartVel d) (sub2 (segPos (G.leftOffset d ε_t) p_mid u) (G.pos (G.dartVertex d))) =
                (1 - u) * cross2 (G.dartVel d) (sub2 (G.leftOffset d ε_t) (G.pos (G.dartVertex d))) +
                u * cross2 (G.dartVel d) (sub2 p_mid (G.pos (G.dartVertex d))) by unfold cross2 sub2 segPos; ring]
            rcases eq_or_lt_of_le hu.1 with rfl | hu0
            · simpa using hcr_lo
            · nlinarith only [hu.2, hu0, hcr_lo, hcr_mid]
          have hcr_x_zero : cross2 (G.dartVel d) (sub2 (segPos (G.leftOffset d ε_t) p_mid u) (G.pos (G.dartVertex d))) = 0 := by
            have hmem_e0 : segPos (G.leftOffset d ε_t) p_mid u ∈ closedSeg (G.pos (G.dartVertex d)) (G.pos (G.dartTarget d)) := by
              rw [G.closedSeg_dartSeg d, hsrc_e0, htgt_e0]; exact hxu
            rcases hmem_e0 with ⟨s, _, hs⟩; rw [← hs]; unfold cross2 StraightLineGraph.dartVel sub2 segPos; ring
          linarith only [hcr_x_pos, hcr_x_zero]
        · have hf_lo : 0 < dot2 (sub2 (G.leftOffset d ε_t) (P.vertex u₀)) v₀ ∧
              dot2 (sub2 (G.leftOffset d ε_t) (P.vertex u₀)) v₀ < Δf := by
            have hmid_f : dot2 (sub2 m_n (P.vertex u₀)) v₀ = Δf / 2 := by
              rw [hm_n_eq]; dsimp only [Δf]; unfold dot2 sub2 segPos; ring
            have hdiff : dot2 (sub2 (G.leftOffset d ε_t) (P.vertex u₀)) v₀ - Δf / 2 =
                ε_t * dot2 (G.leftNormal d) v₀ := by
              rw [← hmid_f]; unfold StraightLineGraph.leftOffset add2 smul2 dot2 sub2
              rw [G.dartMid_eq_edgeMid d]; ring
            have hdot_le : |dot2 (G.leftNormal d) v₀| ≤ 2 * v_max := by
              unfold dot2
              have h1 : |(G.leftNormal d).1 * v₀.1| ≤ v_max := by
                rw [abs_mul]; simpa using mul_le_mul hln.1 hv0_c1 (abs_nonneg _) zero_le_one
              have h2 : |(G.leftNormal d).2 * v₀.2| ≤ v_max := by
                rw [abs_mul]; simpa using mul_le_mul hln.2 hv0_c2 (abs_nonneg _) zero_le_one
              linarith only [abs_add_le ((G.leftNormal d).1 * v₀.1) ((G.leftNormal d).2 * v₀.2), h1, h2]
            have hε_Δ : ε_t ≤ Δf / (4 * (v_max + 1)) := (min_le_right _ _).trans (min_le_left _ _)
            have herr : |ε_t * dot2 (G.leftNormal d) v₀| < Δf / 2 := by
              rw [abs_mul, abs_of_pos hε_t_pos]
              have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (v_max + 1))).mp hε_Δ
              exact (mul_le_mul_of_nonneg_left hdot_le hε_t_pos.le).trans_lt (by nlinarith only [h2, hε_t_pos, hv_max])
            have hbd := abs_lt.mp herr
            exact ⟨by linarith only [hdiff, hbd.1], by linarith only [hdiff, hbd.2]⟩
          have hf_mid : dot2 (sub2 p_mid (P.vertex u₀)) v₀ = Δf / 2 := by
            dsimp only [p_mid]; rw [hm_n_eq]; dsimp only [Δf, n₀]; unfold dot2 sub2 add2 smul2 segPos; ring
          rcases hxseg with ⟨u, hu, rfl⟩
          have hf_x_in : 0 < dot2 (sub2 (segPos (G.leftOffset d ε_t) p_mid u) (P.vertex u₀)) v₀ ∧
              dot2 (sub2 (segPos (G.leftOffset d ε_t) p_mid u) (P.vertex u₀)) v₀ < Δf := by
            rw [show dot2 (sub2 (segPos (G.leftOffset d ε_t) p_mid u) (P.vertex u₀)) v₀ =
                (1 - u) * dot2 (sub2 (G.leftOffset d ε_t) (P.vertex u₀)) v₀ +
                u * dot2 (sub2 p_mid (P.vertex u₀)) v₀ by unfold dot2 sub2 segPos; ring, hf_mid]
            constructor
            · rcases eq_or_lt_of_le hu.1 with rfl | hu0
              · simpa using hf_lo.1
              · nlinarith only [hu0, hu.2, hf_lo.1, hΔf_pos]
            · rcases eq_or_lt_of_le hu.1 with rfl | hu0
              · simpa using hf_lo.2
              · nlinarith only [hu0, hu.2, hf_lo.2, hΔf_pos]
          set s₁ := part.node k j.castSucc; set s₂ := part.node k j.succ
          have hs1_icc := part.node_mem_Icc k j.castSucc
          have hs2_icc := part.node_mem_Icc k j.succ
          have hP_j1 : P.vertex (part.toLinearIdx ⟨k, j⟩) = γ.piecePos k s₁ := γ.inscribedPolygonVertices_apply part k j
          have hP_j2 : P.vertex (P.nextIdx (part.toLinearIdx ⟨k, j⟩)) = γ.piecePos k s₂ := γ.inscribedPolygonVertices_next part k j
          have hs2_near : |s₂ - t_star| ≤ δ₁ := by
            have h1 := abs_lt.mp hj_near; have hlen := part.segLen_le_mesh γ.numPieces_pos k j
            have hpos := part.segLen_pos k j; unfold CornerPreservingPartition.segLen at hlen hpos
            exact abs_le.mpr ⟨by linarith only [h1.1, hpos, hδ₁_pos], by linarith only [h1.2, hlen, hH_δ, hδ₁_pos]⟩
          rcases hxu with ⟨w, hw, hwx⟩
          have hlin_x : dot2 (sub2 (segPos (G.leftOffset d ε_t) p_mid u) (P.vertex u₀)) v₀ =
              (1 - w) * dot2 (sub2 (γ.piecePos k s₁) (P.vertex u₀)) v₀ +
              w * dot2 (sub2 (γ.piecePos k s₂) (P.vertex u₀)) v₀ := by
            rw [← hwx, hP_j1, hP_j2]; unfold dot2 sub2 segPos; ring
          rcases lt_or_gt_of_ne hj0 with hlt_j | hgt_j
          · have hs2_le_t0 : s₂ ≤ t₀ := (part.node_strictMono k).monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hlt_j))
            have hs1_le_t0 : s₁ ≤ t₀ := (part.node_strictMono k Fin.castSucc_lt_succ).le.trans hs2_le_t0
            have hle_pt : ∀ s_pt ∈ Set.Icc (0 : ℝ) 1, s_pt ≤ t₀ → |s_pt - t_star| ≤ δ₁ →
                dot2 (sub2 (γ.piecePos k s_pt) (P.vertex u₀)) v₀ ≤ 0 := by
              intro s_pt hsp hle hnear; rw [hP_pos_u₀]
              have hge := γ.piece_dot2_chord_vel_ge k hv_min hv_le hsp ht0_icc hle
                hnorm_v0.1 hnorm_v0.2 hε_le fun τ hτ => hvar τ (Set.Icc_subset_Icc hsp.1 ht0_icc.2 hτ) (by
                  have h1 := abs_le.mp hnear; have h2 := abs_le.mp ht₀_near
                  exact abs_le.mpr ⟨by linarith only [h1.1, hτ.1], by linarith only [h2.2, hτ.2, hH_δ, hδ₁_pos]⟩)
              have hflip : dot2 (sub2 (γ.piecePos k s_pt) (γ.piecePos k t₀)) v₀ =
                  -dot2 (sub2 (γ.piecePos k t₀) (γ.piecePos k s_pt)) v₀ := by unfold dot2 sub2; ring
              have hnn : 0 ≤ (3 / 4 : ℝ) * v_min ^ 2 * (t₀ - s_pt) := mul_nonneg (by positivity) (sub_nonneg.mpr hle)
              linarith only [hge, hflip, hnn]
            have hle1 := hle_pt s₁ hs1_icc hs1_le_t0 (by linarith only [hj_near, hδ₁_pos])
            have hle2 := hle_pt s₂ hs2_icc hs2_le_t0 hs2_near
            nlinarith only [hf_x_in.1, hlin_x, hw.1, hw.2, hle1, hle2]
          · have ht1_le_s1 : t₁ ≤ s₁ := (part.node_strictMono k).monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hgt_j))
            have ht1_le_s2 : t₁ ≤ s₂ := ht1_le_s1.trans (part.node_strictMono k Fin.castSucc_lt_succ).le
            have hge_pt : ∀ s_pt ∈ Set.Icc (0 : ℝ) 1, t₁ ≤ s_pt → |s_pt - t_star| ≤ δ₁ →
                Δf ≤ dot2 (sub2 (γ.piecePos k s_pt) (P.vertex u₀)) v₀ := by
              intro s_pt hsp hle hnear
              have hdiff : dot2 (sub2 (γ.piecePos k s_pt) (P.vertex u₀)) v₀ - Δf =
                  dot2 (sub2 (γ.piecePos k s_pt) (γ.piecePos k t₁)) v₀ := by
                rw [← hP_pos_u₀1]; dsimp only [Δf]; unfold dot2 sub2; ring
              have hge := γ.piece_dot2_chord_vel_ge k hv_min hv_le ht1_icc hsp hle
                hnorm_v0.1 hnorm_v0.2 hε_le fun τ hτ => hvar τ (Set.Icc_subset_Icc ht1_icc.1 hsp.2 hτ) (by
                  have h1 := abs_le.mp ht₁_near; have h2 := abs_le.mp hnear
                  exact abs_le.mpr ⟨by linarith only [h1.1, hτ.1, hH_δ, hδ₁_pos], by linarith only [h2.2, hτ.2]⟩)
              have hnn : 0 ≤ (3 / 4 : ℝ) * v_min ^ 2 * (s_pt - t₁) := mul_nonneg (by positivity) (sub_nonneg.mpr hle)
              linarith only [hdiff, hge, hnn]
            have hge1 := hge_pt s₁ hs1_icc ht1_le_s1 (by linarith only [hj_near, hδ₁_pos])
            have hge2 := hge_pt s₂ hs2_icc ht1_le_s2 hs2_near
            nlinarith only [hf_x_in.2, hlin_x, hw.1, hw.2, hge1, hge2]
    have hpath3 : G.PolyPathDisjoint p_mid z := by
      refine StraightLineGraph.PolyPathDisjoint.seg ?_
      rw [P.graphImage_eq_loopImage, Set.disjoint_left]
      rintro x hxP hxseg
      rcases Set.mem_iUnion.mp hxP with ⟨u, hxu⟩
      have hu_surj : ∃ q : Σ k : Fin γ.numPieces, Fin (part.subCount k), part.toLinearIdx q = u :=
        part.vertexEquiv.surjective u
      rcases hu_surj with ⟨⟨k, j⟩, rfl⟩
      have h1 : P.vertex (part.toLinearIdx ⟨k, j⟩) = γ.piecePos k (part.node k j.castSucc) :=
        γ.inscribedPolygonVertices_apply part k j
      have h2 : P.vertex (P.nextIdx (part.toLinearIdx ⟨k, j⟩)) = γ.piecePos k (part.node k j.succ) :=
        γ.inscribedPolygonVertices_next part k j
      have hxu' : x ∈ closedSeg (γ.piecePos k (part.node k j.castSucc)) (γ.piecePos k (part.node k j.succ)) := by
        unfold GenericPolygonalLoop.segClosed at hxu; rwa [h1, h2] at hxu
      by_cases hfar_kj : k ≠ k_r ∨ δ₁ / 2 ≤ |part.node k j.castSucc - t_star|
      · exact γ.piece_normalBox_far_miss k_r hv_max (fun k' t ht => (hbnd k' t ht).2) hfar
          part h2vH_η k j x hfar_kj (dist_closedSeg_lt hp_mid_dist hz_p₀_dist hxseg) hxu'
      · push Not at hfar_kj
        rcases hfar_kj with ⟨rfl, hj_near⟩
        have hx_near_qS : |x.1 - qS.1| < r_box ∧ |x.2 - qS.2| < r_box := by
          rcases hxseg with ⟨u, hu, rfl⟩
          have hp_q : |p_mid.1 - qS.1| < r_box ∧ |p_mid.2 - qS.2| < r_box := by
            rw [show p_mid.1 - qS.1 = m_n.1 - p₀.1 by dsimp only [p_mid, qS, add2, smul2]; ring,
                show p_mid.2 - qS.2 = m_n.2 - p₀.2 by dsimp only [p_mid, qS, add2, smul2]; ring]
            exact ⟨by linarith only [hm_n_coords.1, h2vH_r, hr_pos],
                   by linarith only [hm_n_coords.2, h2vH_r, hr_pos]⟩
          have hz_q : |z.1 - qS.1| < r_box ∧ |z.2 - qS.2| < r_box :=
            ⟨abs_lt.mpr ⟨by linarith only [hz.1.1], by linarith only [hz.1.2]⟩,
             abs_lt.mpr ⟨by linarith only [hz.2.1], by linarith only [hz.2.2]⟩⟩
          exact ⟨by rw [show (segPos p_mid z u).1 - qS.1 = (1 - u) * (p_mid.1 - qS.1) + u * (z.1 - qS.1) by unfold segPos; ring]
                    exact abs_convex_lt hu hp_q.1 hz_q.1,
                 by rw [show (segPos p_mid z u).2 - qS.2 = (1 - u) * (p_mid.2 - qS.2) + u * (z.2 - qS.2) by unfold segPos; ring]
                    exact abs_convex_lt hu hp_q.2 hz_q.2⟩
        have hdot_x_n : (3 / 4 : ℝ) * ρ * v_min ^ 2 ≤ |dot2 (sub2 x p₀) n₀| := by
          have hrew : dot2 (sub2 x p₀) n₀ = sgn * ρ * normSq2 v₀ + dot2 (sub2 x qS) n₀ := by
            unfold dot2 sub2 normSq2; dsimp only [qS, add2, smul2, n₀]; ring
          have herr : |dot2 (sub2 x qS) n₀| ≤ 2 * r_box * v_max := by
            unfold dot2 sub2; dsimp only [n₀]
            have h1 : |(x.1 - qS.1) * (-v₀.2)| ≤ r_box * v_max := by
              rw [abs_mul, abs_neg]; exact mul_le_mul hx_near_qS.1.le hv0_c2 (abs_nonneg _) hr_pos.le
            have h2 : |(x.2 - qS.2) * v₀.1| ≤ r_box * v_max := by
              rw [abs_mul]; exact mul_le_mul hx_near_qS.2.le hv0_c1 (abs_nonneg _) hr_pos.le
            linarith only [abs_add_le ((x.1 - qS.1) * (-v₀.2)) ((x.2 - qS.2) * v₀.1), h1, h2]
          have hmain : ρ * v_min ^ 2 ≤ |sgn * ρ * normSq2 v₀| := by
            rw [abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos hρ_pos,
              abs_of_pos (lt_of_lt_of_le (sq_pos_of_pos hv_min) hnorm_v0.1)]
            nlinarith only [hnorm_v0.1, hρ_pos]
          have hrev := abs_sub_abs_le_abs_sub (sgn * ρ * normSq2 v₀) (-dot2 (sub2 x qS) n₀)
          rw [sub_neg_eq_add, abs_neg] at hrev
          have hρvsq : 0 < ρ * v_min ^ 2 := mul_pos hρ_pos (sq_pos_of_pos hv_min)
          rw [hrew]; linarith only [hrev, hmain, herr, h2rv, hρvsq]
        have hdot_x_v : |dot2 (sub2 x p₀) v₀| ≤ (1 / 8 : ℝ) * ρ * v_min ^ 2 := by
          rw [show dot2 (sub2 x p₀) v₀ = dot2 (sub2 x qS) v₀ by
            unfold dot2 sub2; dsimp only [qS, add2, smul2, n₀]; ring]
          unfold dot2 sub2
          have h1 : |(x.1 - qS.1) * v₀.1| ≤ r_box * v_max := by
            rw [abs_mul]; exact mul_le_mul hx_near_qS.1.le hv0_c1 (abs_nonneg _) hr_pos.le
          have h2 : |(x.2 - qS.2) * v₀.2| ≤ r_box * v_max := by
            rw [abs_mul]; exact mul_le_mul hx_near_qS.2.le hv0_c2 (abs_nonneg _) hr_pos.le
          linarith only [abs_add_le ((x.1 - qS.1) * v₀.1) ((x.2 - qS.2) * v₀.2), h1, h2, h2rv]
        have hcone_x := γ.piece_normalBox_seg_cone_bound k hv_min hv_le hδ₁_pos ht_icc
          hnorm_v0 hvar part hH_δ j hj_near hxu'
        have hρvsq : 0 < ρ * v_min ^ 2 := mul_pos hρ_pos (sq_pos_of_pos hv_min)
        linarith only [hdot_x_n, hdot_x_v, hcone_x, h4H_ρ, hρvsq]
    exact G.mem_faceRegion_of_polyPath hconn hne (G.dartLeftPt_mem_faceRegion hconn hne d)
      ((hpath1.trans hpath2).trans hpath3)
  exact ⟨by simpa using hboth true, by simpa using hboth false⟩

/-! ### 2. Uniform Positive Lower Bound on Every Bounded Polygonal Face Area -/

/-- **Uniform Normal-Box Lower Bound on All Non-Outer Polygonal Faces:**
there exist `c₀ > 0` and `δ_box > 0` (depending ONLY on `γ`) such that for EVERY fine admissible
corner-preserving partition `part` with `part.mesh < δ_box` and EVERY face `f : γ.toPlaneGraph.Face`
with `D.faceEquiv f ≠ P.toStraightLineGraph.outerFace ...`,
`c₀ ≤ P.toStraightLineGraph.faceShoelaceArea (D.faceEquiv f)`. -/
theorem exists_uniform_bounded_face_lower_bound (γ : GenericPiecewiseC1Loop) :
    ∃ (c₀ δ_box : ℝ), 0 < c₀ ∧ 0 < δ_box ∧
      ∀ (part : CornerPreservingPartition γ.numPieces) (hcert : γ.InscribedGenericCert part)
        (D : γ.FinePartitionData part hcert) (f : γ.toPlaneGraph.Face),
        part.mesh γ.numPieces_pos < δ_box →
        D.faceEquiv f ≠ D.poly.toStraightLineGraph.outerFace
            D.poly.toStraightLineGraph_isConnected D.poly.toStraightLineGraph_nonempty →
          c₀ ≤ D.poly.toStraightLineGraph.faceShoelaceArea (D.faceEquiv f) := by
  obtain ⟨v_min, v_max, hv_min, hv_le, hbnd⟩ := γ.exists_vel_bounds
  have hv_max : 0 < v_max := lt_of_lt_of_le hv_min hv_le
  obtain ⟨δ_uc, hδ_uc_pos, huc⟩ := γ.uniformContinuous_pieceVel (ε := v_min ^ 2 / (32 * v_max)) (by positivity)
  have harc_box : ∀ r : Fin γ.numArcs,
      ∃ (c_r δ_r : ℝ), 0 < c_r ∧ 0 < δ_r ∧
        ∀ (part : CornerPreservingPartition γ.numPieces) (hcert : γ.InscribedGenericCert part)
          (D : γ.FinePartitionData part hcert) (b : Bool),
          part.mesh γ.numPieces_pos < δ_r →
          D.faceEquiv (permOrbitMk γ.toPlaneGraph.φ (r, b)) ≠
              D.poly.toStraightLineGraph.outerFace D.poly.toStraightLineGraph_isConnected
                D.poly.toStraightLineGraph_nonempty →
            c_r ≤ D.poly.toStraightLineGraph.faceShoelaceArea
              (D.faceEquiv (permOrbitMk γ.toPlaneGraph.φ (r, b))) := by
    intro r
    have htm_ioo := γ.arcMid_mem_Ioo r
    let len_r := γ.arcEnd r - (γ.knot r).2
    have hlen_pos : 0 < len_r := sub_pos.mpr (γ.knot_lt_arcEnd r)
    let δ₁ : ℝ := min (δ_uc / 2) (len_r / 4)
    have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (by positivity)
    have ht_in : δ₁ ≤ γ.arcMid r ∧ γ.arcMid r ≤ 1 - δ₁ := by
      have h1 : δ₁ ≤ len_r / 4 := min_le_right _ _
      have h2 : γ.arcMid r = (γ.knot r).2 + len_r / 2 := by dsimp only [arcMid, len_r]; ring
      have h3 : γ.arcMid r = γ.arcEnd r - len_r / 2 := by dsimp only [arcMid, len_r]; ring
      exact ⟨by linarith only [(γ.knot_mem_Ico r).1, h1, h2, hlen_pos],
             by linarith only [γ.arcEnd_le_one r, h1, h3, hlen_pos]⟩
    obtain ⟨η_r, hη_pos, hsep_r⟩ := γ.exists_sep_at_arcMid r (δ := δ₁ / 2) (by positivity)
    obtain ⟨ρ_r, r_r, hρ_pos, hr_pos, hbox⟩ := γ.piece_normalBox_subset_faceRegion (γ.knot r).1
      hv_min hv_le hbnd hδ₁_pos ht_in
      (fun τ hτ hdist => by
        have h := huc (γ.knot r).1 τ (γ.arcMid r) hτ ⟨(γ.arcMid_mem_Ioo_unit r).1.le, (γ.arcMid_mem_Ioo_unit r).2.le⟩
          (hdist.trans ((min_le_left _ _).trans (by linarith only [hδ_uc_pos])))
        exact ⟨h.1.le, h.2.le⟩)
      hη_pos hsep_r
    let B : ℝ := min (len_r / 4)
      (min (min (δ₁ / 8) (η_r / (16 * v_max)))
        (min (r_r / (4 * v_max)) (ρ_r * v_min ^ 2 / (32 * v_max ^ 2))))
    have hB_pos : 0 < B := lt_min (by positivity)
      (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
    refine ⟨(2 * r_r) ^ 2, B, by positivity, hB_pos, fun part hcert D b hmesh hne_out => ?_⟩
    have hmesh_len : part.mesh γ.numPieces_pos < len_r / 4 := lt_of_lt_of_le hmesh (min_le_left _ _)
    have hmesh_box : part.mesh γ.numPieces_pos <
        min (min (δ₁ / 8) (η_r / (16 * v_max)))
          (min (r_r / (4 * v_max)) (ρ_r * v_min ^ 2 / (32 * v_max ^ 2))) :=
      lt_of_lt_of_le hmesh (min_le_right _ _)
    obtain ⟨j₀, hj₀_in, _⟩ := part.exists_unique_subInterval (γ.knot r).1 (γ.arcMid_mem_Ioo_unit r).1.le
      (γ.arcMid_mem_Ioo_unit r).2
    have hseg_len := part.segLen_le_mesh γ.numPieces_pos (γ.knot r).1 j₀
    unfold CornerPreservingPartition.segLen at hseg_len
    have hj0_lo : (γ.knot r).2 ≠ 0 → D.loIdx r < j₀.1 := by
      intro h0
      have hl := D.loIdx_of_ne_zero h0
      have hlt_node : part.node (γ.knot r).1 ⟨D.loIdx r + 1, by have := D.loIdx_lt_subCount r; omega⟩ <
          part.node (γ.knot r).1 j₀.castSucc := by
        have hlo_len := part.segLen_le_mesh γ.numPieces_pos (γ.knot r).1 ⟨D.loIdx r, D.loIdx_lt_subCount r⟩
        change part.node (γ.knot r).1 ⟨D.loIdx r + 1, _⟩ - part.node (γ.knot r).1 ⟨D.loIdx r, _⟩ ≤
            part.mesh γ.numPieces_pos at hlo_len
        have htm_eq : γ.arcMid r = (γ.knot r).2 + len_r / 2 := by dsimp only [arcMid, len_r]; ring
        linarith only [hl.2.2.2.2.1, hlo_len, hj₀_in.2, hseg_len, hmesh_len, htm_eq, hlen_pos]
      have hfin : (⟨D.loIdx r + 1, by have := D.loIdx_lt_subCount r; omega⟩ : Fin (part.subCount (γ.knot r).1 + 1)) < j₀.castSucc :=
        (part.node_strictMono (γ.knot r).1).lt_iff_lt.mp hlt_node
      exact Nat.lt_of_succ_le (Fin.lt_def.mp hfin).le
    have hj0_hi : γ.arcEnd r < 1 → j₀.1 < D.hiIdx r := by
      intro hlt1
      have hh := D.hiIdx_of_lt_one hlt1
      have hlt_node : part.node (γ.knot r).1 j₀.succ <
          part.node (γ.knot r).1 ⟨D.hiIdx r, by have := D.hiIdx_lt_subCount r; omega⟩ := by
        have hhi_len := part.segLen_le_mesh γ.numPieces_pos (γ.knot r).1 ⟨D.hiIdx r, D.hiIdx_lt_subCount r⟩
        change part.node (γ.knot r).1 ⟨D.hiIdx r + 1, _⟩ - part.node (γ.knot r).1 ⟨D.hiIdx r, _⟩ ≤
            part.mesh γ.numPieces_pos at hhi_len
        have htm_eq : γ.arcMid r = γ.arcEnd r - len_r / 2 := by dsimp only [arcMid, len_r]; ring
        linarith only [hh.2.2.2.2.2, hhi_len, hj₀_in.1, hseg_len, hmesh_len, htm_eq, hlen_pos]
      have hfin : j₀.succ < (⟨D.hiIdx r, by have := D.hiIdx_lt_subCount r; omega⟩ : Fin (part.subCount (γ.knot r).1 + 1)) :=
        (part.node_strictMono (γ.knot r).1).lt_iff_lt.mp hlt_node
      exact Nat.lt_of_succ_le (Fin.lt_def.mp hfin).le
    have hu0_uncr := D.seg_uncrossed_of_strict_between r j₀ hj0_lo hj0_hi
    have hu0_sub : D.poly.numSub (part.toLinearIdx ⟨(γ.knot r).1, j₀⟩) = 1 := D.numSub_uncrossed hu0_uncr
    have hboxes := hbox part hcert j₀ hu0_sub hmesh_box hj₀_in
    set e₀ : D.poly.Edge := ⟨part.toLinearIdx ⟨(γ.knot r).1, j₀⟩, ⟨0, Nat.succ_pos _⟩⟩
    have hj0_ge_lo : D.loIdx r ≤ j₀.1 := by
      by_cases h0 : (γ.knot r).2 = 0
      · rw [D.loIdx_of_eq_zero h0]; exact Nat.zero_le _
      · exact (hj0_lo h0).le
    have hj0_le_hi : j₀.1 ≤ D.hiIdx r := by
      rcases eq_or_lt_of_le (γ.arcEnd_le_one r) with heq1 | hlt1
      · rw [D.hiIdx_of_eq_one heq1]; have := j₀.2; omega
      · exact (hj0_hi hlt1).le
    have hmem_fwd : (e₀, true) ∈ D.fwdChain r := by
      set t := j₀.1 - D.loIdx r
      have ht : t < (D.fwdChain r).length := by rw [D.fwdChain_length]; omega
      have hg := D.fwdChain_getElem r t ht
      have hsub0 : ((D.fwdChain r)[t]'ht).1.2.1 = 0 := by
        rw [hg.2.1]; split_ifs with hc
        · exfalso; have := hj0_lo hc.2; omega
        · rfl
      have heq_e : (D.fwdChain r)[t]'ht = (e₀, true) := by
        refine Prod.ext ?_ hg.2.2
        rcases h1 : ((D.fwdChain r)[t]'ht).1 with ⟨u', s'⟩
        have hu' : u' = part.toLinearIdx ⟨(γ.knot r).1, j₀⟩ := by
          have := hg.1; rw [h1] at this; refine Fin.ext ?_
          have hthis := congrArg Fin.val this; dsimp only at hthis; rw [hthis]
          exact congrArg (fun q => (part.toLinearIdx q).1)
            (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp [t]; omega))))
        have hs' : s'.1 = 0 := by rw [h1] at hsub0; exact hsub0
        dsimp only [e₀]; subst hu'; exact congrArg (Sigma.mk _) (Fin.ext hs')
      exact heq_e ▸ List.getElem_mem ht
    have hmem_chain : (e₀, b) ∈ D.dartChain (r, b) := by
      cases b
      · dsimp only [FinePartitionData.dartChain]
        exact List.mem_map.mpr ⟨(e₀, true), List.mem_reverse.mpr hmem_fwd, rfl⟩
      · exact hmem_fwd
    have hface_eq : permOrbitMk D.poly.toStraightLineGraph.φ (e₀, b) =
        D.faceEquiv (permOrbitMk γ.toPlaneGraph.φ (r, b)) := by
      rw [(D.faceEquiv_spec).1 (r, b)]
      apply (mem_permOrbitList_iff D.poly.toStraightLineGraph.φ _ _).mp
      rw [(D.faceEquiv_spec).2.1 (r, b), List.mem_flatMap]
      exact ⟨(r, b), (mem_permOrbitList_iff γ.toPlaneGraph.φ (r, b) (r, b)).mpr rfl, hmem_chain⟩
    have hvol_box : ∀ q : ℝ × ℝ,
        volume (Set.Ioo (q.1 - r_r) (q.1 + r_r) ×ˢ Set.Ioo (q.2 - r_r) (q.2 + r_r)) =
          ENNReal.ofReal ((2 * r_r) ^ 2) := fun q => by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
        show q.1 + r_r - (q.1 - r_r) = 2 * r_r by ring, show q.2 + r_r - (q.2 - r_r) = 2 * r_r by ring,
        ← ENNReal.ofReal_mul (by positivity), sq]
    have hsub_reg : ∃ q : ℝ × ℝ,
        Set.Ioo (q.1 - r_r) (q.1 + r_r) ×ˢ Set.Ioo (q.2 - r_r) (q.2 + r_r) ⊆
          D.poly.toStraightLineGraph.faceRegion D.poly.toStraightLineGraph_isConnected
            D.poly.toStraightLineGraph_nonempty (D.faceEquiv (permOrbitMk γ.toPlaneGraph.φ (r, b))) := by
      rw [← hface_eq]; cases b
      · exact ⟨_, hboxes.2⟩
      · exact ⟨_, hboxes.1⟩
    rcases hsub_reg with ⟨q, hq_sub⟩
    have hvol_eq := D.poly.genericPolygonalLoop_masterField_theorem.2.1 _ hne_out
    have hmono : ENNReal.ofReal ((2 * r_r) ^ 2) ≤
        ENNReal.ofReal (D.poly.toStraightLineGraph.faceShoelaceArea
          (D.faceEquiv (permOrbitMk γ.toPlaneGraph.φ (r, b)))) := by
      rw [← hvol_eq.2, ← hvol_box q]; exact measure_mono hq_sub
    exact (ENNReal.ofReal_le_ofReal_iff hvol_eq.1.le).mp hmono
  choose c_fn δ_fn hc_pos hδ_pos hbox_fn using harc_box
  have huniv_ne : (Finset.univ : Finset (Fin γ.numArcs)).Nonempty :=
    ⟨⟨0, γ.numArcs_pos⟩, Finset.mem_univ _⟩
  let c₀ : ℝ := Finset.univ.inf' huniv_ne c_fn
  let δ_box : ℝ := Finset.univ.inf' huniv_ne δ_fn
  refine ⟨c₀, δ_box, (Finset.lt_inf'_iff huniv_ne).mpr fun r _ => hc_pos r,
    (Finset.lt_inf'_iff huniv_ne).mpr fun r _ => hδ_pos r, fun part hcert D f hmesh hne_out => ?_⟩
  obtain ⟨⟨r, b⟩, rfl⟩ := permOrbitMk_surjective γ.toPlaneGraph.φ f
  exact (Finset.inf'_le c_fn (Finset.mem_univ r)).trans
    (hbox_fn r part hcert D b (lt_of_lt_of_le hmesh (Finset.inf'_le δ_fn (Finset.mem_univ r))) hne_out)

end GenericPiecewiseC1Loop

end

end SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation
