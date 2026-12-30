/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.LocalLinearization

/-!
# Reusable Tubular Normal-Box Theorem for Regular `C¹` Closed Curves

Proves `RegularC1ClosedCurve.normalBox_subset_faceRegion`: around any regular point `t_*` of a
`1`-periodic `C¹` curve `γ` that is positively separated from the rest of `γ`, there exist fixed
open squares `Q_+, Q_-` of side `2 r > 0` (independent of the mesh size `n`) on opposite normal
sides of `γ(t_*)` such that for EVERY sufficiently fine inscribed polygon `P` with a non-crossing
segment `k₀` near `t_*`, `Q_+` lies inside the left face region of `(⟨k₀, 0⟩, true)` and `Q_-`
lies inside the left face region of `(⟨k₀, 0⟩, false)`.
-/

namespace SymmetryPhysics.YangMills2D.CurvedC1Approximation

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

noncomputable section

open Classical

namespace RegularC1ClosedCurve

variable (γ : RegularC1ClosedCurve)

/-- Reusable tubular normal-box lemma: around any regular point `t_*` separated from the rest of
`γ` (`circDist t t_* ≥ δ₁ / 2 → dist (γ.pos t) (γ.pos t_*) ≥ η₁`), there is a fixed radius `r > 0`
and two open squares `Q_+, Q_-` of side `2 r` (volume `(2 r)² > 0`) such that for EVERY fine
inscribed polygon `P` with a non-crossing segment `k₀` near `t_*`, `Q_+` lies in the left face
region of `(⟨k₀, 0⟩, true)` and `Q_-` lies in the left face region of `(⟨k₀, 0⟩, false)`. -/
theorem normalBox_subset_faceRegion
    {v_min v_max δ₁ η₁ : ℝ} (t_star : ℝ)
    (hv_min : 0 < v_min) (hv_le : v_min ≤ v_max)
    (hbnd : ∀ t : ℝ, v_min ^ 2 ≤ normSq2 (γ.vel t) ∧ normSq2 (γ.vel t) ≤ v_max ^ 2)
    (hδ₁_pos : 0 < δ₁)
    (hvar : ∀ s : ℝ, |s - t_star| ≤ δ₁ →
      |(γ.vel s).1 - (γ.vel t_star).1| ≤ v_min ^ 2 / (32 * v_max) ∧
      |(γ.vel s).2 - (γ.vel t_star).2| ≤ v_min ^ 2 / (32 * v_max))
    (hη₁_pos : 0 < η₁)
    (hfar : ∀ t : ℝ, δ₁ / 2 ≤ circDist t t_star → η₁ ≤ dist (γ.pos t) (γ.pos t_star)) :
    ∃ (ρ r : ℝ), 0 < ρ ∧ 0 < r ∧
      let p₀ := γ.pos t_star
      let n₀ := (-(γ.vel t_star).2, (γ.vel t_star).1)
      let qP := add2 p₀ (smul2 ρ n₀)
      let qM := add2 p₀ (smul2 (-ρ) n₀)
      let QP := Set.Ioo (qP.1 - r) (qP.1 + r) ×ˢ Set.Ioo (qP.2 - r) (qP.2 + r)
      let QM := Set.Ioo (qM.1 - r) (qM.1 + r) ×ˢ Set.Ioo (qM.2 - r) (qM.2 + r)
      ∀ (P : GenericPolygonalLoop) (α : ℝ) (k₀ : Fin P.numVertices),
        P.vertex = γ.inscribedPolygonShift α P.numVertices →
        P.numSub k₀ = 1 →
        (1 : ℝ) / (P.numVertices : ℝ) < min (min (δ₁ / 8) (η₁ / (16 * v_max)))
          (min (r / (4 * v_max)) (ρ * v_min ^ 2 / (32 * v_max ^ 2))) →
        circDist (α + (k₀.1 : ℝ) / (P.numVertices : ℝ)) t_star ≤ 1 / (P.numVertices : ℝ) →
        let G := P.toStraightLineGraph
        let hconn := P.toStraightLineGraph_isConnected
        let hne := P.toStraightLineGraph_nonempty
        let e₀ : P.Edge := ⟨k₀, ⟨0, Nat.succ_pos _⟩⟩
        QP ⊆ G.faceRegion hconn hne (permOrbitMk G.φ (e₀, true)) ∧
        QM ⊆ G.faceRegion hconn hne (permOrbitMk G.φ (e₀, false)) := by
  have hv_max : 0 < v_max := lt_of_lt_of_le hv_min hv_le
  set p₀ := γ.pos t_star
  set v₀ := γ.vel t_star
  set n₀ := (-v₀.2, v₀.1)
  have hnorm_v0 := hbnd t_star
  have hv0_c1 : |v₀.1| ≤ v_max := abs_fst_le_of_normSq2_le hv_max.le hnorm_v0.2
  have hv0_c2 : |v₀.2| ≤ v_max := abs_snd_le_of_normSq2_le hv_max.le hnorm_v0.2
  let ρ : ℝ := η₁ / (16 * v_max)
  have hρ_pos : 0 < ρ := by positivity
  let r : ℝ := ρ * v_min ^ 2 / (16 * v_max)
  have hr_pos : 0 < r := by positivity
  refine ⟨ρ, r, hρ_pos, hr_pos, ?_⟩
  dsimp only
  intro P α k₀ hP_vert hk₀_sub hn_fine hk₀_near
  set G := P.toStraightLineGraph
  set hconn := P.toStraightLineGraph_isConnected
  set hne := P.toStraightLineGraph_nonempty
  let e₀ : P.Edge := ⟨k₀, ⟨0, Nat.succ_pos _⟩⟩
  have hn_rpos : (0 : ℝ) < (P.numVertices : ℝ) := Nat.cast_pos.mpr P.numVertices_pos
  have h1n_pos : (0 : ℝ) < 1 / (P.numVertices : ℝ) := by positivity
  have h1n_δ : (1 : ℝ) / (P.numVertices : ℝ) < δ₁ / 8 :=
    lt_of_lt_of_le hn_fine ((min_le_left _ _).trans (min_le_left _ _))
  have h1n_η : (1 : ℝ) / (P.numVertices : ℝ) < η₁ / (16 * v_max) :=
    lt_of_lt_of_le hn_fine ((min_le_left _ _).trans (min_le_right _ _))
  have h1n_r : (1 : ℝ) / (P.numVertices : ℝ) < r / (4 * v_max) :=
    lt_of_lt_of_le hn_fine ((min_le_right _ _).trans (min_le_left _ _))
  have h1n_ρ : (1 : ℝ) / (P.numVertices : ℝ) < ρ * v_min ^ 2 / (32 * v_max ^ 2) :=
    lt_of_lt_of_le hn_fine ((min_le_right _ _).trans (min_le_right _ _))
  have hρv : ρ * v_max = η₁ / 16 := by dsimp only [ρ]; field_simp [hv_max.ne']
  have h2rv : 2 * r * v_max = (1 / 8 : ℝ) * ρ * v_min ^ 2 := by
    dsimp only [r]; field_simp [hv_max.ne']; ring
  have hr_le_η : r ≤ η₁ / 16 := by
    have hvsq : v_min ^ 2 ≤ v_max ^ 2 := by nlinarith only [hv_min, hv_le]
    have h1 : 2 * r * v_max ≤ (1 / 8 : ℝ) * ρ * v_max ^ 2 := by nlinarith only [h2rv, hvsq, hρ_pos]
    have h2 : (1 / 8 : ℝ) * ρ * v_max ^ 2 = (1 / 8 : ℝ) * (η₁ / 16) * v_max := by
      calc (1 / 8 : ℝ) * ρ * v_max ^ 2 = (1 / 8 : ℝ) * (ρ * v_max) * v_max := by ring
        _ = (1 / 8 : ℝ) * (η₁ / 16) * v_max := by rw [hρv]
    nlinarith only [h1, h2, hv_max, hη₁_pos]
  obtain ⟨m₀, hm₀⟩ := exists_int_abs_eq_circDist (α + (k₀.1 : ℝ) / (P.numVertices : ℝ)) t_star
  let t₀ : ℝ := α + (k₀.1 : ℝ) / (P.numVertices : ℝ) - (m₀ : ℝ)
  have ht₀_near : |t₀ - t_star| ≤ 1 / (P.numVertices : ℝ) := by
    change |α + (k₀.1 : ℝ) / (P.numVertices : ℝ) - (m₀ : ℝ) - t_star| ≤ _
    rw [show α + (k₀.1 : ℝ) / (P.numVertices : ℝ) - (m₀ : ℝ) - t_star =
        α + (k₀.1 : ℝ) / (P.numVertices : ℝ) - t_star - (m₀ : ℝ) by ring, hm₀]
    exact hk₀_near
  have hP_pos_k₀ : P.vertex k₀ = γ.pos t₀ := by
    rw [hP_vert]; dsimp only [inscribedPolygonShift]
    rw [show α + (k₀.1 : ℝ) / (P.numVertices : ℝ) = t₀ + (m₀ : ℝ) by dsimp only [t₀]; ring, γ.pos_add_int]
  have hP_pos_k₀1 : P.vertex (P.nextIdx k₀) = γ.pos (t₀ + 1 / (P.numVertices : ℝ)) := by
    rw [γ.normalBox_next_vertex hP_vert k₀]
    rw [show α + (k₀.1 : ℝ) / (P.numVertices : ℝ) + 1 / (P.numVertices : ℝ) =
        (t₀ + 1 / (P.numVertices : ℝ)) + (m₀ : ℝ) by dsimp only [t₀]; ring, γ.pos_add_int]
  have hsrc_e0 : G.pos (G.src e₀) = P.vertex k₀ := congrArg Subtype.val (P.knotVertex_zero k₀)
  have htgt_e0 : G.pos (G.tgt e₀) = P.vertex (P.nextIdx k₀) := by
    have heq : P.knotVertex k₀ 1 (by rw [P.knotList_length]; omega) =
        P.knotVertex k₀ (P.numSub k₀) (by rw [P.knotList_length]; omega) := by congr 1; exact hk₀_sub.symm
    exact congrArg Subtype.val (heq.trans (P.knotVertex_last k₀))
  let m_n := G.dartMid (e₀, true)
  have hm_n_eq : m_n = segPos (P.vertex k₀) (P.vertex (P.nextIdx k₀)) (1 / 2) := by
    change segPos (G.pos (G.src e₀)) (G.pos (G.tgt e₀)) (1 / 2) = _; rw [hsrc_e0, htgt_e0]
  have hε_le : v_min ^ 2 / (32 * v_max) ≤ v_min ^ 2 / (16 * v_max) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [hv_max])
  have hΔf_pos : 0 < dot2 (sub2 (P.vertex (P.nextIdx k₀)) (P.vertex k₀)) v₀ := by
    rw [hP_pos_k₀, hP_pos_k₀1]
    have hle01 : t₀ ≤ t₀ + 1 / (P.numVertices : ℝ) := by linarith only [h1n_pos]
    have h := γ.dot2_chord_vel_ge (t₀ := t_star) (a := t₀) (b := t₀ + 1 / (P.numVertices : ℝ))
      hv_min hv_le hle01 hnorm_v0.1 hnorm_v0.2 hε_le fun s hs => hvar s (by
        have h1 := abs_le.mp ht₀_near
        rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hs.1, hs.2, h1n_δ, hδ₁_pos])
    have hpos : (0 : ℝ) < (3 / 4 : ℝ) * v_min ^ 2 * (1 / (P.numVertices : ℝ)) := by positivity
    linarith only [h, hpos, show t₀ + 1 / (P.numVertices : ℝ) - t₀ = 1 / (P.numVertices : ℝ) by ring]
  have hm_n_coords : |m_n.1 - p₀.1| ≤ 2 * v_max / (P.numVertices : ℝ) ∧
      |m_n.2 - p₀.2| ≤ 2 * v_max / (P.numVertices : ℝ) := by
    have hlip0 := γ.pos_lip hv_max.le (fun t => (hbnd t).2) t_star t₀
    have hlip1 := γ.pos_lip hv_max.le (fun t => (hbnd t).2) t_star (t₀ + 1 / (P.numVertices : ℝ))
    have ht1_near : |t₀ + 1 / (P.numVertices : ℝ) - t_star| ≤ 2 / (P.numVertices : ℝ) := by
      have h1 := abs_le.mp ht₀_near
      rw [abs_le]; constructor <;>
        linarith only [h1.1, h1.2, h1n_pos, show (2 : ℝ) / (P.numVertices : ℝ) = 2 * (1 / (P.numVertices : ℝ)) by ring]
    have h12_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    have hle12 : v_max * (1 / (P.numVertices : ℝ)) ≤ 2 * v_max / (P.numVertices : ℝ) := by
      have : 0 ≤ v_max / (P.numVertices : ℝ) := by positivity
      linarith only [this, show v_max * (1 / (P.numVertices : ℝ)) = v_max / (P.numVertices : ℝ) by ring,
        show 2 * v_max / (P.numVertices : ℝ) = 2 * (v_max / (P.numVertices : ℝ)) by ring]
    have h2eq : v_max * (2 / (P.numVertices : ℝ)) = 2 * v_max / (P.numVertices : ℝ) := by ring
    rw [hm_n_eq, hP_pos_k₀, hP_pos_k₀1]
    constructor
    · rw [show (segPos (γ.pos t₀) (γ.pos (t₀ + 1 / (P.numVertices : ℝ))) (1 / 2)).1 - p₀.1 =
          (1 - 1 / 2 : ℝ) * ((γ.pos t₀).1 - p₀.1) +
          (1 / 2 : ℝ) * ((γ.pos (t₀ + 1 / (P.numVertices : ℝ))).1 - p₀.1) by unfold segPos; ring]
      exact abs_convex_le h12_mem
        ((hlip0.1.trans (mul_le_mul_of_nonneg_left ht₀_near hv_max.le)).trans hle12)
        ((hlip1.1.trans (mul_le_mul_of_nonneg_left ht1_near hv_max.le)).trans h2eq.le)
    · rw [show (segPos (γ.pos t₀) (γ.pos (t₀ + 1 / (P.numVertices : ℝ))) (1 / 2)).2 - p₀.2 =
          (1 - 1 / 2 : ℝ) * ((γ.pos t₀).2 - p₀.2) +
          (1 / 2 : ℝ) * ((γ.pos (t₀ + 1 / (P.numVertices : ℝ))).2 - p₀.2) by unfold segPos; ring]
      exact abs_convex_le h12_mem
        ((hlip0.2.trans (mul_le_mul_of_nonneg_left ht₀_near hv_max.le)).trans hle12)
        ((hlip1.2.trans (mul_le_mul_of_nonneg_left ht1_near hv_max.le)).trans h2eq.le)
  have h2vn_η : 2 * v_max / (P.numVertices : ℝ) < η₁ / 8 := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 16 * v_max)).mp h1n_η
    linarith only [h, show 1 / (P.numVertices : ℝ) * (16 * v_max) = 8 * (2 * v_max / (P.numVertices : ℝ)) by ring]
  have h2vn_r : 2 * v_max / (P.numVertices : ℝ) < r / 2 := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * v_max)).mp h1n_r
    linarith only [h, show 1 / (P.numVertices : ℝ) * (4 * v_max) = 2 * (2 * v_max / (P.numVertices : ℝ)) by ring]
  have h4n_ρ : 4 * v_max ^ 2 / (P.numVertices : ℝ) < (1 / 8 : ℝ) * ρ * v_min ^ 2 := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 32 * v_max ^ 2)).mp h1n_ρ
    linarith only [h, show 1 / (P.numVertices : ℝ) * (32 * v_max ^ 2) = 8 * (4 * v_max ^ 2 / (P.numVertices : ℝ)) by ring]
  have hm_n_dist : dist m_n p₀ < η₁ / 8 := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by rw [Real.dist_eq]; linarith only [hm_n_coords.1, h2vn_η],
           by rw [Real.dist_eq]; linarith only [hm_n_coords.2, h2vn_η]⟩
  have hboth : ∀ (b : Bool),
      let sgn : ℝ := if b then 1 else -1
      let qS := add2 p₀ (smul2 (sgn * ρ) n₀)
      let QS := Set.Ioo (qS.1 - r) (qS.1 + r) ×ˢ Set.Ioo (qS.2 - r) (qS.2 + r)
      QS ⊆ G.faceRegion hconn hne (permOrbitMk G.φ (e₀, b)) := by
    intro b sgn qS QS z hz
    have hsgn_sq : sgn ^ 2 = 1 := by cases b <;> norm_num [sgn]
    have hsgn_abs : |sgn| = 1 := by cases b <;> norm_num [sgn]
    let d : P.Edge × Bool := (e₀, b)
    let p_mid := add2 m_n (smul2 (sgn * ρ) n₀)
    set Δf := dot2 (sub2 (P.vertex (P.nextIdx k₀)) (P.vertex k₀)) v₀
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
      constructor
      · rw [Real.dist_eq, h1, abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos hρ_pos, abs_neg]
        nlinarith only [hv0_c2, hρ_pos, hρv]
      · rw [Real.dist_eq, h2, abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos hρ_pos]
        nlinarith only [hv0_c1, hρ_pos, hρv]
    have hlo_dist : dist (G.leftOffset d ε_t) m_n ≤ η₁ / 16 := by
      have hmid_eq : G.dartMid d = m_n := G.dartMid_eq_edgeMid d
      have hε_η : ε_t ≤ η₁ / 16 := (min_le_right _ _).trans (min_le_right _ _)
      rw [Prod.dist_eq, max_le_iff]
      constructor
      · rw [Real.dist_eq]; dsimp only [StraightLineGraph.leftOffset, add2, smul2]; rw [hmid_eq]
        rw [show m_n.1 + ε_t * (G.leftNormal d).1 - m_n.1 = ε_t * (G.leftNormal d).1 by ring,
          abs_mul, abs_of_pos hε_t_pos]; nlinarith only [hln.1, hε_η, hε_t_pos]
      · rw [Real.dist_eq]; dsimp only [StraightLineGraph.leftOffset, add2, smul2]; rw [hmid_eq]
        rw [show m_n.2 + ε_t * (G.leftNormal d).2 - m_n.2 = ε_t * (G.leftNormal d).2 by ring,
          abs_mul, abs_of_pos hε_t_pos]; nlinarith only [hln.2, hε_η, hε_t_pos]
    have hp_mid_dist : dist p_mid p₀ < η₁ / 2 := by
      linarith only [dist_triangle p_mid m_n p₀, hρn_dist, hm_n_dist, hη₁_pos]
    have hlo_p₀_dist : dist (G.leftOffset d ε_t) p₀ < η₁ / 2 := by
      linarith only [dist_triangle (G.leftOffset d ε_t) m_n p₀, hlo_dist, hm_n_dist, hη₁_pos]
    have hz_p₀_dist : dist z p₀ < η₁ / 2 := by
      have hzq : dist z qS < r := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨by rw [Real.dist_eq, abs_lt]; constructor <;> linarith only [hz.1.1, hz.1.2],
               by rw [Real.dist_eq, abs_lt]; constructor <;> linarith only [hz.2.1, hz.2.2]⟩
      have hqp : dist qS p₀ ≤ η₁ / 16 := by
        have h1 : qS.1 - p₀.1 = p_mid.1 - m_n.1 := by dsimp only [qS, p_mid, add2, smul2]; ring
        have h2 : qS.2 - p₀.2 = p_mid.2 - m_n.2 := by dsimp only [qS, p_mid, add2, smul2]; ring
        simpa [Prod.dist_eq, Real.dist_eq, h1, h2] using hρn_dist
      linarith only [dist_triangle z qS p₀, hzq, hqp, hr_le_η, hη₁_pos]
    -- Segment 2: `[G.leftOffset d ε_t, p_mid]` misses `G.graphImage`.
    have hpath2 : G.PolyPathDisjoint (G.leftOffset d ε_t) p_mid := by
      refine StraightLineGraph.PolyPathDisjoint.seg ?_
      rw [P.graphImage_eq_loopImage, Set.disjoint_left]
      rintro x hxP hxseg
      rcases Set.mem_iUnion.mp hxP with ⟨k, hxk⟩
      by_cases hfar_k : δ₁ / 2 ≤ circDist (α + (k.1 : ℝ) / (P.numVertices : ℝ)) t_star
      · exact γ.normalBox_miss_far hv_max (fun t => (hbnd t).2) hP_vert hfar h1n_η k hfar_k
          (dist_closedSeg_lt hlo_p₀_dist hp_mid_dist hxseg) hxk
      · push Not at hfar_k
        by_cases hk0 : k = k₀
        · rw [hk0] at hxk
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
            have hdv_eq : G.dartVel d = smul2 sgn (sub2 (P.vertex (P.nextIdx k₀)) (P.vertex k₀)) := by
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
              show cross2 (smul2 sgn (sub2 (P.vertex (P.nextIdx k₀)) (P.vertex k₀))) n₀ = sgn * Δf by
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
              rw [G.closedSeg_dartSeg d, hsrc_e0, htgt_e0]; exact hxk
            rcases hmem_e0 with ⟨s, _, hs⟩; rw [← hs]; unfold cross2 StraightLineGraph.dartVel sub2 segPos; ring
          linarith only [hcr_x_pos, hcr_x_zero]
        · have hf_lo : 0 < dot2 (sub2 (G.leftOffset d ε_t) (P.vertex k₀)) v₀ ∧
              dot2 (sub2 (G.leftOffset d ε_t) (P.vertex k₀)) v₀ < Δf := by
            have hmid_f : dot2 (sub2 m_n (P.vertex k₀)) v₀ = Δf / 2 := by
              rw [hm_n_eq]; dsimp only [Δf]; unfold dot2 sub2 segPos; ring
            have hdiff : dot2 (sub2 (G.leftOffset d ε_t) (P.vertex k₀)) v₀ - Δf / 2 =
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
          have hf_mid : dot2 (sub2 p_mid (P.vertex k₀)) v₀ = Δf / 2 := by
            dsimp only [p_mid]; rw [hm_n_eq]; dsimp only [Δf, n₀]; unfold dot2 sub2 add2 smul2 segPos; ring
          rcases hxseg with ⟨u, hu, rfl⟩
          have hf_x_in : 0 < dot2 (sub2 (segPos (G.leftOffset d ε_t) p_mid u) (P.vertex k₀)) v₀ ∧
              dot2 (sub2 (segPos (G.leftOffset d ε_t) p_mid u) (P.vertex k₀)) v₀ < Δf := by
            rw [show dot2 (sub2 (segPos (G.leftOffset d ε_t) p_mid u) (P.vertex k₀)) v₀ =
                (1 - u) * dot2 (sub2 (G.leftOffset d ε_t) (P.vertex k₀)) v₀ +
                u * dot2 (sub2 p_mid (P.vertex k₀)) v₀ by unfold dot2 sub2 segPos; ring, hf_mid]
            constructor
            · rcases eq_or_lt_of_le hu.1 with rfl | hu0
              · simpa using hf_lo.1
              · nlinarith only [hu0, hu.2, hf_lo.1, hΔf_pos]
            · rcases eq_or_lt_of_le hu.1 with rfl | hu0
              · simpa using hf_lo.2
              · nlinarith only [hu0, hu.2, hf_lo.2, hΔf_pos]
          obtain ⟨s_k, hsk_near, hPk, hPk1, hsep_k⟩ := γ.normalBox_local_seg hP_vert k₀ k m₀ hfar_k
          rcases hxk with ⟨w, hw, hwx⟩
          rcases hsep_k hk0 with hleft | hright
          · have hle1 : dot2 (sub2 (P.vertex k) (P.vertex k₀)) v₀ ≤ 0 := by
              rw [hPk, hP_pos_k₀]
              have hsk_le : s_k ≤ t₀ := by linarith only [hleft, h1n_pos]
              have hge := γ.dot2_chord_vel_ge (t₀ := t_star) (a := s_k) (b := t₀) hv_min hv_le hsk_le
                hnorm_v0.1 hnorm_v0.2 hε_le fun s hs => hvar s (by
                  have h1 := abs_lt.mp hsk_near; have h2 := abs_le.mp ht₀_near
                  rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hs.1, hs.2, h1n_δ, hδ₁_pos])
              have hflip : dot2 (sub2 (γ.pos s_k) (γ.pos t₀)) v₀ = -dot2 (sub2 (γ.pos t₀) (γ.pos s_k)) v₀ := by
                unfold dot2 sub2; ring
              have hnn : 0 ≤ (3 / 4 : ℝ) * v_min ^ 2 * (t₀ - s_k) :=
                mul_nonneg (by positivity) (sub_nonneg.mpr hsk_le)
              linarith only [hge, hflip, hnn]
            have hle2 : dot2 (sub2 (P.vertex (P.nextIdx k)) (P.vertex k₀)) v₀ ≤ 0 := by
              rw [hPk1, hP_pos_k₀]
              have hge := γ.dot2_chord_vel_ge (t₀ := t_star) (a := s_k + 1 / (P.numVertices : ℝ)) (b := t₀)
                hv_min hv_le hleft hnorm_v0.1 hnorm_v0.2 hε_le fun s hs => hvar s (by
                  have h1 := abs_lt.mp hsk_near; have h2 := abs_le.mp ht₀_near
                  rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hs.1, hs.2, h1n_δ, hδ₁_pos])
              have hflip : dot2 (sub2 (γ.pos (s_k + 1 / (P.numVertices : ℝ))) (γ.pos t₀)) v₀ =
                  -dot2 (sub2 (γ.pos t₀) (γ.pos (s_k + 1 / (P.numVertices : ℝ)))) v₀ := by
                unfold dot2 sub2; ring
              have hnn : 0 ≤ (3 / 4 : ℝ) * v_min ^ 2 * (t₀ - (s_k + 1 / (P.numVertices : ℝ))) :=
                mul_nonneg (by positivity) (sub_nonneg.mpr hleft)
              linarith only [hge, hflip, hnn]
            have hle_x : dot2 (sub2 (segPos (G.leftOffset d ε_t) p_mid u) (P.vertex k₀)) v₀ ≤ 0 := by
              rw [← hwx, show dot2 (sub2 (segPos (P.vertex k) (P.vertex (P.nextIdx k)) w) (P.vertex k₀)) v₀ =
                  (1 - w) * dot2 (sub2 (P.vertex k) (P.vertex k₀)) v₀ +
                  w * dot2 (sub2 (P.vertex (P.nextIdx k)) (P.vertex k₀)) v₀ by unfold dot2 sub2 segPos; ring]
              nlinarith only [hw.1, hw.2, hle1, hle2]
            linarith only [hf_x_in.1, hle_x]
          · have hge1 : Δf ≤ dot2 (sub2 (P.vertex k) (P.vertex k₀)) v₀ := by
              have hdiff : dot2 (sub2 (P.vertex k) (P.vertex k₀)) v₀ - Δf =
                  dot2 (sub2 (P.vertex k) (P.vertex (P.nextIdx k₀))) v₀ := by
                dsimp only [Δf]; unfold dot2 sub2; ring
              rw [hPk, hP_pos_k₀1] at hdiff
              have hge := γ.dot2_chord_vel_ge (t₀ := t_star) (a := t₀ + 1 / (P.numVertices : ℝ)) (b := s_k)
                hv_min hv_le hright hnorm_v0.1 hnorm_v0.2 hε_le fun s hs => hvar s (by
                  have h1 := abs_lt.mp hsk_near; have h2 := abs_le.mp ht₀_near
                  rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hs.1, hs.2, h1n_δ, hδ₁_pos])
              have hnn : 0 ≤ (3 / 4 : ℝ) * v_min ^ 2 * (s_k - (t₀ + 1 / (P.numVertices : ℝ))) :=
                mul_nonneg (by positivity) (sub_nonneg.mpr hright)
              rw [hPk]; linarith only [hdiff, hge, hnn]
            have hge2 : Δf ≤ dot2 (sub2 (P.vertex (P.nextIdx k)) (P.vertex k₀)) v₀ := by
              have hdiff : dot2 (sub2 (P.vertex (P.nextIdx k)) (P.vertex k₀)) v₀ - Δf =
                  dot2 (sub2 (P.vertex (P.nextIdx k)) (P.vertex (P.nextIdx k₀))) v₀ := by
                dsimp only [Δf]; unfold dot2 sub2; ring
              rw [hPk1, hP_pos_k₀1] at hdiff
              have hle' : t₀ + 1 / (P.numVertices : ℝ) ≤ s_k + 1 / (P.numVertices : ℝ) := by
                linarith only [hright, h1n_pos]
              have hge := γ.dot2_chord_vel_ge (t₀ := t_star) (a := t₀ + 1 / (P.numVertices : ℝ))
                (b := s_k + 1 / (P.numVertices : ℝ)) hv_min hv_le hle'
                hnorm_v0.1 hnorm_v0.2 hε_le fun s hs => hvar s (by
                  have h1 := abs_lt.mp hsk_near; have h2 := abs_le.mp ht₀_near
                  rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hs.1, hs.2, h1n_δ, hδ₁_pos])
              have hnn : 0 ≤ (3 / 4 : ℝ) * v_min ^ 2 * ((s_k + 1 / (P.numVertices : ℝ)) - (t₀ + 1 / (P.numVertices : ℝ))) :=
                mul_nonneg (by positivity) (sub_nonneg.mpr hle')
              rw [hPk1]; linarith only [hdiff, hge, hnn]
            have hge_x : Δf ≤ dot2 (sub2 (segPos (G.leftOffset d ε_t) p_mid u) (P.vertex k₀)) v₀ := by
              rw [← hwx, show dot2 (sub2 (segPos (P.vertex k) (P.vertex (P.nextIdx k)) w) (P.vertex k₀)) v₀ =
                  (1 - w) * dot2 (sub2 (P.vertex k) (P.vertex k₀)) v₀ +
                  w * dot2 (sub2 (P.vertex (P.nextIdx k)) (P.vertex k₀)) v₀ by unfold dot2 sub2 segPos; ring]
              nlinarith only [hw.1, hw.2, hge1, hge2]
            linarith only [hf_x_in.2, hge_x]
    -- Segment 3: `[p_mid, z]` misses `G.graphImage`.
    have hpath3 : G.PolyPathDisjoint p_mid z := by
      refine StraightLineGraph.PolyPathDisjoint.seg ?_
      rw [P.graphImage_eq_loopImage, Set.disjoint_left]
      rintro x hxP hxseg
      rcases Set.mem_iUnion.mp hxP with ⟨k, hxk⟩
      by_cases hfar_k : δ₁ / 2 ≤ circDist (α + (k.1 : ℝ) / (P.numVertices : ℝ)) t_star
      · exact γ.normalBox_miss_far hv_max (fun t => (hbnd t).2) hP_vert hfar h1n_η k hfar_k
          (dist_closedSeg_lt hp_mid_dist hz_p₀_dist hxseg) hxk
      · push Not at hfar_k
        have hx_near_qS : |x.1 - qS.1| < r ∧ |x.2 - qS.2| < r := by
          rcases hxseg with ⟨u, hu, rfl⟩
          have hp_q : |p_mid.1 - qS.1| < r ∧ |p_mid.2 - qS.2| < r := by
            rw [show p_mid.1 - qS.1 = m_n.1 - p₀.1 by dsimp only [p_mid, qS, add2, smul2]; ring,
                show p_mid.2 - qS.2 = m_n.2 - p₀.2 by dsimp only [p_mid, qS, add2, smul2]; ring]
            exact ⟨by linarith only [hm_n_coords.1, h2vn_r, hr_pos],
                   by linarith only [hm_n_coords.2, h2vn_r, hr_pos]⟩
          have hz_q : |z.1 - qS.1| < r ∧ |z.2 - qS.2| < r :=
            ⟨abs_lt.mpr ⟨by linarith only [hz.1.1], by linarith only [hz.1.2]⟩,
             abs_lt.mpr ⟨by linarith only [hz.2.1], by linarith only [hz.2.2]⟩⟩
          exact ⟨by rw [show (segPos p_mid z u).1 - qS.1 = (1 - u) * (p_mid.1 - qS.1) + u * (z.1 - qS.1) by unfold segPos; ring]
                    exact abs_convex_lt hu hp_q.1 hz_q.1,
                 by rw [show (segPos p_mid z u).2 - qS.2 = (1 - u) * (p_mid.2 - qS.2) + u * (z.2 - qS.2) by unfold segPos; ring]
                    exact abs_convex_lt hu hp_q.2 hz_q.2⟩
        have hdot_x_n : (3 / 4 : ℝ) * ρ * v_min ^ 2 ≤ |dot2 (sub2 x p₀) n₀| := by
          have hrew : dot2 (sub2 x p₀) n₀ = sgn * ρ * normSq2 v₀ + dot2 (sub2 x qS) n₀ := by
            unfold dot2 sub2 normSq2; dsimp only [qS, add2, smul2, n₀]; ring
          have herr : |dot2 (sub2 x qS) n₀| ≤ 2 * r * v_max := by
            unfold dot2 sub2; dsimp only [n₀]
            have h1 : |(x.1 - qS.1) * (-v₀.2)| ≤ r * v_max := by
              rw [abs_mul, abs_neg]; exact mul_le_mul hx_near_qS.1.le hv0_c2 (abs_nonneg _) hr_pos.le
            have h2 : |(x.2 - qS.2) * v₀.1| ≤ r * v_max := by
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
          have h1 : |(x.1 - qS.1) * v₀.1| ≤ r * v_max := by
            rw [abs_mul]; exact mul_le_mul hx_near_qS.1.le hv0_c1 (abs_nonneg _) hr_pos.le
          have h2 : |(x.2 - qS.2) * v₀.2| ≤ r * v_max := by
            rw [abs_mul]; exact mul_le_mul hx_near_qS.2.le hv0_c2 (abs_nonneg _) hr_pos.le
          linarith only [abs_add_le ((x.1 - qS.1) * v₀.1) ((x.2 - qS.2) * v₀.2), h1, h2, h2rv]
        obtain ⟨s_k, hsk_near, hPk, hPk1, _⟩ := γ.normalBox_local_seg hP_vert k₀ k m₀ hfar_k
        have hs1_le : |s_k - t_star| ≤ δ₁ := by linarith only [hsk_near, hδ₁_pos]
        have hs2_le : |s_k + 1 / (P.numVertices : ℝ) - t_star| ≤ δ₁ := by
          have h1 := abs_lt.mp hsk_near
          rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h1n_δ, hδ₁_pos, h1n_pos]
        have hc1 := γ.normalBox_cone_pt hv_min hv_le hnorm_v0 hvar hs1_le
        have hc2 := γ.normalBox_cone_pt hv_min hv_le hnorm_v0 hvar hs2_le
        rcases hxk with ⟨w, hw, hwx⟩
        have hcone_x : |dot2 (sub2 x p₀) n₀| ≤
            (1 / 12 : ℝ) * |dot2 (sub2 x p₀) v₀| + 4 * v_max ^ 2 / (P.numVertices : ℝ) := by
          rw [← hwx, hPk, hPk1,
            show dot2 (sub2 (segPos (γ.pos s_k) (γ.pos (s_k + 1 / (P.numVertices : ℝ))) w) p₀) n₀ =
              (1 - w) * dot2 (sub2 (γ.pos s_k) p₀) n₀ +
              w * dot2 (sub2 (γ.pos (s_k + 1 / (P.numVertices : ℝ))) p₀) n₀ by unfold dot2 sub2 segPos; ring,
            show dot2 (sub2 (segPos (γ.pos s_k) (γ.pos (s_k + 1 / (P.numVertices : ℝ))) w) p₀) v₀ =
              (1 - w) * dot2 (sub2 (γ.pos s_k) p₀) v₀ +
              w * dot2 (sub2 (γ.pos (s_k + 1 / (P.numVertices : ℝ))) p₀) v₀ by unfold dot2 sub2 segPos; ring]
          have hw1 : 0 ≤ 1 - w := by linarith only [hw.2]
          have h12_n : |(1 - w) * dot2 (sub2 (γ.pos s_k) p₀) n₀ +
              w * dot2 (sub2 (γ.pos (s_k + 1 / (P.numVertices : ℝ))) p₀) n₀| ≤
              (1 / 16 : ℝ) * v_min ^ 2 * ((1 - w) * |s_k - t_star| +
                w * |s_k + 1 / (P.numVertices : ℝ) - t_star|) := by
            calc |(1 - w) * dot2 (sub2 (γ.pos s_k) p₀) n₀ +
                  w * dot2 (sub2 (γ.pos (s_k + 1 / (P.numVertices : ℝ))) p₀) n₀|
                ≤ |(1 - w) * dot2 (sub2 (γ.pos s_k) p₀) n₀| +
                  |w * dot2 (sub2 (γ.pos (s_k + 1 / (P.numVertices : ℝ))) p₀) n₀| := abs_add_le _ _
              _ = (1 - w) * |dot2 (sub2 (γ.pos s_k) p₀) n₀| +
                  w * |dot2 (sub2 (γ.pos (s_k + 1 / (P.numVertices : ℝ))) p₀) n₀| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg hw1, abs_of_nonneg hw.1]
              _ ≤ (1 - w) * ((1 / 16 : ℝ) * v_min ^ 2 * |s_k - t_star|) +
                  w * ((1 / 16 : ℝ) * v_min ^ 2 * |s_k + 1 / (P.numVertices : ℝ) - t_star|) := by
                  nlinarith only [hc1.1, hc2.1, hw1, hw.1]
              _ = (1 / 16 : ℝ) * v_min ^ 2 * ((1 - w) * |s_k - t_star| +
                  w * |s_k + 1 / (P.numVertices : ℝ) - t_star|) := by ring
          by_cases hge_t : t_star ≤ s_k
          · have hge_t2 : t_star ≤ s_k + 1 / (P.numVertices : ℝ) := by linarith only [hge_t, h1n_pos]
            have hv_pos : (3 / 4 : ℝ) * v_min ^ 2 * ((1 - w) * (s_k - t_star) +
                w * (s_k + 1 / (P.numVertices : ℝ) - t_star)) ≤
                (1 - w) * dot2 (sub2 (γ.pos s_k) p₀) v₀ +
                w * dot2 (sub2 (γ.pos (s_k + 1 / (P.numVertices : ℝ))) p₀) v₀ := by
              nlinarith only [hc1.2.1 hge_t, hc2.2.1 hge_t2, hw1, hw.1]
            rw [abs_of_nonneg (sub_nonneg.mpr hge_t), abs_of_nonneg (sub_nonneg.mpr hge_t2)] at h12_n
            have habs_ge := hv_pos.trans (le_abs_self _)
            have h4nn : 0 ≤ 4 * v_max ^ 2 / (P.numVertices : ℝ) := by positivity
            linarith only [h12_n, habs_ge, h4nn]
          · by_cases hle_t2 : s_k + 1 / (P.numVertices : ℝ) ≤ t_star
            · have hle_t1 : s_k ≤ t_star := by linarith only [hle_t2, h1n_pos]
              have hv_neg : (1 - w) * dot2 (sub2 (γ.pos s_k) p₀) v₀ +
                  w * dot2 (sub2 (γ.pos (s_k + 1 / (P.numVertices : ℝ))) p₀) v₀ ≤
                  -(3 / 4 : ℝ) * v_min ^ 2 * ((1 - w) * (t_star - s_k) +
                    w * (t_star - (s_k + 1 / (P.numVertices : ℝ)))) := by
                nlinarith only [hc1.2.2 hle_t1, hc2.2.2 hle_t2, hw1, hw.1]
              rw [abs_sub_comm s_k, abs_of_nonneg (sub_nonneg.mpr hle_t1),
                abs_sub_comm (s_k + 1 / (P.numVertices : ℝ)), abs_of_nonneg (sub_nonneg.mpr hle_t2)] at h12_n
              have habs_ge := (show (3 / 4 : ℝ) * v_min ^ 2 * ((1 - w) * (t_star - s_k) +
                  w * (t_star - (s_k + 1 / (P.numVertices : ℝ)))) ≤ -((1 - w) * dot2 (sub2 (γ.pos s_k) p₀) v₀ +
                  w * dot2 (sub2 (γ.pos (s_k + 1 / (P.numVertices : ℝ))) p₀) v₀) by linarith only [hv_neg]).trans
                (neg_le_abs _)
              have h4nn : 0 ≤ 4 * v_max ^ 2 / (P.numVertices : ℝ) := by positivity
              linarith only [h12_n, habs_ge, h4nn]
            · push Not at hge_t hle_t2
              have h1 : |s_k - t_star| ≤ 1 / (P.numVertices : ℝ) := by
                rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hge_t)]; linarith only [hle_t2]
              have h2 : |s_k + 1 / (P.numVertices : ℝ) - t_star| ≤ 1 / (P.numVertices : ℝ) := by
                rw [abs_of_pos (sub_pos.mpr hle_t2)]; linarith only [hge_t]
              have hcomb : (1 - w) * |s_k - t_star| + w * |s_k + 1 / (P.numVertices : ℝ) - t_star| ≤
                  1 / (P.numVertices : ℝ) := by nlinarith only [hw1, hw.1, h1, h2]
              have hvsq : v_min ^ 2 ≤ v_max ^ 2 := by nlinarith only [hv_min, hv_le]
              have h4 : (1 / 16 : ℝ) * v_min ^ 2 * (1 / (P.numVertices : ℝ)) ≤
                  4 * v_max ^ 2 / (P.numVertices : ℝ) := by
                rw [show (1 / 16 : ℝ) * v_min ^ 2 * (1 / (P.numVertices : ℝ)) =
                    (1 / 16 : ℝ) * v_min ^ 2 / (P.numVertices : ℝ) by ring]
                exact div_le_div_of_nonneg_right (by nlinarith only [hvsq, sq_nonneg v_min]) hn_rpos.le
              have h12_n' : (1 / 16 : ℝ) * v_min ^ 2 * ((1 - w) * |s_k - t_star| +
                  w * |s_k + 1 / (P.numVertices : ℝ) - t_star|) ≤ (1 / 16 : ℝ) * v_min ^ 2 * (1 / (P.numVertices : ℝ)) :=
                mul_le_mul_of_nonneg_left hcomb (by positivity)
              linarith only [h12_n, h12_n', h4,
                abs_nonneg ((1 - w) * dot2 (sub2 (γ.pos s_k) p₀) v₀ +
                  w * dot2 (sub2 (γ.pos (s_k + 1 / (P.numVertices : ℝ))) p₀) v₀)]
        have hρvsq : 0 < ρ * v_min ^ 2 := mul_pos hρ_pos (sq_pos_of_pos hv_min)
        linarith only [hdot_x_n, hdot_x_v, hcone_x, h4n_ρ, hρvsq]
    exact G.mem_faceRegion_of_polyPath hconn hne (G.dartLeftPt_mem_faceRegion hconn hne d)
      ((hpath1.trans hpath2).trans hpath3)
  exact ⟨by simpa using hboth true, by simpa using hboth false⟩

end RegularC1ClosedCurve

end

end SymmetryPhysics.YangMills2D.CurvedC1Approximation
