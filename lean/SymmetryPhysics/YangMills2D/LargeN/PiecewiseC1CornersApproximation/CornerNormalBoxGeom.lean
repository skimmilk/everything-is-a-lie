/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1CornersApproximation.CornerFaceAreaConv

/-!
# Piece-Local Tubular Cone and Separation Geometry at Arc Midpoints

Helper geometry for `CornerNormalBox.lean`:
- arc midpoint `arcMid` and uniform positive spatial separation `exists_sep_at_arcMid`,
- convexity helpers (`abs_convex_le`, `abs_convex_lt`, `dist_closedSeg_lt`),
- piece-local tangent-cone estimate (`piece_normalBox_cone_pt`),
- far-segment avoidance (`piece_normalBox_far_miss`) and inscribed-segment cone bound
  (`piece_normalBox_seg_cone_bound`).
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

/-! ### 1. Arc Midpoints and Uniform Spatial Separation -/

/-- Parameter midpoint `((γ.knot r).2 + γ.arcEnd r) / 2` strictly inside curved arc `r`. -/
def arcMid (γ : GenericPiecewiseC1Loop) (r : Fin γ.numArcs) : ℝ :=
  ((γ.knot r).2 + γ.arcEnd r) / 2

lemma arcMid_mem_Ioo (γ : GenericPiecewiseC1Loop) (r : Fin γ.numArcs) :
    γ.arcMid r ∈ Set.Ioo (γ.knot r).2 (γ.arcEnd r) := by
  have hlt := γ.knot_lt_arcEnd r
  exact ⟨by unfold arcMid; linarith, by unfold arcMid; linarith⟩

lemma arcMid_mem_Ioo_unit (γ : GenericPiecewiseC1Loop) (r : Fin γ.numArcs) :
    γ.arcMid r ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨(γ.knot_mem_Ico r).1.trans_lt (γ.arcMid_mem_Ioo r).1,
   (γ.arcMid_mem_Ioo r).2.trans_le (γ.arcEnd_le_one r)⟩

/-- Uniform positive spatial separation of `γ.piecePos (γ.knot r).1 (γ.arcMid r)` from all other
pieces and from all points on piece `(γ.knot r).1` at parameter distance `≥ δ`. -/
lemma exists_sep_at_arcMid (γ : GenericPiecewiseC1Loop) (r : Fin γ.numArcs)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (k : Fin γ.numPieces) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      (k ≠ (γ.knot r).1 ∨ δ ≤ |t - γ.arcMid r|) →
      η ≤ dist (γ.piecePos k t) (γ.piecePos (γ.knot r).1 (γ.arcMid r)) := by
  set k_r := (γ.knot r).1
  set t_m := γ.arcMid r
  have htm_ioo : t_m ∈ Set.Ioo (0 : ℝ) 1 := γ.arcMid_mem_Ioo_unit r
  have hpiece : ∀ k : Fin γ.numPieces, ∃ η : ℝ, 0 < η ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (k ≠ k_r ∨ δ ≤ |t - t_m|) →
        η ≤ dist (γ.piecePos k t) (γ.piecePos k_r t_m) := by
    intro k
    let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | k ≠ k_r ∨ δ ≤ |t - t_m|}
    have hS_closed : IsClosed S := by
      by_cases hk : k = k_r
      · have hS_eq : S = Set.Icc (0 : ℝ) 1 ∩ {t : ℝ | δ ≤ |t - t_m|} := by
          ext t; simp [S, hk]
        rw [hS_eq]
        exact isClosed_Icc.inter (isClosed_le continuous_const ((continuous_id.sub continuous_const).abs))
      · have hS_eq : S = Set.Icc (0 : ℝ) 1 := by
          ext t; exact ⟨fun h => h.1, fun h => ⟨h, Or.inl hk⟩⟩
        rw [hS_eq]; exact isClosed_Icc
    have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed (fun _ ht => ht.1)
    by_cases hneS : S.Nonempty
    · have hcont_p : ContinuousOn (γ.piecePos k) (Set.Icc (0 : ℝ) 1) := by
        have h1 : ContinuousOn (fun s => (γ.piecePos k s).1) (Set.Icc 0 1) := fun s hs =>
          (γ.piece_hasDeriv k s hs).1.continuousAt.continuousWithinAt
        have h2 : ContinuousOn (fun s => (γ.piecePos k s).2) (Set.Icc 0 1) := fun s hs =>
          (γ.piece_hasDeriv k s hs).2.continuousAt.continuousWithinAt
        exact h1.prodMk h2
      have hcont : ContinuousOn (fun t : ℝ => dist (γ.piecePos k t) (γ.piecePos k_r t_m)) S :=
        (continuous_dist.comp_continuousOn ((hcont_p.mono fun _ ht => ht.1).prodMk continuousOn_const))
      obtain ⟨t₀, ht₀S, hmin⟩ := hS_compact.exists_isMinOn hneS hcont
      have hpos : 0 < dist (γ.piecePos k t₀) (γ.piecePos k_r t_m) := by
        rw [dist_pos]; intro heq
        rcases eq_or_lt_of_le ht₀S.1.1 with rfl | ht0_pos
        · exact γ.corner_ne_interior k k_r htm_ioo heq
        · rcases eq_or_lt_of_le ht₀S.1.2 with rfl | ht0_lt1
          · rw [γ.piece_join k] at heq
            exact γ.corner_ne_interior (finNext γ.numPieces_pos k) k_r htm_ioo heq
          · have hne_pair : (k, t₀) ≠ (k_r, t_m) := by
              intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
              rcases ht₀S.2 with hne | hge
              · exact hne rfl
              · simp at hge; linarith only [hδ, hge]
            have hgp_ne : γ.globalParam (k, t₀) ≠ γ.globalParam (k_r, t_m) := fun h =>
              hne_pair (γ.globalParam_injOn_Ico ⟨ht0_pos.le, ht0_lt1⟩ ⟨htm_ioo.1.le, htm_ioo.2⟩ h)
            rcases lt_or_gt_of_ne hgp_ne with hlt | hgt
            · have hc := γ.selfIntersections_complete ht0_pos.le ht0_lt1 htm_ioo.1.le htm_ioo.2 hlt heq
              exact γ.no_knot_in_open_arc r (γ.arcMid_mem_Ioo r)
                ((γ.mem_allKnotsList_iff _).mpr (Or.inr ((γ.mem_crossingParams_iff _).mpr ⟨_, hc, Or.inr rfl⟩)))
            · have hc := γ.selfIntersections_complete htm_ioo.1.le htm_ioo.2 ht0_pos.le ht0_lt1 hgt heq.symm
              exact γ.no_knot_in_open_arc r (γ.arcMid_mem_Ioo r)
                ((γ.mem_allKnotsList_iff _).mpr (Or.inr ((γ.mem_crossingParams_iff _).mpr ⟨_, hc, Or.inl rfl⟩)))
      exact ⟨dist (γ.piecePos k t₀) (γ.piecePos k_r t_m), hpos, fun t ht hcond => hmin ⟨ht, hcond⟩⟩
    · exact ⟨1, zero_lt_one, fun t ht hcond => absurd ⟨t, ht, hcond⟩ hneS⟩
  choose η hη_pos hη_spec using hpiece
  let k₀ : Fin γ.numPieces := ⟨0, γ.numPieces_pos⟩
  let η₀ : ℝ := Finset.univ.inf' ⟨k₀, Finset.mem_univ k₀⟩ η
  exact ⟨η₀, (Finset.lt_inf'_iff _).mpr fun k _ => hη_pos k,
    fun k t ht hcond => (Finset.inf'_le η (Finset.mem_univ k)).trans (hη_spec k t ht hcond)⟩

/-! ### 2. Convexity and Piece-Local Cone Estimates -/

lemma abs_convex_le {u a b c : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (ha : |a| ≤ c) (hb : |b| ≤ c) : |(1 - u) * a + u * b| ≤ c := by
  have h1 : 0 ≤ 1 - u := by linarith only [hu.2]
  calc |(1 - u) * a + u * b|
      ≤ |(1 - u) * a| + |u * b| := abs_add_le _ _
    _ = (1 - u) * |a| + u * |b| := by rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg hu.1]
    _ ≤ (1 - u) * c + u * c := by nlinarith only [ha, hb, h1, hu.1]
    _ = c := by ring

lemma abs_convex_lt {u a b c : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (ha : |a| < c) (hb : |b| < c) : |(1 - u) * a + u * b| < c := by
  have h1 : 0 ≤ 1 - u := by linarith only [hu.2]
  have hle : |(1 - u) * a + u * b| ≤ (1 - u) * |a| + u * |b| :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg hu.1])
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · linarith only [hle, ha]
  · nlinarith only [hle, ha, hb, h1, hu0]

lemma dist_closedSeg_lt {a b p₀ x : ℝ × ℝ} {R : ℝ}
    (ha : dist a p₀ < R) (hb : dist b p₀ < R) (hx : x ∈ closedSeg a b) :
    dist x p₀ < R := by
  rcases hx with ⟨u, hu, rfl⟩
  rw [Prod.dist_eq, max_lt_iff] at ha hb ⊢
  rw [Real.dist_eq, Real.dist_eq] at ha hb ⊢
  exact ⟨by rw [show (segPos a b u).1 - p₀.1 = (1 - u) * (a.1 - p₀.1) + u * (b.1 - p₀.1) by unfold segPos; ring]
            exact abs_convex_lt hu ha.1 hb.1,
         by rw [show (segPos a b u).2 - p₀.2 = (1 - u) * (a.2 - p₀.2) + u * (b.2 - p₀.2) by unfold segPos; ring]
            exact abs_convex_lt hu ha.2 hb.2⟩

lemma piece_normalBox_cone_pt (γ : GenericPiecewiseC1Loop) (k : Fin γ.numPieces)
    {v_min v_max δ₁ t_star s : ℝ}
    (hv_min : 0 < v_min) (hv_le : v_min ≤ v_max)
    (ht_icc : t_star ∈ Set.Icc (0 : ℝ) 1) (hs_icc : s ∈ Set.Icc (0 : ℝ) 1)
    (hnorm : v_min ^ 2 ≤ normSq2 (γ.pieceVel k t_star) ∧ normSq2 (γ.pieceVel k t_star) ≤ v_max ^ 2)
    (hvar : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |τ - t_star| ≤ δ₁ →
      |(γ.pieceVel k τ).1 - (γ.pieceVel k t_star).1| ≤ v_min ^ 2 / (32 * v_max) ∧
      |(γ.pieceVel k τ).2 - (γ.pieceVel k t_star).2| ≤ v_min ^ 2 / (32 * v_max))
    (hs_near : |s - t_star| ≤ δ₁) :
    let p₀ := γ.piecePos k t_star
    let v₀ := γ.pieceVel k t_star
    let n₀ := (-v₀.2, v₀.1)
    |dot2 (sub2 (γ.piecePos k s) p₀) n₀| ≤ (1 / 16 : ℝ) * v_min ^ 2 * |s - t_star| ∧
    (t_star ≤ s → (3 / 4 : ℝ) * v_min ^ 2 * (s - t_star) ≤ dot2 (sub2 (γ.piecePos k s) p₀) v₀) ∧
    (s ≤ t_star → dot2 (sub2 (γ.piecePos k s) p₀) v₀ ≤ -(3 / 4 : ℝ) * v_min ^ 2 * (t_star - s)) := by
  intro p₀ v₀ n₀
  have hv_max : 0 < v_max := lt_of_lt_of_le hv_min hv_le
  have hv0_c1 : |v₀.1| ≤ v_max := abs_fst_le_of_normSq2_le hv_max.le hnorm.2
  have hv0_c2 : |v₀.2| ≤ v_max := abs_snd_le_of_normSq2_le hv_max.le hnorm.2
  have hε_le : v_min ^ 2 / (32 * v_max) ≤ v_min ^ 2 / (16 * v_max) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [hv_max])
  have hbd_chord : ∀ {a b : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → a ≤ b →
      |a - t_star| ≤ δ₁ → |b - t_star| ≤ δ₁ →
      |dot2 (sub2 (γ.piecePos k b) (γ.piecePos k a)) n₀| ≤ (1 / 16 : ℝ) * v_min ^ 2 * (b - a) ∧
      (3 / 4 : ℝ) * v_min ^ 2 * (b - a) ≤ dot2 (sub2 (γ.piecePos k b) (γ.piecePos k a)) v₀ := by
    intro a b ha hb hab haδ hbδ
    have hch := γ.piece_chord_approx k ha hb hab (v := v₀) (ε := v_min ^ 2 / (32 * v_max))
      fun τ hτ => hvar τ (Set.Icc_subset_Icc ha.1 hb.2 hτ) (by
        have h1 := abs_le.mp haδ; have h2 := abs_le.mp hbδ
        exact abs_le.mpr ⟨by linarith only [h1.1, hτ.1], by linarith only [h2.2, hτ.2]⟩)
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    constructor
    · have hrew : dot2 (sub2 (γ.piecePos k b) (γ.piecePos k a)) n₀ =
          (((γ.piecePos k b).1 - (γ.piecePos k a).1) - (b - a) * v₀.1) * (-v₀.2) +
          (((γ.piecePos k b).2 - (γ.piecePos k a).2) - (b - a) * v₀.2) * v₀.1 := by
        unfold dot2 sub2; dsimp only [n₀]; ring
      rw [hrew]
      have h1 : |(((γ.piecePos k b).1 - (γ.piecePos k a).1) - (b - a) * v₀.1) * (-v₀.2)| ≤
          (b - a) * (v_min ^ 2 / (32 * v_max)) * v_max := by
        rw [abs_mul, abs_neg]; exact mul_le_mul hch.1 hv0_c2 (abs_nonneg _) (by positivity)
      have h2 : |(((γ.piecePos k b).2 - (γ.piecePos k a).2) - (b - a) * v₀.2) * v₀.1| ≤
          (b - a) * (v_min ^ 2 / (32 * v_max)) * v_max := by
        rw [abs_mul]; exact mul_le_mul hch.2 hv0_c1 (abs_nonneg _) (by positivity)
      have hsimp : (b - a) * (v_min ^ 2 / (32 * v_max)) * v_max +
          (b - a) * (v_min ^ 2 / (32 * v_max)) * v_max = (1 / 16 : ℝ) * v_min ^ 2 * (b - a) := by
        field_simp [hv_max.ne']; ring
      have htri := abs_add_le
        ((((γ.piecePos k b).1 - (γ.piecePos k a).1) - (b - a) * v₀.1) * (-v₀.2))
        ((((γ.piecePos k b).2 - (γ.piecePos k a).2) - (b - a) * v₀.2) * v₀.1)
      linarith only [htri, h1, h2, hsimp]
    · exact γ.piece_dot2_chord_vel_ge k hv_min hv_le ha hb hab hnorm.1 hnorm.2 hε_le
        fun τ hτ => hvar τ (Set.Icc_subset_Icc ha.1 hb.2 hτ) (by
          have h1 := abs_le.mp haδ; have h2 := abs_le.mp hbδ
          exact abs_le.mpr ⟨by linarith only [h1.1, hτ.1], by linarith only [h2.2, hτ.2]⟩)
  have ht0 : |t_star - t_star| ≤ δ₁ := by
    rw [sub_self, abs_zero]; exact (abs_nonneg _).trans hs_near
  refine ⟨?_, fun hle => (hbd_chord ht_icc hs_icc hle ht0 hs_near).2, fun hle => ?_⟩
  · rcases le_total t_star s with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact (hbd_chord ht_icc hs_icc hle ht0 hs_near).1
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      have hflip : dot2 (sub2 (γ.piecePos k s) p₀) n₀ = -dot2 (sub2 p₀ (γ.piecePos k s)) n₀ := by
        unfold dot2 sub2; ring
      rw [hflip, abs_neg]
      exact (hbd_chord hs_icc ht_icc hle hs_near ht0).1
  · have h := (hbd_chord hs_icc ht_icc hle hs_near ht0).2
    have hflip : dot2 (sub2 (γ.piecePos k s) p₀) v₀ = -dot2 (sub2 p₀ (γ.piecePos k s)) v₀ := by
      unfold dot2 sub2; ring
    linarith only [h, hflip]

/-! ### 3. Far-Segment Avoidance and Near-Segment Cone Bound -/

/-- Any inscribed polygon segment `(k, j)` whose start parameter is far from `(k_r, t_star)` stays
at distance `≥ η₁ / 2` from `p₀ = γ.piecePos k_r t_star`. -/
lemma piece_normalBox_far_miss (γ : GenericPiecewiseC1Loop)
    (k_r : Fin γ.numPieces) {v_max δ₁ η₁ t_star : ℝ}
    (hv_max : 0 < v_max)
    (hbnd_hi : ∀ (k : Fin γ.numPieces) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      normSq2 (γ.pieceVel k t) ≤ v_max ^ 2)
    (hfar : ∀ (k : Fin γ.numPieces) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      (k ≠ k_r ∨ δ₁ / 2 ≤ |t - t_star|) →
      η₁ ≤ dist (γ.piecePos k t) (γ.piecePos k_r t_star))
    (part : CornerPreservingPartition γ.numPieces)
    (h2vH_η : 2 * v_max * part.mesh γ.numPieces_pos < η₁ / 8)
    (k : Fin γ.numPieces) (j : Fin (part.subCount k)) (x : ℝ × ℝ)
    (hfar_kj : k ≠ k_r ∨ δ₁ / 2 ≤ |part.node k j.castSucc - t_star|)
    (hx_near : dist x (γ.piecePos k_r t_star) < η₁ / 2)
    (hx_seg : x ∈ closedSeg (γ.piecePos k (part.node k j.castSucc))
        (γ.piecePos k (part.node k j.succ))) : False := by
  set p₀ := γ.piecePos k_r t_star
  set H := part.mesh γ.numPieces_pos
  have hH_pos : 0 < H := part.mesh_pos γ.numPieces_pos
  have hfar_a : η₁ ≤ dist (γ.piecePos k (part.node k j.castSucc)) p₀ :=
    hfar k (part.node k j.castSucc) (part.node_mem_Icc k j.castSucc) hfar_kj
  have hstep_dist : dist (γ.piecePos k (part.node k j.succ)) (γ.piecePos k (part.node k j.castSucc)) ≤ v_max * H := by
    have hd := γ.piece_dist_le k hv_max.le (hbnd_hi k)
      (part.node_mem_Icc k j.succ) (part.node_mem_Icc k j.castSucc)
    have habs : |part.node k j.succ - part.node k j.castSucc| ≤ H := by
      change |part.segLen k j| ≤ H
      rw [abs_of_pos (part.segLen_pos k j)]; exact part.segLen_le_mesh γ.numPieces_pos k j
    exact hd.trans (mul_le_mul_of_nonneg_left habs hv_max.le)
  rcases hx_seg with ⟨u, hu, rfl⟩
  have hx_a : dist (segPos (γ.piecePos k (part.node k j.castSucc)) (γ.piecePos k (part.node k j.succ)) u)
      (γ.piecePos k (part.node k j.castSucc)) ≤ v_max * H := by
    rw [Prod.dist_eq, max_le_iff] at hstep_dist ⊢
    rw [Real.dist_eq, Real.dist_eq] at hstep_dist ⊢
    have h1 : (segPos (γ.piecePos k (part.node k j.castSucc)) (γ.piecePos k (part.node k j.succ)) u).1 -
        (γ.piecePos k (part.node k j.castSucc)).1 =
        u * ((γ.piecePos k (part.node k j.succ)).1 - (γ.piecePos k (part.node k j.castSucc)).1) := by unfold segPos; ring
    have h2 : (segPos (γ.piecePos k (part.node k j.castSucc)) (γ.piecePos k (part.node k j.succ)) u).2 -
        (γ.piecePos k (part.node k j.castSucc)).2 =
        u * ((γ.piecePos k (part.node k j.succ)).2 - (γ.piecePos k (part.node k j.castSucc)).2) := by unfold segPos; ring
    rw [h1, h2, abs_mul, abs_mul, abs_of_nonneg hu.1]
    exact ⟨(mul_le_mul_of_nonneg_right hu.2 (abs_nonneg _)).trans (by simpa using hstep_dist.1),
           (mul_le_mul_of_nonneg_right hu.2 (abs_nonneg _)).trans (by simpa using hstep_dist.2)⟩
  have htri := dist_triangle (γ.piecePos k (part.node k j.castSucc))
    (segPos (γ.piecePos k (part.node k j.castSucc)) (γ.piecePos k (part.node k j.succ)) u) p₀
  rw [dist_comm (γ.piecePos k (part.node k j.castSucc))
    (segPos (γ.piecePos k (part.node k j.castSucc)) (γ.piecePos k (part.node k j.succ)) u)] at htri
  nlinarith only [htri, hfar_a, hx_a, hx_near, h2vH_η, hv_max, hH_pos]

/-- Any point `x` on a near inscribed polygon segment `(k_r, j)` lies inside the tangent cone
`|dot2 (x - p₀) n₀| ≤ (1 / 12) * |dot2 (x - p₀) v₀| + 4 * v_max ^ 2 * H`. -/
lemma piece_normalBox_seg_cone_bound (γ : GenericPiecewiseC1Loop)
    (k_r : Fin γ.numPieces) {v_min v_max δ₁ t_star : ℝ}
    (hv_min : 0 < v_min) (hv_le : v_min ≤ v_max) (hδ₁_pos : 0 < δ₁)
    (ht_icc : t_star ∈ Set.Icc (0 : ℝ) 1)
    (hnorm_v0 : v_min ^ 2 ≤ normSq2 (γ.pieceVel k_r t_star) ∧ normSq2 (γ.pieceVel k_r t_star) ≤ v_max ^ 2)
    (hvar : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |τ - t_star| ≤ δ₁ →
      |(γ.pieceVel k_r τ).1 - (γ.pieceVel k_r t_star).1| ≤ v_min ^ 2 / (32 * v_max) ∧
      |(γ.pieceVel k_r τ).2 - (γ.pieceVel k_r t_star).2| ≤ v_min ^ 2 / (32 * v_max))
    (part : CornerPreservingPartition γ.numPieces)
    (hH_δ : part.mesh γ.numPieces_pos < δ₁ / 8)
    (j : Fin (part.subCount k_r)) (hj_near : |part.node k_r j.castSucc - t_star| < δ₁ / 2)
    {x : ℝ × ℝ}
    (hxu : x ∈ closedSeg (γ.piecePos k_r (part.node k_r j.castSucc))
        (γ.piecePos k_r (part.node k_r j.succ))) :
    let p₀ := γ.piecePos k_r t_star
    let v₀ := γ.pieceVel k_r t_star
    let n₀ := (-v₀.2, v₀.1)
    |dot2 (sub2 x p₀) n₀| ≤ (1 / 12 : ℝ) * |dot2 (sub2 x p₀) v₀| + 4 * v_max ^ 2 * part.mesh γ.numPieces_pos := by
  intro p₀ v₀ n₀
  set H := part.mesh γ.numPieces_pos
  have hH_pos : 0 < H := part.mesh_pos γ.numPieces_pos
  set s₁ := part.node k_r j.castSucc; set s₂ := part.node k_r j.succ
  have hs1_le : |s₁ - t_star| ≤ δ₁ := by linarith only [hj_near, hδ₁_pos]
  have hs2_le : |s₂ - t_star| ≤ δ₁ := by
    have h1 := abs_lt.mp hj_near
    have hlen := part.segLen_le_mesh γ.numPieces_pos k_r j
    have hpos := part.segLen_pos k_r j
    unfold CornerPreservingPartition.segLen at hlen hpos
    exact abs_le.mpr ⟨by linarith only [h1.1, hpos, hδ₁_pos], by linarith only [h1.2, hlen, hH_δ, hδ₁_pos]⟩
  have hc1 := γ.piece_normalBox_cone_pt k_r hv_min hv_le ht_icc (part.node_mem_Icc k_r j.castSucc) hnorm_v0 hvar hs1_le
  have hc2 := γ.piece_normalBox_cone_pt k_r hv_min hv_le ht_icc (part.node_mem_Icc k_r j.succ) hnorm_v0 hvar hs2_le
  rcases hxu with ⟨w, hw, hwx⟩
  rw [← hwx,
    show dot2 (sub2 (segPos (γ.piecePos k_r s₁) (γ.piecePos k_r s₂) w) p₀) n₀ =
      (1 - w) * dot2 (sub2 (γ.piecePos k_r s₁) p₀) n₀ + w * dot2 (sub2 (γ.piecePos k_r s₂) p₀) n₀ by unfold dot2 sub2 segPos; ring,
    show dot2 (sub2 (segPos (γ.piecePos k_r s₁) (γ.piecePos k_r s₂) w) p₀) v₀ =
      (1 - w) * dot2 (sub2 (γ.piecePos k_r s₁) p₀) v₀ + w * dot2 (sub2 (γ.piecePos k_r s₂) p₀) v₀ by unfold dot2 sub2 segPos; ring]
  have hw1 : 0 ≤ 1 - w := by linarith only [hw.2]
  have h12_n : |(1 - w) * dot2 (sub2 (γ.piecePos k_r s₁) p₀) n₀ + w * dot2 (sub2 (γ.piecePos k_r s₂) p₀) n₀| ≤
      (1 / 16 : ℝ) * v_min ^ 2 * ((1 - w) * |s₁ - t_star| + w * |s₂ - t_star|) := by
    calc |(1 - w) * dot2 (sub2 (γ.piecePos k_r s₁) p₀) n₀ + w * dot2 (sub2 (γ.piecePos k_r s₂) p₀) n₀|
        ≤ (1 - w) * |dot2 (sub2 (γ.piecePos k_r s₁) p₀) n₀| + w * |dot2 (sub2 (γ.piecePos k_r s₂) p₀) n₀| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg hw1, abs_of_nonneg hw.1])
      _ ≤ (1 - w) * ((1 / 16 : ℝ) * v_min ^ 2 * |s₁ - t_star|) +
          w * ((1 / 16 : ℝ) * v_min ^ 2 * |s₂ - t_star|) := by nlinarith only [hc1.1, hc2.1, hw1, hw.1]
      _ = (1 / 16 : ℝ) * v_min ^ 2 * ((1 - w) * |s₁ - t_star| + w * |s₂ - t_star|) := by ring
  have hs1_lt_s2 : s₁ < s₂ := part.node_strictMono k_r Fin.castSucc_lt_succ
  have hlen_le : s₂ - s₁ ≤ H := part.segLen_le_mesh γ.numPieces_pos k_r j
  by_cases hge_t : t_star ≤ s₁
  · have hge_t2 : t_star ≤ s₂ := hge_t.trans hs1_lt_s2.le
    have hv_pos : (3 / 4 : ℝ) * v_min ^ 2 * ((1 - w) * (s₁ - t_star) + w * (s₂ - t_star)) ≤
        (1 - w) * dot2 (sub2 (γ.piecePos k_r s₁) p₀) v₀ + w * dot2 (sub2 (γ.piecePos k_r s₂) p₀) v₀ := by
      nlinarith only [hc1.2.1 hge_t, hc2.2.1 hge_t2, hw1, hw.1]
    rw [abs_of_nonneg (sub_nonneg.mpr hge_t), abs_of_nonneg (sub_nonneg.mpr hge_t2)] at h12_n
    have habs_ge := hv_pos.trans (le_abs_self _)
    have h4nn : 0 ≤ 4 * v_max ^ 2 * H := by positivity
    linarith only [h12_n, habs_ge, h4nn]
  · by_cases hle_t2 : s₂ ≤ t_star
    · have hle_t1 : s₁ ≤ t_star := hs1_lt_s2.le.trans hle_t2
      have hv_neg : (1 - w) * dot2 (sub2 (γ.piecePos k_r s₁) p₀) v₀ + w * dot2 (sub2 (γ.piecePos k_r s₂) p₀) v₀ ≤
          -(3 / 4 : ℝ) * v_min ^ 2 * ((1 - w) * (t_star - s₁) + w * (t_star - s₂)) := by
        nlinarith only [hc1.2.2 hle_t1, hc2.2.2 hle_t2, hw1, hw.1]
      rw [abs_sub_comm s₁, abs_of_nonneg (sub_nonneg.mpr hle_t1),
        abs_sub_comm s₂, abs_of_nonneg (sub_nonneg.mpr hle_t2)] at h12_n
      have habs_ge := (show (3 / 4 : ℝ) * v_min ^ 2 * ((1 - w) * (t_star - s₁) + w * (t_star - s₂)) ≤
          -((1 - w) * dot2 (sub2 (γ.piecePos k_r s₁) p₀) v₀ + w * dot2 (sub2 (γ.piecePos k_r s₂) p₀) v₀) by linarith only [hv_neg]).trans
        (neg_le_abs _)
      have h4nn : 0 ≤ 4 * v_max ^ 2 * H := by positivity
      linarith only [h12_n, habs_ge, h4nn]
    · push Not at hge_t hle_t2
      have h1 : |s₁ - t_star| ≤ H := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hge_t)]; linarith only [hle_t2, hlen_le]
      have h2 : |s₂ - t_star| ≤ H := by rw [abs_of_pos (sub_pos.mpr hle_t2)]; linarith only [hge_t, hlen_le]
      have hcomb : (1 - w) * |s₁ - t_star| + w * |s₂ - t_star| ≤ H := by nlinarith only [hw1, hw.1, h1, h2]
      have hvsq : v_min ^ 2 ≤ v_max ^ 2 := by nlinarith only [hv_min, hv_le]
      have h12_n' : (1 / 16 : ℝ) * v_min ^ 2 * ((1 - w) * |s₁ - t_star| + w * |s₂ - t_star|) ≤ (1 / 16 : ℝ) * v_min ^ 2 * H :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
      have h4 : (1 / 16 : ℝ) * v_min ^ 2 * H ≤ 4 * v_max ^ 2 * H := by nlinarith only [hvsq, sq_nonneg v_min, hH_pos]
      linarith only [h12_n, h12_n', h4,
        abs_nonneg ((1 - w) * dot2 (sub2 (γ.piecePos k_r s₁) p₀) v₀ + w * dot2 (sub2 (γ.piecePos k_r s₂) p₀) v₀)]

end GenericPiecewiseC1Loop

end

end SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation
