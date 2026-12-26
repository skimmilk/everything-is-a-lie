/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Homotopy.Contractible
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothCollarGluing
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.OrientedClosedDiskTwo
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.SpinCircleClassification

/-!
# Disk-Collar Cap: Contractibility, Overlap Topology, and Smooth Immersion

For a Hausdorff smooth 2-manifold with boundary `W` and a boundary collar
`c : BoundaryCollar (𝓡 1) ∞ (SmoothSphere 1) W`, this module glues `W` to `ClosedDiskTwo` along
`S¹` (`capGluingData c`) and establishes on the open disk-collar cap `capOpen c := U₂ ∪ U_seam`:

1. **Contractibility (`capBallHomeo`, `capOpen_contractible`):** `capMap c` identifies `capOpen c`
   homeomorphically with the open ball `Metric.ball (0 : ℝ²) (3/2)`.
2. **Path-connected overlap (`capOverlap_pathConnected`):** `U₁ ∩ capOpen c = U₁ ∩ U_seam` is
   path-connected.
3. **Smoothness (`contMDiffOn_capMap_capOpen`, `capMap_comp_rightChart`,
   `capMap_comp_seamChart`):** `capMap c` is smooth on `capOpen c` with explicit affine and radial
   stereographic chart formulas.
-/

noncomputable section

open Metric Set Function Filter Topology TopologicalSpace Manifold ContDiff
open SymmetryPhysics.Topology.GeometricBordism.Generators

namespace SymmetryPhysics.Topology.GeometricBordism

local instance : ChartedSpace H2 ClosedDiskTwo := instChartedSpaceClosedDiskTwo
local instance : IsManifold J2 ∞ ClosedDiskTwo := instIsManifoldClosedDiskTwo

section CapConstruction

variable {W : Type} [TopologicalSpace W] [T2Space W]
  [ChartedSpace H2 W] [IsManifold J2 ∞ W]
  (c : BoundaryCollar (𝓡 1) ∞ (SmoothSphere 1) W)

/-- Gluing data attaching `ClosedDiskTwo` to `W` along `c` and `diskTwoBoundaryCollar`. -/
def capGluingData : GluingData (𝓡 1) ∞ (SmoothSphere 1) W ClosedDiskTwo where
  c₁ := c
  c₂ := diskTwoBoundaryCollar
  hclosed₁ := (isCompact_range c.continuous_bdy).isClosed
  hclosed₂ := (isCompact_range diskTwoBoundaryCollar.continuous_bdy).isClosed

/-- Open disk-collar cap `U₂ ∪ U_seam` in `W ∪_{S¹} D²`. -/
def capOpen : Set (capGluingData c).GluedManifold :=
  (capGluingData c).U₂ ∪ (capGluingData c).U_seam

lemma isOpen_capOpen : IsOpen (capOpen c) :=
  (capGluingData c).isOpen_U₂.union (capGluingData c).isOpen_U_seam

lemma union_U₁_capOpen : (capGluingData c).U₁ ∪ capOpen c = Set.univ := by
  ext z; simp only [mem_union, mem_univ, iff_true, capOpen]
  rcases (capGluingData c).mem_U_seam_or_U₁_or_U₂ z with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

lemma inter_U₁_capOpen :
    (capGluingData c).U₁ ∩ capOpen c = (capGluingData c).U₁ ∩ (capGluingData c).U_seam := by
  ext z; constructor
  · rintro ⟨h1, h2 | hs⟩
    · exact ((capGluingData c).disjoint_U₁_U₂.le_bot ⟨h1, h2⟩).elim
    · exact ⟨h1, hs⟩
  · rintro ⟨h1, hs⟩; exact ⟨h1, Or.inr hs⟩

/-- Map `W ∪_{S¹} D² → ℝ²` sending `D²` by inclusion and the `W`-collar `(z, r)` to `(1 + r/2) • z`. -/
def capMap : (capGluingData c).GluedManifold → EuclideanSpace ℝ (Fin 2) :=
  (capGluingData c).liftMap
    (fun w₁ ↦ open Classical in
      if hw : w₁ ∈ c.target then
        let p := c.symmVal ⟨w₁, hw⟩; (1 + p.2.1 0 / 2) • p.1.1
      else 0)
    (fun w₂ ↦ w₂.1)
    (fun z ↦ by
      classical
      change (if hw : c.bdy z ∈ c.target then
        (1 + (c.symmVal ⟨c.bdy z, hw⟩).2.1 0 / 2) • (c.symmVal ⟨c.bdy z, hw⟩).1.1 else 0) =
        (diskTwoBoundaryCollar.bdy z).1
      rw [dif_pos (c.bdy_mem_target z), c.symmVal_bdy, congrArg Subtype.val (diskTwoBoundaryCollar_bdy z)]
      change (1 + (0 : ℝ) / 2) • z.1 = z.1; norm_num)

lemma capMap_ι₂ (w₂ : ClosedDiskTwo) : capMap c ((capGluingData c).ι₂ w₂) = w₂.1 := rfl

lemma capMap_ι₁_collar {w₁ : W} (hw : w₁ ∈ c.target) :
    capMap c ((capGluingData c).ι₁ w₁) =
      (1 + (c.symmVal ⟨w₁, hw⟩).2.1 0 / 2) • (c.symmVal ⟨w₁, hw⟩).1.1 := by
  change (open Classical in if h : w₁ ∈ c.target then _ else 0) = _; rw [dif_pos hw]

private lemma diskCollar_val_eq {p : SmoothSphere 1 × EuclideanHalfSpace 1} (hp : p.2.1 0 < 1) :
    (diskTwoBoundaryCollar.val ⟨p, hp⟩).1 = (1 - p.2.1 0 / 2) • p.1.1 := by
  have h0 : 0 ≤ p.2.1 0 := p.2.2
  change (max (min (1 - p.2.1 0 / 2) 1) 0) • p.1.1 = (1 - p.2.1 0 / 2) • p.1.1
  rw [min_eq_left (by linarith), max_eq_left (by linarith)]

private lemma not_mem_range_diskBdy {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ < 1) :
    (⟨v, mem_closedBall_zero_iff.mpr hv.le⟩ : ClosedDiskTwo) ∉ Set.range diskTwoBoundaryCollar.bdy := by
  rintro ⟨z, hz⟩
  have h1 : ‖(diskTwoBoundaryCollar.bdy z).1‖ = ‖v‖ := by rw [hz]
  rw [diskTwoBoundaryCollar_bdy, norm_eq_of_mem_sphere] at h1; linarith

lemma capMap_seamInvFun (x₀ : SmoothSphere 1) {p : SmoothSphere 1 × EuclideanHalfSpace 1}
    (hp0 : 0 < p.2.1 0) (hp2 : p.2.1 0 < 2) :
    capMap c ((capGluingData c).seamInvFun x₀ p) = ((3 - p.2.1 0) / 2) • p.1.1 := by
  by_cases hp1 : p.2.1 0 ≤ 1
  · obtain ⟨hlt, hEq⟩ := (capGluingData c).seamInvFun_of_le x₀ hp0 hp1
    rw [hEq]
    change capMap c ((capGluingData c).ι₁ (c.val ⟨(p.1, mkHalfClamped (1 - p.2.1 0)), hlt⟩)) = _
    rw [capMap_ι₁_collar c (c.val_mem_target _), c.symmVal_val]
    have hmk : (mkHalfClamped (1 - p.2.1 0)).1 0 = 1 - p.2.1 0 := by
      simp [mkHalfClamped_val_zero, max_eq_left (sub_nonneg.mpr hp1)]
    change (1 + (mkHalfClamped (1 - p.2.1 0)).1 0 / 2) • p.1.1 = _
    rw [hmk]; congr 1; ring
  · obtain ⟨hlt, hEq⟩ := (capGluingData c).seamInvFun_of_gt x₀ (lt_of_not_ge hp1) hp2
    rw [hEq]
    change (diskTwoBoundaryCollar.val ⟨(p.1, mkHalfClamped (p.2.1 0 - 1)), hlt⟩).1 = _
    rw [diskCollar_val_eq hlt]
    have hmk : (mkHalfClamped (p.2.1 0 - 1)).1 0 = p.2.1 0 - 1 := by
      simp [mkHalfClamped_val_zero, max_eq_left (by linarith : 0 ≤ p.2.1 0 - 1)]
    change (1 - (mkHalfClamped (p.2.1 0 - 1)).1 0 / 2) • p.1.1 = _
    rw [hmk]; congr 1; ring

/-! ### 1. Homeomorphism `capOpen c ≃ₜ Metric.ball 0 (3/2)`, Contractibility, Path-Connectedness -/

private lemma continuousOn_capMap_capOpen : ContinuousOn (capMap c) (capOpen c) := by
  let D := capGluingData c; let x₀ := smoothSphereBasepoint 1
  have h1 : ContinuousOn (capMap c) D.U₂ := by
    refine (continuous_subtype_val.comp_continuousOn
      (D.openEmbedRight ⟨0, by simp⟩).continuousOn_invFun).congr fun z hz ↦ ?_
    rcases hz with ⟨w₂, hw₂, rfl⟩
    change capMap c (D.ι₂ w₂) = ((D.openEmbedRight ⟨0, by simp⟩).symm (D.ι₂ w₂)).1
    rw [D.openEmbedRight_symm_ι₂ _ _ hw₂]; rfl
  have h2 : ContinuousOn (capMap c) D.U_seam := by
    have hg : Continuous (fun p : SmoothSphere 1 × EuclideanHalfSpace 1 ↦ ((3 - p.2.1 0) / 2) • p.1.1) :=
      (((continuous_const.sub ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp
        (continuous_subtype_val.comp continuous_snd))).div_const 2).smul
        (continuous_subtype_val.comp continuous_fst))
    refine (hg.comp_continuousOn (D.seamHomeo x₀).continuousOn_toFun).congr fun z hz ↦ ?_
    have ht := (D.seamHomeo x₀).map_source hz
    have hinv : D.seamInvFun x₀ (D.seamToFun x₀ z) = z := (D.seamHomeo x₀).left_inv hz
    conv_lhs => rw [← hinv]
    exact capMap_seamInvFun c x₀ ht.1 ht.2
  rw [capOpen, continuousOn_iff_continuous_domRestrict, continuous_def]
  intro s hs; rw [isOpen_induced_iff]
  refine ⟨(D.U₂ ∩ capMap c ⁻¹' s) ∪ (D.U_seam ∩ capMap c ⁻¹' s),
    (h1.isOpen_inter_preimage D.isOpen_U₂ hs).union (h2.isOpen_inter_preimage D.isOpen_U_seam hs), ?_⟩
  ext ⟨z, hz⟩
  show (z ∈ D.U₂ ∧ capMap c z ∈ s ∨ z ∈ D.U_seam ∧ capMap c z ∈ s) ↔ capMap c z ∈ s
  rcases hz with h | h
  · exact ⟨fun h' ↦ h'.elim And.right And.right, fun h' ↦ Or.inl ⟨h, h'⟩⟩
  · exact ⟨fun h' ↦ h'.elim And.right And.right, fun h' ↦ Or.inr ⟨h, h'⟩⟩

private lemma mem_ball_of_mem_capOpen {z : (capGluingData c).GluedManifold} (hz : z ∈ capOpen c) :
    capMap c z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2) := by
  let D := capGluingData c; let x₀ := smoothSphereBasepoint 1
  rcases hz with ⟨w₂, _, rfl⟩ | hs
  · rw [capMap_ι₂, Metric.mem_ball, dist_zero_right]; linarith [mem_closedBall_zero_iff.mp w₂.2]
  · have ht := (D.seamHomeo x₀).map_source hs
    have ht1 : 0 < (D.seamToFun x₀ z).2.1 0 := ht.1; have ht2 : (D.seamToFun x₀ z).2.1 0 < 2 := ht.2
    have hinv : D.seamInvFun x₀ (D.seamToFun x₀ z) = z := (D.seamHomeo x₀).left_inv hs
    have hcap : capMap c z = ((3 - (D.seamToFun x₀ z).2.1 0) / 2) • (D.seamToFun x₀ z).1.1 := by
      conv_lhs => rw [← hinv]; exact capMap_seamInvFun c x₀ ht1 ht2
    rw [hcap, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by linarith), norm_eq_of_mem_sphere, mul_one]; linarith

private lemma seam_target_of_ge_one {v : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2)}
    (hv : 1 / 2 < ‖v.1‖) :
    (normalizeR2 v.1, mkHalfClamped (3 - 2 * ‖v.1‖)) ∈
      ((capGluingData c).seamHomeo (smoothSphereBasepoint 1)).target := by
  have hlt : ‖v.1‖ < 3 / 2 := by rw [← dist_zero_right]; exact Metric.mem_ball.mp v.2
  have hmk : (mkHalfClamped (3 - 2 * ‖v.1‖)).1 0 = 3 - 2 * ‖v.1‖ := by
    simp [mkHalfClamped_val_zero, max_eq_left (by linarith : 0 ≤ 3 - 2 * ‖v.1‖)]
  exact ⟨by rw [hmk]; linarith, by rw [hmk]; linarith⟩

private def capBallInvFun (v : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2)) : ↥(capOpen c) :=
  if hv : ‖v.1‖ < 1 then
    ⟨(capGluingData c).ι₂ ⟨v.1, mem_closedBall_zero_iff.mpr hv.le⟩,
      Or.inl ⟨⟨v.1, mem_closedBall_zero_iff.mpr hv.le⟩, not_mem_range_diskBdy hv, rfl⟩⟩
  else
    ⟨(capGluingData c).seamInvFun (smoothSphereBasepoint 1) (normalizeR2 v.1, mkHalfClamped (3 - 2 * ‖v.1‖)),
      Or.inr (((capGluingData c).seamHomeo (smoothSphereBasepoint 1)).map_target
        (seam_target_of_ge_one c (by linarith [le_of_not_gt hv])))⟩

private lemma capBallInvFun_eq_seam {v : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2)}
    (hv12 : 1 / 2 < ‖v.1‖) :
    (capBallInvFun c v).1 =
      (capGluingData c).seamInvFun (smoothSphereBasepoint 1) (normalizeR2 v.1, mkHalfClamped (3 - 2 * ‖v.1‖)) := by
  have hlt32 : ‖v.1‖ < 3 / 2 := by rw [← dist_zero_right]; exact Metric.mem_ball.mp v.2
  unfold capBallInvFun; split_ifs with hv1
  · have hmk : (mkHalfClamped (3 - 2 * ‖v.1‖)).1 0 = 3 - 2 * ‖v.1‖ := by
      simp [mkHalfClamped_val_zero, max_eq_left (by linarith : 0 ≤ 3 - 2 * ‖v.1‖)]
    obtain ⟨hlt, hEq⟩ := (capGluingData c).seamInvFun_of_gt (smoothSphereBasepoint 1)
      (p := (normalizeR2 v.1, mkHalfClamped (3 - 2 * ‖v.1‖))) (by rw [hmk]; linarith) (by rw [hmk]; linarith)
    rw [hEq]; change (capGluingData c).ι₂ ⟨v.1, _⟩ = (capGluingData c).ι₂ _
    congr 1; apply Subtype.ext
    change v.1 = (diskTwoBoundaryCollar.val ⟨(normalizeR2 v.1,
      mkHalfClamped ((mkHalfClamped (3 - 2 * ‖v.1‖)).1 0 - 1)), hlt⟩).1
    rw [diskCollar_val_eq hlt]
    have hpos : 0 < ‖v.1‖ := by linarith
    have hmk2 : (mkHalfClamped ((mkHalfClamped (3 - 2 * ‖v.1‖)).1 0 - 1)).1 0 = 2 - 2 * ‖v.1‖ := by
      rw [hmk]; simp [mkHalfClamped_val_zero, max_eq_left (by linarith : 0 ≤ 3 - 2 * ‖v.1‖ - 1)]; ring
    change v.1 = (1 - (mkHalfClamped ((mkHalfClamped (3 - 2 * ‖v.1‖)).1 0 - 1)).1 0 / 2) • (normalizeR2 v.1).1
    rw [hmk2, normalizeR2_of_ne_zero (norm_pos_iff.mp hpos), smul_smul,
      show (1 - (2 - 2 * ‖v.1‖) / 2) * ‖v.1‖⁻¹ = 1 by field_simp [hpos.ne']; ring, one_smul]
  · rfl

/-- Homeomorphism identifying `capOpen c` with `Metric.ball (0 : ℝ²) (3/2)`. -/
def capBallHomeo : ↥(capOpen c) ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2) where
  toFun z := ⟨capMap c z.1, mem_ball_of_mem_capOpen c z.2⟩
  invFun := capBallInvFun c
  left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext <| by
    let D := capGluingData c; let x₀ := smoothSphereBasepoint 1
    rcases hz with ⟨w₂, hw₂, rfl⟩ | hs
    · have hlt : ‖w₂.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp w₂.2) fun h1 ↦
        hw₂ ⟨⟨w₂.1, by simpa [Metric.mem_sphere] using h1⟩, Subtype.ext (congrArg Subtype.val (diskTwoBoundaryCollar_bdy _))⟩
      change (capBallInvFun c ⟨capMap c (D.ι₂ w₂), _⟩).1 = D.ι₂ w₂
      unfold capBallInvFun
      have hlt' : ‖(⟨capMap c (D.ι₂ w₂), mem_ball_of_mem_capOpen c (Or.inl ⟨w₂, hw₂, rfl⟩)⟩ :
          Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2)).1‖ < 1 := hlt
      rw [dif_pos hlt']; rfl
    · have ht := (D.seamHomeo x₀).map_source hs
      have ht1 : 0 < (D.seamToFun x₀ z).2.1 0 := ht.1; have ht2 : (D.seamToFun x₀ z).2.1 0 < 2 := ht.2
      have hinv : D.seamInvFun x₀ (D.seamToFun x₀ z) = z := (D.seamHomeo x₀).left_inv hs
      have hcap : capMap c z = ((3 - (D.seamToFun x₀ z).2.1 0) / 2) • (D.seamToFun x₀ z).1.1 := by
        conv_lhs => rw [← hinv]; exact capMap_seamInvFun c x₀ ht1 ht2
      have hnorm : ‖capMap c z‖ = (3 - (D.seamToFun x₀ z).2.1 0) / 2 := by
        rw [hcap, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), norm_eq_of_mem_sphere, mul_one]
      rw [capBallInvFun_eq_seam c (v := ⟨capMap c z, mem_ball_of_mem_capOpen c (Or.inr hs)⟩) (by change 1 / 2 < ‖capMap c z‖; linarith)]
      have hnorm_eq : normalizeR2 (capMap c z) = (D.seamToFun x₀ z).1 := by
        rw [hcap, normalizeR2_smul_pos (by linarith) (ne_zero_of_mem_unit_sphere _), normalizeR2_unit]
      have ht_eq : mkHalfClamped (3 - 2 * ‖capMap c z‖) = (D.seamToFun x₀ z).2 := by
        rw [hnorm]; ext i; fin_cases i
        change max (3 - 2 * ((3 - (D.seamToFun x₀ z).2.1 0) / 2)) 0 = (D.seamToFun x₀ z).2.1 0
        rw [show 3 - 2 * ((3 - (D.seamToFun x₀ z).2.1 0) / 2) = (D.seamToFun x₀ z).2.1 0 by ring,
          max_eq_left (D.seamToFun x₀ z).2.2]
      change D.seamInvFun x₀ (normalizeR2 (capMap c z), mkHalfClamped (3 - 2 * ‖capMap c z‖)) = z
      rw [hnorm_eq, ht_eq]; exact hinv
  right_inv := fun v ↦ Subtype.ext <| by
    unfold capBallInvFun; split_ifs with hv1
    · dsimp only; exact capMap_ι₂ c _
    · dsimp only
      have hlt32 : ‖v.1‖ < 3 / 2 := by rw [← dist_zero_right]; exact Metric.mem_ball.mp v.2
      have hge1 : 1 ≤ ‖v.1‖ := le_of_not_gt hv1; have hpos : 0 < ‖v.1‖ := by linarith
      have hmk : (mkHalfClamped (3 - 2 * ‖v.1‖)).1 0 = 3 - 2 * ‖v.1‖ := by
        simp [mkHalfClamped_val_zero, max_eq_left (by linarith : 0 ≤ 3 - 2 * ‖v.1‖)]
      rw [capMap_seamInvFun c _ (by rw [hmk]; linarith) (by rw [hmk]; linarith), hmk,
        normalizeR2_of_ne_zero (norm_pos_iff.mp hpos), smul_smul,
        show (3 - (3 - 2 * ‖v.1‖)) / 2 * ‖v.1‖⁻¹ = 1 by field_simp [hpos.ne']; ring, one_smul]
  continuous_toFun := Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp (continuousOn_capMap_capOpen c)) _
  continuous_invFun := by
    let D := capGluingData c; let x₀ := smoothSphereBasepoint 1
    refine continuous_induced_rng.mpr (continuous_iff_continuousAt.mpr fun v₀ ↦ ?_)
    by_cases hv0 : ‖v₀.1‖ < 1
    · have hopen : IsOpen {v : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2) | ‖v.1‖ < 1} :=
        isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
      have hcont : ContinuousOn (fun v : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2) ↦
          D.ι₂ ⟨if ‖v.1‖ ≤ 1 then v.1 else 0, by split_ifs with h <;> simp [Metric.mem_closedBall, h]⟩)
          {v | ‖v.1‖ < 1} :=
        D.continuous_ι₂.comp_continuousOn (continuousOn_iff_continuous_domRestrict.mpr
          (Continuous.subtype_mk ((continuous_subtype_val.comp continuous_subtype_val).congr fun v ↦ by
            change v.1.1 = if ‖v.1.1‖ ≤ 1 then v.1.1 else 0; rw [if_pos v.2.le]) _))
      refine (hcont.continuousAt (hopen.mem_nhds hv0)).congr ?_
      filter_upwards [hopen.mem_nhds hv0] with v hv
      have hv' : ‖v.1‖ < 1 := hv
      change D.ι₂ ⟨if ‖v.1‖ ≤ 1 then v.1 else 0, _⟩ = (capBallInvFun c v).1
      unfold capBallInvFun; split_ifs with h1
      · rfl
      · exact (h1 hv'.le).elim
    · have hv12 : 1 / 2 < ‖v₀.1‖ := by linarith [le_of_not_gt hv0]
      have hopen : IsOpen {v : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2) | 1 / 2 < ‖v.1‖} :=
        isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)
      have hcont : ContinuousOn (fun v : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2) ↦
          D.seamInvFun x₀ (normalizeR2 v.1, mkHalfClamped (3 - 2 * ‖v.1‖))) {v | 1 / 2 < ‖v.1‖} :=
        (D.seamHomeo x₀).continuousOn_invFun.comp
          ((contMDiffOn_normalizeR2.continuousOn.comp continuous_subtype_val.continuousOn
              (fun v hv ↦ norm_pos_iff.mp (by change 1 / 2 < ‖v.1‖ at hv; linarith))).prodMk
            (continuous_mkHalfClamped.comp (continuous_const.sub (continuous_const.mul
              (continuous_norm.comp continuous_subtype_val)))).continuousOn)
          (fun v hv ↦ seam_target_of_ge_one c hv)
      refine (hcont.continuousAt (hopen.mem_nhds hv12)).congr ?_
      filter_upwards [hopen.mem_nhds hv12] with v hv; exact (capBallInvFun_eq_seam c hv).symm

lemma capOpen_contractible : ContractibleSpace ↥(capOpen c) := by
  let e := capBallHomeo c
  let x₀ : ↥(capOpen c) := e.symm ⟨0, Metric.mem_ball_self (by norm_num)⟩
  have hmem : ∀ p : unitInterval × ↥(capOpen c),
      p.1.1 • (e p.2).1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2) := fun p ↦ by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg p.1.2.1]
    have hv : ‖(e p.2).1‖ < 3 / 2 := by rw [← dist_zero_right]; exact Metric.mem_ball.mp (e p.2).2
    nlinarith [p.1.2.1, p.1.2.2, norm_nonneg (e p.2).1]
  refine ⟨⟨{
    toFun := ContinuousMap.const _ ()
    invFun := ContinuousMap.const _ x₀
    left_inv := ⟨{
      toFun := fun p ↦ e.symm ⟨p.1.1 • (e p.2).1, hmem p⟩
      continuous_toFun := e.symm.continuous.comp (Continuous.subtype_mk
        ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp (e.continuous.comp continuous_snd))) hmem)
      map_zero_left := fun z ↦ by
        change e.symm ⟨(0 : ℝ) • (e z).1, _⟩ = x₀
        exact congrArg e.symm (Subtype.ext (zero_smul ℝ (e z).1))
      map_one_left := fun z ↦ by
        change e.symm ⟨(1 : ℝ) • (e z).1, _⟩ = z
        exact (congrArg e.symm (Subtype.ext (one_smul ℝ (e z).1))).trans (e.symm_apply_apply z) }⟩
    right_inv := ContinuousMap.Homotopic.refl _ }⟩⟩

lemma capOverlap_pathConnected :
    PathConnectedSpace ↥((capGluingData c).U₁ ∩ capOpen c) := by
  let D := capGluingData c; let x₀ := smoothSphereBasepoint 1
  let f : SmoothSphere 1 × Set.Ioo (0 : ℝ) 1 → ↥(D.U₁ ∩ capOpen c) := fun p ↦
    have hmk : (mkHalfClamped p.2.1).1 0 = p.2.1 := by simp [mkHalfClamped_val_zero, max_eq_left p.2.2.1.le]
    have hmemS : D.seamInvFun x₀ (p.1, mkHalfClamped p.2.1) ∈ D.U_seam :=
      (D.seamHomeo x₀).map_target ⟨by rw [hmk]; exact p.2.2.1, by rw [hmk]; linarith [p.2.2.2]⟩
    have hmem1 : D.seamInvFun x₀ (p.1, mkHalfClamped p.2.1) ∈ D.U₁ := by
      obtain ⟨hlt, hEq⟩ := D.seamInvFun_of_le x₀ (p := (p.1, mkHalfClamped p.2.1))
        (by rw [hmk]; exact p.2.2.1) (by rw [hmk]; exact p.2.2.2.le)
      rw [hEq]; refine ⟨_, ?_, rfl⟩; rintro ⟨z, hz⟩
      have h0 := congrArg (fun q : SmoothSphere 1 × EuclideanHalfSpace 1 ↦ q.2.1 0)
        ((c.symmVal_bdy z).symm.trans ((congrArg (fun w : c.targetOpen ↦ c.symmVal w) (Subtype.ext hz)).trans
          (c.symmVal_val _)))
      have hmk' : (mkHalfClamped (1 - (mkHalfClamped p.2.1).1 0)).1 0 = 1 - p.2.1 := by
        rw [hmk]; simp [mkHalfClamped_val_zero, max_eq_left (by linarith [p.2.2.2] : 0 ≤ 1 - p.2.1)]
      change (0 : ℝ) = (mkHalfClamped (1 - (mkHalfClamped p.2.1).1 0)).1 0 at h0
      rw [hmk'] at h0; linarith [p.2.2.2]
    ⟨D.seamInvFun x₀ (p.1, mkHalfClamped p.2.1), hmem1, Or.inr hmemS⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk ((D.seamHomeo x₀).continuousOn_invFun.comp_continuous
      (continuous_fst.prodMk (continuous_mkHalfClamped.comp (continuous_subtype_val.comp continuous_snd)))
      fun p ↦ by
        have hmk : (mkHalfClamped p.2.1).1 0 = p.2.1 := by simp [mkHalfClamped_val_zero, max_eq_left p.2.2.1.le]
        exact ⟨by change 0 < (mkHalfClamped p.2.1).1 0; rw [hmk]; exact p.2.2.1,
               by change (mkHalfClamped p.2.1).1 0 < 2; rw [hmk]; linarith [p.2.2.2]⟩) _
  have hf_surj : Surjective f := fun ⟨z, hz1, hzC⟩ ↦ by
    have hs : z ∈ D.U_seam := ((inter_U₁_capOpen c).subset ⟨hz1, hzC⟩).2
    have ht := (D.seamHomeo x₀).map_source hs
    have ht1 : 0 < (D.seamToFun x₀ z).2.1 0 := ht.1; have ht2 : (D.seamToFun x₀ z).2.1 0 < 2 := ht.2
    have hinv : D.seamInvFun x₀ (D.seamToFun x₀ z) = z := (D.seamHomeo x₀).left_inv hs
    have hlt1 : (D.seamToFun x₀ z).2.1 0 < 1 := by
      by_contra hge; have h1 : 1 ≤ (D.seamToFun x₀ z).2.1 0 := le_of_not_gt hge
      rcases hz1 with ⟨w₁, hw₁, hwEq⟩
      by_cases heq1 : (D.seamToFun x₀ z).2.1 0 = 1
      · obtain ⟨hlt, hEq⟩ := D.seamInvFun_of_le x₀ (p := D.seamToFun x₀ z) ht1 heq1.le
        have h0 : mkHalfClamped (1 - (D.seamToFun x₀ z).2.1 0) = 0 := by
          ext i; fin_cases i; change max (1 - (D.seamToFun x₀ z).2.1 0) 0 = 0; rw [heq1]; simp
        have hz_eq : z = D.ι₁ (c.bdy (D.seamToFun x₀ z).1) :=
          hinv.symm.trans (hEq.trans (congrArg D.ι₁ (by
            change c.val ⟨((D.seamToFun x₀ z).1, mkHalfClamped (1 - (D.seamToFun x₀ z).2.1 0)), hlt⟩ = c.bdy (D.seamToFun x₀ z).1
            simp only [BoundaryCollar.bdy, h0])))
        exact hw₁ ⟨(D.seamToFun x₀ z).1, D.ι₁_injective (hz_eq.symm.trans hwEq.symm)⟩
      · obtain ⟨_, hEq⟩ := D.seamInvFun_of_gt x₀ (p := D.seamToFun x₀ z) (lt_of_le_of_ne h1 (Ne.symm heq1)) ht2
        rcases D.ι₁_eq_ι₂_iff.mp (hwEq.trans (hinv.symm.trans hEq)) with ⟨x, rfl, _⟩
        exact hw₁ ⟨x, rfl⟩
    refine ⟨((D.seamToFun x₀ z).1, ⟨(D.seamToFun x₀ z).2.1 0, ht1, hlt1⟩), Subtype.ext ?_⟩
    have hmk : mkHalfClamped ((D.seamToFun x₀ z).2.1 0) = (D.seamToFun x₀ z).2 := by
      ext i; fin_cases i; change max ((D.seamToFun x₀ z).2.1 0) 0 = (D.seamToFun x₀ z).2.1 0
      exact max_eq_left (D.seamToFun x₀ z).2.2
    change D.seamInvFun x₀ ((D.seamToFun x₀ z).1, mkHalfClamped ((D.seamToFun x₀ z).2.1 0)) = z
    rw [hmk]; exact hinv
  have _ : PathConnectedSpace (Set.Ioo (0 : ℝ) 1) :=
    { nonempty := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
      joined := fun x y ↦ ⟨{
        toFun := fun t ↦
          have hx1 : 0 < (x : ℝ) := x.2.1; have hx2 : (x : ℝ) < 1 := x.2.2
          have hy1 : 0 < (y : ℝ) := y.2.1; have hy2 : (y : ℝ) < 1 := y.2.2
          have ht0 : 0 ≤ (t : ℝ) := t.2.1; have ht1 : (t : ℝ) ≤ 1 := t.2.2
          ⟨(1 - (t : ℝ)) * (x : ℝ) + (t : ℝ) * (y : ℝ),
            by by_cases h : (t : ℝ) = 0; · rw [h]; linarith
               · have : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm h); nlinarith,
            by by_cases h : (t : ℝ) = 0; · rw [h]; linarith
               · have : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm h); nlinarith⟩
        continuous_toFun := Continuous.subtype_mk
          (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            (continuous_subtype_val.mul continuous_const)) _
        source' := by ext; simp
        target' := by ext; simp }⟩ }
  have _ : PathConnectedSpace (SmoothSphere 1) :=
    (show Surjective spinCircleParam from fun z ↦
      let ⟨θ, _, h⟩ := spinCircleParam_surj_Icc z; ⟨θ, h⟩).pathConnectedSpace continuous_spinCircleParam
  exact hf_surj.pathConnectedSpace hf_cont

/-! ### 2. Smooth Immersion `capMap` -/

lemma seamChart_mem_maximalAtlas (x₀ : SmoothSphere 1)
    {e : OpenPartialHomeomorph (SmoothSphere 1) (EuclideanSpace ℝ (Fin 1))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 1) ∞ (SmoothSphere 1)) :
    (capGluingData c).seamChart x₀ e ∈ IsManifold.maximalAtlas J2 ∞ (capGluingData c).GluedManifold := by
  let D := capGluingData c; let ch := D.seamChart x₀ e; let h0 : H2 := (0, 0)
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn ch ?_ ?_
  · intro z hz
    let e₀ := chartAt (EuclideanSpace ℝ (Fin 1)) (D.seamToFun x₀ z).1
    let ch₀ := D.seamChart x₀ e₀
    have hch₀ : ch₀ ∈ IsManifold.maximalAtlas J2 ∞ D.GluedManifold :=
      IsManifold.subset_maximalAtlas (Or.inr ⟨x₀, e₀, chart_mem_atlas _ _, rfl⟩)
    have hmem : z ∈ ch.source ∩ ch₀.source := ⟨hz, hz.1, mem_chart_source _ _, mem_univ _⟩
    have hon : ContMDiffOn J2 J2 ∞ ch (ch.source ∩ ch₀.source) := by
      refine (contMDiffOn_iff_of_mem_maximalAtlas' (e := ch₀) (e' := OpenPartialHomeomorph.refl H2)
        hch₀ (IsManifold.subset_maximalAtlas (chart_mem_atlas H2 h0)) inter_subset_right
        (fun _ _ ↦ mem_univ _)).mpr ?_
      have htr := (StructureGroupoid.compatible_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (chart_mem_atlas _ (D.seamToFun x₀ z).1)) he).1
      refine ((htr.comp contDiffOn_fst (by
        rintro _ ⟨q, hq, rfl⟩
        have hq0 : (D.seamToFun x₀ q).1 ∈ e₀.source := hq.2.2.1
        exact ⟨⟨e₀.map_source hq0, by
          change e₀.symm (e₀ (D.seamToFun x₀ q).1) ∈ e.source; rw [e₀.left_inv hq0]; exact hq.1.2.1⟩,
          mem_range_self _⟩)).prodMk contDiffOn_snd).congr ?_
      rintro _ ⟨q, hq, rfl⟩
      have hq0 : (D.seamToFun x₀ q).1 ∈ e₀.source := hq.2.2.1
      simp only [comp_apply]
      rw [ch₀.extend_left_inv (I := J2) hq.2]
      exact Prod.ext (by change e (D.seamToFun x₀ q).1 = e (e₀.symm (e₀ (D.seamToFun x₀ q).1)); rw [e₀.left_inv hq0]) rfl
    exact ((hon z hmem).contMDiffAt ((ch.open_source.inter ch₀.open_source).mem_nhds hmem)).contMDiffWithinAt
  · intro p hp
    let e₀ := chartAt (EuclideanSpace ℝ (Fin 1)) (e.symm p.1)
    let ch₀ := D.seamChart x₀ e₀
    have hch₀ : ch₀ ∈ IsManifold.maximalAtlas J2 ∞ D.GluedManifold :=
      IsManifold.subset_maximalAtlas (Or.inr ⟨x₀, e₀, chart_mem_atlas _ _, rfl⟩)
    have hU : IsOpen (ch.target ∩ ch.symm ⁻¹' ch₀.source) :=
      ch.continuousOn_invFun.isOpen_inter_preimage ch.open_target ch₀.open_source
    have hmem : p ∈ ch.target ∩ ch.symm ⁻¹' ch₀.source :=
      ⟨hp, (D.seamHomeo x₀).map_target hp.2, by
        change (D.seamToFun x₀ (D.seamInvFun x₀ (e.symm p.1, p.2))).1 ∈ e₀.source
        rw [show D.seamToFun x₀ (D.seamInvFun x₀ (e.symm p.1, p.2)) = (e.symm p.1, p.2) from
          (D.seamHomeo x₀).right_inv hp.2]; exact mem_chart_source _ _, mem_univ _⟩
    have hon : ContMDiffOn J2 J2 ∞ ch.symm (ch.target ∩ ch.symm ⁻¹' ch₀.source) := by
      refine (contMDiffOn_iff_of_mem_maximalAtlas' (e := OpenPartialHomeomorph.refl H2) (e' := ch₀)
        (IsManifold.subset_maximalAtlas (chart_mem_atlas H2 h0)) hch₀ (fun _ _ ↦ mem_univ _)
        (fun _ h ↦ h.2)).mpr ?_
      have htr := (StructureGroupoid.compatible_of_mem_maximalAtlas he
        (IsManifold.subset_maximalAtlas (chart_mem_atlas _ (e.symm p.1)))).1
      refine ((htr.comp contDiffOn_fst (by
        rintro _ ⟨q, hq, rfl⟩; refine ⟨⟨hq.1.1.1, ?_⟩, mem_range_self _⟩
        have h2 : (D.seamToFun x₀ (D.seamInvFun x₀ (e.symm q.1, q.2))).1 ∈ e₀.source := hq.2.2.1
        rwa [show D.seamToFun x₀ (D.seamInvFun x₀ (e.symm q.1, q.2)) = (e.symm q.1, q.2) from
          (D.seamHomeo x₀).right_inv hq.1.2] at h2)).prodMk contDiffOn_snd).congr ?_
      rintro _ ⟨q, hq, rfl⟩
      have hri : D.seamToFun x₀ (D.seamInvFun x₀ (e.symm q.1, q.2)) = (e.symm q.1, q.2) :=
        (D.seamHomeo x₀).right_inv hq.1.2
      change J2 (ch₀ (ch.symm (J2.symm (J2 q)))) = (e₀ (e.symm q.1), q.2.1)
      rw [J2.left_inv]
      exact Prod.ext (by change e₀ (D.seamToFun x₀ (D.seamInvFun x₀ (e.symm q.1, q.2))).1 = e₀ (e.symm q.1); rw [hri])
        (by change (D.seamToFun x₀ (D.seamInvFun x₀ (e.symm q.1, q.2))).2.1 = q.2.1; rw [hri])
    exact ((hon p hmem).contMDiffAt (hU.mem_nhds hmem)).contMDiffWithinAt

lemma capMap_comp_rightChart :
    let ch := (capGluingData c).rightChart ⟨0, by simp⟩ diskIntChart
    ∀ q ∈ ch.extend J2 '' ch.source,
      (capMap c ∘ (ch.extend J2).symm) q = e2ToR2 q - WithLp.toLp 2 ![(0 : ℝ), 2] := by
  intro ch; rintro _ ⟨z, hz, rfl⟩
  rw [comp_apply, ch.extend_left_inv (I := J2) hz]
  rcases hz.1 with ⟨d, hd, rfl⟩
  rw [capMap_ι₂, show ch.extend J2 ((capGluingData c).ι₂ d) = J2 (diskIntChart d) by
    change J2 ((capGluingData c).rightChart ⟨0, by simp⟩ diskIntChart ((capGluingData c).ι₂ d)) = _
    rw [(capGluingData c).rightChart_apply_ι₂ hd]]
  have hlt : ‖d.1‖ < 1 := by
    have := hz.2; change ((capGluingData c).openEmbedRight ⟨0, by simp⟩).symm ((capGluingData c).ι₂ d) ∈ diskIntChart.source at this
    rwa [(capGluingData c).openEmbedRight_symm_ι₂ _ _ hd] at this
  have hpos : 0 ≤ d.1 1 + 2 := by
    have h1 : |d.1 1| ≤ ‖d.1‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le d.1 1
    linarith [(abs_lt.mp (h1.trans_lt hlt)).1]
  ext i; fin_cases i
  · change d.1 0 = d.1 0 - 0; ring
  · change d.1 1 = max (d.1 1 + 2) 0 - 2; rw [max_eq_left hpos]; ring

def seamAffL : E2 →L[ℝ] E2 :=
  (ContinuousLinearMap.fst ℝ _ _).prod ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ _ _)

def seamAff (q : E2) : E2 :=
  seamAffL q - (0, WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 2 : ℝ))

lemma capMap_comp_seamChart (x₀ : SmoothSphere 1) (sgn : ℝ)
    (e : OpenPartialHomeomorph (SmoothSphere 1) (EuclideanSpace ℝ (Fin 1)))
    (he : (sgn = 1 ∧ e = s1StereoChart0) ∨ (sgn = -1 ∧ e = s1StereoChart1)) :
    let ch := (capGluingData c).seamChart x₀ e
    ∀ q ∈ ch.extend J2 '' ch.source,
      (capMap c ∘ (ch.extend J2).symm) q = stereoRadialVec sgn (seamAff q) := by
  intro ch; rintro _ ⟨z, hz, rfl⟩
  rw [comp_apply, ch.extend_left_inv (I := J2) hz]
  have hqt := ((capGluingData c).seamHomeo x₀).map_source hz.1
  have hinv : (capGluingData c).seamInvFun x₀ ((capGluingData c).seamToFun x₀ z) = z :=
    ((capGluingData c).seamHomeo x₀).left_inv hz.1
  have hcap : capMap c z = ((3 - ((capGluingData c).seamToFun x₀ z).2.1 0) / 2) •
      ((capGluingData c).seamToFun x₀ z).1.1 := by
    conv_lhs => rw [← hinv]; exact capMap_seamInvFun c x₀ hqt.1 hqt.2
  rw [hcap]
  have hch_q : ch.extend J2 z = (e ((capGluingData c).seamToFun x₀ z).1,
      ((capGluingData c).seamToFun x₀ z).2.1) := rfl
  rw [hch_q]
  set t := e ((capGluingData c).seamToFun x₀ z).1
  set r := ((capGluingData c).seamToFun x₀ z).2.1 0
  have hpt : ((capGluingData c).seamToFun x₀ z).1 = e.symm t := (e.left_inv hz.2.1).symm
  rw [hpt]
  have hsr : (seamAff (t, ((capGluingData c).seamToFun x₀ z).2.1)).2 0 = (r - 1) / 2 := by
    change (1 / 2 : ℝ) * r - 1 / 2 = (r - 1) / 2; ring
  have hst : (seamAff (t, ((capGluingData c).seamToFun x₀ z).2.1)).1 0 = t 0 := by
    change t 0 - 0 = t 0; ring
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · ext i; fin_cases i
    · change (3 - r) / 2 * ((1 - (t 0) ^ 2) / (1 + (t 0) ^ 2)) =
        1 * (1 - (seamAff _).2 0) * (1 - ((seamAff _).1 0) ^ 2) / (1 + ((seamAff _).1 0) ^ 2)
      rw [hsr, hst]; ring
    · change (3 - r) / 2 * (2 * t 0 / (1 + (t 0) ^ 2)) =
        1 * (1 - (seamAff _).2 0) * (2 * (seamAff _).1 0) / (1 + ((seamAff _).1 0) ^ 2)
      rw [hsr, hst]; ring
  · ext i; fin_cases i
    · change (3 - r) / 2 * -((1 - (t 0) ^ 2) / (1 + (t 0) ^ 2)) =
        (-1) * (1 - (seamAff _).2 0) * (1 - ((seamAff _).1 0) ^ 2) / (1 + ((seamAff _).1 0) ^ 2)
      rw [hsr, hst]; ring
    · change (3 - r) / 2 * -(2 * t 0 / (1 + (t 0) ^ 2)) =
        (-1) * (1 - (seamAff _).2 0) * (2 * (seamAff _).1 0) / (1 + ((seamAff _).1 0) ^ 2)
      rw [hsr, hst]; ring

lemma extend_image_J2_cap {W' : Type*} [TopologicalSpace W'] [ChartedSpace H2 W']
    (ch : OpenPartialHomeomorph W' H2) (A : Set W') :
    ch.extend J2 '' (ch.source ∩ A) = range J2 ∩ J2.symm ⁻¹' (ch.target ∩ ch.symm ⁻¹' A) := by
  ext q; constructor
  · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
    exact ⟨mem_range_self _, by show J2.symm (J2 (ch w)) ∈ ch.target; rw [J2.left_inv]; exact ch.map_source hw1,
      by show ch.symm (J2.symm (J2 (ch w))) ∈ A; rw [J2.left_inv, ch.left_inv hw1]; exact hw2⟩
  · rintro ⟨hq, h1, h2⟩
    refine ⟨ch.symm (J2.symm q), ⟨ch.map_target h1, h2⟩, ?_⟩
    change J2 (ch (ch.symm (J2.symm q))) = q; rw [ch.right_inv h1, J2.right_inv hq]

lemma contMDiffOn_capMap_capOpen :
    ContMDiffOn J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (capMap c) (capOpen c) := by
  let D := capGluingData c; let x₀ := smoothSphereBasepoint 1
  intro z hz
  rcases hz with ⟨w₂, hw₂, rfl⟩ | hs
  · let ch := D.rightChart ⟨0, by simp⟩ diskIntChart
    have hch_max : ch ∈ IsManifold.maximalAtlas J2 ∞ D.GluedManifold :=
      IsManifold.subset_maximalAtlas (Or.inl (Or.inr ⟨⟨0, by simp⟩, diskIntChart, Or.inl rfl, rfl⟩))
    have hmem : D.ι₂ w₂ ∈ ch.source := D.mem_rightChart_source hw₂
      (lt_of_le_of_ne (mem_closedBall_zero_iff.mp w₂.2) fun h1 ↦
        hw₂ ⟨⟨w₂.1, by simpa [Metric.mem_sphere] using h1⟩, Subtype.ext (congrArg Subtype.val (diskTwoBoundaryCollar_bdy _))⟩)
    have hcd : ContMDiffOn J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (capMap c) ch.source :=
      (contMDiffOn_iff_of_mem_maximalAtlas' (e := ch) (e' := OpenPartialHomeomorph.refl _)
        hch_max (IsManifold.subset_maximalAtlas (chart_mem_atlas _ (0 : EuclideanSpace ℝ (Fin 2))))
        subset_rfl (fun _ _ ↦ mem_univ _)).mpr
        ((e2ToR2.toContinuousLinearMap.contDiff.sub contDiff_const).contDiffOn.congr (capMap_comp_rightChart c))
    exact ((hcd _ hmem).contMDiffAt (ch.open_source.mem_nhds hmem)).contMDiffWithinAt
  · have hstereo : ∀ (sgn : ℝ) (e : OpenPartialHomeomorph (SmoothSphere 1) (EuclideanSpace ℝ (Fin 1))),
        ((sgn = 1 ∧ e = s1StereoChart0) ∨ (sgn = -1 ∧ e = s1StereoChart1)) →
        (D.seamToFun x₀ z).1 ∈ e.source →
        ContMDiffAt J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (capMap c) z := fun sgn e he hze ↦ by
      let ch := D.seamChart x₀ e
      have hch_max : ch ∈ IsManifold.maximalAtlas J2 ∞ D.GluedManifold :=
        seamChart_mem_maximalAtlas c x₀ (by
          rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact s1StereoChart0_mem_maximalAtlas
          · exact s1StereoChart1_mem_maximalAtlas)
      have hmem : z ∈ ch.source := ⟨hs, hze, mem_univ _⟩
      have hcd : ContMDiffOn J2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (capMap c) ch.source :=
        (contMDiffOn_iff_of_mem_maximalAtlas' (e := ch) (e' := OpenPartialHomeomorph.refl _)
          hch_max (IsManifold.subset_maximalAtlas (chart_mem_atlas _ (0 : EuclideanSpace ℝ (Fin 2))))
          subset_rfl (fun _ _ ↦ mem_univ _)).mpr
          (((contDiff_stereoRadialVec sgn).comp (seamAffL.contDiff.sub contDiff_const)).contDiffOn.congr
            (capMap_comp_seamChart c x₀ sgn e he))
      exact (hcd z hmem).contMDiffAt (ch.open_source.mem_nhds hmem)
    exact (if h0 : (D.seamToFun x₀ z).1.1 0 ≠ -1 then
      hstereo 1 s1StereoChart0 (Or.inl ⟨rfl, rfl⟩) h0
    else hstereo (-1) s1StereoChart1 (Or.inr ⟨rfl, rfl⟩) (fun h ↦ h0 (by linarith))).contMDiffWithinAt

end CapConstruction

/-! ### Non-Vacuous Sanity Check on `ClosedDiskTwo` -/

lemma capOpen_diskTwo_sanity :
    ContractibleSpace ↥(capOpen diskTwoBoundaryCollar) ∧
    PathConnectedSpace ↥((capGluingData diskTwoBoundaryCollar).U₁ ∩ capOpen diskTwoBoundaryCollar) :=
  ⟨capOpen_contractible diskTwoBoundaryCollar, capOverlap_pathConnected diskTwoBoundaryCollar⟩

end SymmetryPhysics.Topology.GeometricBordism
