/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.SmoothBordismCore
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothRealProj

/-!
# Closed 2-Disk `D²` and Null-Bordism of `S¹`

Constructs the closed unit 2-disk `ClosedDiskTwo := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1`
as a compact Hausdorff smooth 2-manifold with boundary modelled on `(𝓡 1).prod (𝓡∂ 1)`, equips it
with an explicit smooth `BoundaryCollar` for `SmoothSphere 1` given by `(z, t) ↦ (1 - t / 2) • z`,
and proves that `[SmoothSphere 1] = 0` in `UnorientedBordismGroup 1 PUnit`.
-/

noncomputable section

open Metric Set Function Filter Topology TopologicalSpace Manifold ContDiff
open SymmetryPhysics.Topology.GeometricBordism.Generators

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Closed 2-Disk `D²` -/

/-- The closed unit 2-disk in `EuclideanSpace ℝ (Fin 2)`. -/
abbrev ClosedDiskTwo : Type :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1

instance : CompactSpace ClosedDiskTwo :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)

private lemma norm_le_one_of_mem_disk (w : ClosedDiskTwo) : ‖w.1‖ ≤ 1 :=
  mem_closedBall_zero_iff.mp w.2

private lemma sq_add_sq_eq_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    (v 0) ^ 2 + (v 1) ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma abs_coord_le_norm (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |v i| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i

/-- Normalize a nonzero point of `D²` onto `S¹` (sending `0` to the basepoint `e₀`). -/
def normalizeDisk (w : ClosedDiskTwo) : SmoothSphere 1 :=
  if h : w.1 ≠ 0 then
    ⟨‖w.1‖⁻¹ • w.1, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
  else
    smoothSphereBasepoint 1

private lemma normalizeDisk_of_pos {w : ClosedDiskTwo} (hw : 0 < ‖w.1‖) :
    (normalizeDisk w : EuclideanSpace ℝ (Fin 2)) = ‖w.1‖⁻¹ • w.1 := by
  simp [normalizeDisk, norm_pos_iff.mp hw]

private lemma continuousOn_normalizeDisk :
    ContinuousOn normalizeDisk {w : ClosedDiskTwo | 0 < ‖w.1‖} := by
  refine continuousOn_iff_continuous_domRestrict.mpr (Continuous.subtype_mk ?_ _)
  exact (((continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val)).inv₀
    fun w ↦ w.2.ne').smul (continuous_subtype_val.comp continuous_subtype_val)).congr
    fun w ↦ (normalizeDisk_of_pos w.2).symm

private abbrev DiskModel : Type :=
  ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)

private def vecOfDiskModel (p : DiskModel) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p.1 0, p.2.1 0 - 2]

private lemma continuous_vecOfDiskModel : Continuous vecOfDiskModel :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_fst
    · exact (continuous_halfCoord.comp continuous_snd).sub continuous_const)

private lemma norm_sq_vecOfDiskModel (p : DiskModel) :
    ‖vecOfDiskModel p‖ ^ 2 = (p.1 0) ^ 2 + (p.2.1 0 - 2) ^ 2 := by
  rw [← sq_add_sq_eq_norm_sq]; rfl

/-- Interior chart on `D²` mapping the open unit disk `{‖w‖ < 1}` into `ℝ × (1, 3) ⊆ ℝ × ℝ≥0`. -/
def diskIntChart : OpenPartialHomeomorph ClosedDiskTwo DiskModel where
  toFun w := (WithLp.toLp 2 (fun _ : Fin 1 ↦ w.1 0), mkHalfClamped (w.1 1 + 2))
  invFun p :=
    if h : ‖vecOfDiskModel p‖ ≤ 1 then ⟨vecOfDiskModel p, mem_closedBall_zero_iff.mpr h⟩
    else ⟨0, by simp⟩
  source := {w : ClosedDiskTwo | ‖w.1‖ < 1}
  target := {p : DiskModel | (p.1 0) ^ 2 + (p.2.1 0 - 2) ^ 2 < 1}
  map_source' w hw := by
    have hlt : ‖w.1‖ < 1 := hw
    have hpos : 0 ≤ w.1 1 + 2 := by linarith [(abs_lt.mp ((abs_coord_le_norm w.1 1).trans_lt hlt)).1]
    change (w.1 0) ^ 2 + (max (w.1 1 + 2) 0 - 2) ^ 2 < 1
    rw [max_eq_left hpos, add_sub_cancel_right, sq_add_sq_eq_norm_sq]
    nlinarith [norm_nonneg w.1]
  map_target' p hp := by
    have hlt : ‖vecOfDiskModel p‖ ^ 2 < 1 := by rw [norm_sq_vecOfDiskModel]; exact hp
    have hnorm : ‖vecOfDiskModel p‖ < 1 := by nlinarith [norm_nonneg (vecOfDiskModel p)]
    change ‖(if h : ‖vecOfDiskModel p‖ ≤ 1 then
      (⟨vecOfDiskModel p, _⟩ : ClosedDiskTwo) else ⟨0, _⟩).1‖ < 1
    rw [dif_pos hnorm.le]; exact hnorm
  left_inv' w hw := by
    have hlt : ‖w.1‖ < 1 := hw
    have hpos : 0 ≤ w.1 1 + 2 := by linarith [(abs_lt.mp ((abs_coord_le_norm w.1 1).trans_lt hlt)).1]
    have hvec : vecOfDiskModel (WithLp.toLp 2 (fun _ : Fin 1 ↦ w.1 0), mkHalfClamped (w.1 1 + 2)) = w.1 := by
      ext i; fin_cases i
      · rfl
      · change max (w.1 1 + 2) 0 - 2 = w.1 1; rw [max_eq_left hpos]; ring
    ext1; dsimp only; rw [dif_pos (hvec.symm ▸ hlt.le)]; exact hvec
  right_inv' p hp := by
    have hlt : ‖vecOfDiskModel p‖ ^ 2 < 1 := by rw [norm_sq_vecOfDiskModel]; exact hp
    have hnorm : ‖vecOfDiskModel p‖ < 1 := by nlinarith [norm_nonneg (vecOfDiskModel p)]
    dsimp only; rw [dif_pos hnorm.le]
    refine Prod.ext (by ext i; rw [Subsingleton.elim i 0]; rfl) ?_
    ext i; rw [Subsingleton.elim i 0]
    change max (p.2.1 0 - 2 + 2) 0 = p.2.1 0
    rw [sub_add_cancel, max_eq_left p.2.2]
  open_source := isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  open_target := isOpen_lt (by
    have h1 : Continuous (fun p : DiskModel ↦ p.1 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_fst
    have h2 : Continuous (fun p : DiskModel ↦ p.2.1 0 - 2) :=
      (continuous_halfCoord.comp continuous_snd).sub continuous_const
    exact (h1.pow 2).add (h2.pow 2)) continuous_const
  continuousOn_toFun :=
    (((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_subtype_val)).prodMk
      (continuous_mkHalfClamped.comp
        (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_subtype_val).add
          continuous_const))).continuousOn
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.subtype_mk ?_ _
    refine (continuous_vecOfDiskModel.comp continuous_subtype_val).congr fun p ↦ ?_
    have hlt : ‖vecOfDiskModel p.1‖ ^ 2 < 1 := by rw [norm_sq_vecOfDiskModel]; exact p.2
    have hnorm : ‖vecOfDiskModel p.1‖ ≤ 1 := by nlinarith [norm_nonneg (vecOfDiskModel p.1)]
    change vecOfDiskModel p.1 = (if h : ‖vecOfDiskModel p.1‖ ≤ 1 then
      (⟨vecOfDiskModel p.1, mem_closedBall_zero_iff.mpr h⟩ : ClosedDiskTwo) else ⟨0, by simp⟩).1
    rw [dif_pos hnorm]

/-- Construct a point of `D²` from a radial scalar clamped to `[0, 1]` and a unit vector on `S¹`. -/
private def mkRadialDisk (r : ℝ) (z : SmoothSphere 1) : ClosedDiskTwo :=
  ⟨(max (min r 1) 0) • z.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _),
      norm_eq_of_mem_sphere, mul_one]
    exact max_le (min_le_right _ _) zero_le_one⟩

private lemma mkRadialDisk_val {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (z : SmoothSphere 1) :
    (mkRadialDisk r z).1 = r • z.1 := by
  change (max (min r 1) 0) • z.1 = r • z.1
  rw [min_eq_left hr1, max_eq_left hr0]

private lemma mkRadialDisk_norm {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (z : SmoothSphere 1) :
    ‖(mkRadialDisk r z).1‖ = r := by
  rw [mkRadialDisk_val hr0 hr1, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0,
    norm_eq_of_mem_sphere, mul_one]

private lemma normalizeDisk_mkRadialDisk {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (z : SmoothSphere 1) :
    normalizeDisk (mkRadialDisk r z) = z := by
  have hnorm : ‖(mkRadialDisk r z).1‖ = r := mkRadialDisk_norm hr0.le hr1 z
  apply Subtype.ext
  rw [normalizeDisk_of_pos (hnorm.symm ▸ hr0), hnorm, mkRadialDisk_val hr0.le hr1,
    smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]

/-- Radial collar chart on `D² \ {0}` induced by a chart `e` on `S¹`. -/
def diskCollarChart (e : OpenPartialHomeomorph (SmoothSphere 1) (EuclideanSpace ℝ (Fin 1))) :
    OpenPartialHomeomorph ClosedDiskTwo DiskModel where
  toFun w := (e (normalizeDisk w), mkHalfClamped (1 - ‖w.1‖))
  invFun p := mkRadialDisk (1 - p.2.1 0) (e.symm p.1)
  source := {w : ClosedDiskTwo | 0 < ‖w.1‖ ∧ normalizeDisk w ∈ e.source}
  target := e.target ×ˢ {t : EuclideanHalfSpace 1 | t.1 0 < 1}
  map_source' w hw := ⟨e.map_source hw.2, by
    change max (1 - ‖w.1‖) 0 < 1; exact max_lt (by linarith [hw.1]) zero_lt_one⟩
  map_target' p hp := by
    have h0 : 0 < 1 - p.2.1 0 := by linarith [show p.2.1 0 < 1 from hp.2]
    have h1 : 1 - p.2.1 0 ≤ 1 := by linarith [p.2.2]
    refine ⟨by rw [mkRadialDisk_norm h0.le h1]; exact h0, ?_⟩
    rw [normalizeDisk_mkRadialDisk h0 h1]; exact e.map_target hp.1
  left_inv' w hw := by
    have hle : ‖w.1‖ ≤ 1 := norm_le_one_of_mem_disk w
    have hr : 1 - (mkHalfClamped (1 - ‖w.1‖)).1 0 = ‖w.1‖ := by
      rw [mkHalfClamped_val_zero, max_eq_left (by linarith)]; ring
    ext1; dsimp only; rw [hr, mkRadialDisk_val hw.1.le hle, e.left_inv hw.2,
      normalizeDisk_of_pos hw.1, smul_smul, mul_inv_cancel₀ hw.1.ne', one_smul]
  right_inv' p hp := by
    have h0 : 0 < 1 - p.2.1 0 := by linarith [show p.2.1 0 < 1 from hp.2]
    have h1 : 1 - p.2.1 0 ≤ 1 := by linarith [p.2.2]
    refine Prod.ext ?_ ?_
    · dsimp only; rw [normalizeDisk_mkRadialDisk h0 h1, e.right_inv hp.1]
    · ext i; rw [Subsingleton.elim i 0]; dsimp only
      rw [mkRadialDisk_norm h0.le h1, sub_sub_cancel, mkHalfClamped_val_zero, max_eq_left p.2.2]
  open_source :=
    continuousOn_normalizeDisk.isOpen_inter_preimage
      (isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)) e.open_source
  open_target := e.open_target.prod (isOpen_lt continuous_halfCoord continuous_const)
  continuousOn_toFun :=
    (e.continuousOn_toFun.comp (continuousOn_normalizeDisk.mono fun _ hw ↦ hw.1) fun _ hw ↦ hw.2).prodMk
      (continuous_mkHalfClamped.comp
        (continuous_const.sub (continuous_norm.comp continuous_subtype_val))).continuousOn
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.subtype_mk ?_ _
    have hr : Continuous (fun p : e.target ×ˢ {t : EuclideanHalfSpace 1 | t.1 0 < 1} ↦
        max (min (1 - p.1.2.1 0) 1) 0) :=
      ((continuous_const.sub (continuous_halfCoord.comp (continuous_snd.comp continuous_subtype_val))).min
        continuous_const).max continuous_const
    have hsymm : Continuous (fun p : e.target ×ˢ {t : EuclideanHalfSpace 1 | t.1 0 < 1} ↦
        (e.symm p.1.1).1) :=
      continuous_subtype_val.comp (continuousOn_iff_continuous_domRestrict.mp
        (e.continuousOn_invFun.comp continuous_fst.continuousOn fun _ hp ↦ hp.1))
    exact hr.smul hsymm

/-- Charted space structure on `ClosedDiskTwo` modelled on `ℝ × ℝ≥0`. -/
instance instChartedSpaceClosedDiskTwo : ChartedSpace DiskModel ClosedDiskTwo where
  atlas := {diskIntChart} ∪ {c | ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 1)) (SmoothSphere 1), c = diskCollarChart e}
  chartAt w :=
    if ‖w.1‖ < 1 then diskIntChart
    else diskCollarChart (chartAt (EuclideanSpace ℝ (Fin 1)) (normalizeDisk w))
  mem_chart_source w := by
    by_cases h : ‖w.1‖ < 1
    · rw [if_pos h]; exact h
    · rw [if_neg h]; exact ⟨by linarith [norm_le_one_of_mem_disk w], mem_chart_source _ _⟩
  chart_mem_atlas w := by
    by_cases h : ‖w.1‖ < 1
    · rw [if_pos h]; exact Or.inl rfl
    · rw [if_neg h]; exact Or.inr ⟨_, chart_mem_atlas _ _, rfl⟩

private lemma diskModelI2_symm_eq {q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)}
    (hq : q ∈ range ((𝓡 1).prod (𝓡∂ 1))) :
    (((𝓡 1).prod (𝓡∂ 1)).symm q).1 = q.1 ∧ (((𝓡 1).prod (𝓡∂ 1)).symm q).2.1 = q.2 := by
  rcases hq with ⟨p, rfl⟩
  exact ⟨rfl, congrArg Subtype.val ((𝓡∂ 1).left_inv p.2)⟩

private lemma contDiffOn_diskInt_to_collar
    {e : OpenPartialHomeomorph (SmoothSphere 1) (EuclideanSpace ℝ (Fin 1))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 1)) (SmoothSphere 1)) :
    let I₂ := (𝓡 1).prod (𝓡∂ 1)
    ContDiffOn ℝ ∞ (I₂ ∘ (diskIntChart.symm.trans (diskCollarChart e)) ∘ I₂.symm)
      (I₂.symm ⁻¹' (diskIntChart.symm.trans (diskCollarChart e)).source ∩ range I₂) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  let E₂ := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  let rawVec : E₂ → EuclideanSpace ℝ (Fin 2) := fun q ↦ WithLp.toLp 2 ![q.1 0, q.2 0 - 2]
  have hraw : ContDiff ℝ ∞ rawVec := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_fst
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_snd).sub contDiff_const
  let U : Opens E₂ := ⟨{q : E₂ | rawVec q ≠ 0}, isOpen_ne.preimage hraw.continuous⟩
  let unitOnU : U → SmoothSphere 1 := Set.codRestrict
    (fun q : U ↦ ‖rawVec q.1‖⁻¹ • rawVec q.1) (Metric.sphere 0 1) fun q ↦ by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr q.2)]
  have hunitU : ContMDiff (𝓘(ℝ, E₂)) (𝓡 1) ∞ unitOnU := by
    have hsm : ContMDiff (𝓘(ℝ, E₂)) (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ∞
        (fun q : U ↦ ‖rawVec q.1‖⁻¹ • rawVec q.1) := fun q ↦ by
      have h1 : ContDiffAt ℝ ∞ (fun x : E₂ ↦ ‖rawVec x‖⁻¹ • rawVec x) q.1 :=
        ((hraw.contDiffAt.norm ℝ q.2).inv (norm_ne_zero_iff.mpr q.2)).smul hraw.contDiffAt
      exact ((contMDiffAt_subtype_iff (U := U) (x := q)).mpr h1.contMDiffAt).contMDiffWithinAt
    exact hsm.codRestrict_sphere (n := 1) _
  have he_smooth : ContMDiffOn (𝓡 1) (𝓡 1) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)
  let unitVec : E₂ → SmoothSphere 1 := fun q ↦
    if hq : rawVec q ≠ 0 then unitOnU ⟨q, hq⟩ else smoothSphereBasepoint 1
  have hunit_at : ∀ q : E₂, rawVec q ≠ 0 → ContMDiffAt (𝓘(ℝ, E₂)) (𝓡 1) ∞ unitVec q := fun q hq ↦
    (contMDiffAt_subtype_iff (U := U) (f := unitVec) (x := ⟨q, hq⟩)).mp
      ((hunitU.contMDiffAt (x := ⟨q, hq⟩)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x : U ↦ by
          have hx : rawVec x.1 ≠ 0 := x.2
          dsimp only [Function.comp_apply, unitVec]; rw [dif_pos hx]))
  have hS_inv : ∀ q ∈ (((𝓡 1).prod (𝓡∂ 1)).symm ⁻¹' (diskIntChart.symm.trans (diskCollarChart e)).source ∩
      range ((𝓡 1).prod (𝓡∂ 1))),
      0 < ‖rawVec q‖ ∧ ‖rawVec q‖ < 1 ∧ unitVec q ∈ e.source ∧
      (diskIntChart.symm (((𝓡 1).prod (𝓡∂ 1)).symm q)).1 = rawVec q ∧
      normalizeDisk (diskIntChart.symm (((𝓡 1).prod (𝓡∂ 1)).symm q)) = unitVec q := by
    intro q ⟨hsrc, hrg⟩
    obtain ⟨h1, h2⟩ := diskModelI2_symm_eq hrg
    have hveq : vecOfDiskModel (((𝓡 1).prod (𝓡∂ 1)).symm q) = rawVec q := by
      ext i; fin_cases i
      · change (((𝓡 1).prod (𝓡∂ 1)).symm q).1 0 = q.1 0; rw [h1]
      · change (((𝓡 1).prod (𝓡∂ 1)).symm q).2.1 0 - 2 = q.2 0 - 2; rw [h2]
    have hlt1 : (q.1 0) ^ 2 + (q.2 0 - 2) ^ 2 < 1 := by
      have ht : ((𝓡 1).prod (𝓡∂ 1)).symm q ∈ diskIntChart.target := hsrc.1
      change ((((𝓡 1).prod (𝓡∂ 1)).symm q).1 0) ^ 2 + ((((𝓡 1).prod (𝓡∂ 1)).symm q).2.1 0 - 2) ^ 2 < 1 at ht
      rwa [h1, h2] at ht
    have hnorm_lt : ‖rawVec q‖ < 1 := by
      have hsq : ‖rawVec q‖ ^ 2 < 1 := by rw [← sq_add_sq_eq_norm_sq]; exact hlt1
      nlinarith [norm_nonneg (rawVec q)]
    have hval : (diskIntChart.symm (((𝓡 1).prod (𝓡∂ 1)).symm q)).1 = rawVec q := by
      change (if h : ‖vecOfDiskModel (((𝓡 1).prod (𝓡∂ 1)).symm q)‖ ≤ 1 then
        (⟨vecOfDiskModel (((𝓡 1).prod (𝓡∂ 1)).symm q), _⟩ : ClosedDiskTwo) else ⟨0, _⟩).1 = rawVec q
      rw [dif_pos (hveq.symm ▸ hnorm_lt.le)]; exact hveq
    have hmemC : diskIntChart.symm (((𝓡 1).prod (𝓡∂ 1)).symm q) ∈ (diskCollarChart e).source := hsrc.2
    have hpos : 0 < ‖rawVec q‖ := by rw [← hval]; exact hmemC.1
    have hne : rawVec q ≠ 0 := norm_pos_iff.mp hpos
    have hu : normalizeDisk (diskIntChart.symm (((𝓡 1).prod (𝓡∂ 1)).symm q)) = unitVec q := by
      apply Subtype.ext; rw [normalizeDisk_of_pos hmemC.1, hval]; simp [unitVec, unitOnU, hne]
    exact ⟨hpos, hnorm_lt, hu ▸ hmemC.2, hval, hu⟩
  let g : E₂ → E₂ := fun q ↦ (e (unitVec q), WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 - ‖rawVec q‖))
  have hg_smooth : ContDiffOn ℝ ∞ g
      (((𝓡 1).prod (𝓡∂ 1)).symm ⁻¹' (diskIntChart.symm.trans (diskCollarChart e)).source ∩
        range ((𝓡 1).prod (𝓡∂ 1))) := fun q hq ↦ by
    obtain ⟨hpos, _, hmem, _, _⟩ := hS_inv q hq
    have hne : rawVec q ≠ 0 := norm_pos_iff.mp hpos
    have hfst : ContDiffAt ℝ ∞ (fun x : E₂ ↦ e (unitVec x)) q := contMDiffAt_iff_contDiffAt.mp <|
      ((he_smooth (unitVec q) hmem).contMDiffAt (e.open_source.mem_nhds hmem)).comp q (hunit_at q hne)
    have hsnd : ContDiffAt ℝ ∞ (fun x : E₂ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 - ‖rawVec x‖)) q :=
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.contDiffAt.comp q
        (contDiffAt_pi.mpr fun _ ↦ contDiffAt_const.sub (hraw.contDiffAt.norm ℝ hne))
    exact (hfst.prodMk hsnd).contDiffWithinAt
  refine hg_smooth.congr fun q hq ↦ ?_
  obtain ⟨_, hnorm_lt, _, hval, hu⟩ := hS_inv q hq
  refine Prod.ext (congrArg e hu) ?_
  ext i; rw [Subsingleton.elim i 0]
  change max (1 - ‖(diskIntChart.symm (((𝓡 1).prod (𝓡∂ 1)).symm q)).1‖) 0 = 1 - ‖rawVec q‖
  rw [hval, max_eq_left (by linarith)]

private lemma contDiffOn_collar_to_diskInt
    {e : OpenPartialHomeomorph (SmoothSphere 1) (EuclideanSpace ℝ (Fin 1))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 1)) (SmoothSphere 1)) :
    let I₂ := (𝓡 1).prod (𝓡∂ 1)
    ContDiffOn ℝ ∞ (I₂ ∘ ((diskCollarChart e).symm.trans diskIntChart) ∘ I₂.symm)
      (I₂.symm ⁻¹' ((diskCollarChart e).symm.trans diskIntChart).source ∩ range I₂) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  let E₂ := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  have he_symm : ContMDiffOn (𝓡 1) (𝓡 1) ∞ e.symm e.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)
  have hval_smooth : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 1) ↦ (e.symm x).1) e.target :=
    contMDiffOn_iff_contDiffOn.mp ((contMDiff_coe_sphere (m := ∞)).comp_contMDiffOn he_symm)
  let vec : E₂ → EuclideanSpace ℝ (Fin 2) := fun q ↦ (1 - q.2 0) • (e.symm q.1).1
  let g : E₂ → E₂ := fun q ↦
    (WithLp.toLp 2 (fun _ : Fin 1 ↦ vec q 0), WithLp.toLp 2 (fun _ : Fin 1 ↦ vec q 1 + 2))
  have hvec_smooth : ContDiffOn ℝ ∞ vec (e.target ×ˢ univ) :=
    (contDiffOn_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_snd).contDiffOn).smul
      (hval_smooth.comp contDiff_fst.contDiffOn fun _ hq ↦ hq.1)
  have hg_smooth : ContDiffOn ℝ ∞ g (e.target ×ˢ univ) :=
    ((EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hvec_smooth)).prodMk
    ((EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun _ ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hvec_smooth).add contDiffOn_const))
  have hsub : (((𝓡 1).prod (𝓡∂ 1)).symm ⁻¹' ((diskCollarChart e).symm.trans diskIntChart).source ∩
      range ((𝓡 1).prod (𝓡∂ 1))) ⊆ e.target ×ˢ univ := fun q ⟨hsrc, hrg⟩ ↦
    ⟨(diskModelI2_symm_eq hrg).1 ▸ hsrc.1.1, mem_univ _⟩
  refine (hg_smooth.mono hsub).congr fun q ⟨hsrc, hrg⟩ ↦ ?_
  obtain ⟨h1, h2⟩ := diskModelI2_symm_eq hrg
  have h0 : 0 ≤ q.2 0 := by rcases hrg with ⟨p, rfl⟩; exact p.2.2
  have hlt1 : q.2 0 < 1 := by have ht : (((𝓡 1).prod (𝓡∂ 1)).symm q).2.1 0 < 1 := hsrc.1.2; rwa [h2] at ht
  have hinv_val : ((diskCollarChart e).symm (((𝓡 1).prod (𝓡∂ 1)).symm q)).1 = vec q := by
    change (mkRadialDisk (1 - (((𝓡 1).prod (𝓡∂ 1)).symm q).2.1 0) (e.symm (((𝓡 1).prod (𝓡∂ 1)).symm q).1)).1 = _
    rw [h1, h2, mkRadialDisk_val (by linarith) (by linarith)]
  have hnorm_lt : ‖vec q‖ < 1 := by rw [← hinv_val]; exact hsrc.2
  have hpos2 : 0 ≤ vec q 1 + 2 := by
    linarith [(abs_lt.mp ((abs_coord_le_norm (vec q) 1).trans_lt hnorm_lt)).1]
  refine Prod.ext (by ext i; rw [Subsingleton.elim i 0]; change ((diskCollarChart e).symm _).1 0 = _; rw [hinv_val]) ?_
  ext i; rw [Subsingleton.elim i 0]
  change max (((diskCollarChart e).symm (((𝓡 1).prod (𝓡∂ 1)).symm q)).1 1 + 2) 0 = vec q 1 + 2
  rw [hinv_val, max_eq_left hpos2]

private lemma contDiffOn_collar_to_collar
    {e₁ e₂ : OpenPartialHomeomorph (SmoothSphere 1) (EuclideanSpace ℝ (Fin 1))}
    (he₁ : e₁ ∈ atlas (EuclideanSpace ℝ (Fin 1)) (SmoothSphere 1))
    (he₂ : e₂ ∈ atlas (EuclideanSpace ℝ (Fin 1)) (SmoothSphere 1)) :
    let I₂ := (𝓡 1).prod (𝓡∂ 1)
    ContDiffOn ℝ ∞ (I₂ ∘ ((diskCollarChart e₁).symm.trans (diskCollarChart e₂)) ∘ I₂.symm)
      (I₂.symm ⁻¹' ((diskCollarChart e₁).symm.trans (diskCollarChart e₂)).source ∩ range I₂) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  let E₂ := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  have htr : ContDiffOn ℝ ∞ (e₁.symm.trans e₂) (e₁.symm.trans e₂).source := by
    have h := (contDiffGroupoid ∞ (𝓡 1)).compatible he₁ he₂
    simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using h.1
  have hhelper : ∀ q ∈ (((𝓡 1).prod (𝓡∂ 1)).symm ⁻¹' ((diskCollarChart e₁).symm.trans (diskCollarChart e₂)).source ∩
      range ((𝓡 1).prod (𝓡∂ 1))),
      0 ≤ q.2 0 ∧ q.2 0 < 1 ∧
      normalizeDisk ((diskCollarChart e₁).symm (((𝓡 1).prod (𝓡∂ 1)).symm q)) = e₁.symm q.1 ∧
      ‖((diskCollarChart e₁).symm (((𝓡 1).prod (𝓡∂ 1)).symm q)).1‖ = 1 - q.2 0 ∧
      q.1 ∈ (e₁.symm.trans e₂).source := by
    intro q ⟨hsrc, hrg⟩
    obtain ⟨h1, h2⟩ := diskModelI2_symm_eq hrg
    have h0 : 0 ≤ q.2 0 := by rcases hrg with ⟨p, rfl⟩; exact p.2.2
    have hlt1 : q.2 0 < 1 := by have ht : (((𝓡 1).prod (𝓡∂ 1)).symm q).2.1 0 < 1 := hsrc.1.2; rwa [h2] at ht
    have hnorm : ‖((diskCollarChart e₁).symm (((𝓡 1).prod (𝓡∂ 1)).symm q)).1‖ = 1 - q.2 0 := by
      change ‖(mkRadialDisk (1 - (((𝓡 1).prod (𝓡∂ 1)).symm q).2.1 0) _).1‖ = _
      rw [h2, mkRadialDisk_norm (by linarith) (by linarith)]
    have hu : normalizeDisk ((diskCollarChart e₁).symm (((𝓡 1).prod (𝓡∂ 1)).symm q)) = e₁.symm q.1 := by
      change normalizeDisk (mkRadialDisk (1 - (((𝓡 1).prod (𝓡∂ 1)).symm q).2.1 0) (e₁.symm (((𝓡 1).prod (𝓡∂ 1)).symm q).1)) = _
      rw [h1, h2, normalizeDisk_mkRadialDisk (by linarith) (by linarith)]
    have hmem2 : e₁.symm q.1 ∈ e₂.source := by rw [← hu]; exact hsrc.2.2
    exact ⟨h0, hlt1, hu, hnorm, ⟨h1 ▸ hsrc.1.1, hmem2⟩⟩
  have hprod : ContDiffOn ℝ ∞ (fun q : E₂ ↦ ((e₁.symm.trans e₂) q.1, q.2)) ((e₁.symm.trans e₂).source ×ˢ univ) :=
    (htr.comp contDiff_fst.contDiffOn fun _ hq ↦ hq.1).prodMk contDiff_snd.contDiffOn
  have hsub : (((𝓡 1).prod (𝓡∂ 1)).symm ⁻¹' ((diskCollarChart e₁).symm.trans (diskCollarChart e₂)).source ∩
      range ((𝓡 1).prod (𝓡∂ 1))) ⊆ (e₁.symm.trans e₂).source ×ˢ univ :=
    fun q hq ↦ ⟨(hhelper q hq).2.2.2.2, mem_univ _⟩
  refine (hprod.mono hsub).congr fun q hq ↦ ?_
  obtain ⟨h0, _, hu, hnorm, _⟩ := hhelper q hq
  refine Prod.ext (congrArg e₂ hu) ?_
  ext i; rw [Subsingleton.elim i 0]
  change max (1 - ‖((diskCollarChart e₁).symm (((𝓡 1).prod (𝓡∂ 1)).symm q)).1‖) 0 = q.2 0
  rw [hnorm, sub_sub_cancel, max_eq_left h0]

/-- `ClosedDiskTwo` is a `C^∞` smooth 2-manifold with boundary modelled on `(𝓡 1).prod (𝓡∂ 1)`. -/
instance instIsManifoldClosedDiskTwo : IsManifold ((𝓡 1).prod (𝓡∂ 1)) ∞ ClosedDiskTwo := by
  refine isManifold_of_contDiffOn ((𝓡 1).prod (𝓡∂ 1)) ∞ ClosedDiskTwo ?_
  rintro c₁ c₂ (rfl | ⟨e₁, he₁, rfl⟩) (rfl | ⟨e₂, he₂, rfl⟩)
  · exact contDiffOn_id.congr fun q ⟨hsrc, hrg⟩ ↦ by
      simp only [Function.comp_apply, OpenPartialHomeomorph.trans_apply,
        diskIntChart.right_inv hsrc.1, ((𝓡 1).prod (𝓡∂ 1)).right_inv hrg, id_eq]
  · exact contDiffOn_diskInt_to_collar he₂
  · exact contDiffOn_collar_to_diskInt he₁
  · exact contDiffOn_collar_to_collar he₁ he₂

/-- The manifold boundary of `ClosedDiskTwo` is precisely the unit circle `{w | ‖w.1‖ = 1}`. -/
theorem boundary_closedDiskTwo :
    ((𝓡 1).prod (𝓡∂ 1)).boundary ClosedDiskTwo = {w : ClosedDiskTwo | ‖w.1‖ = 1} := by
  ext w; constructor
  · intro hw
    by_contra hne
    have hlt : ‖w.1‖ < 1 := lt_of_le_of_ne (norm_le_one_of_mem_disk w) hne
    have hpos : 0 < w.1 1 + 2 := by linarith [(abs_lt.mp ((abs_coord_le_norm w.1 1).trans_lt hlt)).1]
    have hchart : chartAt DiskModel w = diskIntChart := if_pos hlt
    have hint : ((𝓡 1).prod (𝓡∂ 1)).IsInteriorPoint w := by
      change ((𝓡 1).prod (𝓡∂ 1)) (chartAt DiskModel w w) ∈ interior (range ((𝓡 1).prod (𝓡∂ 1)))
      rw [hchart, ModelWithCorners.range_prod, interior_prod_eq]
      refine ⟨by simp, ?_⟩
      rw [interior_range_modelWithCornersEuclideanHalfSpace]
      change (0 : ℝ) < max (w.1 1 + 2) 0
      exact lt_max_of_lt_left hpos
    exact Set.disjoint_left.mp ((𝓡 1).prod (𝓡∂ 1)).disjoint_interior_boundary hint hw
  · intro h1
    have h1' : ‖w.1‖ = 1 := h1
    have hchart : chartAt DiskModel w =
        diskCollarChart (chartAt (EuclideanSpace ℝ (Fin 1)) (normalizeDisk w)) := if_neg (by linarith)
    change ((𝓡 1).prod (𝓡∂ 1)).IsBoundaryPoint w
    rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint]
    change ((𝓡 1).prod (𝓡∂ 1)) (chartAt DiskModel w w) ∉ interior (range ((𝓡 1).prod (𝓡∂ 1)))
    rw [hchart, ModelWithCorners.range_prod, interior_prod_eq]
    rintro ⟨_, h2⟩
    have hpos : (0 : ℝ) < ((diskCollarChart (chartAt (EuclideanSpace ℝ (Fin 1)) (normalizeDisk w)) w).2).1 0 :=
      (isInteriorPoint_halfSpace_iff _).mp h2
    change (0 : ℝ) < max (1 - ‖w.1‖) 0 at hpos
    rw [h1', sub_self, max_self] at hpos
    exact lt_irrefl 0 hpos

/-! ### 2. Explicit Smooth Boundary Collar `(z, t) ↦ (1 - t / 2) • z` -/

/-- The explicit smooth boundary collar `(z, t) ↦ (1 - t / 2) • z` of `S¹` into `D²`. -/
def diskTwoBoundaryCollar : BoundaryCollar (𝓡 1) ∞ (SmoothSphere 1) ClosedDiskTwo where
  targetOpen := ⟨{w : ClosedDiskTwo | 1 / 2 < ‖w.1‖},
    isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)⟩
  toDiffeomorph :=
    { toEquiv :=
        { toFun := fun p ↦
            have hp : p.1.2.1 0 < 1 := p.2
            have h0 : 0 ≤ p.1.2.1 0 := p.1.2.2
            ⟨mkRadialDisk (1 - p.1.2.1 0 / 2) p.1.1, by
              change (1 / 2 : ℝ) < ‖(mkRadialDisk (1 - p.1.2.1 0 / 2) p.1.1).1‖
              rw [mkRadialDisk_norm (by linarith) (by linarith)]; linarith⟩
          invFun := fun w ↦
            have hw : 1 / 2 < ‖w.1.1‖ := w.2
            have hle : ‖w.1.1‖ ≤ 1 := norm_le_one_of_mem_disk w.1
            ⟨(normalizeDisk w.1, mkHalf (2 * (1 - ‖w.1.1‖)) (by linarith)), by
              change 2 * (1 - ‖w.1.1‖) < 1; linarith⟩
          left_inv := fun ⟨⟨z, t⟩, (ht : t.1 0 < 1)⟩ ↦ by
            have h0 : 0 ≤ t.1 0 := t.2
            ext1; refine Prod.ext (normalizeDisk_mkRadialDisk (by linarith) (by linarith) z) ?_
            ext i; rw [Subsingleton.elim i 0]
            change 2 * (1 - ‖(mkRadialDisk (1 - t.1 0 / 2) z).1‖) = t.1 0
            rw [mkRadialDisk_norm (by linarith) (by linarith)]; ring
          right_inv := fun ⟨w, (hw : 1 / 2 < ‖w.1‖)⟩ ↦ by
            have hpos : 0 < ‖w.1‖ := by linarith
            have hle : ‖w.1‖ ≤ 1 := norm_le_one_of_mem_disk w
            ext1; ext1
            change (mkRadialDisk (1 - 2 * (1 - ‖w.1‖) / 2) (normalizeDisk w)).1 = w.1
            rw [show 1 - 2 * (1 - ‖w.1‖) / 2 = ‖w.1‖ by ring, mkRadialDisk_val hpos.le hle,
              normalizeDisk_of_pos hpos, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] }
      contMDiff_toFun := by
        rw [BoundaryCollar.contMDiff_opens_iff]
        intro ⟨⟨z, t⟩, (ht : t.1 0 < 1)⟩
        let e := chartAt (EuclideanSpace ℝ (Fin 1)) z
        let c₂ := diskCollarChart e
        have hc₁ := IsManifold.subset_maximalAtlas (I := (𝓡 1).prod (𝓡∂ 1)) (n := ∞)
          (chart_mem_atlas DiskModel (z, (0 : EuclideanHalfSpace 1)))
        have hc₂_atl : c₂ ∈ atlas DiskModel ClosedDiskTwo := Or.inr ⟨e, chart_mem_atlas _ z, rfl⟩
        have hc₂ := IsManifold.subset_maximalAtlas (I := (𝓡 1).prod (𝓡∂ 1)) (n := ∞) hc₂_atl
        let f : SmoothSphere 1 × EuclideanHalfSpace 1 → ClosedDiskTwo :=
          fun p ↦ mkRadialDisk (1 - p.2.1 0 / 2) p.1
        let Uset : Set (SmoothSphere 1 × EuclideanHalfSpace 1) := e.source ×ˢ {s : EuclideanHalfSpace 1 | s.1 0 < 1}
        have hUopen : IsOpen Uset := e.open_source.prod (isOpen_lt continuous_halfCoord continuous_const)
        have hfon : ContMDiffOn ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ f Uset := by
          rw [contMDiffOn_iff_of_mem_maximalAtlas' hc₁ hc₂ (fun _ hp ↦ ⟨hp.1, mem_univ _⟩) (fun p hp ↦ by
            have h0 : 0 ≤ p.2.1 0 := p.2.2; have h1 : p.2.1 0 < 1 := hp.2
            refine ⟨by rw [mkRadialDisk_norm (by linarith) (by linarith)]; linarith, ?_⟩
            rw [normalizeDisk_mkRadialDisk (by linarith) (by linarith)]; exact hp.1)]
          refine (contDiff_fst.prodMk (contDiff_snd.const_smul (2⁻¹ : ℝ))).contDiffOn.congr ?_
          rintro _ ⟨p, hp, rfl⟩
          have h0 : 0 ≤ p.2.1 0 := p.2.2; have h1 : p.2.1 0 < 1 := hp.2
          have hmem : p ∈ (chartAt DiskModel (z, (0 : EuclideanHalfSpace 1))).source := ⟨hp.1, mem_univ _⟩
          have hleft := (chartAt DiskModel (z, (0 : EuclideanHalfSpace 1))).extend_left_inv
            (I := (𝓡 1).prod (𝓡∂ 1)) hmem
          simp only [Function.comp_apply, hleft]
          refine Prod.ext ?_ ?_
          · change e (normalizeDisk (mkRadialDisk (1 - p.2.1 0 / 2) p.1)) = e p.1
            exact congrArg e (normalizeDisk_mkRadialDisk (by linarith) (by linarith) p.1)
          · ext i; rw [Subsingleton.elim i 0]
            change max (1 - ‖(mkRadialDisk (1 - p.2.1 0 / 2) p.1).1‖) 0 = 2⁻¹ * p.2.1 0
            rw [mkRadialDisk_norm (by linarith) (by linarith),
              show 1 - (1 - p.2.1 0 / 2) = 2⁻¹ * p.2.1 0 by ring, max_eq_left (by linarith)]
        have hAt : ContMDiffAt ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ f (z, t) :=
          (hfon (z, t) ⟨mem_chart_source _ z, ht⟩).contMDiffAt (hUopen.mem_nhds ⟨mem_chart_source _ z, ht⟩)
        exact (contMDiffAt_subtype_iff (U := collarOpen (SmoothSphere 1)) (x := ⟨(z, t), ht⟩)).mpr hAt
      contMDiff_invFun := by
        rw [BoundaryCollar.contMDiff_opens_iff]
        intro ⟨w, (hw : 1 / 2 < ‖w.1‖)⟩
        let e := chartAt (EuclideanSpace ℝ (Fin 1)) (normalizeDisk w)
        let c₁ := diskCollarChart e
        let c₂ := e.prod (chartAt (EuclideanHalfSpace 1) (0 : EuclideanHalfSpace 1))
        have hc₁_atl : c₁ ∈ atlas DiskModel ClosedDiskTwo := Or.inr ⟨e, chart_mem_atlas _ _, rfl⟩
        have hc₁ := IsManifold.subset_maximalAtlas (I := (𝓡 1).prod (𝓡∂ 1)) (n := ∞) hc₁_atl
        have hc₂ := IsManifold.subset_maximalAtlas (I := (𝓡 1).prod (𝓡∂ 1)) (n := ∞)
          (chart_mem_atlas _ (normalizeDisk w, (0 : EuclideanHalfSpace 1)))
        let g : ClosedDiskTwo → SmoothSphere 1 × EuclideanHalfSpace 1 := fun x ↦
          (normalizeDisk x, mkHalfClamped (2 * (1 - ‖x.1‖)))
        let Vset : Set ClosedDiskTwo := {x : ClosedDiskTwo | 1 / 2 < ‖x.1‖ ∧ normalizeDisk x ∈ e.source}
        have hVopen : IsOpen Vset :=
          (continuousOn_normalizeDisk.mono fun x (hx : 1 / 2 < ‖x.1‖) ↦ show 0 < ‖x.1‖ by linarith).isOpen_inter_preimage
            (isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)) e.open_source
        have hgon : ContMDiffOn ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ g Vset := by
          rw [contMDiffOn_iff_of_mem_maximalAtlas' hc₁ hc₂ (fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩) (fun _ hx ↦ ⟨hx.2, mem_univ _⟩)]
          refine (contDiff_fst.prodMk (contDiff_snd.const_smul (2 : ℝ))).contDiffOn.congr ?_
          rintro _ ⟨x, hx, rfl⟩
          have hmem : x ∈ c₁.source := ⟨by linarith [hx.1], hx.2⟩
          have hle : ‖x.1‖ ≤ 1 := norm_le_one_of_mem_disk x
          simp only [Function.comp_apply, OpenPartialHomeomorph.extend_left_inv _ hmem]
          refine Prod.ext rfl ?_
          ext i; rw [Subsingleton.elim i 0]
          change max (2 * (1 - ‖x.1‖)) 0 = 2 * max (1 - ‖x.1‖) 0
          rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        have hAt : ContMDiffAt ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ g w :=
          (hgon w ⟨hw, mem_chart_source _ _⟩).contMDiffAt (hVopen.mem_nhds ⟨hw, mem_chart_source _ _⟩)
        exact ((contMDiffAt_subtype_iff
          (U := ⟨{x : ClosedDiskTwo | 1 / 2 < ‖x.1‖}, isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)⟩)
          (x := ⟨w, hw⟩)).mpr hAt).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun ⟨x, _⟩ ↦
            Prod.ext rfl (mkHalfClamped_eq_mkHalf (by linarith [norm_le_one_of_mem_disk x])).symm) }

lemma diskTwoBoundaryCollar_bdy (z : SmoothSphere 1) :
    diskTwoBoundaryCollar.bdy z = ⟨z.1, by simp [Metric.mem_closedBall, norm_eq_of_mem_sphere]⟩ := by
  ext1; change (mkRadialDisk (1 - (0 : ℝ) / 2) z).1 = z.1
  rw [show (1 - (0 : ℝ) / 2) = 1 by norm_num, mkRadialDisk_val zero_le_one le_rfl, one_smul]

/-- `SmoothSphere 1` packaged as a `HausdorffSingularManifold` over `PUnit`. -/
abbrev smoothSphereOneHSM : HausdorffSingularManifold.{0} PUnit ∞ (𝓡 1) where
  M := SmoothSphere 1
  f := fun _ ↦ PUnit.unit
  hf := continuous_const

/-- The closed unit 2-disk provides a smooth null-bordism of `SmoothSphere 1`. -/
def closedDiskTwoNullBordism :
    SmoothBordism smoothSphereOneHSM (HausdorffSingularManifold.empty PUnit PEmpty (𝓡 1)) where
  W := ClosedDiskTwo
  F := fun _ ↦ PUnit.unit
  hF := continuous_const
  leftCollar := diskTwoBoundaryCollar
  rightCollar := BoundaryCollar.empty
  disjoint_collars := disjoint_empty _
  boundary_eq := by
    rw [boundary_closedDiskTwo]; ext w; constructor
    · intro h1
      refine Or.inl ⟨⟨w.1, by simpa [Metric.mem_sphere, dist_zero_right] using h1⟩, ?_⟩
      exact diskTwoBoundaryCollar_bdy _
    · rintro (⟨z, rfl⟩ | ⟨e, _⟩)
      · rw [diskTwoBoundaryCollar_bdy]; exact norm_eq_of_mem_sphere z
      · exact e.elim
  left_compat := fun _ ↦ rfl
  right_compat := fun e ↦ e.elim

/-- `SmoothSphere 1` is null-bordant in `UnorientedBordismGroup 1 PUnit`. -/
theorem smoothSphereOne_nullBordant :
    UnorientedBordismGroupK.mk smoothSphereOneHSM = (0 : UnorientedBordismGroup 1 PUnit) :=
  Quotient.sound ⟨closedDiskTwoNullBordism⟩

end SymmetryPhysics.Topology.GeometricBordism
