/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.ExteriorDerivative

/-!
# Poincaré Lemma on Star-Shaped and Convex Open Subsets of `ℝ^d`

This file proves the smooth Poincaré lemma on star-shaped (in particular, convex) open subsets
`U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))`:

1. **Parametric interval-integral smoothness:** `hasFDerivAt_intervalIntegral_of_contDiffOn` and
   `contDiffOn_intervalIntegral` prove `C^∞` smoothness and differentiation under the integral
   sign for `x ↦ ∫ t in (0 : ℝ)..1, F x t`.
2. **Coordinate forms on open Euclidean subsets:** `openFormToEuclid` and `diffFormOfOpenEuclid`
   identify `DiffForm (𝓡 d) U k` with `C^∞` alternating-form maps on `U ⊆ ℝ^d` and match
   `GeometricBordism.extDeriv` with `euclidExtDeriv`.
3. **Radial Poincaré homotopy and cohomology vanishing:** `poincareHomotopy` satisfies the Cartan
   homotopy formula `d(H η) + H(d η) = η` (`poincareHomotopy_cartan`), yielding
   `deRhamCohomology_succ_starShaped_subsingleton`, `deRhamCohomology_zero_starShaped`
   (`H^0_{dR}(U) ≃ₗ[ℝ] ℝ`), and `deRhamCohomology_empty_subsingleton`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold MeasureTheory
open scoped Classical ContDiff Interval

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Smoothness and Differentiation of Parametric `[0, 1]` Interval Integrals -/

section ParametricIntervalIntegral

private lemma uIoc_zero_one_subset_Icc : Set.uIoc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := by
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact Set.Ioc_subset_Icc_self

private lemma exists_local_bound_Icc {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set E} (hU : IsOpen U) {G : E → ℝ → V}
    (hG : ContinuousOn (Function.uncurry G) (U ×ˢ Set.Icc (0 : ℝ) 1)) {x : E} (hx : x ∈ U) :
    ∃ r > 0, Metric.closedBall x r ⊆ U ∧ ∃ C : ℝ, ∀ z ∈ Metric.closedBall x r, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖G z t‖ ≤ C := by
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hcb : Metric.closedBall x (δ / 2) ⊆ U := (Metric.closedBall_subset_ball (half_lt_self hδ_pos)).trans hball
  obtain ⟨C, hC⟩ := (((isCompact_closedBall x (δ / 2)).prod isCompact_Icc).image_of_continuousOn
    (continuous_norm.comp_continuousOn (hG.mono (Set.prod_mono hcb Subset.rfl)))).isBounded.subset_closedBall (0 : ℝ)
  refine ⟨δ / 2, half_pos hδ_pos, hcb, max C 0, fun z hz t ht ↦ ?_⟩
  have hmem : ‖G z t‖ ∈ Metric.closedBall (0 : ℝ) C := hC ⟨(z, t), ⟨hz, ht⟩, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hmem
  exact hmem.trans (le_max_left C 0)

private lemma hasFDerivAt_partial_of_contDiffOn {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set E} (hU : IsOpen U) {F : E → ℝ → V}
    (hF : ContDiffOn ℝ (1 : ℕ) (Function.uncurry F) (U ×ˢ Set.Icc (0 : ℝ) 1))
    {x : E} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasFDerivAt (fun y ↦ F y t)
      ((fderivWithin ℝ (Function.uncurry F) (U ×ˢ Set.Icc (0 : ℝ) 1) (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x := by
  have hdiff := ((hF (x, t) ⟨hx, ht⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hinl : HasFDerivWithinAt (fun y : E ↦ (y, t)) (ContinuousLinearMap.inl ℝ E ℝ) U x :=
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)).hasFDerivWithinAt
  exact (hdiff.comp x hinl (fun y (hy : y ∈ U) ↦ Set.mk_mem_prod hy ht)).hasFDerivAt (hU.mem_nhds hx)

/-- Differentiation under the integral sign for a `C¹` family on `U × [0, 1]` (`U` open). -/
theorem hasFDerivAt_intervalIntegral_of_contDiffOn {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ E] [CompleteSpace V]
    {U : Set E} (hU : IsOpen U) {F : E → ℝ → V}
    (hF : ContDiffOn ℝ (1 : ℕ) (Function.uncurry F) (U ×ˢ Set.Icc (0 : ℝ) 1)) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun z ↦ ∫ t in (0 : ℝ)..1, F z t)
      (∫ t in (0 : ℝ)..1, (fderivWithin ℝ (Function.uncurry F) (U ×ˢ Set.Icc (0 : ℝ) 1) (x, t)).comp
        (ContinuousLinearMap.inl ℝ E ℝ)) x := by
  let F' : E → ℝ → (E →L[ℝ] V) := fun z t ↦
    (fderivWithin ℝ (Function.uncurry F) (U ×ˢ Set.Icc (0 : ℝ) 1) (z, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hF'_cont : ContinuousOn (Function.uncurry F') (U ×ˢ Set.Icc (0 : ℝ) 1) :=
    ((ContinuousLinearMap.compL ℝ E (E × ℝ) V).flip (ContinuousLinearMap.inl ℝ E ℝ)).continuous.comp_continuousOn
      (hF.fderivWithin (hU.uniqueDiffOn.prod (uniqueDiffOn_Icc zero_lt_one)) (m := (0 : ℕ)) (by norm_num)).continuousOn
  obtain ⟨r, hr_pos, hcb_sub, _, hbound⟩ := exists_local_bound_Icc hU hF'_cont hx
  exact intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.closedBall_mem_nhds x hr_pos)
    (by filter_upwards [hU.mem_nhds hx] with z hz
        exact ((hF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun t ht ↦ ⟨hz, ht⟩).mono uIoc_zero_one_subset_Icc).aestronglyMeasurable measurableSet_uIoc)
    ((hF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hx, ht⟩).intervalIntegrable_of_Icc (by norm_num))
    (((hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hx, ht⟩).mono uIoc_zero_one_subset_Icc).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun t ht z hz ↦ hbound z hz t (uIoc_zero_one_subset_Icc ht)) intervalIntegrable_const
    (Filter.Eventually.of_forall fun t ht z hz ↦ hasFDerivAt_partial_of_contDiffOn hU hF (hcb_sub hz) (uIoc_zero_one_subset_Icc ht))

private lemma fderiv_intervalIntegral_eval {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {U : Set E} (hU : IsOpen U) {F : E → ℝ → V}
    (hF : ContDiffOn ℝ (1 : ℕ) (Function.uncurry F) (U ×ˢ Set.Icc (0 : ℝ) 1)) {x : E} (hx : x ∈ U) (u : E) (L : V →L[ℝ] W) :
    L (fderiv ℝ (fun z ↦ ∫ t in (0 : ℝ)..1, F z t) x u) =
      ∫ t in (0 : ℝ)..1, L (((fderivWithin ℝ (Function.uncurry F) (U ×ˢ Set.Icc (0 : ℝ) 1) (x, t)).comp
        (ContinuousLinearMap.inl ℝ E ℝ)) u) ∧
    IntervalIntegrable (fun t ↦ L (((fderivWithin ℝ (Function.uncurry F) (U ×ˢ Set.Icc (0 : ℝ) 1) (x, t)).comp
        (ContinuousLinearMap.inl ℝ E ℝ)) u)) volume 0 1 := by
  have hF'_cont : ContinuousOn (fun t ↦ (fderivWithin ℝ (Function.uncurry F) (U ×ˢ Set.Icc (0 : ℝ) 1) (x, t)).comp
      (ContinuousLinearMap.inl ℝ E ℝ)) (Set.Icc (0 : ℝ) 1) :=
    (((ContinuousLinearMap.compL ℝ E (E × ℝ) V).flip (ContinuousLinearMap.inl ℝ E ℝ)).continuous.comp_continuousOn
      (hF.fderivWithin (hU.uniqueDiffOn.prod (uniqueDiffOn_Icc zero_lt_one)) (m := (0 : ℕ)) (by norm_num)).continuousOn).comp
      (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hx, ht⟩
  let ev : (E →L[ℝ] V) →L[ℝ] W := L.comp (ContinuousLinearMap.apply ℝ V u)
  refine ⟨?_, (ev.continuous.comp_continuousOn hF'_cont).intervalIntegrable_of_Icc (by norm_num)⟩
  rw [(hasFDerivAt_intervalIntegral_of_contDiffOn hU hF hx).fderiv]
  exact (ev.intervalIntegral_comp_comm (hF'_cont.intervalIntegrable_of_Icc (by norm_num))).symm

private lemma continuousOn_intervalIntegral {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ E] [CompleteSpace V]
    {U : Set E} (hU : IsOpen U) {F : E → ℝ → V} (hF : ContinuousOn (Function.uncurry F) (U ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun z ↦ ∫ t in (0 : ℝ)..1, F z t) U := fun x hx ↦ ContinuousAt.continuousWithinAt <| by
  obtain ⟨r, hr_pos, _, C, hbound⟩ := exists_local_bound_Icc hU hF hx
  have hlim : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), ContinuousAt (fun z ↦ F z t) x :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht ↦
      (hF.comp (continuous_id.prodMk continuous_const).continuousOn fun z hz ↦ ⟨hz, Set.Ioc_subset_Icc_self ht⟩).continuousAt (hU.mem_nhds hx))
  simpa only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] using continuousAt_of_dominated
    (by filter_upwards [hU.mem_nhds hx] with z hz
        exact ((hF.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hz, ht⟩).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (by filter_upwards [Metric.closedBall_mem_nhds x hr_pos] with z hz
        exact (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht ↦ hbound z hz t (Set.Ioc_subset_Icc_self ht)))
    (integrableOn_const (by simp)) hlim

private lemma contDiffOn_intervalIntegral_nat {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) :
    ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {U : Set E}, IsOpen U → ∀ {F : E → ℝ → V},
      ContDiffOn ℝ (n : ℕ) (Function.uncurry F) (U ×ˢ Set.Icc (0 : ℝ) 1) →
      ContDiffOn ℝ (n : ℕ) (fun z ↦ ∫ t in (0 : ℝ)..1, F z t) U := by
  induction n with
  | zero => intro V _ _ _ U hU F hF; simpa [Nat.cast_zero, contDiffOn_zero] using continuousOn_intervalIntegral hU hF.continuousOn
  | succ n ih =>
    intro V _ _ _ U hU F hF
    let F' : E → ℝ → (E →L[ℝ] V) := fun z t ↦
      (fderivWithin ℝ (Function.uncurry F) (U ×ˢ Set.Icc (0 : ℝ) 1) (z, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)
    have hF1 : ContDiffOn ℝ (1 : ℕ) (Function.uncurry F) (U ×ˢ Set.Icc (0 : ℝ) 1) := hF.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
    have hF'_cd : ContDiffOn ℝ (n : ℕ) (Function.uncurry F') (U ×ˢ Set.Icc (0 : ℝ) 1) :=
      ((ContinuousLinearMap.compL ℝ E (E × ℝ) V).flip (ContinuousLinearMap.inl ℝ E ℝ)).contDiff.comp_contDiffOn
        (hF.fderivWithin (hU.uniqueDiffOn.prod (uniqueDiffOn_Icc zero_lt_one)) (by norm_cast))
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin hU.uniqueDiffOn]
    refine ⟨fun x hx ↦ (hasFDerivAt_intervalIntegral_of_contDiffOn hU hF1 hx).differentiableAt.differentiableWithinAt,
      by simp, (ih hU hF'_cd).congr fun x hx ↦ ?_⟩
    rw [fderivWithin_of_isOpen hU hx]; exact (hasFDerivAt_intervalIntegral_of_contDiffOn hU hF1 hx).fderiv

/-- `C^∞` smoothness of `x ↦ ∫ t in (0 : ℝ)..1, F x t` for a `C^∞` family on `U × [0, 1]`. -/
theorem contDiffOn_intervalIntegral {E V : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {U : Set E} (hU : IsOpen U) {F : E → ℝ → V}
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (U ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ ∞ (fun z ↦ ∫ t in (0 : ℝ)..1, F z t) U :=
  contDiffOn_infty.mpr fun n ↦ contDiffOn_intervalIntegral_nat n hU (hF.of_le (WithTop.coe_le_coe.mpr le_top))

end ParametricIntervalIntegral

/-! ### 2. Euclidean Representation of Forms on Open Subsets of `ℝ^d` -/

section OpenEuclideanForms

variable {d : ℕ}

/-- Coordinate representation of a `k`-form on an open subset `U ⊆ ℝ^d`, extended by `0` outside `U`. -/
def openFormToEuclid (U : Opens (EuclideanSpace ℝ (Fin d))) {k : ℕ} (η : DiffForm (𝓡 d) U k)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) [⋀^Fin k]→L[ℝ] ℝ :=
  if hx : x ∈ U then (η ⟨x, hx⟩).compContinuousLinearMap (modelToTangent (𝓡 d) (⟨x, hx⟩ : U)).toContinuousLinearMap else 0

lemma openFormToEuclid_apply {U : Opens (EuclideanSpace ℝ (Fin d))} {k : ℕ} (η : DiffForm (𝓡 d) U k) (x : U)
    (v : Fin k → EuclideanSpace ℝ (Fin d)) : openFormToEuclid U η x.1 v = η x (fun i ↦ modelToTangent (𝓡 d) x (v i)) := by
  simp only [openFormToEuclid, dif_pos x.2]; rfl

private lemma openChart_target_eq (U : Opens (EuclideanSpace ℝ (Fin d))) (hs : Nonempty U) :
    (((OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin d))).subtypeRestr hs).extend (𝓡 d)).target = (U : Set (EuclideanSpace ℝ (Fin d))) := by
  ext z; simp [OpenPartialHomeomorph.subtypeRestr_def]

private lemma openChart_symm_eq (U : Opens (EuclideanSpace ℝ (Fin d))) (hs : Nonempty U) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ U) :
    (((OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin d))).subtypeRestr hs).extend (𝓡 d)).symm y = ⟨y, hy⟩ :=
  Subtype.ext ((OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin d))).subtypeRestr_symm_eqOn hs (by simpa [OpenPartialHomeomorph.subtypeRestr_def] using hy)).symm

private lemma openChart_chartTangentDeriv (U : Opens (EuclideanSpace ℝ (Fin d))) (hs : Nonempty U) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ U) :
    let e := (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin d))).subtypeRestr hs
    chartTangentDeriv (𝓡 d) e y = (modelToTangent (𝓡 d) ((e.extend (𝓡 d)).symm y)).toContinuousLinearMap := by
  intro e
  have hcoord : (𝓡 d).extendCoordChange e (chartAt (EuclideanSpace ℝ (Fin d)) ((e.extend (𝓡 d)).symm y)) =ᶠ[𝓝 y] id := by
    filter_upwards [U.isOpen.mem_nhds hy] with z hz
    exact ((OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin d))).subtypeRestr_symm_eqOn hs (by simpa [OpenPartialHomeomorph.subtypeRestr_def] using hz)).symm
  have hfd : fderivWithin ℝ ((𝓡 d).extendCoordChange e (chartAt (EuclideanSpace ℝ (Fin d)) ((e.extend (𝓡 d)).symm y))) (Set.range (𝓡 d)) y =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ, hcoord.fderiv_eq, fderiv_id]
  ext v; simp only [chartTangentDeriv, hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]

private lemma formInChart_open_eq {U : Opens (EuclideanSpace ℝ (Fin d))} {k : ℕ} (η : DiffForm (𝓡 d) U k) (x₀ : U)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ U) : formInChart (𝓡 d) η (chartAt (EuclideanSpace ℝ (Fin d)) x₀) y = openFormToEuclid U η y := by
  change formInChart (𝓡 d) η ((OpenPartialHomeomorph.refl _).subtypeRestr ⟨x₀⟩) y = _
  have hsymm := openChart_symm_eq U ⟨x₀⟩ hy; have hctd := openChart_chartTangentDeriv U ⟨x₀⟩ hy
  ext v; simp only [formInChart, hctd, ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def, openFormToEuclid, dif_pos hy]
  generalize hw : (((OpenPartialHomeomorph.refl _).subtypeRestr ⟨x₀⟩).extend (𝓡 d)).symm y = w at hsymm; subst hsymm; rfl

lemma contDiffOn_openFormToEuclid (U : Opens (EuclideanSpace ℝ (Fin d))) {k : ℕ} (η : DiffForm (𝓡 d) U k) :
    ContDiffOn ℝ ∞ (openFormToEuclid U η) (U : Set (EuclideanSpace ℝ (Fin d))) := fun y hy ↦ by
  let x₀ : U := ⟨y, hy⟩
  have hcd : ContDiffOn ℝ ∞ (formInChart (𝓡 d) η ((OpenPartialHomeomorph.refl _).subtypeRestr ⟨x₀⟩))
      (((OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin d))).subtypeRestr ⟨x₀⟩).extend (𝓡 d)).target :=
    η.smooth_in_chart (chartAt (EuclideanSpace ℝ (Fin d)) x₀) (chart_mem_atlas _ x₀)
  rw [openChart_target_eq U ⟨x₀⟩] at hcd
  exact (hcd y hy).congr (fun z hz ↦ (formInChart_open_eq η x₀ hz).symm) (formInChart_open_eq η x₀ hy).symm

/-- Construct a `DiffForm (𝓡 d) U k` from a `C^∞` map `φ : ℝ^d → (ℝ^d [⋀^Fin k]→L[ℝ] ℝ)` on `U`. -/
def diffFormOfOpenEuclid (U : Opens (EuclideanSpace ℝ (Fin d))) {k : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin k]→L[ℝ] ℝ)
    (hφ : ContDiffOn ℝ ∞ φ (U : Set (EuclideanSpace ℝ (Fin d)))) : DiffForm (𝓡 d) U k where
  toFun x := (φ x.1).compContinuousLinearMap (modelToTangent (𝓡 d) x).symm.toContinuousLinearMap
  smooth_in_chart e he := by
    by_cases hs : Nonempty U
    · obtain ⟨x₀, rfl⟩ := Opens.chart_eq hs he
      change ContDiffOn ℝ ∞ (formInChart (𝓡 d) _ ((OpenPartialHomeomorph.refl _).subtypeRestr hs))
        (((OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin d))).subtypeRestr hs).extend (𝓡 d)).target
      rw [openChart_target_eq U hs]; refine hφ.congr fun y hy ↦ ?_
      have hsymm := openChart_symm_eq U hs hy; have hctd := openChart_chartTangentDeriv U hs hy
      ext v; simp only [formInChart, hctd, ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]; rw [hsymm]
    · intro y _; exact False.elim (hs ⟨(e.extend (𝓡 d)).symm y⟩)

lemma openFormToEuclid_diffFormOfOpenEuclid {U : Opens (EuclideanSpace ℝ (Fin d))} {k : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin k]→L[ℝ] ℝ)
    (hφ : ContDiffOn ℝ ∞ φ (U : Set (EuclideanSpace ℝ (Fin d)))) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    openFormToEuclid U (diffFormOfOpenEuclid U φ hφ) x = φ x := by
  ext v; simp [openFormToEuclid, dif_pos hx, diffFormOfOpenEuclid, Function.comp_def]

lemma openFormToEuclid_extDeriv (U : Opens (EuclideanSpace ℝ (Fin d))) {k : ℕ} (η : DiffForm (𝓡 d) U k)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    openFormToEuclid U (GeometricBordism.extDeriv η) x = euclidExtDeriv (openFormToEuclid U η) Set.univ x := by
  let x₀ : U := ⟨x, hx⟩
  have hx_tgt : x ∈ ((chartAt (EuclideanSpace ℝ (Fin d)) x₀).extend (𝓡 d)).target := by
    change x ∈ (((OpenPartialHomeomorph.refl _).subtypeRestr ⟨x₀⟩).extend (𝓡 d)).target; rw [openChart_target_eq U ⟨x₀⟩]; exact hx
  rw [← formInChart_open_eq (GeometricBordism.extDeriv η) x₀ hx,
    formInChart_extDeriv η (subset_maximalAtlas (chart_mem_atlas _ x₀)) hx_tgt, ModelWithCorners.Boundaryless.range_eq_univ]
  have hev : formInChart (𝓡 d) η (chartAt (EuclideanSpace ℝ (Fin d)) x₀) =ᶠ[𝓝[Set.univ] x] openFormToEuclid U η := by
    filter_upwards [nhdsWithin_le_nhds (U.isOpen.mem_nhds hx)] with z hz; exact formInChart_open_eq η x₀ hz
  exact hev.extDerivWithin_eq_of_mem trivial

end OpenEuclideanForms

/-! ### 3. Star-Shaped / Convex Poincaré Lemma -/

section PoincareHomotopy

private lemma vecCons_eq_finCons {α : Type*} {k : ℕ} (u : α) (v : Fin k → α) :
    Matrix.vecCons u v = Fin.cons u v := funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j

private lemma isBoundedBilinearMap_curryLeft (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    IsBoundedBilinearMap ℝ (fun p : (E [⋀^Fin (k + 1)]→L[ℝ] ℝ) × E ↦
      ContinuousAlternatingMap.curryLeft p.1 p.2) where
  add_left _ _ _ := by ext v; rfl
  smul_left _ _ _ := by ext v; rfl
  add_right α u₁ u₂ := by
    ext v; change α (Matrix.vecCons (u₁ + u₂) v) = α (Matrix.vecCons u₁ v) + α (Matrix.vecCons u₂ v)
    simpa [vecCons_eq_finCons] using α.map_update_add (Fin.cons u₁ v) 0 u₁ u₂
  smul_right c α u := by
    ext v; change α (Matrix.vecCons (c • u) v) = c * α (Matrix.vecCons u v)
    simpa [vecCons_eq_finCons] using α.map_update_smul (Fin.cons u v) 0 c u
  bound := ⟨1, zero_lt_one, fun α u ↦ by
    rw [one_mul]; exact ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      change ‖α (Matrix.vecCons u v)‖ ≤ _; rw [vecCons_eq_finCons]
      simpa [Fin.prod_univ_succ, mul_assoc] using α.le_opNorm (Fin.cons u v)⟩

variable {d : ℕ}

/-- A subset `U ⊆ ℝ^d` is star-shaped from `x₀` if the segment `[x₀, x]` lies in `U` for all `x ∈ U`. -/
def IsStarShapedFrom (U : Set (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ x ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1, x₀ + t • (x - x₀) ∈ U

lemma isStarShapedFrom_of_convex {U : Set (EuclideanSpace ℝ (Fin d))} (hconv : Convex ℝ U)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ U) : IsStarShapedFrom U x₀ := fun x hx t ht ↦ by
  have hcomb : (1 - t) • x₀ + t • x ∈ U := hconv hx₀ hx (by linarith [ht.2]) ht.1 (by ring)
  convert hcomb using 1; rw [sub_smul, one_smul, smul_sub]; abel

private def poincareIntegrand (U : Opens (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) {k : ℕ} (η : DiffForm (𝓡 d) U (k + 1))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) [⋀^Fin k]→L[ℝ] ℝ :=
  t ^ k • ContinuousAlternatingMap.curryLeft (openFormToEuclid U η (x₀ + t • (x - x₀))) (x - x₀)

private lemma contDiffOn_poincareIntegrand (U : Opens (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (hstar : IsStarShapedFrom (U : Set (EuclideanSpace ℝ (Fin d))) x₀)
    {k : ℕ} (η : DiffForm (𝓡 d) U (k + 1)) :
    ContDiffOn ℝ ∞ (Function.uncurry (poincareIntegrand U x₀ η))
      ((U : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Set.Icc (0 : ℝ) 1) := by
  let S : Set (EuclideanSpace ℝ (Fin d) × ℝ) := (U : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Set.Icc (0 : ℝ) 1
  have hη_cd : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ openFormToEuclid U η (x₀ + p.2 • (p.1 - x₀))) S :=
    (contDiffOn_openFormToEuclid U η).comp
      (contDiff_const.add (contDiff_snd.smul (contDiff_fst.sub contDiff_const))).contDiffOn
      fun p hp ↦ hstar p.1 hp.1 p.2 hp.2
  have hbil : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ContinuousAlternatingMap.curryLeft (openFormToEuclid U η (x₀ + p.2 • (p.1 - x₀))) (p.1 - x₀)) S :=
    (isBoundedBilinearMap_curryLeft (EuclideanSpace ℝ (Fin d)) k).contDiff.comp_contDiffOn
      (hη_cd.prodMk (contDiff_fst.sub (contDiff_const (c := x₀))).contDiffOn)
  exact (((contDiff_snd.pow k).contDiffOn).smul hbil).congr fun _ _ ↦ rfl

/-- Explicit radial Poincaré homotopy operator `H : DiffForm (𝓡 d) U (k + 1) →ₗ[ℝ] DiffForm (𝓡 d) U k`. -/
def poincareHomotopy (U : Opens (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (hstar : IsStarShapedFrom (U : Set (EuclideanSpace ℝ (Fin d))) x₀) (k : ℕ) :
    DiffForm (𝓡 d) U (k + 1) →ₗ[ℝ] DiffForm (𝓡 d) U k where
  toFun η := diffFormOfOpenEuclid U (fun x ↦ ∫ t in (0 : ℝ)..1, poincareIntegrand U x₀ η x t)
    (contDiffOn_intervalIntegral U.isOpen (contDiffOn_poincareIntegrand U x₀ hstar η))
  map_add' η₁ η₂ := by
    ext x v
    have hint : ∀ η : DiffForm (𝓡 d) U (k + 1), IntervalIntegrable (poincareIntegrand U x₀ η x.1) volume 0 1 :=
      fun η ↦ ((contDiffOn_poincareIntegrand U x₀ hstar η).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨x.2, ht⟩).intervalIntegrable_of_Icc (by norm_num)
    have hpt : poincareIntegrand U x₀ (η₁ + η₂) x.1 =
        fun t ↦ poincareIntegrand U x₀ η₁ x.1 t + poincareIntegrand U x₀ η₂ x.1 t := funext fun t ↦ by
      ext w; simp only [poincareIntegrand, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply]
      change t ^ k * (openFormToEuclid U (η₁ + η₂) _ _) = t ^ k * (openFormToEuclid U η₁ _ _) + t ^ k * (openFormToEuclid U η₂ _ _)
      simp only [openFormToEuclid]; split_ifs <;> simp [mul_add]
    change (diffFormOfOpenEuclid _ _ _) x v = (diffFormOfOpenEuclid _ _ _) x v + (diffFormOfOpenEuclid _ _ _) x v
    simp only [diffFormOfOpenEuclid, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    rw [hpt, intervalIntegral.integral_add (hint η₁) (hint η₂)]; rfl
  map_smul' c η := by
    ext x v
    have hpt : poincareIntegrand U x₀ (c • η) x.1 = fun t ↦ c • poincareIntegrand U x₀ η x.1 t := funext fun t ↦ by
      ext w; simp only [poincareIntegrand, ContinuousAlternatingMap.smul_apply]
      change t ^ k * (openFormToEuclid U (c • η) _ _) = c * (t ^ k * (openFormToEuclid U η _ _))
      simp only [openFormToEuclid]; split_ifs <;> simp [smul_eq_mul]; ring
    change (diffFormOfOpenEuclid _ _ _) x v = c * (diffFormOfOpenEuclid _ _ _) x v
    simp only [diffFormOfOpenEuclid, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    rw [hpt, intervalIntegral.integral_smul]; rfl

private lemma openFormToEuclid_poincareHomotopy (U : Opens (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (hstar : IsStarShapedFrom (U : Set (EuclideanSpace ℝ (Fin d))) x₀)
    (k : ℕ) (η : DiffForm (𝓡 d) U (k + 1)) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ U) :
    openFormToEuclid U (poincareHomotopy U x₀ hstar k η) z = ∫ t in (0 : ℝ)..1, poincareIntegrand U x₀ η z t := by
  simp only [poincareHomotopy, LinearMap.coe_mk, AddHom.coe_mk]
  exact openFormToEuclid_diffFormOfOpenEuclid _ _ hz

private lemma alternating_cons_removeNth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (φ : E [⋀^Fin (k + 1)]→L[ℝ] ℝ) (w : Fin (k + 1) → E) (i : Fin (k + 1)) :
    φ (Fin.cons (w i) (i.removeNth w)) = (-1 : ℝ) ^ (i : ℕ) * φ w := by
  have hperm : Fin.cons (w i) (i.removeNth w) = w ∘ (Fin.cycleRange i).symm := by
    funext j; refine Fin.cases (by simp) (fun l ↦ ?_) j
    simp only [Fin.cons_succ, Fin.removeNth, Function.comp_apply]
    have hcyc : (Fin.cycleRange i).symm l.succ = i.succAbove l := by
      refine (Fin.cycleRange i).symm_apply_eq.mpr ?_
      by_cases h : l.castSucc < i
      · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.cycleRange_of_lt h]; ext; simp
      · have hge : i ≤ l.castSucc := not_lt.mp h
        rw [Fin.succAbove_of_le_castSucc _ _ hge, Fin.cycleRange_of_gt (lt_of_le_of_lt hge (Fin.castSucc_lt_succ (i := l)))]
    rw [hcyc]
  change φ.toAlternatingMap (Fin.cons (w i) (i.removeNth w)) = _
  rw [hperm, φ.toAlternatingMap.map_perm]
  have hsign : (Equiv.Perm.sign (Fin.cycleRange i).symm : ℤ) = (-1 : ℤ) ^ (i : ℕ) := by
    change (Equiv.Perm.sign (Fin.cycleRange i)⁻¹ : ℤ) = _; rw [Equiv.Perm.sign_inv, Fin.sign_cycleRange]; simp
  rw [Units.smul_def, zsmul_eq_mul, hsign]; push_cast; rfl

private lemma removeNth_cons_succ {E : Type*} {k : ℕ} (u : E) (w : Fin (k + 1) → E) (i : Fin (k + 1)) :
    Fin.removeNth (α := fun _ ↦ E) i.succ (Fin.cons u w) = Fin.cons (α := fun _ ↦ E) u (i.removeNth w) := by
  funext j; refine Fin.cases (by simp [Fin.removeNth]) (fun l ↦ by simp [Fin.removeNth, Fin.succ_succAbove_succ]) j

private lemma poincareIntegrand_partial (U : Opens (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (hstar : IsStarShapedFrom (U : Set (EuclideanSpace ℝ (Fin d))) x₀)
    {k : ℕ} (η : DiffForm (𝓡 d) U (k + 1)) (x : U) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (u : EuclideanSpace ℝ (Fin d)) (v : Fin k → EuclideanSpace ℝ (Fin d)) :
    ((fderivWithin ℝ (Function.uncurry (poincareIntegrand U x₀ η))
        ((U : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Set.Icc (0 : ℝ) 1) (x.1, t)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)) u v =
      t ^ k * openFormToEuclid U η (x₀ + t • (x.1 - x₀)) (Fin.cons u v) +
        t ^ (k + 1) * (fderiv ℝ (openFormToEuclid U η) (x₀ + t • (x.1 - x₀)) u) (Fin.cons (x.1 - x₀) v) := by
  let φ := openFormToEuclid U η
  have hF1 : ContDiffOn ℝ (1 : ℕ) (Function.uncurry (poincareIntegrand U x₀ η))
      ((U : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Set.Icc (0 : ℝ) 1) :=
    (contDiffOn_poincareIntegrand U x₀ hstar η).of_le (by simp)
  have hφ_diff : HasFDerivAt φ (fderiv ℝ φ (x₀ + t • (x.1 - x₀))) (x₀ + t • (x.1 - x₀)) :=
    (((contDiffOn_openFormToEuclid U η).contDiffAt
      (U.isOpen.mem_nhds (hstar x.1 x.2 t ht))).differentiableAt (by simp)).hasFDerivAt
  have hγ_d : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ x₀ + t • (y - x₀))
      (t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x.1 := by
    simpa using (((hasFDerivAt_id x.1).sub_const x₀).const_smul t).const_add x₀
  have hFt_diff := (((isBoundedBilinearMap_curryLeft (EuclideanSpace ℝ (Fin d)) k).hasFDerivAt
    (φ (x₀ + t • (x.1 - x₀)), x.1 - x₀)).comp x.1
    ((hφ_diff.comp x.1 hγ_d).prodMk ((hasFDerivAt_id x.1).sub_const x₀))).const_smul (t ^ k)
  rw [← hFt_diff.unique (hasFDerivAt_partial_of_contDiffOn U.isOpen hF1 x.2 ht)]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, IsBoundedBilinearMap.deriv_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply, map_smul, smul_eq_mul, pow_succ]
  change t ^ k * (φ (x₀ + t • (x.1 - x₀)) (Matrix.vecCons u v) +
    t * (fderiv ℝ φ (x₀ + t • (x.1 - x₀)) u) (Matrix.vecCons (x.1 - x₀) v)) = _
  rw [vecCons_eq_finCons, vecCons_eq_finCons]; ring

/-- **Cartan Homotopy Formula:** `d(H η) + H(d η) = η` on every star-shaped open subset `U ⊆ ℝ^d`. -/
theorem poincareHomotopy_cartan (U : Opens (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (hstar : IsStarShapedFrom (U : Set (EuclideanSpace ℝ (Fin d))) x₀)
    (k : ℕ) (η : DiffForm (𝓡 d) U (k + 1)) :
    GeometricBordism.extDeriv (poincareHomotopy U x₀ hstar k η) +
      poincareHomotopy U x₀ hstar (k + 1) (GeometricBordism.extDeriv η) = η := by
  ext x w_tan
  let w : Fin (k + 1) → EuclideanSpace ℝ (Fin d) := fun i ↦ (modelToTangent (𝓡 d) x).symm (w_tan i)
  suffices hgoal : openFormToEuclid U (GeometricBordism.extDeriv (poincareHomotopy U x₀ hstar k η)) x.1 w +
      openFormToEuclid U (poincareHomotopy U x₀ hstar (k + 1) (GeometricBordism.extDeriv η)) x.1 w =
      openFormToEuclid U η x.1 w by
    have hw_eq : (fun i ↦ modelToTangent (𝓡 d) x (w i)) = w_tan :=
      funext fun i ↦ (modelToTangent (𝓡 d) x).apply_symm_apply (w_tan i)
    simpa only [openFormToEuclid_apply, hw_eq, DiffForm.add_apply, ContinuousAlternatingMap.add_apply] using hgoal
  let S : Set (EuclideanSpace ℝ (Fin d) × ℝ) := (U : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Set.Icc (0 : ℝ) 1
  let φ := openFormToEuclid U η
  have hφ_cd : ContDiffOn ℝ ∞ φ (U : Set (EuclideanSpace ℝ (Fin d))) := contDiffOn_openFormToEuclid U η
  let F := poincareIntegrand U x₀ η
  have hF1 : ContDiffOn ℝ (1 : ℕ) (Function.uncurry F) S := (contDiffOn_poincareIntegrand U x₀ hstar η).of_le (by simp)
  have hfeq : fderiv ℝ (openFormToEuclid U (poincareHomotopy U x₀ hstar k η)) x.1 =
      fderiv ℝ (fun z ↦ ∫ t in (0 : ℝ)..1, F z t) x.1 :=
    Filter.EventuallyEq.fderiv_eq (by filter_upwards [U.isOpen.mem_nhds x.2] with z hz
                                      exact openFormToEuclid_poincareHomotopy U x₀ hstar k η hz)
  have hTerm1 : openFormToEuclid U (GeometricBordism.extDeriv (poincareHomotopy U x₀ hstar k η)) x.1 w =
      ∫ t in (0 : ℝ)..1, (((k + 1 : ℕ) : ℝ) * t ^ k * φ (x₀ + t • (x.1 - x₀)) w +
          ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) * (t ^ (k + 1) * (fderiv ℝ φ (x₀ + t • (x.1 - x₀)) (w i)) (Fin.cons (x.1 - x₀) (i.removeNth w)))) := by
    rw [openFormToEuclid_extDeriv U _ x.2]; unfold euclidExtDeriv extDerivWithin
    rw [fderivWithin_univ, hfeq, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    have hstep : ∀ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • (fderiv ℝ (fun z ↦ ∫ t in (0 : ℝ)..1, F z t) x.1 (w i) (i.removeNth w)) =
        ∫ t in (0 : ℝ)..1, (-1 : ℝ) ^ (i : ℕ) * (((fderivWithin ℝ (Function.uncurry F) S (x.1, t)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)) (w i) (i.removeNth w)) := fun i ↦ by
      have hev := (fderiv_intervalIntegral_eval U.isOpen hF1 x.2 (w i) (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ℝ (i.removeNth w))).1
      rw [ContinuousAlternatingMap.apply_apply] at hev; rw [hev, zsmul_eq_mul, ← intervalIntegral.integral_const_mul]; push_cast; rfl
    simp_rw [hstep]
    have hint_i : ∀ i : Fin (k + 1), IntervalIntegrable (fun t ↦ (-1 : ℝ) ^ (i : ℕ) *
        (((fderivWithin ℝ (Function.uncurry F) S (x.1, t)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)) (w i) (i.removeNth w))) volume 0 1 :=
      fun i ↦ ((fderiv_intervalIntegral_eval U.isOpen hF1 x.2 (w i) (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ℝ (i.removeNth w))).2).const_mul _
    rw [← intervalIntegral.integral_finsetSum fun i _ ↦ hint_i i]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hsum_eq : (∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) * (((fderivWithin ℝ (Function.uncurry F) S (x.1, t)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)) (w i) (i.removeNth w))) =
        ∑ i : Fin (k + 1), (t ^ k * φ (x₀ + t • (x.1 - x₀)) w + (-1 : ℝ) ^ (i : ℕ) * (t ^ (k + 1) * (fderiv ℝ φ (x₀ + t • (x.1 - x₀)) (w i)) (Fin.cons (x.1 - x₀) (i.removeNth w)))) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [poincareIntegrand_partial U x₀ hstar η x ht' (w i) (i.removeNth w), mul_add, alternating_cons_removeNth]
        have hsq : (-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ) = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
        dsimp only [φ]
        rw [show (-1 : ℝ) ^ (i : ℕ) * (t ^ k * ((-1 : ℝ) ^ (i : ℕ) * openFormToEuclid U η (x₀ + t • (x.1 - x₀)) w)) =
          ((-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ)) * (t ^ k * openFormToEuclid U η (x₀ + t • (x.1 - x₀)) w) by ring, hsq, one_mul]
    rw [hsum_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  have hTerm2 : openFormToEuclid U (poincareHomotopy U x₀ hstar (k + 1) (GeometricBordism.extDeriv η)) x.1 w =
      ∫ t in (0 : ℝ)..1, (t ^ (k + 1) * (fderiv ℝ φ (x₀ + t • (x.1 - x₀)) (x.1 - x₀)) w -
          ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) * (t ^ (k + 1) * (fderiv ℝ φ (x₀ + t • (x.1 - x₀)) (w i)) (Fin.cons (x.1 - x₀) (i.removeNth w)))) := by
    rw [openFormToEuclid_poincareHomotopy U x₀ hstar (k + 1) _ x.2]
    have hG_int : IntervalIntegrable (poincareIntegrand U x₀ (GeometricBordism.extDeriv η) x.1) volume 0 1 :=
      ((contDiffOn_poincareIntegrand U x₀ hstar (GeometricBordism.extDeriv η)).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨x.2, ht⟩).intervalIntegrable_of_Icc (by norm_num)
    change (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ℝ w) (∫ t in (0 : ℝ)..1, _) = _
    rw [← (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ℝ w).intervalIntegral_comp_comm hG_int]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    change t ^ (k + 1) * (openFormToEuclid U (GeometricBordism.extDeriv η) (x₀ + t • (x.1 - x₀))) (Matrix.vecCons (x.1 - x₀) w) = _
    rw [vecCons_eq_finCons, openFormToEuclid_extDeriv U η (hstar x.1 x.2 t ht')]; unfold euclidExtDeriv extDerivWithin
    rw [fderivWithin_univ, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_zsmul, Fin.cons_zero,
      show Fin.removeNth (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) (0 : Fin (k + 2)) (Fin.cons (x.1 - x₀) w) = w by funext j; simp [Fin.removeNth],
      mul_add, Finset.mul_sum, sub_eq_add_neg (t ^ (k + 1) * _), ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.cons_succ, removeNth_cons_succ, zsmul_eq_mul]; simp only [Fin.val_succ, pow_succ]; dsimp only [φ]; push_cast; ring
  have hγc : ContinuousOn (fun t : ℝ ↦ x₀ + t • (x.1 - x₀)) (Set.Icc (0 : ℝ) 1) := (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  have hmaps : MapsTo (fun t : ℝ ↦ x₀ + t • (x.1 - x₀)) (Set.Icc (0 : ℝ) 1) (U : Set (EuclideanSpace ℝ (Fin d))) := fun t ht ↦ hstar x.1 x.2 t ht
  have hfd_cont : ContinuousOn (fderiv ℝ φ) (U : Set (EuclideanSpace ℝ (Fin d))) := (hφ_cd.fderiv_of_isOpen U.isOpen (m := (0 : ℕ)) (by simp)).continuousOn
  have hcA : ContinuousOn (fun t : ℝ ↦ ((k + 1 : ℕ) : ℝ) * t ^ k * φ (x₀ + t • (x.1 - x₀)) w) (Set.Icc (0 : ℝ) 1) :=
    ((continuous_const.mul (continuous_pow k)).continuousOn).mul (((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ℝ w).continuous.comp_continuousOn hφ_cd.continuousOn).comp hγc hmaps)
  have hcB : ContinuousOn (fun t : ℝ ↦ t ^ (k + 1) * (fderiv ℝ φ (x₀ + t • (x.1 - x₀)) (x.1 - x₀)) w) (Set.Icc (0 : ℝ) 1) :=
    ((continuous_pow (k + 1)).continuousOn).mul ((((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ℝ w).comp (ContinuousLinearMap.apply ℝ _ (x.1 - x₀))).continuous.comp_continuousOn hfd_cont).comp hγc hmaps)
  have hcC : ContinuousOn (fun t : ℝ ↦ ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) * (t ^ (k + 1) * (fderiv ℝ φ (x₀ + t • (x.1 - x₀)) (w i)) (Fin.cons (x.1 - x₀) (i.removeNth w)))) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.mul <| ((continuous_pow (k + 1)).continuousOn).mul <|
      ((((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ℝ (Fin.cons (x.1 - x₀) (i.removeNth w))).comp (ContinuousLinearMap.apply ℝ _ (w i))).continuous.comp_continuousOn hfd_cont).comp hγc hmaps)
  have hInt1 : IntervalIntegrable (fun t : ℝ ↦ ((k + 1 : ℕ) : ℝ) * t ^ k * φ (x₀ + t • (x.1 - x₀)) w + ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) * (t ^ (k + 1) * (fderiv ℝ φ (x₀ + t • (x.1 - x₀)) (w i)) (Fin.cons (x.1 - x₀) (i.removeNth w)))) volume 0 1 := (hcA.add hcC).intervalIntegrable_of_Icc (by norm_num)
  have hInt2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (k + 1) * (fderiv ℝ φ (x₀ + t • (x.1 - x₀)) (x.1 - x₀)) w - ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) * (t ^ (k + 1) * (fderiv ℝ φ (x₀ + t • (x.1 - x₀)) (w i)) (Fin.cons (x.1 - x₀) (i.removeNth w)))) volume 0 1 := (hcB.sub hcC).intervalIntegrable_of_Icc (by norm_num)
  rw [hTerm1, hTerm2, ← intervalIntegral.integral_add hInt1 hInt2,
    show (∫ t in (0 : ℝ)..1, _ + _) = ∫ t in (0 : ℝ)..1, (((k + 1 : ℕ) : ℝ) * t ^ k * φ (x₀ + t • (x.1 - x₀)) w + t ^ (k + 1) * (fderiv ℝ φ (x₀ + t • (x.1 - x₀)) (x.1 - x₀)) w) from intervalIntegral.integral_congr fun _ _ ↦ by ring]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ (k + 1) * φ (x₀ + s • (x.1 - x₀)) w)
        (((k + 1 : ℕ) : ℝ) * t ^ k * φ (x₀ + t • (x.1 - x₀)) w + t ^ (k + 1) * (fderiv ℝ φ (x₀ + t • (x.1 - x₀)) (x.1 - x₀)) w) t := fun t ht ↦ by
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hφ_w : HasFDerivAt (fun y ↦ φ y w) ((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ℝ w).comp (fderiv ℝ φ (x₀ + t • (x.1 - x₀)))) (x₀ + t • (x.1 - x₀)) :=
      (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ℝ w).hasFDerivAt.comp _ (((hφ_cd.contDiffAt (U.isOpen.mem_nhds (hstar x.1 x.2 t ht'))).differentiableAt (by simp)).hasFDerivAt)
    have hγ_d : HasDerivAt (fun s : ℝ ↦ x₀ + s • (x.1 - x₀)) (x.1 - x₀) t := by simpa using ((hasDerivAt_id t).smul_const (x.1 - x₀)).const_add x₀
    have hprod := (hasDerivAt_pow (k + 1) t).fun_mul (hφ_w.comp_hasDerivAt t hγ_d)
    simpa [Nat.cast_add, Nat.cast_one, mul_comm, mul_left_comm, mul_assoc] using hprod
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((hcA.add hcB).intervalIntegrable_of_Icc (by norm_num))]
  simp [φ, one_pow, zero_pow (Nat.succ_ne_zero k)]

/-- **Poincaré Lemma (`k ≥ 1`):** `H^{k+1}_{dR}(U) = 0` for every star-shaped open `U ⊆ ℝ^d`. -/
theorem deRhamCohomology_succ_starShaped_subsingleton (U : Opens (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (hstar : IsStarShapedFrom (U : Set (EuclideanSpace ℝ (Fin d))) x₀) (k : ℕ) :
    Subsingleton (DeRhamCohomology (𝓡 d) U (k + 1)) := by
  have hzero : ∀ z : closedForms (𝓡 d) U (k + 1), (Submodule.Quotient.mk z : DeRhamCohomology (𝓡 d) U (k + 1)) = 0 := fun z ↦ by
    rw [Submodule.Quotient.mk_eq_zero, exactForms, Submodule.mem_map]
    refine ⟨poincareHomotopy U x₀ hstar k z.1, trivial, Subtype.ext ?_⟩
    have hcart := poincareHomotopy_cartan U x₀ hstar k z.1; have hz : GeometricBordism.extDeriv z.1 = 0 := z.2
    rw [hz, map_zero, add_zero] at hcart; exact hcart
  exact ⟨fun a b ↦ Quotient.inductionOn₂' a b fun α β ↦ (hzero α).trans (hzero β).symm⟩

/-- **Poincaré Lemma for convex open sets (`k ≥ 1`).** -/
theorem deRhamCohomology_succ_convex_subsingleton (U : Opens (EuclideanSpace ℝ (Fin d)))
    (hconv : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    Subsingleton (DeRhamCohomology (𝓡 d) U (k + 1)) := by
  by_cases hne : (U : Set (EuclideanSpace ℝ (Fin d))).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    exact deRhamCohomology_succ_starShaped_subsingleton U x₀ (isStarShapedFrom_of_convex hconv hx₀) k
  · exact ⟨fun a b ↦ Quotient.inductionOn₂' a b fun _ _ ↦ congrArg Submodule.Quotient.mk (Subtype.ext (DiffForm.ext fun x ↦ False.elim (hne ⟨x.1, x.2⟩)))⟩

/-- **Poincaré Lemma in degree `0`:** evaluation at `x₀` gives `H^0_{dR}(U) ≃ₗ[ℝ] ℝ`. -/
def deRhamCohomology_zero_starShaped (U : Opens (EuclideanSpace ℝ (Fin d))) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ U)
    (hstar : IsStarShapedFrom (U : Set (EuclideanSpace ℝ (Fin d))) x₀) : DeRhamCohomology (𝓡 d) U 0 ≃ₗ[ℝ] ℝ :=
  LinearEquiv.ofBijective (Submodule.liftQ (exactForms (𝓡 d) U 0)
      { toFun := fun η ↦ η.1 ⟨x₀, hx₀⟩ Fin.elim0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      (by intro z hz; rw [exactForms, Submodule.mem_bot] at hz; subst hz; simp))
    ⟨fun a b hab ↦ Quotient.inductionOn₂' a b (fun α β h ↦ by
      refine congrArg Submodule.Quotient.mk (Subtype.ext (DiffForm.ext fun x ↦ ?_))
      ext v; have hv : v = Fin.elim0 := funext fun i ↦ Fin.elim0 i; subst hv
      let f : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ openFormToEuclid U (α.1 - β.1) z Fin.elim0
      have hf_cd : ContDiffOn ℝ ∞ f (U : Set (EuclideanSpace ℝ (Fin d))) :=
        (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ℝ Fin.elim0).contDiff.comp_contDiffOn (contDiffOn_openFormToEuclid U (α.1 - β.1))
      have hfd0 : ∀ z ∈ U, fderiv ℝ f z = 0 := fun z hz ↦ by
        have hd0 : GeometricBordism.extDeriv (α.1 - β.1) = 0 := by
          have ha : GeometricBordism.extDeriv α.1 = 0 := α.2; have hb : GeometricBordism.extDeriv β.1 = 0 := β.2
          rw [sub_eq_add_neg, extDeriv_add, show GeometricBordism.extDeriv (-β.1) = -GeometricBordism.extDeriv β.1 by simpa using extDeriv_smul (-1 : ℝ) β.1, ha, hb]; simp
        have h1 := openFormToEuclid_extDeriv U (α.1 - β.1) hz; rw [hd0] at h1; ext u
        have hev := congrArg (· (fun _ : Fin 1 ↦ u)) h1.symm; unfold euclidExtDeriv extDerivWithin at hev
        rw [fderivWithin_univ, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_zsmul,
          show (0 : Fin 1).removeNth (fun _ : Fin 1 ↦ u) = Fin.elim0 from funext fun i ↦ Fin.elim0 i] at hev
        have hcomp := ((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ℝ Fin.elim0).hasFDerivAt.comp z
          (((contDiffOn_openFormToEuclid U (α.1 - β.1)).contDiffAt (U.isOpen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt).fderiv
        change fderiv ℝ ((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ℝ Fin.elim0) ∘ openFormToEuclid U (α.1 - β.1)) z u = 0
        rw [hcomp]; simpa [openFormToEuclid, dif_pos hz] using hev
      have hconst : f x.1 = f x₀ := by
        let g : ℝ → ℝ := fun t ↦ f (x₀ + t • (x.1 - x₀))
        have hg_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g 0 t := fun t ht ↦ by
          have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
          have hγt : x₀ + t • (x.1 - x₀) ∈ U := hstar x.1 x.2 t ht'
          have hfd_at : HasFDerivAt f (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (x₀ + t • (x.1 - x₀)) := by
            rw [← hfd0 _ hγt]; exact ((hf_cd.contDiffAt (U.isOpen.mem_nhds hγt)).differentiableAt (by simp)).hasFDerivAt
          have hγ_d : HasDerivAt (fun s : ℝ ↦ x₀ + s • (x.1 - x₀)) (x.1 - x₀) t := by simpa using ((hasDerivAt_id t).smul_const (x.1 - x₀)).const_add x₀
          have hcomp := hfd_at.comp_hasDerivAt t hγ_d; rw [zero_apply] at hcomp; exact hcomp
        have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv intervalIntegrable_const
        simp only [intervalIntegral.integral_zero] at h0
        have hg1 : g 1 = f x.1 := by simp [g]
        have hg0 : g 0 = f x₀ := by simp [g]
        linarith
      have hfx0 : f x₀ = 0 := by
        have hsub0 : f x₀ = (α.1 - β.1) ⟨x₀, hx₀⟩ Fin.elim0 := by
          simp only [f, openFormToEuclid, dif_pos hx₀, ContinuousAlternatingMap.compContinuousLinearMap_apply]
          exact congrArg ((α.1 - β.1) ⟨x₀, hx₀⟩) (funext fun i ↦ Fin.elim0 i)
        rw [hsub0]; exact sub_eq_zero.mpr h
      have hsub : (α.1 - β.1) x Fin.elim0 = 0 := by
        have hx_eq : f x.1 = (α.1 - β.1) x Fin.elim0 := by
          simp only [f, openFormToEuclid, dif_pos x.2, ContinuousAlternatingMap.compContinuousLinearMap_apply]
          exact congrArg ((α.1 - β.1) x) (funext fun i ↦ Fin.elim0 i)
        exact hx_eq.symm.trans (hconst.trans hfx0)
      exact sub_eq_zero.mp hsub) hab,
     fun c ↦ by
      let η : DiffForm (𝓡 d) U 0 := DiffForm.ofSmoothFun ⟨fun _ ↦ c, contMDiff_const⟩
      have hη : GeometricBordism.extDeriv η = 0 := by
        ext x v; have h1 := openFormToEuclid_extDeriv U η x.2
        have hconst : openFormToEuclid U η =ᶠ[𝓝 x.1] fun _ ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin d)) (Fin 0) c := by
          filter_upwards [U.isOpen.mem_nhds x.2] with z hz; ext w; have hzU : z ∈ U := hz; simp only [openFormToEuclid, dif_pos hzU, η, DiffForm.ofSmoothFun]; rfl
        have hfd0 : fderiv ℝ (openFormToEuclid U η) x.1 = 0 := ((hasFDerivAt_const _ x.1).congr_of_eventuallyEq hconst).fderiv
        have hval := congrArg (· (fun i ↦ (modelToTangent (𝓡 d) x).symm (v i))) h1
        have hw : (fun i ↦ modelToTangent (𝓡 d) x ((modelToTangent (𝓡 d) x).symm (v i))) = v := funext fun i ↦ (modelToTangent (𝓡 d) x).apply_symm_apply (v i)
        rw [openFormToEuclid_apply, hw] at hval; rw [hval]; unfold euclidExtDeriv extDerivWithin; rw [fderivWithin_univ, hfd0]; simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
      exact ⟨deRhamMk (𝓡 d) U η hη, rfl⟩⟩

@[simp] lemma deRhamCohomology_zero_starShaped_apply (U : Opens (EuclideanSpace ℝ (Fin d)))
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ U)
    (hstar : IsStarShapedFrom (U : Set (EuclideanSpace ℝ (Fin d))) x₀)
    (η : DiffForm (𝓡 d) U 0) (hη : GeometricBordism.extDeriv η = 0) :
    deRhamCohomology_zero_starShaped U hx₀ hstar (deRhamMk (𝓡 d) U η hη) = η ⟨x₀, hx₀⟩ Fin.elim0 := rfl

/-- On an empty open subset `U ⊆ ℝ^d`, all de Rham cohomology groups vanish. -/
theorem deRhamCohomology_empty_subsingleton (U : Opens (EuclideanSpace ℝ (Fin d)))
    (hU : IsEmpty U) (k : ℕ) : Subsingleton (DeRhamCohomology (𝓡 d) U k) :=
  ⟨fun a b ↦ Quotient.inductionOn₂' a b fun _ _ ↦
    congrArg Submodule.Quotient.mk (Subtype.ext (DiffForm.ext fun x ↦ hU.elim x))⟩

end PoincareHomotopy

/-! ### 4. Concrete Non-Vacuous Sanity Check on `ℝ²` -/

section SanityCheck

/-- Concrete sanity check: on `ℝ²`, `H^0_{dR}(ℝ²) ≃ₗ[ℝ] ℝ` is nontrivial and `H^1_{dR}(ℝ²) = 0`. -/
theorem poincare_r2_sanity :
    Nontrivial (DeRhamCohomology (𝓡 2) (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) 0) ∧
    Subsingleton (DeRhamCohomology (𝓡 2) (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) 1) := by
  have hstar : IsStarShapedFrom ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) 0 :=
    isStarShapedFrom_of_convex convex_univ trivial
  exact ⟨(deRhamCohomology_zero_starShaped ⊤ trivial hstar).symm.injective.nontrivial,
    deRhamCohomology_succ_starShaped_subsingleton ⊤ 0 hstar 0⟩

end SanityCheck

end SymmetryPhysics.Topology.GeometricBordism
