/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Geometry.Manifold.PartitionOfUnity
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.HalfSpaceStokes

/-!
# Oriented Atlases and Integration of Top-Degree Differential Forms

This file defines oriented atlases and the canonical integral `integralForm` of top-degree smooth
differential forms on compact Hausdorff oriented smooth manifolds (with or without boundary):

- `OrientedAtlas`: covering atlas with chart orientation signs `±1` satisfying
  `0 < sign i * sign j * det(Dτ_{ij})` on every overlap, with convenience constructor
  `OrientedAtlas.ofPositive` for all-positive atlases.
- `formSupport`, `formTsupport`: dependent-type-safe support and topological support of a `DiffForm`.
- `chartIntegral`, `chartIntegral_eq_of_tsupport_subset`: signed integral in a single chart and
  change-of-variables invariance via `MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`.
- `integralForm`: top-form integral via `SmoothPartitionOfUnity`, proved independent of the
  partition of unity (`integralForm_eq_withPOU`), linear (`integralForm_add`, `integralForm_smul`,
  `integralForm_zero`, `integralForm_finset_sum`), and localized on charts
  (`integralForm_of_tsupport_subset_chart`).
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold MeasureTheory
open scoped Classical ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Oriented Atlases and Form Support -/

/-- An oriented covering atlas on a smooth manifold `M` modelled on `I`: each chart carries a
sign `±1` such that `sign i * sign j * det(Dτ_{ij}) > 0` on every overlap. -/
structure OrientedAtlas {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] where
  ι : Type
  chart : ι → OpenPartialHomeomorph M H
  mem_atlas : ∀ i, chart i ∈ atlas H M
  covers : ∀ x : M, ∃ i, x ∈ (chart i).source
  sign : ι → ℤˣ
  oriented : ∀ i j y, y ∈ (I.extendCoordChange (chart i) (chart j)).source →
    0 < ((sign i : ℤ) : ℝ) * ((sign j : ℤ) : ℝ) *
      (fderivWithin ℝ (I.extendCoordChange (chart i) (chart j)) (Set.range I) y).det

/-- Convenience constructor for an all-positive oriented atlas (`sign = 1` on every chart). -/
def OrientedAtlas.ofPositive {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {ι : Type} (chart : ι → OpenPartialHomeomorph M H)
    (mem_atlas : ∀ i, chart i ∈ atlas H M) (covers : ∀ x : M, ∃ i, x ∈ (chart i).source)
    (hpos : ∀ i j y, y ∈ (I.extendCoordChange (chart i) (chart j)).source →
      0 < (fderivWithin ℝ (I.extendCoordChange (chart i) (chart j)) (Set.range I) y).det) :
    OrientedAtlas I M where
  ι := ι
  chart := chart
  mem_atlas := mem_atlas
  covers := covers
  sign := fun _ ↦ 1
  oriented := fun i j y hy ↦ by simpa using hpos i j y hy

section FormSupport

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Pointwise support `{x : M | η x ≠ 0}` of a differential form. -/
def formSupport {k : ℕ} (η : DiffForm I M k) : Set M := {x : M | η x ≠ 0}

/-- Topological support `closure {x : M | η x ≠ 0}` of a differential form. -/
def formTsupport {k : ℕ} (η : DiffForm I M k) : Set M := closure (formSupport I η)

lemma isClosed_formTsupport {k : ℕ} (η : DiffForm I M k) : IsClosed (formTsupport I η) :=
  isClosed_closure

lemma eq_zero_of_notMem_formTsupport {k : ℕ} {η : DiffForm I M k} {x : M}
    (hx : x ∉ formTsupport I η) : η x = 0 := by
  by_contra h; exact hx (subset_closure h)

lemma formTsupport_smulFun_subset_tsupport {k : ℕ} (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (η : DiffForm I M k) :
    formTsupport I (DiffForm.smulFun f η) ⊆ tsupport f :=
  closure_mono fun x hx h0 ↦ hx (by ext v; simp [DiffForm.smulFun, h0])

lemma formTsupport_smulFun_subset_right {k : ℕ} (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (η : DiffForm I M k) :
    formTsupport I (DiffForm.smulFun f η) ⊆ formTsupport I η :=
  closure_mono fun x hx h0 ↦ hx (by ext v; simp [DiffForm.smulFun, h0])

end FormSupport

/-! ### 2. Chart Integrals and Change of Variables -/

section ChartIntegration

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [TopologicalSpace H] {n : ℕ}
  (I : ModelWithCorners ℝ E H) (b : Module.Basis (Fin n) ℝ E)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Signed integral of a top-degree form `η` in a single chart `e` with orientation sign `ε`. -/
def chartIntegral (e : OpenPartialHomeomorph M H) (ε : ℤˣ) (η : DiffForm I M n) : ℝ :=
  ((ε : ℤ) : ℝ) * ∫ y in (e.extend I).target, (formInChart I η e y) b

omit [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure] [ChartedSpace H M] [IsManifold I ∞ M] in
lemma measurableSet_extend_target (hI : IsClosed (Set.range I))
    (e : OpenPartialHomeomorph M H) : MeasurableSet (e.extend I).target := by
  rw [OpenPartialHomeomorph.extend_target]
  exact (e.open_target.preimage I.continuous_symm).measurableSet.inter hI.measurableSet

/-- Change-of-variables invariance: if `formTsupport I η` lies in the overlap of two oriented
charts, their signed chart integrals agree. -/
theorem chartIntegral_eq_of_tsupport_subset (hI : IsClosed (Set.range I))
    (O : OrientedAtlas I M) (i j : O.ι) (η : DiffForm I M n)
    (hsupp : formTsupport I η ⊆ (O.chart i).source ∩ (O.chart j).source) :
    chartIntegral I b (O.chart i) (O.sign i) η = chartIntegral I b (O.chart j) (O.sign j) η := by
  let e₁ := O.chart i; let e₂ := O.chart j
  have he₁ := subset_maximalAtlas (I := I) (n := ∞) (O.mem_atlas i)
  have he₂ := subset_maximalAtlas (I := I) (n := ∞) (O.mem_atlas j)
  let τ := I.extendCoordChange e₁ e₂
  have hs_meas : MeasurableSet τ.source := by
    have hopen : IsOpen (e₁.target ∩ e₁.symm ⁻¹' e₂.source) :=
      e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target e₂.open_source
    have hsrc : τ.source = Set.range I ∩ I.symm ⁻¹' (e₁.target ∩ e₁.symm ⁻¹' e₂.source) := by
      ext y
      simp only [τ, ModelWithCorners.extendCoordChange, PartialEquiv.trans_source,
        PartialEquiv.symm_source, OpenPartialHomeomorph.extend_target,
        OpenPartialHomeomorph.extend_source, mem_inter_iff, mem_preimage]
      change (I.symm y ∈ e₁.target ∧ y ∈ Set.range I) ∧ e₁.symm (I.symm y) ∈ e₂.source ↔ _
      tauto
    rw [hsrc]
    exact hI.measurableSet.inter (hopen.preimage I.continuous_symm).measurableSet
  have hvan1 : ∀ y ∈ (e₁.extend I).target, y ∉ τ.source → (formInChart I η e₁ y) b = 0 := fun y hy hnot ↦ by
    have hnot_supp : (e₁.extend I).symm y ∉ formTsupport I η := fun hmem ↦
      hnot ⟨hy, by rw [e₂.extend_source]; exact (hsupp hmem).2⟩
    change ((η ((e₁.extend I).symm y)).compContinuousLinearMap (chartTangentDeriv I e₁ y)) b = 0
    rw [eq_zero_of_notMem_formTsupport I hnot_supp]; rfl
  have hvan2 : ∀ z ∈ (e₂.extend I).target, z ∉ τ '' τ.source → (formInChart I η e₂ z) b = 0 := fun z hz hnot ↦ by
    have hnot_supp : (e₂.extend I).symm z ∉ formTsupport I η := fun hmem ↦ by
      have hx := hsupp hmem
      apply hnot
      refine ⟨e₁.extend I ((e₂.extend I).symm z),
        ⟨(e₁.extend I).map_source (by rw [e₁.extend_source]; exact hx.1), ?_⟩, ?_⟩
      · change (e₁.extend I).symm (e₁.extend I ((e₂.extend I).symm z)) ∈ (e₂.extend I).source
        rw [(e₁.extend I).left_inv (by rw [e₁.extend_source]; exact hx.1), e₂.extend_source]; exact hx.2
      · change e₂.extend I ((e₁.extend I).symm (e₁.extend I ((e₂.extend I).symm z))) = z
        rw [(e₁.extend I).left_inv (by rw [e₁.extend_source]; exact hx.1), (e₂.extend I).right_inv hz]
    change ((η ((e₂.extend I).symm z)).compContinuousLinearMap (chartTangentDeriv I e₂ z)) b = 0
    rw [eq_zero_of_notMem_formTsupport I hnot_supp]; rfl
  have h1 : ∫ y in (e₁.extend I).target, (formInChart I η e₁ y) b =
      ∫ y in τ.source, (formInChart I η e₁ y) b :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (measurableSet_extend_target I hI e₁).nullMeasurableSet
      (fun _ hy ↦ hy.1) (Filter.Eventually.of_forall fun y hy ↦ hvan1 y hy.1 hy.2)
  have h2 : ∫ z in (e₂.extend I).target, (formInChart I η e₂ z) b =
      ∫ z in τ '' τ.source, (formInChart I η e₂ z) b :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (measurableSet_extend_target I hI e₂).nullMeasurableSet
      (by rintro _ ⟨y, hy, rfl⟩; exact (e₂.extend I).map_source hy.2)
      (Filter.Eventually.of_forall fun z hz ↦ hvan2 z hz.1 hz.2)
  have hderiv : ∀ y ∈ τ.source, HasFDerivWithinAt τ (fderivWithin ℝ τ (Set.range I) y) τ.source y := fun y hy ↦ by
    have hnhds : τ.source ∈ 𝓝[Set.range I] y :=
      (e₁.extend I).right_inv hy.1 ▸ I.extendCoordChange_source_mem_nhdsWithin'
        (by have := (e₁.extend I).map_target hy.1; rwa [e₁.extend_source] at this)
        (by have := hy.2; rwa [e₂.extend_source] at this)
    have hsub : τ.source ⊆ Set.range I := fun _ hz ↦ e₁.extend_target_subset_range hz.1
    have hfd := ((I.contDiffOn_extendCoordChange he₁ he₂).differentiableOn (by simp) y hy).hasFDerivWithinAt
    have hnhds_eq : 𝓝[τ.source] y = 𝓝[Set.range I] y := by
      rw [← inter_eq_left.mpr hsub]; exact nhdsWithin_inter_of_mem hnhds
    rwa [fderivWithin_eq_of_nhdsWithin_eq hnhds_eq (I.uniqueDiffOn _ (hsub hy))] at hfd
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume hs_meas hderiv τ.injOn
    (fun z ↦ (formInChart I η e₂ z) b)
  change ((O.sign i : ℤ) : ℝ) * ∫ y in (e₁.extend I).target, (formInChart I η e₁ y) b =
    ((O.sign j : ℤ) : ℝ) * ∫ z in (e₂.extend I).target, (formInChart I η e₂ z) b
  rw [h1, h2, hcov, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun hs_meas fun y hy ↦ ?_
  have hpos := O.oriented i j y hy
  have habs : |(fderivWithin ℝ τ (Set.range I) y).det| =
      (((O.sign i : ℤ) : ℝ) * ((O.sign j : ℤ) : ℝ)) * (fderivWithin ℝ τ (Set.range I) y).det := by
    have h1 := abs_of_pos hpos
    rw [abs_mul] at h1
    have hunit : |((O.sign i : ℤ) : ℝ) * ((O.sign j : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (O.sign i) with hi | hi <;> rcases Int.units_eq_one_or (O.sign j) with hj | hj <;>
        simp [hi, hj]
    rwa [hunit, one_mul] at h1
  have hpull : (formInChart I η e₁ y) b =
      (fderivWithin ℝ τ (Set.range I) y).det * (formInChart I η e₂ (τ y)) b := by
    rw [formInChart_eq_of_chartChange I η he₁ he₂ hy]
    exact continuousAlternatingMap_comp_basis b (formInChart I η e₂ (τ y)) (fderivWithin ℝ τ (Set.range I) y)
  rw [smul_eq_mul, habs, hpull]
  have hj_sq : ((O.sign j : ℤ) : ℝ) * ((O.sign j : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (O.sign j) with hj | hj <;> simp [hj]
  calc ((O.sign i : ℤ) : ℝ) * ((fderivWithin ℝ τ (Set.range I) y).det * (formInChart I η e₂ (τ y)) b)
      = ((O.sign i : ℤ) : ℝ) * (((O.sign j : ℤ) : ℝ) * ((O.sign j : ℤ) : ℝ)) *
          ((fderivWithin ℝ τ (Set.range I) y).det * (formInChart I η e₂ (τ y)) b) := by rw [hj_sq, mul_one]
    _ = ((O.sign j : ℤ) : ℝ) * ((((O.sign i : ℤ) : ℝ) * ((O.sign j : ℤ) : ℝ)) *
          (fderivWithin ℝ τ (Set.range I) y).det * (formInChart I η e₂ (τ y)) b) := by ring

end ChartIntegration

/-! ### 3. Global Form Integration via Smooth Partitions of Unity -/

section GlobalIntegration

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [TopologicalSpace H] {n : ℕ}
  (I : ModelWithCorners ℝ E H) (b : Module.Basis (Fin n) ℝ E)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- Existence of a `C^∞` partition of unity subordinate to an oriented atlas on a compact manifold. -/
lemma exists_pou_subordinate (O : OrientedAtlas I M) :
    ∃ ρ : SmoothPartitionOfUnity O.ι I M Set.univ, ρ.IsSubordinate (fun i ↦ (O.chart i).source) :=
  SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ (fun i ↦ (O.chart i).source)
    (fun i ↦ (O.chart i).open_source) (fun x _ ↦ mem_iUnion.mpr (O.covers x))

/-- Integral of a top-degree form `η` computed with a chosen partition of unity `ρ`. -/
def integralFormWithPOU (O : OrientedAtlas I M)
    (ρ : SmoothPartitionOfUnity O.ι I M Set.univ) (η : DiffForm I M n) : ℝ :=
  ∑ᶠ i : O.ι, chartIntegral I b (O.chart i) (O.sign i) (DiffForm.smulFun (ρ i) η)

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [T2Space M] in
lemma finite_nonempty_support_pou (O : OrientedAtlas I M)
    (ρ : SmoothPartitionOfUnity O.ι I M Set.univ) :
    {i : O.ι | (Function.support (ρ i)).Nonempty}.Finite := by
  simpa [inter_univ] using ρ.locallyFinite.finite_nonempty_inter_compact isCompact_univ

omit [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] in
private lemma chartIntegral_integrable (hI : IsClosed (Set.range I))
    {e : OpenPartialHomeomorph M H} (he : e ∈ atlas H M) (η : DiffForm I M n)
    (hK : IsCompact (formTsupport I η)) (hsub : formTsupport I η ⊆ e.source) :
    IntegrableOn (fun y ↦ (formInChart I η e y) b) (e.extend I).target volume := by
  have hcont : ContinuousOn (fun y ↦ (formInChart I η e y) b) (e.extend I).target :=
    (ContinuousAlternatingMap.apply ℝ E ℝ b).continuous.comp_continuousOn
      (η.smooth_in_chart e he).continuousOn
  have hK_img : IsCompact ((e.extend I) '' formTsupport I η) :=
    hK.image_of_continuousOn ((e.continuousOn_extend (I := I)).mono (by rwa [e.extend_source]))
  have hK_sub : (e.extend I) '' formTsupport I η ⊆ (e.extend I).target := by
    rintro _ ⟨x, hx, rfl⟩; exact (e.extend I).map_source (by rw [e.extend_source]; exact hsub hx)
  have hint : IntegrableOn (fun y ↦ (formInChart I η e y) b) ((e.extend I) '' formTsupport I η) volume :=
    (hcont.mono hK_sub).integrableOn_compact hK_img
  rw [← integrable_indicator_iff (measurableSet_extend_target I hI e)]
  rw [← integrable_indicator_iff hK_img.isClosed.measurableSet] at hint
  refine hint.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ (e.extend I).target
  · by_cases hk : y ∈ (e.extend I) '' formTsupport I η
    · rw [indicator_of_mem hk, indicator_of_mem hy]
    · rw [indicator_of_notMem hk, indicator_of_mem hy]
      have hnot : (e.extend I).symm y ∉ formTsupport I η := fun hmem ↦
        hk ⟨(e.extend I).symm y, hmem, (e.extend I).right_inv hy⟩
      change 0 = ((η ((e.extend I).symm y)).compContinuousLinearMap (chartTangentDeriv I e y)) b
      rw [eq_zero_of_notMem_formTsupport I hnot]; rfl
  · rw [indicator_of_notMem (fun h ↦ hy (hK_sub h)), indicator_of_notMem hy]

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma chartIntegral_finset_sum_smul (hI : IsClosed (Set.range I))
    {e : OpenPartialHomeomorph M H} (he : e ∈ atlas H M) (ε : ℤˣ)
    {ι : Type*} (s : Finset ι) (f : ι → C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (η : DiffForm I M n)
    (hsub : ∀ i ∈ s, formTsupport I (DiffForm.smulFun (f i) η) ⊆ e.source) :
    chartIntegral I b e ε (∑ i ∈ s, DiffForm.smulFun (f i) η) =
      ∑ i ∈ s, chartIntegral I b e ε (DiffForm.smulFun (f i) η) := by
  simp only [chartIntegral, ← Finset.mul_sum]; congr 1
  have hpt : EqOn (fun y ↦ (formInChart I (∑ i ∈ s, DiffForm.smulFun (f i) η).toFun e y) b)
      (fun y ↦ ∑ i ∈ s, (formInChart I (DiffForm.smulFun (f i) η) e y) b) (e.extend I).target := fun y _ ↦ by
    dsimp only; clear hsub; classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  rw [setIntegral_congr_fun (measurableSet_extend_target I hI e) hpt]
  exact integral_finsetSum s fun i hi ↦
    chartIntegral_integrable I b hI he _ (isClosed_formTsupport I _).isCompact (hsub i hi)

omit [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [T2Space M] in
private lemma integralFormWithPOU_eq_sum (O : OrientedAtlas I M)
    (ρ : SmoothPartitionOfUnity O.ι I M Set.univ) (η : DiffForm I M n) :
    integralFormWithPOU I b O ρ η =
      ∑ i ∈ (finite_nonempty_support_pou I O ρ).toFinset,
        chartIntegral I b (O.chart i) (O.sign i) (DiffForm.smulFun (ρ i) η) :=
  finsum_eq_sum_of_support_subset _ fun i hi ↦ by
    rw [Finset.mem_coe, Finite.mem_toFinset]; by_contra hne; apply hi
    have h0 : DiffForm.smulFun (ρ i) η = 0 := by
      ext x v; have : ρ i x = 0 := by by_contra hx; exact hne ⟨x, hx⟩
      simp [DiffForm.smulFun, this]
    have h0_eval : ∀ y, (formInChart I (DiffForm.smulFun (ρ i) η) (O.chart i) y) b = 0 := fun y ↦ by
      rw [h0]; rfl
    simp [chartIntegral, h0_eval]

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [T2Space M] in
lemma smulFun_pou_sum (O : OrientedAtlas I M)
    (ρ : SmoothPartitionOfUnity O.ι I M Set.univ) {k : ℕ} (η : DiffForm I M k) :
    η = ∑ i ∈ (finite_nonempty_support_pou I O ρ).toFinset, DiffForm.smulFun (ρ i) η := by
  ext x v
  let S := (finite_nonempty_support_pou I O ρ).toFinset
  have hsum1 : ∑ i ∈ S, ρ i x = 1 := by
    rw [← finsum_eq_sum_of_support_subset _ (fun i hi ↦ by rw [Finset.mem_coe, Finite.mem_toFinset]; exact ⟨x, hi⟩)]
    exact ρ.sum_eq_one (mem_univ x)
  have hpt : (∑ i ∈ S, DiffForm.smulFun (ρ i) η) x v = (∑ i ∈ S, ρ i x) * η x v := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, DiffForm.add_apply,
        ContinuousAlternatingMap.add_apply, ih]
      change (ρ a x * η x v) + _ = _; ring
  rw [hpt, hsum1, one_mul]

omit [T2Space M] in
/-- Independence of the partition of unity: any two smooth partitions of unity subordinate to `O`
yield the exact same integral. -/
theorem integralFormWithPOU_eq (hI : IsClosed (Set.range I)) (O : OrientedAtlas I M)
    (ρ σ : SmoothPartitionOfUnity O.ι I M Set.univ)
    (hρ : ρ.IsSubordinate (fun i ↦ (O.chart i).source))
    (hσ : σ.IsSubordinate (fun j ↦ (O.chart j).source)) (η : DiffForm I M n) :
    integralFormWithPOU I b O ρ η = integralFormWithPOU I b O σ η := by
  let Sρ := (finite_nonempty_support_pou I O ρ).toFinset
  let Sσ := (finite_nonempty_support_pou I O σ).toFinset
  let hmul : O.ι → O.ι → C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ := fun i j ↦
    ⟨fun x ↦ ρ i x * σ j x, (ρ i).contMDiff.mul (σ j).contMDiff⟩
  have hρ_sum : ∀ i, DiffForm.smulFun (ρ i) η = ∑ j ∈ Sσ, DiffForm.smulFun (hmul i j) η := fun i ↦ by
    have h := smulFun_pou_sum I O σ (DiffForm.smulFun (ρ i) η)
    refine h.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    ext x v; change (σ j x) * ((ρ i x) * η x v) = ((ρ i x) * (σ j x)) * η x v; ring
  have hσ_sum : ∀ j, DiffForm.smulFun (σ j) η = ∑ i ∈ Sρ, DiffForm.smulFun (hmul i j) η := fun j ↦ by
    have h := smulFun_pou_sum I O ρ (DiffForm.smulFun (σ j) η)
    refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    ext x v; change (ρ i x) * ((σ j x) * η x v) = ((ρ i x) * (σ j x)) * η x v; ring
  have hsupp_ij : ∀ i j, formTsupport I (DiffForm.smulFun (hmul i j) η) ⊆
      (O.chart i).source ∩ (O.chart j).source := fun i j ↦ by
    have h1 : formSupport I (DiffForm.smulFun (hmul i j) η) ⊆ Function.support (ρ i) := fun x hx h0 ↦
      hx (by ext v; simp [DiffForm.smulFun, hmul, h0])
    have h2 : formSupport I (DiffForm.smulFun (hmul i j) η) ⊆ Function.support (σ j) := fun x hx h0 ↦
      hx (by ext v; simp [DiffForm.smulFun, hmul, h0])
    exact subset_inter ((closure_mono h1).trans (hρ i)) ((closure_mono h2).trans (hσ j))
  rw [integralFormWithPOU_eq_sum I b O ρ η, integralFormWithPOU_eq_sum I b O σ η]
  calc ∑ i ∈ Sρ, chartIntegral I b (O.chart i) (O.sign i) (DiffForm.smulFun (ρ i) η)
      = ∑ i ∈ Sρ, ∑ j ∈ Sσ, chartIntegral I b (O.chart i) (O.sign i) (DiffForm.smulFun (hmul i j) η) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hρ_sum i, chartIntegral_finset_sum_smul I b hI (O.mem_atlas i) (O.sign i) Sσ (hmul i) η
            (fun j _ ↦ (hsupp_ij i j).trans inter_subset_left)]
    _ = ∑ i ∈ Sρ, ∑ j ∈ Sσ, chartIntegral I b (O.chart j) (O.sign j) (DiffForm.smulFun (hmul i j) η) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            chartIntegral_eq_of_tsupport_subset I b hI O i j _ (hsupp_ij i j)
    _ = ∑ j ∈ Sσ, ∑ i ∈ Sρ, chartIntegral I b (O.chart j) (O.sign j) (DiffForm.smulFun (hmul i j) η) :=
          Finset.sum_comm
    _ = ∑ j ∈ Sσ, chartIntegral I b (O.chart j) (O.sign j) (DiffForm.smulFun (σ j) η) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hσ_sum j, chartIntegral_finset_sum_smul I b hI (O.mem_atlas j) (O.sign j) Sρ (fun i ↦ hmul i j) η
            (fun i _ ↦ (hsupp_ij i j).trans inter_subset_right)]

/-- Canonical integral `∫_M η` of a top-degree smooth differential form on an oriented compact
manifold (with or without boundary). -/
def integralForm (O : OrientedAtlas I M) (η : DiffForm I M n) : ℝ :=
  integralFormWithPOU I b O (Classical.choose (exists_pou_subordinate I O)) η

lemma integralForm_eq_withPOU (hI : IsClosed (Set.range I)) (O : OrientedAtlas I M)
    (ρ : SmoothPartitionOfUnity O.ι I M Set.univ)
    (hρ : ρ.IsSubordinate (fun i ↦ (O.chart i).source)) (η : DiffForm I M n) :
    integralForm I b O η = integralFormWithPOU I b O ρ η :=
  integralFormWithPOU_eq I b hI O _ ρ (Classical.choose_spec (exists_pou_subordinate I O)) hρ η

lemma integralForm_add (hI : IsClosed (Set.range I)) (O : OrientedAtlas I M)
    (α β : DiffForm I M n) :
    integralForm I b O (α + β) = integralForm I b O α + integralForm I b O β := by
  let ρ := Classical.choose (exists_pou_subordinate I O)
  have hρ := Classical.choose_spec (exists_pou_subordinate I O)
  change integralFormWithPOU I b O ρ (α + β) = integralFormWithPOU I b O ρ α + integralFormWithPOU I b O ρ β
  rw [integralFormWithPOU_eq_sum I b O ρ (α + β), integralFormWithPOU_eq_sum I b O ρ α,
    integralFormWithPOU_eq_sum I b O ρ β, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsupp_α : formTsupport I (DiffForm.smulFun (ρ i) α) ⊆ (O.chart i).source :=
    (formTsupport_smulFun_subset_tsupport I (ρ i) α).trans (hρ i)
  have hsupp_β : formTsupport I (DiffForm.smulFun (ρ i) β) ⊆ (O.chart i).source :=
    (formTsupport_smulFun_subset_tsupport I (ρ i) β).trans (hρ i)
  simp only [chartIntegral, ← mul_add]; congr 1
  have hsum : (fun y ↦ (formInChart I (DiffForm.smulFun (ρ i) (α + β)) (O.chart i) y) b) =
      (fun y ↦ (formInChart I (DiffForm.smulFun (ρ i) α) (O.chart i) y) b +
        (formInChart I (DiffForm.smulFun (ρ i) β) (O.chart i) y) b) := by
    funext y
    simp only [formInChart, DiffForm.smulFun, DiffForm.add_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.add_apply, smul_eq_mul]; ring
  rw [hsum, integral_add
    (chartIntegral_integrable I b hI (O.mem_atlas i) _ (isClosed_formTsupport I _).isCompact hsupp_α)
    (chartIntegral_integrable I b hI (O.mem_atlas i) _ (isClosed_formTsupport I _).isCompact hsupp_β)]

omit [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
lemma integralForm_smul (O : OrientedAtlas I M) (c : ℝ) (η : DiffForm I M n) :
    integralForm I b O (c • η) = c * integralForm I b O η := by
  let ρ := Classical.choose (exists_pou_subordinate I O)
  change integralFormWithPOU I b O ρ (c • η) = c * integralFormWithPOU I b O ρ η
  rw [integralFormWithPOU_eq_sum I b O ρ (c • η), integralFormWithPOU_eq_sum I b O ρ η, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [chartIntegral]
  have hsc : (fun y ↦ (formInChart I (DiffForm.smulFun (ρ i) (c • η)) (O.chart i) y) b) =
      fun y ↦ c * (formInChart I (DiffForm.smulFun (ρ i) η) (O.chart i) y) b := by
    funext y
    simp only [formInChart, DiffForm.smulFun, DiffForm.smul_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]; ring
  rw [hsc, integral_const_mul]; ring

omit [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
lemma integralForm_zero (O : OrientedAtlas I M) :
    integralForm I b O (0 : DiffForm I M n) = 0 := by
  simpa using integralForm_smul I b O (0 : ℝ) (0 : DiffForm I M n)

lemma integralForm_finset_sum (hI : IsClosed (Set.range I)) (O : OrientedAtlas I M)
    {ι : Type*} (s : Finset ι) (f : ι → DiffForm I M n) :
    integralForm I b O (∑ i ∈ s, f i) = ∑ i ∈ s, integralForm I b O (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integralForm_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, integralForm_add I b hI, ih]

/-- If `formTsupport I η` is contained in a single oriented chart `O.chart i`, then `integralForm`
reduces directly to `chartIntegral` in that chart. -/
theorem integralForm_of_tsupport_subset_chart (hI : IsClosed (Set.range I)) (O : OrientedAtlas I M)
    (i : O.ι) (η : DiffForm I M n) (hsupp : formTsupport I η ⊆ (O.chart i).source) :
    integralForm I b O η = chartIntegral I b (O.chart i) (O.sign i) η := by
  let ρ := Classical.choose (exists_pou_subordinate I O)
  have hρ := Classical.choose_spec (exists_pou_subordinate I O)
  let S := (finite_nonempty_support_pou I O ρ).toFinset
  have hsupp_j : ∀ j, formTsupport I (DiffForm.smulFun (ρ j) η) ⊆
      (O.chart j).source ∩ (O.chart i).source := fun j ↦
    subset_inter
      ((formTsupport_smulFun_subset_tsupport I (ρ j) η).trans (hρ j))
      ((formTsupport_smulFun_subset_right I (ρ j) η).trans hsupp)
  change integralFormWithPOU I b O ρ η = _
  rw [integralFormWithPOU_eq_sum I b O ρ η]
  calc ∑ j ∈ S, chartIntegral I b (O.chart j) (O.sign j) (DiffForm.smulFun (ρ j) η)
      = ∑ j ∈ S, chartIntegral I b (O.chart i) (O.sign i) (DiffForm.smulFun (ρ j) η) :=
          Finset.sum_congr rfl fun j _ ↦ chartIntegral_eq_of_tsupport_subset I b hI O j i _ (hsupp_j j)
    _ = chartIntegral I b (O.chart i) (O.sign i) (∑ j ∈ S, DiffForm.smulFun (ρ j) η) :=
          (chartIntegral_finset_sum_smul I b hI (O.mem_atlas i) (O.sign i) S ρ η
            (fun j _ ↦ (hsupp_j j).trans inter_subset_right)).symm
    _ = chartIntegral I b (O.chart i) (O.sign i) η := by rw [← smulFun_pou_sum I O ρ η]

end GlobalIntegration

end SymmetryPhysics.Topology.GeometricBordism
