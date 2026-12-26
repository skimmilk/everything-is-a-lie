/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.ExteriorDerivative
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.BoundaryManifold

/-!
# Standard Bases, Determinant Pullback, and Half-Space Stokes' Theorem

This file establishes the Euclidean foundations for integrating differential forms and proving
Stokes' theorem on manifolds with boundary:

- `stdBasis`, `halfSpaceBasis`: standard ordered bases of `ℝ^d` and `ℝ^d × ℝ^1`.
- `continuousAlternatingMap_comp_basis`: pulling back a top-degree alternating form along a linear
  map `L` multiplies by `L.det`.
- `det_blockUpper_halfSpace`: block upper-triangular determinant identity `det L = c * det L_∂`
  for linear maps preserving the boundary hyperplane `ℝ^d × {0}`.
- `halfSpace_stokes`: for any compactly supported `C^∞` `d`-form `η` on `halfPosSet d`,
  `∫_{halfPosSet d} (euclidExtDeriv η)(e_0, ..., e_{d-1}, e_t) = (-1)^(d+1) * ∫_{ℝ^d} η(x, 0)(e_0, ..., e_{d-1})`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold MeasureTheory
open scoped Classical ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Standard Bases and Determinant Pullback -/

section StandardBases

/-- Standard ordered basis of `EuclideanSpace ℝ (Fin d)`. -/
def stdBasis (d : ℕ) : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

@[simp] lemma stdBasis_apply (d : ℕ) (i : Fin d) :
    stdBasis d i = EuclideanSpace.single i (1 : ℝ) := by
  simp [stdBasis, EuclideanSpace.basisFun_apply]

/-- Standard ordered basis of `ℝ^d × ℝ^1`: tangential vectors `(e_0, 0), ..., (e_{d-1}, 0)`
followed by the inward normal `(0, unitVec1)`. -/
def halfSpaceBasis (d : ℕ) :
    Module.Basis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) :=
  ((stdBasis d).prod (stdBasis 1)).reindex (finSumFinEquiv (m := d) (n := 1))

lemma halfSpaceBasis_castSucc (d : ℕ) (i : Fin d) :
    halfSpaceBasis d i.castSucc = (stdBasis d i, 0) := by
  simp only [halfSpaceBasis, Module.Basis.reindex_apply]
  have h : finSumFinEquiv.symm (i.castSucc : Fin (d + 1)) = Sum.inl i := by
    rw [Equiv.symm_apply_eq]; exact (finSumFinEquiv_apply_left i).symm
  rw [h, Module.Basis.prod_apply]; rfl

lemma halfSpaceBasis_last (d : ℕ) :
    halfSpaceBasis d (Fin.last d) = (0, unitVec1) := by
  simp only [halfSpaceBasis, Module.Basis.reindex_apply]
  have h : finSumFinEquiv.symm (Fin.last d : Fin (d + 1)) = Sum.inr 0 := by
    rw [Equiv.symm_apply_eq]
    rw [finSumFinEquiv_apply_right]
    ext; simp [Fin.last]
  rw [h, Module.Basis.prod_apply]
  refine Prod.ext rfl ?_
  ext j; rw [Subsingleton.elim j 0]; simp [stdBasis_apply, unitVec1]

/-- Pulling back a top-degree alternating map along `L : E →L[ℝ] E` multiplies by `L.det`. -/
lemma continuousAlternatingMap_comp_basis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (η : E [⋀^Fin n]→L[ℝ] ℝ) (L : E →L[ℝ] E) :
    (η.compContinuousLinearMap L) b = L.det * η b := by
  have h1 := congrArg (fun f : E [⋀^Fin n]→ₗ[ℝ] ℝ ↦ f (L.toLinearMap ∘ b))
    (η.toAlternatingMap.eq_smul_basis_det b)
  change η.toAlternatingMap (L.toLinearMap ∘ b) = L.det * η.toAlternatingMap b
  rw [h1]
  simp only [AlternatingMap.smul_apply, smul_eq_mul, Module.Basis.det_comp, Module.Basis.det_self,
    one_mul, ContinuousLinearMap.det, mul_comm]

/-- Block upper-triangular determinant formula on `ℝ^d × ℝ^1`: if `L` preserves `ℝ^d × {0}` via
`L_bdy`, then `L.det = (L (0, unitVec1)).2 0 * L_bdy.det`. -/
lemma det_blockUpper_halfSpace {d : ℕ}
    (L : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)))
    (L_bdy : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (h_tang : ∀ v : EuclideanSpace ℝ (Fin d), L (v, 0) = (L_bdy v, 0)) :
    L.det = (L (0, unitVec1)).2 0 * L_bdy.det := by
  let b := (stdBasis d).prod (stdBasis 1)
  have hdet : L.det = (LinearMap.toMatrix b b L.toLinearMap).det :=
    (LinearMap.det_toMatrix b L.toLinearMap).symm
  let A : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix (stdBasis d) (stdBasis d) L_bdy.toLinearMap
  let B : Matrix (Fin d) (Fin 1) ℝ := fun i _ ↦ (L (0, unitVec1)).1 i
  let D : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ (L (0, unitVec1)).2 0
  have h1 : stdBasis 1 0 = unitVec1 := by
    ext k; rw [Subsingleton.elim k 0]; simp [stdBasis_apply, unitVec1]
  have hrepr : ∀ {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (k : Fin m), (stdBasis m).repr v k = v k :=
    fun v k ↦ by simp [stdBasis, EuclideanSpace.basisFun_repr]
  have hM : LinearMap.toMatrix b b L.toLinearMap = Matrix.fromBlocks A B 0 D := by
    ext r c
    rcases r with i | i <;> rcases c with j | j
    · simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₁, b, Module.Basis.prod_apply,
        Module.Basis.prod_repr_inl, Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply,
        ContinuousLinearMap.coe_coe, h_tang, A]
    · rw [Subsingleton.elim j 0]
      simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, b, Module.Basis.prod_apply,
        Module.Basis.prod_repr_inl, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply,
        ContinuousLinearMap.coe_coe, h1, hrepr]; rfl
    · simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, b,
        Module.Basis.prod_apply, Module.Basis.prod_repr_inr, Sum.elim_inl, Function.comp_apply,
        LinearMap.inl_apply, ContinuousLinearMap.coe_coe, h_tang, map_zero, Finsupp.zero_apply]
    · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₂, b, Module.Basis.prod_apply,
        Module.Basis.prod_repr_inr, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply,
        ContinuousLinearMap.coe_coe, h1, hrepr]; rfl
  rw [hdet, hM, Matrix.det_fromBlocks_zero₂₁, LinearMap.det_toMatrix, Matrix.det_unique]
  simp [D, mul_comm]

lemma isClosed_halfPosSet (d : ℕ) : IsClosed (halfPosSet d) := by
  have h : halfPosSet d = {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) | 0 ≤ coordZeroCLM p.2} := by
    ext p; exact mem_halfPosSet_iff p
  rw [h]
  exact isClosed_le continuous_const (coordZeroCLM.continuous.comp continuous_snd)

end StandardBases

/-! ### 2. Half-Space Stokes' Theorem -/

section HalfSpaceStokes

/-- 1D FTC on `ℝ` for a compactly supported `C¹` function: `∫ t : ℝ, f' t = 0`. -/
lemma integral_deriv_eq_zero_of_support {f f' : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t) (hcont : Continuous f')
    (hsupp : ∀ t : ℝ, R ≤ |t| → f t = 0) :
    ∫ t : ℝ, f' t = 0 := by
  have hsupp' : ∀ t : ℝ, R < |t| → f' t = 0 := fun t ht ↦ by
    have hev : f =ᶠ[𝓝 t] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with s hs
      exact hsupp s hs.le
    exact (hderiv t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)
  have hIoc : ∫ t : ℝ, f' t = ∫ t in Ioc (-R) R, f' t := by
    rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    have hne : ({-R, R} : Set ℝ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]
      exact (Set.toFinite ({-R, R} : Set ℝ)).measure_zero volume
    filter_upwards [hne] with t ht
    by_cases hmem : t ∈ Ioc (-R) R
    · rw [indicator_of_mem hmem]
    · rw [indicator_of_notMem hmem]
      have habs : R < |t| := by
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at ht
        simp only [mem_Ioc, not_and_or, not_lt, not_le] at hmem
        rcases hmem with hle | hgt
        · rw [abs_of_neg (by linarith)]; linarith [lt_of_le_of_ne hle ht.1]
        · rw [abs_of_pos (by linarith)]; exact hgt
      exact hsupp' t habs
  rw [hIoc, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (hcont.intervalIntegrable (-R) R),
    hsupp R (by rw [abs_of_pos hR]), hsupp (-R) (by rw [abs_neg, abs_of_pos hR]), sub_self]

/-- 1D FTC on `[0, ∞)` for a compactly supported `C¹` function: `∫ t in Ici 0, f' t = -f 0`. -/
private lemma integral_Ici_deriv_eq_neg {f f' : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hcont_f : ContinuousOn f (Ici 0)) (hcont_f' : ContinuousOn f' (Ici 0))
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hsupp : ∀ t : ℝ, R ≤ t → f t = 0) :
    ∫ t in Ici (0 : ℝ), f' t = -f 0 := by
  have hsupp' : ∀ t : ℝ, R < t → f' t = 0 := fun t ht ↦ by
    have hev : f =ᶠ[𝓝 t] 0 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs; exact hsupp s hs.le
    exact (hderiv t (hR.trans ht)).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)
  have hIoc : ∫ t in Ici (0 : ℝ), f' t = ∫ t in Ioc (0 : ℝ) R, f' t := by
    have hsub : Ici (0 : ℝ) ∩ Ioc (0 : ℝ) R = Ioc 0 R :=
      inter_eq_right.mpr fun t ht ↦ ht.1.le
    rw [← hsub, ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_ae measurableSet_Ici ?_
    have hne : ({0, R} : Set ℝ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]
      exact (Set.toFinite ({0, R} : Set ℝ)).measure_zero volume
    filter_upwards [hne] with t ht hti
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at ht
    by_cases hmem : t ∈ Ioc (0 : ℝ) R
    · rw [indicator_of_mem hmem]
    · rw [indicator_of_notMem hmem]
      have hgt : R < t := by
        have hpos : 0 < t := lt_of_le_of_ne hti (Ne.symm ht.1)
        simp only [mem_Ioc, not_and_or, not_lt, not_le] at hmem
        rcases hmem with hle | hgt
        · linarith
        · exact hgt
      exact hsupp' t hgt
  rw [hIoc, ← intervalIntegral.integral_of_le hR.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le
      (hcont_f.mono Icc_subset_Ici_self) (fun t ht ↦ hderiv t ht.1)
      ((hcont_f'.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hR.le),
    hsupp R le_rfl, zero_sub]

/-- Measure-preserving equivalence `EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ` via coordinate `0`. -/
def euclidFin1Equiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

lemma volume_preserving_euclidFin1Equiv :
    MeasurePreserving euclidFin1Equiv volume volume :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))

lemma euclidFin1Equiv_symm (t : ℝ) : euclidFin1Equiv.symm t = t • unitVec1 := by
  ext i; rw [Subsingleton.elim i 0]
  change (WithLp.toLp 2 (fun _ : Fin 1 ↦ t)).ofLp 0 = t * (1 : ℝ)
  simp

/-- Half-space Stokes' theorem: for a smooth compactly supported `d`-form `η` on `halfPosSet d`,
`∫_{halfPosSet d} (euclidExtDeriv η)(e_0, ..., e_{d-1}, e_t) = (-1)^(d+1) * ∫_{ℝ^d} η(x, 0)(e_0, ..., e_{d-1})`. -/
theorem halfSpace_stokes {d : ℕ}
    (η : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) →
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) [⋀^Fin d]→L[ℝ] ℝ)
    (hη : ContDiffOn ℝ ∞ η (halfPosSet d))
    (hsupp : ∃ K : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)),
      IsCompact K ∧ ∀ p ∈ halfPosSet d, p ∉ K → η p = 0) :
    ∫ p in halfPosSet d, (euclidExtDeriv η (halfPosSet d) p) (halfSpaceBasis d) =
      (-1 : ℝ) ^ (d + 1) * ∫ x : EuclideanSpace ℝ (Fin d),
        η (x, 0) (fun j : Fin d ↦ (stdBasis d j, 0)) := by
  obtain ⟨K, hK_comp, hK_supp⟩ := hsupp
  obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1))
  set R : ℝ := max R₀ 1 + 1
  have hR_pos : 0 < R := by positivity
  have hbox : ∀ p ∈ halfPosSet d, (R - 1 < ‖p‖) → η p = 0 := fun p hp hgt ↦
    hK_supp p hp fun hmem ↦ by
      have hle : ‖p‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hmem
      have : R₀ ≤ R - 1 := by simp only [R]; linarith [le_max_left R₀ 1]
      linarith
  have huniq : UniqueDiffOn ℝ (halfPosSet d) := ((𝓡 d).prod (𝓡∂ 1)).uniqueDiffOn
  have hclosed : IsClosed (halfPosSet d) := isClosed_halfPosSet d
  let g : Fin (d + 1) → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) → ℝ := fun i p ↦
    (-1 : ℝ) ^ (i : ℕ) *
      fderivWithin ℝ (fun q ↦ η q (i.removeNth (halfSpaceBasis d))) (halfPosSet d) p (halfSpaceBasis d i)
  have hg_cont : ∀ i : Fin (d + 1), ContinuousOn (g i) (halfPosSet d) := fun i ↦ by
    have hcomp : ContDiffOn ℝ ∞ (fun q ↦ η q (i.removeNth (halfSpaceBasis d))) (halfPosSet d) :=
      (ContinuousAlternatingMap.apply ℝ _ ℝ (i.removeNth (halfSpaceBasis d))).contDiff.comp_contDiffOn hη
    have hfd_cont : ContinuousOn (fun p ↦ fderivWithin ℝ (fun q ↦ η q (i.removeNth (halfSpaceBasis d)))
        (halfPosSet d) p) (halfPosSet d) :=
      (hcomp.fderivWithin huniq (m := 0) (WithTop.coe_le_coe.mpr le_top)).continuousOn
    exact continuousOn_const.mul ((ContinuousLinearMap.apply ℝ ℝ (halfSpaceBasis d i)).continuous.comp_continuousOn hfd_cont)
  have hg_supp : ∀ i p, p ∈ halfPosSet d → R < ‖p‖ → g i p = 0 := fun i p hp hgt ↦ by
    have hev : (fun q ↦ η q (i.removeNth (halfSpaceBasis d))) =ᶠ[𝓝[halfPosSet d] p] fun _ ↦ (0 : ℝ) := by
      have hopen : IsOpen {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) | R - 1 < ‖q‖} :=
        isOpen_lt continuous_const continuous_norm
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by linarith : R - 1 < ‖p‖)), self_mem_nhdsWithin] with q hq1 hq2
      simp [hbox q hq2 hq1]
    have hfd0 : fderivWithin ℝ (fun q ↦ η q (i.removeNth (halfSpaceBasis d))) (halfPosSet d) p = 0 := by
      rw [hev.fderivWithin_eq (by simp [hbox p hp (by linarith)])]
      exact (hasFDerivWithinAt_const (0 : ℝ) p (halfPosSet d)).fderivWithin (huniq p hp)
    simp [g, hfd0]
  have hg_int : ∀ i : Fin (d + 1), IntegrableOn (g i) (halfPosSet d) volume := fun i ↦ by
    have hK' : IsCompact (halfPosSet d ∩ Metric.closedBall 0 R) :=
      (isCompact_closedBall 0 R).inter_left hclosed
    have hind : IntegrableOn (g i) (halfPosSet d ∩ Metric.closedBall 0 R) volume :=
      ((hg_cont i).mono inter_subset_left).integrableOn_compact hK'
    rw [← integrable_indicator_iff hclosed.measurableSet]
    rw [← integrable_indicator_iff (hclosed.measurableSet.inter measurableSet_closedBall)] at hind
    refine hind.congr (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ halfPosSet d
    · by_cases hb : p ∈ Metric.closedBall 0 R
      · have hpb : p ∈ halfPosSet d ∩ Metric.closedBall 0 R := ⟨hp, hb⟩
        rw [indicator_of_mem hp, indicator_of_mem hpb]
      · rw [indicator_of_mem hp, indicator_of_notMem (fun (h : p ∈ halfPosSet d ∩ Metric.closedBall 0 R) ↦ hb h.2)]
        have hgt : R < ‖p‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hb
        exact (hg_supp i p hp hgt).symm
    · rw [indicator_of_notMem hp, indicator_of_notMem (fun (h : p ∈ halfPosSet d ∩ Metric.closedBall 0 R) ↦ hp h.1)]
  have hpoint : EqOn (fun p ↦ (euclidExtDeriv η (halfPosSet d) p) (halfSpaceBasis d))
      (fun p ↦ ∑ i : Fin (d + 1), g i p) (halfPosSet d) := fun p hp ↦ by
    dsimp only; unfold euclidExtDeriv
    rw [extDerivWithin_apply (hη.differentiableOn (by simp) p hp) (huniq p hp)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [zsmul_eq_mul]; push_cast; rfl
  rw [setIntegral_congr_fun hclosed.measurableSet hpoint,
    integral_finsetSum _ (fun i _ ↦ hg_int i), Fin.sum_univ_castSucc]
  have hprod_eq : halfPosSet d = (univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ {t : EuclideanSpace ℝ (Fin 1) | 0 ≤ t 0} := by
    ext ⟨x, t⟩; rw [mem_halfPosSet_iff]; simp
  have htang_zero : ∀ j : Fin d, ∫ p in halfPosSet d, g j.castSucc p = 0 := by
    cases d with
    | zero => intro j; exact Fin.elim0 j
    | succ m =>
      intro j
      rw [hprod_eq, Measure.volume_eq_prod, setIntegral_prod _ (by
        rw [← Measure.volume_eq_prod]; exact hprod_eq ▸ hg_int j.castSucc)]
      have hint_prod : Integrable (g j.castSucc)
          ((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).prod
            (volume.restrict {t : EuclideanSpace ℝ (Fin 1) | 0 ≤ t 0})) := by
        have h := hprod_eq ▸ hg_int j.castSucc
        rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h
      rw [setIntegral_univ, integral_integral_swap hint_prod]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t (ht : 0 ≤ t 0) ↦ ?_
      let e := (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j)
      have hmp : MeasurePreserving e volume volume :=
        (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j).comp
          (PiLp.volume_preserving_ofLp (Fin (m + 1)))
      have he_symm_lin : ∀ (u : Fin m → ℝ) (r : ℝ), e.symm (r, u) = e.symm (0, u) + r • stdBasis (m + 1) j :=
        fun u r ↦ by
          ext k
          simp only [stdBasis_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
          change (j.insertNth (α := fun _ ↦ ℝ) r u) k =
            (j.insertNth (α := fun _ ↦ ℝ) 0 u) k + r * if k = j then 1 else 0
          by_cases hkj : k = j
          · subst hkj; simp
          · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hkj
            simp [Fin.succAbove_ne]
      have hinner : ∀ u : Fin m → ℝ, ∫ s : ℝ, g j.castSucc (e.symm (s, u), t) = 0 := fun u ↦ by
        let γ : ℝ → EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin 1) := fun s ↦ (e.symm (s, u), t)
        let f : ℝ → ℝ := fun s ↦ (-1 : ℝ) ^ (j : ℕ) * η (γ s) (j.castSucc.removeNth (halfSpaceBasis (m + 1)))
        let f' : ℝ → ℝ := fun s ↦ g j.castSucc (γ s)
        have hγ_maps : ∀ s : ℝ, γ s ∈ halfPosSet (m + 1) := fun s ↦ (mem_halfPosSet_iff _).mpr ht
        have hγ_eq : (fun r ↦ e.symm (r, u)) = fun r ↦ e.symm (0, u) + r • stdBasis (m + 1) j :=
          funext (he_symm_lin u)
        have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (halfSpaceBasis (m + 1) j.castSucc) s := fun s ↦ by
          rw [halfSpaceBasis_castSucc]
          refine HasDerivAt.prodMk ?_ (hasDerivAt_const s t)
          rw [hγ_eq]; simpa using ((hasDerivAt_id s).smul_const (stdBasis (m + 1) j)).const_add (e.symm (0, u))
        have hf_deriv : ∀ s : ℝ, HasDerivAt f (f' s) s := fun s ↦ by
          have h1 : HasFDerivWithinAt (fun q ↦ η q (j.castSucc.removeNth (halfSpaceBasis (m + 1))))
              (fderivWithin ℝ (fun q ↦ η q (j.castSucc.removeNth (halfSpaceBasis (m + 1)))) (halfPosSet (m + 1)) (γ s))
              (halfPosSet (m + 1)) (γ s) :=
            ((ContinuousAlternatingMap.apply ℝ _ ℝ (j.castSucc.removeNth (halfSpaceBasis (m + 1)))).differentiableAt.comp_differentiableWithinAt
              _ (hη.differentiableOn (by simp) (γ s) (hγ_maps s))).hasFDerivWithinAt
          have h2 := (h1.comp_hasDerivWithinAt s (hγ_deriv s).hasDerivWithinAt (fun r _ ↦ hγ_maps r)).hasDerivAt univ_mem
          simpa [f, f', g] using h2.const_mul ((-1 : ℝ) ^ (j : ℕ))
        have hcont_γ : Continuous (fun r : ℝ ↦ e.symm (r, u)) := by
          rw [hγ_eq]; exact continuous_const.add (continuous_id.smul continuous_const)
        have hf'_cont : Continuous f' :=
          (hg_cont j.castSucc).comp_continuous (hcont_γ.prodMk continuous_const) hγ_maps
        have hf_supp : ∀ s : ℝ, R ≤ |s| → f s = 0 := fun s hs ↦ by
          have hnorm : R - 1 < ‖γ s‖ := by
            have hj_eq : (e.symm (s, u)).ofLp j = s :=
              Fin.insertNth_apply_same (α := fun _ ↦ ℝ) j s u
            have h1 : |s| ≤ ‖e.symm (s, u)‖ := by
              have hle := PiLp.norm_apply_le (e.symm (s, u)) j
              rwa [hj_eq, Real.norm_eq_abs] at hle
            have h2 : ‖e.symm (s, u)‖ ≤ ‖γ s‖ := le_max_left _ _
            linarith
          simp [f, hbox (γ s) (hγ_maps s) hnorm]
        exact integral_deriv_eq_zero_of_support hR_pos hf_deriv hf'_cont hf_supp
      have hint_x : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ g j.castSucc (x, t)) volume := by
        have hc : Continuous (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ g j.castSucc (x, t)) :=
          (hg_cont j.castSucc).comp_continuous (continuous_id.prodMk continuous_const)
            (fun x ↦ (mem_halfPosSet_iff _).mpr ht)
        have hint' : Integrable (indicator (Metric.closedBall 0 R) (fun x ↦ g j.castSucc (x, t))) volume :=
          (integrable_indicator_iff measurableSet_closedBall).mpr (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 R))
        refine hint'.congr (Filter.Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx]
          have hgt : R < ‖(x, t)‖ := lt_of_lt_of_le (by simpa [Metric.mem_closedBall, dist_zero_right] using hx) (le_max_left _ _)
          exact (hg_supp j.castSucc (x, t) ((mem_halfPosSet_iff _).mpr ht) hgt).symm
      have hint_slice : Integrable (fun z : ℝ × (Fin m → ℝ) ↦ g j.castSucc (e.symm z, t)) volume :=
        (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint_x
      have hcomp := hmp.integral_comp' (fun z : ℝ × (Fin m → ℝ) ↦ g j.castSucc (e.symm z, t))
      simp only [MeasurableEquiv.symm_apply_apply] at hcomp
      rw [hcomp, Measure.volume_eq_prod, integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]
      simp [hinner]
  rw [Finset.sum_eq_zero (fun j _ ↦ htang_zero j), zero_add]
  rw [hprod_eq, Measure.volume_eq_prod, setIntegral_prod _ (by
    rw [← Measure.volume_eq_prod]; exact hprod_eq ▸ hg_int (Fin.last d)), setIntegral_univ, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hset : euclidFin1Equiv ⁻¹' Ici (0 : ℝ) = {t : EuclideanSpace ℝ (Fin 1) | 0 ≤ t 0} := by ext t; rfl
  have hinner_eq : ∫ t in {t : EuclideanSpace ℝ (Fin 1) | 0 ≤ t 0}, g (Fin.last d) (x, t) =
      ∫ s in Ici (0 : ℝ), g (Fin.last d) (x, s • unitVec1) := by
    rw [← hset]
    have := volume_preserving_euclidFin1Equiv.setIntegral_preimage_emb euclidFin1Equiv.measurableEmbedding
      (fun s ↦ g (Fin.last d) (x, euclidFin1Equiv.symm s)) (Ici 0)
    simpa [euclidFin1Equiv_symm] using this
  dsimp only; rw [hinner_eq]
  let v_bdy : Fin d → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) :=
    (Fin.last d).removeNth (halfSpaceBasis d)
  have hv_bdy : v_bdy = fun j : Fin d ↦ (stdBasis d j, 0) := by
    funext j; change halfSpaceBasis d ((Fin.last d).succAbove j) = (stdBasis d j, 0)
    rw [Fin.succAbove_last, halfSpaceBasis_castSucc]
  let f : ℝ → ℝ := fun s ↦ (-1 : ℝ) ^ d * η (x, s • unitVec1) v_bdy
  let f' : ℝ → ℝ := fun s ↦ g (Fin.last d) (x, s • unitVec1)
  have hγ_maps : MapsTo (fun s : ℝ ↦ (x, s • unitVec1)) (Ici 0) (halfPosSet d) := fun s hs ↦ by
    rw [mem_halfPosSet_iff]; simpa [unitVec1] using hs
  have hcont_f : ContinuousOn f (Ici 0) :=
    continuousOn_const.mul ((ContinuousAlternatingMap.apply ℝ _ ℝ v_bdy).continuous.comp_continuousOn
      (hη.continuousOn.comp (continuous_const.prodMk (continuous_id.smul continuous_const)).continuousOn hγ_maps))
  have hcont_f' : ContinuousOn f' (Ici 0) :=
    (hg_cont (Fin.last d)).comp (continuous_const.prodMk (continuous_id.smul continuous_const)).continuousOn hγ_maps
  have hf_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt f (f' s) s := fun s hs ↦ by
    have hmem_int : (x, s • unitVec1) ∈ interior (halfPosSet d) := by
      rw [mem_interior_halfPosSet_iff]; simpa [unitVec1] using hs
    have hnhds : halfPosSet d ∈ 𝓝 (x, s • unitVec1) := mem_interior_iff_mem_nhds.mp hmem_int
    have h1 : HasFDerivAt (fun q ↦ η q v_bdy)
        (fderivWithin ℝ (fun q ↦ η q v_bdy) (halfPosSet d) (x, s • unitVec1)) (x, s • unitVec1) :=
      (((ContinuousAlternatingMap.apply ℝ _ ℝ v_bdy).differentiableAt.comp_differentiableWithinAt
        _ (hη.differentiableOn (by simp) _ (interior_subset hmem_int))).hasFDerivWithinAt).hasFDerivAt hnhds
    have hγ_d : HasDerivAt (fun r : ℝ ↦ (x, r • unitVec1)) (halfSpaceBasis d (Fin.last d)) s := by
      rw [halfSpaceBasis_last]
      exact (hasDerivAt_const s x).prodMk (by simpa using (hasDerivAt_id s).smul_const unitVec1)
    change HasDerivAt (fun r ↦ (-1 : ℝ) ^ d * η (x, r • unitVec1) v_bdy)
      ((-1 : ℝ) ^ (Fin.last d : ℕ) * fderivWithin ℝ (fun q ↦ η q v_bdy) (halfPosSet d) (x, s • unitVec1)
        (halfSpaceBasis d (Fin.last d))) s
    rw [Fin.val_last]
    exact (h1.comp_hasDerivAt s hγ_d).const_mul ((-1 : ℝ) ^ d)
  have hf_supp : ∀ s : ℝ, R ≤ s → f s = 0 := fun s hs ↦ by
    have hnorm : R - 1 < ‖(x, s • unitVec1)‖ := by
      have h1 : s ≤ ‖s • unitVec1‖ := by rw [norm_smul, norm_unitVec1, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact lt_of_lt_of_le (by linarith) (h1.trans (le_max_right _ _))
    simp [f, hbox (x, s • unitVec1) (hγ_maps (by linarith : (0 : ℝ) ≤ s)) hnorm]
  rw [integral_Ici_deriv_eq_neg hR_pos hcont_f hcont_f' hf_deriv hf_supp]
  simp only [f, zero_smul, hv_bdy, pow_succ]; ring

end HalfSpaceStokes

end SymmetryPhysics.Topology.GeometricBordism
