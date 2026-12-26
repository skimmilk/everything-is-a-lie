/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.ManifoldStokes
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothComplexProj

/-!
# Canonical Complex Orientations on `ℂℙ¹` and `ℂℙ²` and Single-Chart Integration

Constructs smooth oriented atlases on `ComplexProjManifold 1` (`ℂℙ¹`) and
`ComplexProjManifold 2` (`ℂℙ²`), together with a single-chart integration reduction lemma:

1. **Real determinants of `ℂ`-linear equivalences:** `det_restrictScalars_pos_one` and
   `det_restrictScalars_pos_two` show that every `ℂ`-linear automorphism of `ℂ¹` or `ℂ²` has
   strictly positive real determinant.
2. **Holomorphic coordinate changes (`cpCoordChange_fderiv_conj`):** Every affine chart transition
   on `ℂℙⁿ` has derivative conjugate to the realification of a `ℂ`-linear equivalence, yielding
   `cpOrientedAtlas1 : OrientedAtlas (𝓡 2) (ComplexProjManifold 1)` and
   `cpOrientedAtlas2 : OrientedAtlas (𝓡 4) (ComplexProjManifold 2)`.
3. **Single-chart integration (`integralForm_eq_chartIntegral_of_ae_cover`):** On any compact
   oriented closed manifold, if the complement of chart `i₀` has measure zero in every chart of
   the atlas and `η` is integrable on `(O.chart i₀).target`, then `integralForm` reduces to
   `chartIntegral` in chart `i₀`. Applied to `ℂℙⁿ` via `volume_cpChartSource_diff_zero`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold MeasureTheory
open SymmetryPhysics.Topology.GeometricBordism.ComplexProj
open scoped BigOperators Classical ContDiff Matrix

namespace SymmetryPhysics.Topology.GeometricBordism

instance instIsManifoldComplexProjInf (n : ℕ) :
    IsManifold (𝓡 (2 * n)) ∞ (ComplexProjManifold n) :=
  IsManifold.of_le le_top

instance instChartedSpaceCP1 : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (ComplexProjManifold 1) :=
  instChartedSpaceComplexProjManifold 1

instance instIsManifoldCP1 : IsManifold (𝓡 2) ∞ (ComplexProjManifold 1) :=
  instIsManifoldComplexProjInf 1

instance instChartedSpaceCP2 : ChartedSpace (EuclideanSpace ℝ (Fin 4)) (ComplexProjManifold 2) :=
  instChartedSpaceComplexProjManifold 2

instance instIsManifoldCP2 : IsManifold (𝓡 4) ∞ (ComplexProjManifold 2) :=
  instIsManifoldComplexProjInf 2

lemma complexToRealEquiv_apply_zero (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    (complexToRealEquiv n z) (finProdFinEquiv (0, j)) = (z j).re :=
  congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ (v j).re)
    ((complexToRealEquiv n).symm_apply_apply z)

lemma complexToRealEquiv_apply_one (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    (complexToRealEquiv n z) (finProdFinEquiv (1, j)) = (z j).im :=
  congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ (v j).im)
    ((complexToRealEquiv n).symm_apply_apply z)

/-! ### 1. Positive Real Determinants of `ℂ`-Linear Equivalences -/

section ComplexLinearDet

private lemma det_restrictScalars_pos_one
    (L : EuclideanSpace ℂ (Fin 1) ≃L[ℂ] EuclideanSpace ℂ (Fin 1)) :
    0 < (L.toLinearEquiv.restrictScalars ℝ).toLinearMap.det := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℂ (Fin 1) :=
    (complexToRealEquiv 1).symm.toLinearEquiv
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    LinearMap.toMatrix (stdBasis 2) (stdBasis 2) (e.symm.toLinearMap.comp
      ((L.toLinearEquiv.restrictScalars ℝ).toLinearMap.comp e.toLinearMap))
  have hdet : (L.toLinearEquiv.restrictScalars ℝ).toLinearMap.det = M.det := by
    rw [LinearMap.det_toMatrix]; exact (LinearMap.det_conj _ e.symm).symm
  let c : ℂ := L (EuclideanSpace.single 0 (1 : ℂ)) 0
  have hc0 : c ≠ 0 := by
    intro h0
    have hL0 : L (EuclideanSpace.single 0 (1 : ℂ)) = 0 := PiLp.ext fun i ↦ by fin_cases i; exact h0
    have h1 := L.injective (hL0.trans (map_zero L).symm)
    have : (EuclideanSpace.single 0 (1 : ℂ) : EuclideanSpace ℂ (Fin 1)) 0 = 0 := by rw [h1]; rfl
    simp at this
  have hMe0 : e (stdBasis 2 0) = EuclideanSpace.single 0 (1 : ℂ) := by
    apply PiLp.ext; intro i; fin_cases i
    apply Complex.ext <;> simp [e, complexToRealEquiv, stdBasis_apply, finProdFinEquiv]
  have hMe1 : e (stdBasis 2 1) = (Complex.I : ℂ) • EuclideanSpace.single 0 (1 : ℂ) := by
    apply PiLp.ext; intro i; fin_cases i
    apply Complex.ext <;> simp [e, complexToRealEquiv, stdBasis_apply, finProdFinEquiv]
  have h0_eq : finProdFinEquiv ((0 : Fin 2), (0 : Fin 1)) = (0 : Fin 2) := rfl
  have h1_eq : finProdFinEquiv ((1 : Fin 2), (0 : Fin 1)) = (1 : Fin 2) := rfl
  have hM_entry : ∀ (i j : Fin 2), M i j = (complexToRealEquiv 1 (L (e (stdBasis 2 j)))) i := fun i j ↦ by
    simp [M, LinearMap.toMatrix_apply, stdBasis, EuclideanSpace.basisFun_repr, e]
  have hM00 : M 0 0 = c.re := by
    rw [hM_entry, hMe0, ← h0_eq, complexToRealEquiv_apply_zero]
  have hM10 : M 1 0 = c.im := by
    rw [hM_entry, hMe0, ← h1_eq, complexToRealEquiv_apply_one]
  have hM01 : M 0 1 = -c.im := by
    rw [hM_entry, hMe1, map_smul, ← h0_eq, complexToRealEquiv_apply_zero]
    simp [c]
  have hM11 : M 1 1 = c.re := by
    rw [hM_entry, hMe1, map_smul, ← h1_eq, complexToRealEquiv_apply_one]
    simp [c]
  rw [hdet, Matrix.det_fin_two, hM00, hM11, hM01, hM10]
  have hpos : 0 < c.re * c.re + c.im * c.im := by
    have : 0 < Complex.normSq c := Complex.normSq_pos.mpr hc0
    rwa [Complex.normSq_apply] at this
  linarith

private lemma det_restrictScalars_pos_two
    (L : EuclideanSpace ℂ (Fin 2) ≃L[ℂ] EuclideanSpace ℂ (Fin 2)) :
    0 < (L.toLinearEquiv.restrictScalars ℝ).toLinearMap.det := by
  let e : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℂ (Fin 2) :=
    (complexToRealEquiv 2).symm.toLinearEquiv
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    LinearMap.toMatrix (stdBasis 4) (stdBasis 4) (e.symm.toLinearMap.comp
      ((L.toLinearEquiv.restrictScalars ℝ).toLinearMap.comp e.toLinearMap))
  have hdet : (L.toLinearEquiv.restrictScalars ℝ).toLinearMap.det = M.det := by
    rw [LinearMap.det_toMatrix]; exact (LinearMap.det_conj _ e.symm).symm
  let B := EuclideanSpace.basisFun (Fin 2) ℂ
  let A : Matrix (Fin 2) (Fin 2) ℂ := LinearMap.toMatrix B.toBasis B.toBasis L.toLinearEquiv.toLinearMap
  have hAdet : A.det ≠ 0 :=
    (LinearEquiv.isUnit_det L.toLinearEquiv B.toBasis B.toBasis).ne_zero
  have he_ev : ∀ (a j : Fin 2), e (stdBasis 4 (finProdFinEquiv (a, j))) =
      (if a = 0 then (1 : ℂ) else Complex.I) • EuclideanSpace.single j (1 : ℂ) := fun a j ↦ by
    apply PiLp.ext; intro k; apply Complex.ext <;>
      (fin_cases a <;> fin_cases j <;> fin_cases k <;>
        simp [e, complexToRealEquiv, stdBasis_apply, finProdFinEquiv])
  have hM_entry : ∀ (p q : Fin 4), M p q = (complexToRealEquiv 2 (L (e (stdBasis 4 q)))) p := fun p q ↦ by
    simp [M, LinearMap.toMatrix_apply, stdBasis, EuclideanSpace.basisFun_repr, e]
  have hM_eq : ∀ (a b j k : Fin 2),
      M (finProdFinEquiv (a, j)) (finProdFinEquiv (b, k)) =
        match a, b with
        | 0, 0 => (A j k).re | 0, 1 => -(A j k).im
        | 1, 0 => (A j k).im | 1, 1 => (A j k).re := fun a b j k ↦ by
    have hA : L (EuclideanSpace.single k (1 : ℂ)) j = A j k := by
      simp [A, B, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
    rw [hM_entry, he_ev b k]
    fin_cases b <;> fin_cases a
    · simp only [Fin.zero_eta, ↓reduceIte, one_smul, complexToRealEquiv_apply_zero, hA]
    · simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_smul, complexToRealEquiv_apply_one, hA]
    · simp only [Fin.zero_eta, Fin.mk_one, one_ne_zero, ↓reduceIte, map_smul,
        complexToRealEquiv_apply_zero, PiLp.smul_apply, smul_eq_mul, Complex.mul_re,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, hA]
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, map_smul, complexToRealEquiv_apply_one,
        PiLp.smul_apply, smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul,
        one_mul, zero_add, hA]
  have hdet4 : M.det = (A.det).re * (A.det).re + (A.det).im * (A.det).im := by
    have h00 : M 0 0 = (A 0 0).re := hM_eq 0 0 0 0
    have h01 : M 0 1 = (A 0 1).re := hM_eq 0 0 0 1
    have h02 : M 0 2 = -(A 0 0).im := hM_eq 0 1 0 0
    have h03 : M 0 3 = -(A 0 1).im := hM_eq 0 1 0 1
    have h10 : M 1 0 = (A 1 0).re := hM_eq 0 0 1 0
    have h11 : M 1 1 = (A 1 1).re := hM_eq 0 0 1 1
    have h12 : M 1 2 = -(A 1 0).im := hM_eq 0 1 1 0
    have h13 : M 1 3 = -(A 1 1).im := hM_eq 0 1 1 1
    have h20 : M 2 0 = (A 0 0).im := hM_eq 1 0 0 0
    have h21 : M 2 1 = (A 0 1).im := hM_eq 1 0 0 1
    have h22 : M 2 2 = (A 0 0).re := hM_eq 1 1 0 0
    have h23 : M 2 3 = (A 0 1).re := hM_eq 1 1 0 1
    have h30 : M 3 0 = (A 1 0).im := hM_eq 1 0 1 0
    have h31 : M 3 1 = (A 1 1).im := hM_eq 1 0 1 1
    have h32 : M 3 2 = (A 1 0).re := hM_eq 1 1 1 0
    have h33 : M 3 3 = (A 1 1).re := hM_eq 1 1 1 1
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.det_fin_two,
      Fin.succAbove, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue,
      Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceSucc, Fin.reduceLT,
      Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
      ↓reduceIte, pow_zero, pow_one, pow_two, show (-1 : ℝ) ^ 3 = -1 by norm_num,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]
    ring
  rw [hdet, hdet4]
  have hpos : 0 < Complex.normSq A.det := Complex.normSq_pos.mpr hAdet
  rwa [Complex.normSq_apply] at hpos

end ComplexLinearDet

/-! ### 2. Holomorphic Coordinate Changes and Oriented Atlases on `ℂℙ¹` and `ℂℙ²` -/

section CPOrientedAtlases

/-- Complex coordinate change between standard affine charts `i` and `j` on `ℂℙⁿ`. -/
def cpComplexCoordChange (n : ℕ) (i j : Fin (n + 1)) (w : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun k : Fin n ↦ cpLiftVec n i w (j.succAbove k) / cpLiftVec n i w j

private def piToComplexEuclidCLM (n : ℕ) : (Fin n → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap { toFun := WithLp.toLp 2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma cpComplexCoordChange_diff (n : ℕ) (i j : Fin (n + 1))
    {w : EuclideanSpace ℂ (Fin n)} (hw : cpLiftVec n i w j ≠ 0) :
    DifferentiableAt ℂ (cpComplexCoordChange n i j) w := by
  have hlift : ∀ m : Fin (n + 1), DifferentiableAt ℂ (fun z : EuclideanSpace ℂ (Fin n) ↦ cpLiftVec n i z m) w := fun m ↦
    i.succAboveCases (by simp [cpLiftVec])
      (fun a ↦ by simpa [cpLiftVec] using (EuclideanSpace.proj (𝕜 := ℂ) a).differentiableAt (x := w)) m
  have hdiv : ∀ k : Fin n,
      DifferentiableAt ℂ (fun z : EuclideanSpace ℂ (Fin n) ↦ cpLiftVec n i z (j.succAbove k) / cpLiftVec n i z j) w :=
    fun k ↦ by
      simp_rw [div_eq_mul_inv]
      exact (hlift (j.succAbove k)).mul ((differentiableAt_inv hw).comp w (hlift j))
  exact (piToComplexEuclidCLM n).differentiableAt.comp w (differentiableAt_pi.mpr hdiv)

lemma cpExtendCoordChange_eq_complex (n : ℕ) (i j : Fin (n + 1))
    {y : EuclideanSpace ℝ (Fin (2 * n))}
    (hy : y ∈ ((𝓡 (2 * n)).extendCoordChange (cpAffineChart n i) (cpAffineChart n j)).source) :
    cpLiftVec n i ((complexToRealEquiv n).symm y) j ≠ 0 ∧
      ((𝓡 (2 * n)).extendCoordChange (cpAffineChart n i) (cpAffineChart n j)) =ᶠ[𝓝 y]
        fun z ↦ complexToRealEquiv n (cpComplexCoordChange n i j ((complexToRealEquiv n).symm z)) := by
  have hsrc_open : IsOpen ((𝓡 (2 * n)).extendCoordChange (cpAffineChart n i) (cpAffineChart n j)).source := by
    have : ((𝓡 (2 * n)).extendCoordChange (cpAffineChart n i) (cpAffineChart n j)).source =
        (cpAffineChart n i).target ∩ (cpAffineChart n i).symm ⁻¹' (cpAffineChart n j).source := by
      ext z; simp [ModelWithCorners.extendCoordChange]
    rw [this]
    exact (cpAffineChart n i).continuousOn_symm.isOpen_inter_preimage
      (cpAffineChart n i).open_target (cpAffineChart n j).open_source
  have hne : ∀ z ∈ ((𝓡 (2 * n)).extendCoordChange (cpAffineChart n i) (cpAffineChart n j)).source,
      cpLiftVec n i ((complexToRealEquiv n).symm z) j ≠ 0 := fun z hz ↦ by
    have hz' : cpChartInvFun n i z ∈ cpChartSource n j := by
      simpa [ModelWithCorners.extendCoordChange, cpAffineChart] using hz
    exact right_ne_zero_of_mul (show ((‖cpLiftVec n i ((complexToRealEquiv n).symm z)‖⁻¹ : ℝ) : ℂ) *
      cpLiftVec n i ((complexToRealEquiv n).symm z) j ≠ 0 from hz')
  refine ⟨hne y hy, Filter.eventually_of_mem (hsrc_open.mem_nhds hy) fun z _ ↦ ?_⟩
  change complexToRealEquiv n (WithLp.toLp 2 fun k : Fin n ↦
      (cpNormLift n i ((complexToRealEquiv n).symm z)).1 (j.succAbove k) /
      (cpNormLift n i ((complexToRealEquiv n).symm z)).1 j) = _
  congr 1; apply PiLp.ext; intro k
  have hsc : ((‖cpLiftVec n i ((complexToRealEquiv n).symm z)‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (cpLiftVec_ne_zero n i _)))
  exact mul_div_mul_left _ _ hsc

private lemma cpCoordChange_fderiv_conj (n : ℕ) (i j : Fin (n + 1))
    {y : EuclideanSpace ℝ (Fin (2 * n))}
    (hy : y ∈ ((𝓡 (2 * n)).extendCoordChange (cpAffineChart n i) (cpAffineChart n j)).source) :
    ∃ L : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n),
      (fderivWithin ℝ ((𝓡 (2 * n)).extendCoordChange (cpAffineChart n i) (cpAffineChart n j))
        (Set.range (𝓡 (2 * n))) y).det = (L.toLinearEquiv.restrictScalars ℝ).toLinearMap.det := by
  let τij := (𝓡 (2 * n)).extendCoordChange (cpAffineChart n i) (cpAffineChart n j)
  let τji := (𝓡 (2 * n)).extendCoordChange (cpAffineChart n j) (cpAffineChart n i)
  have hty : τij y ∈ τji.source := by
    have hy1 : y ∈ (cpAffineChart n i).target := by simpa [τij, ModelWithCorners.extendCoordChange] using hy.1
    have hy2 : (cpAffineChart n i).symm y ∈ (cpAffineChart n j).source := by
      simpa [τij, ModelWithCorners.extendCoordChange] using hy.2
    refine ⟨by simpa [τij, ModelWithCorners.extendCoordChange] using (cpAffineChart n j).map_source hy2, ?_⟩
    simpa [τij, ModelWithCorners.extendCoordChange, (cpAffineChart n j).left_inv hy2] using
      (cpAffineChart n i).map_target hy1
  obtain ⟨hw1, hev1⟩ := cpExtendCoordChange_eq_complex n i j hy
  obtain ⟨hw2, hev2⟩ := cpExtendCoordChange_eq_complex n j i hty
  let w₁ := (complexToRealEquiv n).symm y
  let w₂ := cpComplexCoordChange n i j w₁
  have hw2_eq : (complexToRealEquiv n).symm (τij y) = w₂ := by
    rw [hev1.self_of_nhds, LinearIsometryEquiv.symm_apply_apply]
  have hd1 : HasFDerivAt (cpComplexCoordChange n i j) (fderiv ℂ (cpComplexCoordChange n i j) w₁) w₁ :=
    (cpComplexCoordChange_diff n i j hw1).hasFDerivAt
  have hd2 : HasFDerivAt (cpComplexCoordChange n j i) (fderiv ℂ (cpComplexCoordChange n j i) w₂) w₂ :=
    (cpComplexCoordChange_diff n j i (hw2_eq ▸ hw2)).hasFDerivAt
  let e := (complexToRealEquiv n).toContinuousLinearEquiv
  have hev1' : τij =ᶠ[𝓝 y] e ∘ cpComplexCoordChange n i j ∘ e.symm := hev1
  have hev2' : τji =ᶠ[𝓝 (τij y)] e ∘ cpComplexCoordChange n j i ∘ e.symm := hev2
  have hd_τij : HasFDerivAt τij (e.toContinuousLinearMap.comp
      ((fderiv ℂ (cpComplexCoordChange n i j) w₁).restrictScalars ℝ |>.comp e.symm.toContinuousLinearMap)) y :=
    ((e.hasFDerivAt.comp y ((hd1.restrictScalars ℝ).comp y e.symm.hasFDerivAt))).congr_of_eventuallyEq hev1'
  have hd2' : HasFDerivAt (cpComplexCoordChange n j i) (fderiv ℂ (cpComplexCoordChange n j i) w₂) (e.symm (τij y)) :=
    hw2_eq.symm ▸ hd2
  have hd_τji : HasFDerivAt τji (e.toContinuousLinearMap.comp
      ((fderiv ℂ (cpComplexCoordChange n j i) w₂).restrictScalars ℝ |>.comp e.symm.toContinuousLinearMap)) (τij y) :=
    ((e.hasFDerivAt.comp (τij y) ((hd2'.restrictScalars ℝ).comp (τij y) e.symm.hasFDerivAt))).congr_of_eventuallyEq hev2'
  have hcomp_id1 : τji ∘ τij =ᶠ[𝓝 y] id := by
    have hopen : IsOpen τij.source := by
      have : τij.source = (cpAffineChart n i).target ∩ (cpAffineChart n i).symm ⁻¹' (cpAffineChart n j).source := by
        ext z; simp [τij, ModelWithCorners.extendCoordChange]
      rw [this]
      exact (cpAffineChart n i).continuousOn_symm.isOpen_inter_preimage
        (cpAffineChart n i).open_target (cpAffineChart n j).open_source
    filter_upwards [hopen.mem_nhds hy] with z hz
    have hz1 : z ∈ (cpAffineChart n i).target := by simpa [τij, ModelWithCorners.extendCoordChange] using hz.1
    have hz2 : (cpAffineChart n i).symm z ∈ (cpAffineChart n j).source := by
      simpa [τij, ModelWithCorners.extendCoordChange] using hz.2
    change (cpAffineChart n i) ((cpAffineChart n j).symm ((cpAffineChart n j) ((cpAffineChart n i).symm z))) = z
    rw [(cpAffineChart n j).left_inv hz2, (cpAffineChart n i).right_inv hz1]
  have hcomp_id2 : τij ∘ τji =ᶠ[𝓝 (τij y)] id := by
    have hopen : IsOpen τji.source := by
      have : τji.source = (cpAffineChart n j).target ∩ (cpAffineChart n j).symm ⁻¹' (cpAffineChart n i).source := by
        ext z; simp [τji, ModelWithCorners.extendCoordChange]
      rw [this]
      exact (cpAffineChart n j).continuousOn_symm.isOpen_inter_preimage
        (cpAffineChart n j).open_target (cpAffineChart n i).open_source
    filter_upwards [hopen.mem_nhds hty] with z hz
    have hz1 : z ∈ (cpAffineChart n j).target := by simpa [τji, ModelWithCorners.extendCoordChange] using hz.1
    have hz2 : (cpAffineChart n j).symm z ∈ (cpAffineChart n i).source := by
      simpa [τji, ModelWithCorners.extendCoordChange] using hz.2
    change (cpAffineChart n j) ((cpAffineChart n i).symm ((cpAffineChart n i) ((cpAffineChart n j).symm z))) = z
    rw [(cpAffineChart n i).left_inv hz2, (cpAffineChart n j).right_inv hz1]
  have hRL1 := ((hd_τji.comp y hd_τij).congr_of_eventuallyEq hcomp_id1.symm).unique (hasFDerivAt_id y)
  have hd_τij' : HasFDerivAt τij (e.toContinuousLinearMap.comp
      ((fderiv ℂ (cpComplexCoordChange n i j) w₁).restrictScalars ℝ |>.comp e.symm.toContinuousLinearMap))
      (τji (τij y)) := by
    have hy_eq : τji (τij y) = y := hcomp_id1.self_of_nhds
    rw [hy_eq]; exact hd_τij
  have hRL2 := ((hd_τij'.comp (τij y) hd_τji).congr_of_eventuallyEq hcomp_id2.symm).unique (hasFDerivAt_id (τij y))
  have hinv1 : (fderiv ℂ (cpComplexCoordChange n j i) w₂).comp (fderiv ℂ (cpComplexCoordChange n i j) w₁) =
      ContinuousLinearMap.id ℂ _ := ContinuousLinearMap.ext fun v ↦ by
    have hv := congrArg (fun f : _ →L[ℝ] _ ↦ e.symm (f (e v))) hRL1
    simpa [ContinuousLinearMap.comp_apply] using hv
  have hinv2 : (fderiv ℂ (cpComplexCoordChange n i j) w₁).comp (fderiv ℂ (cpComplexCoordChange n j i) w₂) =
      ContinuousLinearMap.id ℂ _ := ContinuousLinearMap.ext fun v ↦ by
    have hv := congrArg (fun f : _ →L[ℝ] _ ↦ e.symm (f (e v))) hRL2
    simpa [ContinuousLinearMap.comp_apply] using hv
  let L : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
    ContinuousLinearEquiv.equivOfInverse (fderiv ℂ (cpComplexCoordChange n i j) w₁)
      (fderiv ℂ (cpComplexCoordChange n j i) w₂)
      (fun v ↦ congrArg (· v) hinv1) (fun v ↦ congrArg (· v) hinv2)
  refine ⟨L, ?_⟩
  rw [ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ, hd_τij.fderiv]
  exact LinearMap.det_conj (L.toLinearEquiv.restrictScalars ℝ).toLinearMap e.toLinearEquiv

/-- Canonical complex orientation on `ℂℙ¹` (`sign = +1` on every affine chart). -/
def cpOrientedAtlas1 : OrientedAtlas (𝓡 2) (ComplexProjManifold 1) :=
  OrientedAtlas.ofPositive (cpAffineChart 1) (fun i ↦ ⟨i, rfl⟩) (cpAffineChart_exists_mem 1)
    fun i j y hy ↦ by
      obtain ⟨L, hL⟩ := cpCoordChange_fderiv_conj 1 i j hy
      rw [hL]; exact det_restrictScalars_pos_one L

/-- Canonical complex orientation on `ℂℙ²` (with `sign = -1` matching the complex orientation
`(x₀, y₀, x₁, y₁)` relative to the row-major `finProdFinEquiv` basis `(x₀, x₁, y₀, y₁)`). -/
def cpOrientedAtlas2 : OrientedAtlas (𝓡 4) (ComplexProjManifold 2) where
  ι := Fin 3
  chart := cpAffineChart 2
  mem_atlas i := ⟨i, rfl⟩
  covers := cpAffineChart_exists_mem 2
  sign := fun _ ↦ -1
  oriented i j y hy := by
    obtain ⟨L, hL⟩ := cpCoordChange_fderiv_conj 2 i j hy
    rw [hL]; simpa using det_restrictScalars_pos_two L

end CPOrientedAtlases

/-! ### 3. Single-Chart Integration Reduction -/

section SingleChartIntegration

/-- **Single-chart integration reduction:** on a compact oriented closed manifold `M`, if the
complement of chart `i₀` has measure zero inside every chart `O.chart j` and `η` is integrable on
`(O.chart i₀).target`, then `integralForm` reduces to `chartIntegral` in chart `i₀`. -/
theorem integralForm_eq_chartIntegral_of_ae_cover {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] [CompactSpace M] [T2Space M]
    (O : OrientedAtlas (𝓡 d) M) (i₀ : O.ι) (η : DiffForm (𝓡 d) M d)
    (hnull : ∀ j : O.ι, volume ((O.chart j).target \
      ((𝓡 d).extendCoordChange (O.chart j) (O.chart i₀)).source) = 0)
    (hint : IntegrableOn (fun z ↦ (formInChart (𝓡 d) η (O.chart i₀) z) (stdBasis d))
      (O.chart i₀).target volume) :
    integralForm (𝓡 d) (stdBasis d) O η =
      chartIntegral (𝓡 d) (stdBasis d) (O.chart i₀) (O.sign i₀) η := by
  let I := 𝓡 d; let b := stdBasis d
  let ρ := Classical.choose (exists_pou_subordinate I O)
  have hρ := Classical.choose_spec (exists_pou_subordinate I O)
  let S := (finite_nonempty_support_pou I O ρ).toFinset
  have hterm : ∀ j : O.ι,
      chartIntegral I b (O.chart j) (O.sign j) (DiffForm.smulFun (ρ j) η) =
      chartIntegral I b (O.chart i₀) (O.sign i₀) (DiffForm.smulFun (ρ j) η) := fun j ↦ by
    let e₁ := O.chart j; let e₂ := O.chart i₀; let τ := I.extendCoordChange e₁ e₂
    have he₁ := subset_maximalAtlas (I := I) (n := ∞) (O.mem_atlas j)
    have he₂ := subset_maximalAtlas (I := I) (n := ∞) (O.mem_atlas i₀)
    have htgt1 : (e₁.extend I).target = e₁.target := by ext y; simp [I]
    have hs_open : IsOpen τ.source := by
      have : τ.source = e₁.target ∩ e₁.symm ⁻¹' e₂.source := by ext y; simp [τ, I, ModelWithCorners.extendCoordChange]
      rw [this]; exact e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target e₂.open_source
    have h1 : ∫ y in (e₁.extend I).target, (formInChart I (DiffForm.smulFun (ρ j) η) e₁ y) b =
        ∫ y in τ.source, (formInChart I (DiffForm.smulFun (ρ j) η) e₁ y) b := by
      rw [htgt1]
      exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero e₁.open_target.measurableSet.nullMeasurableSet
        (fun y hy ↦ by simpa [τ, I, ModelWithCorners.extendCoordChange] using hy.1)
        (by
          show {y | y ∈ e₁.target \ τ.source → _} ∈ ae volume
          rw [mem_ae_iff]
          exact le_antisymm ((measure_mono fun y hy ↦ by
            by_contra hnot; exact hy (fun h ↦ False.elim (hnot h))).trans (le_of_eq (hnull j))) bot_le)
    have h2 : ∫ z in (e₂.extend I).target, (formInChart I (DiffForm.smulFun (ρ j) η) e₂ z) b =
        ∫ z in τ '' τ.source, (formInChart I (DiffForm.smulFun (ρ j) η) e₂ z) b := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (measurableSet_extend_target I (isClosed_range_euclidean d) e₂).nullMeasurableSet
        (by rintro _ ⟨y, hy, rfl⟩; exact (e₂.extend I).map_source hy.2) (Filter.Eventually.of_forall fun z hz ↦ ?_)
      have hnot : (e₂.extend I).symm z ∉ formTsupport I (DiffForm.smulFun (ρ j) η) := fun hmem ↦ by
        have hx1 : (e₂.extend I).symm z ∈ e₁.source := (formTsupport_smulFun_subset_tsupport I (ρ j) η).trans (hρ j) hmem
        have hx2 : (e₂.extend I).symm z ∈ e₂.source := by have := (e₂.extend I).map_target hz.1; rwa [e₂.extend_source] at this
        apply hz.2
        refine ⟨e₁.extend I ((e₂.extend I).symm z), ⟨(e₁.extend I).map_source (by rwa [e₁.extend_source]), ?_⟩, ?_⟩
        · change (e₁.extend I).symm (e₁.extend I ((e₂.extend I).symm z)) ∈ (e₂.extend I).source
          rw [(e₁.extend I).left_inv (by rwa [e₁.extend_source]), e₂.extend_source]; exact hx2
        · change e₂.extend I ((e₁.extend I).symm (e₁.extend I ((e₂.extend I).symm z))) = z
          rw [(e₁.extend I).left_inv (by rwa [e₁.extend_source]), (e₂.extend I).right_inv hz.1]
      change ((DiffForm.smulFun (ρ j) η ((e₂.extend I).symm z)).compContinuousLinearMap (chartTangentDeriv I e₂ z)) b = 0
      rw [eq_zero_of_notMem_formTsupport I hnot]; rfl
    have hderiv : ∀ y ∈ τ.source, HasFDerivWithinAt τ (fderivWithin ℝ τ (Set.range I) y) τ.source y := fun y hy ↦ by
      have hfd := ((I.contDiffOn_extendCoordChange he₁ he₂).differentiableOn (by simp) y hy).hasFDerivWithinAt
      have hrg : Set.range I = Set.univ := ModelWithCorners.Boundaryless.range_eq_univ
      rw [hrg, fderivWithin_univ, (hfd.hasFDerivAt (hs_open.mem_nhds hy)).fderiv]
      exact (hfd.hasFDerivAt (hs_open.mem_nhds hy)).hasFDerivWithinAt
    have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume hs_open.measurableSet hderiv τ.injOn
      (fun z ↦ (formInChart I (DiffForm.smulFun (ρ j) η) e₂ z) b)
    change ((O.sign j : ℤ) : ℝ) * ∫ y in (e₁.extend I).target, _ =
      ((O.sign i₀ : ℤ) : ℝ) * ∫ z in (e₂.extend I).target, _
    rw [h1, h2, hcov, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun hs_open.measurableSet fun y hy ↦ ?_
    have hpos := O.oriented j i₀ y hy
    have habs : |(fderivWithin ℝ τ (Set.range I) y).det| =
        (((O.sign j : ℤ) : ℝ) * ((O.sign i₀ : ℤ) : ℝ)) * (fderivWithin ℝ τ (Set.range I) y).det := by
      have ha := abs_of_pos hpos; rw [abs_mul] at ha
      have hu : |((O.sign j : ℤ) : ℝ) * ((O.sign i₀ : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (O.sign j) with hj | hj <;> rcases Int.units_eq_one_or (O.sign i₀) with hi | hi <;>
          simp [hj, hi]
      rwa [hu, one_mul] at ha
    have hpull : (formInChart I (DiffForm.smulFun (ρ j) η) e₁ y) b =
        (fderivWithin ℝ τ (Set.range I) y).det * (formInChart I (DiffForm.smulFun (ρ j) η) e₂ (τ y)) b := by
      rw [formInChart_eq_of_chartChange I _ he₁ he₂ hy]
      exact continuousAlternatingMap_comp_basis b _ _
    have hi_sq : ((O.sign i₀ : ℤ) : ℝ) * ((O.sign i₀ : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (O.sign i₀) with hi | hi <;> simp [hi]
    rw [smul_eq_mul, habs, hpull]
    calc ((O.sign j : ℤ) : ℝ) * ((fderivWithin ℝ τ (Set.range I) y).det * _)
        = ((O.sign j : ℤ) : ℝ) * (((O.sign i₀ : ℤ) : ℝ) * ((O.sign i₀ : ℤ) : ℝ)) *
            ((fderivWithin ℝ τ (Set.range I) y).det * _) := by rw [hi_sq, mul_one]
      _ = ((O.sign i₀ : ℤ) : ℝ) * ((((O.sign j : ℤ) : ℝ) * ((O.sign i₀ : ℤ) : ℝ)) *
            (fderivWithin ℝ τ (Set.range I) y).det * _) := by ring
  have hsum_pou : integralFormWithPOU I b O ρ η =
      ∑ j ∈ S, chartIntegral I b (O.chart j) (O.sign j) (DiffForm.smulFun (ρ j) η) :=
    finsum_eq_sum_of_support_subset _ fun j hj ↦ by
      rw [Finset.mem_coe, Finite.mem_toFinset]; by_contra hne; apply hj
      have h0 : DiffForm.smulFun (ρ j) η = 0 := by
        ext x v; have : ρ j x = 0 := by by_contra hx; exact hne ⟨x, hx⟩
        simp [DiffForm.smulFun, this]
      have h0_ev : ∀ y, (formInChart I (DiffForm.smulFun (ρ j) η) (O.chart j) y) b = 0 := fun y ↦ by rw [h0]; rfl
      simp [chartIntegral, h0_ev]
  change integralFormWithPOU I b O ρ η = _
  rw [hsum_pou, Finset.sum_congr rfl fun j _ ↦ hterm j]
  simp only [chartIntegral, ← Finset.mul_sum]; congr 1
  have htgt0 : ((O.chart i₀).extend I).target = (O.chart i₀).target := by ext y; simp [I]
  rw [htgt0]
  have hint_j : ∀ j ∈ S, IntegrableOn (fun z ↦ (formInChart I (DiffForm.smulFun (ρ j) η) (O.chart i₀) z) b)
      (O.chart i₀).target volume := fun j _ ↦ by
    have hmeas : AEStronglyMeasurable
        (fun z ↦ (formInChart I (DiffForm.smulFun (ρ j) η) (O.chart i₀) z) b)
        (volume.restrict (O.chart i₀).target) := by
      have hcont := (ContinuousAlternatingMap.apply ℝ _ ℝ b).continuous.comp_continuousOn
        ((DiffForm.smulFun (ρ j) η).smooth_in_chart (O.chart i₀) (O.mem_atlas i₀)).continuousOn
      rw [htgt0] at hcont
      exact hcont.aestronglyMeasurable (O.chart i₀).open_target.measurableSet
    refine hint.norm.mono' hmeas (Filter.Eventually.of_forall fun z ↦ ?_)
    have hle1 : |ρ j ((O.chart i₀).symm z)| ≤ 1 := by
      rw [abs_of_nonneg (ρ.nonneg j _)]; exact ρ.le_one j _
    change ‖ρ j ((O.chart i₀).symm z) * (formInChart I η (O.chart i₀) z) b‖ ≤ ‖(formInChart I η (O.chart i₀) z) b‖
    rw [norm_mul, Real.norm_eq_abs]; nlinarith [norm_nonneg ((formInChart I η (O.chart i₀) z) b)]
  rw [← integral_finsetSum S hint_j]
  refine setIntegral_congr_fun (O.chart i₀).open_target.measurableSet fun z _ ↦ ?_
  have hsum : ∑ j ∈ S, ρ j ((O.chart i₀).symm z) = 1 := by
    rw [← finsum_eq_sum_of_support_subset _ fun j hj ↦ by rw [Finset.mem_coe, Finite.mem_toFinset]; exact ⟨_, hj⟩]
    exact ρ.sum_eq_one (mem_univ _)
  have heq : ∑ j ∈ S, (formInChart I (DiffForm.smulFun (ρ j) η) (O.chart i₀) z) b =
      (∑ j ∈ S, ρ j ((O.chart i₀).symm z)) * (formInChart I η (O.chart i₀) z) b := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ rfl
  rw [heq, hsum, one_mul]

/-- The hyperplane `ℂℙⁿ \ U_0` has Lebesgue measure zero inside every standard affine chart of `ℂℙⁿ`. -/
lemma volume_cpChartSource_diff_zero {n : ℕ} (hn : 0 < n) (j : Fin (n + 1)) :
    volume ((cpAffineChart n j).target \
      ((𝓡 (2 * n)).extendCoordChange (cpAffineChart n j) (cpAffineChart n 0)).source) = 0 := by
  by_cases hj0 : j = 0
  · subst hj0
    have hemp : (cpAffineChart n 0).target \
        ((𝓡 (2 * n)).extendCoordChange (cpAffineChart n 0) (cpAffineChart n 0)).source = ∅ := by
      ext y; simp [ModelWithCorners.extendCoordChange, cpAffineChart]
      exact (cpAffineChart n 0).map_target (mem_univ y)
    rw [hemp, measure_empty]
  · let idx0 : Fin (2 * n) := finProdFinEquiv ((0 : Fin 2), (⟨0, hn⟩ : Fin n))
    have hsub : (cpAffineChart n j).target \
        ((𝓡 (2 * n)).extendCoordChange (cpAffineChart n j) (cpAffineChart n 0)).source ⊆
        (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) idx0).toLinearMap : Set (EuclideanSpace ℝ (Fin (2 * n)))) := by
      intro y hy
      have h0 : cpLiftVec n j ((complexToRealEquiv n).symm y) 0 = 0 := by
        by_contra hne; apply hy.2
        simp only [ModelWithCorners.extendCoordChange, PartialEquiv.trans_source,
          PartialEquiv.symm_source, OpenPartialHomeomorph.extend_source,
          OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe,
          modelWithCornersSelf_coe_symm, mem_inter_iff, mem_preimage, mem_range]
        refine ⟨⟨by simp [cpAffineChart], ⟨y, rfl⟩⟩, ?_⟩
        change ((‖cpLiftVec n j ((complexToRealEquiv n).symm y)‖⁻¹ : ℝ) : ℂ) *
          cpLiftVec n j ((complexToRealEquiv n).symm y) 0 ≠ 0
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (cpLiftVec_ne_zero n j _)))) hne
      have hsucc : j.succAbove ⟨0, hn⟩ = 0 := by
        ext; simp [Fin.succAbove, Fin.lt_def, Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj0)]
      rw [← hsucc, cpLiftVec_apply_succAbove] at h0
      exact congrArg Complex.re h0
    refine le_antisymm ((measure_mono hsub).trans (le_of_eq (Measure.addHaar_submodule _ _ ?_))) bot_le
    intro htop
    have h1 : stdBasis (2 * n) idx0 ∈
        LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) idx0).toLinearMap := by
      rw [htop]; trivial
    simp [LinearMap.mem_ker, stdBasis_apply] at h1

end SingleChartIntegration

end SymmetryPhysics.Topology.GeometricBordism
