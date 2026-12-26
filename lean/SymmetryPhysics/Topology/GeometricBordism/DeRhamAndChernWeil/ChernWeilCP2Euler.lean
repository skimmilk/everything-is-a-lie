/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.ChernWeilGLIsomorphism
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.ChernWeilConnectionIndependence
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.FubiniStudyIntegrals
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.SmoothConnectionExistence

/-!
# Universal Chern–Weil First Pontryagin Evaluation on `ℂℙ²`

Constructs the smooth horizontal Euler lift `Tℂℙ² ⊕ ℂ ≃ 𝒪(-1)³` as an explicit smooth
`GL(6, ℝ)` bundle intertwiner (`GLBundleIntertwiner`) between `conn ⊕ flat(2)` and
`fubiniStudyConnection 2 ⊕ fubiniStudyConnection 2 ⊕ fubiniStudyConnection 2` for every
`conn : SmoothOrthogonalConnection 4 (ComplexProjManifold 2)`.

Combining `GL(6, ℝ)` gauge-invariance of the Chern–Weil first Pontryagin form with direct-sum
additivity, vanishing of the flat rank-2 factor, and `∫_{ℂℙ²} p₁(𝒪(-1)³) = 3` proves:

* `integralForm_cp2_firstPontryaginCurvatureForm`:
  `∫_{ℂℙ²} p₁(R_conn) = 3` for every `conn : SmoothOrthogonalConnection 4 (ComplexProjManifold 2)`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold Matrix
open SymmetryPhysics.Topology.GeometricBordism.ComplexProj
open scoped BigOperators Classical ContDiff Matrix InnerProductSpace

namespace SymmetryPhysics.Topology.GeometricBordism

/-- Standard affine chart open set `U_i = {z_i ≠ 0}` on `ComplexProjManifold n`,
definitionally equal to `(fubiniStudyAtlas n).U i`. -/
abbrev fsOpen (n : ℕ) (i : Fin (n + 1)) : Opens (ComplexProjManifold n) :=
  ⟨cpChartSource n i, isOpen_cpChartSource n i⟩

/-- Unit phase factor `P_{βα} / ‖P_{βα}‖` appearing in the Fubini–Study transition cocycle. -/
def fsPhaseOf (n : ℕ) (β α : Fin (n + 1)) (p : ComplexProjManifold n) : ℂ :=
  cpProjector n p β α / (‖cpProjector n p β α‖ : ℂ)

lemma fsPhaseOf_eq_of_proj {n : ℕ} {β α : Fin (n + 1)} {z : ComplexSphere n}
    (hα : z.1 α ≠ 0) (hβ : z.1 β ≠ 0) :
    fsPhaseOf n β α (cpProj n z) = (z.1 β / (‖z.1 β‖ : ℂ)) * star (z.1 α / (‖z.1 α‖ : ℂ)) := by
  have hP : cpProjector n (cpProj n z) β α = z.1 β * star (z.1 α) := rfl
  simp only [fsPhaseOf]
  rw [show ‖cpProjector n (cpProj n z) β α‖ = ‖z.1 β‖ * ‖z.1 α‖ by rw [hP, norm_mul, norm_star],
    hP, Complex.ofReal_mul, star_div₀, Complex.star_def, Complex.conj_ofReal]
  field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hβ), Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hα)]

/-- Continuous `ℝ`-linear equivalence `ℂ ≃L[ℝ] (Fin 2 → ℝ)` sending `z` to `![z.re, z.im]`. -/
def complexToReal2 : ℂ ≃L[ℝ] (Fin 2 → ℝ) where
  toFun z := ![z.re, z.im]
  invFun v := (v 0 : ℂ) + (v 1 : ℂ) * Complex.I
  map_add' z w := by ext i; fin_cases i <;> simp
  map_smul' r z := by ext i; fin_cases i <;> simp
  left_inv z := by apply Complex.ext <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  continuous_toFun := continuous_pi fun i ↦ by fin_cases i <;> [exact Complex.continuous_re; exact Complex.continuous_im]
  continuous_invFun := (Complex.continuous_ofReal.comp (continuous_apply (0 : Fin 2))).add
    ((Complex.continuous_ofReal.comp (continuous_apply (1 : Fin 2))).mul continuous_const)

private lemma contMDiff_complex_mul {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    {f g : M → ℂ} (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f) (hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ g) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p ↦ f p * g p) := by
  have hre := ((Complex.reCLM.contDiff.contMDiff.comp hf).mul (Complex.reCLM.contDiff.contMDiff.comp hg)).sub
    ((Complex.imCLM.contDiff.contMDiff.comp hf).mul (Complex.imCLM.contDiff.contMDiff.comp hg))
  have him := ((Complex.reCLM.contDiff.contMDiff.comp hf).mul (Complex.imCLM.contDiff.contMDiff.comp hg)).add
    ((Complex.imCLM.contDiff.contMDiff.comp hf).mul (Complex.reCLM.contDiff.contMDiff.comp hg))
  have h : (fun p ↦ f p * g p) = fun p ↦ Complex.ofRealCLM ((f p).re * (g p).re - (f p).im * (g p).im) +
      (ContinuousLinearMap.toSpanSingleton ℝ Complex.I) ((f p).re * (g p).im + (f p).im * (g p).re) :=
    funext fun p ↦ by apply Complex.ext <;> simp [Complex.real_smul]
  rw [h]
  exact (Complex.ofRealCLM.contDiff.contMDiff.comp hre).add ((ContinuousLinearMap.toSpanSingleton ℝ Complex.I).contDiff.contMDiff.comp him)

lemma fsAtlas_mulVec (n : ℕ) (β α : Fin (n + 1)) (x : ↥(fsOpen n α ⊓ fsOpen n β)) (w : Fin 2 → ℝ) :
    (matEval ((fubiniStudyAtlas n).g β α) x).mulVec w = complexToReal2 (fsPhaseOf n β α x.1 * complexToReal2.symm w) := by
  have hw : complexToReal2.symm w = (w 0 : ℂ) + (w 1 : ℂ) * Complex.I := rfl
  rw [hw]; ext i; fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, matEval, Matrix.of_apply, Fin.zero_eta, Fin.isValue,
      complexToReal2, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero]
    change (fsPhaseOf n β α x.1).re * w 0 + -(fsPhaseOf n β α x.1).im * w 1 = (fsPhaseOf n β α x.1 * ((w 0 : ℂ) + (w 1 : ℂ) * Complex.I)).re
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im]; ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, matEval, Matrix.of_apply, Fin.mk_one, Fin.isValue,
      complexToReal2, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_one, Matrix.cons_val_zero]
    change (fsPhaseOf n β α x.1).im * w 0 + (fsPhaseOf n β α x.1).re * w 1 = (fsPhaseOf n β α x.1 * ((w 0 : ℂ) + (w 1 : ℂ) * Complex.I)).im
    simp only [Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im]; ring

private lemma contMDiff_cpAffineChart_sub2 (i : Fin 3) :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (fun p : ↥(fsOpen 2 i) ↦ cpAffineChart 2 i p.1) := fun p ↦
  ((contMDiffOn_of_mem_maximalAtlas (I := 𝓡 4) (n := ∞)
    (subset_maximalAtlas (⟨i, rfl⟩ : cpAffineChart 2 i ∈ atlas _ (ComplexProjManifold 2)))).contMDiffAt
    ((cpAffineChart 2 i).open_source.mem_nhds p.2)).comp p (contMDiff_opensVal _ p)

private def cp2Sec (i : Fin 3) (p : ↥(fsOpen 2 i)) : ComplexSphere 2 :=
  cpNormLift 2 i ((complexToRealEquiv 2).symm (cpAffineChart 2 i p.1))

private lemma cp2Sec_proj (i : Fin 3) (p : ↥(fsOpen 2 i)) : cpProj 2 (cp2Sec i p) = p.1 :=
  (cpAffineChart 2 i).left_inv p.2

private lemma cp2Sec_apply_i_pos (i : Fin 3) (p : ↥(fsOpen 2 i)) :
    (cp2Sec i p).1 i = ((Real.sqrt (fsDenom 2 (cpAffineChart 2 i p.1)))⁻¹ : ℝ) := by
  have hsq : ‖cpLiftVec 2 i ((complexToRealEquiv 2).symm (cpAffineChart 2 i p.1))‖ = Real.sqrt (fsDenom 2 (cpAffineChart 2 i p.1)) := by
    have h1 : ‖cpLiftVec 2 i ((complexToRealEquiv 2).symm (cpAffineChart 2 i p.1))‖ ^ 2 = fsDenom 2 (cpAffineChart 2 i p.1) := by
      rw [EuclideanSpace.norm_sq_eq, i.sum_univ_succAbove, cpLiftVec_apply_self, norm_one, one_pow]; congr 1
      rw [show ∑ k : Fin 2, ‖cpLiftVec 2 i ((complexToRealEquiv 2).symm (cpAffineChart 2 i p.1)) (i.succAbove k)‖ ^ 2 =
          ‖(complexToRealEquiv 2).symm (cpAffineChart 2 i p.1)‖ ^ 2 by
        rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun k _ ↦ by rw [cpLiftVec_apply_succAbove],
        LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun idx _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [← h1, Real.sqrt_sq (norm_nonneg _)]
  simp only [cp2Sec, cpNormLift, PiLp.smul_apply, cpLiftVec_apply_self, smul_eq_mul, mul_one, hsq]

private lemma contMDiff_cp2Sec_entry (i a : Fin 3) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p : ↥(fsOpen 2 i) ↦ (cp2Sec i p).1 a) := by
  have hden : ContDiff ℝ ∞ (fsDenom 2) := contDiff_const.add (ContDiff.sum fun idx _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) idx).contDiff).pow 2)
  have hrt : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (fun p : ↥(fsOpen 2 i) ↦ Real.sqrt (fsDenom 2 (cpAffineChart 2 i p.1))) := fun p ↦
    (Real.contDiffAt_sqrt (fsDenom_pos 2 _).ne').contMDiffAt.comp p ((hden.contMDiff.comp (contMDiff_cpAffineChart_sub2 i)) p)
  have hsqrt : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (fun p : ↥(fsOpen 2 i) ↦ (Real.sqrt (fsDenom 2 (cpAffineChart 2 i p.1)))⁻¹) := fun p ↦
    (contDiffAt_inv ℝ (Real.sqrt_pos.mpr (fsDenom_pos 2 _)).ne').contMDiffAt.comp p (hrt p)
  have hlift : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p : ↥(fsOpen 2 i) ↦ cpLiftVec 2 i ((complexToRealEquiv 2).symm (cpAffineChart 2 i p.1)) a) :=
    i.succAboveCases (by simpa [cpLiftVec_apply_self] using contMDiff_const) (fun k ↦ by
      have h : (fun p : ↥(fsOpen 2 i) ↦ cpLiftVec 2 i ((complexToRealEquiv 2).symm (cpAffineChart 2 i p.1)) (i.succAbove k)) =
          (((EuclideanSpace.proj (𝕜 := ℂ) k).restrictScalars ℝ).comp (complexToRealEquiv 2).symm.toContinuousLinearEquiv.toContinuousLinearMap) ∘
            (fun p ↦ cpAffineChart 2 i p.1) := funext fun p ↦ cpLiftVec_apply_succAbove 2 i _ k
      rw [h]; exact (ContinuousLinearMap.contDiff _).contMDiff.comp (contMDiff_cpAffineChart_sub2 i)) a
  have hEq : (fun p : ↥(fsOpen 2 i) ↦ (cp2Sec i p).1 a) =
      fun p ↦ Complex.ofRealCLM ((Real.sqrt (fsDenom 2 (cpAffineChart 2 i p.1)))⁻¹) *
        cpLiftVec 2 i ((complexToRealEquiv 2).symm (cpAffineChart 2 i p.1)) a := funext fun p ↦ by
    have hsc : ((‖cpLiftVec 2 i ((complexToRealEquiv 2).symm (cpAffineChart 2 i p.1))‖⁻¹ : ℝ) : ℂ) =
        ((Real.sqrt (fsDenom 2 (cpAffineChart 2 i p.1)))⁻¹ : ℝ) := by
      have := cp2Sec_apply_i_pos i p; simpa only [cp2Sec, cpNormLift, PiLp.smul_apply, cpLiftVec_apply_self, smul_eq_mul, mul_one] using this
    change ((‖cpLiftVec 2 i _‖⁻¹ : ℝ) : ℂ) * cpLiftVec 2 i _ a = _; rw [hsc]; rfl
  rw [hEq]; exact contMDiff_complex_mul (Complex.ofRealCLM.contDiff.contMDiff.comp hsqrt) hlift

private def cp2HorVec (i : Fin 3) (p : ↥(fsOpen 2 i)) (u : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℂ (Fin 3) :=
  let z := cp2Sec i p
  let V : EuclideanSpace ℂ (Fin 3) := z.1 i • WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) i 0 fun k ↦ ((complexToRealEquiv 2).symm u) k)
  V - ⟪z.1, V⟫_ℂ • z.1

private lemma cp2HorVec_linear (i : Fin 3) (p : ↥(fsOpen 2 i)) (u : EuclideanSpace ℝ (Fin 4)) :
    cp2HorVec i p u = ∑ m : Fin 4, (u m) • cp2HorVec i p (stdBasis 4 m) := by
  let L : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℂ (Fin 3) :=
    { toFun := cp2HorVec i p
      map_add' := fun u₁ u₂ ↦ by
        dsimp only [cp2HorVec]
        have hV : (cp2Sec i p).1 i • WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) i 0 fun k ↦ ((complexToRealEquiv 2).symm (u₁ + u₂)) k) =
            (cp2Sec i p).1 i • WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) i 0 fun k ↦ ((complexToRealEquiv 2).symm u₁) k) +
            (cp2Sec i p).1 i • WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) i 0 fun k ↦ ((complexToRealEquiv 2).symm u₂) k) := by
          rw [map_add, ← smul_add]; congr 1; apply PiLp.ext; intro b; refine i.succAboveCases (by simp) (fun _ ↦ by simp) b
        rw [hV, inner_add_right, add_smul]; abel
      map_smul' := fun r u ↦ by
        dsimp only [cp2HorVec]
        have hV : (cp2Sec i p).1 i • WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) i 0 fun k ↦ ((complexToRealEquiv 2).symm (r • u)) k) =
            (r : ℂ) • ((cp2Sec i p).1 i • WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) i 0 fun k ↦ ((complexToRealEquiv 2).symm u) k)) := by
          rw [map_smul, smul_comm]; congr 1; apply PiLp.ext; intro b; refine i.succAboveCases (by simp) (fun _ ↦ by simp [Complex.real_smul]) b
        rw [hV, inner_smul_right, mul_smul, ← smul_sub]; rfl }
  have hu : u = ∑ m : Fin 4, (u m) • stdBasis 4 m := by ext m; simp [Finset.sum_apply, stdBasis_apply, Pi.single_apply]
  change L u = ∑ m : Fin 4, (u m) • L (stdBasis 4 m)
  conv_lhs => rw [hu]
  rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ map_smul L _ _

private lemma contMDiff_cp2HorVec_std (i a : Fin 3) (m : Fin 4) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p : ↥(fsOpen 2 i) ↦ cp2HorVec i p (stdBasis 4 m) a) := by
  let v0 : Fin 3 → ℂ := Fin.insertNth (α := fun _ ↦ ℂ) i 0 fun k ↦ ((complexToRealEquiv 2).symm (stdBasis 4 m)) k
  have hEq : (fun p : ↥(fsOpen 2 i) ↦ cp2HorVec i p (stdBasis 4 m) a) = fun p ↦ (cp2Sec i p).1 i * v0 a -
      (∑ b : Fin 3, ((cp2Sec i p).1 i * v0 b) * Complex.conjCLE ((cp2Sec i p).1 b)) * (cp2Sec i p).1 a :=
    funext fun p ↦ by simp only [cp2HorVec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, Complex.conjCLE_apply, v0]
  rw [hEq]
  exact (contMDiff_complex_mul (contMDiff_cp2Sec_entry i i) (contMDiff_const (c := v0 a))).sub
    (contMDiff_complex_mul (ContMDiff.sum fun b _ ↦ contMDiff_complex_mul
      (contMDiff_complex_mul (contMDiff_cp2Sec_entry i i) (contMDiff_const (c := v0 b)))
      (Complex.conjCLE.contDiff.contMDiff.comp (contMDiff_cp2Sec_entry i b))) (contMDiff_cp2Sec_entry i a))

/-- Smooth 1-form `v ↦ (star (H_i(p, v) a)).re` (for `c = 0`) or `.im` (for `c = 1`) on `U_i`. -/
private def cp2EulerTanForm (i a : Fin 3) (c : Fin 2) : DiffForm (𝓡 4) ↥(fsOpen 2 i) 1 :=
  ∑ m : Fin 4, DiffForm.smulFun
    ⟨fun p ↦ complexToReal2 (star (cp2HorVec i p (stdBasis 4 m) a)) c,
      ((ContinuousLinearMap.proj (R := ℝ) c).comp complexToReal2.toContinuousLinearMap).contDiff.contMDiff.comp
        (Complex.conjCLE.contDiff.contMDiff.comp (contMDiff_cp2HorVec_std i a m))⟩
    (pullbackForm (fun p : ↥(fsOpen 2 i) ↦ cpAffineChart 2 i p.1) (contMDiff_cpAffineChart_sub2 i) (coordOneForm m))

private lemma cp2EulerTanForm_apply (i a : Fin 3) (c : Fin 2) (p : ↥(fsOpen 2 i)) (v : TangentSpace (𝓡 4) p) :
    cp2EulerTanForm i a c p (fun _ ↦ v) = complexToReal2 (star (cp2HorVec i p (mfderiv (𝓡 4) (𝓡 4) (cpAffineChart 2 i) p.1 v) a)) c := by
  let dv : EuclideanSpace ℝ (Fin 4) := mfderiv (𝓡 4) (𝓡 4) (cpAffineChart 2 i) p.1 v
  let w : EuclideanSpace ℝ (Fin 4) := mfderiv (𝓡 4) (𝓡 4) (fun q : ↥(fsOpen 2 i) ↦ cpAffineChart 2 i q.1) p v
  have hmf : w = dv := by
    have hcomp := mfderiv_comp (I := 𝓡 4) (I' := 𝓡 4) (I'' := 𝓡 4) p
      (((contMDiffOn_of_mem_maximalAtlas (I := 𝓡 4) (n := ∞) (subset_maximalAtlas (⟨i, rfl⟩ : cpAffineChart 2 i ∈ atlas _ _))).contMDiffAt
        ((cpAffineChart 2 i).open_source.mem_nhds p.2)).mdifferentiableAt (by simp))
      ((contMDiff_opensVal _ p).mdifferentiableAt (by simp))
    have h1 := congrArg (fun L : _ →L[ℝ] _ ↦ L v) hcomp; simp only [mfderiv_opensVal] at h1; exact h1
  unfold cp2EulerTanForm
  rw [diffForm_sum_apply, cp2HorVec_linear i p dv,
    show (∑ m : Fin 4, dv m • cp2HorVec i p (stdBasis 4 m)) a = ∑ m : Fin 4, (dv m : ℂ) * cp2HorVec i p (stdBasis 4 m) a by
      simp [WithLp.ofLp_sum, Finset.sum_apply, Complex.real_smul], star_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  change complexToReal2 (star (cp2HorVec i p (stdBasis 4 m) a)) c * w m = complexToReal2 (star ((dv m : ℂ) * cp2HorVec i p (stdBasis 4 m) a)) c
  rw [hmf]
  conv_rhs => rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm, ← Complex.real_smul, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

private lemma cp2Sec_transition (j i : Fin 3) (x : ↥(fsOpen 2 i ⊓ fsOpen 2 j)) :
    (cp2Sec j ⟨x.1, x.2.2⟩).1 = star (fsPhaseOf 2 j i x.1) • (cp2Sec i ⟨x.1, x.2.1⟩).1 := by
  have hproj : cpProj 2 (cp2Sec i ⟨x.1, x.2.1⟩) = cpProj 2 (cp2Sec j ⟨x.1, x.2.2⟩) := (cp2Sec_proj i ⟨x.1, x.2.1⟩).trans (cp2Sec_proj j ⟨x.1, x.2.2⟩).symm
  obtain ⟨u, hu⟩ := cpProj_eq_iff.mp hproj
  have hzi : (cp2Sec i ⟨x.1, x.2.1⟩).1 i ≠ 0 := by rw [cp2Sec_apply_i_pos]; exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (fsDenom_pos 2 _)).ne')
  have hzj : (cp2Sec i ⟨x.1, x.2.1⟩).1 j ≠ 0 := by have hmem : cpProj 2 (cp2Sec i ⟨x.1, x.2.1⟩) ∈ cpChartSource 2 j := by { rw [cp2Sec_proj]; exact x.2.2 }; exact hmem
  have hphase : fsPhaseOf 2 j i x.1 = (cp2Sec i ⟨x.1, x.2.1⟩).1 j / (‖(cp2Sec i ⟨x.1, x.2.1⟩).1 j‖ : ℂ) := by
    conv_lhs => rw [← cp2Sec_proj i ⟨x.1, x.2.1⟩]
    rw [fsPhaseOf_eq_of_proj hzi hzj]
    have hpos : 0 < (Real.sqrt (fsDenom 2 (cpAffineChart 2 i x.1)))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (fsDenom_pos 2 _))
    rw [cp2Sec_apply_i_pos, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, div_self (Complex.ofReal_ne_zero.mpr hpos.ne'), star_one, mul_one]
  have hu_eq : (u : ℂ) = star (fsPhaseOf 2 j i x.1) := by
    have hj_eq := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v j) hu
    have hpos_j : 0 < (Real.sqrt (fsDenom 2 (cpAffineChart 2 j x.1)))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (fsDenom_pos 2 _))
    have hnorm : ‖(cp2Sec i ⟨x.1, x.2.1⟩).1 j‖ = (Real.sqrt (fsDenom 2 (cpAffineChart 2 j x.1)))⁻¹ := by
      have h1 := congrArg norm hj_eq
      rw [PiLp.smul_apply, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul, cp2Sec_apply_i_pos, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos_j] at h1; exact h1
    rw [hphase, star_div₀, Complex.star_def, Complex.conj_ofReal, hnorm]
    have h1 : (u : ℂ) * (cp2Sec i ⟨x.1, x.2.1⟩).1 j = ((Real.sqrt (fsDenom 2 (cpAffineChart 2 j x.1)))⁻¹ : ℝ) := by simpa [cp2Sec_apply_i_pos] using hj_eq
    have hsq : (cp2Sec i ⟨x.1, x.2.1⟩).1 j * star ((cp2Sec i ⟨x.1, x.2.1⟩).1 j) =
        (((Real.sqrt (fsDenom 2 (cpAffineChart 2 j x.1)))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (fsDenom 2 (cpAffineChart 2 j x.1)))⁻¹ : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj', hnorm, sq]
    apply mul_right_cancel₀ hzj
    calc (u : ℂ) * (cp2Sec i ⟨x.1, x.2.1⟩).1 j = ((Real.sqrt (fsDenom 2 (cpAffineChart 2 j x.1)))⁻¹ : ℝ) := h1
      _ = (starRingEnd ℂ ((cp2Sec i ⟨x.1, x.2.1⟩).1 j) / ((Real.sqrt (fsDenom 2 (cpAffineChart 2 j x.1)))⁻¹ : ℝ)) * (cp2Sec i ⟨x.1, x.2.1⟩).1 j := by
        rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ _), ← RCLike.star_def, hsq, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hpos_j.ne')]
  rw [← hu, hu_eq]

private lemma cp2HorVec_transition (j i : Fin 3) (x : ↥(fsOpen 2 i ⊓ fsOpen 2 j)) (v : TangentSpace (𝓡 4) x.1) :
    cp2HorVec j ⟨x.1, x.2.2⟩ (mfderiv (𝓡 4) (𝓡 4) (cpAffineChart 2 j) x.1 v) =
      star (fsPhaseOf 2 j i x.1) • cp2HorVec i ⟨x.1, x.2.1⟩ (mfderiv (𝓡 4) (𝓡 4) (cpAffineChart 2 i) x.1 v) := by
  let zi := cp2Sec i ⟨x.1, x.2.1⟩; let zj := cp2Sec j ⟨x.1, x.2.2⟩; let u := star (fsPhaseOf 2 j i x.1)
  have hzj : zj.1 = u • zi.1 := cp2Sec_transition j i x
  have hzi_i : zi.1 i ≠ 0 := by rw [cp2Sec_apply_i_pos]; exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (fsDenom_pos 2 _)).ne')
  have hzi_j : zi.1 j ≠ 0 := by have hmem : cpProj 2 zi ∈ cpChartSource 2 j := by { rw [cp2Sec_proj i ⟨x.1, x.2.1⟩]; exact x.2.2 }; exact hmem
  let wi := (complexToRealEquiv 2).symm (mfderiv (𝓡 4) (𝓡 4) (cpAffineChart 2 i) x.1 v)
  let wj := (complexToRealEquiv 2).symm (mfderiv (𝓡 4) (𝓡 4) (cpAffineChart 2 j) x.1 v)
  let L : Fin 3 → ℂ := Fin.insertNth (α := fun _ ↦ ℂ) i 0 fun k ↦ wi k
  have hwj : ∀ k : Fin 2, wj k = (zi.1 j / zi.1 i)⁻¹ * L (j.succAbove k) - (zi.1 (j.succAbove k) / zi.1 i) / (zi.1 j / zi.1 i) ^ 2 * L j := fun k ↦ by
    let ei := cpAffineChart 2 i; let ej := cpAffineChart 2 j; let y₀ := ei x.1
    have hy₀ : y₀ ∈ ((𝓡 4).extendCoordChange ei ej).source := by
      simp only [ModelWithCorners.extendCoordChange, PartialEquiv.trans_source, PartialEquiv.symm_source, OpenPartialHomeomorph.extend_source,
        OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, mem_inter_iff, mem_preimage, mem_range]
      exact ⟨⟨by simp [ei, cpAffineChart], ⟨y₀, rfl⟩⟩, by change ei.symm (ei x.1) ∈ cpChartSource 2 j; rw [ei.left_inv x.2.1]; exact x.2.2⟩
    obtain ⟨hvb, hev⟩ := cpExtendCoordChange_eq_complex 2 i j hy₀
    have hei_md : MDifferentiableAt (𝓡 4) (𝓡 4) ei x.1 :=
      ((contMDiffOn_of_mem_maximalAtlas (I := 𝓡 4) (n := ∞) (subset_maximalAtlas (⟨i, rfl⟩ : ei ∈ atlas _ (ComplexProjManifold 2)))).contMDiffAt
        (ei.open_source.mem_nhds x.2.1)).mdifferentiableAt (by simp)
    have hτ_open : IsOpen ((𝓡 4).extendCoordChange ei ej).source := by
      have : ((𝓡 4).extendCoordChange ei ej).source = ei.target ∩ ei.symm ⁻¹' ej.source := by ext z; simp [ModelWithCorners.extendCoordChange]
      rw [this]; exact ei.continuousOn_symm.isOpen_inter_preimage ei.open_target ej.open_source
    have hτ_diff : DifferentiableAt ℝ ((𝓡 4).extendCoordChange ei ej) y₀ :=
      (((𝓡 4).contDiffOn_extendCoordChange (n := ∞) (subset_maximalAtlas (⟨i, rfl⟩ : ei ∈ atlas _ (ComplexProjManifold 2)))
        (subset_maximalAtlas (⟨j, rfl⟩ : ej ∈ atlas _ (ComplexProjManifold 2)))).differentiableOn (by simp) y₀ hy₀).differentiableAt (hτ_open.mem_nhds hy₀)
    have hcomp_ej : (mfderiv (𝓡 4) (𝓡 4) ej x.1 v : EuclideanSpace ℝ (Fin 4)) = fderiv ℝ ((𝓡 4).extendCoordChange ei ej) y₀ (mfderiv (𝓡 4) (𝓡 4) ei x.1 v) := by
      have hloc : (((𝓡 4).extendCoordChange ei ej) ∘ ei) =ᶠ[𝓝 x.1] ej := Filter.eventually_of_mem (ei.open_source.mem_nhds x.2.1) fun q hq ↦ by
        change ej (ei.symm (ei q)) = ej q; rw [ei.left_inv hq]
      have h1 := congrArg (fun L : _ →L[ℝ] _ ↦ L v) (hloc.mfderiv_eq.symm.trans (mfderiv_comp x.1 hτ_diff.mdifferentiableAt hei_md))
      change (mfderiv (𝓡 4) (𝓡 4) ej x.1) v = mfderiv (𝓡 4) (𝓡 4) ((𝓡 4).extendCoordChange ei ej) (ei x.1) (mfderiv (𝓡 4) (𝓡 4) ei x.1 v) at h1
      rw [mfderiv_eq_fderiv] at h1; exact h1
    let dv : EuclideanSpace ℝ (Fin 4) := mfderiv (𝓡 4) (𝓡 4) ei x.1 v
    let dLiftCLM : Fin 3 → (EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ) := fun a ↦
      (Fin.insertNth (α := fun _ ↦ EuclideanSpace ℂ (Fin 2) →L[ℝ] ℂ) i 0 (fun m ↦ (EuclideanSpace.proj (𝕜 := ℂ) m).restrictScalars ℝ) a).comp
        (complexToRealEquiv 2).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hlift_d : ∀ a : Fin 3, HasFDerivAt (fun q ↦ cpLiftVec 2 i ((complexToRealEquiv 2).symm q) a) (dLiftCLM a) y₀ := fun a ↦
      i.succAboveCases (by simp only [dLiftCLM, Fin.insertNth_apply_same, cpLiftVec_apply_self, ContinuousLinearMap.zero_comp]; exact hasFDerivAt_const 1 y₀)
        (fun m ↦ by simp only [dLiftCLM, Fin.insertNth_apply_succAbove, cpLiftVec_apply_succAbove]
                    exact (((EuclideanSpace.proj (𝕜 := ℂ) m).restrictScalars ℝ).comp (complexToRealEquiv 2).symm.toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt) a
    have hlift_ap : ∀ a : Fin 3, dLiftCLM a dv = L a := fun a ↦
      i.succAboveCases (by simp [dLiftCLM, L]) (fun m ↦ by simp [dLiftCLM, L, wi, dv, ei]; rfl) a
    have hlift_val : ∀ a : Fin 3, cpLiftVec 2 i ((complexToRealEquiv 2).symm y₀) a = zi.1 a / zi.1 i := fun a ↦ by
      have hsc : ((‖cpLiftVec 2 i ((complexToRealEquiv 2).symm y₀)‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (cpLiftVec_ne_zero 2 i _)))
      change cpLiftVec 2 i ((complexToRealEquiv 2).symm y₀) a =
        (((‖cpLiftVec 2 i ((complexToRealEquiv 2).symm y₀)‖⁻¹ : ℝ) : ℂ) * cpLiftVec 2 i ((complexToRealEquiv 2).symm y₀) a) /
        (((‖cpLiftVec 2 i ((complexToRealEquiv 2).symm y₀)‖⁻¹ : ℝ) : ℂ) * cpLiftVec 2 i ((complexToRealEquiv 2).symm y₀) i)
      rw [mul_div_mul_left _ _ hsc, cpLiftVec_apply_self, div_one]
    have hcomp_k : (fun q ↦ ((complexToRealEquiv 2).symm ((𝓡 4).extendCoordChange ei ej q)) k) =ᶠ[𝓝 y₀]
        fun q ↦ cpLiftVec 2 i ((complexToRealEquiv 2).symm q) (j.succAbove k) * (cpLiftVec 2 i ((complexToRealEquiv 2).symm q) j)⁻¹ := by
      filter_upwards [hev] with q hq; rw [hq, LinearIsometryEquiv.symm_apply_apply]; exact div_eq_mul_inv _ _
    have huq := congrArg (· dv)
      ((((EuclideanSpace.proj (𝕜 := ℂ) k).restrictScalars ℝ).hasFDerivAt.comp y₀
        ((complexToRealEquiv 2).symm.toContinuousLinearEquiv.hasFDerivAt.comp y₀ hτ_diff.hasFDerivAt)).unique
        (((hlift_d (j.succAbove k)).mul (((hasFDerivAt_inv hvb).restrictScalars ℝ).comp y₀ (hlift_d j))).congr_of_eventuallyEq hcomp_k))
    simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.smul_apply, hlift_ap, hlift_val, smul_eq_mul, Function.comp_apply] at huq
    change ((complexToRealEquiv 2).symm (fderiv ℝ ((𝓡 4).extendCoordChange ei ej) y₀ dv)) k =
      (zi.1 (j.succAbove k) / zi.1 i) * (L j * -((zi.1 j / zi.1 i) ^ 2)⁻¹) + (zi.1 j / zi.1 i)⁻¹ * L (j.succAbove k) at huq
    change ((complexToRealEquiv 2).symm (mfderiv (𝓡 4) (𝓡 4) ej x.1 v)) k = _; rw [hcomp_ej]
    change ((complexToRealEquiv 2).symm (fderiv ℝ ((𝓡 4).extendCoordChange ei ej) y₀ dv)) k = _
    rw [huq]; field_simp [div_ne_zero hzi_j hzi_i]; ring
  let Vi : EuclideanSpace ℂ (Fin 3) := zi.1 i • WithLp.toLp 2 L
  let Vj : EuclideanSpace ℂ (Fin 3) := zi.1 j • WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) j 0 fun k ↦ wj k)
  have hV_diff : Vj = Vi - (Vi j / zi.1 j) • zi.1 := by
    apply PiLp.ext; intro a; refine j.succAboveCases ?_ (fun k ↦ ?_) a
    · simp only [Vj, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Fin.insertNth_apply_same, mul_zero]; rw [div_mul_cancel₀ _ hzi_j, sub_self]
    · simp only [Vj, Vi, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Fin.insertNth_apply_succAbove, hwj k]; field_simp [hzi_i, hzi_j]
  have hnorm1 : ⟪zi.1, zi.1⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, norm_eq_of_mem_sphere zi]; norm_num
  have hsm_z : ∀ c : ℂ, ⟪zi.1, c • zi.1⟫_ℂ = c := fun c ↦ by rw [inner_smul_right, hnorm1, mul_one]
  have hu_star : star u * u = 1 := by
    have hn : ‖fsPhaseOf 2 j i x.1‖ = 1 := by
      rw [← cp2Sec_proj i ⟨x.1, x.2.1⟩, fsPhaseOf_eq_of_proj hzi_i hzi_j, norm_mul, norm_star, norm_div, norm_div,
        Complex.norm_real, Complex.norm_real, norm_norm, norm_norm, div_self (norm_ne_zero_iff.mpr hzi_j), div_self (norm_ne_zero_iff.mpr hzi_i), mul_one]
    dsimp only [u]; rw [RCLike.star_def, mul_comm, Complex.mul_conj', Complex.norm_conj, hn]; simp
  change zj.1 j • WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) j 0 fun k ↦ wj k) -
      ⟪zj.1, zj.1 j • WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) j 0 fun k ↦ wj k)⟫_ℂ • zj.1 = u • (Vi - ⟪zi.1, Vi⟫_ℂ • zi.1)
  have hzjV : zj.1 j • WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) j 0 fun k ↦ wj k) = u • Vj := by rw [hzj, PiLp.smul_apply, smul_eq_mul, mul_smul]
  rw [hzjV, hzj, inner_smul_left, inner_smul_right, ← mul_assoc, ← RCLike.star_def, hu_star, one_mul,
    smul_comm (⟪zi.1, Vj⟫_ℂ) u zi.1, ← smul_sub, hV_diff, inner_sub_right, hsm_z, sub_smul]; congr 1; abel

private abbrev e42 : Fin 4 ⊕ Fin 2 ≃ Fin 6 := finSumFinEquiv

private def eulerRowDecode : Fin 6 → Fin 3 × Fin 2
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 0) | 3 => (1, 1) | 4 => (2, 0) | 5 => (2, 1)

private def eulerRowEncode : Fin 3 → Fin 2 → Fin 6
  | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 2 | 1, 1 => 3 | 2, 0 => 4 | 2, 1 => 5

private lemma eulerRowDecode_encode (a : Fin 3) (c : Fin 2) : eulerRowDecode (eulerRowEncode a c) = (a, c) := by
  fin_cases a <;> fin_cases c <;> rfl

private abbrev cp2EulerConn₁ (conn : SmoothOrthogonalConnection 4 (ComplexProjManifold 2)) :
    SmoothOrthogonalBundleConnection (𝓡 4) (ComplexProjManifold 2) 6 :=
  directSumConnection conn.toBundleConnection (flatTrivialConnection (𝓡 4) (ComplexProjManifold 2) 2)

private abbrev cp2EulerConn₂ : SmoothOrthogonalBundleConnection (𝓡 4) (ComplexProjManifold 2) 6 :=
  directSumConnection (fubiniStudyConnection 2) (directSumConnection (fubiniStudyConnection 2) (fubiniStudyConnection 2))

private def cp2IdxOf (β : cp2EulerConn₂.atlas.ι) : Fin 3 → Fin 3
  | 0 => β.1 | 1 => β.2.1 | 2 => β.2.2

private lemma cp2IdxOf_mem (β : cp2EulerConn₂.atlas.ι) (x : ComplexProjManifold 2)
    (hx : x ∈ cp2EulerConn₂.atlas.U β) (a : Fin 3) : x ∈ fsOpen 2 (cp2IdxOf β a) := by
  fin_cases a <;> [exact hx.1; exact hx.2.1; exact hx.2.2]

private def cp2EulerMat (conn : SmoothOrthogonalConnection 4 (ComplexProjManifold 2))
    (α : (cp2EulerConn₁ conn).atlas.ι) (β : cp2EulerConn₂.atlas.ι) :
    MatSmoothFun (𝓡 4) ↥((cp2EulerConn₁ conn).atlas.U α ⊓ cp2EulerConn₂.atlas.U β) 6 := fun r k ↦
  let a := (eulerRowDecode r).1; let c := (eulerRowDecode r).2; let ia := cp2IdxOf β a
  match e42.symm k with
  | Sum.inl j =>
    ⟨fun x ↦ cp2EulerTanForm ia a c ⟨x.1, cp2IdxOf_mem β x.1 x.2.2 a⟩ (fun _ ↦ conn.dualFrame α.1 ⟨x.1, x.2.1.1⟩ j),
      (contMDiff_eval_oneForm_dualFrame conn α.1 (fsOpen 2 ia) (cp2EulerTanForm ia a c) j).comp
        (f := fun x : ↥((cp2EulerConn₁ conn).atlas.U α ⊓ cp2EulerConn₂.atlas.U β) ↦
          (⟨x.1, x.2.1.1, cp2IdxOf_mem β x.1 x.2.2 a⟩ : ↥(conn.toBundleConnection.atlas.U α.1 ⊓ fsOpen 2 ia)))
        ((ContMDiff.subtypeVal_comp_iff _ _).mp (contMDiff_opensVal _))⟩
  | Sum.inr l =>
    ⟨fun x ↦ complexToReal2 (star ((if l = 0 then (1 : ℂ) else Complex.I) * (cp2Sec ia ⟨x.1, cp2IdxOf_mem β x.1 x.2.2 a⟩).1 a)) c,
      (((ContinuousLinearMap.proj (R := ℝ) c).comp complexToReal2.toContinuousLinearMap).contDiff.contMDiff.comp
        (Complex.conjCLE.contDiff.contMDiff.comp (contMDiff_complex_mul
          (contMDiff_const (c := if l = 0 then (1 : ℂ) else Complex.I)) (contMDiff_cp2Sec_entry ia a)))).comp
        (f := fun x : ↥((cp2EulerConn₁ conn).atlas.U α ⊓ cp2EulerConn₂.atlas.U β) ↦ (⟨x.1, cp2IdxOf_mem β x.1 x.2.2 a⟩ : ↥(fsOpen 2 ia)))
        ((ContMDiff.subtypeVal_comp_iff _ _).mp (contMDiff_opensVal _))⟩

private lemma cp2EulerMat_mulVec (conn : SmoothOrthogonalConnection 4 (ComplexProjManifold 2))
    (α : (cp2EulerConn₁ conn).atlas.ι) (β : cp2EulerConn₂.atlas.ι)
    (x : ↥((cp2EulerConn₁ conn).atlas.U α ⊓ cp2EulerConn₂.atlas.U β)) (w : Fin 6 → ℝ) (r : Fin 6) :
    let a := (eulerRowDecode r).1; let c := (eulerRowDecode r).2; let ia := cp2IdxOf β a
    let v : TangentSpace (𝓡 4) x.1 := ∑ j : Fin 4, w (e42 (Sum.inl j)) • conn.dualFrame α.1 ⟨x.1, x.2.1.1⟩ j
    let lam : ℂ := ⟨w (e42 (Sum.inr 0)), w (e42 (Sum.inr 1))⟩
    (matEval (cp2EulerMat conn α β) x).mulVec w r =
      complexToReal2 (star ((cp2HorVec ia ⟨x.1, cp2IdxOf_mem β x.1 x.2.2 a⟩
          (mfderiv (𝓡 4) (𝓡 4) (cpAffineChart 2 ia) x.1 v) + lam • (cp2Sec ia ⟨x.1, cp2IdxOf_mem β x.1 x.2.2 a⟩).1) a)) c := by
  rcases α with ⟨α₀, p⟩; rcases β with ⟨i0, i1, i2⟩
  let α : (cp2EulerConn₁ conn).atlas.ι := (α₀, p); let β : cp2EulerConn₂.atlas.ι := (i0, i1, i2)
  let a := (eulerRowDecode r).1; let c := (eulerRowDecode r).2; let ia := cp2IdxOf β a
  let xU : ↥(fsOpen 2 ia) := ⟨x.1, cp2IdxOf_mem β x.1 x.2.2 a⟩
  let v : TangentSpace (𝓡 4) x.1 := ∑ j : Fin 4, w (e42 (Sum.inl j)) • conn.dualFrame α₀ ⟨x.1, x.2.1.1⟩ j
  let lam : ℂ := ⟨w (e42 (Sum.inr 0)), w (e42 (Sum.inr 1))⟩
  dsimp only; rw [Matrix.mulVec, dotProduct, ← e42.sum_comp, Fintype.sum_sum_type]
  have hL : ∑ j : Fin 4, matEval (cp2EulerMat conn α β) x r (e42 (Sum.inl j)) * w (e42 (Sum.inl j)) =
      complexToReal2 (star (cp2HorVec ia xU (mfderiv (𝓡 4) (𝓡 4) (cpAffineChart 2 ia) x.1 v) a)) c := by
    have h1 : ∀ j : Fin 4, matEval (cp2EulerMat conn α β) x r (e42 (Sum.inl j)) * w (e42 (Sum.inl j)) =
        w (e42 (Sum.inl j)) * cp2EulerTanForm ia a c xU (fun _ ↦ conn.dualFrame α₀ ⟨x.1, x.2.1.1⟩ j) := fun j ↦ by
      simp only [matEval, Matrix.of_apply, cp2EulerMat, Equiv.symm_apply_apply]; exact mul_comm _ _
    rw [Finset.sum_congr rfl fun j _ ↦ h1 j]
    exact (oneForm_sum_smul' Finset.univ (cp2EulerTanForm ia a c xU) (fun j ↦ w (e42 (Sum.inl j)))
      (fun j ↦ conn.dualFrame α₀ ⟨x.1, x.2.1.1⟩ j)).symm.trans (cp2EulerTanForm_apply ia a c xU v)
  have hR : ∑ l : Fin 2, matEval (cp2EulerMat conn α β) x r (e42 (Sum.inr l)) * w (e42 (Sum.inr l)) =
      complexToReal2 (star (lam * (cp2Sec ia xU).1 a)) c := by
    rw [Fin.sum_univ_two]
    have h0 : matEval (cp2EulerMat conn α β) x r (e42 (Sum.inr 0)) * w (e42 (Sum.inr 0)) =
        complexToReal2 (star ((w (e42 (Sum.inr 0)) : ℂ) * ((1 : ℂ) * (cp2Sec ia xU).1 a))) c := by
      change complexToReal2 (star ((1 : ℂ) * (cp2Sec ia xU).1 a)) c * w (e42 (Sum.inr 0)) = _
      conv_rhs => rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm, ← Complex.real_smul, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      rfl
    have h1 : matEval (cp2EulerMat conn α β) x r (e42 (Sum.inr 1)) * w (e42 (Sum.inr 1)) =
        complexToReal2 (star ((w (e42 (Sum.inr 1)) : ℂ) * (Complex.I * (cp2Sec ia xU).1 a))) c := by
      change complexToReal2 (star (Complex.I * (cp2Sec ia xU).1 a)) c * w (e42 (Sum.inr 1)) = _
      conv_rhs => rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm, ← Complex.real_smul, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      rfl
    rw [h0, h1]
    have hlam : lam = (w (e42 (Sum.inr 0)) : ℂ) * 1 + (w (e42 (Sum.inr 1)) : ℂ) * Complex.I := by apply Complex.ext <;> simp [lam]
    conv_rhs => rw [hlam, add_mul, mul_assoc, mul_assoc, star_add, map_add, Pi.add_apply]
  change (∑ j : Fin 4, matEval (cp2EulerMat conn α β) x r (e42 (Sum.inl j)) * w (e42 (Sum.inl j))) +
      (∑ l : Fin 2, matEval (cp2EulerMat conn α β) x r (e42 (Sum.inr l)) * w (e42 (Sum.inr l))) = _
  rw [hL, hR]; change _ = complexToReal2 (star (cp2HorVec ia xU (mfderiv (𝓡 4) (𝓡 4) (cpAffineChart 2 ia) x.1 v) a + lam * (cp2Sec ia xU).1 a)) c
  rw [star_add, map_add, Pi.add_apply]

private lemma cp2HorVec_add_smul_eq_zero {j0 : Fin 3} {x0 : ↥(fsOpen 2 j0)} {v : TangentSpace (𝓡 4) x0.1} {lam : ℂ}
    (hW0 : cp2HorVec j0 x0 (mfderiv (𝓡 4) (𝓡 4) (cpAffineChart 2 j0) x0.1 v) + lam • (cp2Sec j0 x0).1 = 0) : v = 0 ∧ lam = 0 := by
  have hnorm1 : ⟪(cp2Sec j0 x0).1, (cp2Sec j0 x0).1⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, norm_eq_of_mem_sphere (cp2Sec j0 x0)]; norm_num
  have hhor_orth : ⟪(cp2Sec j0 x0).1, cp2HorVec j0 x0 (mfderiv (𝓡 4) (𝓡 4) (cpAffineChart 2 j0) x0.1 v)⟫_ℂ = 0 := by
    let V : EuclideanSpace ℂ (Fin 3) := (cp2Sec j0 x0).1 j0 • WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) j0 0
      fun k ↦ ((complexToRealEquiv 2).symm (mfderiv (𝓡 4) (𝓡 4) (cpAffineChart 2 j0) x0.1 v)) k)
    change ⟪(cp2Sec j0 x0).1, V - ⟪(cp2Sec j0 x0).1, V⟫_ℂ • (cp2Sec j0 x0).1⟫_ℂ = 0
    rw [inner_sub_right, inner_smul_right (y := (cp2Sec j0 x0).1), hnorm1, mul_one, sub_self]
  have hlam0 : lam = 0 := by
    have h1 := congrArg (⟪(cp2Sec j0 x0).1, ·⟫_ℂ) hW0
    rw [inner_add_right, hhor_orth, zero_add, inner_smul_right, hnorm1, mul_one, inner_zero_right] at h1; exact h1
  rw [hlam0, zero_smul, add_zero] at hW0
  have hzi0 : (cp2Sec j0 x0).1 j0 ≠ 0 := by rw [cp2Sec_apply_i_pos]; exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (fsDenom_pos 2 _)).ne')
  have hdv0 : mfderiv (𝓡 4) (𝓡 4) (cpAffineChart 2 j0) x0.1 v = 0 := by
    let dv : EuclideanSpace ℝ (Fin 4) := mfderiv (𝓡 4) (𝓡 4) (cpAffineChart 2 j0) x0.1 v
    change dv = 0; apply (complexToRealEquiv 2).symm.injective; rw [map_zero]; apply PiLp.ext; intro k
    have hi := congrArg (fun U : EuclideanSpace ℂ (Fin 3) ↦ U j0) hW0
    have hk := congrArg (fun U : EuclideanSpace ℂ (Fin 3) ↦ U (j0.succAbove k)) hW0
    simp only [cp2HorVec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.insertNth_apply_same, mul_zero, zero_sub, neg_eq_zero, PiLp.zero_apply] at hi
    simp only [cp2HorVec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.insertNth_apply_succAbove, PiLp.zero_apply] at hk
    rw [(mul_eq_zero.mp hi).resolve_right hzi0, zero_mul, sub_zero] at hk; exact (mul_eq_zero.mp hk).resolve_left hzi0
  refine ⟨?_, hlam0⟩
  let ei := cpAffineChart 2 j0
  have hmd1 : MDifferentiableAt (𝓡 4) (𝓡 4) ei x0.1 :=
    ((contMDiffOn_of_mem_maximalAtlas (I := 𝓡 4) (n := ∞) (subset_maximalAtlas (⟨j0, rfl⟩ : ei ∈ atlas _ (ComplexProjManifold 2)))).contMDiffAt
      (ei.open_source.mem_nhds x0.2)).mdifferentiableAt (by simp)
  have hmd2 : MDifferentiableAt (𝓡 4) (𝓡 4) ei.symm (ei x0.1) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 4) (n := ∞) (subset_maximalAtlas (⟨j0, rfl⟩ : ei ∈ atlas _ (ComplexProjManifold 2)))).contMDiffAt
      (ei.open_target.mem_nhds (mem_univ _))).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp x0.1 hmd2 hmd1
  have hloc : (ei.symm ∘ ei) =ᶠ[𝓝 x0.1] id := Filter.eventually_of_mem (ei.open_source.mem_nhds x0.2) fun q hq ↦ ei.left_inv hq
  rw [hloc.mfderiv_eq, mfderiv_id] at hcomp
  have hv1 := congrArg (fun L : _ →L[ℝ] _ ↦ L v) hcomp
  change v = mfderiv (𝓡 4) (𝓡 4) ei.symm (ei x0.1) (mfderiv (𝓡 4) (𝓡 4) ei x0.1 v) at hv1
  exact hv1.trans (by rw [hdv0, map_zero]; rfl)

private lemma cp2EulerMat_det_ne_zero (conn : SmoothOrthogonalConnection 4 (ComplexProjManifold 2))
    (α : (cp2EulerConn₁ conn).atlas.ι) (β : cp2EulerConn₂.atlas.ι)
    (x : ↥((cp2EulerConn₁ conn).atlas.U α ⊓ cp2EulerConn₂.atlas.U β)) : (matEval (cp2EulerMat conn α β) x).det ≠ 0 := by
  rcases α with ⟨α₀, p⟩; rcases β with ⟨i0, i1, i2⟩; intro hdet0
  let α : (cp2EulerConn₁ conn).atlas.ι := (α₀, p); let β : cp2EulerConn₂.atlas.ι := (i0, i1, i2); let j0 : Fin 3 := i0
  obtain ⟨w, hw_ne, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0; apply hw_ne
  have hmul0 : ∀ r : Fin 6, (matEval (cp2EulerMat conn α β) x).mulVec w r = 0 := fun r ↦ congrFun hw r
  let x0 : ↥(fsOpen 2 j0) := ⟨x.1, x.2.2.1⟩
  let v : TangentSpace (𝓡 4) x.1 := ∑ j : Fin 4, w (e42 (Sum.inl j)) • conn.dualFrame α₀ ⟨x.1, x.2.1.1⟩ j
  let lam : ℂ := ⟨w (e42 (Sum.inr 0)), w (e42 (Sum.inr 1))⟩
  have hW0 : cp2HorVec j0 x0 (mfderiv (𝓡 4) (𝓡 4) (cpAffineChart 2 j0) x.1 v) + lam • (cp2Sec j0 x0).1 = 0 := by
    apply PiLp.ext; intro a
    have ha0 : (cp2HorVec (cp2IdxOf β a) ⟨x.1, cp2IdxOf_mem β x.1 x.2.2 a⟩ (mfderiv (𝓡 4) (𝓡 4) (cpAffineChart 2 (cp2IdxOf β a)) x.1 v) +
        lam • (cp2Sec (cp2IdxOf β a) ⟨x.1, cp2IdxOf_mem β x.1 x.2.2 a⟩).1) a = 0 := by
      have hc : ∀ c : Fin 2, complexToReal2 (star ((cp2HorVec (cp2IdxOf β a) ⟨x.1, cp2IdxOf_mem β x.1 x.2.2 a⟩
          (mfderiv (𝓡 4) (𝓡 4) (cpAffineChart 2 (cp2IdxOf β a)) x.1 v) + lam • (cp2Sec (cp2IdxOf β a) ⟨x.1, cp2IdxOf_mem β x.1 x.2.2 a⟩).1) a)) c = 0 := fun c ↦ by
        fin_cases a <;> fin_cases c
        · exact (cp2EulerMat_mulVec conn α β x w 0).symm.trans (hmul0 0)
        · exact (cp2EulerMat_mulVec conn α β x w 1).symm.trans (hmul0 1)
        · exact (cp2EulerMat_mulVec conn α β x w 2).symm.trans (hmul0 2)
        · exact (cp2EulerMat_mulVec conn α β x w 3).symm.trans (hmul0 3)
        · exact (cp2EulerMat_mulVec conn α β x w 4).symm.trans (hmul0 4)
        · exact (cp2EulerMat_mulVec conn α β x w 5).symm.trans (hmul0 5)
      exact star_eq_zero.mp ((complexToReal2.map_eq_zero_iff).mp (funext hc))
    rw [cp2HorVec_transition (cp2IdxOf β a) j0 ⟨x.1, x.2.2.1, cp2IdxOf_mem β x.1 x.2.2 a⟩ v,
      cp2Sec_transition (cp2IdxOf β a) j0 ⟨x.1, x.2.2.1, cp2IdxOf_mem β x.1 x.2.2 a⟩, smul_comm lam, ← smul_add, PiLp.smul_apply, smul_eq_mul] at ha0
    have hne : star (fsPhaseOf 2 (cp2IdxOf β a) j0 x.1) ≠ 0 := star_ne_zero.mpr <| by
      obtain ⟨z, hz⟩ : ∃ z, cpProj 2 z = x.1 := Quotient.mk_surjective x.1
      have h1 : z.1 j0 ≠ 0 := by have h := x.2.2.1; rwa [← hz] at h
      have h2 : z.1 (cp2IdxOf β a) ≠ 0 := by have h := cp2IdxOf_mem β x.1 x.2.2 a; rwa [← hz] at h
      rw [← hz, fsPhaseOf_eq_of_proj h1 h2]
      exact mul_ne_zero (div_ne_zero h2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h2)))
        (star_ne_zero.mpr (div_ne_zero h1 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h1))))
    exact (mul_eq_zero.mp ha0).resolve_left hne
  obtain ⟨hv0, hlam0⟩ := cp2HorVec_add_smul_eq_zero hW0
  funext k; obtain ⟨s, rfl⟩ := e42.surjective k
  cases s with
  | inl j =>
    have h0 : conn.coframe α₀ j ⟨x.1, x.2.1.1⟩ (fun _ ↦ v) = 0 := by rw [hv0]; exact ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 1) rfl
    have h1 := oneForm_sum_smul' Finset.univ (conn.coframe α₀ j ⟨x.1, x.2.1.1⟩) (fun l ↦ w (e42 (Sum.inl l))) (fun l ↦ conn.dualFrame α₀ ⟨x.1, x.2.1.1⟩ l)
    have h3 : ∑ l : Fin 4, w (e42 (Sum.inl l)) * (if j = l then (1 : ℝ) else 0) = 0 :=
      (Finset.sum_congr rfl fun l _ ↦ congrArg (w (e42 (Sum.inl l)) * ·) (conn.coframe_dualFrame α₀ ⟨x.1, x.2.1.1⟩ j l)).symm.trans (h1.symm.trans h0)
    simpa using h3
  | inr l => fin_cases l <;> [exact congrArg Complex.re hlam0; exact congrArg Complex.im hlam0]

private lemma finSumFin24_symm : ∀ i : Fin (2 + (2 + 2)), (finSumFinEquiv (m := 2) (n := 2 + 2)).symm i =
    match i with | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr 0 | 3 => Sum.inr 1 | 4 => Sum.inr 2 | 5 => Sum.inr 3 := by decide

private lemma finSumFin22_symm : ∀ i : Fin (2 + 2), (finSumFinEquiv (m := 2) (n := 2)).symm i =
    match i with | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr 0 | 3 => Sum.inr 1 := by decide

private lemma cp2EulerConn₂_g_mulVec (B₁ B₂ : cp2EulerConn₂.atlas.ι) (x : ComplexProjManifold 2)
    (hβ₁ : x ∈ cp2EulerConn₂.atlas.U B₁) (hβ₂ : x ∈ cp2EulerConn₂.atlas.U B₂) (q : Fin 6 → ℝ) (r : Fin 6) :
    (matEval (cp2EulerConn₂.atlas.g B₂ B₁) ⟨x, hβ₁, hβ₂⟩).mulVec q r =
      (matEval ((fubiniStudyAtlas 2).g (cp2IdxOf B₂ (eulerRowDecode r).1) (cp2IdxOf B₁ (eulerRowDecode r).1))
        ⟨x, cp2IdxOf_mem B₁ x hβ₁ (eulerRowDecode r).1, cp2IdxOf_mem B₂ x hβ₂ (eulerRowDecode r).1⟩).mulVec
        (fun c' ↦ q (eulerRowEncode (eulerRowDecode r).1 c')) (eulerRowDecode r).2 := by
  rcases B₁ with ⟨b₁0, b₁1, b₁2⟩; rcases B₂ with ⟨b₂0, b₂1, b₂2⟩
  fin_cases r <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Fin.sum_univ_two, matEval, Matrix.of_apply,
    cp2EulerConn₂, directSumConnection, directSumBundleAtlas, matBlockDiagFun, matPullbackFun,
    eulerRowDecode, eulerRowEncode, cp2IdxOf, finSumFin24_symm, finSumFin22_symm]
  · change ((fubiniStudyAtlas 2).g b₂0 b₁0 0 0) ⟨x, hβ₁.1, hβ₂.1⟩ * q 0 + ((fubiniStudyAtlas 2).g b₂0 b₁0 0 1) ⟨x, hβ₁.1, hβ₂.1⟩ * q 1 + 0 * q 2 + 0 * q 3 + 0 * q 4 + 0 * q 5 =
      ((fubiniStudyAtlas 2).g b₂0 b₁0 0 0) ⟨x, hβ₁.1, hβ₂.1⟩ * q 0 + ((fubiniStudyAtlas 2).g b₂0 b₁0 0 1) ⟨x, hβ₁.1, hβ₂.1⟩ * q 1; ring
  · change ((fubiniStudyAtlas 2).g b₂0 b₁0 1 0) ⟨x, hβ₁.1, hβ₂.1⟩ * q 0 + ((fubiniStudyAtlas 2).g b₂0 b₁0 1 1) ⟨x, hβ₁.1, hβ₂.1⟩ * q 1 + 0 * q 2 + 0 * q 3 + 0 * q 4 + 0 * q 5 =
      ((fubiniStudyAtlas 2).g b₂0 b₁0 1 0) ⟨x, hβ₁.1, hβ₂.1⟩ * q 0 + ((fubiniStudyAtlas 2).g b₂0 b₁0 1 1) ⟨x, hβ₁.1, hβ₂.1⟩ * q 1; ring
  · change 0 * q 0 + 0 * q 1 + ((fubiniStudyAtlas 2).g b₂1 b₁1 0 0) ⟨x, hβ₁.2.1, hβ₂.2.1⟩ * q 2 + ((fubiniStudyAtlas 2).g b₂1 b₁1 0 1) ⟨x, hβ₁.2.1, hβ₂.2.1⟩ * q 3 + 0 * q 4 + 0 * q 5 =
      ((fubiniStudyAtlas 2).g b₂1 b₁1 0 0) ⟨x, hβ₁.2.1, hβ₂.2.1⟩ * q 2 + ((fubiniStudyAtlas 2).g b₂1 b₁1 0 1) ⟨x, hβ₁.2.1, hβ₂.2.1⟩ * q 3; ring
  · change 0 * q 0 + 0 * q 1 + ((fubiniStudyAtlas 2).g b₂1 b₁1 1 0) ⟨x, hβ₁.2.1, hβ₂.2.1⟩ * q 2 + ((fubiniStudyAtlas 2).g b₂1 b₁1 1 1) ⟨x, hβ₁.2.1, hβ₂.2.1⟩ * q 3 + 0 * q 4 + 0 * q 5 =
      ((fubiniStudyAtlas 2).g b₂1 b₁1 1 0) ⟨x, hβ₁.2.1, hβ₂.2.1⟩ * q 2 + ((fubiniStudyAtlas 2).g b₂1 b₁1 1 1) ⟨x, hβ₁.2.1, hβ₂.2.1⟩ * q 3; ring
  · change 0 * q 0 + 0 * q 1 + 0 * q 2 + 0 * q 3 + ((fubiniStudyAtlas 2).g b₂2 b₁2 0 0) ⟨x, hβ₁.2.2, hβ₂.2.2⟩ * q 4 + ((fubiniStudyAtlas 2).g b₂2 b₁2 0 1) ⟨x, hβ₁.2.2, hβ₂.2.2⟩ * q 5 =
      ((fubiniStudyAtlas 2).g b₂2 b₁2 0 0) ⟨x, hβ₁.2.2, hβ₂.2.2⟩ * q 4 + ((fubiniStudyAtlas 2).g b₂2 b₁2 0 1) ⟨x, hβ₁.2.2, hβ₂.2.2⟩ * q 5; ring
  · change 0 * q 0 + 0 * q 1 + 0 * q 2 + 0 * q 3 + ((fubiniStudyAtlas 2).g b₂2 b₁2 1 0) ⟨x, hβ₁.2.2, hβ₂.2.2⟩ * q 4 + ((fubiniStudyAtlas 2).g b₂2 b₁2 1 1) ⟨x, hβ₁.2.2, hβ₂.2.2⟩ * q 5 =
      ((fubiniStudyAtlas 2).g b₂2 b₁2 1 0) ⟨x, hβ₁.2.2, hβ₂.2.2⟩ * q 4 + ((fubiniStudyAtlas 2).g b₂2 b₁2 1 1) ⟨x, hβ₁.2.2, hβ₂.2.2⟩ * q 5; ring

private def cp2EulerIntertwiner (conn : SmoothOrthogonalConnection 4 (ComplexProjManifold 2)) :
    GLBundleIntertwiner (cp2EulerConn₁ conn).atlas cp2EulerConn₂.atlas where
  P := cp2EulerMat conn
  Q α β := matSmoothInv (cp2EulerMat conn α β) (cp2EulerMat_det_ne_zero conn α β)
  inv_pair α β := matIsInvPair_matSmoothInv (cp2EulerMat conn α β) (cp2EulerMat_det_ne_zero conn α β)
  intertwine α₁ α₂ β₁ β₂ x hα₁ hα₂ hβ₁ hβ₂ := by
    rcases α₁ with ⟨α₁, p₁⟩; rcases α₂ with ⟨α₂, p₂⟩; rcases β₁ with ⟨b₁0, b₁1, b₁2⟩; rcases β₂ with ⟨b₂0, b₂1, b₂2⟩
    let A₁ : (cp2EulerConn₁ conn).atlas.ι := (α₁, p₁); let A₂ : (cp2EulerConn₁ conn).atlas.ι := (α₂, p₂)
    let B₁ : cp2EulerConn₂.atlas.ι := (b₁0, b₁1, b₁2); let B₂ : cp2EulerConn₂.atlas.ι := (b₂0, b₂1, b₂2)
    apply Matrix.ext_of_mulVec_single; intro k; let ek : Fin 6 → ℝ := Pi.single k 1
    change (matEval (cp2EulerMat conn A₂ B₂) ⟨x, hα₂, hβ₂⟩).mulVec ek =
      (matEval (cp2EulerConn₂.atlas.g B₂ B₁) ⟨x, hβ₁, hβ₂⟩ * matEval (cp2EulerMat conn A₁ B₁) ⟨x, hα₁, hβ₁⟩ *
        (matEval ((cp2EulerConn₁ conn).atlas.g A₂ A₁) ⟨x, hα₁, hα₂⟩)ᵀ).mulVec ek
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; funext r
    let a := (eulerRowDecode r).1; let c := (eulerRowDecode r).2
    let w₁ : Fin 6 → ℝ := (matEval ((cp2EulerConn₁ conn).atlas.g A₂ A₁) ⟨x, hα₁, hα₂⟩)ᵀ.mulVec ek
    have hw₁_at : ∀ i : Fin 6, w₁ i = matEval ((cp2EulerConn₁ conn).atlas.g A₂ A₁) ⟨x, hα₁, hα₂⟩ k i := fun i ↦ by simp [w₁, ek]
    let v₂ : TangentSpace (𝓡 4) x := ∑ j : Fin 4, ek (e42 (Sum.inl j)) • conn.dualFrame α₂ ⟨x, hα₂.1⟩ j
    let v₁ : TangentSpace (𝓡 4) x := ∑ j : Fin 4, w₁ (e42 (Sum.inl j)) • conn.dualFrame α₁ ⟨x, hα₁.1⟩ j
    have hv_eq : v₂ = v₁ := by
      dsimp only [v₂, v₁]; obtain ⟨s, rfl⟩ := e42.surjective k
      cases s with
      | inl j₀ =>
        simp only [ek, Pi.single_apply, e42.injective.eq_iff, Sum.inl.injEq, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [dualFrame_transition conn α₂ α₁ ⟨x, hα₁.1, hα₂.1⟩ j₀]
        refine Finset.sum_congr rfl fun l _ ↦ congrArg (· • _) ?_
        rw [hw₁_at]; simp [matEval, A₁, A₂, cp2EulerConn₁, directSumConnection, directSumBundleAtlas, matBlockDiagFun, matPullbackFun, e42]; rfl
      | inr l₀ =>
        have h0L : ∀ j : Fin 4, ek (e42 (Sum.inl j)) = 0 := fun j ↦ by simp [ek, e42.injective.eq_iff]
        have h0R : ∀ j : Fin 4, w₁ (e42 (Sum.inl j)) = 0 := fun j ↦ by
          rw [hw₁_at]; simp [matEval, A₁, A₂, cp2EulerConn₁, directSumConnection, directSumBundleAtlas, matBlockDiagFun, matPullbackFun, e42]; rfl
        simp [h0L, h0R]
    have hlam_eq : (⟨ek (e42 (Sum.inr 0)), ek (e42 (Sum.inr 1))⟩ : ℂ) = ⟨w₁ (e42 (Sum.inr 0)), w₁ (e42 (Sum.inr 1))⟩ := by
      have hl : ∀ l : Fin 2, ek (e42 (Sum.inr l)) = w₁ (e42 (Sum.inr l)) := fun l ↦ by
        rw [hw₁_at]; obtain ⟨s, rfl⟩ := e42.surjective k
        cases s with
        | inl j₀ => simp [ek, matEval, A₁, A₂, cp2EulerConn₁, directSumConnection, directSumBundleAtlas, matBlockDiagFun, matPullbackFun, e42]; rfl
        | inr l₀ =>
          simp only [ek, Pi.single_apply, e42.injective.eq_iff, Sum.inr.injEq, matEval, Matrix.of_apply, A₁, A₂, cp2EulerConn₁,
            directSumConnection, directSumBundleAtlas, matBlockDiagFun, matPullbackFun, e42, Equiv.symm_apply_apply]
          change (if l = l₀ then (1 : ℝ) else 0) = if l₀ = l then 1 else 0; simp [eq_comm]
      exact Complex.ext (hl 0) (hl 1)
    rw [cp2EulerMat_mulVec conn A₂ B₂ ⟨x, hα₂, hβ₂⟩ ek r]
    have hLHS_tr : (cp2HorVec (cp2IdxOf B₂ a) ⟨x, cp2IdxOf_mem B₂ x hβ₂ a⟩ (mfderiv (𝓡 4) (𝓡 4) (cpAffineChart 2 (cp2IdxOf B₂ a)) x v₂) +
        (⟨ek (e42 (Sum.inr 0)), ek (e42 (Sum.inr 1))⟩ : ℂ) • (cp2Sec (cp2IdxOf B₂ a) ⟨x, cp2IdxOf_mem B₂ x hβ₂ a⟩).1) a =
        star (fsPhaseOf 2 (cp2IdxOf B₂ a) (cp2IdxOf B₁ a) x) *
          (cp2HorVec (cp2IdxOf B₁ a) ⟨x, cp2IdxOf_mem B₁ x hβ₁ a⟩ (mfderiv (𝓡 4) (𝓡 4) (cpAffineChart 2 (cp2IdxOf B₁ a)) x v₁) +
            (⟨w₁ (e42 (Sum.inr 0)), w₁ (e42 (Sum.inr 1))⟩ : ℂ) • (cp2Sec (cp2IdxOf B₁ a) ⟨x, cp2IdxOf_mem B₁ x hβ₁ a⟩).1) a := by
      rw [hv_eq, hlam_eq, cp2HorVec_transition (cp2IdxOf B₂ a) (cp2IdxOf B₁ a) ⟨x, cp2IdxOf_mem B₁ x hβ₁ a, cp2IdxOf_mem B₂ x hβ₂ a⟩ v₁,
        cp2Sec_transition (cp2IdxOf B₂ a) (cp2IdxOf B₁ a) ⟨x, cp2IdxOf_mem B₁ x hβ₁ a, cp2IdxOf_mem B₂ x hβ₂ a⟩,
        smul_comm (⟨w₁ (e42 (Sum.inr 0)), w₁ (e42 (Sum.inr 1))⟩ : ℂ), ← smul_add]; rfl
    rw [hLHS_tr, star_mul, star_star, mul_comm]
    let q : Fin 2 → ℝ := fun c' ↦ (matEval (cp2EulerMat conn A₁ B₁) ⟨x, hα₁, hβ₁⟩ *ᵥ w₁) (eulerRowEncode a c')
    have hq : complexToReal2.symm q = star ((cp2HorVec (cp2IdxOf B₁ a) ⟨x, cp2IdxOf_mem B₁ x hβ₁ a⟩
        (mfderiv (𝓡 4) (𝓡 4) (cpAffineChart 2 (cp2IdxOf B₁ a)) x v₁) +
        (⟨w₁ (e42 (Sum.inr 0)), w₁ (e42 (Sum.inr 1))⟩ : ℂ) • (cp2Sec (cp2IdxOf B₁ a) ⟨x, cp2IdxOf_mem B₁ x hβ₁ a⟩).1) a) := by
      apply complexToReal2.injective; rw [ContinuousLinearEquiv.apply_symm_apply]; funext c'
      have hm := cp2EulerMat_mulVec conn A₁ B₁ ⟨x, hα₁, hβ₁⟩ w₁ (eulerRowEncode a c')
      dsimp only at hm; rw [eulerRowDecode_encode] at hm; exact hm
    have hfs := congrFun (fsAtlas_mulVec 2 (cp2IdxOf B₂ a) (cp2IdxOf B₁ a) ⟨x, cp2IdxOf_mem B₁ x hβ₁ a, cp2IdxOf_mem B₂ x hβ₂ a⟩ q) c
    have hLHS_eq : complexToReal2 (fsPhaseOf 2 (cp2IdxOf B₂ a) (cp2IdxOf B₁ a) x *
        star ((cp2HorVec (cp2IdxOf B₁ a) ⟨x, cp2IdxOf_mem B₁ x hβ₁ a⟩ (mfderiv (𝓡 4) (𝓡 4) (cpAffineChart 2 (cp2IdxOf B₁ a)) x v₁) +
          (⟨w₁ (e42 (Sum.inr 0)), w₁ (e42 (Sum.inr 1))⟩ : ℂ) • (cp2Sec (cp2IdxOf B₁ a) ⟨x, cp2IdxOf_mem B₁ x hβ₁ a⟩).1) a)) c =
        complexToReal2 (fsPhaseOf 2 (cp2IdxOf B₂ a) (cp2IdxOf B₁ a) x * complexToReal2.symm q) c := by rw [hq]
    exact hLHS_eq.trans (hfs.symm.trans (cp2EulerConn₂_g_mulVec B₁ B₂ x hβ₁ hβ₂ _ r).symm)

/-- **Universal Chern–Weil First Pontryagin Integral on `ℂℙ²`:**
for every smooth orthogonal connection `conn : SmoothOrthogonalConnection 4 (ComplexProjManifold 2)`,
`∫_{ℂℙ²} p₁(R_conn) = 3`. -/
theorem integralForm_cp2_firstPontryaginCurvatureForm
    (conn : SmoothOrthogonalConnection 4 (ComplexProjManifold 2)) :
    integralForm (𝓡 4) (stdBasis 4) cpOrientedAtlas2 (firstPontryaginCurvatureForm conn) = 3 := by
  have h1 := integralForm_firstPontryaginForm_eq_of_gl_intertwiner cpOrientedAtlas2
    (cp2EulerConn₁ conn) cp2EulerConn₂ (cp2EulerIntertwiner conn)
  have hC₁ : integralForm (𝓡 4) (stdBasis 4) cpOrientedAtlas2 (firstPontryaginForm (cp2EulerConn₁ conn)) =
      integralForm (𝓡 4) (stdBasis 4) cpOrientedAtlas2 (firstPontryaginCurvatureForm conn) := by
    dsimp only [cp2EulerConn₁]; rw [firstPontryaginForm_directSum, firstPontryaginForm_flatTrivial, add_zero]; rfl
  rw [← hC₁, h1]; exact integralForm_cp2_three_fubiniStudy_p1

/-- Non-vacuous existence witness for `integralForm_cp2_firstPontryaginCurvatureForm`. -/
example : ∃ conn : SmoothOrthogonalConnection 4 (ComplexProjManifold 2),
    integralForm (𝓡 4) (stdBasis 4) cpOrientedAtlas2 (firstPontryaginCurvatureForm conn) = 3 :=
  let ⟨conn⟩ := exists_smoothOrthogonalConnection 4 (ComplexProjManifold 2)
  ⟨conn, integralForm_cp2_firstPontryaginCurvatureForm conn⟩

end SymmetryPhysics.Topology.GeometricBordism
