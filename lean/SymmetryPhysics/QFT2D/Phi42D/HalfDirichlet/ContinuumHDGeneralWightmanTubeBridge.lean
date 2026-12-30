/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDGeneralWightmanSymmetry

/-!
# Interacting 2-Point Tube Factorization for Arbitrary `PosTestFnR2`

Connects the unconditional interacting 2-point Wightman spectral measure
`dirHDWightmanMeasure2 hm hlam` (`m > 0, lam ≥ 0`) directly to `dirHDTwoPointTube` for EVERY
pair `f, g : PosTestFnR2` (with NO radial symmetry assumption):
`dirHDTwoPointTube hm hlam f g w = ∫ coneExpKernel w z * star (euclidLF f.fn z) * euclidLF g.fn z ∂ν_W`
for every `w ∈ closedEuclidTube2D`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

section WightmanTubeBridge

variable {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)

/-! ### 1. Arbitrary-`PosTestFnR2` 2-Point Tube Factorization -/

private lemma dirHDTwoPointTube_real_symm (f g : PosTestFnR2) {σ : ℝ} (hσ : 0 ≤ σ) :
    dirHDTwoPointTube hm hlam f g ((σ : ℂ), 0) = dirHDTwoPointTube hm hlam g f ((σ : ℂ), 0) := by
  let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
  have h0 : ((σ : ℂ), (0 : ℂ)) = ((σ : ℂ), ((0 : ℝ) : ℂ)) := by simp
  rw [h0, dirHDTwoPointTube_euclid_eq hm hlam f g hσ 0, dirHDTwoPointTube_euclid_eq hm hlam g f hσ 0]
  refine congrArg ((↑) : ℝ → ℂ) ?_
  have h1 := dirHDInfSchwinger_reflect1 hMB ![f.fn.reflect1, ((g.translateSpace 0).translateTime σ hσ).fn]
  have h2 := phi4R2HDSchwinger_translate hm hlam (σ, 0) 2
    ![f.fn, ((g.translateSpace 0).translateTime σ hσ).fn.reflect1]
  have h3 := phi4R2HDSchwinger_perm hm hlam (Equiv.swap (0 : Fin 2) 1)
    ![((g.translateSpace 0).translateTime σ hσ).fn.reflect1.translate (σ, 0), f.fn.translate (σ, 0)]
  unfold phi4R2HDSchwinger at h2 h3 ⊢
  rw [← h1]
  have heq1 : (fun i : Fin 2 => (![f.fn.reflect1, ((g.translateSpace 0).translateTime σ hσ).fn] i).reflect1) =
      ![f.fn, ((g.translateSpace 0).translateTime σ hσ).fn.reflect1] := by
    funext i; fin_cases i <;> simp [TestFnR2.reflect1_reflect1]
  rw [heq1, ← h2]
  have heq2 : (fun i : Fin 2 => (![f.fn, ((g.translateSpace 0).translateTime σ hσ).fn.reflect1] i).translate (σ, 0)) =
      ![((g.translateSpace 0).translateTime σ hσ).fn.reflect1.translate (σ, 0), f.fn.translate (σ, 0)] ∘
        Equiv.swap 0 1 := by
    funext i; fin_cases i <;> rfl
  rw [heq2, h3]; congr 1; funext i; fin_cases i
  · ext x; simp [PosTestFnR2.translateTime, PosTestFnR2.translateSpace]
  · ext x; simp [PosTestFnR2.translateTime, PosTestFnR2.translateSpace]

private lemma dirHDTwoPointTube_real_pol (f g : PosTestFnR2) {σ : ℝ} (hσ : 0 ≤ σ) :
    let p_add : PosTestFnR2 := ⟨f.fn + g.fn, fun x hx => by simp [f.posSupp x hx, g.posSupp x hx]⟩
    let p_sub : PosTestFnR2 := ⟨f.fn - g.fn, fun x hx => by simp [f.posSupp x hx, g.posSupp x hx]⟩
    dirHDTwoPointTube hm hlam f g ((σ : ℂ), 0) =
      (4 : ℂ)⁻¹ * (dirHDTwoPointTube hm hlam p_add p_add ((σ : ℂ), 0) -
        dirHDTwoPointTube hm hlam p_sub p_sub ((σ : ℂ), 0)) := by
  intro p_add p_sub
  let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
  have hadd_mk : dirHDOSMkC m hm lam hlam hMB (Finsupp.single [p_add] 1) =
      dirHDOSMkC m hm lam hlam hMB (Finsupp.single [f] 1) +
      dirHDOSMkC m hm lam hlam hMB (Finsupp.single [g] 1) := by
    have h := dirHDOSMkC_posTestFnFinSum hMB (Finset.univ : Finset (Fin 2)) (fun _ => 1) ![f, g]
    have hfn : posTestFnFinSum (Finset.univ : Finset (Fin 2)) (fun _ => 1) ![f, g] = p_add := by
      ext x; simp [posTestFnFinSum, p_add, Fin.sum_univ_two]
    rw [hfn, Fin.sum_univ_two] at h; simpa using h
  have hsub_mk : dirHDOSMkC m hm lam hlam hMB (Finsupp.single [p_sub] 1) =
      dirHDOSMkC m hm lam hlam hMB (Finsupp.single [f] 1) -
      dirHDOSMkC m hm lam hlam hMB (Finsupp.single [g] 1) := by
    have h := dirHDOSMkC_posTestFnFinSum hMB (Finset.univ : Finset (Fin 2)) ![1, -1] ![f, g]
    have hfn : posTestFnFinSum (Finset.univ : Finset (Fin 2)) ![1, -1] ![f, g] = p_sub := by
      ext x; simp [posTestFnFinSum, p_sub, Fin.sum_univ_two, sub_eq_add_neg]
    rw [hfn, Fin.sum_univ_two] at h; simpa [sub_eq_add_neg] using h
  have hw0 : ((σ : ℂ), (0 : ℂ)) ∈ closedEuclidTube2D := by simpa [closedEuclidTube2D] using hσ
  set T := dirHDConeClosedC hMB ((σ : ℂ), 0) hw0
  set uf := dirHDOSMkC m hm lam hlam hMB (Finsupp.single [f] 1)
  set ug := dirHDOSMkC m hm lam hlam hMB (Finsupp.single [g] 1)
  have hev (u v : PosTestFnR2) : dirHDTwoPointTube hm hlam u v ((σ : ℂ), 0) =
      ⟪dirHDOSMkC m hm lam hlam hMB (Finsupp.single [u] 1),
        T (dirHDOSMkC m hm lam hlam hMB (Finsupp.single [v] 1))⟫_ℂ :=
    (dirHDConeClosedC_inner hMB hw0 _ _).symm
  have hsym : ⟪uf, T ug⟫_ℂ = ⟪ug, T uf⟫_ℂ :=
    (hev f g).symm.trans ((dirHDTwoPointTube_real_symm hm hlam f g hσ).trans (hev g f))
  have hpol_gen {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (L : E →L[ℂ] E)
      (x y : E) (hs : ⟪x, L y⟫_ℂ = ⟪y, L x⟫_ℂ) :
      ⟪x, L y⟫_ℂ = (4 : ℂ)⁻¹ * (⟪x + y, L (x + y)⟫_ℂ - ⟪x - y, L (x - y)⟫_ℂ) := by
    rw [map_add, map_sub, inner_add_left, inner_add_right, inner_add_right,
      inner_sub_left, inner_sub_right, inner_sub_right, hs]; ring
  have hp1 : dirHDTwoPointTube hm hlam p_add p_add ((σ : ℂ), 0) = ⟪uf + ug, T (uf + ug)⟫_ℂ := by
    have := hev p_add p_add; rwa [hadd_mk] at this
  have hp2 : dirHDTwoPointTube hm hlam p_sub p_sub ((σ : ℂ), 0) = ⟪uf - ug, T (uf - ug)⟫_ℂ := by
    have := hev p_sub p_sub; rwa [hsub_mk] at this
  rw [hev f g, hp1, hp2]
  exact hpol_gen T uf ug hsym

private lemma dirHDTwoPointTube_diag_real_eq (h : PosTestFnR2) (σ : ℝ) :
    dirHDTwoPointTube hm hlam h h ((σ : ℂ), 0) =
      ∫ z, coneExpKernel ((σ : ℂ), 0) z * (‖euclidLF h.fn z‖ ^ 2 : ℂ)
        ∂(dirHDWightmanMeasure2 hm hlam) := by
  unfold dirHDTwoPointTube dirHDMultiCutTube
  have hm_h : Measurable (fun z : ℂ => ENNReal.ofReal (‖euclidLF h.fn z‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((continuous_euclidLF _).norm.pow 2).measurable
  rw [dirHDConeForm_self, dirHDDiagMeasure_posTestFn_eq hm hlam h,
    integral_withDensity_eq_integral_toReal_smul hm_h (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, Complex.ofReal_pow, mul_comm]

private lemma dirHDTwoPointTube_diag_real_integrable (h : PosTestFnR2) {σ : ℝ} (hσ : 0 ≤ σ) :
    Integrable (fun z : ℂ => coneExpKernel ((σ : ℂ), 0) z * (‖euclidLF h.fn z‖ ^ 2 : ℂ))
      (dirHDWightmanMeasure2 hm hlam) := by
  let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
  have hi := coneExpKernel_integrable hMB (w := ((σ : ℂ), 0)) (by simpa [closedEuclidTube2D] using hσ)
    (dirHDOSMkC m hm lam hlam hMB (Finsupp.single [h] 1))
  rw [dirHDDiagMeasure_posTestFn_eq hm hlam h] at hi
  have hm_h : Measurable (fun z : ℂ => ENNReal.ofReal (‖euclidLF h.fn z‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((continuous_euclidLF _).norm.pow 2).measurable
  have hwd := (integrable_withDensity_iff_integrable_smul₀' hm_h.aemeasurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hi
  exact hwd.congr (ae_of_all _ fun z => by
    dsimp only; rw [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, Complex.ofReal_pow, mul_comm])

private lemma dirHDTwoPointTube_cross_real_integrable (u v : PosTestFnR2) {σ : ℝ} (hσ : 0 ≤ σ) :
    Integrable (fun z : ℂ => coneExpKernel ((σ : ℂ), 0) z *
        starRingEnd ℂ (euclidLF u.fn z) * euclidLF v.fn z)
      (dirHDWightmanMeasure2 hm hlam) := by
  have hkc : Continuous (coneExpKernel ((σ : ℂ), 0)) :=
    Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp Complex.continuous_re)).add
        (continuous_const.mul (Complex.continuous_ofReal.comp Complex.continuous_im)))
  refine ((dirHDTwoPointTube_diag_real_integrable hm hlam u hσ).norm.add
      (dirHDTwoPointTube_diag_real_integrable hm hlam v hσ).norm).mono'
    ((hkc.mul (Complex.continuous_conj.comp (continuous_euclidLF u.fn))).mul
      (continuous_euclidLF v.fn)).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  dsimp only [Pi.add_apply]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj, norm_pow, norm_pow,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]
  set c := ‖coneExpKernel ((σ : ℂ), 0) z‖
  set x := ‖euclidLF u.fn z‖
  set y := ‖euclidLF v.fn z‖
  nlinarith [sq_nonneg (x - y), norm_nonneg (coneExpKernel ((σ : ℂ), 0) z)]

private lemma dirHDTwoPointTube_real_eq_wightmanMeasure2 (f g : PosTestFnR2) {σ : ℝ} (hσ : 0 ≤ σ) (a : ℝ) :
    dirHDTwoPointTube hm hlam f g ((σ : ℂ), (a : ℂ)) =
      ∫ z, coneExpKernel ((σ : ℂ), (a : ℂ)) z * starRingEnd ℂ (euclidLF f.fn z) * euclidLF g.fn z
        ∂(dirHDWightmanMeasure2 hm hlam) := by
  let ν := dirHDWightmanMeasure2 hm hlam
  let ga : PosTestFnR2 := g.translateSpace a
  have hshift_tube : dirHDTwoPointTube hm hlam f g ((σ : ℂ), (a : ℂ)) =
      dirHDTwoPointTube hm hlam f ga ((σ : ℂ), 0) := by
    have h0 : ((σ : ℂ), (0 : ℂ)) = ((σ : ℂ), ((0 : ℝ) : ℂ)) := by simp
    rw [h0, dirHDTwoPointTube_euclid_eq hm hlam f g hσ a, dirHDTwoPointTube_euclid_eq hm hlam f ga hσ 0]
    congr 1; congr 1; funext i; fin_cases i
    · rfl
    · ext x; simp [ga, PosTestFnR2.translateTime, PosTestFnR2.translateSpace]
  rw [hshift_tube]
  let p_add : PosTestFnR2 := ⟨f.fn + ga.fn, fun x hx => by simp [f.posSupp x hx, ga.posSupp x hx]⟩
  let p_sub : PosTestFnR2 := ⟨f.fn - ga.fn, fun x hx => by simp [f.posSupp x hx, ga.posSupp x hx]⟩
  have hpol := dirHDTwoPointTube_real_pol hm hlam f ga hσ
  rw [hpol, dirHDTwoPointTube_diag_real_eq hm hlam p_add σ, dirHDTwoPointTube_diag_real_eq hm hlam p_sub σ,
    ← integral_sub (dirHDTwoPointTube_diag_real_integrable hm hlam p_add hσ)
      (dirHDTwoPointTube_diag_real_integrable hm hlam p_sub hσ),
    ← integral_const_mul]
  have hlf_ga (z : ℂ) : euclidLF ga.fn z = Complex.exp (I * (a : ℂ) * (z.im : ℂ)) * euclidLF g.fn z := by
    unfold euclidLF
    rw [← (measurePreserving_add_right (volume : Measure (ℝ × ℝ)) (0, a)).integral_comp'
      (f := MeasurableEquiv.addRight (0, a)), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hx : (x.1 - 0, x.2 + a - a) = x := by ext <;> ring
    simp only [ga, PosTestFnR2.translateSpace, MeasurableEquiv.coe_addRight, TestFnR2.translate_toFun,
      Prod.fst_add, Prod.snd_add, add_zero]
    rw [hx]; unfold coneExpKernel; rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  have hlf_padd (z : ℂ) : euclidLF p_add.fn z = euclidLF f.fn z + euclidLF ga.fn z := by
    unfold euclidLF
    rw [← integral_add (integrable_euclidLF_integrand f.fn z) (integrable_euclidLF_integrand ga.fn z)]
    exact integral_congr_ae (ae_of_all _ fun x => by simp [p_add, add_mul])
  have hlf_psub (z : ℂ) : euclidLF p_sub.fn z = euclidLF f.fn z - euclidLF ga.fn z := by
    unfold euclidLF
    rw [← integral_sub (integrable_euclidLF_integrand f.fn z) (integrable_euclidLF_integrand ga.fn z)]
    exact integral_congr_ae (ae_of_all _ fun x => by simp [p_sub, sub_mul])
  have hconj_lf (h : TestFnR2) (z : ℂ) : euclidLF h (starRingEnd ℂ z) = starRingEnd ℂ (euclidLF h z) := by
    unfold euclidLF; rw [← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only; rw [map_mul, Complex.conj_ofReal, coneExpKernel_conj]
    congr 1; unfold coneExpKernel; congr 1
    simp only [Complex.conj_ofReal, Complex.conj_re, Complex.conj_im]; push_cast; ring
  have hint_cross := dirHDTwoPointTube_cross_real_integrable hm hlam f ga hσ
  have hint_cross2 := dirHDTwoPointTube_cross_real_integrable hm hlam ga f hσ
  have hswap_int : (∫ z, coneExpKernel ((σ : ℂ), 0) z * starRingEnd ℂ (euclidLF ga.fn z) * euclidLF f.fn z ∂ν) =
      ∫ z, coneExpKernel ((σ : ℂ), 0) z * starRingEnd ℂ (euclidLF f.fn z) * euclidLF ga.fn z ∂ν := by
    have hmap : ν.map (starRingEnd ℂ) = ν := dirHDWightmanMeasure2_map_conj hm hlam
    have hkc : Continuous (coneExpKernel ((σ : ℂ), 0)) :=
      Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp Complex.continuous_re)).add
          (continuous_const.mul (Complex.continuous_ofReal.comp Complex.continuous_im)))
    have hmeas_c2 : AEStronglyMeasurable (fun z : ℂ => coneExpKernel ((σ : ℂ), 0) z *
        starRingEnd ℂ (euclidLF ga.fn z) * euclidLF f.fn z) (ν.map (starRingEnd ℂ)) :=
      ((hkc.mul (Complex.continuous_conj.comp (continuous_euclidLF ga.fn))).mul
        (continuous_euclidLF f.fn)).aestronglyMeasurable
    conv_lhs => rw [← hmap]
    rw [integral_map Complex.continuous_conj.measurable.aemeasurable hmeas_c2]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only; rw [hconj_lf, hconj_lf, Complex.conj_conj]
    have hker0 : coneExpKernel ((σ : ℂ), 0) (starRingEnd ℂ z) = coneExpKernel ((σ : ℂ), 0) z := by
      unfold coneExpKernel; simp
    rw [hker0]; ring
  have hsplit_int : (∫ z, (4 : ℂ)⁻¹ * (coneExpKernel ((σ : ℂ), 0) z * (‖euclidLF p_add.fn z‖ ^ 2 : ℂ) -
        coneExpKernel ((σ : ℂ), 0) z * (‖euclidLF p_sub.fn z‖ ^ 2 : ℂ)) ∂ν) =
      (2 : ℂ)⁻¹ * ((∫ z, coneExpKernel ((σ : ℂ), 0) z * starRingEnd ℂ (euclidLF f.fn z) * euclidLF ga.fn z ∂ν) +
        (∫ z, coneExpKernel ((σ : ℂ), 0) z * starRingEnd ℂ (euclidLF ga.fn z) * euclidLF f.fn z ∂ν)) := by
    rw [← integral_add hint_cross hint_cross2, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    have hnorm2 (u : ℂ) : ((‖u‖ : ℂ) ^ 2) = starRingEnd ℂ u * u := (Complex.conj_mul' u).symm
    rw [hnorm2, hnorm2, hlf_padd, hlf_psub, map_add, map_sub]
    ring
  rw [hsplit_int, hswap_int]
  have h2 : (2 : ℂ)⁻¹ * ((∫ z, coneExpKernel ((σ : ℂ), 0) z * starRingEnd ℂ (euclidLF f.fn z) * euclidLF ga.fn z ∂ν) +
      ∫ z, coneExpKernel ((σ : ℂ), 0) z * starRingEnd ℂ (euclidLF f.fn z) * euclidLF ga.fn z ∂ν) =
      ∫ z, coneExpKernel ((σ : ℂ), 0) z * starRingEnd ℂ (euclidLF f.fn z) * euclidLF ga.fn z ∂ν := by ring
  rw [h2]; refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only; rw [hlf_ga]
  have hker : coneExpKernel ((σ : ℂ), 0) z * Complex.exp (I * (a : ℂ) * (z.im : ℂ)) =
      coneExpKernel ((σ : ℂ), (a : ℂ)) z := by
    unfold coneExpKernel; rw [← Complex.exp_add]; congr 1; ring
  linear_combination starRingEnd ℂ (euclidLF f.fn z) * euclidLF g.fn z * hker

/-- **Unconditional Exact 2-Point Tube Factorization for ALL `f, g : PosTestFnR2`** (NO radial
restriction):
`dirHDTwoPointTube hm hlam f g w = ∫ coneExpKernel w z * star (euclidLF f.fn z) * euclidLF g.fn z ∂ν_W`
for every `w ∈ closedEuclidTube2D`. -/
theorem dirHDTwoPointTube_eq_wightmanMeasure2 (f g : PosTestFnR2) {w : ℂ × ℂ}
    (hw : w ∈ closedEuclidTube2D) :
    dirHDTwoPointTube hm hlam f g w =
      ∫ z, coneExpKernel w z * starRingEnd ℂ (euclidLF f.fn z) * euclidLF g.fn z
        ∂(dirHDWightmanMeasure2 hm hlam) := by
  let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
  let ν := dirHDWightmanMeasure2 hm hlam
  have hreal_eq := fun {σ : ℝ} (hσ : 0 ≤ σ) (a : ℝ) =>
    dirHDTwoPointTube_real_eq_wightmanMeasure2 hm hlam f g hσ a
  let G (η : ℂ × ℂ) : ℂ := ∫ z, coneExpKernel η z * starRingEnd ℂ (euclidLF f.fn z) * euclidLF g.fn z ∂ν
  have hint_norm (h : PosTestFnR2) : Integrable (fun z : ℂ => ‖euclidLF h.fn z‖ ^ 2) ν := by
    have hfin := dirHDDiagMeasure_posTestFn_eq hm hlam h
    have htop : (ν.withDensity fun z => ENNReal.ofReal (‖euclidLF h.fn z‖ ^ 2)) Set.univ < ⊤ := by
      rw [← hfin]; exact measure_lt_top _ _
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at htop
    refine ⟨((continuous_euclidLF h.fn).norm.pow 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    exact (lintegral_congr fun z => Real.enorm_eq_ofReal (sq_nonneg _)).trans_lt htop
  have hint_prod : Integrable (fun z : ℂ => ‖starRingEnd ℂ (euclidLF f.fn z) * euclidLF g.fn z‖) ν :=
    ((hint_norm f).add (hint_norm g)).mono'
      ((Complex.continuous_conj.comp (continuous_euclidLF f.fn)).mul (continuous_euclidLF g.fn)).norm.aestronglyMeasurable
      (ae_of_all _ fun z => by
        dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_conj]
        nlinarith [sq_nonneg (‖euclidLF f.fn z‖ - ‖euclidLF g.fn z‖)])
  have hG_cont : ContinuousOn G closedEuclidTube2D := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_of_dominated (bound := fun z => ‖starRingEnd ℂ (euclidLF f.fn z) * euclidLF g.fn z‖)
      (fun η => (((by unfold coneExpKernel; fun_prop : Continuous fun z : ℂ => coneExpKernel η.1 z).mul
          (Complex.continuous_conj.comp (continuous_euclidLF f.fn))).mul
          (continuous_euclidLF g.fn)).aestronglyMeasurable)
      (fun η => (dirHDWightmanMeasure2_ae_cone hm hlam).mono fun z hz => by
        rw [mul_assoc, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (coneExpKernel_norm_le_one η.2 hz))
      hint_prod (ae_of_all _ fun z => by
        unfold coneExpKernel
        exact ((Complex.continuous_exp.comp
          (((continuous_fst.comp continuous_subtype_val).neg.mul continuous_const).add
            ((continuous_const.mul (continuous_snd.comp continuous_subtype_val)).mul continuous_const))).mul
          continuous_const).mul continuous_const)
  have hG_diff : DifferentiableOn ℂ G euclidTube2D := by
    let w_fg : ℂ → ℝ := fun z => ‖euclidLF f.fn z‖ ^ 2 + ‖euclidLF g.fn z‖ ^ 2
    let ν_fg : Measure ℂ := ν.withDensity fun z => ENNReal.ofReal (w_fg z)
    have hfin_fg : IsFiniteMeasure ν_fg := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hi := (hint_norm f).add (hint_norm g)
      have h1 := hi.2; rw [HasFiniteIntegral] at h1
      exact (lintegral_congr fun z => (Real.enorm_eq_ofReal (by dsimp only [w_fg]; positivity)).symm).trans_lt h1⟩
    let D : DirHDNPointSpectralData 1 :=
      { ν := ν_fg.map (fun z : ℂ => fun _ : Fin 1 => z)
        isFinite := Measure.isFiniteMeasure_map _ _
        coneSupp := by
          have hm1 : Measurable (fun z : ℂ => fun _ : Fin 1 => z) := measurable_pi_lambda _ fun _ => measurable_id
          have hms : MeasurableSet {p : Fin 1 → ℂ | ∀ k : Fin 1, |(p k).im| ≤ (p k).re} := by
            rw [show {p : Fin 1 → ℂ | ∀ k : Fin 1, |(p k).im| ≤ (p k).re} =
                ⋂ k : Fin 1, {p : Fin 1 → ℂ | |(p k).im| ≤ (p k).re} by ext; simp]
            exact MeasurableSet.iInter fun k => measurableSet_le
              ((Complex.continuous_im.comp (continuous_apply k)).abs.measurable)
              (Complex.continuous_re.comp (continuous_apply k)).measurable
          have hcone_fg : ∀ᵐ z ∂ν_fg, |z.im| ≤ z.re :=
            (withDensity_absolutelyContinuous _ _).ae_le (dirHDWightmanMeasure2_ae_cone hm hlam)
          exact (ae_map_iff hm1.aemeasurable hms).mpr (hcone_fg.mono fun z hz _ => hz)
        ρ := fun p => starRingEnd ℂ (euclidLF f.fn (p 0)) * euclidLF g.fn (p 0) / ((w_fg (p 0) : ℝ) : ℂ)
        ρ_meas := (((Complex.continuous_conj.comp (continuous_euclidLF f.fn)).comp (continuous_apply 0)).mul
          ((continuous_euclidLF g.fn).comp (continuous_apply 0))).measurable.div
            (Complex.continuous_ofReal.measurable.comp
              (((continuous_euclidLF f.fn).norm.pow 2).add ((continuous_euclidLF g.fn).norm.pow 2) |>.measurable.comp
                (measurable_pi_apply 0))) |>.aestronglyMeasurable
        ρ_bound := 1
        ρ_bound_nonneg := zero_le_one
        ρ_le := ae_of_all _ fun p => by
          by_cases h0 : w_fg (p 0) = 0
          · simp [h0]
          · have hpos : 0 < w_fg (p 0) := lt_of_le_of_ne (by dsimp only [w_fg]; positivity) (Ne.symm h0)
            rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hpos.le,
              div_le_one hpos]
            dsimp only [w_fg]; nlinarith [sq_nonneg (‖euclidLF f.fn (p 0)‖ - ‖euclidLF g.fn (p 0)‖)] }
    have hD_eq (η : ℂ × ℂ) : G η = dirHDNPointLaplaceTube D (fun _ => η) := by
      unfold dirHDNPointLaplaceTube D; dsimp only
      have hm1 : Measurable (fun z : ℂ => fun _ : Fin 1 => z) := measurable_pi_lambda _ fun _ => measurable_id
      rw [integral_map hm1.aemeasurable]
      · simp only [Fin.prod_univ_one]
        have hm_wfg : Measurable (fun z : ℂ => ENNReal.ofReal (w_fg z)) :=
          ENNReal.measurable_ofReal.comp (((continuous_euclidLF f.fn).norm.pow 2).add
            ((continuous_euclidLF g.fn).norm.pow 2)).measurable
        rw [integral_withDensity_eq_integral_toReal_smul hm_wfg (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        dsimp only; rw [ENNReal.toReal_ofReal (by dsimp only [w_fg]; positivity), Complex.real_smul]
        by_cases h0 : w_fg z = 0
        · have hf0 : euclidLF f.fn z = 0 := by
            have : ‖euclidLF f.fn z‖ ^ 2 = 0 := by
              dsimp only [w_fg] at h0; nlinarith [sq_nonneg ‖euclidLF f.fn z‖, sq_nonneg ‖euclidLF g.fn z‖]
            exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
          simp [h0, hf0]
        · have hne : ((w_fg z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
          field_simp [hne]
      · exact (((((Complex.continuous_conj.comp (continuous_euclidLF f.fn)).comp (continuous_apply 0)).mul
          ((continuous_euclidLF g.fn).comp (continuous_apply 0))).measurable.div
          (Complex.continuous_ofReal.measurable.comp
            (((continuous_euclidLF f.fn).norm.pow 2).add ((continuous_euclidLF g.fn).norm.pow 2) |>.measurable.comp
              (measurable_pi_apply 0)))).mul
          (Finset.measurable_prod Finset.univ fun k _ => by unfold coneExpKernel; fun_prop)).aestronglyMeasurable
    have hd := (dirHDNPointLaplaceTube_differentiableOn D).comp
      (differentiable_pi.mpr fun _ : Fin 1 => differentiable_id).differentiableOn (fun η hη _ => hη)
    exact hd.congr fun η _ => hD_eq η
  have hopen_eq : Set.EqOn (dirHDTwoPointTube hm hlam f g) G euclidTube2D := by
    have hreal_a (s : ℂ) (hs : 0 < s.re) (a : ℝ) : dirHDTwoPointTube hm hlam f g (s, (a : ℂ)) = G (s, (a : ℂ)) := by
      let H : Set ℂ := {ζ : ℂ | 0 < ζ.re}
      have hH_open : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
      have hH_conv : Convex ℝ H := fun x hx y hy c₁ c₂ hc₁ hc₂ hsum => by
        change 0 < (c₁ • x + c₂ • y).re
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        rcases eq_or_lt_of_le hc₁ with rfl | hc₁'
        · simp only [zero_add] at hsum; subst hsum; simpa using (show 0 < y.re from hy)
        · nlinarith [show 0 < x.re from hx, show 0 < y.re from hy]
      have hd1 : DifferentiableOn ℂ (fun ζ => dirHDTwoPointTube hm hlam f g (ζ, (a : ℂ))) H := fun ζ hζ =>
        ((dirHDMultiCutTube_differentiableOn hm hlam _ _).differentiableAt
          (isOpen_euclidTube2D.mem_nhds (by change |(a : ℂ).im| < ζ.re; simpa using (show 0 < ζ.re from hζ)))).comp ζ
          (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => (z, (a : ℂ))) ζ) |>.differentiableWithinAt
      have hd2 : DifferentiableOn ℂ (fun ζ => G (ζ, (a : ℂ))) H := fun ζ hζ =>
        (hG_diff.differentiableAt
          (isOpen_euclidTube2D.mem_nhds (by change |(a : ℂ).im| < ζ.re; simpa using (show 0 < ζ.re from hζ)))).comp ζ
          (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => (z, (a : ℂ))) ζ) |>.differentiableWithinAt
      have hfreq : ∃ᶠ ζ in 𝓝[≠] (1 : ℂ), dirHDTwoPointTube hm hlam f g (ζ, (a : ℂ)) = G (ζ, (a : ℂ)) := by
        rw [Filter.frequently_iff]; intro U hU
        rw [nhdsWithin, Filter.mem_inf_principal] at hU
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
        refine ⟨((1 + ε / 2 : ℝ) : ℂ), hball ?_ ?_, hreal_eq (by positivity) a⟩
        · rw [Metric.mem_ball, dist_eq_norm, show ((1 + ε / 2 : ℝ) : ℂ) - 1 = ((ε / 2 : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
        · intro h1; have := congr_arg Complex.re h1; simp at this; linarith
      exact (hd1.analyticOnNhd hH_open).eqOn_of_preconnected_of_frequently_eq
        (hd2.analyticOnNhd hH_open) hH_conv.isPreconnected (by simp [H]) hfreq hs
    intro η hη
    have hs : 0 < η.1.re := (abs_nonneg _).trans_lt hη
    let S : Set ℂ := {ζ : ℂ | |ζ.im| < η.1.re}
    have hS_open : IsOpen S := isOpen_lt Complex.continuous_im.abs continuous_const
    have hS_conv : Convex ℝ S := fun x hx y hy c₁ c₂ hc₁ hc₂ hsum => by
      change |(c₁ • x + c₂ • y).im| < η.1.re
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      have hle : |c₁ * x.im + c₂ * y.im| ≤ c₁ * |x.im| + c₂ * |y.im| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg hc₁, abs_of_nonneg hc₂])
      rcases eq_or_lt_of_le hc₁ with rfl | hc₁'
      · simp only [zero_add] at hsum; subst hsum; simpa using (show |y.im| < η.1.re from hy)
      · nlinarith [show |x.im| < η.1.re from hx, show |y.im| < η.1.re from hy]
    have hd1 : DifferentiableOn ℂ (fun ζ => dirHDTwoPointTube hm hlam f g (η.1, ζ)) S := fun ζ hζ =>
      ((dirHDMultiCutTube_differentiableOn hm hlam _ _).differentiableAt (isOpen_euclidTube2D.mem_nhds hζ)).comp ζ
        (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => (η.1, z)) ζ) |>.differentiableWithinAt
    have hd2 : DifferentiableOn ℂ (fun ζ => G (η.1, ζ)) S := fun ζ hζ =>
      (hG_diff.differentiableAt (isOpen_euclidTube2D.mem_nhds hζ)).comp ζ
        (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => (η.1, z)) ζ) |>.differentiableWithinAt
    have hfreq : ∃ᶠ ζ in 𝓝[≠] (0 : ℂ), dirHDTwoPointTube hm hlam f g (η.1, ζ) = G (η.1, ζ) := by
      rw [Filter.frequently_iff]; intro U hU
      rw [nhdsWithin, Filter.mem_inf_principal] at hU
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
      refine ⟨((ε / 2 : ℝ) : ℂ), hball ?_ (Complex.ofReal_ne_zero.mpr (by positivity)), hreal_a η.1 hs (ε / 2)⟩
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
    exact (hd1.analyticOnNhd hS_open).eqOn_of_preconnected_of_frequently_eq
      (hd2.analyticOnNhd hS_open) hS_conv.isPreconnected (by simpa [S] using hs) hfreq hη
  let seq (n : ℕ) : ℂ × ℂ := (w.1 + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ), w.2)
  have hseq_open (n : ℕ) : seq n ∈ euclidTube2D := by
    change |w.2.im| < (w.1 + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)).re
    simp only [Complex.add_re, Complex.ofReal_re]
    have : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    linarith [show |w.2.im| ≤ w.1.re from hw]
  have hseq_tend : Tendsto seq atTop (𝓝 w) := by
    have h0 : Tendsto (fun n : ℕ => w.1 + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 w.1) := by
      simpa using tendsto_const_nhds.add
        ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)
    exact h0.prodMk_nhds tendsto_const_nhds
  have hL := ((dirHDMultiCutTube_continuousOn hm hlam (Finsupp.single [f] 1)
      (Finsupp.single [g] 1)).continuousWithinAt hw).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
      (Eventually.of_forall fun n => euclidTube2D_subset_closed (hseq_open n)))
  have hR := (hG_cont.continuousWithinAt hw).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
      (Eventually.of_forall fun n => euclidTube2D_subset_closed (hseq_open n)))
  exact tendsto_nhds_unique (hL.congr fun n => hopen_eq (hseq_open n)) hR

end WightmanTubeBridge

end

end SymmetryPhysics.QFT2D.Phi42D
