/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DFreeScalarLaplace

/-!
# Exact 2-Point Coordinate-Space `schwinger4D` Match for the 4D Free Massive Scalar

Proves `euclidProp2_theta_eq_schwinger4D`: for all positive-time test functions `f, g : PosTestFn4D`,
`euclidProp2 hm (thetaTestFn f.1) g.1 =
   ∫ xy : Momentum × Momentum,
     thetaTestFn f.1 xy.1 * g.1 xy.2 * schwinger4D hm (xy.2 0 - xy.1 0) (fun i => xy.2 i.succ - xy.1 i.succ)`.

The proof establishes cubic vanishing of `PosTestFn4D` at `y⁰ = 0⁺` via three applications of the
mean-value bound, bounds `∫ exp (-ω_m(p⃗) τ) ∂(onShellMeasure m) ≤ (2 m)⁻¹ (6 / τ)³`, and applies
Tonelli/Fubini to `euclidProp2_theta_eq_laplace`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace ENNReal NNReal

noncomputable section

private lemma deriv_vanish_Iic {ψ : ℝ → ℂ} (hdiff : Differentiable ℝ ψ)
    (hzero : ∀ t ≤ 0, ψ t = 0) : ∀ t ≤ 0, deriv ψ t = 0 := by
  intro t ht
  have hwithin : HasDerivWithinAt ψ 0 (Set.Iic 0) t :=
    (hasDerivWithinAt_const t (Set.Iic 0) (0 : ℂ)).congr (fun s hs => hzero s hs) (hzero t ht)
  have huniq : UniqueDiffWithinAt ℝ (Set.Iic (0 : ℝ)) t :=
    (uniqueDiffOn_Iic (0 : ℝ)) t ht
  exact huniq.eq_deriv _ (hdiff t).hasDerivAt.hasDerivWithinAt hwithin

private lemma norm_le_mul_of_vanish_zero {ψ : ℝ → ℂ} (hdiff : Differentiable ℝ ψ)
    (h0 : ψ 0 = 0) {t M : ℝ} (ht : 0 ≤ t) (hM : ∀ s ∈ Set.Icc 0 t, ‖deriv ψ s‖ ≤ M) :
    ‖ψ t‖ ≤ M * t := by
  have hbd := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc 0 t)
    (fun s _ => hdiff s) hM (convex_Icc 0 t) (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
  rw [h0, sub_zero, Real.norm_of_nonneg (by linarith)] at hbd
  simpa [sub_zero] using hbd

private lemma posTestFn_cube_decay (g : PosTestFn4D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Momentum, 0 < y 0 → y 0 ≤ 1 →
      ‖g.1 y‖ ≤ C * (y 0) ^ 3 * ((1 + ‖(fun i : Fin 3 => y i.succ)‖ ^ 2) ^ 3 : ℝ)⁻¹ := by
  let S0 : ℝ := SchwartzMap.seminorm ℂ 0 3 g.1
  let S6 : ℝ := SchwartzMap.seminorm ℂ 6 3 g.1
  refine ⟨8 * (S0 + S6), by
    have h0 := apply_nonneg (SchwartzMap.seminorm ℂ 0 3) g.1
    have h6 := apply_nonneg (SchwartzMap.seminorm ℂ 6 3) g.1
    positivity, fun y hy0 hy1 => ?_⟩
  let yS : Fin 3 → ℝ := fun i => y i.succ
  let e0 : Momentum := Pi.single 0 (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0, Pi.norm_single]
  let line : ℝ → Momentum := fun t => Function.update y 0 t
  have hline_deriv (t : ℝ) : HasDerivAt line e0 t := by
    rw [hasDerivAt_pi]; intro μ
    by_cases hμ : μ = 0
    · subst hμ; simpa [line, e0] using hasDerivAt_id' t
    · simpa [line, e0, hμ] using hasDerivAt_const t (y μ)
  let φ : ℝ → ℂ := fun t => g.1 (line t)
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := by
    have hline_cd : ContDiff ℝ (⊤ : ℕ∞) line := contDiff_pi.mpr fun μ => by
      by_cases hμ : μ = 0
      · subst hμ
        have hfun : (fun t : ℝ => line t 0) = id := funext fun t => by simp [line]
        rw [hfun]; exact contDiff_id
      · have hfun : (fun t : ℝ => line t μ) = fun _ => y μ := funext fun t => by simp [line, hμ]
        rw [hfun]; exact contDiff_const
    exact (g.1.smooth ⊤).comp hline_cd
  have hφ_zero : ∀ t ≤ 0, φ t = 0 := fun t ht => g.2 (line t) (by simpa [line] using ht)
  have hderiv_fderiv (ψ : ℝ → ℂ) (hψ : Differentiable ℝ ψ) : deriv ψ = fun t => fderiv ℝ ψ t 1 :=
    funext fun t => ((hψ t).hasFDerivAt.hasDerivAt).deriv
  have htop_add (k : ℕ) : ((⊤ : ℕ∞) : WithTop ℕ∞) + k ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    norm_cast
  have hφ1_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv φ) := by
    rw [hderiv_fderiv φ (hφ_cd.differentiable (by simp))]
    exact (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).contDiff.comp (hφ_cd.fderiv_right (htop_add 1))
  have hφ1_diff : Differentiable ℝ (deriv φ) := hφ1_cd.differentiable (by simp)
  have hφ2_diff : Differentiable ℝ (deriv (deriv φ)) := by
    rw [hderiv_fderiv (deriv φ) hφ1_diff]
    exact ((ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).contDiff.comp
      (hφ1_cd.fderiv_right (htop_add 1))).differentiable (by simp)
  have hφ1_zero : ∀ t ≤ 0, deriv φ t = 0 := deriv_vanish_Iic (hφ_cd.differentiable (by simp)) hφ_zero
  have hφ2_zero : ∀ t ≤ 0, deriv (deriv φ) t = 0 := deriv_vanish_Iic hφ1_diff hφ1_zero
  have hderiv3_eq (s : ℝ) :
      deriv (deriv (deriv φ)) s = iteratedFDeriv ℝ 3 (⇑g.1) (line s) ![e0, e0, e0] := by
    have h1 : deriv φ = fun t => fderiv ℝ (⇑g.1) (line t) e0 := funext fun t => by
      have hg1 := ((g.1.smooth ⊤).differentiable (by simp) (line t)).hasFDerivAt
      exact (hg1.comp_hasDerivAt t (hline_deriv t)).deriv
    have h2 : deriv (deriv φ) = fun t => iteratedFDeriv ℝ 2 (⇑g.1) (line t) ![e0, e0] := funext fun t => by
      rw [h1]
      have hcd1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (⇑g.1)) :=
        (g.1.smooth ⊤).fderiv_right (htop_add 1)
      have hg2 : HasFDerivAt (fun x => fderiv ℝ (⇑g.1) x e0)
          ((ContinuousLinearMap.apply ℝ ℂ e0).comp (fderiv ℝ (fderiv ℝ (⇑g.1)) (line t))) (line t) :=
        ((ContinuousLinearMap.apply ℝ ℂ e0).hasFDerivAt).comp (line t)
          (hcd1.differentiable (by simp) (line t)).hasFDerivAt
      have hd := (hg2.comp_hasDerivAt t (hline_deriv t)).deriv
      change deriv ((fun x => fderiv ℝ (⇑g.1) x e0) ∘ line) t = _
      rw [hd]
      simp [iteratedFDeriv_two_apply]
    rw [h2]
    have hcd2 : ContDiff ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ 2 (⇑g.1)) :=
      (g.1.smooth ⊤).iteratedFDeriv_right (htop_add 2)
    let ev2 : (ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Momentum) ℂ) →L[ℝ] ℂ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Momentum) ℂ ![e0, e0]
    have hg3 : HasFDerivAt (fun x => iteratedFDeriv ℝ 2 (⇑g.1) x ![e0, e0])
        (ev2.comp (fderiv ℝ (iteratedFDeriv ℝ 2 (⇑g.1)) (line s))) (line s) :=
      ev2.hasFDerivAt.comp (line s) (hcd2.differentiable (by simp) (line s)).hasFDerivAt
    have hd := (hg3.comp_hasDerivAt s (hline_deriv s)).deriv
    change deriv ((fun x => iteratedFDeriv ℝ 2 (⇑g.1) x ![e0, e0]) ∘ line) s = _
    rw [hd, ContinuousLinearMap.comp_apply]
    change fderiv ℝ (iteratedFDeriv ℝ 2 (⇑g.1)) (line s) e0 ![e0, e0] = _
    rw [iteratedFDeriv_succ_apply_left]
    rfl
  let M : ℝ := 8 * (S0 + S6) * ((1 + ‖yS‖ ^ 2) ^ 3 : ℝ)⁻¹
  have hM_nn : 0 ≤ M := by
    have h0 := apply_nonneg (SchwartzMap.seminorm ℂ 0 3) g.1
    have h6 := apply_nonneg (SchwartzMap.seminorm ℂ 6 3) g.1
    positivity
  have hderiv3_bd (s : ℝ) (_hs : s ∈ Set.Icc 0 (y 0)) : ‖deriv (deriv (deriv φ)) s‖ ≤ M := by
    rw [hderiv3_eq s]
    have hop : ‖iteratedFDeriv ℝ 3 (⇑g.1) (line s) ![e0, e0, e0]‖ ≤
        ‖iteratedFDeriv ℝ 3 (⇑g.1) (line s)‖ := by
      have h := (iteratedFDeriv ℝ 3 (⇑g.1) (line s)).le_opNorm ![e0, e0, e0]
      have hprod : ∏ i : Fin 3, ‖(![e0, e0, e0] : Fin 3 → Momentum) i‖ = 1 := by
        rw [Fin.prod_univ_three]; simp [he0_norm]
      rwa [hprod, mul_one] at h
    have hyS_le : ‖yS‖ ≤ ‖line s‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      have hi : line s i.succ = yS i := by simp [line, yS]
      rw [← hi]; exact norm_le_pi_norm (line s) i.succ
    have h0 := SchwartzMap.le_seminorm ℂ 0 3 g.1 (line s)
    have h6 := SchwartzMap.le_seminorm ℂ 6 3 g.1 (line s)
    simp only [pow_zero, one_mul] at h0
    have hpoly : (1 + ‖yS‖ ^ 2) ^ 3 ≤ 8 * (1 + ‖line s‖ ^ 6) := by
      have hsq : ‖yS‖ ^ 2 ≤ ‖line s‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyS_le 2
      have hmax : 1 + ‖line s‖ ^ 2 ≤ 2 * max 1 (‖line s‖ ^ 2) := by
        linarith [le_max_left (1 : ℝ) (‖line s‖ ^ 2), le_max_right (1 : ℝ) (‖line s‖ ^ 2)]
      have hmax3 : (max (1 : ℝ) (‖line s‖ ^ 2)) ^ 3 ≤ 1 + ‖line s‖ ^ 6 := by
        rcases le_total 1 (‖line s‖ ^ 2) with h | h
        · rw [max_eq_right h, ← pow_mul]; norm_num
        · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg (line s)) 6]
      calc (1 + ‖yS‖ ^ 2) ^ 3 ≤ (1 + ‖line s‖ ^ 2) ^ 3 := by gcongr
        _ ≤ (2 * max 1 (‖line s‖ ^ 2)) ^ 3 := pow_le_pow_left₀ (by positivity) hmax 3
        _ = 8 * (max 1 (‖line s‖ ^ 2)) ^ 3 := by ring
        _ ≤ 8 * (1 + ‖line s‖ ^ 6) := by linarith
    refine hop.trans ?_
    dsimp only [M]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < (1 + ‖yS‖ ^ 2) ^ 3)]
    calc ‖iteratedFDeriv ℝ 3 (⇑g.1) (line s)‖ * (1 + ‖yS‖ ^ 2) ^ 3
        ≤ ‖iteratedFDeriv ℝ 3 (⇑g.1) (line s)‖ * (8 * (1 + ‖line s‖ ^ 6)) := by gcongr
      _ = 8 * (‖iteratedFDeriv ℝ 3 (⇑g.1) (line s)‖ + ‖line s‖ ^ 6 * ‖iteratedFDeriv ℝ 3 (⇑g.1) (line s)‖) := by ring
      _ ≤ 8 * (S0 + S6) := by linarith
  have hstep2 (s : ℝ) (hs : s ∈ Set.Icc 0 (y 0)) : ‖deriv (deriv φ) s‖ ≤ M * s :=
    norm_le_mul_of_vanish_zero hφ2_diff (hφ2_zero 0 le_rfl) hs.1 fun u hu =>
      hderiv3_bd u ⟨hu.1, hu.2.trans hs.2⟩
  have hstep1 (s : ℝ) (hs : s ∈ Set.Icc 0 (y 0)) : ‖deriv φ s‖ ≤ (M * s) * s :=
    norm_le_mul_of_vanish_zero hφ1_diff (hφ1_zero 0 le_rfl) hs.1 fun u hu =>
      (hstep2 u ⟨hu.1, hu.2.trans hs.2⟩).trans (mul_le_mul_of_nonneg_left hu.2 hM_nn)
  have hstep0 : ‖φ (y 0)‖ ≤ (M * y 0 * y 0) * y 0 :=
    norm_le_mul_of_vanish_zero (hφ_cd.differentiable (by simp)) (hφ_zero 0 le_rfl) hy0.le fun u hu =>
      (hstep1 u hu).trans (by
        have h1 : M * u ≤ M * y 0 := mul_le_mul_of_nonneg_left hu.2 hM_nn
        exact mul_le_mul h1 hu.2 hu.1 (mul_nonneg hM_nn hy0.le))
  have hline_y : line (y 0) = y := by ext μ; by_cases hμ : μ = 0 <;> simp [line, hμ]
  change ‖g.1 (line (y 0))‖ ≤ _ at hstep0
  rw [hline_y] at hstep0
  exact hstep0.trans (le_of_eq (by dsimp only [M]; ring))

lemma lintegral_exp_neg_omegaMass_bound {m : ℝ} (hm : 0 < m) {τ : ℝ} (hτ : 0 < τ) :
    ∫⁻ p : Fin 3 → ℝ, ENNReal.ofReal (Real.exp (-omegaMass m p * τ)) ∂(onShellMeasure m) ≤
      ENNReal.ofReal ((2 * m)⁻¹ * (6 / τ) ^ 3) := by
  have hint_pos := integrable_exp_neg_mul_omegaMass hm hτ
  have h1d (a : ℝ) (ha : 0 < a) : ∫ t : ℝ, Real.exp (-a * |t|) = 2 / a := by
    have hIoi : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * |t|) = 1 / a := by
      have hcongr : Set.EqOn (fun t : ℝ => Real.exp (-a * |t|)) (fun t : ℝ => Real.exp (-a * t)) (Set.Ioi 0) :=
        fun t ht => by simp [abs_of_pos (Set.mem_Ioi.mp ht)]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
        integral_exp_mul_Ioi (by linarith : -a < 0) 0]
      simp [div_eq_mul_inv]
    have hIic : ∫ t in Set.Iic (0 : ℝ), Real.exp (-a * |t|) = 1 / a := by
      have hcongr : Set.EqOn (fun t : ℝ => Real.exp (-a * |t|)) (fun t : ℝ => Real.exp (a * t)) (Set.Iic 0) :=
        fun t ht => by dsimp only; rw [abs_of_nonpos (Set.mem_Iic.mp ht)]; congr 1; ring
      rw [setIntegral_congr_fun measurableSet_Iic hcongr,
        integral_exp_mul_Iic ha 0]
      simp [div_eq_mul_inv]
    have hint_abs : Integrable (fun t : ℝ => Real.exp (-a * |t|)) volume := by
      have hu : Set.Iic (0 : ℝ) ∪ Set.Ioi 0 = Set.univ := Set.Iic_union_Ioi
      rw [← integrableOn_univ, ← hu]
      exact ((integrableOn_exp_mul_Iic ha 0).congr_fun
        (fun t ht => by rw [abs_of_nonpos (Set.mem_Iic.mp ht)]; congr 1; ring) measurableSet_Iic).union
        ((integrableOn_exp_mul_Ioi (by linarith : -a < 0) 0).congr_fun
        (fun t ht => by rw [abs_of_pos (Set.mem_Ioi.mp ht)]) measurableSet_Ioi)
    have hsp := integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hint_abs
    rw [Set.compl_Iic] at hsp
    rw [← hsp, hIic, hIoi]; ring
  have hle_real : ∫ p : Fin 3 → ℝ, Real.exp (-omegaMass m p * τ) ∂(onShellMeasure m) ≤
      (2 * m)⁻¹ * (6 / τ) ^ 3 := by
    rw [onShellMeasure, lorentzInvMeasure, integral_withDensity_eq_integral_toReal_smul
      (continuous_invEnergyDensity hm).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hprod_int : Integrable (fun p : Fin 3 → ℝ => (2 * m)⁻¹ * ∏ i : Fin 3, Real.exp (-(τ / 3) * |p i|)) volume := by
      have h1 : Integrable (fun t : ℝ => Real.exp (-(τ / 3) * |t|)) volume := by
        have ha : (0 : ℝ) < τ / 3 := by positivity
        have hu : Set.Iic (0 : ℝ) ∪ Set.Ioi 0 = Set.univ := Set.Iic_union_Ioi
        rw [← integrableOn_univ, ← hu]
        exact ((integrableOn_exp_mul_Iic ha 0).congr_fun
          (fun t ht => by rw [abs_of_nonpos (Set.mem_Iic.mp ht)]; congr 1; ring) measurableSet_Iic).union
          ((integrableOn_exp_mul_Ioi (by linarith : -(τ / 3) < 0) 0).congr_fun
          (fun t ht => by rw [abs_of_pos (Set.mem_Ioi.mp ht)]) measurableSet_Ioi)
      exact (Integrable.fin_nat_prod (μ := fun _ : Fin 3 => (volume : Measure ℝ))
        (f := fun _ t => Real.exp (-(τ / 3) * |t|)) (fun _ => h1)).const_mul _
    have hleft_int : Integrable (fun p : Fin 3 → ℝ =>
        (ENNReal.ofReal (invEnergyDensity m p)).toReal • Real.exp (-omegaMass m p * τ)) volume := by
      have h : Integrable (fun p : Fin 3 → ℝ => Real.exp (-omegaMass m p * τ)) (onShellMeasure m) :=
        hint_pos.congr (ae_of_all _ fun p => by dsimp only; congr 1; ring)
      rw [onShellMeasure, lorentzInvMeasure] at h
      have hnn : (fun p : Fin 3 → ℝ => ENNReal.ofReal (invEnergyDensity m p)) =
          fun p => ((Real.toNNReal (invEnergyDensity m p) : ℝ≥0) : ℝ≥0∞) := by
        ext p; simp [ENNReal.ofReal]
      rw [hnn, integrable_withDensity_iff_integrable_smul
        (continuous_invEnergyDensity hm).measurable.real_toNNReal] at h
      refine h.congr (ae_of_all _ fun p => ?_)
      dsimp only
      rw [NNReal.smul_def, smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal (invEnergyDensity_pos hm p).le,
        Real.coe_toNNReal _ (invEnergyDensity_pos hm p).le]
    calc ∫ p : Fin 3 → ℝ, (ENNReal.ofReal (invEnergyDensity m p)).toReal • Real.exp (-omegaMass m p * τ)
        ≤ ∫ p : Fin 3 → ℝ, (2 * m)⁻¹ * ∏ i : Fin 3, Real.exp (-(τ / 3) * |p i|) := by
          refine integral_mono hleft_int hprod_int fun p => ?_
          rw [smul_eq_mul, ENNReal.toReal_ofReal (invEnergyDensity_pos hm p).le]
          have hm_le : m ≤ omegaMass m p := by
            calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm.le).symm
              _ ≤ omegaMass m p := Real.sqrt_le_sqrt
                  (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (p i)])
          have hinv_le : invEnergyDensity m p ≤ (2 * m)⁻¹ := by
            unfold invEnergyDensity; rw [one_div]; exact inv_anti₀ (by positivity) (by linarith)
          have habs_le (i : Fin 3) : |p i| ≤ omegaMass m p := by
            calc |p i| = Real.sqrt ((p i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
              _ ≤ omegaMass m p := Real.sqrt_le_sqrt (by
                  have h1 : (p i) ^ 2 ≤ ∑ j : Fin 3, (p j) ^ 2 :=
                    Finset.single_le_sum (fun j _ => sq_nonneg (p j)) (Finset.mem_univ i)
                  linarith [sq_nonneg m])
          have hexp_le : Real.exp (-omegaMass m p * τ) ≤ ∏ i : Fin 3, Real.exp (-(τ / 3) * |p i|) := by
            rw [← Real.exp_sum, Real.exp_le_exp, Fin.sum_univ_three]
            have h0 := habs_le 0; have h1 := habs_le 1; have h2 := habs_le 2
            nlinarith
          exact mul_le_mul hinv_le hexp_le (Real.exp_pos _).le (by positivity)
      _ = (2 * m)⁻¹ * (6 / τ) ^ 3 := by
          rw [integral_const_mul, volume_pi, MeasureTheory.integral_fintype_prod_eq_prod
            (f := fun _ t => Real.exp (-(τ / 3) * |t|))]
          simp_rw [h1d (τ / 3) (by positivity)]
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          congr 1; field_simp [hτ.ne']; ring
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hint_pos.congr (ae_of_all _ fun p => by dsimp only; congr 1; ring))
    (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal hle_real

/-- **Exact 2-Point Coordinate-Space `schwinger4D` Integral Identity:**
For all positive-time test functions `f, g : PosTestFn4D`,
`euclidProp2 hm (thetaTestFn f.1) g.1 = ∫ (x, y), thetaTestFn f.1 x * g.1 y * schwinger4D hm (y 0 - x 0) (y⃗ - x⃗)`. -/
theorem euclidProp2_theta_eq_schwinger4D {m : ℝ} (hm : 0 < m) (f g : PosTestFn4D) :
    euclidProp2 hm (thetaTestFn f.1) g.1 =
      ∫ xy : Momentum × Momentum,
        thetaTestFn f.1 xy.1 * g.1 xy.2 *
          schwinger4D hm (xy.2 0 - xy.1 0) (fun i => xy.2 i.succ - xy.1 i.succ) := by
  rw [euclidProp2_theta_eq_laplace hm f g]
  let F' : (Momentum × Momentum) → (Fin 3 → ℝ) → ℂ := fun xy p =>
    thetaTestFn f.1 xy.1 * g.1 xy.2 *
      ((Real.exp (-omegaMass m p * |xy.2 0 - xy.1 0|) : ℝ) : ℂ) *
      Complex.exp (I * ((p 0 * (xy.2 1 - xy.1 1) + p 1 * (xy.2 2 - xy.1 2) + p 2 * (xy.2 3 - xy.1 3) : ℝ) : ℂ))
  let F : (Momentum × Momentum) × (Fin 3 → ℝ) → ℂ := Function.uncurry F'
  have hF_meas : AEStronglyMeasurable F (volume.prod (onShellMeasure m)) := by
    have hcont : Continuous F := by
      have hf := (thetaTestFn f.1).continuous
      have hg := g.1.continuous
      have hω := continuous_massShellEnergy m
      unfold F F'
      simp only [Function.uncurry_def]
      fun_prop
    exact hcont.aestronglyMeasurable
  obtain ⟨Cg, hCg, hg_cube⟩ := posTestFn_cube_decay g
  have h3d_int : Integrable (fun yS : Fin 3 → ℝ => ((1 + ‖yS‖ ^ 2) ^ 3 : ℝ)⁻¹) volume := by
    have hprod : Integrable (fun yS : Fin 3 → ℝ => ∏ i : Fin 3, (1 + (yS i) ^ 2)⁻¹) volume :=
      Integrable.fin_nat_prod (μ := fun _ : Fin 3 => (volume : Measure ℝ))
        (f := fun _ t => (1 + t ^ 2)⁻¹) (fun _ => integrable_inv_one_add_sq)
    have hcont : Continuous fun yS : Fin 3 → ℝ => ((1 + ‖yS‖ ^ 2) ^ 3 : ℝ)⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun _ => by positivity
    refine hprod.mono' hcont.aestronglyMeasurable (ae_of_all _ fun yS => ?_)
    rw [Real.norm_of_nonneg (by positivity), Finset.prod_inv_distrib]
    refine inv_anti₀ (Finset.prod_pos fun _ _ => by positivity) ?_
    have hle (i : Fin 3) : (yS i) ^ 2 ≤ ‖yS‖ ^ 2 := by
      have h := norm_le_pi_norm yS i
      rw [Real.norm_eq_abs] at h
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
      rwa [sq_abs] at hsq
    calc ∏ i : Fin 3, (1 + (yS i) ^ 2)
        ≤ ∏ _ : Fin 3, (1 + ‖yS‖ ^ 2) :=
          Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => by linarith [hle i]
      _ = (1 + ‖yS‖ ^ 2) ^ 3 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let G_y : Momentum → ℝ := fun y =>
    (2 * m)⁻¹ * 6 ^ 3 *
      (if 0 < y 0 ∧ y 0 ≤ 1 then Cg * ((1 + ‖(fun i : Fin 3 => y i.succ)‖ ^ 2) ^ 3 : ℝ)⁻¹
       else ‖g.1 y‖)
  have hGy_int : Integrable G_y volume := by
    have hbox : Integrable (fun y : Momentum =>
        (Set.Ioc (0 : ℝ) 1).indicator (fun _ => Cg) (y 0) *
          ((1 + ‖(fun i : Fin 3 => y i.succ)‖ ^ 2) ^ 3 : ℝ)⁻¹) volume := by
      have h1d : Integrable ((Set.Ioc (0 : ℝ) 1).indicator (fun _ : ℝ => Cg)) volume :=
        (integrableOn_const (by simp : volume (Set.Ioc (0 : ℝ) 1) ≠ ⊤)).integrable_indicator measurableSet_Ioc
      have hprod := h1d.mul_prod h3d_int
      exact (measurePreserving_split4D.integrable_comp_emb split4DMeasEquiv.measurableEmbedding).mpr hprod
    have hdom : Integrable (fun y : Momentum =>
        (2 * m)⁻¹ * 6 ^ 3 *
          ((Set.Ioc (0 : ℝ) 1).indicator (fun _ => Cg) (y 0) *
            ((1 + ‖(fun i : Fin 3 => y i.succ)‖ ^ 2) ^ 3 : ℝ)⁻¹ + ‖g.1 y‖)) volume :=
      (hbox.add g.1.integrable.norm).const_mul _
    have hGy_meas : AEStronglyMeasurable G_y volume := by
      unfold G_y
      refine AEStronglyMeasurable.const_mul ?_ _
      exact Measurable.aestronglyMeasurable (Measurable.ite
        ((measurableSet_Ioi.preimage (measurable_pi_apply 0)).inter
          (measurableSet_Iic.preimage (measurable_pi_apply 0)))
        (by fun_prop) (g.1.continuous.norm.measurable))
    refine hdom.mono' hGy_meas (ae_of_all _ fun y => ?_)
    dsimp only [G_y]
    rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases hy : 0 < y 0 ∧ y 0 ≤ 1
    · rw [if_pos hy, Set.indicator_of_mem (s := Set.Ioc 0 1) hy]
      linarith [norm_nonneg (g.1 y)]
    · rw [if_neg hy, Set.indicator_of_notMem (s := Set.Ioc 0 1) hy, zero_mul, zero_add]
  have hF_int : Integrable F (volume.prod (onShellMeasure m)) := by
    refine ⟨hF_meas, ?_⟩
    rw [HasFiniteIntegral, MeasureTheory.lintegral_prod _ hF_meas.enorm]
    have hinner_le (xy : Momentum × Momentum) :
        ∫⁻ p : Fin 3 → ℝ, ‖F (xy, p)‖ₑ ∂(onShellMeasure m) ≤
          ENNReal.ofReal (‖thetaTestFn f.1 xy.1‖ * G_y xy.2) := by
      by_cases hx : 0 ≤ xy.1 0
      · have h0 : thetaTestFn f.1 xy.1 = 0 := by
          rw [thetaTestFn_apply, f.2 (timeReflect4D xy.1) (by simp [timeReflect4D]; linarith), star_zero]
        have hF0 : ∀ p, ‖F (xy, p)‖ₑ = 0 := fun p => by simp [F, F', h0]
        simp_rw [hF0]; simp
      · by_cases hy : xy.2 0 ≤ 0
        · have hF0 : ∀ p, ‖F (xy, p)‖ₑ = 0 := fun p => by simp [F, F', g.2 xy.2 hy]
          simp_rw [hF0]; simp
        · push Not at hx hy
          have hτ : 0 < xy.2 0 - xy.1 0 := by linarith
          have hnorm (p : Fin 3 → ℝ) : ‖F (xy, p)‖ₑ =
              ENNReal.ofReal (‖thetaTestFn f.1 xy.1‖ * ‖g.1 xy.2‖) *
                ENNReal.ofReal (Real.exp (-omegaMass m p * (xy.2 0 - xy.1 0))) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
            congr 1
            change ‖F' xy p‖ = _
            dsimp only [F']
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
              mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one, abs_of_pos hτ]
          simp_rw [hnorm]
          have hm_exp : Measurable fun p : Fin 3 → ℝ =>
              ENNReal.ofReal (Real.exp (-omegaMass m p * (xy.2 0 - xy.1 0))) :=
            (Real.continuous_exp.comp ((continuous_massShellEnergy m).neg.mul continuous_const)).measurable.ennreal_ofReal
          rw [lintegral_const_mul _ hm_exp]
          refine (mul_le_mul' le_rfl (lintegral_exp_neg_omegaMass_bound hm hτ)).trans ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hτ_ge : xy.2 0 ≤ xy.2 0 - xy.1 0 := by linarith
          have hdiv_le : (6 / (xy.2 0 - xy.1 0)) ^ 3 ≤ (6 / xy.2 0) ^ 3 :=
            pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by norm_num) hy hτ_ge) 3
          dsimp only [G_y]
          by_cases hy1 : xy.2 0 ≤ 1
          · rw [if_pos ⟨hy, hy1⟩]
            have hcube := hg_cube xy.2 hy hy1
            have hprod_le : ‖g.1 xy.2‖ * (6 / (xy.2 0 - xy.1 0)) ^ 3 ≤
                6 ^ 3 * (Cg * ((1 + ‖(fun i : Fin 3 => xy.2 i.succ)‖ ^ 2) ^ 3 : ℝ)⁻¹) := by
              calc ‖g.1 xy.2‖ * (6 / (xy.2 0 - xy.1 0)) ^ 3
                  ≤ (Cg * (xy.2 0) ^ 3 * ((1 + ‖(fun i : Fin 3 => xy.2 i.succ)‖ ^ 2) ^ 3 : ℝ)⁻¹) *
                      (6 / xy.2 0) ^ 3 := by gcongr
                _ = 6 ^ 3 * (Cg * ((1 + ‖(fun i : Fin 3 => xy.2 i.succ)‖ ^ 2) ^ 3 : ℝ)⁻¹) := by
                    rw [div_pow]; field_simp [hy.ne']
            calc ‖thetaTestFn f.1 xy.1‖ * ‖g.1 xy.2‖ * ((2 * m)⁻¹ * (6 / (xy.2 0 - xy.1 0)) ^ 3)
                = ‖thetaTestFn f.1 xy.1‖ * (2 * m)⁻¹ * (‖g.1 xy.2‖ * (6 / (xy.2 0 - xy.1 0)) ^ 3) := by ring
              _ ≤ ‖thetaTestFn f.1 xy.1‖ * (2 * m)⁻¹ *
                    (6 ^ 3 * (Cg * ((1 + ‖(fun i : Fin 3 => xy.2 i.succ)‖ ^ 2) ^ 3 : ℝ)⁻¹)) := by gcongr
              _ = _ := by ring
          · rw [if_neg (fun h => hy1 h.2)]
            push Not at hy1
            have hdiv1 : (6 / (xy.2 0 - xy.1 0)) ^ 3 ≤ 6 ^ 3 := by
              have h1 : 1 ≤ xy.2 0 - xy.1 0 := by linarith
              calc (6 / (xy.2 0 - xy.1 0)) ^ 3 ≤ (6 / 1) ^ 3 :=
                    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by norm_num) zero_lt_one h1) 3
                _ = 6 ^ 3 := by norm_num
            calc ‖thetaTestFn f.1 xy.1‖ * ‖g.1 xy.2‖ * ((2 * m)⁻¹ * (6 / (xy.2 0 - xy.1 0)) ^ 3)
                ≤ ‖thetaTestFn f.1 xy.1‖ * ‖g.1 xy.2‖ * ((2 * m)⁻¹ * 6 ^ 3) := by gcongr
              _ = _ := by ring
    have hprod_int : Integrable (fun xy : Momentum × Momentum => ‖thetaTestFn f.1 xy.1‖ * G_y xy.2) volume :=
      (thetaTestFn f.1).integrable.norm.mul_prod hGy_int
    refine (lintegral_mono hinner_le).trans_lt ?_
    have hlt := hprod_int.2
    rw [HasFiniteIntegral] at hlt
    have heq : (fun xy : Momentum × Momentum => ENNReal.ofReal (‖thetaTestFn f.1 xy.1‖ * G_y xy.2)) =
        fun xy => ‖‖thetaTestFn f.1 xy.1‖ * G_y xy.2‖ₑ := funext fun xy => by
      have hnn : 0 ≤ G_y xy.2 := by dsimp only [G_y]; split_ifs <;> positivity
      exact (Real.enorm_eq_ofReal (mul_nonneg (norm_nonneg _) hnn)).symm
    rwa [heq]
  have hswap := MeasureTheory.integral_integral_swap (f := F') hF_int
  have hlhs (p : Fin 3 → ℝ) :
      (∫ xy : Momentum × Momentum, F' xy p) =
        star (osLaplaceFourier hm f (-p)) * osLaplaceFourier hm g (-p) := by
    have hpt (xy : Momentum × Momentum) :
        F' xy p =
          (thetaTestFn f.1 xy.1 * ((Real.exp (-omegaMass m (-p) * (-xy.1 0)) : ℝ) : ℂ) *
            Complex.exp (I * (((-p) 0 * xy.1 1 + (-p) 1 * xy.1 2 + (-p) 2 * xy.1 3 : ℝ) : ℂ))) *
          (g.1 xy.2 * ((Real.exp (-omegaMass m (-p) * xy.2 0) : ℝ) : ℂ) *
            Complex.exp (-I * (((-p) 0 * xy.2 1 + (-p) 1 * xy.2 2 + (-p) 2 * xy.2 3 : ℝ) : ℂ))) := by
      dsimp only [F']
      by_cases hx : 0 ≤ xy.1 0
      · have h0 : thetaTestFn f.1 xy.1 = 0 := by
          rw [thetaTestFn_apply, f.2 (timeReflect4D xy.1) (by simp [timeReflect4D]; linarith), star_zero]
        simp [h0]
      · by_cases hy : xy.2 0 ≤ 0
        · simp [g.2 xy.2 hy]
        · push Not at hx hy
          have hωneg : omegaMass m (-p) = omegaMass m p := by
            unfold omegaMass massShellEnergy; simp
          have habs : |xy.2 0 - xy.1 0| = (-xy.1 0) + xy.2 0 := by rw [abs_of_pos (by linarith)]; ring
          rw [hωneg, habs, mul_add, Real.exp_add, Complex.ofReal_mul]
          have hexp : Complex.exp (I * ((p 0 * (xy.2 1 - xy.1 1) + p 1 * (xy.2 2 - xy.1 2) + p 2 * (xy.2 3 - xy.1 3) : ℝ) : ℂ)) =
              Complex.exp (I * (((-p) 0 * xy.1 1 + (-p) 1 * xy.1 2 + (-p) 2 * xy.1 3 : ℝ) : ℂ)) *
              Complex.exp (-I * (((-p) 0 * xy.2 1 + (-p) 1 * xy.2 2 + (-p) 2 * xy.2 3 : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; simp; ring
          rw [hexp]; ring
    simp_rw [hpt]
    rw [show (volume : Measure (Momentum × Momentum)) = volume.prod volume from rfl,
      MeasureTheory.integral_prod_mul
        (f := fun x : Momentum => thetaTestFn f.1 x * ((Real.exp (-omegaMass m (-p) * (-x 0)) : ℝ) : ℂ) *
          Complex.exp (I * (((-p) 0 * x 1 + (-p) 1 * x 2 + (-p) 2 * x 3 : ℝ) : ℂ)))
        (g := fun y : Momentum => g.1 y * ((Real.exp (-omegaMass m (-p) * y 0) : ℝ) : ℂ) *
          Complex.exp (-I * (((-p) 0 * y 1 + (-p) 1 * y 2 + (-p) 2 * y 3 : ℝ) : ℂ)))]
    congr 1
    unfold osLaplaceFourier
    change _ = (starRingEnd ℂ) (∫ x : Momentum, _)
    rw [← integral_conj, ← measurePreserving_timeReflect4D.integral_comp'
      (g := fun x : Momentum => thetaTestFn f.1 x * ((Real.exp (-omegaMass m (-p) * (-x 0)) : ℝ) : ℂ) *
        Complex.exp (I * (((-p) 0 * x 1 + (-p) 1 * x 2 + (-p) 2 * x 3 : ℝ) : ℂ)))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    change thetaTestFn f.1 (timeReflect4D x) * ((Real.exp (-omegaMass m (-p) * (-(timeReflect4D x) 0)) : ℝ) : ℂ) *
        Complex.exp (I * (((-p) 0 * (timeReflect4D x) 1 + (-p) 1 * (timeReflect4D x) 2 + (-p) 2 * (timeReflect4D x) 3 : ℝ) : ℂ)) =
      (starRingEnd ℂ) (f.1 x * ((Real.exp (-omegaMass m (-p) * x 0) : ℝ) : ℂ) *
        Complex.exp (-I * (((-p) 0 * x 1 + (-p) 1 * x 2 + (-p) 2 * x 3 : ℝ) : ℂ)))
    rw [thetaTestFn_apply, timeReflect4D_invol, map_mul, map_mul, Complex.conj_ofReal,
      ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
    simp [timeReflect4D]
  have hrhs (xy : Momentum × Momentum) :
      (∫ p : Fin 3 → ℝ, F' xy p ∂(onShellMeasure m)) =
        thetaTestFn f.1 xy.1 * g.1 xy.2 *
          schwinger4D hm (xy.2 0 - xy.1 0) (fun i => xy.2 i.succ - xy.1 i.succ) := by
    dsimp only [F']; unfold schwinger4D
    rw [show (fun p : Fin 3 → ℝ =>
        thetaTestFn f.1 xy.1 * g.1 xy.2 * ((Real.exp (-omegaMass m p * |xy.2 0 - xy.1 0|) : ℝ) : ℂ) *
          Complex.exp (I * ((p 0 * (xy.2 1 - xy.1 1) + p 1 * (xy.2 2 - xy.1 2) + p 2 * (xy.2 3 - xy.1 3) : ℝ) : ℂ))) =
        fun p : Fin 3 → ℝ =>
          (thetaTestFn f.1 xy.1 * g.1 xy.2) * (((Real.exp (-omegaMass m p * |xy.2 0 - xy.1 0|) : ℝ) : ℂ) *
            Complex.exp (I * ((p 0 * (xy.2 1 - xy.1 1) + p 1 * (xy.2 2 - xy.1 2) + p 2 * (xy.2 3 - xy.1 3) : ℝ) : ℂ)))
        from funext fun _ => by ring]
    rw [integral_const_mul]; rfl
  have hneg : ∫ p : Fin 3 → ℝ, star (osLaplaceFourier hm f (-p)) * osLaplaceFourier hm g (-p) ∂(onShellMeasure m) =
      ∫ p : Fin 3 → ℝ, star (osLaplaceFourier hm f p) * osLaplaceFourier hm g p ∂(onShellMeasure m) := by
    let eNeg : (Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) := MeasurableEquiv.neg (Fin 3 → ℝ)
    have hmp : MeasurePreserving eNeg (onShellMeasure m) (onShellMeasure m) := by
      refine ⟨eNeg.measurable, ?_⟩
      rw [onShellMeasure, lorentzInvMeasure]
      have hvol : MeasurePreserving eNeg (volume : Measure (Fin 3 → ℝ)) volume :=
        Measure.measurePreserving_neg volume
      refine Measure.ext fun s hs => ?_
      rw [Measure.map_apply eNeg.measurable hs, withDensity_apply _ (eNeg.measurable hs),
        withDensity_apply _ hs]
      have hdens : ∀ p : Fin 3 → ℝ, ENNReal.ofReal (invEnergyDensity m (eNeg p)) =
          ENNReal.ofReal (invEnergyDensity m p) := fun p => by
        congr 1; unfold invEnergyDensity massShellEnergy; simp [eNeg]
      rw [← hvol.setLIntegral_comp_preimage_emb eNeg.measurableEmbedding
        (fun p => ENNReal.ofReal (invEnergyDensity m p)) s]
      exact setLIntegral_congr_fun (eNeg.measurable hs) (fun p _ => (hdens p).symm)
    exact hmp.integral_comp' (g := fun p : Fin 3 → ℝ =>
      star (osLaplaceFourier hm f p) * osLaplaceFourier hm g p)
  rw [← hneg]
  simp_rw [← hlhs, ← hrhs]
  exact hswap.symm

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
