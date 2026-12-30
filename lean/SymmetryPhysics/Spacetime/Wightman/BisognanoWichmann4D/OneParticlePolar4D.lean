/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D.OneParticleBW4D
import SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D.PolarUniqueness4D

/-!
# Uniqueness of the 1-Particle Polar Decomposition `s = j₁ · δ^{1/2}`

Instantiates `antilinear_polar_decomposition_unique` for the 1-particle modular operator
`δ^{1/2}` and antiunitary wedge conjugation `j₁` on `L²(H_m⁺)`: any antiunitary `J'` and positive
self-adjoint `D` on `dom(δ^{1/2})` satisfying `J' ∘ D = j₁ ∘ δ^{1/2}` must satisfy `D = δ^{1/2}`
and `J' = j₁`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Symmetries
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Set
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal

noncomputable section

private lemma lp_norm_sq_eq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h1 := congr_arg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f)
  rw [L2.inner_def, show (∫ x, ⟪f x, f x⟫_ℂ ∂μ).re = ∫ x, (⟪f x, f x⟫_ℂ).re ∂μ from
    (Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) f f)).symm] at h1
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] at h1
  rw [← h1]; refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only; rw [RCLike.inner_apply, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma memLp_deltaRes {m : ℝ} (hm : 0 < m) (s : ℝ) (hs : 0 < s)
    (φ : Lp ℂ 2 (onShellMeasure m)) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin 3) =>
      (((deltaOneHalfWeight ξ ^ 2 + s ^ 2)⁻¹ : ℝ) : ℂ) * rapidityFourier1 hm φ ξ) 2 volume := by
  have hcont : Continuous fun ξ : EuclideanSpace ℝ (Fin 3) =>
      (((deltaOneHalfWeight ξ ^ 2 + s ^ 2)⁻¹ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_deltaOneHalfWeight.pow 2 |>.add continuous_const).inv₀
      fun ξ => (add_pos (pow_pos (deltaOneHalfWeight_pos ξ) 2) (pow_pos hs 2)).ne')
  refine ((Lp.memLp (rapidityFourier1 hm φ)).norm.const_mul (s ^ 2)⁻¹).mono'
    (hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) (ae_of_all _ fun ξ => ?_)
  have hw : 0 < deltaOneHalfWeight ξ := deltaOneHalfWeight_pos ξ
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity)
    (le_add_of_nonneg_left (sq_nonneg _))) (norm_nonneg _)

/-- Resolvent operator `(δ + s²)⁻¹` on `L²(H_m⁺)` in Fourier-rapidity space. -/
private def deltaOneHalfRes {m : ℝ} (hm : 0 < m) (s : ℝ) (hs : 0 < s)
    (φ : Lp ℂ 2 (onShellMeasure m)) : Lp ℂ 2 (onShellMeasure m) :=
  (rapidityFourier1 hm).symm ((memLp_deltaRes hm s hs φ).toLp _)

private lemma rapidityFourier1_deltaOneHalfRes {m : ℝ} (hm : 0 < m) (s : ℝ) (hs : 0 < s)
    (φ : Lp ℂ 2 (onShellMeasure m)) :
    (rapidityFourier1 hm (deltaOneHalfRes hm s hs φ) : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      fun ξ => (((deltaOneHalfWeight ξ ^ 2 + s ^ 2)⁻¹ : ℝ) : ℂ) * rapidityFourier1 hm φ ξ := by
  unfold deltaOneHalfRes; rw [(rapidityFourier1 hm).apply_symm_apply]; exact (memLp_deltaRes hm s hs φ).coeFn_toLp

private lemma deltaOneHalfRes_inv {m : ℝ} (hm : 0 < m) (s : ℝ) (hs : 0 < s)
    (φ : Lp ℂ 2 (onShellMeasure m)) :
    ∃ h1 : deltaOneHalfRes hm s hs φ ∈ deltaOneHalfDomain hm,
      ∃ h2 : deltaOneHalf hm ⟨deltaOneHalfRes hm s hs φ, h1⟩ ∈ deltaOneHalfDomain hm,
        deltaOneHalf hm ⟨deltaOneHalf hm ⟨deltaOneHalfRes hm s hs φ, h1⟩, h2⟩ +
          ((s ^ 2 : ℝ) : ℂ) • deltaOneHalfRes hm s hs φ = φ := by
  have h1 : deltaOneHalfRes hm s hs φ ∈ deltaOneHalfDomain hm := by
    refine ((Lp.memLp (rapidityFourier1 hm φ)).norm.const_mul (1 / (2 * s))).mono'
      ((Complex.continuous_ofReal.comp continuous_deltaOneHalfWeight).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [rapidityFourier1_deltaOneHalfRes hm s hs φ] with ξ hξ
    have hw : 0 < deltaOneHalfWeight ξ := deltaOneHalfWeight_pos ξ
    rw [hξ, ← mul_assoc, norm_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (deltaOneHalfWeight ξ - s)]) (norm_nonneg _)
  have h2_ae : (fun ξ => (deltaOneHalfWeight ξ : ℂ) *
      rapidityFourier1 hm (deltaOneHalf hm ⟨deltaOneHalfRes hm s hs φ, h1⟩) ξ) =ᵐ[volume]
      fun ξ => (((deltaOneHalfWeight ξ ^ 2 * (deltaOneHalfWeight ξ ^ 2 + s ^ 2)⁻¹ : ℝ) : ℂ) *
        rapidityFourier1 hm φ ξ) := by
    filter_upwards [rapidityFourier1_deltaOneHalf hm ⟨deltaOneHalfRes hm s hs φ, h1⟩,
      rapidityFourier1_deltaOneHalfRes hm s hs φ] with ξ ha hb
    rw [ha, hb]; push_cast; ring
  have h2 : deltaOneHalf hm ⟨deltaOneHalfRes hm s hs φ, h1⟩ ∈ deltaOneHalfDomain hm := by
    refine ((Lp.memLp (rapidityFourier1 hm φ)).norm.const_mul 1).mono'
      ((Complex.continuous_ofReal.comp continuous_deltaOneHalfWeight).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [h2_ae] with ξ hξ
    have hw : 0 < deltaOneHalfWeight ξ := deltaOneHalfWeight_pos ξ
    rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_mul]
    exact (mul_le_mul_of_nonneg_right (by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith [sq_nonneg s]) (norm_nonneg _)).trans (one_mul _).le
  refine ⟨h1, h2, (rapidityFourier1 hm).injective (Lp.ext ?_)⟩
  filter_upwards [Lp.coeFn_add (rapidityFourier1 hm (deltaOneHalf hm ⟨deltaOneHalf hm ⟨deltaOneHalfRes hm s hs φ, h1⟩, h2⟩))
      (rapidityFourier1 hm (((s ^ 2 : ℝ) : ℂ) • deltaOneHalfRes hm s hs φ)),
    Lp.coeFn_smul ((s ^ 2 : ℝ) : ℂ) (rapidityFourier1 hm (deltaOneHalfRes hm s hs φ)),
    rapidityFourier1_deltaOneHalf hm ⟨deltaOneHalf hm ⟨deltaOneHalfRes hm s hs φ, h1⟩, h2⟩,
    h2_ae, rapidityFourier1_deltaOneHalfRes hm s hs φ] with ξ ha hs1 hδ2 h2a hRa
  rw [map_add, ha, Pi.add_apply, map_smul, hs1, Pi.smul_apply, hδ2, h2a, hRa, smul_eq_mul]
  have hw : 0 < deltaOneHalfWeight ξ := deltaOneHalfWeight_pos ξ
  have hpos : (deltaOneHalfWeight ξ ^ 2 + s ^ 2 : ℝ) ≠ 0 := by positivity
  rw [← mul_assoc ((s ^ 2 : ℝ) : ℂ), ← add_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    show deltaOneHalfWeight ξ ^ 2 * (deltaOneHalfWeight ξ ^ 2 + s ^ 2)⁻¹ +
        s ^ 2 * (deltaOneHalfWeight ξ ^ 2 + s ^ 2)⁻¹ = 1 by field_simp [hpos],
    Complex.ofReal_one, one_mul]

private lemma exists_ball_trunc_dom2 {m : ℝ} (hm : 0 < m) (φ : Lp ℂ 2 (onShellMeasure m)) (n : ℕ) :
    ∃ u : deltaOneHalfDomain hm, deltaOneHalf hm u ∈ deltaOneHalfDomain hm ∧
      (rapidityFourier1 hm u.1 : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) n).indicator (rapidityFourier1 hm φ) := by
  set S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) n
  have hmem : MemLp (S.indicator (rapidityFourier1 hm φ)) 2 volume :=
    (Lp.memLp (rapidityFourier1 hm φ)).indicator measurableSet_closedBall
  set u0 := (rapidityFourier1 hm).symm (hmem.toLp _)
  have hu0 : (rapidityFourier1 hm u0 : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume] S.indicator (rapidityFourier1 hm φ) := by
    dsimp only [u0]; rw [(rapidityFourier1 hm).apply_symm_apply]; exact hmem.coeFn_toLp
  have hbd (ξ : EuclideanSpace ℝ (Fin 3)) (hξ : ξ ∈ S) : deltaOneHalfWeight ξ ≤ Real.exp (2 * Real.pi ^ 2 * n) := by
    unfold deltaOneHalfWeight; refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ξ 0).trans (by
      simpa [S, Metric.mem_closedBall, dist_zero_right] using hξ))
  have h1 : u0 ∈ deltaOneHalfDomain hm := by
    refine ((Lp.memLp (rapidityFourier1 hm φ)).norm.const_mul (Real.exp (2 * Real.pi ^ 2 * n))).mono'
      ((Complex.continuous_ofReal.comp continuous_deltaOneHalfWeight).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [hu0] with ξ hξ
    rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (deltaOneHalfWeight_pos _).le]
    by_cases hS : ξ ∈ S
    · rw [Set.indicator_of_mem hS]; exact mul_le_mul_of_nonneg_right (hbd ξ hS) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hS, norm_zero, mul_zero]; positivity
  have h2 : deltaOneHalf hm ⟨u0, h1⟩ ∈ deltaOneHalfDomain hm := by
    refine ((Lp.memLp (rapidityFourier1 hm φ)).norm.const_mul (Real.exp (2 * Real.pi ^ 2 * n) ^ 2)).mono'
      ((Complex.continuous_ofReal.comp continuous_deltaOneHalfWeight).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [rapidityFourier1_deltaOneHalf hm ⟨u0, h1⟩, hu0] with ξ hδ hξ
    rw [hδ, hξ, ← mul_assoc, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (deltaOneHalfWeight_pos _).le]
    by_cases hS : ξ ∈ S
    · rw [Set.indicator_of_mem hS, sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hbd ξ hS) (hbd ξ hS) (deltaOneHalfWeight_pos _).le
        (Real.exp_pos _).le) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hS, norm_zero, mul_zero]; positivity
  exact ⟨⟨u0, h1⟩, h2, hu0⟩

private lemma deltaOneHalf_balakrishnan {m : ℝ} (hm : 0 < m)
    (u : deltaOneHalfDomain hm) (hu2 : deltaOneHalf hm u ∈ deltaOneHalfDomain hm)
    (w : Lp ℂ 2 (onShellMeasure m)) :
    ((2 / Real.pi : ℝ) : ℂ) * ∫ s : ℝ in Set.Ioi 0,
      (if hs : 0 < s then ⟪w, deltaOneHalfRes hm s hs (deltaOneHalf hm ⟨deltaOneHalf hm u, hu2⟩)⟫_ℂ else 0) =
      ⟪w, deltaOneHalf hm u⟫_ℂ := by
  have hpt_int (s : ℝ) (hs : 0 < s) :
      ⟪w, deltaOneHalfRes hm s hs (deltaOneHalf hm ⟨deltaOneHalf hm u, hu2⟩)⟫_ℂ =
        ∫ ξ : EuclideanSpace ℝ (Fin 3), (((deltaOneHalfWeight ξ ^ 2 / (deltaOneHalfWeight ξ ^ 2 + s ^ 2) : ℝ) : ℂ) *
          (star (rapidityFourier1 hm w ξ) * rapidityFourier1 hm u.1 ξ)) := by
    rw [← (rapidityFourier1 hm).inner_map_map, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [rapidityFourier1_deltaOneHalfRes hm s hs _,
      rapidityFourier1_deltaOneHalf hm ⟨deltaOneHalf hm u, hu2⟩,
      rapidityFourier1_deltaOneHalf hm u] with ξ h1 h2 h3
    rw [h1, h2, h3, RCLike.inner_apply, ← Complex.star_def, div_eq_mul_inv]; push_cast; ring
  have hfub_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      ((deltaOneHalfWeight p.2 ^ 2 / (deltaOneHalfWeight p.2 ^ 2 + p.1 ^ 2) : ℝ) : ℂ) *
        (star (rapidityFourier1 hm w p.2) * rapidityFourier1 hm u.1 p.2))
      ((volume.restrict (Set.Ioi 0)).prod volume) := by
    refine (integrable_prod_iff' (by
      have hc : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
          ((deltaOneHalfWeight p.2 ^ 2 / (deltaOneHalfWeight p.2 ^ 2 + p.1 ^ 2) : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp ((continuous_deltaOneHalfWeight.comp continuous_snd).pow 2 |>.div
          (((continuous_deltaOneHalfWeight.comp continuous_snd).pow 2).add (continuous_fst.pow 2))
          fun p => (add_pos_of_pos_of_nonneg (pow_pos (deltaOneHalfWeight_pos p.2) 2) (sq_nonneg p.1)).ne')
      exact hc.aestronglyMeasurable.mul (((Lp.aestronglyMeasurable _).star.mul (Lp.aestronglyMeasurable _)).comp_snd))).mpr ?_
    refine ⟨ae_of_all _ fun ξ => ?_, ?_⟩
    · have h1 : Integrable (fun s : ℝ => ((deltaOneHalfWeight ξ ^ 2 / (deltaOneHalfWeight ξ ^ 2 + s ^ 2) : ℝ) : ℂ))
          (volume.restrict (Set.Ioi 0)) :=
        (integrableOn_Ioi_sq_div_sq_add_sq (deltaOneHalfWeight_pos ξ)).mono'
          ((Complex.continuous_ofReal.comp (continuous_const.div (continuous_const.add (continuous_id.pow 2))
            fun s => (add_pos_of_pos_of_nonneg (pow_pos (deltaOneHalfWeight_pos ξ) 2) (sq_nonneg s)).ne')).aestronglyMeasurable)
          (ae_of_all _ fun s => by
            have hw := deltaOneHalfWeight_pos ξ
            rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)])
      simpa using h1.mul_const (star (rapidityFourier1 hm w ξ) * rapidityFourier1 hm u.1 ξ)
    have hnorm_eq : (fun ξ : EuclideanSpace ℝ (Fin 3) => ∫ s : ℝ in Set.Ioi 0,
        ‖((deltaOneHalfWeight ξ ^ 2 / (deltaOneHalfWeight ξ ^ 2 + s ^ 2) : ℝ) : ℂ) *
          (star (rapidityFourier1 hm w ξ) * rapidityFourier1 hm u.1 ξ)‖) =
        fun ξ => (Real.pi / 2) * (deltaOneHalfWeight ξ * ‖star (rapidityFourier1 hm w ξ) * rapidityFourier1 hm u.1 ξ‖) :=
      funext fun ξ => by
        have h1 : ∀ s : ℝ, ‖((deltaOneHalfWeight ξ ^ 2 / (deltaOneHalfWeight ξ ^ 2 + s ^ 2) : ℝ) : ℂ) *
            (star (rapidityFourier1 hm w ξ) * rapidityFourier1 hm u.1 ξ)‖ =
            (deltaOneHalfWeight ξ ^ 2 / (deltaOneHalfWeight ξ ^ 2 + s ^ 2)) *
              ‖star (rapidityFourier1 hm w ξ) * rapidityFourier1 hm u.1 ξ‖ := fun s => by
          have hw := deltaOneHalfWeight_pos ξ
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        simp_rw [h1, integral_mul_const, integral_Ioi_sq_div_sq_add_sq (deltaOneHalfWeight_pos ξ)]; ring
    rw [hnorm_eq]
    refine ((L2.integrable_inner (𝕜 := ℂ) (rapidityFourier1 hm w) (rapidityFourier1 hm (deltaOneHalf hm u))).norm.congr ?_).const_mul _
    filter_upwards [rapidityFourier1_deltaOneHalf hm u] with ξ hξ
    rw [hξ, RCLike.inner_apply, ← Complex.star_def, mul_comm, mul_left_comm, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (deltaOneHalfWeight_pos _).le]
  have hstep1 : (∫ s : ℝ in Set.Ioi 0, if hs : 0 < s then ⟪w, deltaOneHalfRes hm s hs (deltaOneHalf hm ⟨deltaOneHalf hm u, hu2⟩)⟫_ℂ else 0) =
      ∫ s : ℝ in Set.Ioi 0, ∫ ξ : EuclideanSpace ℝ (Fin 3),
        ((deltaOneHalfWeight ξ ^ 2 / (deltaOneHalfWeight ξ ^ 2 + s ^ 2) : ℝ) : ℂ) *
          (star (rapidityFourier1 hm w ξ) * rapidityFourier1 hm u.1 ξ) :=
    setIntegral_congr_fun measurableSet_Ioi fun s hs => by
      have hs' : 0 < s := hs
      rw [dif_pos hs', hpt_int s hs']
  rw [hstep1, integral_integral_swap hfub_int, ← integral_const_mul, ← (rapidityFourier1 hm).inner_map_map, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [rapidityFourier1_deltaOneHalf hm u] with ξ hξ
  rw [integral_mul_const,
    show (∫ s : ℝ in Set.Ioi 0, ((deltaOneHalfWeight ξ ^ 2 / (deltaOneHalfWeight ξ ^ 2 + s ^ 2) : ℝ) : ℂ)) =
        ((∫ s : ℝ in Set.Ioi 0, deltaOneHalfWeight ξ ^ 2 / (deltaOneHalfWeight ξ ^ 2 + s ^ 2) : ℝ) : ℂ) from
      Complex.ofRealCLM.integral_comp_comm (integrableOn_Ioi_sq_div_sq_add_sq (deltaOneHalfWeight_pos ξ)),
    integral_Ioi_sq_div_sq_add_sq (deltaOneHalfWeight_pos ξ), hξ,
    RCLike.inner_apply, ← Complex.star_def, ← mul_assoc, ← Complex.ofReal_mul]
  have hpi : (2 / Real.pi) * (Real.pi / 2 * deltaOneHalfWeight ξ) = deltaOneHalfWeight ξ := by
    field_simp [Real.pi_ne_zero]
  rw [hpi]; ring

private lemma deltaOneHalf_dom2_dense {m : ℝ} (hm : 0 < m) (v : Lp ℂ 2 (onShellMeasure m))
    (hv : ∀ u : deltaOneHalfDomain hm, deltaOneHalf hm u ∈ deltaOneHalfDomain hm → ⟪u.1, v⟫_ℂ = 0) : v = 0 := by
  have hlim : Tendsto (fun n : ℕ => ‖(exists_ball_trunc_dom2 hm v n).choose.1‖ ^ 2) atTop (𝓝 (‖v‖ ^ 2)) := by
    have heq (n : ℕ) : ‖(exists_ball_trunc_dom2 hm v n).choose.1‖ ^ 2 =
        ∫ ξ : EuclideanSpace ℝ (Fin 3), ‖(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) n).indicator
          (rapidityFourier1 hm v) ξ‖ ^ 2 := by
      rw [← (rapidityFourier1 hm).norm_map, lp_norm_sq_eq_integral]
      refine integral_congr_ae ?_; filter_upwards [(exists_ball_trunc_dom2 hm v n).choose_spec.2] with ξ hξ; rw [hξ]
    simp_rw [heq, ← (rapidityFourier1 hm).norm_map v, lp_norm_sq_eq_integral]
    refine tendsto_integral_of_dominated_convergence (fun ξ => ‖rapidityFourier1 hm v ξ‖ ^ 2)
      (fun n => ((Lp.aestronglyMeasurable (rapidityFourier1 hm v)).indicator measurableSet_closedBall).norm.pow 2)
      (Lp.memLp (rapidityFourier1 hm v)).norm.integrable_sq
      (fun n => ae_of_all _ fun ξ => by
        by_cases hS : ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) n <;> simp [hS])
      (ae_of_all _ fun ξ => tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖ξ‖) fun n hn => by
        rw [Set.indicator_of_mem (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)))])
  have hzero_n (n : ℕ) : ‖(exists_ball_trunc_dom2 hm v n).choose.1‖ ^ 2 = 0 := by
    have h0 : ⟪(exists_ball_trunc_dom2 hm v n).choose.1, v⟫_ℂ = 0 :=
      hv (exists_ball_trunc_dom2 hm v n).choose (exists_ball_trunc_dom2 hm v n).choose_spec.1
    have heq : ⟪(exists_ball_trunc_dom2 hm v n).choose.1, (exists_ball_trunc_dom2 hm v n).choose.1⟫_ℂ =
        ⟪(exists_ball_trunc_dom2 hm v n).choose.1, v⟫_ℂ := by
      rw [← (rapidityFourier1 hm).inner_map_map, ← (rapidityFourier1 hm).inner_map_map, L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(exists_ball_trunc_dom2 hm v n).choose_spec.2] with ξ hξ
      rw [hξ, RCLike.inner_apply, RCLike.inner_apply]
      by_cases hS : ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) n <;> simp [hS]
    rw [h0, inner_self_eq_norm_sq_to_K] at heq
    exact Complex.ofReal_eq_zero.mp (by simpa [Complex.coe_algebraMap, Complex.ofReal_pow] using heq)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr fun n => (hzero_n n).symm)))

/-- **Uniqueness of the 1-Particle Polar Decomposition `s = j₁ · δ^{1/2}`:**
If `J'` is any antiunitary equivalence on `L²(H_m⁺)` and `D : dom(δ^{1/2}) →ₗ[ℂ] L²(H_m⁺)` is any
positive self-adjoint operator on `dom(δ^{1/2})` satisfying `J' (D ψ) = j₁ (δ^{1/2} ψ)` for all
`ψ ∈ dom(δ^{1/2})`, then `D = δ^{1/2}` and `J' = j₁`. -/
theorem oneParticle_polar_decomposition_unique {m : ℝ} (hm : 0 < m)
    (J' : Lp ℂ 2 (onShellMeasure m) ≃ₗᵢ⋆[ℂ] Lp ℂ 2 (onShellMeasure m))
    (D : deltaOneHalfDomain hm →ₗ[ℂ] Lp ℂ 2 (onShellMeasure m))
    (hD_symm : ∀ ψ χ : deltaOneHalfDomain hm, ⟪D ψ, χ.1⟫_ℂ = ⟪ψ.1, D χ⟫_ℂ)
    (hD_pos : ∀ ψ : deltaOneHalfDomain hm, 0 ≤ (⟪ψ.1, D ψ⟫_ℂ).re ∧ (⟪ψ.1, D ψ⟫_ℂ).im = 0)
    (hD_sa : ∀ {χ η : Lp ℂ 2 (onShellMeasure m)},
      (∀ ψ : deltaOneHalfDomain hm, ⟪D ψ, χ⟫_ℂ = ⟪ψ.1, η⟫_ℂ) →
      ∃ hχ : χ ∈ deltaOneHalfDomain hm, D ⟨χ, hχ⟩ = η)
    (hpol : ∀ ψ : deltaOneHalfDomain hm, J' (D ψ) = wedgeConjOneParticle hm (deltaOneHalf hm ψ)) :
    (∀ ψ : deltaOneHalfDomain hm, D ψ = deltaOneHalf hm ψ) ∧
      (∀ φ : Lp ℂ 2 (onShellMeasure m), J' φ = wedgeConjOneParticle hm φ) := by
  refine antilinear_polar_decomposition_unique (deltaOneHalf hm) D (wedgeConjOneParticle hm) J'
    (deltaOneHalf_symm hm)
    (fun u => ⟨deltaOneHalf_nonneg hm u, by
      have h := (deltaOneHalf_symm hm u u).symm.trans (inner_conj_symm (deltaOneHalf hm u) u.1).symm
      have him := congr_arg Complex.im h
      simp only [Complex.conj_im] at him; linarith⟩)
    ?_ ?_ hD_symm hD_pos hD_sa hpol
    (deltaOneHalfRes hm) ?_ (deltaOneHalfRes_inv hm) ?_ (deltaOneHalf_balakrishnan hm)
    (deltaOneHalf_dom2_dense hm) ?_
  · intro u hu0
    have hre : (⟪u.1, deltaOneHalf hm u⟫_ℂ).re =
        ∫ ξ : EuclideanSpace ℝ (Fin 3), deltaOneHalfWeight ξ * ‖rapidityFourier1 hm u.1 ξ‖ ^ 2 := by
      rw [← (rapidityFourier1 hm).inner_map_map, L2.inner_def,
        show (∫ ξ, ⟪rapidityFourier1 hm u.1 ξ, rapidityFourier1 hm (deltaOneHalf hm u) ξ⟫_ℂ).re =
            ∫ ξ, (⟪rapidityFourier1 hm u.1 ξ, rapidityFourier1 hm (deltaOneHalf hm u) ξ⟫_ℂ).re from
          (Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) _ _)).symm]
      refine integral_congr_ae ?_
      filter_upwards [rapidityFourier1_deltaOneHalf hm u] with ξ hξ
      rw [hξ, RCLike.inner_apply, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, mul_comm (rapidityFourier1 hm u.1 ξ),
        ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hre] at hu0
    have hint : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) => deltaOneHalfWeight ξ * ‖rapidityFourier1 hm u.1 ξ‖ ^ 2) volume := by
      refine (Complex.reCLM.integrable_comp (L2.integrable_inner (𝕜 := ℂ) (rapidityFourier1 hm u.1)
        (rapidityFourier1 hm (deltaOneHalf hm u)))).congr ?_
      filter_upwards [rapidityFourier1_deltaOneHalf hm u] with ξ hξ
      change (⟪rapidityFourier1 hm u.1 ξ, rapidityFourier1 hm (deltaOneHalf hm u) ξ⟫_ℂ).re = _
      rw [hξ, RCLike.inner_apply, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, mul_comm (rapidityFourier1 hm u.1 ξ),
        ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hae := (integral_eq_zero_iff_of_nonneg (fun ξ => by have := deltaOneHalfWeight_pos ξ; positivity) hint).mp hu0
    refine (rapidityFourier1 hm).injective (by rw [map_zero]; exact Lp.ext (by
      filter_upwards [hae, Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))] with ξ h1 h2
      have h0 : ‖rapidityFourier1 hm u.1 ξ‖ ^ 2 = 0 := (mul_eq_zero.mp h1).resolve_left (deltaOneHalfWeight_pos _).ne'
      exact (norm_eq_zero.mp (sq_eq_zero_iff.mp h0)).trans h2.symm))
  · intro χ η hadj
    refine deltaOneHalf_selfAdjoint hm fun ψ => ?_
    have hlim_u : Tendsto (fun n : ℕ => (exists_ball_trunc_dom2 hm ψ.1 n).choose.1) atTop (𝓝 ψ.1) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      have hsq : Tendsto (fun n : ℕ => ‖(exists_ball_trunc_dom2 hm ψ.1 n).choose.1 - ψ.1‖ ^ 2) atTop (𝓝 0) := by
        rw [show (0 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin 3), (0 : ℝ) by simp]
        have heq (n : ℕ) : ‖(exists_ball_trunc_dom2 hm ψ.1 n).choose.1 - ψ.1‖ ^ 2 =
            ∫ ξ : EuclideanSpace ℝ (Fin 3), ‖(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) n).indicator
              (rapidityFourier1 hm ψ.1) ξ - rapidityFourier1 hm ψ.1 ξ‖ ^ 2 := by
          rw [← (rapidityFourier1 hm).norm_map, map_sub, lp_norm_sq_eq_integral]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (rapidityFourier1 hm (exists_ball_trunc_dom2 hm ψ.1 n).choose.1)
              (rapidityFourier1 hm ψ.1), (exists_ball_trunc_dom2 hm ψ.1 n).choose_spec.2] with ξ hs htr
          rw [hs, Pi.sub_apply, htr]
        simp_rw [heq]
        refine tendsto_integral_of_dominated_convergence (fun ξ => ‖rapidityFourier1 hm ψ.1 ξ‖ ^ 2)
          (fun n => (((Lp.aestronglyMeasurable (rapidityFourier1 hm ψ.1)).indicator measurableSet_closedBall).sub
            (Lp.aestronglyMeasurable (rapidityFourier1 hm ψ.1))).norm.pow 2)
          (Lp.memLp (rapidityFourier1 hm ψ.1)).norm.integrable_sq
          (fun n => ae_of_all _ fun ξ => by
            by_cases hS : ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) n <;> simp [hS])
          (ae_of_all _ fun ξ => tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖ξ‖) fun n hn => by
            rw [Set.indicator_of_mem (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hn))),
              sub_self, norm_zero, zero_pow two_ne_zero])
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    have hlim_δ : Tendsto (fun n : ℕ => deltaOneHalf hm (exists_ball_trunc_dom2 hm ψ.1 n).choose) atTop (𝓝 (deltaOneHalf hm ψ)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      have hsq : Tendsto (fun n : ℕ => ‖deltaOneHalf hm (exists_ball_trunc_dom2 hm ψ.1 n).choose - deltaOneHalf hm ψ‖ ^ 2) atTop (𝓝 0) := by
        rw [show (0 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin 3), (0 : ℝ) by simp]
        have heq (n : ℕ) : ‖deltaOneHalf hm (exists_ball_trunc_dom2 hm ψ.1 n).choose - deltaOneHalf hm ψ‖ ^ 2 =
            ∫ ξ : EuclideanSpace ℝ (Fin 3), ‖(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) n).indicator
              (rapidityFourier1 hm (deltaOneHalf hm ψ)) ξ - rapidityFourier1 hm (deltaOneHalf hm ψ) ξ‖ ^ 2 := by
          rw [← (rapidityFourier1 hm).norm_map, map_sub, lp_norm_sq_eq_integral]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (rapidityFourier1 hm (deltaOneHalf hm (exists_ball_trunc_dom2 hm ψ.1 n).choose))
              (rapidityFourier1 hm (deltaOneHalf hm ψ)),
            rapidityFourier1_deltaOneHalf hm (exists_ball_trunc_dom2 hm ψ.1 n).choose,
            rapidityFourier1_deltaOneHalf hm ψ, (exists_ball_trunc_dom2 hm ψ.1 n).choose_spec.2] with ξ hs h1 h2 htr
          rw [hs, Pi.sub_apply, h1, htr]
          by_cases hS : ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) n <;> simp [hS, h2]
        simp_rw [heq]
        refine tendsto_integral_of_dominated_convergence (fun ξ => ‖rapidityFourier1 hm (deltaOneHalf hm ψ) ξ‖ ^ 2)
          (fun n => (((Lp.aestronglyMeasurable (rapidityFourier1 hm (deltaOneHalf hm ψ))).indicator measurableSet_closedBall).sub
            (Lp.aestronglyMeasurable (rapidityFourier1 hm (deltaOneHalf hm ψ)))).norm.pow 2)
          (Lp.memLp (rapidityFourier1 hm (deltaOneHalf hm ψ))).norm.integrable_sq
          (fun n => ae_of_all _ fun ξ => by
            by_cases hS : ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) n <;> simp [hS])
          (ae_of_all _ fun ξ => tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖ξ‖) fun n hn => by
            rw [Set.indicator_of_mem (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hn))),
              sub_self, norm_zero, zero_pow two_ne_zero])
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    exact tendsto_nhds_unique ((continuous_id.inner continuous_const).continuousAt.tendsto.comp hlim_δ)
      (((continuous_id.inner continuous_const).continuousAt.tendsto.comp hlim_u).congr fun n =>
        (hadj (exists_ball_trunc_dom2 hm ψ.1 n).choose (exists_ball_trunc_dom2 hm ψ.1 n).choose_spec.1).symm)
  · intro s hs φ ψ
    rw [← (rapidityFourier1 hm).inner_map_map, ← (rapidityFourier1 hm).inner_map_map, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [rapidityFourier1_deltaOneHalfRes hm s hs φ, rapidityFourier1_deltaOneHalfRes hm s hs ψ] with ξ h1 h2
    rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring
  · intro s hs u hu2 h1 h2
    apply (rapidityFourier1 hm).injective; apply Lp.ext
    filter_upwards [rapidityFourier1_deltaOneHalf hm ⟨deltaOneHalf hm ⟨deltaOneHalfRes hm s hs u.1, h1⟩, h2⟩,
      rapidityFourier1_deltaOneHalf hm ⟨deltaOneHalfRes hm s hs u.1, h1⟩, rapidityFourier1_deltaOneHalfRes hm s hs u.1,
      rapidityFourier1_deltaOneHalfRes hm s hs (deltaOneHalf hm ⟨deltaOneHalf hm u, hu2⟩),
      rapidityFourier1_deltaOneHalf hm ⟨deltaOneHalf hm u, hu2⟩,
      rapidityFourier1_deltaOneHalf hm u] with ξ ha hb hc hd he hf
    rw [ha, hb, hc, hd, he, hf]; ring
  · intro v hv
    obtain ⟨hmem, hδ0⟩ := deltaOneHalf_selfAdjoint hm (χ := v) (η := 0) (fun ψ => by rw [hv ψ, inner_zero_right])
    exact congr_arg Subtype.val (deltaOneHalf_injective hm hδ0)

end
end SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
