/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.ZeroSL2CGaussianMoments

/-!
# Regularized Complex Riesz-Kernel 2D Fourier Identity for `SL(2, ℂ)` Principal Series

Defines the regularized complex Riesz kernel
`principalRegKernel ε ν m z := ‖z‖^{-2 + 2ε} e^{i ν log ‖z‖} (z / ‖z‖)^m` (`0 < ε < 1/2`,
`ν : ℝ`, `m : ℤ`) and its nonzero complex normalization constant `principalRegConst ε ν m ≠ 0`,
and proves the exact 2D bilinear Plancherel identity `principalRegKernel_fourier_identity` on
Schwartz functions `f, g : 𝓢(ℂ, ℂ)`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open Complex Matrix MeasureTheory SchwartzMap FourierTransform
open scoped Matrix InnerProductSpace RealInnerProductSpace ENNReal Topology FourierTransform
noncomputable section

/-- Regularized complex Riesz kernel `K_{ε, ν, m}(z) = ‖z‖^{-2 + 2ε} e^{i ν log ‖z‖} (z / ‖z‖)^m`
for `0 < ε < 1/2`, `ν : ℝ`, `m : ℤ`. -/
def principalRegKernel (ε ν : ℝ) (m : ℤ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else
    ((‖z‖ ^ (-2 + 2 * ε) : ℝ) : ℂ) * Complex.exp (I * ((ν * Real.log ‖z‖ : ℝ) : ℂ)) * (z / (‖z‖ : ℂ)) ^ m

/-- Nonzero complex Fourier normalization constant for `principalRegKernel ε ν m`. -/
def principalRegConst (ε ν : ℝ) (m : ℤ) : ℂ :=
  let k : ℕ := m.natAbs
  let ν' : ℝ := if 0 ≤ m then ν else -ν
  let α : ℂ := (((1 - ε + (k : ℝ) / 2 : ℝ) : ℂ)) - I * ((ν' / 2 : ℝ) : ℂ)
  let c₀ : ℂ := (-I) ^ k * ((Real.pi : ℂ) ^ α / Complex.Gamma α) *
    (Complex.Gamma ((k : ℂ) + 1 - α) / (Real.pi : ℂ) ^ ((k : ℂ) + 1 - α))
  if 0 ≤ m then c₀ else (-1 : ℂ) ^ k * star c₀

lemma principalRegConst_ne_zero {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (ν : ℝ) (m : ℤ) :
    principalRegConst ε ν m ≠ 0 := by
  dsimp only [principalRegConst]
  set k : ℕ := m.natAbs
  set ν' : ℝ := if 0 ≤ m then ν else -ν
  set α : ℂ := (((1 - ε + (k : ℝ) / 2 : ℝ) : ℂ)) - I * ((ν' / 2 : ℝ) : ℂ)
  have hα_re : 0 < α.re := by simp [α]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hβ_re : 0 < ((k : ℂ) + 1 - α).re := by simp [α]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc0 : (-I) ^ k * ((Real.pi : ℂ) ^ α / Complex.Gamma α) *
      (Complex.Gamma ((k : ℂ) + 1 - α) / (Real.pi : ℂ) ^ ((k : ℂ) + 1 - α)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr Complex.I_ne_zero))
      (div_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hpi)) (complex_gamma_ne_zero_of_re_pos hα_re)))
      (div_ne_zero (complex_gamma_ne_zero_of_re_pos hβ_re) (Complex.cpow_ne_zero_iff.mpr (Or.inl hpi)))
  split_ifs
  · exact hc0
  · exact mul_ne_zero (pow_ne_zero k (by norm_num)) (star_ne_zero.mpr hc0)

private lemma r_pow_exp_dom (k : ℕ) :
    ∃ Ck : ℝ, 0 < Ck ∧ ∀ (t : ℝ) (_ : 0 < t) (r : ℝ), 0 ≤ r →
      r ^ k * Real.exp (-Real.pi * t * r ^ 2) ≤ Ck * t ^ (-(k : ℝ) / 2) * Real.exp (-(Real.pi * t / 2) * r ^ 2) := by
  refine ⟨((Nat.factorial k : ℝ) / (Real.pi / 2) ^ ((k : ℝ) / 2)) + 1, by positivity, fun t ht r hr => ?_⟩
  have hu : 0 ≤ (Real.pi * t / 2) * r ^ 2 := by positivity
  have hpow_le : ((Real.pi * t / 2) * r ^ 2) ^ k ≤ (Nat.factorial k : ℝ) * Real.exp ((Real.pi * t / 2) * r ^ 2) := by
    have h1 := Real.pow_div_factorial_le_exp _ hu k
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at h1; linarith
  have hsq_le : r ^ k ≤ ((Nat.factorial k : ℝ) / (Real.pi / 2) ^ ((k : ℝ) / 2)) * t ^ (-(k : ℝ) / 2) *
      Real.exp ((Real.pi * t / 2) * r ^ 2) := by
    have hnonneg : 0 ≤ (Real.pi * t / 2) ^ ((k : ℝ) / 2) * r ^ k := by positivity
    have hsq : ((Real.pi * t / 2) ^ ((k : ℝ) / 2) * r ^ k) ^ 2 = ((Real.pi * t / 2) * r ^ 2) ^ k := by
      rw [mul_pow, ← Real.rpow_natCast ((Real.pi * t / 2) ^ ((k : ℝ) / 2)) 2,
        ← Real.rpow_mul (by positivity), Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero,
        Real.rpow_natCast, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 k]
    have h1 : (Real.pi * t / 2) ^ ((k : ℝ) / 2) * r ^ k ≤ (Nat.factorial k : ℝ) * Real.exp ((Real.pi * t / 2) * r ^ 2) := by
      have hfac1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have hexp1 : (1 : ℝ) ≤ Real.exp ((Real.pi * t / 2) * r ^ 2) := Real.one_le_exp hu
      have hprod1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) * Real.exp ((Real.pi * t / 2) * r ^ 2) := one_le_mul_of_one_le_of_one_le hfac1 hexp1
      have hsq2 : ((Real.pi * t / 2) ^ ((k : ℝ) / 2) * r ^ k) ^ 2 ≤ ((Nat.factorial k : ℝ) * Real.exp ((Real.pi * t / 2) * r ^ 2)) ^ 2 := by
        rw [hsq]; exact hpow_le.trans (le_self_pow₀ hprod1 two_ne_zero)
      nlinarith [sq_nonneg ((Real.pi * t / 2) ^ ((k : ℝ) / 2) * r ^ k - (Nat.factorial k : ℝ) * Real.exp ((Real.pi * t / 2) * r ^ 2))]
    have hrew : Real.pi * t / 2 = (Real.pi / 2) * t := by ring
    rw [hrew, Real.mul_rpow (by positivity) ht.le] at h1
    have hpi2 : 0 < (Real.pi / 2) ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
    have ht2 : 0 < t ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos ht _
    have h2 : r ^ k ≤ ((Nat.factorial k : ℝ) * Real.exp (((Real.pi / 2) * t) * r ^ 2)) / ((Real.pi / 2) ^ ((k : ℝ) / 2) * t ^ ((k : ℝ) / 2)) :=
      (le_div_iff₀' (mul_pos hpi2 ht2)).mpr (by linarith)
    refine h2.trans_eq ?_
    rw [← hrew, div_eq_mul_inv, mul_inv, show -(k : ℝ) / 2 = -((k : ℝ) / 2) by ring, Real.rpow_neg ht.le]; ring
  calc r ^ k * Real.exp (-Real.pi * t * r ^ 2)
      ≤ (((Nat.factorial k : ℝ) / (Real.pi / 2) ^ ((k : ℝ) / 2)) * t ^ (-(k : ℝ) / 2) * Real.exp ((Real.pi * t / 2) * r ^ 2)) *
          Real.exp (-Real.pi * t * r ^ 2) := mul_le_mul_of_nonneg_right hsq_le (Real.exp_pos _).le
    _ = ((Nat.factorial k : ℝ) / (Real.pi / 2) ^ ((k : ℝ) / 2)) * t ^ (-(k : ℝ) / 2) * Real.exp (-(Real.pi * t / 2) * r ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ (((Nat.factorial k : ℝ) / (Real.pi / 2) ^ ((k : ℝ) / 2)) + 1) * t ^ (-(k : ℝ) / 2) * Real.exp (-(Real.pi * t / 2) * r ^ 2) := by
          have : 0 ≤ t ^ (-(k : ℝ) / 2) * Real.exp (-(Real.pi * t / 2) * r ^ 2) := by positivity
          nlinarith

private lemma principalRegKernel_L_integrable {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (ν : ℝ) (k : ℕ) (f g : 𝓢(ℂ, ℂ)) :
    let α : ℂ := (((1 - ε + (k : ℝ) / 2 : ℝ) : ℂ)) - I * ((ν / 2 : ℝ) : ℂ)
    Integrable (fun p : ℝ × ℂ × ℂ =>
      ((p.1 : ℂ) ^ (α - 1)) * (p.2.1 - p.2.2) ^ k * ((Real.exp (-Real.pi * p.1 * ‖p.2.1 - p.2.2‖ ^ 2) : ℝ) : ℂ) *
        star (f p.2.1) * g p.2.2) ((volume.restrict (Set.Ioi 0)).prod (volume.prod volume)) := by
  set α : ℂ := (((1 - ε + (k : ℝ) / 2 : ℝ) : ℂ)) - I * ((ν / 2 : ℝ) : ℂ)
  let μt : Measure ℝ := volume.restrict (Set.Ioi 0)
  have hnorm_tpow (t : ℝ) (ht : 0 < t) (s : ℂ) : ‖(t : ℂ) ^ s‖ = t ^ s.re :=
    Complex.norm_cpow_eq_rpow_re_of_pos ht s
  obtain ⟨Ck, hCk0, hCk⟩ := r_pow_exp_dom k
  obtain ⟨Mg, hMg0, hMg⟩ := schwartz_bounded_c g
  have hL_meas : AEStronglyMeasurable (fun p : ℝ × ℂ × ℂ =>
      ((p.1 : ℂ) ^ (α - 1)) * (p.2.1 - p.2.2) ^ k * ((Real.exp (-Real.pi * p.1 * ‖p.2.1 - p.2.2‖ ^ 2) : ℝ) : ℂ) *
        star (f p.2.1) * g p.2.2) (μt.prod (volume.prod volume)) := by
    have hm1 : Measurable fun p : ℝ × ℂ × ℂ => ((p.1 : ℂ) ^ (α - 1)) :=
      (Complex.continuous_ofReal.measurable.comp measurable_fst).pow_const (α - 1)
    have hc2 : Continuous fun p : ℝ × ℂ × ℂ =>
        (p.2.1 - p.2.2) ^ k * ((Real.exp (-Real.pi * p.1 * ‖p.2.1 - p.2.2‖ ^ 2) : ℝ) : ℂ) * star (f p.2.1) * g p.2.2 :=
      ((((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)).pow k).mul
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          ((continuous_const.mul continuous_fst).mul
            ((continuous_norm.comp ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd))).pow 2))))).mul
        (f.continuous.star.comp (continuous_fst.comp continuous_snd)) |>.mul
        (g.continuous.comp (continuous_snd.comp continuous_snd))
    exact (hm1.aestronglyMeasurable.mul hc2.aestronglyMeasurable).congr (ae_of_all _ fun p => by dsimp only [Pi.mul_apply]; ring)
  refine ⟨hL_meas, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hL_meas.enorm]
  set If : ℝ := ∫ z : ℂ, ‖f z‖ ∂volume; set Ig : ℝ := ∫ w : ℂ, ‖g w‖ ∂volume
  have hIf : 0 ≤ If := integral_nonneg fun _ => norm_nonneg _
  have hIg : 0 ≤ Ig := integral_nonneg fun _ => norm_nonneg _
  have hbd_int : IntegrableOn (fun t : ℝ => if t ≤ 1 then t ^ (-ε) * (Ck * (If * Ig)) else t ^ (-ε - 1) * (2 * Ck * (If * Mg))) (Set.Ioi 0) volume := by
    rw [show Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 from (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
    refine IntegrableOn.union
      (IntegrableOn.congr_fun (((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -ε)).1).mul_const (Ck * (If * Ig)))
        (fun t ht => by simp [ht.2]) measurableSet_Ioc)
      (IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt (show -ε - 1 < -1 by linarith) zero_lt_one).mul_const (2 * Ck * (If * Mg)))
        (fun t ht => by simp [not_le.mpr (Set.mem_Ioi.mp ht)]) measurableSet_Ioi)
  calc ∫⁻ t : ℝ, _ ∂μt
      ≤ ∫⁻ t : ℝ, ENNReal.ofReal (if t ≤ 1 then t ^ (-ε) * (Ck * (If * Ig)) else t ^ (-ε - 1) * (2 * Ck * (If * Mg))) ∂μt := by
        refine lintegral_mono_ae ?_; filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        have hpow_simp : t ^ (α - 1).re * t ^ (-(k : ℝ) / 2) = t ^ (-ε) := by
          rw [← Real.rpow_add ht0]; congr 1; simp [α]; ring
        have hpt (p : ℂ × ℂ) : ‖((t : ℂ) ^ (α - 1)) * (p.1 - p.2) ^ k * ((Real.exp (-Real.pi * t * ‖p.1 - p.2‖ ^ 2) : ℝ) : ℂ) *
            star (f p.1) * g p.2‖ₑ ≤
            ENNReal.ofReal (Ck * t ^ (-ε)) * ENNReal.ofReal (Real.exp (-(Real.pi * t / 2) * ‖p.1 - p.2‖ ^ 2) * (‖f p.1‖ * ‖g p.2‖)) := by
          rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_star,
            hnorm_tpow t ht0 (α - 1)]
          calc t ^ (α - 1).re * ‖p.1 - p.2‖ ^ k * Real.exp (-Real.pi * t * ‖p.1 - p.2‖ ^ 2) * ‖f p.1‖ * ‖g p.2‖
              = t ^ (α - 1).re * (‖p.1 - p.2‖ ^ k * Real.exp (-Real.pi * t * ‖p.1 - p.2‖ ^ 2)) * (‖f p.1‖ * ‖g p.2‖) := by ring
            _ ≤ t ^ (α - 1).re * (Ck * t ^ (-(k : ℝ) / 2) * Real.exp (-(Real.pi * t / 2) * ‖p.1 - p.2‖ ^ 2)) * (‖f p.1‖ * ‖g p.2‖) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCk t ht0 _ (norm_nonneg _)) (Real.rpow_nonneg ht0.le _)) (by positivity)
            _ = (Ck * (t ^ (α - 1).re * t ^ (-(k : ℝ) / 2))) * (Real.exp (-(Real.pi * t / 2) * ‖p.1 - p.2‖ ^ 2) * (‖f p.1‖ * ‖g p.2‖)) := by ring
            _ = _ := by rw [hpow_simp]
        refine (lintegral_mono hpt).trans ?_; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        split_ifs with ht1
        · calc ENNReal.ofReal (Ck * t ^ (-ε)) * _
              ≤ ENNReal.ofReal (Ck * t ^ (-ε)) * ∫⁻ p : ℂ × ℂ, ENNReal.ofReal (‖f p.1‖ * ‖g p.2‖) ∂(volume.prod volume) :=
                mul_le_mul_right (lintegral_mono fun p => ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (by positivity)
                  (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [mul_pos Real.pi_pos ht0]) (sq_nonneg _))))) _
            _ = ENNReal.ofReal (Ck * t ^ (-ε)) * ENNReal.ofReal (If * Ig) := by
                congr 1; rw [← ofReal_integral_eq_lintegral_ofReal (f.integrable.norm.mul_prod g.integrable.norm) (ae_of_all _ fun _ => by positivity)]
                congr 1; exact integral_prod_mul (fun z : ℂ => ‖f z‖) (fun w : ℂ => ‖g w‖)
            _ = ENNReal.ofReal (t ^ (-ε) * (Ck * (If * Ig))) := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        · have hgauss_w (z : ℂ) : ∫⁻ w : ℂ, ENNReal.ofReal (Real.exp (-(Real.pi * t / 2) * ‖z - w‖ ^ 2)) ∂volume = ENNReal.ofReal (2 * t⁻¹) := by
            have hI : ∫ w : ℂ, Real.exp (-(Real.pi * t / 2) * ‖z - w‖ ^ 2) ∂volume = 2 * t⁻¹ := by
              have h2 : ∫ w : ℂ, Real.exp (-(Real.pi * t / 2) * ‖z - w‖ ^ 2) ∂volume =
                  ∫ u : ℂ, Real.exp (-Real.pi * (t / 2) * ‖u‖ ^ 2) ∂volume := by
                have := integral_sub_left_eq_self (fun u : ℂ => Real.exp (-(Real.pi * t / 2) * ‖u‖ ^ 2)) volume z
                rw [this]; refine integral_congr_ae (ae_of_all _ fun u => by dsimp only; congr 1; ring)
              rw [h2]; have h3 := integral_complex_gaussian_exp (half_pos ht0) 0 0
              simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
                norm_zero, zero_pow two_ne_zero, zero_div, Real.exp_zero, Complex.ofReal_one, mul_one] at h3
              have hof : ∫ u : ℂ, ((Real.exp (-Real.pi * (t / 2) * ‖u‖ ^ 2) : ℝ) : ℂ) ∂volume =
                  ((∫ u : ℂ, Real.exp (-Real.pi * (t / 2) * ‖u‖ ^ 2) ∂volume : ℝ) : ℂ) := integral_ofReal
              rw [hof] at h3
              have h4 : ((∫ u : ℂ, Real.exp (-Real.pi * (t / 2) * ‖u‖ ^ 2) ∂volume : ℝ) : ℂ) = ((2 * t⁻¹ : ℝ) : ℂ) := by
                rw [h3]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr ht0.ne']
              exact Complex.ofReal_injective h4
            rw [← hI]
            have hint_u : Integrable (fun u : ℂ => Real.exp (-(Real.pi * t / 2) * ‖u‖ ^ 2)) volume :=
              (integrable_norm_pow_exp_gaussian (half_pos ht0) 0 0).congr (ae_of_all _ fun u => by
                dsimp only; rw [pow_zero, one_mul, zero_mul, zero_sub]; congr 1; ring)
            exact (ofReal_integral_eq_lintegral_ofReal (hint_u.comp_sub_left z) (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm
          have hstep : ∫⁻ p : ℂ × ℂ, ENNReal.ofReal (Real.exp (-(Real.pi * t / 2) * ‖p.1 - p.2‖ ^ 2) * (‖f p.1‖ * ‖g p.2‖)) ∂(volume.prod volume) ≤
              ENNReal.ofReal (2 * t⁻¹ * (If * Mg)) := by
            calc _ ≤ ∫⁻ p : ℂ × ℂ, ENNReal.ofReal (‖f p.1‖ * Mg) * ENNReal.ofReal (Real.exp (-(Real.pi * t / 2) * ‖p.1 - p.2‖ ^ 2)) ∂(volume.prod volume) := by
                  refine lintegral_mono fun ⟨z, w⟩ => ?_; rw [← ENNReal.ofReal_mul (by positivity)]
                  exact ENNReal.ofReal_le_ofReal (by have := mul_le_mul_of_nonneg_left (hMg w) (norm_nonneg (f z)); nlinarith [Real.exp_pos (-(Real.pi * t / 2) * ‖z - w‖ ^ 2)])
              _ = ENNReal.ofReal (2 * t⁻¹) * ∫⁻ z : ℂ, ENNReal.ofReal (‖f z‖ * Mg) ∂volume := by
                  rw [lintegral_prod _ (by fun_prop)]
                  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hgauss_w, mul_comm _ (ENNReal.ofReal (2 * t⁻¹))]
                  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
              _ = ENNReal.ofReal (2 * t⁻¹ * (If * Mg)) := by
                  rw [← ofReal_integral_eq_lintegral_ofReal (f.integrable.norm.mul_const Mg) (ae_of_all _ fun _ => by positivity),
                    integral_mul_const, ← ENNReal.ofReal_mul (by positivity)]
          calc ENNReal.ofReal (Ck * t ^ (-ε)) * _ ≤ ENNReal.ofReal (Ck * t ^ (-ε)) * ENNReal.ofReal (2 * t⁻¹ * (If * Mg)) := by gcongr
            _ = ENNReal.ofReal (t ^ (-ε - 1) * (2 * Ck * (If * Mg))) := by
                rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
                have hte : t ^ (-ε) * t⁻¹ = t ^ (-ε - 1) := by rw [← Real.rpow_neg_one t, ← Real.rpow_add ht0]; ring_nf
                linear_combination (2 * Ck * (If * Mg)) * hte
    _ < ∞ := (hasFiniteIntegral_iff_ofReal (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht; split_ifs <;> positivity)).mp hbd_int.hasFiniteIntegral

private lemma principalRegKernel_R_integrable {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (ν : ℝ) (k : ℕ) (f g : 𝓢(ℂ, ℂ)) :
    let α : ℂ := (((1 - ε + (k : ℝ) / 2 : ℝ) : ℂ)) - I * ((ν / 2 : ℝ) : ℂ)
    let β : ℂ := (k : ℂ) + 1 - α
    Integrable (fun p : ℝ × ℂ =>
      ((p.1 : ℂ) ^ (-β - 1)) * p.2 ^ k * ((Real.exp (-Real.pi * ‖p.2‖ ^ 2 / p.1) : ℝ) : ℂ) *
        star ((𝓕 f) p.2) * (𝓕 g) p.2) ((volume.restrict (Set.Ioi 0)).prod volume) := by
  set α : ℂ := (((1 - ε + (k : ℝ) / 2 : ℝ) : ℂ)) - I * ((ν / 2 : ℝ) : ℂ)
  set β : ℂ := (k : ℂ) + 1 - α
  let μt : Measure ℝ := volume.restrict (Set.Ioi 0)
  have hnorm_tpow (t : ℝ) (ht : 0 < t) (s : ℂ) : ‖(t : ℂ) ^ s‖ = t ^ s.re :=
    Complex.norm_cpow_eq_rpow_re_of_pos ht s
  obtain ⟨Ck, hCk0, hCk⟩ := r_pow_exp_dom k
  obtain ⟨Mff, hMff0, hMff⟩ := schwartz_bounded_c (𝓕 f)
  obtain ⟨Mfg, hMfg0, hMfg⟩ := schwartz_bounded_c (𝓕 g)
  have hR_meas : AEStronglyMeasurable (fun p : ℝ × ℂ =>
      ((p.1 : ℂ) ^ (-β - 1)) * p.2 ^ k * ((Real.exp (-Real.pi * ‖p.2‖ ^ 2 / p.1) : ℝ) : ℂ) *
        star ((𝓕 f) p.2) * (𝓕 g) p.2) (μt.prod volume) := by
    have hm1 : Measurable fun p : ℝ × ℂ => ((p.1 : ℂ) ^ (-β - 1)) :=
      (Complex.continuous_ofReal.measurable.comp measurable_fst).pow_const (-β - 1)
    have hm2 : Measurable fun p : ℝ × ℂ =>
        p.2 ^ k * ((Real.exp (-Real.pi * ‖p.2‖ ^ 2 / p.1) : ℝ) : ℂ) * star ((𝓕 f) p.2) * (𝓕 g) p.2 :=
      (((measurable_snd.pow_const k).mul (Complex.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp ((measurable_const.mul ((continuous_norm.comp continuous_snd).measurable.pow_const 2)).div measurable_fst)))).mul
        ((𝓕 f).continuous.star.measurable.comp measurable_snd)).mul ((𝓕 g).continuous.measurable.comp measurable_snd)
    exact (hm1.aestronglyMeasurable.mul hm2.aestronglyMeasurable).congr (ae_of_all _ fun p => by dsimp only [Pi.mul_apply]; ring)
  refine ⟨hR_meas, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hR_meas.enorm]
  have hfg_int : Integrable (fun ξ : ℂ => ‖(𝓕 f) ξ‖ * ‖(𝓕 g) ξ‖) volume :=
    ((𝓕 f).integrable.norm.mul_const Mfg).mono' ((𝓕 f).continuous.norm.aestronglyMeasurable.mul (𝓕 g).continuous.norm.aestronglyMeasurable)
      (ae_of_all _ fun ξ => by rw [Real.norm_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left (hMfg ξ) (norm_nonneg _))
  set Ifg : ℝ := ∫ ξ : ℂ, ‖(𝓕 f) ξ‖ * ‖(𝓕 g) ξ‖ ∂volume
  have hIfg : 0 ≤ Ifg := integral_nonneg fun _ => by positivity
  have hbd_int : IntegrableOn (fun t : ℝ => if t ≤ 1 then t ^ (-ε) * (2 * Ck * (Mff * Mfg)) else t ^ (-ε - 1) * (Ck * Ifg)) (Set.Ioi 0) volume := by
    rw [show Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 from (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
    refine IntegrableOn.union
      (IntegrableOn.congr_fun (((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -ε)).1).mul_const (2 * Ck * (Mff * Mfg)))
        (fun t ht => by simp [ht.2]) measurableSet_Ioc)
      (IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt (show -ε - 1 < -1 by linarith) zero_lt_one).mul_const (Ck * Ifg))
        (fun t ht => by simp [not_le.mpr (Set.mem_Ioi.mp ht)]) measurableSet_Ioi)
  calc ∫⁻ t : ℝ, _ ∂μt
      ≤ ∫⁻ t : ℝ, ENNReal.ofReal (if t ≤ 1 then t ^ (-ε) * (2 * Ck * (Mff * Mfg)) else t ^ (-ε - 1) * (Ck * Ifg)) ∂μt := by
        refine lintegral_mono_ae ?_; filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        have hpow_simp : t ^ (-β - 1).re * (t⁻¹) ^ (-(k : ℝ) / 2) = t ^ (-ε - 1) := by
          rw [Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le, ← Real.rpow_add ht0]; congr 1; simp [β, α]; ring
        have hpt (ξ : ℂ) : ‖((t : ℂ) ^ (-β - 1)) * ξ ^ k * ((Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ) *
            star ((𝓕 f) ξ) * (𝓕 g) ξ‖ₑ ≤
            ENNReal.ofReal (Ck * t ^ (-ε - 1)) * ENNReal.ofReal (Real.exp (-(Real.pi / (2 * t)) * ‖ξ‖ ^ 2) * (‖(𝓕 f) ξ‖ * ‖(𝓕 g) ξ‖)) := by
          rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_star,
            hnorm_tpow t ht0 (-β - 1)]
          have hck := hCk t⁻¹ (inv_pos.mpr ht0) ‖ξ‖ (norm_nonneg ξ)
          rw [show -Real.pi * t⁻¹ * ‖ξ‖ ^ 2 = -Real.pi * ‖ξ‖ ^ 2 / t by ring,
            show -(Real.pi * t⁻¹ / 2) * ‖ξ‖ ^ 2 = -(Real.pi / (2 * t)) * ‖ξ‖ ^ 2 by ring] at hck
          calc t ^ (-β - 1).re * ‖ξ‖ ^ k * Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) * ‖(𝓕 f) ξ‖ * ‖(𝓕 g) ξ‖
              = t ^ (-β - 1).re * (‖ξ‖ ^ k * Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t)) * (‖(𝓕 f) ξ‖ * ‖(𝓕 g) ξ‖) := by ring
            _ ≤ t ^ (-β - 1).re * (Ck * (t⁻¹) ^ (-(k : ℝ) / 2) * Real.exp (-(Real.pi / (2 * t)) * ‖ξ‖ ^ 2)) * (‖(𝓕 f) ξ‖ * ‖(𝓕 g) ξ‖) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hck (Real.rpow_nonneg ht0.le _)) (by positivity)
            _ = (Ck * (t ^ (-β - 1).re * (t⁻¹) ^ (-(k : ℝ) / 2))) * (Real.exp (-(Real.pi / (2 * t)) * ‖ξ‖ ^ 2) * (‖(𝓕 f) ξ‖ * ‖(𝓕 g) ξ‖)) := by ring
            _ = _ := by rw [hpow_simp]
        refine (lintegral_mono hpt).trans ?_; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        split_ifs with ht1
        · have hgauss_xi : ∫⁻ ξ : ℂ, ENNReal.ofReal (Real.exp (-(Real.pi / (2 * t)) * ‖ξ‖ ^ 2)) ∂volume = ENNReal.ofReal (2 * t) := by
            have hI' : ∫ ξ : ℂ, Real.exp (-(Real.pi / (2 * t)) * ‖ξ‖ ^ 2) ∂volume = 2 * t := by
              have h3 := integral_complex_gaussian_exp (inv_pos.mpr (mul_pos two_pos ht0)) 0 0
              simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
                norm_zero, zero_pow two_ne_zero, zero_div, Real.exp_zero, Complex.ofReal_one, mul_one,
                Complex.ofReal_inv, inv_inv] at h3
              have hof : ∫ ξ : ℂ, ((Real.exp (-Real.pi * (2 * t)⁻¹ * ‖ξ‖ ^ 2) : ℝ) : ℂ) ∂volume =
                  ((∫ ξ : ℂ, Real.exp (-Real.pi * (2 * t)⁻¹ * ‖ξ‖ ^ 2) ∂volume : ℝ) : ℂ) := integral_ofReal
              rw [hof] at h3
              have h4 : ((∫ ξ : ℂ, Real.exp (-Real.pi * (2 * t)⁻¹ * ‖ξ‖ ^ 2) ∂volume : ℝ) : ℂ) = ((2 * t : ℝ) : ℂ) := by
                rw [h3]
              conv_rhs => rw [← Complex.ofReal_injective h4]
              refine integral_congr_ae (ae_of_all _ fun ξ => by dsimp only; congr 1; ring)
            conv_rhs => rw [← hI']
            have hint_xi : Integrable (fun ξ : ℂ => Real.exp (-(Real.pi / (2 * t)) * ‖ξ‖ ^ 2)) volume :=
              (integrable_norm_pow_exp_gaussian (inv_pos.mpr (mul_pos two_pos ht0)) 0 0).congr (ae_of_all _ fun ξ => by
                dsimp only; rw [pow_zero, one_mul, zero_mul, zero_sub]; congr 1; ring)
            exact (ofReal_integral_eq_lintegral_ofReal hint_xi (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm
          calc ENNReal.ofReal (Ck * t ^ (-ε - 1)) * _
              ≤ ENNReal.ofReal (Ck * t ^ (-ε - 1)) * (ENNReal.ofReal (Mff * Mfg) * ∫⁻ ξ : ℂ, ENNReal.ofReal (Real.exp (-(Real.pi / (2 * t)) * ‖ξ‖ ^ 2)) ∂volume) := by
                gcongr; rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; refine lintegral_mono fun ξ => ?_
                rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal (by
                  have := mul_le_mul (hMff ξ) (hMfg ξ) (norm_nonneg _) hMff0; nlinarith [Real.exp_pos (-(Real.pi / (2 * t)) * ‖ξ‖ ^ 2)])
            _ = ENNReal.ofReal (t ^ (-ε) * (2 * Ck * (Mff * Mfg))) := by
                rw [hgauss_xi, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 1
                have hte : t ^ (-ε - 1) * t = t ^ (-ε) := by
                  calc t ^ (-ε - 1) * t = t ^ (-ε - 1) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
                    _ = t ^ ((-ε - 1) + 1) := (Real.rpow_add ht0 _ _).symm
                    _ = t ^ (-ε) := by ring_nf
                linear_combination (2 * Ck * (Mff * Mfg)) * hte
        · calc ENNReal.ofReal (Ck * t ^ (-ε - 1)) * _
              ≤ ENNReal.ofReal (Ck * t ^ (-ε - 1)) * ∫⁻ ξ : ℂ, ENNReal.ofReal (‖(𝓕 f) ξ‖ * ‖(𝓕 g) ξ‖) ∂volume :=
                mul_le_mul_right (lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (by positivity)
                  (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [div_pos Real.pi_pos (mul_pos two_pos ht0)]) (sq_nonneg _))))) _
            _ = ENNReal.ofReal (t ^ (-ε - 1) * (Ck * Ifg)) := by
                rw [← ofReal_integral_eq_lintegral_ofReal hfg_int (ae_of_all _ fun _ => by positivity),
                  ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ < ∞ := (hasFiniteIntegral_iff_ofReal (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht; split_ifs <;> positivity)).mp hbd_int.hasFiniteIntegral

private lemma principalRegKernel_fourier_nat {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (ν : ℝ) (k : ℕ) (f g : 𝓢(ℂ, ℂ)) :
    ∫ z : ℂ, ∫ w : ℂ, principalRegKernel ε ν (k : ℤ) (z - w) * star (f z) * g w ∂volume ∂volume =
      principalRegConst ε ν (k : ℤ) *
        ∫ ξ : ℂ, ((‖ξ‖ ^ (-2 * ε) : ℝ) : ℂ) * Complex.exp (I * ((-ν * Real.log ‖ξ‖ : ℝ) : ℂ)) *
          (ξ / (‖ξ‖ : ℂ)) ^ (k : ℤ) * star (((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 g : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ ∂volume := by
  set α : ℂ := (((1 - ε + (k : ℝ) / 2 : ℝ) : ℂ)) - I * ((ν / 2 : ℝ) : ℂ)
  set β : ℂ := (k : ℂ) + 1 - α
  have hα_pos : 0 < α.re := by simp [α]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hβ_pos : 0 < β.re := by simp [β, α]; linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨Ck, hCk0, hCk⟩ := r_pow_exp_dom k
  have hL_int := principalRegKernel_L_integrable hε0 hε1 ν k f g
  have hR_int := principalRegKernel_R_integrable hε0 hε1 ν k f g
  have hmid : ∫ t in Set.Ioi (0 : ℝ), ∫ p : ℂ × ℂ,
        ((t : ℂ) ^ (α - 1)) * (p.1 - p.2) ^ k * ((Real.exp (-Real.pi * t * ‖p.1 - p.2‖ ^ 2) : ℝ) : ℂ) *
          star (f p.1) * g p.2 ∂(volume.prod volume) =
      (-I) ^ k * ∫ t in Set.Ioi (0 : ℝ), ∫ ξ : ℂ,
        ((t : ℂ) ^ (-β - 1)) * ξ ^ k * ((Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ) *
          star ((𝓕 f) ξ) * (𝓕 g) ξ ∂volume := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ht
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    have hp_int : Integrable (fun p : ℂ × ℂ =>
        (p.1 - p.2) ^ k * ((Real.exp (-Real.pi * t * ‖p.1 - p.2‖ ^ 2) : ℝ) : ℂ) * star (f p.1) * g p.2) (volume.prod volume) := by
      have hbd : Integrable (fun p : ℂ × ℂ => (Ck * t ^ (-(k : ℝ) / 2)) * (‖f p.1‖ * ‖g p.2‖)) (volume.prod volume) :=
        (f.integrable.norm.mul_prod g.integrable.norm).const_mul _
      refine hbd.mono' (by fun_prop) (ae_of_all _ fun p => ?_)
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_star]
      have h1 := hCk t ht0 ‖p.1 - p.2‖ (norm_nonneg _)
      have he1 : Real.exp (-(Real.pi * t / 2) * ‖p.1 - p.2‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [mul_pos Real.pi_pos ht0]) (sq_nonneg _))
      have h2 : ‖p.1 - p.2‖ ^ k * Real.exp (-Real.pi * t * ‖p.1 - p.2‖ ^ 2) ≤ Ck * t ^ (-(k : ℝ) / 2) :=
        h1.trans (mul_le_of_le_one_right (by positivity) he1)
      calc ‖p.1 - p.2‖ ^ k * Real.exp (-Real.pi * t * ‖p.1 - p.2‖ ^ 2) * ‖f p.1‖ * ‖g p.2‖
          = (‖p.1 - p.2‖ ^ k * Real.exp (-Real.pi * t * ‖p.1 - p.2‖ ^ 2)) * (‖f p.1‖ * ‖g p.2‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)
    have hmul_out : ∫ p : ℂ × ℂ, ((t : ℂ) ^ (α - 1)) * (p.1 - p.2) ^ k * ((Real.exp (-Real.pi * t * ‖p.1 - p.2‖ ^ 2) : ℝ) : ℂ) *
          star (f p.1) * g p.2 ∂(volume.prod volume) =
        ((t : ℂ) ^ (α - 1)) * ∫ z : ℂ, ∫ w : ℂ, (z - w) ^ k * ((Real.exp (-Real.pi * t * ‖z - w‖ ^ 2) : ℝ) : ℂ) * star (f z) * g w ∂volume ∂volume := by
      rw [← integral_prod _ hp_int, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun p => by ring)
    rw [hmul_out, gaussian_zpow_conv_fourier_eq ht0 k f g, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    have htpow : ((t : ℂ) ^ (α - 1)) * ((t : ℂ)⁻¹) ^ (k + 1) = (t : ℂ) ^ (-β - 1) := by
      rw [inv_pow, ← Complex.cpow_natCast (t : ℂ) (k + 1), ← Complex.cpow_neg, ← Complex.cpow_add _ _ ht_ne]
      congr 1; simp [β]; ring
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only; rw [← htpow]; ring
  have hLHS : ∫ z : ℂ, ∫ w : ℂ, principalRegKernel ε ν (k : ℤ) (z - w) * star (f z) * g w ∂volume ∂volume =
      ((Real.pi : ℂ) ^ α / Complex.Gamma α) *
        ∫ t in Set.Ioi (0 : ℝ), ∫ p : ℂ × ℂ,
          ((t : ℂ) ^ (α - 1)) * (p.1 - p.2) ^ k * ((Real.exp (-Real.pi * t * ‖p.1 - p.2‖ ^ 2) : ℝ) : ℂ) *
            star (f p.1) * g p.2 ∂(volume.prod volume) := by
    have hFub1 : ∫ t in Set.Ioi (0 : ℝ), ∫ p : ℂ × ℂ,
          ((t : ℂ) ^ (α - 1)) * (p.1 - p.2) ^ k * ((Real.exp (-Real.pi * t * ‖p.1 - p.2‖ ^ 2) : ℝ) : ℂ) *
            star (f p.1) * g p.2 ∂(volume.prod volume) =
        ∫ p : ℂ × ℂ, (∫ t in Set.Ioi (0 : ℝ),
          ((t : ℂ) ^ (α - 1)) * (p.1 - p.2) ^ k * ((Real.exp (-Real.pi * t * ‖p.1 - p.2‖ ^ 2) : ℝ) : ℂ) *
            star (f p.1) * g p.2) ∂(volume.prod volume) :=
      (integral_prod _ hL_int).symm.trans (integral_prod_symm _ hL_int)
    have hFub2 : ∫ p : ℂ × ℂ, (∫ t in Set.Ioi (0 : ℝ),
          ((t : ℂ) ^ (α - 1)) * (p.1 - p.2) ^ k * ((Real.exp (-Real.pi * t * ‖p.1 - p.2‖ ^ 2) : ℝ) : ℂ) *
            star (f p.1) * g p.2) ∂(volume.prod volume) =
        ∫ z : ℂ, ∫ w : ℂ, (∫ t in Set.Ioi (0 : ℝ),
          ((t : ℂ) ^ (α - 1)) * (z - w) ^ k * ((Real.exp (-Real.pi * t * ‖z - w‖ ^ 2) : ℝ) : ℂ) *
            star (f z) * g w) ∂volume ∂volume :=
      integral_prod _ hL_int.integral_prod_right
    rw [hFub1, hFub2, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_); dsimp only; rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (show (volume : Measure ℂ) {w | ¬ w ≠ z} = 0 by simp)] with w hw
    have hne : z - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
    have hker_eq : principalRegKernel ε ν (k : ℤ) (z - w) = (z - w) ^ k * ((‖z - w‖ : ℂ) ^ (-2 * α)) := by
      simp only [principalRegKernel, hne, ↓reduceIte, zpow_natCast, div_pow]
      have hnp : (0 : ℝ) < ‖z - w‖ := norm_pos_iff.mpr hne
      have hcp : (‖z - w‖ : ℂ) ^ (-2 * α) =
          ((‖z - w‖ ^ (-2 + 2 * ε - (k : ℝ)) : ℝ) : ℂ) * Complex.exp (I * ((ν * Real.log ‖z - w‖ : ℝ) : ℂ)) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hnp.ne'), ← Complex.ofReal_log hnp.le,
          Real.rpow_def_of_pos hnp, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; simp only [α]; push_cast; ring
      have hrp : ‖z - w‖ ^ (-2 + 2 * ε - (k : ℝ)) = ‖z - w‖ ^ (-2 + 2 * ε) * (‖z - w‖ ^ k)⁻¹ := by
        rw [← Real.rpow_natCast ‖z - w‖ k, ← Real.rpow_neg hnp.le, ← Real.rpow_add hnp]; rfl
      rw [hcp, hrp]; push_cast; rw [div_eq_mul_inv]; ring
    rw [hker_eq, complex_riesz_gaussian_integral hα_pos hne]
    simp only [mul_assoc, ← integral_const_mul, ← integral_mul_const]
    congr 1; ext t; ring
  have hRHS : ∫ t in Set.Ioi (0 : ℝ), ∫ ξ : ℂ,
        ((t : ℂ) ^ (-β - 1)) * ξ ^ k * ((Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ) *
          star ((𝓕 f) ξ) * (𝓕 g) ξ ∂volume =
      (Complex.Gamma β / (Real.pi : ℂ) ^ β) *
        ∫ ξ : ℂ, ((‖ξ‖ ^ (-2 * ε) : ℝ) : ℂ) * Complex.exp (I * ((-ν * Real.log ‖ξ‖ : ℝ) : ℂ)) *
          (ξ / (‖ξ‖ : ℂ)) ^ (k : ℤ) * star (((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 g : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ ∂volume := by
    rw [← integral_prod _ hR_int, integral_prod_symm _ hR_int, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (show (volume : Measure ℂ) {ξ | ¬ ξ ≠ 0} = 0 by simp)] with ξ hξ
    have hξ_ne : ξ ≠ 0 := hξ
    have hnp : (0 : ℝ) < ‖ξ‖ := norm_pos_iff.mpr hξ_ne
    have hker_xi : ξ ^ k * ((‖ξ‖ : ℂ) ^ (-2 * β)) =
        ((‖ξ‖ ^ (-2 * ε) : ℝ) : ℂ) * Complex.exp (I * ((-ν * Real.log ‖ξ‖ : ℝ) : ℂ)) * (ξ / (‖ξ‖ : ℂ)) ^ (k : ℤ) := by
      rw [zpow_natCast, div_pow, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hnp.ne'),
        ← Complex.ofReal_log hnp.le, Real.rpow_def_of_pos hnp, Complex.ofReal_exp,
        show (‖ξ‖ : ℂ) ^ k = Complex.exp ((k : ℂ) * ((Real.log ‖ξ‖ : ℝ) : ℂ)) by
          rw [← Complex.ofReal_pow, ← Real.rpow_natCast ‖ξ‖ k, Real.rpow_def_of_pos hnp, Complex.ofReal_exp]; congr 1; push_cast; ring,
        div_eq_mul_inv, ← Complex.exp_neg]
      calc ξ ^ k * Complex.exp (↑(Real.log ‖ξ‖) * (-2 * β))
          = ξ ^ k * Complex.exp (↑(Real.log ‖ξ‖ * (-2 * ε)) + I * ↑(-ν * Real.log ‖ξ‖) + -((k : ℂ) * ↑(Real.log ‖ξ‖))) := by
            congr 2; simp only [β, α]; push_cast; ring
        _ = _ := by rw [Complex.exp_add, Complex.exp_add]; ring
    have hsw : ∫ t in Set.Ioi (0 : ℝ), ((t : ℂ) ^ (-β - 1)) * ξ ^ k * ((Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ) *
          star ((𝓕 f) ξ) * (𝓕 g) ξ =
        (∫ t in Set.Ioi (0 : ℝ), ((t : ℂ) ^ (-β - 1)) * ((Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ)) *
          (ξ ^ k * star ((𝓕 f) ξ) * (𝓕 g) ξ) := by
      rw [← integral_mul_const]; refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
    change ∫ t in Set.Ioi (0 : ℝ), _ = _
    rw [hsw, integral_Ioi_inv_complex_gaussian hβ_pos hξ_ne]
    rw [← hker_xi]; ring
  rw [hLHS, hmid, hRHS]
  have hconst : principalRegConst ε ν (k : ℤ) =
      (-I) ^ k * ((Real.pi : ℂ) ^ α / Complex.Gamma α) * (Complex.Gamma β / (Real.pi : ℂ) ^ β) := by
    simp [principalRegConst, α, β]
  rw [hconst]; ring

/-- **Regularized Complex Riesz-Kernel 2D Fourier Identity (`0 < ε < 1/2`, `ν : ℝ`, `m : ℤ`):**
for all Schwartz functions `f, g : 𝓢(ℂ, ℂ)`,
`∬ K_{ε, ν, m}(z - w) f̄(z) g(w) dz dw = C(ε, ν, m) ∫ ‖ξ‖^{-2ε} e^{-i ν log ‖ξ‖} (ξ/‖ξ‖)^m (𝓕 f)̄(ξ) (𝓕 g)(ξ) dξ`
with `C(ε, ν, m) = principalRegConst ε ν m ≠ 0`. -/
theorem principalRegKernel_fourier_identity {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (ν : ℝ) (m : ℤ) (f g : 𝓢(ℂ, ℂ)) :
    ∫ z : ℂ, ∫ w : ℂ, principalRegKernel ε ν m (z - w) * star (f z) * g w ∂volume ∂volume =
      principalRegConst ε ν m *
        ∫ ξ : ℂ, ((‖ξ‖ ^ (-2 * ε) : ℝ) : ℂ) * Complex.exp (I * ((-ν * Real.log ‖ξ‖ : ℝ) : ℂ)) *
          (ξ / (‖ξ‖ : ℂ)) ^ m * star (((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 g : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ ∂volume := by
  by_cases hm : 0 ≤ m
  · lift m to ℕ using hm
    exact principalRegKernel_fourier_nat hε0 hε1 ν m f g
  · push Not at hm
    set k : ℕ := m.natAbs
    have hmk : m = -(k : ℤ) := by dsimp only [k]; omega
    let fc : 𝓢(ℂ, ℂ) := SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap f
    let gc : 𝓢(ℂ, ℂ) := SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap g
    have hfc_apply (z : ℂ) : fc z = star (f z) := rfl
    have hgc_apply (z : ℂ) : gc z = star (g z) := rfl
    have hF_conj (h : 𝓢(ℂ, ℂ)) (ξ : ℂ) :
        ((𝓕 (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap h) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ =
          star (((𝓕 h : 𝓢(ℂ, ℂ)) : ℂ → ℂ) (-ξ)) := by
      rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq, Complex.star_def, ← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun z => ?_); dsimp only
      rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, map_mul, Real.fourierChar_apply,
        Real.fourierChar_apply, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, inner_neg_right, neg_neg]
      congr 1
      congr 1; push_cast; ring
    have hker_conj (u : ℂ) : principalRegKernel ε ν m u = star (principalRegKernel ε (-ν) (k : ℤ) u) := by
      by_cases hu : u = 0
      · simp [principalRegKernel, hu]
      · simp only [principalRegKernel, hu, ↓reduceIte, hmk, star_mul', ← Complex.exp_conj, Complex.star_def,
          map_mul, Complex.conj_I, Complex.conj_ofReal, _root_.zpow_neg, zpow_natCast]
        have hbar : (starRingEnd ℂ) (u / (‖u‖ : ℂ)) = (u / (‖u‖ : ℂ))⁻¹ := by
          have h1 : (u / (‖u‖ : ℂ)) * (starRingEnd ℂ) (u / (‖u‖ : ℂ)) = 1 := by
            rw [Complex.mul_conj', norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg u),
              div_self (norm_ne_zero_iff.mpr hu), Complex.ofReal_one, one_pow]
          exact eq_inv_of_mul_eq_one_right h1
        rw [map_pow, hbar, inv_pow, show (-I) * ((-ν * Real.log ‖u‖ : ℝ) : ℂ) = I * ((ν * Real.log ‖u‖ : ℝ) : ℂ) by push_cast; ring]
    have hnat := congr_arg star (principalRegKernel_fourier_nat hε0 hε1 (-ν) k fc gc)
    rw [Complex.star_def, ← integral_conj, map_mul, ← integral_conj] at hnat
    have hlhs_eq : ∫ z : ℂ, (starRingEnd ℂ) (∫ w : ℂ, principalRegKernel ε (-ν) (k : ℤ) (z - w) * (starRingEnd ℂ) (fc z) * gc w ∂volume) ∂volume =
        ∫ z : ℂ, ∫ w : ℂ, principalRegKernel ε ν m (z - w) * star (f z) * g w ∂volume ∂volume := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_); dsimp only; rw [← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun w => ?_); dsimp only
      rw [map_mul, map_mul, ← Complex.star_def, ← hker_conj, star_star, hfc_apply, hgc_apply, star_star]
    rw [hlhs_eq] at hnat; rw [hnat]
    have hconst_eq : principalRegConst ε ν m = (-1 : ℂ) ^ k * star (principalRegConst ε (-ν) (k : ℤ)) := by
      have hnot : ¬ (0 ≤ m) := not_le.mpr hm
      simp only [principalRegConst, hnot, ↓reduceIte, Nat.cast_nonneg, Int.natAbs_natCast, k]
    rw [hconst_eq, mul_assoc]
    have hrhs_neg : ∫ ξ : ℂ, (starRingEnd ℂ) (((‖ξ‖ ^ (-2 * ε) : ℝ) : ℂ) *
          Complex.exp (I * ((- -ν * Real.log ‖ξ‖ : ℝ) : ℂ)) * (ξ / (‖ξ‖ : ℂ)) ^ (k : ℤ) *
          (starRingEnd ℂ) (((𝓕 fc : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 gc : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) ∂volume =
        (-1 : ℂ) ^ k * ∫ ξ : ℂ, ((‖ξ‖ ^ (-2 * ε) : ℝ) : ℂ) * Complex.exp (I * ((-ν * Real.log ‖ξ‖ : ℝ) : ℂ)) *
          (ξ / (‖ξ‖ : ℂ)) ^ m * star (((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 g : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ ∂volume := by
      rw [← integral_neg_eq_self (μ := (volume : Measure ℂ)), ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_iff.mpr (show (volume : Measure ℂ) {ξ | ¬ ξ ≠ 0} = 0 by simp)] with ξ hξ
      have hξ_ne : ξ ≠ 0 := hξ
      have hbar : (starRingEnd ℂ) (ξ / (‖ξ‖ : ℂ)) = (ξ / (‖ξ‖ : ℂ))⁻¹ := by
        have h1 : (ξ / (‖ξ‖ : ℂ)) * (starRingEnd ℂ) (ξ / (‖ξ‖ : ℂ)) = 1 := by
          rw [Complex.mul_conj', norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg ξ),
            div_self (norm_ne_zero_iff.mpr hξ_ne), Complex.ofReal_one, one_pow]
        exact eq_inv_of_mul_eq_one_right h1
      rw [norm_neg, ← Complex.star_def, hF_conj f (-ξ), hF_conj g (-ξ), neg_neg, neg_neg, star_star,
        Complex.star_def, map_mul, map_mul, map_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
        map_mul, Complex.conj_I, Complex.conj_ofReal, zpow_natCast, map_pow, neg_div,
        map_neg, hbar, neg_pow, hmk, _root_.zpow_neg, zpow_natCast, inv_pow, ← Complex.star_def, star_star,
        show (-I) * ((ν * Real.log ‖ξ‖ : ℝ) : ℂ) = I * ((-ν * Real.log ‖ξ‖ : ℝ) : ℂ) by push_cast; ring]
      ring
    rw [hrhs_neg, ← Complex.star_def]; ring

end
end SymmetryPhysics.Spacetime.Wigner
