/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDWightmanConeHarmonic
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Unconditional 2D Relativistic Spectral Condition (`H ≥ |P|`) on `DirHDOSHilbertC`

Proves unconditionally on all of `DirHDOSHilbertC` that the joint energy–momentum SNAG PVM
`dirHDJointPVM hMB` of `W(t, a) = e^{-i t H} U_a^ℂ` is supported in the closed forward light cone
`{(E, p) ∈ ℝ² | |p| ≤ E}` (`dirHDJointPVM_outside_cone_zero`, `dirHDSpectralMeasure_outside_cone_zero`,
`dirHDSpectralMeasure_ae_forward_cone`).

The proof combines:
1. `angularHarmonicVec_spectralMeasure_outside_cone_zero`: using the two-variable Gaussian contour
   shift inside `euclidTube2D` (`angularHarmonicHol_gaussian_double_shift`) and the spectral Fubini
   evaluation (`angularHarmonicHol_spectral_double_gaussian`), shows `μ_{u_k}({E < |p|}) = 0` for
   every disk-supported angular harmonic `u_k` (`k : ℤ`).
2. `dirHDJointPVM_outside_cone_diskPoly`: lifts vanishing from all angular harmonics `u_k` to
   `u(0)` via `AddCircle (2 π)` Fourier uniqueness (`has_pointwise_sum_fourier_series_of_summable`).
3. `posPolyTimeShift_eq_diskPoly` & `dirHDJointPVM_outside_cone_zero`: encloses every positive-time
   shifted polynomial `posPolyTimeShift δ P` (`δ > 0`) inside a disk `B((c, 0), r)` with `0 < r < c`,
   takes `δ → 0⁺` via strong continuity of `dirHDTransferSemigroupC`, and extends to all of
   `DirHDOSHilbertC`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

section RelativisticCone

variable {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
variable (hMB : DirichletHDMonotoneAndBounded m hm lam hlam)

/-! ### 1. Vanishing Outside the Forward Light Cone for Angular Harmonics -/

private lemma integral_poly_exp_neg_mul_sq_le {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (N : ℕ) :
    ∫ x : ℝ, (1 + |x|) ^ N * Real.exp (-b * x ^ 2) ≤
      (1 / Real.sqrt b) ^ (N + 1) * ∫ y : ℝ, (1 + |y|) ^ N * Real.exp (-y ^ 2) := by
  set s := Real.sqrt b
  have hs : 0 < s := Real.sqrt_pos.mpr hb
  have hs1 : s ≤ 1 := by simpa [s] using Real.sqrt_le_one.mpr hb1
  have hsub : ∫ x : ℝ, (1 + |x|) ^ N * Real.exp (-b * x ^ 2) =
      s⁻¹ * ∫ y : ℝ, (1 + |y| / s) ^ N * Real.exp (-y ^ 2) := by
    have h := Measure.integral_comp_mul_left (fun y : ℝ => (1 + |y| / s) ^ N * Real.exp (-y ^ 2)) s
    rw [abs_of_pos (inv_pos.mpr hs), smul_eq_mul] at h
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun x => ?_); dsimp only
    have h1 : |s * x| / s = |x| := by rw [abs_mul, abs_of_pos hs, mul_div_cancel_left₀ _ hs.ne']
    have h2 : -((s * x) ^ 2) = -b * x ^ 2 := by rw [mul_pow, Real.sq_sqrt hb.le]; ring
    rw [h1, h2]
  rw [hsub, pow_succ, one_div, mul_assoc, ← mul_assoc _ _ (∫ y : ℝ, _), mul_comm (s⁻¹ ^ N) s⁻¹, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hs.le)
  rw [← integral_const_mul]
  have hint_rhs : Integrable (fun y : ℝ => s⁻¹ ^ N * ((1 + |y|) ^ N * Real.exp (-y ^ 2))) volume := by
    obtain ⟨A, _, hA⟩ := exists_poly_mul_exp_neg_sq_bound (b := 1) one_pos (M := 0) le_rfl N
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (s⁻¹ ^ N * A)).mono'
      (by fun_prop) (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 := hA y; simp only [add_zero, neg_mul, one_mul] at h1
    rw [show -(1 / 2 : ℝ) * y ^ 2 = -(1 / 2 * y ^ 2) by ring]
    calc s⁻¹ ^ N * ((1 + |y|) ^ N * Real.exp (-y ^ 2)) ≤ s⁻¹ ^ N * (A * Real.exp (-(1 / 2 * y ^ 2))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = s⁻¹ ^ N * A * Real.exp (-(1 / 2 * y ^ 2)) := by ring
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity) hint_rhs (ae_of_all _ fun y => ?_)
  have hle : 1 + |y| / s ≤ s⁻¹ * (1 + |y|) := by
    rw [mul_add, mul_one, ← div_eq_inv_mul]
    have hinv : 1 ≤ s⁻¹ := (one_le_inv₀ hs).mpr hs1
    linarith
  calc (1 + |y| / s) ^ N * Real.exp (-y ^ 2) ≤ (s⁻¹ * (1 + |y|)) ^ N * Real.exp (-y ^ 2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle N) (Real.exp_pos _).le
    _ = s⁻¹ ^ N * ((1 + |y|) ^ N * Real.exp (-y ^ 2)) := by rw [mul_pow]; ring

private lemma pow_inv_mul_exp_neg_div_lt {C c₀ : ℝ} (hC : 0 ≤ C) (hc₀ : 0 < c₀) (M : ℕ)
    {ε : ℝ} (hε : 0 < ε) : ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ C * (1 / b) ^ M * Real.exp (-c₀ / b) < ε := by
  let K : ℝ := C * ((M + 1).factorial : ℝ) / c₀ ^ (M + 1)
  have hK : 0 ≤ K := by positivity
  let b : ℝ := min 1 (ε / (2 * (K + 1)))
  have hb : 0 < b := lt_min one_pos (div_pos hε (by positivity))
  have hb1 : b ≤ 1 := min_le_left _ _
  refine ⟨b, hb, hb1, ?_⟩
  have hx : 0 < c₀ / b := div_pos hc₀ hb
  have hexp : (c₀ / b) ^ (M + 1) / ((M + 1).factorial : ℝ) ≤ Real.exp (c₀ / b) :=
    Real.pow_div_factorial_le_exp (c₀ / b) hx.le (M + 1)
  have hbound : (1 / b) ^ M * Real.exp (-c₀ / b) ≤ ((M + 1).factorial : ℝ) / c₀ ^ (M + 1) * b := by
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    calc (1 / b) ^ M = ((M + 1).factorial : ℝ) / c₀ ^ (M + 1) * b *
            ((c₀ / b) ^ (M + 1) / ((M + 1).factorial : ℝ)) := by
          rw [div_pow, div_pow, one_pow]
          field_simp [hc₀.ne', hb.ne', (Nat.cast_pos.mpr (Nat.factorial_pos (M + 1))).ne']
          rw [pow_succ]
      _ ≤ ((M + 1).factorial : ℝ) / c₀ ^ (M + 1) * b * Real.exp (c₀ / b) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
  have hKb : K * b < ε := by
    calc K * b ≤ K * (ε / (2 * (K + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK
      _ < (K + 1) * (ε / (2 * (K + 1))) := mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by positivity))
      _ = ε / 2 := by field_simp [show K + 1 ≠ 0 by positivity]
      _ < ε := half_lt_self hε
  calc C * (1 / b) ^ M * Real.exp (-c₀ / b) = C * ((1 / b) ^ M * Real.exp (-c₀ / b)) := by ring
    _ ≤ C * (((M + 1).factorial : ℝ) / c₀ ^ (M + 1) * b) := mul_le_mul_of_nonneg_left hbound hC
    _ = K * b := by dsimp only [K]; ring
    _ < ε := hKb

/-- For every disk-supported angular harmonic `u_k`, the diagonal spectral measure vanishes
outside the closed forward light cone `{E ≥ |p|}`. -/
theorem angularHarmonicVec_spectralMeasure_outside_cone_zero {r c : ℝ} (hr : 0 < r) (hrc : r < c)
    (P₀ : DiskPolyR2 r) (k : ℤ) :
    dirHDDiagMeasure hMB (angularHarmonicVec hMB hr hrc P₀ k) {z : ℂ | z.re < |z.im|} = 0 := by
  have hc : 0 < c := hr.trans hrc
  set u := angularHarmonicVec hMB hr hrc P₀ k
  set μ := dirHDDiagMeasure hMB u
  have : IsFiniteMeasure μ := inferInstance
  have hae : ∀ᵐ z ∂μ, 0 ≤ z.re := by
    rw [ae_iff]; simpa [not_le] using dirHDSpectralMeasure_neg_energy_zero hMB u
  set N : ℕ := (2 * k).natAbs
  have hbox_zero (s : ℝ) (hs : s = 1 ∨ s = -1) (E₀ p₀ : ℝ) (hlt : E₀ < s * p₀) :
      μ {z : ℂ | |z.re - E₀| < (s * p₀ - E₀) / 4 ∧ |z.im - p₀| < (s * p₀ - E₀) / 4} = 0 := by
    have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    set d : ℝ := s * p₀ - E₀
    have hd : 0 < d := sub_pos.mpr hlt
    set δ : ℝ := d / 4
    have hδ : 0 < δ := by positivity
    set S : Set ℂ := {z : ℂ | |z.re - E₀| < δ ∧ |z.im - p₀| < δ}
    have hS_meas : MeasurableSet S :=
      (measurableSet_lt ((Complex.continuous_re.sub continuous_const).abs.measurable) measurable_const).inter
      (measurableSet_lt ((Complex.continuous_im.sub continuous_const).abs.measurable) measurable_const)
    let J₀ : ℝ := ∫ y : ℝ, (1 + |y|) ^ N * Real.exp (-y ^ 2)
    have hJ₀ : 0 ≤ J₀ := integral_nonneg fun _ => by positivity
    let C₁ : ℝ := ‖u‖ ^ 2 * (1 + (1 + 2 * (d / 4)) / (2 * c) + 1 / (2 * c)) ^ N
    have hC₁ : 0 ≤ C₁ := by positivity
    have hmain_b (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1) :
        (Real.pi / b) * ∫ z : ℂ, Real.exp (-z.re) * Real.exp (-(z.re - E₀) ^ 2 / (4 * b)) *
            Real.exp (-(z.im - p₀) ^ 2 / (4 * b)) ∂μ ≤
          C₁ * (1 / b) ^ (2 * N + 1) * J₀ ^ 2 * Real.exp (-d ^ 2 / (8 * b)) := by
      set τ : ℝ := d / (4 * b)
      have hτ : 0 < τ := by positivity
      have hdouble_eq := angularHarmonicHol_gaussian_double_shift hMB hc u k hb hτ hs E₀ p₀
      have hLHS_spec := angularHarmonicHol_spectral_double_gaussian hMB hr hrc P₀ k hb E₀ p₀
      have hH_bd_full (t a : ℝ) :
          ‖angularHarmonicHol hMB c hc u k ((1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I),
              (s : ℂ) * ((a : ℂ) + (-τ : ℝ) * I))‖ ≤
            C₁ * (1 / b) ^ N * (1 + |t|) ^ N * (1 + |a|) ^ N := by
        have hmem : ((1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I), (s : ℂ) * ((a : ℂ) + (-τ : ℝ) * I)) ∈ euclidTube2D := by
          change |((s : ℂ) * ((a : ℂ) + (-τ : ℝ) * I)).im| < ((1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I)).re
          have hre : ((1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I)).re = 1 + τ := by
            simp [Complex.add_re, Complex.mul_re]
          have him : |((s : ℂ) * ((a : ℂ) + (-τ : ℝ) * I)).im| = τ := by
            simp [Complex.mul_im, abs_mul, hs_abs, abs_of_pos hτ]
          rw [hre, him]; linarith
        refine (angularHarmonicHol_norm_le hMB hc u k hmem).trans ?_
        have hnt : ‖(1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I)‖ ≤ 1 + τ + |t| := by
          have h1 : ‖(t : ℂ) + (-τ : ℝ) * I‖ ≤ |t| + τ :=
            (norm_add_le (t : ℂ) ((-τ : ℝ) * I)).trans (by simp [abs_of_pos hτ])
          have h2 := norm_add_le (1 : ℂ) (I * ((t : ℂ) + (-τ : ℝ) * I))
          simp only [norm_one, norm_mul, Complex.norm_I, one_mul] at h2; linarith
        have hna : ‖(s : ℂ) * ((a : ℂ) + (-τ : ℝ) * I)‖ ≤ |a| + τ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hs_abs, one_mul]
          exact (norm_add_le (a : ℂ) ((-τ : ℝ) * I)).trans (by simp [abs_of_pos hτ])
        have hle : 1 + (‖(1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I)‖ + ‖(s : ℂ) * ((a : ℂ) + (-τ : ℝ) * I)‖) / (2 * c) ≤
            (1 + (1 + 2 * (d / 4)) / (2 * c) + 1 / (2 * c)) * (1 / b) * (1 + |t|) * (1 + |a|) := by
          have h1b : 1 ≤ 1 / b := (one_le_div hb).mpr hb1
          have h2τ : 1 + 2 * τ ≤ (1 + 2 * (d / 4)) * (1 / b) := by
            have : 2 * τ = 2 * (d / 4) * (1 / b) := by dsimp only [τ]; ring
            nlinarith
          have h1ta : 1 ≤ (1 + |t|) * (1 + |a|) := by nlinarith [abs_nonneg t, abs_nonneg a]
          have h1_le : (1 : ℝ) ≤ (1 / b) * (1 + |t|) * (1 + |a|) := by
            nlinarith [show (0 : ℝ) ≤ 1 / b by positivity]
          have hta : |t| + |a| ≤ (1 / b) * (1 + |t|) * (1 + |a|) := by
            have h1 : |t| + |a| ≤ (1 + |t|) * (1 + |a|) := by nlinarith [abs_nonneg t, abs_nonneg a]
            nlinarith [show (0 : ℝ) ≤ (1 + |t|) * (1 + |a|) by positivity]
          have h2τ_le : (1 + 2 * τ) / (2 * c) ≤ (1 + 2 * (d / 4)) / (2 * c) * ((1 / b) * (1 + |t|) * (1 + |a|)) := by
            have hnum : 1 + 2 * τ ≤ (1 + 2 * (d / 4)) * ((1 / b) * (1 + |t|) * (1 + |a|)) := by
              nlinarith [show (0 : ℝ) ≤ (1 + 2 * (d / 4)) * (1 / b) by positivity]
            calc (1 + 2 * τ) / (2 * c)
                ≤ ((1 + 2 * (d / 4)) * ((1 / b) * (1 + |t|) * (1 + |a|))) / (2 * c) :=
                  div_le_div_of_nonneg_right hnum (by positivity)
              _ = _ := by ring
          have hta_le : (|t| + |a|) / (2 * c) ≤ (1 / (2 * c)) * ((1 / b) * (1 + |t|) * (1 + |a|)) := by
            calc (|t| + |a|) / (2 * c) ≤ ((1 / b) * (1 + |t|) * (1 + |a|)) / (2 * c) :=
                  div_le_div_of_nonneg_right hta (by positivity)
              _ = _ := by ring
          have hdiv : (‖(1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I)‖ + ‖(s : ℂ) * ((a : ℂ) + (-τ : ℝ) * I)‖) / (2 * c) ≤
              (1 + 2 * τ) / (2 * c) + (|t| + |a|) / (2 * c) := by
            rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          linarith
        calc ‖u‖ ^ 2 * (1 + (‖(1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I)‖ +
                ‖(s : ℂ) * ((a : ℂ) + (-τ : ℝ) * I)‖) / (2 * c)) ^ N
            ≤ ‖u‖ ^ 2 * ((1 + (1 + 2 * (d / 4)) / (2 * c) + 1 / (2 * c)) * (1 / b) * (1 + |t|) * (1 + |a|)) ^ N :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle N) (sq_nonneg _)
          _ = C₁ * (1 / b) ^ N * (1 + |t|) ^ N * (1 + |a|) ^ N := by
              dsimp only [C₁]; rw [mul_pow, mul_pow, mul_pow]; ring
      have hint_poly : Integrable (fun x : ℝ => (1 + |x|) ^ N * Real.exp (-b * x ^ 2)) volume := by
        obtain ⟨A, _, hA⟩ := exists_poly_mul_exp_neg_sq_bound hb (M := 0) le_rfl N
        refine ((integrable_exp_neg_mul_sq (half_pos hb)).const_mul A).mono' (by fun_prop)
          (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (by positivity)]; simpa only [add_zero] using hA x)
      have hinner_bd (t : ℝ) :
          ‖Complex.exp (-(b : ℂ) * ((t : ℂ) + (-τ : ℝ) * I) ^ 2 + I * (E₀ : ℂ) * ((t : ℂ) + (-τ : ℝ) * I)) *
            (∫ a : ℝ, Complex.exp (-(b : ℂ) * ((a : ℂ) + (-τ : ℝ) * I) ^ 2 + I * (-(s * p₀) : ℝ) * ((a : ℂ) + (-τ : ℝ) * I)) *
              angularHarmonicHol hMB c hc u k ((1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I),
                (s : ℂ) * ((a : ℂ) + (-τ : ℝ) * I)))‖ ≤
          (C₁ * (1 / b) ^ N * Real.exp (-d ^ 2 / (8 * b)) *
            (∫ a : ℝ, (1 + |a|) ^ N * Real.exp (-b * a ^ 2))) *
            ((1 + |t|) ^ N * Real.exp (-b * t ^ 2)) := by
        rw [norm_mul, Complex.norm_exp]
        have hre1 : (-(b : ℂ) * ((t : ℂ) + (-τ : ℝ) * I) ^ 2 + I * (E₀ : ℂ) * ((t : ℂ) + (-τ : ℝ) * I)).re =
            -b * t ^ 2 + b * τ ^ 2 + E₀ * τ := by simp [sq, Complex.add_re, Complex.mul_re]; ring
        rw [hre1]
        have hbd_a : ‖∫ a : ℝ, Complex.exp (-(b : ℂ) * ((a : ℂ) + (-τ : ℝ) * I) ^ 2 + I * (-(s * p₀) : ℝ) * ((a : ℂ) + (-τ : ℝ) * I)) *
              angularHarmonicHol hMB c hc u k ((1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I),
                (s : ℂ) * ((a : ℂ) + (-τ : ℝ) * I))‖ ≤
            ∫ a : ℝ, (C₁ * (1 / b) ^ N * (1 + |t|) ^ N * Real.exp (b * τ ^ 2 - s * p₀ * τ)) *
              ((1 + |a|) ^ N * Real.exp (-b * a ^ 2)) := by
          refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
            (ae_of_all _ fun _ => norm_nonneg _) (hint_poly.const_mul _) (ae_of_all _ fun a => ?_))
          dsimp only; rw [norm_mul, Complex.norm_exp]
          have hre2 : (-(b : ℂ) * ((a : ℂ) + (-τ : ℝ) * I) ^ 2 + I * (-(s * p₀) : ℝ) * ((a : ℂ) + (-τ : ℝ) * I)).re =
              -b * a ^ 2 + (b * τ ^ 2 - s * p₀ * τ) := by simp [sq, Complex.add_re, Complex.mul_re]; ring
          rw [hre2, Real.exp_add]
          calc Real.exp (-b * a ^ 2) * Real.exp (b * τ ^ 2 - s * p₀ * τ) *
                  ‖angularHarmonicHol hMB c hc u k ((1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I),
                    (s : ℂ) * ((a : ℂ) + (-τ : ℝ) * I))‖
              ≤ Real.exp (-b * a ^ 2) * Real.exp (b * τ ^ 2 - s * p₀ * τ) *
                  (C₁ * (1 / b) ^ N * (1 + |t|) ^ N * (1 + |a|) ^ N) := by gcongr; exact hH_bd_full t a
            _ = _ := by ring
        rw [integral_const_mul] at hbd_a
        have hexp_sum : Real.exp (-b * t ^ 2 + b * τ ^ 2 + E₀ * τ) * Real.exp (b * τ ^ 2 - s * p₀ * τ) =
            Real.exp (-d ^ 2 / (8 * b)) * Real.exp (-b * t ^ 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [τ, d]; field_simp [hb.ne']; ring
        calc Real.exp (-b * t ^ 2 + b * τ ^ 2 + E₀ * τ) * ‖∫ a : ℝ, _‖
            ≤ Real.exp (-b * t ^ 2 + b * τ ^ 2 + E₀ * τ) *
                ((C₁ * (1 / b) ^ N * (1 + |t|) ^ N * Real.exp (b * τ ^ 2 - s * p₀ * τ)) *
                  ∫ a : ℝ, (1 + |a|) ^ N * Real.exp (-b * a ^ 2)) :=
              mul_le_mul_of_nonneg_left hbd_a (Real.exp_pos _).le
          _ = (C₁ * (1 / b) ^ N * (Real.exp (-b * t ^ 2 + b * τ ^ 2 + E₀ * τ) * Real.exp (b * τ ^ 2 - s * p₀ * τ)) *
                (∫ a : ℝ, (1 + |a|) ^ N * Real.exp (-b * a ^ 2))) * (1 + |t|) ^ N := by ring
          _ = _ := by rw [hexp_sum]; ring
      have htot := (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (ae_of_all _ fun _ => norm_nonneg _) (hint_poly.const_mul _) (ae_of_all _ hinner_bd))
      rw [integral_const_mul] at htot
      have hpoly := integral_poly_exp_neg_mul_sq_le hb hb1 N
      have hsq_b : ((1 / Real.sqrt b) ^ (N + 1)) ^ 2 = (1 / b) ^ (N + 1) := by
        rw [← pow_mul, mul_comm, pow_mul, div_pow, one_pow, Real.sq_sqrt hb.le]
      have hRHS_norm : ‖∫ t : ℝ, Complex.exp (-(b : ℂ) * ((t : ℂ) + (-τ : ℝ) * I) ^ 2 + I * (E₀ : ℂ) * ((t : ℂ) + (-τ : ℝ) * I)) *
            (∫ a : ℝ, Complex.exp (-(b : ℂ) * ((a : ℂ) + (-τ : ℝ) * I) ^ 2 + I * (-(s * p₀) : ℝ) * ((a : ℂ) + (-τ : ℝ) * I)) *
              angularHarmonicHol hMB c hc u k ((1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I),
                (s : ℂ) * ((a : ℂ) + (-τ : ℝ) * I)))‖ ≤
          C₁ * (1 / b) ^ (2 * N + 1) * J₀ ^ 2 * Real.exp (-d ^ 2 / (8 * b)) := by
        calc _ ≤ C₁ * (1 / b) ^ N * Real.exp (-d ^ 2 / (8 * b)) *
                ((1 / Real.sqrt b) ^ (N + 1) * J₀) * ((1 / Real.sqrt b) ^ (N + 1) * J₀) := by
              refine htot.trans ?_; gcongr
          _ = C₁ * ((1 / b) ^ N * ((1 / Real.sqrt b) ^ (N + 1)) ^ 2) * J₀ ^ 2 * Real.exp (-d ^ 2 / (8 * b)) := by ring
          _ = C₁ * (1 / b) ^ (2 * N + 1) * J₀ ^ 2 * Real.exp (-d ^ 2 / (8 * b)) := by
              rw [hsq_b, ← pow_add, show N + (N + 1) = 2 * N + 1 by omega]
      rw [hLHS_spec] at hdouble_eq
      rw [← hdouble_eq, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by positivity)
        (integral_nonneg fun _ => by positivity))] at hRHS_norm
      exact hRHS_norm
    have hreal_zero : μ.real S = 0 := by
      refine le_antisymm ?_ ENNReal.toReal_nonneg
      by_contra hpos; push Not at hpos
      have hle_b (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1) :
          μ.real S ≤ (C₁ * J₀ ^ 2 / (Real.pi * Real.exp (-(E₀ + δ)))) * (1 / b) ^ (2 * N) *
            Real.exp (-3 * d ^ 2 / (32 * b)) := by
        have hint_r : Integrable (fun z : ℂ => Real.exp (-z.re) * Real.exp (-(z.re - E₀) ^ 2 / (4 * b)) *
            Real.exp (-(z.im - p₀) ^ 2 / (4 * b))) μ :=
          (integrable_const (1 : ℝ)).mono' (by fun_prop) (hae.mono fun z hz => by
            rw [Real.norm_of_nonneg (by positivity)]
            have h1 : Real.exp (-z.re) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            have h2 : Real.exp (-(z.re - E₀) ^ 2 / (4 * b)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
            have h3 : Real.exp (-(z.im - p₀) ^ 2 / (4 * b)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
            calc Real.exp (-z.re) * Real.exp (-(z.re - E₀) ^ 2 / (4 * b)) *
                  Real.exp (-(z.im - p₀) ^ 2 / (4 * b))
                ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one)
                    h3 (Real.exp_pos _).le (by positivity)
              _ = 1 := by ring)
        have hlow : Real.exp (-(E₀ + δ)) * Real.exp (-d ^ 2 / (32 * b)) * μ.real S ≤
            ∫ z : ℂ, Real.exp (-z.re) * Real.exp (-(z.re - E₀) ^ 2 / (4 * b)) *
              Real.exp (-(z.im - p₀) ^ 2 / (4 * b)) ∂μ := by
          calc _ = ∫ _ in S, (Real.exp (-(E₀ + δ)) * Real.exp (-d ^ 2 / (32 * b))) ∂μ := by
                rw [setIntegral_const, smul_eq_mul, mul_comm]
            _ ≤ ∫ z in S, Real.exp (-z.re) * Real.exp (-(z.re - E₀) ^ 2 / (4 * b)) *
                  Real.exp (-(z.im - p₀) ^ 2 / (4 * b)) ∂μ := by
                refine setIntegral_mono_on (integrableOn_const (measure_ne_top μ S)) hint_r.integrableOn hS_meas fun z hz => ?_
                have h1 : Real.exp (-(E₀ + δ)) ≤ Real.exp (-z.re) :=
                  Real.exp_le_exp.mpr (by linarith [(abs_lt.mp hz.1).2])
                have h2 : Real.exp (-d ^ 2 / (32 * b)) ≤
                    Real.exp (-(z.re - E₀) ^ 2 / (4 * b)) * Real.exp (-(z.im - p₀) ^ 2 / (4 * b)) := by
                  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
                  have hsq1 : (z.re - E₀) ^ 2 ≤ δ ^ 2 := by nlinarith [sq_abs (z.re - E₀), abs_nonneg (z.re - E₀), hz.1]
                  have hsq2 : (z.im - p₀) ^ 2 ≤ δ ^ 2 := by nlinarith [sq_abs (z.im - p₀), abs_nonneg (z.im - p₀), hz.2]
                  rw [← add_div, show (-(z.re - E₀) ^ 2 + -(z.im - p₀) ^ 2) / (4 * b) =
                      (8 * (-(z.re - E₀) ^ 2 + -(z.im - p₀) ^ 2)) / (32 * b) by ring]
                  rw [div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 32 * b)]
                  dsimp only [δ] at hsq1 hsq2; nlinarith
                calc _ ≤ Real.exp (-z.re) * (Real.exp (-(z.re - E₀) ^ 2 / (4 * b)) * Real.exp (-(z.im - p₀) ^ 2 / (4 * b))) :=
                      mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
                  _ = _ := by ring
            _ ≤ _ := setIntegral_le_integral hint_r (ae_of_all _ fun _ => by positivity)
        have hcomb := (mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ Real.pi / b)).trans
          (hmain_b b hb hb1)
        have hexp_div : Real.exp (-d ^ 2 / (8 * b)) / Real.exp (-d ^ 2 / (32 * b)) =
            Real.exp (-3 * d ^ 2 / (32 * b)) := by
          rw [← Real.exp_sub]; congr 1; field_simp [hb.ne']; ring
        have hpos_den : 0 < (Real.pi / b) * Real.exp (-(E₀ + δ)) * Real.exp (-d ^ 2 / (32 * b)) := by positivity
        rw [← mul_assoc, ← mul_assoc, ← le_div_iff₀' hpos_den] at hcomb
        refine hcomb.trans_eq ?_
        have hpow : (1 / b) ^ (2 * N + 1) = (1 / b) ^ (2 * N) * (1 / b) := pow_succ _ _
        rw [hpow]
        have h1 : C₁ * ((1 / b) ^ (2 * N) * (1 / b)) * J₀ ^ 2 * Real.exp (-d ^ 2 / (8 * b)) /
            (Real.pi / b * Real.exp (-(E₀ + δ)) * Real.exp (-d ^ 2 / (32 * b))) =
            (C₁ * J₀ ^ 2 / (Real.pi * Real.exp (-(E₀ + δ)))) * (1 / b) ^ (2 * N) *
              (Real.exp (-d ^ 2 / (8 * b)) / Real.exp (-d ^ 2 / (32 * b))) := by
          field_simp [hb.ne', Real.pi_pos.ne', (Real.exp_pos _).ne']
        rw [h1, hexp_div]
      obtain ⟨b, hb, hb1, hlt_b⟩ := pow_inv_mul_exp_neg_div_lt (C := C₁ * J₀ ^ 2 / (Real.pi * Real.exp (-(E₀ + δ))))
        (c₀ := 3 * d ^ 2 / 32) (by positivity) (by positivity) (2 * N) hpos
      have h1 := hle_b b hb hb1
      rw [show -(3 * d ^ 2 / 32) / b = -3 * d ^ 2 / (32 * b) by ring] at hlt_b
      linarith
    exact (measureReal_eq_zero_iff (measure_ne_top μ S)).mp hreal_zero
  let Rset : Set (ℚ × ℚ) := {q | (q.1 : ℝ) < |(q.2 : ℝ)|}
  have hcov : {z : ℂ | z.re < |z.im|} ⊆ ⋃ q : Rset,
      {z : ℂ | |z.re - (q.1.1 : ℝ)| < (|(q.1.2 : ℝ)| - (q.1.1 : ℝ)) / 4 ∧
        |z.im - (q.1.2 : ℝ)| < (|(q.1.2 : ℝ)| - (q.1.1 : ℝ)) / 4} := by
    intro z hz
    have hgap : 0 < |z.im| - z.re := sub_pos.mpr hz
    obtain ⟨q₁, hq1_l, hq1_r⟩ := exists_rat_btwn (show z.re - (|z.im| - z.re) / 10 < z.re by linarith)
    obtain ⟨q₂, hq2_l, hq2_r⟩ := exists_rat_btwn (show z.im - (|z.im| - z.re) / 10 < z.im + (|z.im| - z.re) / 10 by linarith)
    have hq1_abs : |z.re - (q₁ : ℝ)| < (|z.im| - z.re) / 10 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hq2_abs : |z.im - (q₂ : ℝ)| < (|z.im| - z.re) / 10 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hdiff_abs : |z.im| - |(q₂ : ℝ)| ≤ |z.im - (q₂ : ℝ)| := abs_sub_abs_le_abs_sub z.im (q₂ : ℝ)
    have hmem : (q₁, q₂) ∈ Rset := by change (q₁ : ℝ) < |(q₂ : ℝ)|; linarith
    refine Set.mem_iUnion.mpr ⟨⟨(q₁, q₂), hmem⟩, ?_, ?_⟩ <;> linarith
  refine measure_mono_null hcov (measure_iUnion_null fun ⟨⟨q₁, q₂⟩, hq⟩ => ?_)
  change (q₁ : ℝ) < |(q₂ : ℝ)| at hq
  rcases le_total 0 (q₂ : ℝ) with hnonneg | hnonpos
  · rw [abs_of_nonneg hnonneg] at hq ⊢
    simpa [one_mul] using hbox_zero 1 (Or.inl rfl) q₁ q₂ (by simpa using hq)
  · rw [abs_of_nonpos hnonpos] at hq ⊢
    simpa [neg_one_mul] using hbox_zero (-1) (Or.inr rfl) q₁ q₂ (by simpa using hq)

/-! ### 2. Fourier Uniqueness on `AddCircle (2 π)` & Exact Disk Enclosure Density -/

private lemma dirHDJointPVM_outside_cone_diskPoly {r c : ℝ} (hr : 0 < r) (hrc : r < c)
    (P₀ : DiskPolyR2 r) :
    (dirHDJointPVM hMB).E {z : ℂ | z.re < |z.im|} (diskPolyShiftVec hMB hr hrc P₀ 0) = 0 := by
  let S_out : Set ℂ := {z : ℂ | z.re < |z.im|}
  have hS_out : MeasurableSet S_out :=
    measurableSet_lt Complex.continuous_re.measurable (Complex.continuous_im.abs.measurable)
  let P_out := (dirHDJointPVM hMB).E S_out
  have hE_harm (k : ℤ) : P_out (angularHarmonicVec hMB hr hrc P₀ k) = 0 := by
    have h0 : (dirHDJointPVM hMB).spectralMeasure (angularHarmonicVec hMB hr hrc P₀ k) S_out = 0 := by
      rw [dirHDJointPVM_spectralMeasure_eq]
      exact angularHarmonicVec_spectralMeasure_outside_cone_zero hMB hr hrc P₀ k
    rw [(dirHDJointPVM hMB).spectralMeasure_apply _ hS_out, ENNReal.ofReal_eq_zero] at h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _)))
  have hinner_zero (v : DirHDOSHilbertC m hm lam hlam hMB) :
      ⟪v, P_out (diskPolyShiftVec hMB hr hrc P₀ 0)⟫_ℂ = 0 := by
    have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    let φ : ℝ → ℂ := fun θ => ⟪v, P_out (diskPolyShiftVec hMB hr hrc P₀ θ)⟫_ℂ
    have hφ_cont : Continuous φ :=
      (innerSL ℂ v).continuous.comp (P_out.continuous.comp (continuous_diskPolyShiftVec hMB hr hrc P₀))
    have hφ_per : Function.Periodic φ (2 * Real.pi) := fun θ => by
      dsimp only [φ]; rw [diskPolyShiftVec_periodic hMB hr hrc P₀ θ]
    let f : C(AddCircle (2 * Real.pi), ℂ) := ⟨hφ_per.lift, hφ_cont.quotient_liftOn' _⟩
    have hf_coeff (k : ℤ) : fourierCoeff f k = 0 := by
      rw [fourierCoeff_eq_intervalIntegral f k 0, zero_add]
      have hterm (θ : ℝ) : @fourier (2 * Real.pi) (-k) (θ : AddCircle (2 * Real.pi)) • f (θ : AddCircle (2 * Real.pi)) =
          ⟪v, P_out (Complex.exp (-I * (k : ℂ) * (θ : ℂ)) • diskPolyShiftVec hMB hr hrc P₀ θ)⟫_ℂ := by
        rw [map_smul, inner_smul_right, smul_eq_mul, fourier_coe_apply]
        congr 2; field_simp [Real.pi_pos.ne']; push_cast; ring
      simp_rw [hterm]
      have hcont_g : Continuous (fun θ : ℝ => Complex.exp (-I * (k : ℂ) * (θ : ℂ)) •
          diskPolyShiftVec hMB hr hrc P₀ θ) :=
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
          (continuous_diskPolyShiftVec hMB hr hrc P₀)
      have hcomm := ((innerSL ℂ v).comp P_out).intervalIntegral_comp_comm
        (hcont_g.intervalIntegrable (μ := volume) (0 : ℝ) (2 * Real.pi))
      change (1 / (2 * Real.pi)) • ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((innerSL ℂ v).comp P_out) (Complex.exp (-I * (k : ℂ) * (θ : ℂ)) •
          diskPolyShiftVec hMB hr hrc P₀ θ) = 0
      rw [hcomm]
      have hsmul : (1 / (2 * Real.pi)) • ⟪v, P_out (∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (-I * (k : ℂ) * (θ : ℂ)) • diskPolyShiftVec hMB hr hrc P₀ θ)⟫_ℂ =
          ⟪v, P_out (angularHarmonicVec hMB hr hrc P₀ k)⟫_ℂ := by
        unfold angularHarmonicVec
        rw [map_smul, inner_smul_right, Complex.real_smul]; simp [one_div]
      change (1 / (2 * Real.pi)) • ⟪v, P_out (∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-I * (k : ℂ) * (θ : ℂ)) • diskPolyShiftVec hMB hr hrc P₀ θ)⟫_ℂ = 0
      rw [hsmul, hE_harm k, inner_zero_right]
    have hsum : Summable (fourierCoeff f) := by
      rw [show fourierCoeff f = 0 from funext hf_coeff]; exact summable_zero
    have hpt := has_pointwise_sum_fourier_series_of_summable hsum (0 : AddCircle (2 * Real.pi))
    have h0 : HasSum (fun _ : ℤ => (0 : ℂ)) (f (0 : AddCircle (2 * Real.pi))) := by
      simpa [hf_coeff] using hpt
    change f (0 : AddCircle (2 * Real.pi)) = 0
    exact h0.unique hasSum_zero
  exact inner_self_eq_zero.mp (hinner_zero _)

private lemma posPolyTimeShift_eq_diskPoly (P : PosPolyR2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (r c : ℝ) (hr : 0 < r) (hrc : r < c) (P₀ : DiskPolyR2 r),
      posPolyTimeShift δ hδ.le P = diskPolyToPosPoly hr hrc 0 P₀ := by
  let Rmax : ℕ := P.support.sup fun l => l.foldr (fun f acc => max f.fn.suppRadius acc) 0
  have hR_ge : ∀ l ∈ P.support, ∀ f ∈ l, f.fn.suppRadius ≤ Rmax := fun l hl f hf => by
    refine le_trans ?_ (Finset.le_sup (f := fun l : List PosTestFnR2 =>
      l.foldr (fun g acc => max g.fn.suppRadius acc) 0) hl)
    have hfold : ∀ (ls : List PosTestFnR2), ∀ g ∈ ls,
        g.fn.suppRadius ≤ ls.foldr (fun h acc => max h.fn.suppRadius acc) 0 := by
      intro ls; induction ls with
      | nil => intro g hg; cases hg
      | cons hd tl ih =>
        intro g hg; simp only [List.mem_cons] at hg
        rcases hg with rfl | htl
        · exact le_max_left _ _
        · exact (ih g htl).trans (le_max_right _ _)
    exact hfold l f hf
  let R : ℝ := (Rmax : ℝ) + 1
  have hR : 0 < R := by positivity
  let c : ℝ := ((R + δ) ^ 2 + R ^ 2 + 1) / δ + δ
  let r : ℝ := c - δ / 2
  have hc_ge : δ < c := by
    have : 0 < ((R + δ) ^ 2 + R ^ 2 + 1) / δ := by positivity
    dsimp only [c]; linarith
  have hr : 0 < r := by dsimp only [r]; linarith
  have hrc : r < c := by dsimp only [r]; linarith
  let mkDisk (f : PosTestFnR2) (hf : f.fn.suppRadius ≤ Rmax) : DiskTestFnR2 r :=
    { fn := (f.translateTime δ hδ.le).fn.translate (-c, 0)
      diskSupp := fun y hy => by
        simp only [PosTestFnR2.translateTime, TestFnR2.translate_toFun, sub_neg_eq_add, sub_zero]
        by_cases hx1 : y.1 + c - δ ≤ 0
        · exact f.posSupp (y.1 + c - δ, y.2) hx1
        · push Not at hx1
          by_cases hbox : (f.fn.suppRadius : ℝ) ≤ max |y.1 + c - δ| |y.2|
          · exact f.fn.eq_zero_of_suppRadius_le hbox
          · push Not at hbox
            exfalso; apply hy
            change y.1 ^ 2 + y.2 ^ 2 < r ^ 2
            have ha1 : |y.1 + c - δ| < R := (le_max_left _ _).trans_lt (hbox.trans_le (by
              have : (f.fn.suppRadius : ℝ) ≤ Rmax := Nat.cast_le.mpr hf; dsimp only [R]; linarith))
            have ha2 : |y.2| < R := (le_max_right _ _).trans_lt (hbox.trans_le (by
              have : (f.fn.suppRadius : ℝ) ≤ Rmax := Nat.cast_le.mpr hf; dsimp only [R]; linarith))
            set x₁ := y.1 + c
            have hx₁_ge : δ < x₁ := by dsimp only [x₁]; linarith
            have hx₁_le : x₁ < R + δ := by dsimp only [x₁]; linarith [(abs_lt.mp ha1).2]
            have hsq1 : x₁ ^ 2 + y.2 ^ 2 < (R + δ) ^ 2 + R ^ 2 := by
              have h1 : x₁ ^ 2 < (R + δ) ^ 2 := by nlinarith
              have h2 : y.2 ^ 2 < R ^ 2 := by nlinarith [sq_abs y.2, abs_nonneg y.2]
              linarith
            have hcd : (R + δ) ^ 2 + R ^ 2 + 1 < c * δ := by
              dsimp only [c]; field_simp [hδ.ne']; nlinarith
            have hc2 : c * δ < c * (2 * x₁ - δ) := by nlinarith
            dsimp only [r, x₁] at hsq1 hc2 ⊢; nlinarith }
  classical
  let mapList (l : List PosTestFnR2) : List (DiskTestFnR2 r) :=
    if h : l ∈ P.support then l.attach.map fun ⟨f, hf⟩ => mkDisk f (hR_ge l h f hf) else []
  let P₀ : DiskPolyR2 r := Finsupp.mapDomain mapList P
  refine ⟨r, c, hr, hrc, P₀, ?_⟩
  unfold posPolyTimeShift diskPolyToPosPoly P₀
  simp only [Finsupp.lmapDomain_apply]
  rw [← Finsupp.mapDomain_comp]
  refine Finsupp.mapDomain_congr fun l hl => ?_
  dsimp only [Function.comp_apply, mapList]
  rw [dif_pos hl, List.map_map, ← List.attach_map_val]
  refine List.map_congr_left fun ⟨f, hf⟩ _ => ?_
  ext x; simp [mkDisk, DiskTestFnR2.toPosTestFnR2, DiskTestFnR2.rotate, PosTestFnR2.translateTime,
    TestFnR2.translate_toFun, TestFnR2.rotate_toFun, rot2D]

/-- **Unconditional Relativistic Spectral Condition (`H ≥ |P|`) on `DirHDOSHilbertC`:**
the joint energy–momentum SNAG PVM `dirHDJointPVM hMB` of `W(t, a) = e^{-i t H} U_a^ℂ` vanishes
identically on `{z : ℂ | z.re < |z.im|}` (`E < |p|`) on the entire Hilbert space `DirHDOSHilbertC`. -/
theorem dirHDJointPVM_outside_cone_zero :
    (dirHDJointPVM hMB).E {z : ℂ | z.re < |z.im|} = 0 := by
  let S_out : Set ℂ := {z : ℂ | z.re < |z.im|}
  let P_out := (dirHDJointPVM hMB).E S_out
  have hpoly (P : PosPolyR2) : P_out (dirHDOSMkC m hm lam hlam hMB P) = 0 := by
    have hshift (δ : ℝ) (hδ : 0 < δ) :
        P_out ((dirHDTransferSemigroupC m hm lam hlam hMB).op δ hδ.le (dirHDOSMkC m hm lam hlam hMB P)) = 0 := by
      obtain ⟨r, c, hr, hrc, P₀, hP₀⟩ := posPolyTimeShift_eq_diskPoly P hδ
      have heq : (dirHDTransferSemigroupC m hm lam hlam hMB).op δ hδ.le (dirHDOSMkC m hm lam hlam hMB P) =
          diskPolyShiftVec hMB hr hrc P₀ 0 := by
        change HilbertComplexification.complexifyCLM (dirHDTransferCLM m hm lam hlam hMB δ hδ.le)
            (HilbertComplexification.ofReal (dirHDOSMk m hm lam hlam hMB P)) = _
        rw [HilbertComplexification.complexifyCLM_ofReal, dirHDTransferCLM_mk, hP₀]
        rfl
      rw [heq]; exact dirHDJointPVM_outside_cone_diskPoly hMB hr hrc P₀
    have hsc0 : (dirHDTransferSemigroupC m hm lam hlam hMB).closedOp 0 le_rfl (dirHDOSMkC m hm lam hlam hMB P) =
        dirHDOSMkC m hm lam hlam hMB P := by
      have := (dirHDTransferSemigroupC m hm lam hlam hMB).closedOp_ofReal (t := 0) le_rfl
      simpa [(dirHDTransferSemigroupC m hm lam hlam hMB).op_zero] using
        congr_arg (fun T => T (dirHDOSMkC m hm lam hlam hMB P)) this
    have htend : Tendsto (fun n : ℕ =>
        (dirHDTransferSemigroupC m hm lam hlam hMB).op (1 / ((n : ℝ) + 1)) (by positivity)
          (dirHDOSMkC m hm lam hlam hMB P)) atTop (𝓝 (dirHDOSMkC m hm lam hlam hMB P)) := by
      have h0 : Tendsto (fun n : ℕ => (⟨((1 / ((n : ℝ) + 1) : ℝ) : ℂ), by
          simp only [Complex.ofReal_re]; positivity⟩ : {s : ℂ // 0 ≤ s.re}))
          atTop (𝓝 ⟨0, le_rfl⟩) := by
        rw [tendsto_subtype_rng]
        have h0r : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        exact (Complex.continuous_ofReal.tendsto 0).comp h0r
      have hsc := ((dirHDTransferSemigroupC m hm lam hlam hMB).closedOp_strongContinuous
        (dirHDOSMkC m hm lam hlam hMB P)).tendsto ⟨0, le_rfl⟩ |>.comp h0
      rw [hsc0] at hsc
      refine hsc.congr fun n => ?_
      simp only [Function.comp_apply]
      exact congr_arg (fun T => T (dirHDOSMkC m hm lam hlam hMB P))
        ((dirHDTransferSemigroupC m hm lam hlam hMB).closedOp_ofReal
          (t := 1 / ((n : ℝ) + 1)) (by positivity))
    have hlim : Tendsto (fun n : ℕ => P_out ((dirHDTransferSemigroupC m hm lam hlam hMB).op (1 / ((n : ℝ) + 1))
        (by positivity) (dirHDOSMkC m hm lam hlam hMB P))) atTop (𝓝 (P_out (dirHDOSMkC m hm lam hlam hMB P))) :=
      (P_out.continuous.tendsto _).comp htend
    have hzero : Tendsto (fun n : ℕ => P_out ((dirHDTransferSemigroupC m hm lam hlam hMB).op (1 / ((n : ℝ) + 1))
        (by positivity) (dirHDOSMkC m hm lam hlam hMB P))) atTop (𝓝 0) := by
      simp_rw [fun n : ℕ => hshift (1 / ((n : ℝ) + 1)) (by positivity)]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim hzero
  refine ContinuousLinearMap.ext fun u => ?_
  change P_out u = 0
  have hreal (x : DirHDOSHilbert m hm lam hlam hMB) : P_out (HilbertComplexification.ofReal x) = 0 := by
    refine UniformSpace.Completion.induction_on x
      (isClosed_eq (P_out.continuous.comp HilbertComplexification.ofReal.continuous) continuous_const)
      fun y => ?_
    rcases SymmetryPhysics.LatticeGauge.osPreHilbertMk_surjective _ _ _ y with ⟨P, rfl⟩
    exact hpoly P
  have hdecomp : u = HilbertComplexification.ofReal u.re + I • HilbertComplexification.ofReal u.im := by
    ext <;> simp [HilbertComplexification.ofReal]
  rw [hdecomp, map_add, map_smul, hreal u.re, hreal u.im, smul_zero, add_zero]

/-- For every vector `u ∈ DirHDOSHilbertC`, its joint energy–momentum spectral measure
`dirHDDiagMeasure hMB u` assigns measure `0` to `{E < |p|}`. -/
theorem dirHDSpectralMeasure_outside_cone_zero (u : DirHDOSHilbertC m hm lam hlam hMB) :
    dirHDDiagMeasure hMB u {z : ℂ | z.re < |z.im|} = 0 := by
  have hS : MeasurableSet {z : ℂ | z.re < |z.im|} :=
    measurableSet_lt Complex.continuous_re.measurable (Complex.continuous_im.abs.measurable)
  rw [← dirHDJointPVM_spectralMeasure_eq hMB u, (dirHDJointPVM hMB).spectralMeasure_apply u hS,
    dirHDJointPVM_outside_cone_zero hMB]
  simp

/-- Almost every point `(E, p)` in the support of `dirHDDiagMeasure hMB u` satisfies `|p| ≤ E`. -/
theorem dirHDSpectralMeasure_ae_forward_cone (u : DirHDOSHilbertC m hm lam hlam hMB) :
    ∀ᵐ z ∂(dirHDDiagMeasure hMB u), |z.im| ≤ z.re := by
  rw [ae_iff]
  simpa [not_le] using dirHDSpectralMeasure_outside_cone_zero hMB u

end RelativisticCone

end

end SymmetryPhysics.QFT2D.Phi42D
