/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDWightmanPVM
import SymmetryPhysics.Spacetime.Wightman.TubeHolomorphy4D
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Gaussian Strip Contour Shift and Unconditional Positive Energy (`H ≥ 0`) on `DirHDOSHilbertC`

Establishes the horizontal-strip Gaussian contour-shift theorem and proves unconditionally that the
2D joint energy–momentum spectral measure on `DirHDOSHilbertC` has nonnegative energy (`H ≥ 0`):

1. **Gaussian Strip Contour Shift (`integral_gaussian_shift_im`):**
   for any function `g : ℂ → ℂ` continuous on the closed horizontal strip `{y₁ ≤ Im z ≤ y₂}`,
   holomorphic on `{y₁ < Im z < y₂}`, and polynomially bounded `‖g z‖ ≤ C (1 + ‖z‖)^k`, the
   Gaussian-weighted Fourier integral along `Im z = y₁` equals that along `Im z = y₂`.
2. **Unconditional Nonnegative Energy (`dirHDSpectralMeasure_neg_energy_zero`,
   `dirHDJointPVM_neg_energy_zero`):**
   applies `integral_gaussian_shift_im` to `dirHDTransferClosedC` on `{Im z ≤ 0}` to prove
   `μ_u({z | z.re < 0}) = 0` and `(dirHDJointPVM hMB).E {z | z.re < 0} = 0`.
3. **Laplace–Fourier Spectral Identity (`dirHD_inner_transfer_space_eq_integral`):**
   proves `⟪u, T_σ U_a^ℂ u⟫_ℂ = ∫ z, exp(-σ z.re + i a z.im) ∂μ_u` for all `σ ≥ 0`, `a ∈ ℝ`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open SymmetryPhysics.Spacetime.Wigner
open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

/-! ### 1. Polynomial-Gaussian Tail Bound & Horizontal-Strip Contour Shift -/

private lemma poly_mul_exp_neg_sq_le {b M : ℝ} (hb : 0 < b) (hM : 0 ≤ M) (k : ℕ) (x : ℝ) :
    (1 + |x| + M) ^ k * Real.exp (-b * x ^ 2) ≤
      ((k.factorial : ℝ) * (2 / b) ^ k * Real.exp ((b / 2) * (1 + M) + b / 8)) *
        Real.exp (-(b / 2) * x ^ 2) := by
  have hu : 0 ≤ (b / 2) * (1 + |x| + M) := by positivity
  have hfac := Real.pow_div_factorial_le_exp ((b / 2) * (1 + |x| + M)) hu k
  have hpow : (1 + |x| + M) ^ k ≤ (k.factorial : ℝ) * (2 / b) ^ k * Real.exp ((b / 2) * (1 + |x| + M)) := by
    have h1 : ((b / 2) * (1 + |x| + M)) ^ k ≤ Real.exp ((b / 2) * (1 + |x| + M)) * (k.factorial : ℝ) :=
      (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp hfac
    have h2 : (1 + |x| + M) ^ k = (2 / b) ^ k * ((b / 2) * (1 + |x| + M)) ^ k := by
      rw [← mul_pow]; congr 1; field_simp [hb.ne']
    rw [h2]
    calc (2 / b) ^ k * ((b / 2) * (1 + |x| + M)) ^ k
        ≤ (2 / b) ^ k * (Real.exp ((b / 2) * (1 + |x| + M)) * (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hsq : (b / 2) * (1 + |x| + M) + (-b * x ^ 2) ≤ ((b / 2) * (1 + M) + b / 8) + (-(b / 2) * x ^ 2) := by
    have hcomp : 0 ≤ (b / 2) * (|x| - 1 / 2) ^ 2 := by positivity
    nlinarith [sq_abs x]
  calc (1 + |x| + M) ^ k * Real.exp (-b * x ^ 2)
      ≤ ((k.factorial : ℝ) * (2 / b) ^ k * Real.exp ((b / 2) * (1 + |x| + M))) * Real.exp (-b * x ^ 2) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (k.factorial : ℝ) * (2 / b) ^ k * Real.exp ((b / 2) * (1 + |x| + M) + (-b * x ^ 2)) := by
        rw [mul_assoc, ← Real.exp_add]
    _ ≤ (k.factorial : ℝ) * (2 / b) ^ k * Real.exp (((b / 2) * (1 + M) + b / 8) + (-(b / 2) * x ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsq) (by positivity)
    _ = ((k.factorial : ℝ) * (2 / b) ^ k * Real.exp ((b / 2) * (1 + M) + b / 8)) *
          Real.exp (-(b / 2) * x ^ 2) := by rw [Real.exp_add]; ring

/-- **Gaussian Strip Contour Shift:** if `g : ℂ → ℂ` is continuous on the closed horizontal strip
`{z | y₁ ≤ z.im ≤ y₂}`, holomorphic on the open strip `{z | y₁ < z.im < y₂}`, and polynomially
bounded on the closed strip, then for every `b > 0` and `α : ℝ`, the Gaussian-weighted Fourier
integral along `Im z = y₁` equals that along `Im z = y₂`. -/
theorem integral_gaussian_shift_im {g : ℂ → ℂ} {y₁ y₂ b C : ℝ} (hy : y₁ < y₂) (hb : 0 < b)
    (hC : 0 ≤ C) {k : ℕ} (α : ℝ)
    (hcont : ContinuousOn g {z : ℂ | y₁ ≤ z.im ∧ z.im ≤ y₂})
    (hdiff : DifferentiableOn ℂ g {z : ℂ | y₁ < z.im ∧ z.im < y₂})
    (hbd : ∀ z : ℂ, y₁ ≤ z.im → z.im ≤ y₂ → ‖g z‖ ≤ C * (1 + ‖z‖) ^ k) :
    (∫ x : ℝ, Complex.exp (-(b : ℂ) * ((x : ℂ) + (y₁ : ℂ) * I) ^ 2 +
        I * (α : ℂ) * ((x : ℂ) + (y₁ : ℂ) * I)) * g ((x : ℂ) + (y₁ : ℂ) * I)) =
    (∫ x : ℝ, Complex.exp (-(b : ℂ) * ((x : ℂ) + (y₂ : ℂ) * I) ^ 2 +
        I * (α : ℂ) * ((x : ℂ) + (y₂ : ℂ) * I)) * g ((x : ℂ) + (y₂ : ℂ) * I)) := by
  let F : ℂ → ℂ := fun z => Complex.exp (-(b : ℂ) * z ^ 2 + I * (α : ℂ) * z) * g z
  let M : ℝ := max |y₁| |y₂|
  have hM : 0 ≤ M := (abs_nonneg y₁).trans (le_max_left _ _)
  let K : ℝ := C * Real.exp (b * M ^ 2 + |α| * M)
  have hK : 0 ≤ K := by positivity
  let A : ℝ := (k.factorial : ℝ) * (2 / b) ^ k * Real.exp ((b / 2) * (1 + M) + b / 8)
  have hF_bd : ∀ z : ℂ, y₁ ≤ z.im → z.im ≤ y₂ →
      ‖F z‖ ≤ (K * A) * Real.exp (-(b / 2) * z.re ^ 2) := by
    intro z hz1 hz2
    have hzim : |z.im| ≤ M := abs_le.mpr ⟨by linarith [neg_abs_le y₁, le_max_left |y₁| |y₂|],
      by linarith [le_abs_self y₂, le_max_right |y₁| |y₂|]⟩
    have hre_exp : (-(b : ℂ) * z ^ 2 + I * (α : ℂ) * z).re = -b * z.re ^ 2 + b * z.im ^ 2 - α * z.im := by
      simp [sq, Complex.add_re, Complex.mul_re, Complex.mul_im]; ring
    have hzn : ‖z‖ ≤ |z.re| + M := (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add le_rfl hzim)
    have hexp_le : Real.exp (-b * z.re ^ 2 + b * z.im ^ 2 - α * z.im) ≤
        Real.exp (b * M ^ 2 + |α| * M) * Real.exp (-b * z.re ^ 2) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hsq : z.im ^ 2 ≤ M ^ 2 := by nlinarith [sq_abs z.im, sq_abs M, abs_nonneg z.im]
      have ha : -(α * z.im) ≤ |α| * M :=
        (neg_le_abs _).trans ((abs_mul α z.im).le.trans (mul_le_mul_of_nonneg_left hzim (abs_nonneg α)))
      nlinarith
    calc ‖F z‖ = Real.exp (-b * z.re ^ 2 + b * z.im ^ 2 - α * z.im) * ‖g z‖ := by
          dsimp only [F]; rw [norm_mul, Complex.norm_exp, hre_exp]
      _ ≤ (Real.exp (b * M ^ 2 + |α| * M) * Real.exp (-b * z.re ^ 2)) * (C * (1 + |z.re| + M) ^ k) :=
          mul_le_mul hexp_le ((hbd z hz1 hz2).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by linarith) k) hC)) (norm_nonneg _) (by positivity)
      _ = K * ((1 + |z.re| + M) ^ k * Real.exp (-b * z.re ^ 2)) := by dsimp only [K]; ring
      _ ≤ K * (A * Real.exp (-(b / 2) * z.re ^ 2)) :=
          mul_le_mul_of_nonneg_left (poly_mul_exp_neg_sq_le hb hM k z.re) hK
      _ = (K * A) * Real.exp (-(b / 2) * z.re ^ 2) := by ring
  have hF_cont : ContinuousOn F {z : ℂ | y₁ ≤ z.im ∧ z.im ≤ y₂} :=
    ((by fun_prop : Continuous fun z : ℂ => Complex.exp (-(b : ℂ) * z ^ 2 + I * (α : ℂ) * z)).continuousOn).mul hcont
  have hF_diff : DifferentiableOn ℂ F {z : ℂ | y₁ < z.im ∧ z.im < y₂} :=
    ((by fun_prop : Differentiable ℂ fun z : ℂ => Complex.exp (-(b : ℂ) * z ^ 2 + I * (α : ℂ) * z)).differentiableOn).mul hdiff
  have hF_int_line {y : ℝ} (hy1 : y₁ ≤ y) (hy2 : y ≤ y₂) :
      Integrable (fun x : ℝ => F ((x : ℂ) + (y : ℂ) * I)) volume := by
    have hmc : Continuous (fun x : ℝ => F ((x : ℂ) + (y : ℂ) * I)) :=
      hF_cont.comp_continuous (Complex.continuous_ofReal.add continuous_const) fun x => ⟨by simpa using hy1, by simpa using hy2⟩
    refine ((integrable_exp_neg_mul_sq (half_pos hb)).const_mul (K * A)).mono' hmc.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa using hF_bd ((x : ℂ) + (y : ℂ) * I) (by simpa using hy1) (by simpa using hy2))
  have hrect (T : ℝ) :
      (∫ x in (-T)..T, F ((x : ℂ) + (y₁ : ℂ) * I)) - (∫ x in (-T)..T, F ((x : ℂ) + (y₂ : ℂ) * I)) =
        I * ((∫ y in y₁..y₂, F ((-T : ℂ) + (y : ℂ) * I)) - (∫ y in y₁..y₂, F ((T : ℂ) + (y : ℂ) * I))) := by
    have h0 := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn F
      ((-T : ℂ) + (y₁ : ℂ) * I) ((T : ℂ) + (y₂ : ℂ) * I)
      (hF_cont.mono fun z hz => by
        have him : z.im ∈ Set.uIcc y₁ y₂ := by simpa [Complex.Rectangle, Complex.mem_reProdIm] using hz.2
        rwa [Set.uIcc_of_le hy.le] at him)
      (hF_diff.mono fun z hz => by
        have him : z.im ∈ Set.Ioo (min y₁ y₂) (max y₁ y₂) := by simpa [Complex.mem_reProdIm] using hz.2
        rwa [min_eq_left hy.le, max_eq_right hy.le] at him)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, sub_self, add_zero, Complex.add_im, Complex.mul_im, mul_one, zero_add, smul_eq_mul,
      Complex.ofReal_neg, Complex.neg_re, Complex.neg_im, neg_zero] at h0
    linear_combination h0
  have hlim1 : Tendsto (fun T : ℝ => ∫ x in (-T)..T, F ((x : ℂ) + (y₁ : ℂ) * I)) atTop
      (𝓝 (∫ x : ℝ, F ((x : ℂ) + (y₁ : ℂ) * I))) :=
    intervalIntegral_tendsto_integral (hF_int_line le_rfl hy.le) tendsto_neg_atTop_atBot tendsto_id
  have hlim2 : Tendsto (fun T : ℝ => ∫ x in (-T)..T, F ((x : ℂ) + (y₂ : ℂ) * I)) atTop
      (𝓝 (∫ x : ℝ, F ((x : ℂ) + (y₂ : ℂ) * I))) :=
    intervalIntegral_tendsto_integral (hF_int_line hy.le le_rfl) tendsto_neg_atTop_atBot tendsto_id
  have hside (s : ℝ) (hs : s ^ 2 = 1) :
      Tendsto (fun T : ℝ => ∫ y in y₁..y₂, F (((s * T : ℝ) : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    have hbd_T : ∀ T : ℝ, ‖∫ y in y₁..y₂, F (((s * T : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
        (K * A * (y₂ - y₁)) * Real.exp (-(b / 2) * T ^ 2) := fun T => by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (K * A) * Real.exp (-(b / 2) * T ^ 2))
        fun y hy' => ?_).trans_eq (by rw [abs_of_pos (sub_pos.mpr hy)]; ring)
      rw [Set.uIoc_of_le hy.le] at hy'
      have hst2 : (s * T) ^ 2 = T ^ 2 := by rw [mul_pow, hs, one_mul]
      simpa [hst2] using hF_bd (((s * T : ℝ) : ℂ) + (y : ℂ) * I) (by simpa using hy'.1.le) (by simpa using hy'.2)
    have hzero : Tendsto (fun T : ℝ => (K * A * (y₂ - y₁)) * Real.exp (-(b / 2) * T ^ 2)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun T : ℝ => -(b / 2) * T ^ 2) atTop atBot := by
        have h1 : Tendsto (fun T : ℝ => -((b / 2) * T ^ 2)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (half_pos hb))
        exact h1.congr fun T => by ring
      simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul (K * A * (y₂ - y₁))
    exact squeeze_zero_norm hbd_T hzero
  have hrhs_zero : Tendsto (fun T : ℝ => I * ((∫ y in y₁..y₂, F ((-T : ℂ) + (y : ℂ) * I)) -
      (∫ y in y₁..y₂, F ((T : ℂ) + (y : ℂ) * I)))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun T : ℝ => ∫ y in y₁..y₂, F ((-T : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) :=
      (hside (-1) (by norm_num)).congr fun T => by simp
    have hpos : Tendsto (fun T : ℝ => ∫ y in y₁..y₂, F ((T : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) :=
      (hside 1 (by norm_num)).congr fun T => by simp
    simpa using (hneg.sub hpos).const_mul I
  exact sub_eq_zero.mp (tendsto_nhds_unique ((hlim1.sub hlim2).congr hrect) hrhs_zero)

/-! ### 2. Unconditional Nonnegative Energy (`H ≥ 0`) & Laplace–Fourier Identity -/

section NonnegEnergy

variable {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
variable (hMB : DirichletHDMonotoneAndBounded m hm lam hlam)

private lemma dirHDTransferClosedC_inner_continuousOn (u v : DirHDOSHilbertC m hm lam hlam hMB) :
    ContinuousOn (fun s : ℂ => if h : 0 ≤ s.re then ⟪u, dirHDTransferClosedC m hm lam hlam hMB s h v⟫_ℂ else 0)
      {s : ℂ | 0 ≤ s.re} := by
  have hf : Continuous (fun s : {s : ℂ // 0 ≤ s.re} =>
      ⟪u, (dirHDTransferSemigroupC m hm lam hlam hMB).closedOp s.1 s.2 v⟫_ℂ) :=
    (innerSL ℂ u).continuous.comp ((dirHDTransferSemigroupC m hm lam hlam hMB).closedOp_strongContinuous v)
  rw [continuousOn_iff_continuous_domRestrict]
  exact hf.congr fun s => by
    change ⟪u, (dirHDTransferSemigroupC m hm lam hlam hMB).closedOp s.1 s.2 v⟫_ℂ =
      if h : 0 ≤ s.1.re then ⟪u, dirHDTransferClosedC m hm lam hlam hMB s.1 h v⟫_ℂ else 0
    rw [dif_pos s.2]; rfl

/-- **Unconditional Nonnegative Energy (`H ≥ 0`) on `DirHDOSHilbertC`:**
for every `u ∈ DirHDOSHilbertC`, its 2D joint energy–momentum spectral measure assigns measure `0`
to the negative-energy half-plane `{z : ℂ | z.re < 0}`. -/
theorem dirHDSpectralMeasure_neg_energy_zero (u : DirHDOSHilbertC m hm lam hlam hMB) :
    dirHDDiagMeasure hMB u {z : ℂ | z.re < 0} = 0 := by
  let μ := dirHDDiagMeasure hMB u
  let F₀ : ℂ → ℂ := fun s => if h : 0 ≤ s.re then ⟪u, dirHDTransferClosedC m hm lam hlam hMB s h u⟫_ℂ else 0
  let g : ℂ → ℂ := fun ζ => F₀ (I * ζ)
  have hg_cont : ContinuousOn g {ζ : ℂ | ζ.im ≤ 0} :=
    (dirHDTransferClosedC_inner_continuousOn hMB u u).comp (continuous_const.mul continuous_id).continuousOn
      fun ζ hζ => by simpa using hζ
  have hg_diff : DifferentiableOn ℂ g {ζ : ℂ | ζ.im < 0} := fun ζ hζ => by
    have hopen : IsOpen {w : ℂ | w.im < 0} := isOpen_lt Complex.continuous_im continuous_const
    have hhol : DifferentiableAt ℂ (fun w => ⟪u, dirHDTransferHolC m hm lam hlam hMB (I * w) u⟫_ℂ) ζ :=
      (innerSL ℂ u).differentiableAt.comp ζ
        ((((dirHDTransferSemigroupC m hm lam hlam hMB).holOp_hasDerivAt (by simpa using hζ)).differentiableAt.clm_apply
          (differentiableAt_const u)).comp ζ ((differentiableAt_const I).mul differentiableAt_id))
    refine (hhol.congr_of_eventuallyEq (Filter.eventually_of_mem (hopen.mem_nhds hζ) fun w hw => ?_)).differentiableWithinAt
    dsimp only [g, F₀]; rw [dif_pos (by simpa using hw.le), dirHDTransferClosedC,
      (dirHDTransferSemigroupC m hm lam hlam hMB).closedOp_eq_holOp (by simpa using hw)]; rfl
  have hg_bd : ∀ ζ : ℂ, ζ.im ≤ 0 → ‖g ζ‖ ≤ ‖u‖ ^ 2 := fun ζ hζ => by
    dsimp only [g, F₀]; rw [dif_pos (by simpa using hζ)]
    calc ‖⟪u, dirHDTransferClosedC m hm lam hlam hMB (I * ζ) (by simpa using hζ) u⟫_ℂ‖
        ≤ ‖u‖ * ‖dirHDTransferClosedC m hm lam hlam hMB (I * ζ) (by simpa using hζ) u‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖dirHDTransferClosedC m hm lam hlam hMB (I * ζ) (by simpa using hζ)‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left ((dirHDTransferClosedC m hm lam hlam hMB _ _).le_opNorm u) (norm_nonneg u)
      _ ≤ ‖u‖ * (1 * ‖u‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          ((dirHDTransferSemigroupC m hm lam hlam hMB).closedOp_norm_le _) (norm_nonneg u)) (norm_nonneg u)
      _ = ‖u‖ ^ 2 := by ring
  have hg_real (x : ℝ) : g (x : ℂ) = ⟪u, dirHDSpacetimeU hMB (-x : ℂ) u⟫_ℂ := by
    dsimp only [g, F₀]; rw [dif_pos (by simp), dirHDTransferClosedC,
      (dirHDTransferSemigroupC m hm lam hlam hMB).closedOp_mul_I]
    simp only [dirHDSpacetimeU, dirHDSpacetimeUnitaryC, LinearIsometryEquiv.trans_apply,
      Complex.neg_re, Complex.ofReal_re, neg_neg, Complex.neg_im, Complex.ofReal_im, neg_zero]
    have hsp : dirHDSpaceUnitaryC m hm lam hlam hMB 0 u = u := by
      change dirHDSpaceCLMC m hm lam hlam hMB 0 u = u
      rw [dirHDSpaceCLMC, dirHDSpaceCLM_zero, HilbertComplexification.complexifyCLM_id]; rfl
    rw [hsp]; rfl
  have hzero_ball (E₀ : ℝ) (hE₀ : E₀ < 0) : μ {z : ℂ | |z.re - E₀| < (-E₀) / 2} = 0 := by
    set δ : ℝ := (-E₀) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hbd_b (b : ℝ) (hb : 0 < b) :
        ∫ z : ℂ, Real.exp (-(z.re - E₀) ^ 2 / (4 * b)) ∂μ ≤ Real.exp (-E₀ ^ 2 / (4 * b)) * ‖u‖ ^ 2 := by
      set τ : ℝ := -E₀ / (2 * b)
      have hτ : 0 < τ := div_pos (neg_pos.mpr hE₀) (by positivity)
      have hshift := integral_gaussian_shift_im (g := g) (y₁ := -τ) (y₂ := 0) (b := b) (C := ‖u‖ ^ 2)
        (k := 0) (α := E₀) (neg_lt_zero.mpr hτ) hb (sq_nonneg _)
        (hg_cont.mono fun ζ hζ => hζ.2) (hg_diff.mono fun ζ hζ => hζ.2)
        (fun ζ _ h2 => by simpa using hg_bd ζ h2)
      have hLHS_norm : ‖∫ x : ℝ, Complex.exp (-(b : ℂ) * ((x : ℂ) + ((-τ : ℝ) : ℂ) * I) ^ 2 +
            I * (E₀ : ℂ) * ((x : ℂ) + ((-τ : ℝ) : ℂ) * I)) * g ((x : ℂ) + ((-τ : ℝ) : ℂ) * I)‖ ≤
          Real.sqrt (Real.pi / b) * Real.exp (-E₀ ^ 2 / (4 * b)) * ‖u‖ ^ 2 := by
        refine (norm_integral_le_integral_norm _).trans ?_
        have hpt : ∀ x : ℝ, ‖Complex.exp (-(b : ℂ) * ((x : ℂ) + ((-τ : ℝ) : ℂ) * I) ^ 2 +
            I * (E₀ : ℂ) * ((x : ℂ) + ((-τ : ℝ) : ℂ) * I)) * g ((x : ℂ) + ((-τ : ℝ) : ℂ) * I)‖ ≤
            (Real.exp (-E₀ ^ 2 / (4 * b)) * ‖u‖ ^ 2) * Real.exp (-b * x ^ 2) := fun x => by
          rw [norm_mul, Complex.norm_exp]
          have hre : (-(b : ℂ) * ((x : ℂ) + ((-τ : ℝ) : ℂ) * I) ^ 2 +
              I * (E₀ : ℂ) * ((x : ℂ) + ((-τ : ℝ) : ℂ) * I)).re = -E₀ ^ 2 / (4 * b) + (-b * x ^ 2) := by
            simp only [sq, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
              Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im,
              Complex.neg_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add]
            dsimp only [τ]; field_simp [hb.ne']; ring
          rw [hre, Real.exp_add]
          calc Real.exp (-E₀ ^ 2 / (4 * b)) * Real.exp (-b * x ^ 2) * ‖g ((x : ℂ) + ((-τ : ℝ) : ℂ) * I)‖
              ≤ Real.exp (-E₀ ^ 2 / (4 * b)) * Real.exp (-b * x ^ 2) * ‖u‖ ^ 2 :=
                mul_le_mul_of_nonneg_left (hg_bd _ (by simp [hτ.le])) (by positivity)
            _ = _ := by ring
        have hgc : Continuous (fun x : ℝ => g ((x : ℂ) + ((-τ : ℝ) : ℂ) * I)) :=
          hg_cont.comp_continuous (Complex.continuous_ofReal.add continuous_const) fun _ => by simp [hτ.le]
        have hint : Integrable (fun x : ℝ => ‖Complex.exp (-(b : ℂ) * ((x : ℂ) + ((-τ : ℝ) : ℂ) * I) ^ 2 +
            I * (E₀ : ℂ) * ((x : ℂ) + ((-τ : ℝ) : ℂ) * I)) * g ((x : ℂ) + ((-τ : ℝ) : ℂ) * I)‖) volume :=
          ((integrable_exp_neg_mul_sq hb).const_mul (Real.exp (-E₀ ^ 2 / (4 * b)) * ‖u‖ ^ 2)).mono'
            (((by fun_prop : Continuous fun x : ℝ => Complex.exp _).mul hgc).norm.aestronglyMeasurable)
            (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt x)
        calc _ ≤ ∫ x : ℝ, (Real.exp (-E₀ ^ 2 / (4 * b)) * ‖u‖ ^ 2) * Real.exp (-b * x ^ 2) :=
              integral_mono hint ((integrable_exp_neg_mul_sq hb).const_mul _) hpt
          _ = Real.sqrt (Real.pi / b) * Real.exp (-E₀ ^ 2 / (4 * b)) * ‖u‖ ^ 2 := by
              rw [integral_const_mul, integral_gaussian b]; ring
      have hRHS_eq : (∫ x : ℝ, Complex.exp (-(b : ℂ) * ((x : ℂ) + (0 : ℂ) * I) ^ 2 +
            I * (E₀ : ℂ) * ((x : ℂ) + (0 : ℂ) * I)) * g ((x : ℂ) + (0 : ℂ) * I)) =
          ((Real.sqrt (Real.pi / b) * ∫ z : ℂ, Real.exp (-(z.re - E₀) ^ 2 / (4 * b)) ∂μ : ℝ) : ℂ) := by
        have hrew : ∀ x : ℝ, Complex.exp (-(b : ℂ) * ((x : ℂ) + (0 : ℂ) * I) ^ 2 +
              I * (E₀ : ℂ) * ((x : ℂ) + (0 : ℂ) * I)) * g ((x : ℂ) + (0 : ℂ) * I) =
            ∫ z : ℂ, (Complex.exp (I * ((E₀ - z.re : ℝ) : ℂ) * (x : ℂ)) * Complex.exp (-(b : ℂ) * (x : ℂ) ^ 2)) ∂μ := by
          intro x; simp only [zero_mul, add_zero, hg_real, dirHDDiagMeasure_fourier, ← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun z => ?_); dsimp only
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
          simp only [map_neg, Complex.conj_ofReal, neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
          push_cast; ring
        simp_rw [hrew]
        have hfub : Integrable (Function.uncurry fun (x : ℝ) (z : ℂ) =>
            Complex.exp (I * ((E₀ - z.re : ℝ) : ℂ) * (x : ℂ)) * Complex.exp (-(b : ℂ) * (x : ℂ) ^ 2))
            (volume.prod μ) := by
          refine ((integrable_exp_neg_mul_sq hb).mul_prod (integrable_const (1 : ℝ) (μ := μ))).mono'
            (by unfold Function.uncurry; fun_prop) (ae_of_all _ fun ⟨x, z⟩ => ?_)
          simp only [Function.uncurry, norm_mul, Complex.norm_exp, mul_one]
          have h1 : (I * ((E₀ - z.re : ℝ) : ℂ) * (x : ℂ)).re = 0 := by simp
          have h2 : (-(b : ℂ) * (x : ℂ) ^ 2).re = -b * x ^ 2 := by
            rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
          rw [h1, Real.exp_zero, one_mul, h2]
        rw [integral_integral_swap hfub]
        have hinner (z : ℂ) : (∫ x : ℝ, Complex.exp (I * ((E₀ - z.re : ℝ) : ℂ) * (x : ℂ)) *
              Complex.exp (-(b : ℂ) * (x : ℂ) ^ 2)) =
            ((Real.sqrt (Real.pi / b) * Real.exp (-(z.re - E₀) ^ 2 / (4 * b)) : ℝ) : ℂ) := by
          rw [fourierIntegral_gaussian (by simpa using hb) ((E₀ - z.re : ℝ) : ℂ)]
          have hsqrt : ((Real.pi : ℂ) / (b : ℂ)) ^ ((1 : ℂ) / 2) = (Real.sqrt (Real.pi / b) : ℂ) := by
            rw [← Complex.ofReal_div, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]; push_cast; rfl
          rw [hsqrt, Complex.ofReal_mul, Complex.ofReal_exp]; congr 2; push_cast; ring
        simp_rw [hinner, Complex.ofReal_mul]
        rw [integral_const_mul]
        have hint_r : Integrable (fun z : ℂ => Real.exp (-(z.re - E₀) ^ 2 / (4 * b))) μ :=
          (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun z => by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)))
        congr 1
        exact Complex.ofRealCLM.integral_comp_comm hint_r
      simp only [Complex.ofReal_zero] at hshift
      rw [hshift, hRHS_eq, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (integral_nonneg fun _ => (Real.exp_pos _).le))] at hLHS_norm
      have hsq_pos : 0 < Real.sqrt (Real.pi / b) := Real.sqrt_pos.mpr (div_pos Real.pi_pos hb)
      nlinarith
    have hreal_zero : μ.real {z : ℂ | |z.re - E₀| < δ} = 0 := by
      refine le_antisymm ?_ ENNReal.toReal_nonneg
      by_contra hpos; push Not at hpos
      have hle_b (b : ℝ) (hb : 0 < b) :
          μ.real {z : ℂ | |z.re - E₀| < δ} ≤ Real.exp (-3 * E₀ ^ 2 / (16 * b)) * ‖u‖ ^ 2 := by
        have hset : Real.exp (-δ ^ 2 / (4 * b)) * μ.real {z : ℂ | |z.re - E₀| < δ} ≤
            ∫ z : ℂ, Real.exp (-(z.re - E₀) ^ 2 / (4 * b)) ∂μ := by
          have hint_r : Integrable (fun z : ℂ => Real.exp (-(z.re - E₀) ^ 2 / (4 * b))) μ :=
            (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun z => by
              rw [Real.norm_of_nonneg (Real.exp_pos _).le]
              exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)))
          have hs_meas : MeasurableSet {z : ℂ | |z.re - E₀| < δ} :=
            (isOpen_lt ((Complex.continuous_re.sub continuous_const).abs) continuous_const).measurableSet
          calc Real.exp (-δ ^ 2 / (4 * b)) * μ.real {z : ℂ | |z.re - E₀| < δ}
              = ∫ _ in {z : ℂ | |z.re - E₀| < δ}, Real.exp (-δ ^ 2 / (4 * b)) ∂μ := by
                rw [setIntegral_const, smul_eq_mul, mul_comm]
            _ ≤ ∫ z in {z : ℂ | |z.re - E₀| < δ}, Real.exp (-(z.re - E₀) ^ 2 / (4 * b)) ∂μ := by
                refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint_r.integrableOn hs_meas fun z hz => ?_
                change |z.re - E₀| < δ at hz
                refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by positivity))
                have hsq : (z.re - E₀) ^ 2 ≤ δ ^ 2 := by nlinarith [sq_abs (z.re - E₀), abs_nonneg (z.re - E₀)]
                linarith
            _ ≤ ∫ z : ℂ, Real.exp (-(z.re - E₀) ^ 2 / (4 * b)) ∂μ :=
                setIntegral_le_integral hint_r (ae_of_all _ fun _ => (Real.exp_pos _).le)
        have hcomb := hset.trans (hbd_b b hb)
        have hmul := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos (δ ^ 2 / (4 * b))).le
        rw [← mul_assoc, ← Real.exp_add, show δ ^ 2 / (4 * b) + -δ ^ 2 / (4 * b) = 0 by ring,
          Real.exp_zero, one_mul, ← mul_assoc, ← Real.exp_add] at hmul
        refine hmul.trans_eq ?_; congr 2; dsimp only [δ]; field_simp [hb.ne']; ring
      have htend : Tendsto (fun n : ℕ => Real.exp (-3 * E₀ ^ 2 / (16 * (1 / ((n : ℝ) + 1)))) * ‖u‖ ^ 2)
          atTop (𝓝 0) := by
        have hrew : (fun n : ℕ => Real.exp (-3 * E₀ ^ 2 / (16 * (1 / ((n : ℝ) + 1)))) * ‖u‖ ^ 2) =
            fun n : ℕ => Real.exp (-((3 * E₀ ^ 2 / 16) * ((n : ℝ) + 1))) * ‖u‖ ^ 2 := funext fun n => by
          congr 2; field_simp
        rw [hrew]
        have hE2 : (0 : ℝ) < 3 * E₀ ^ 2 / 16 := by nlinarith [sq_pos_of_pos (neg_pos.mpr hE₀)]
        have h1 : Tendsto (fun n : ℕ => Real.exp (-((3 * E₀ ^ 2 / 16) * ((n : ℝ) + 1)))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp <|
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop hE2)
        simpa using h1.mul_const (‖u‖ ^ 2)
      have hge := ge_of_tendsto htend (Eventually.of_forall fun n => hle_b (1 / ((n : ℝ) + 1)) (by positivity))
      linarith
    exact ((ENNReal.toReal_eq_zero_iff (μ {z : ℂ | |z.re - E₀| < δ})).mp hreal_zero).resolve_right (measure_ne_top _ _)
  have hcov : {z : ℂ | z.re < 0} ⊆ ⋃ q : {q : ℚ // (q : ℝ) < 0}, {z : ℂ | |z.re - (q : ℝ)| < (-(q : ℝ)) / 2} := by
    intro z hz; change z.re < 0 at hz
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show z.re < (2 / 3 : ℝ) * z.re by linarith)
    refine Set.mem_iUnion.mpr ⟨⟨q, by linarith⟩, ?_⟩
    change |z.re - (q : ℝ)| < (-(q : ℝ)) / 2
    rw [abs_lt]; constructor <;> linarith
  exact measure_mono_null hcov (measure_iUnion_null fun q => hzero_ball q.1 q.2)

/-- **Operator-Level Nonnegative Energy (`H ≥ 0`) on `DirHDOSHilbertC`.** -/
theorem dirHDJointPVM_neg_energy_zero :
    (dirHDJointPVM hMB).E {z : ℂ | z.re < 0} = 0 := by
  refine ContinuousLinearMap.ext fun u => ?_
  have hs : MeasurableSet {z : ℂ | z.re < 0} :=
    (isOpen_lt Complex.continuous_re continuous_const).measurableSet
  have h0 : (dirHDJointPVM hMB).spectralMeasure u {z : ℂ | z.re < 0} = 0 := by
    rw [dirHDJointPVM_spectralMeasure_eq]; exact dirHDSpectralMeasure_neg_energy_zero hMB u
  rw [(dirHDJointPVM hMB).spectralMeasure_apply u hs, ENNReal.ofReal_eq_zero] at h0
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _)))

/-- **Exact Laplace–Fourier Spectral Identity for `T_σ U_a^ℂ`:**
for every `u ∈ DirHDOSHilbertC`, `σ ≥ 0`, and `a ∈ ℝ`,
`⟪u, T_σ U_a^ℂ u⟫_ℂ = ∫ z, exp(-σ z.re + i a z.im) ∂μ_u`. -/
theorem dirHD_inner_transfer_space_eq_integral (u : DirHDOSHilbertC m hm lam hlam hMB)
    {σ : ℝ} (hσ : 0 ≤ σ) (a : ℝ) :
    ⟪u, (dirHDTransferSemigroupC m hm lam hlam hMB).op σ hσ
      (dirHDSpaceUnitaryC m hm lam hlam hMB a u)⟫_ℂ =
      ∫ z : ℂ, Complex.exp (-(σ : ℂ) * (z.re : ℂ) + I * (a : ℂ) * (z.im : ℂ)) ∂(dirHDDiagMeasure hMB u) := by
  let μ := dirHDDiagMeasure hMB u
  have hae : ∀ᵐ z ∂μ, 0 ≤ z.re := by
    rw [ae_iff]; simpa [not_le] using dirHDSpectralMeasure_neg_energy_zero hMB u
  let F₁ : ℂ → ℂ := fun w => ⟪u, dirHDTransferHolC m hm lam hlam hMB w
    (dirHDSpaceUnitaryC m hm lam hlam hMB a u)⟫_ℂ
  let F₂ : ℂ → ℂ := fun w => ∫ z : ℂ, Complex.exp (-w * (z.re : ℂ) + I * (a : ℂ) * (z.im : ℂ)) ∂μ
  have hF2_int (w : ℂ) (hw : 0 ≤ w.re) :
      Integrable (fun z : ℂ => Complex.exp (-w * (z.re : ℂ) + I * (a : ℂ) * (z.im : ℂ))) μ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [hae] with z hz
    rw [Complex.norm_exp, show (-w * (z.re : ℂ) + I * (a : ℂ) * (z.im : ℂ)).re = -w.re * z.re by
      simp [Complex.add_re, Complex.mul_re]]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hF1_diff : DifferentiableOn ℂ F₁ {w : ℂ | 0 < w.re} := fun w hw =>
    ((innerSL ℂ u).differentiableAt.comp w
      (((dirHDTransferSemigroupC m hm lam hlam hMB).holOp_hasDerivAt hw).differentiableAt.clm_apply
        (differentiableAt_const _))).differentiableWithinAt
  have hF2_diff : DifferentiableOn ℂ F₂ {w : ℂ | 0 < w.re} := fun w₀ hw₀ => by
    let δ : ℝ := w₀.re / 2; have hδ : 0 < δ := half_pos hw₀
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun (w : ℂ) (z : ℂ) => Complex.exp (-w * (z.re : ℂ) + I * (a : ℂ) * (z.im : ℂ)))
      (F' := fun (w : ℂ) (z : ℂ) => -(z.re : ℂ) * Complex.exp (-w * (z.re : ℂ) + I * (a : ℂ) * (z.im : ℂ)))
      (x₀ := w₀) (s := Metric.ball w₀ δ) (Metric.ball_mem_nhds w₀ hδ)
      (Eventually.of_forall fun w => by fun_prop) (hF2_int w₀ hw₀.le) (by fun_prop)
      (bound := fun _ => (1 / (Real.exp 1 * δ)))
      (by
        filter_upwards [hae] with z hz w hw
        have hw_re : δ ≤ w.re := by
          have h1 : |w.re - w₀.re| ≤ ‖w - w₀‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - w₀)
          have h2 : ‖w - w₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          dsimp only [δ] at h2 ⊢; linarith [(abs_le.mp h1).1]
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hz, Complex.norm_exp,
          show (-w * (z.re : ℂ) + I * (a : ℂ) * (z.im : ℂ)).re = -w.re * z.re by simp [Complex.add_re, Complex.mul_re]]
        have hxe : δ * z.re * Real.exp (-(δ * z.re)) ≤ Real.exp (-1) := by
          have h2 : δ * z.re ≤ Real.exp (δ * z.re - 1) := by linarith [Real.add_one_le_exp (δ * z.re - 1)]
          calc δ * z.re * Real.exp (-(δ * z.re)) ≤ Real.exp (δ * z.re - 1) * Real.exp (-(δ * z.re)) :=
                mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
            _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
        have hle : z.re * Real.exp (-w.re * z.re) ≤ z.re * Real.exp (-(δ * z.re)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hz
        have hfin : z.re * Real.exp (-(δ * z.re)) ≤ 1 / (Real.exp 1 * δ) := by
          rw [le_div_iff₀ (by positivity)]
          have hmul := mul_le_mul_of_nonneg_left hxe (Real.exp_pos 1).le
          have hexp1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
          nlinarith
        exact hle.trans hfin)
      (integrable_const _)
      (Eventually.of_forall fun z w _ => by
        have h1 : HasDerivAt (fun s : ℂ => -s * (z.re : ℂ) + I * (a : ℂ) * (z.im : ℂ)) (-(z.re : ℂ)) w := by
          simpa using ((hasDerivAt_id w).neg.mul_const (z.re : ℂ)).add_const (I * (a : ℂ) * (z.im : ℂ))
        simpa [mul_comm] using h1.cexp)
    exact hd.2.differentiableAt.differentiableWithinAt
  have hF1_eq_F2 {w : ℂ} (hw : 0 < w.re) : F₁ w = F₂ w := by
    let F₁c : ℂ → ℂ := fun s => if h : 0 ≤ s.re then
      ⟪u, dirHDTransferClosedC m hm lam hlam hMB s h (dirHDSpaceUnitaryC m hm lam hlam hMB a u)⟫_ℂ else 0
    let G : ℂ → ℂ := fun ζ => F₁c (-I * ζ) - F₂ (-I * ζ)
    have hF1c_eq {s : ℂ} (hs : 0 < s.re) : F₁c s = F₁ s := by
      dsimp only [F₁c, F₁, dirHDTransferClosedC]; rw [dif_pos hs.le,
        (dirHDTransferSemigroupC m hm lam hlam hMB).closedOp_eq_holOp hs]; rfl
    have hG_diff : DifferentiableOn ℂ G SymmetryPhysics.Spacetime.Wightman.upperHalfPlaneSet := by
      intro ζ hζ
      have hζim : 0 < ζ.im := hζ
      have hre : 0 < (-I * ζ).re := by simpa using hζim
      have h1 : DifferentiableAt ℂ (fun s => F₁ s - F₂ s) (-I * ζ) :=
        (hF1_diff.sub hF2_diff).differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre)
      have hcomp : DifferentiableAt ℂ (fun z => F₁ (-I * z) - F₂ (-I * z)) ζ :=
        h1.comp ζ ((differentiableAt_const _).mul differentiableAt_id)
      have hopen : IsOpen SymmetryPhysics.Spacetime.Wightman.upperHalfPlaneSet :=
        isOpen_lt continuous_const Complex.continuous_im
      refine (hcomp.congr_of_eventuallyEq (Filter.eventually_of_mem (hopen.mem_nhds hζ) fun z hz => ?_)).differentiableWithinAt
      have hzim : 0 < z.im := hz
      dsimp only [G]; rw [hF1c_eq (by simpa using hzim)]
    have hG_cont : ContinuousOn G {ζ : ℂ | 0 ≤ ζ.im} := by
      have h1 : ContinuousOn F₁c {s : ℂ | 0 ≤ s.re} :=
        dirHDTransferClosedC_inner_continuousOn hMB u (dirHDSpaceUnitaryC m hm lam hlam hMB a u)
      have h2 : ContinuousOn F₂ {s : ℂ | 0 ≤ s.re} := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact continuous_of_dominated (bound := fun _ => (1 : ℝ)) (fun s => (hF2_int s.1 s.2).aestronglyMeasurable)
          (fun s => hae.mono fun z hz => by
            rw [Complex.norm_exp, show (-s.1 * (z.re : ℂ) + I * (a : ℂ) * (z.im : ℂ)).re = -s.1.re * z.re by
              simp [Complex.add_re, Complex.mul_re]]
            have hs2 : 0 ≤ s.1.re := s.2
            exact Real.exp_le_one_iff.mpr (by nlinarith [hs2, hz]))
          (integrable_const 1) (ae_of_all _ fun z => by fun_prop)
      exact (h1.sub h2).comp (continuous_const.mul continuous_id).continuousOn fun ζ hζ => by simpa using hζ
    have hG_real (t : ℝ) : G (t : ℂ) = 0 := by
      dsimp only [G, F₁c, F₂]
      rw [dif_pos (by simp), dirHDTransferClosedC]
      have hclosed : (dirHDTransferSemigroupC m hm lam hlam hMB).closedOp (-I * (t : ℂ)) (by simp) =
          (dirHDTransferSemigroupC m hm lam hlam hMB).unitaryCLM (-t) := by
        have heq : -I * (t : ℂ) = I * ((-t : ℝ) : ℂ) := by push_cast; ring
        have h1 := (dirHDTransferSemigroupC m hm lam hlam hMB).closedOp_mul_I (-t)
        simpa only [heq] using h1
      rw [hclosed]
      have hU : (dirHDTransferSemigroupC m hm lam hlam hMB).unitaryCLM (-t)
          (dirHDSpaceUnitaryC m hm lam hlam hMB a u) = dirHDSpacetimeU hMB ((t : ℂ) + I * (a : ℂ)) u := by
        simp only [dirHDSpacetimeU, dirHDSpacetimeUnitaryC, LinearIsometryEquiv.trans_apply,
          Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
          Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im, Complex.mul_im, one_mul, zero_add]
        rfl
      rw [hU, dirHDDiagMeasure_fourier, sub_eq_zero]
      refine integral_congr_ae (ae_of_all _ fun z => ?_); dsimp only; congr 1
      have hre : ((starRingEnd ℂ) ((t : ℂ) + I * (a : ℂ)) * z).re = t * z.re + a * z.im := by
        simp [Complex.conj_I, Complex.mul_re, Complex.add_re, Complex.mul_im]
      rw [hre]; push_cast; ring
    have h0 := SymmetryPhysics.Spacetime.Wightman.eqOn_zero_upperHalfPlane_of_real_interval_zero
      (g := G) (a := -1) (b := 1) (by norm_num) hG_diff
      (hG_cont.mono fun ζ hζ => by rcases hζ with h | h; exact (show 0 < ζ.im from h).le; exact h.1.ge)
      (fun t _ => hG_real t) (I * w) (by simpa [SymmetryPhysics.Spacetime.Wightman.upperHalfPlaneSet] using hw)
    have hrot : -I * (I * w) = w := by rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    dsimp only [G] at h0; rw [hrot, hF1c_eq hw] at h0
    exact sub_eq_zero.mp h0
  rcases eq_or_lt_of_le hσ with rfl | hpos
  · have h0 := dirHDDiagMeasure_fourier hMB u (I * (a : ℂ))
    have hsp : dirHDSpacetimeU hMB (I * (a : ℂ)) u =
        (dirHDTransferSemigroupC m hm lam hlam hMB).op 0 le_rfl (dirHDSpaceUnitaryC m hm lam hlam hMB a u) := by
      simp only [dirHDSpacetimeU, dirHDSpacetimeUnitaryC, LinearIsometryEquiv.trans_apply,
        Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero,
        sub_self, neg_zero, Complex.mul_im, Complex.ofReal_re, one_mul, zero_add]
      rw [(dirHDTransferSemigroupC m hm lam hlam hMB).op_zero]
      exact (dirHDTransferSemigroupC m hm lam hlam hMB).unitaryOp_zero _
    rw [← hsp, h0]
    refine integral_congr_ae (ae_of_all _ fun z => ?_); dsimp only; congr 1
    simp only [Complex.ofReal_zero, neg_zero, zero_mul, zero_add, map_mul, Complex.conj_I,
      Complex.conj_ofReal, neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, one_mul, zero_sub, Complex.mul_im]
    push_cast; ring
  · have h1 := hF1_eq_F2 (w := (σ : ℂ)) (by simpa using hpos)
    dsimp only [F₁, F₂, dirHDTransferHolC] at h1
    rw [(dirHDTransferSemigroupC m hm lam hlam hMB).holOp_ofReal hpos] at h1
    exact h1

end NonnegEnergy

end

end SymmetryPhysics.QFT2D.Phi42D
