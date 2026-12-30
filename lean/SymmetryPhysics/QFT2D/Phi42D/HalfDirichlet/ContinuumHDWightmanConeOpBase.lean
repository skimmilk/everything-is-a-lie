/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDWightmanCone

/-!
# Construction and Matrix-Element Holomorphy of the 2D Forward-Tube Contraction Semigroup

Constructs the closed forward-tube operator family `dirHDConeClosedC hMB w hw` on `DirHDOSHilbertC`
for `w ∈ closedEuclidTube2D = {(w₀, w₁) ∈ ℂ² | |Im w₁| ≤ Re w₀}` from the unconditional
relativistic spectral support `|p| ≤ E` (`dirHDSpectralMeasure_ae_forward_cone`):

1. `coneExpKernel`, `dirHDConeForm`, `dirHDConeClosedC`: Riesz representation of the polarized
   spectral integral `∫ exp(-w₀ E + i w₁ p) ∂μ_u`.
2. `dirHDConeClosedC_inner_self`, `dirHDConeClosedC_adjoint`, `dirHDConeClosedC_real_eq`,
   `dirHDConeClosedC_minkowski_eq`: exact diagonal spectral formula, adjoint law, Euclidean match
   `T_σ U_a^ℂ`, and Minkowski match `e^{-i t H} U_a^ℂ`.
3. `dirHDConeClosedC_inner_continuousOn` & `dirHDConeClosedC_inner_differentiableOn`:
   continuity on `closedEuclidTube2D` and Fréchet holomorphy on `euclidTube2D`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

/-- Closed 2D Euclidean forward tube `{(w₀, w₁) ∈ ℂ² | |Im w₁| ≤ Re w₀}`. -/
def closedEuclidTube2D : Set (ℂ × ℂ) := {w : ℂ × ℂ | |w.2.im| ≤ w.1.re}

lemma euclidTube2D_subset_closed : euclidTube2D ⊆ closedEuclidTube2D :=
  fun w hw => show |w.2.im| ≤ w.1.re from le_of_lt hw

lemma closedEuclidTube2D_add {w₁ w₂ : ℂ × ℂ} (h₁ : w₁ ∈ closedEuclidTube2D)
    (h₂ : w₂ ∈ closedEuclidTube2D) : w₁ + w₂ ∈ closedEuclidTube2D := by
  change |(w₁.2 + w₂.2).im| ≤ (w₁.1 + w₂.1).re
  rw [Complex.add_im, Complex.add_re]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

lemma closedEuclidTube2D_adj {w : ℂ × ℂ} (hw : w ∈ closedEuclidTube2D) :
    (starRingEnd ℂ w.1, -(starRingEnd ℂ w.2)) ∈ closedEuclidTube2D := by
  simpa [closedEuclidTube2D] using hw

/-- Exponential spectral kernel `e^{-w₀ E + i w₁ p}` on the energy–momentum plane `ℂ ≃ ℝ²`. -/
def coneExpKernel (w : ℂ × ℂ) (z : ℂ) : ℂ :=
  Complex.exp (-w.1 * (z.re : ℂ) + I * w.2 * (z.im : ℂ))

lemma coneExpKernel_re (w : ℂ × ℂ) (z : ℂ) :
    (-w.1 * (z.re : ℂ) + I * w.2 * (z.im : ℂ)).re = -w.1.re * z.re - w.2.im * z.im := by
  simp [Complex.add_re, Complex.mul_re]; ring

lemma coneExpKernel_norm_le_one {w : ℂ × ℂ} (hw : w ∈ closedEuclidTube2D) {z : ℂ}
    (hz : |z.im| ≤ z.re) : ‖coneExpKernel w z‖ ≤ 1 := by
  rw [coneExpKernel, Complex.norm_exp, coneExpKernel_re, Real.exp_le_one_iff]
  have hz_nn : 0 ≤ z.re := (abs_nonneg _).trans hz
  have h1 : -(w.2.im * z.im) ≤ |w.2.im| * |z.im| := by rw [← abs_mul]; exact neg_le_abs _
  have h2 : |w.2.im| * |z.im| ≤ w.1.re * z.re :=
    mul_le_mul hw hz (abs_nonneg _) ((abs_nonneg _).trans hw)
  linarith

lemma coneExpKernel_conj (w : ℂ × ℂ) (z : ℂ) :
    starRingEnd ℂ (coneExpKernel w z) = coneExpKernel (starRingEnd ℂ w.1, -(starRingEnd ℂ w.2)) z := by
  unfold coneExpKernel; rw [← Complex.exp_conj]; congr 1
  simp [Complex.conj_I, Complex.conj_ofReal]

lemma coneExpKernel_add (w₁ w₂ : ℂ × ℂ) (z : ℂ) :
    coneExpKernel (w₁ + w₂) z = coneExpKernel w₁ z * coneExpKernel w₂ z := by
  unfold coneExpKernel; rw [← Complex.exp_add]; congr 1; simp; ring

section ConeOpBase

variable {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
variable (hMB : DirichletHDMonotoneAndBounded m hm lam hlam)

lemma coneExpKernel_integrable {w : ℂ × ℂ} (hw : w ∈ closedEuclidTube2D)
    (u : DirHDOSHilbertC m hm lam hlam hMB) :
    Integrable (coneExpKernel w) (dirHDDiagMeasure hMB u) := by
  have : IsFiniteMeasure (dirHDDiagMeasure hMB u) := inferInstance
  refine (integrable_const (1 : ℝ)).mono' (by unfold coneExpKernel; fun_prop)
    ((dirHDSpectralMeasure_ae_forward_cone hMB u).mono fun z hz => coneExpKernel_norm_le_one hw hz)

private lemma dirHDDiagMeasure_diff_add' (u v₁ v₂ : DirHDOSHilbertC m hm lam hlam hMB) :
    dirHDDiagMeasure hMB (u + (v₁ + v₂)) + dirHDDiagMeasure hMB (u - v₁) + dirHDDiagMeasure hMB (u - v₂) =
      dirHDDiagMeasure hMB (u - (v₁ + v₂)) + dirHDDiagMeasure hMB (u + v₁) + dirHDDiagMeasure hMB (u + v₂) := by
  refine Spacetime.Wigner.measure_eq_of_complexFourier_eq fun w => ?_
  have hi (x : DirHDOSHilbertC m hm lam hlam hMB) :=
    Spacetime.Wigner.integrable_cexp_complex w (dirHDDiagMeasure hMB x)
  rw [integral_add_measure ((hi _).add_measure (hi _)) (hi _), integral_add_measure (hi _) (hi _),
    integral_add_measure ((hi _).add_measure (hi _)) (hi _), integral_add_measure (hi _) (hi _)]
  simp_rw [← dirHDDiagMeasure_fourier hMB _ w]
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]; ring

private lemma dirHDDiagMeasure_diff_real_smul' (u v : DirHDOSHilbertC m hm lam hlam hMB) {r : ℝ} (hr : 0 ≤ r) :
    dirHDDiagMeasure hMB (u + (r : ℂ) • v) + ENNReal.ofReal r • dirHDDiagMeasure hMB (u - v) =
      dirHDDiagMeasure hMB (u - (r : ℂ) • v) + ENNReal.ofReal r • dirHDDiagMeasure hMB (u + v) := by
  have : IsFiniteMeasure (ENNReal.ofReal r • dirHDDiagMeasure hMB (u - v)) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have : IsFiniteMeasure (ENNReal.ofReal r • dirHDDiagMeasure hMB (u + v)) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  refine Spacetime.Wigner.measure_eq_of_complexFourier_eq fun w => ?_
  have hi (x : DirHDOSHilbertC m hm lam hlam hMB) :=
    Spacetime.Wigner.integrable_cexp_complex w (dirHDDiagMeasure hMB x)
  rw [integral_add_measure (hi _) ((hi _).smul_measure ENNReal.ofReal_ne_top),
    integral_add_measure (hi _) ((hi _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hr, Complex.real_smul, Complex.real_smul]
  simp_rw [← dirHDDiagMeasure_fourier hMB _ w]
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]; ring

/-- Polarized sesquilinear form `B_w(u, v)` corresponding to `e^{-w₀ H + i w₁ P}`. -/
def dirHDConeForm (w : ℂ × ℂ) (u v : DirHDOSHilbertC m hm lam hlam hMB) : ℂ :=
  (4 : ℂ)⁻¹ * ((∫ z, coneExpKernel w z ∂(dirHDDiagMeasure hMB (u + v))) -
    (∫ z, coneExpKernel w z ∂(dirHDDiagMeasure hMB (u - v))) -
    I * ((∫ z, coneExpKernel w z ∂(dirHDDiagMeasure hMB (u + I • v))) -
      (∫ z, coneExpKernel w z ∂(dirHDDiagMeasure hMB (u - I • v)))))

private lemma cone_integral_smul (w : ℂ × ℂ) (c : ℂ) (u : DirHDOSHilbertC m hm lam hlam hMB) :
    (∫ z, coneExpKernel w z ∂(dirHDDiagMeasure hMB (c • u))) =
      ((‖c‖ ^ 2 : ℝ) : ℂ) * ∫ z, coneExpKernel w z ∂(dirHDDiagMeasure hMB u) := by
  rw [dirHDDiagMeasure_smul, integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul]

lemma dirHDConeForm_self (w : ℂ × ℂ) (u : DirHDOSHilbertC m hm lam hlam hMB) :
    dirHDConeForm hMB w u u = ∫ z, coneExpKernel w z ∂(dirHDDiagMeasure hMB u) := by
  dsimp only [dirHDConeForm]
  have h1 : u + u = (2 : ℂ) • u := by rw [two_smul]
  have h2 : u - u = (0 : ℂ) • u := by simp
  have h3 : u + I • u = (1 + I) • u := by rw [add_smul, one_smul]
  have h4 : u - I • u = (1 - I) • u := by rw [sub_smul, one_smul]
  rw [h1, h2, h3, h4, cone_integral_smul, cone_integral_smul, cone_integral_smul, cone_integral_smul]
  have hn1 : ‖(1 : ℂ) + I‖ ^ 2 = 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
  have hn2 : ‖(1 : ℂ) - I‖ ^ 2 = 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
  rw [hn1, hn2]; norm_num; ring

lemma dirHDConeForm_adj {w : ℂ × ℂ} (hw : w ∈ closedEuclidTube2D)
    (u v : DirHDOSHilbertC m hm lam hlam hMB) :
    dirHDConeForm hMB (starRingEnd ℂ w.1, -(starRingEnd ℂ w.2)) v u =
      starRingEnd ℂ (dirHDConeForm hMB w u v) := by
  have hconj (x : DirHDOSHilbertC m hm lam hlam hMB) :
      (∫ z, coneExpKernel (starRingEnd ℂ w.1, -(starRingEnd ℂ w.2)) z ∂(dirHDDiagMeasure hMB x)) =
      starRingEnd ℂ (∫ z, coneExpKernel w z ∂(dirHDDiagMeasure hMB x)) := by
    simp_rw [← coneExpKernel_conj w]
    exact Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (coneExpKernel_integrable hMB hw x)
  dsimp only [dirHDConeForm]
  have h1 : v + u = u + v := add_comm _ _
  have h2 : v - u = (-1 : ℂ) • (u - v) := by simp [sub_eq_add_neg, add_comm]
  have h3 : v + I • u = I • (u - I • v) := by
    rw [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm]
  have h4 : v - I • u = (-I) • (u + I • v) := by
    rw [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul, sub_eq_add_neg, add_comm]
  rw [h1, h2, h3, h4, cone_integral_smul, cone_integral_smul, cone_integral_smul,
    hconj, hconj, hconj, hconj]
  simp [Complex.conj_I, map_ofNat]; ring

private lemma dirHDConeForm_add_right {w : ℂ × ℂ} (hw : w ∈ closedEuclidTube2D)
    (u v₁ v₂ : DirHDOSHilbertC m hm lam hlam hMB) :
    dirHDConeForm hMB w u (v₁ + v₂) = dirHDConeForm hMB w u v₁ + dirHDConeForm hMB w u v₂ := by
  have hdiff (x₁ x₂ : DirHDOSHilbertC m hm lam hlam hMB) :
      (∫ z, coneExpKernel w z ∂(dirHDDiagMeasure hMB (u + (x₁ + x₂)))) -
        (∫ z, coneExpKernel w z ∂(dirHDDiagMeasure hMB (u - (x₁ + x₂)))) =
      ((∫ z, coneExpKernel w z ∂(dirHDDiagMeasure hMB (u + x₁))) -
        (∫ z, coneExpKernel w z ∂(dirHDDiagMeasure hMB (u - x₁)))) +
      ((∫ z, coneExpKernel w z ∂(dirHDDiagMeasure hMB (u + x₂))) -
        (∫ z, coneExpKernel w z ∂(dirHDDiagMeasure hMB (u - x₂)))) := by
    have hi (x : DirHDOSHilbertC m hm lam hlam hMB) := coneExpKernel_integrable hMB hw x
    have hm := congr_arg (fun ν : Measure ℂ => ∫ z, coneExpKernel w z ∂ν)
      (dirHDDiagMeasure_diff_add' hMB u x₁ x₂)
    rw [integral_add_measure ((hi _).add_measure (hi _)) (hi _), integral_add_measure (hi _) (hi _),
      integral_add_measure ((hi _).add_measure (hi _)) (hi _), integral_add_measure (hi _) (hi _)] at hm
    linear_combination hm
  dsimp only [dirHDConeForm]
  rw [hdiff v₁ v₂, smul_add, hdiff (I • v₁) (I • v₂)]; ring

private lemma dirHDConeForm_smul_right {w : ℂ × ℂ} (hw : w ∈ closedEuclidTube2D)
    (u v : DirHDOSHilbertC m hm lam hlam hMB) (c : ℂ) :
    dirHDConeForm hMB w u (c • v) = c * dirHDConeForm hMB w u v := by
  have hneg (x : DirHDOSHilbertC m hm lam hlam hMB) :
      dirHDConeForm hMB w u (-x) = -dirHDConeForm hMB w u x := by
    dsimp only [dirHDConeForm]; rw [smul_neg, sub_neg_eq_add, sub_neg_eq_add, ← sub_eq_add_neg, ← sub_eq_add_neg]; ring
  have hI (x : DirHDOSHilbertC m hm lam hlam hMB) :
      dirHDConeForm hMB w u (I • x) = I * dirHDConeForm hMB w u x := by
    dsimp only [dirHDConeForm]; rw [smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, ← sub_eq_add_neg]
    ring_nf; rw [Complex.I_sq]; ring
  have hreal (x : DirHDOSHilbertC m hm lam hlam hMB) (r : ℝ) :
      dirHDConeForm hMB w u ((r : ℂ) • x) = (r : ℂ) * dirHDConeForm hMB w u x := by
    have hnn {t : ℝ} (ht : 0 ≤ t) : dirHDConeForm hMB w u ((t : ℂ) • x) = (t : ℂ) * dirHDConeForm hMB w u x := by
      have hd (y : DirHDOSHilbertC m hm lam hlam hMB) :
          (∫ z, coneExpKernel w z ∂(dirHDDiagMeasure hMB (u + (t : ℂ) • y))) -
            (∫ z, coneExpKernel w z ∂(dirHDDiagMeasure hMB (u - (t : ℂ) • y))) =
          (t : ℂ) * ((∫ z, coneExpKernel w z ∂(dirHDDiagMeasure hMB (u + y))) -
            (∫ z, coneExpKernel w z ∂(dirHDDiagMeasure hMB (u - y)))) := by
        have hi (a : DirHDOSHilbertC m hm lam hlam hMB) := coneExpKernel_integrable hMB hw a
        have hm := congr_arg (fun ν : Measure ℂ => ∫ z, coneExpKernel w z ∂ν)
          (dirHDDiagMeasure_diff_real_smul' hMB u y ht)
        rw [integral_add_measure (hi _) ((hi _).smul_measure ENNReal.ofReal_ne_top),
          integral_add_measure (hi _) ((hi _).smul_measure ENNReal.ofReal_ne_top),
          integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ht,
          Complex.real_smul, Complex.real_smul] at hm
        linear_combination hm
      dsimp only [dirHDConeForm]; rw [hd x, smul_comm, hd (I • x)]; ring
    rcases le_total 0 r with hr | hr
    · exact hnn hr
    · have h := hnn (neg_nonneg.mpr hr); rw [Complex.ofReal_neg, neg_smul, hneg] at h
      simpa [neg_mul] using congr_arg Neg.neg h
  have hc : c = (c.re : ℂ) + (c.im : ℂ) * I := (Complex.re_add_im c).symm
  conv_lhs => rw [hc, add_smul, mul_smul]
  rw [dirHDConeForm_add_right hMB hw, hreal, hreal, hI]
  conv_rhs => rw [hc]
  ring

private lemma dirHDConeForm_norm_le_four {w : ℂ × ℂ} (hw : w ∈ closedEuclidTube2D)
    (u v : DirHDOSHilbertC m hm lam hlam hMB) : ‖dirHDConeForm hMB w u v‖ ≤ 4 * ‖u‖ * ‖v‖ := by
  have hint_bd (x : DirHDOSHilbertC m hm lam hlam hMB) :
      ‖∫ z, coneExpKernel w z ∂(dirHDDiagMeasure hMB x)‖ ≤ ‖x‖ ^ 2 := by
    have : IsFiniteMeasure (dirHDDiagMeasure hMB x) := inferInstance
    calc _ ≤ ∫ z, ‖coneExpKernel w z‖ ∂(dirHDDiagMeasure hMB x) := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℂ, (1 : ℝ) ∂(dirHDDiagMeasure hMB x) := integral_mono_ae
            (coneExpKernel_integrable hMB hw x).norm (integrable_const 1)
            ((dirHDSpectralMeasure_ae_forward_cone hMB x).mono fun z hz => coneExpKernel_norm_le_one hw hz)
      _ = ‖x‖ ^ 2 := by simp [dirHDDiagMeasure_univ_real]
  have hsum (x y : DirHDOSHilbertC m hm lam hlam hMB) :
      ‖dirHDConeForm hMB w x y‖ ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    dsimp only [dirHDConeForm]
    rw [norm_mul, norm_inv, show ‖(4 : ℂ)‖ = 4 by norm_num]
    have h1 := norm_sub_le (∫ z, coneExpKernel w z ∂(dirHDDiagMeasure hMB (x + y)))
      (∫ z, coneExpKernel w z ∂(dirHDDiagMeasure hMB (x - y)))
    have h2 := norm_sub_le (∫ z, coneExpKernel w z ∂(dirHDDiagMeasure hMB (x + I • y)))
      (∫ z, coneExpKernel w z ∂(dirHDDiagMeasure hMB (x - I • y)))
    have hp1 : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
      have := parallelogram_law_with_norm (𝕜 := ℂ) x y; nlinarith
    have hp2 : ‖x + I • y‖ ^ 2 + ‖x - I • y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
      have := parallelogram_law_with_norm (𝕜 := ℂ) x (I • y)
      rw [norm_smul, Complex.norm_I, one_mul] at this; nlinarith
    have htri := norm_sub_le
      ((∫ z, coneExpKernel w z ∂(dirHDDiagMeasure hMB (x + y))) -
        (∫ z, coneExpKernel w z ∂(dirHDDiagMeasure hMB (x - y))))
      (I * ((∫ z, coneExpKernel w z ∂(dirHDDiagMeasure hMB (x + I • y))) -
        (∫ z, coneExpKernel w z ∂(dirHDDiagMeasure hMB (x - I • y)))))
    rw [norm_mul, Complex.norm_I, one_mul] at htri
    have hb1 := hint_bd (x + y); have hb2 := hint_bd (x - y)
    have hb3 := hint_bd (x + I • y); have hb4 := hint_bd (x - I • y)
    nlinarith
  by_cases hu : u = 0
  · subst hu
    have h0 : dirHDConeForm hMB w 0 v = 0 := by
      have h1 := dirHDConeForm_adj hMB hw 0 v
      rw [show (0 : DirHDOSHilbertC m hm lam hlam hMB) = (0 : ℂ) • v by simp,
        dirHDConeForm_smul_right hMB (closedEuclidTube2D_adj hw), zero_mul] at h1
      simpa using congr_arg (starRingEnd ℂ) h1.symm
    simp [h0]
  · by_cases hv : v = 0
    · subst hv
      have h0 : dirHDConeForm hMB w u 0 = 0 := by
        simpa using dirHDConeForm_smul_right hMB hw u 0 0
      simp [h0]
    · have hup : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set u' : DirHDOSHilbertC m hm lam hlam hMB := ((‖u‖⁻¹ : ℝ) : ℂ) • u
      set v' : DirHDOSHilbertC m hm lam hlam hMB := ((‖v‖⁻¹ : ℝ) : ℂ) • v
      have hu' : ‖u'‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hup.le), inv_mul_cancel₀ hup.ne']
      have hv' : ‖v'‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hvp.le), inv_mul_cancel₀ hvp.ne']
      have hsc : dirHDConeForm hMB w u' v' = ((‖u‖⁻¹ * ‖v‖⁻¹ : ℝ) : ℂ) * dirHDConeForm hMB w u v := by
        have hleft : dirHDConeForm hMB w u' v = ((‖u‖⁻¹ : ℝ) : ℂ) * dirHDConeForm hMB w u v := by
          have ha := dirHDConeForm_adj hMB hw u' v
          rw [dirHDConeForm_smul_right hMB (closedEuclidTube2D_adj hw),
            dirHDConeForm_adj hMB hw u v] at ha
          have hst := congr_arg (starRingEnd ℂ) ha
          simpa [Complex.conj_ofReal] using hst.symm
        rw [dirHDConeForm_smul_right hMB hw u' v, hleft]; push_cast; ring
      have hbd := hsum u' v'
      rw [hu', hv', hsc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hbd
      have hmul := mul_le_mul_of_nonneg_left hbd (mul_nonneg hup.le hvp.le)
      have hcancel : ‖u‖ * ‖v‖ * (‖u‖⁻¹ * ‖v‖⁻¹ * ‖dirHDConeForm hMB w u v‖) = ‖dirHDConeForm hMB w u v‖ := by
        field_simp [hup.ne', hvp.ne']
      linarith

/-- **Unconditional 2D Forward-Tube Contraction Operator `e^{-w₀ H + i w₁ P}`** on `DirHDOSHilbertC`
for every `w = (w₀, w₁) ∈ closedEuclidTube2D` (`|Im w₁| ≤ Re w₀`). -/
def dirHDConeClosedC (w : ℂ × ℂ) (hw : w ∈ closedEuclidTube2D) :
    DirHDOSHilbertC m hm lam hlam hMB →L[ℂ] DirHDOSHilbertC m hm lam hlam hMB :=
  LinearMap.mkContinuous
    { toFun := fun v => (InnerProductSpace.toDual ℂ (DirHDOSHilbertC m hm lam hlam hMB)).symm
        (LinearMap.mkContinuous
          { toFun := fun u => dirHDConeForm hMB (starRingEnd ℂ w.1, -(starRingEnd ℂ w.2)) v u
            map_add' := fun u₁ u₂ => dirHDConeForm_add_right hMB (closedEuclidTube2D_adj hw) v u₁ u₂
            map_smul' := fun c u => dirHDConeForm_smul_right hMB (closedEuclidTube2D_adj hw) v u c }
          (4 * ‖v‖) (fun u => by
            simpa [mul_assoc, mul_comm] using dirHDConeForm_norm_le_four hMB (closedEuclidTube2D_adj hw) v u))
      map_add' := fun v₁ v₂ => by
        apply (InnerProductSpace.toDual ℂ _).injective; ext u
        simp only [LinearIsometryEquiv.apply_symm_apply, map_add, FunLike.coe_add,
          Pi.add_apply, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
        have h2 (x : DirHDOSHilbertC m hm lam hlam hMB) :
            dirHDConeForm hMB (starRingEnd ℂ w.1, -(starRingEnd ℂ w.2)) x u =
              starRingEnd ℂ (dirHDConeForm hMB w u x) := by
          simpa using dirHDConeForm_adj hMB hw u x
        rw [h2 (v₁ + v₂), dirHDConeForm_add_right hMB hw, map_add, h2 v₁, h2 v₂]
      map_smul' := fun c v => by
        apply (InnerProductSpace.toDual ℂ _).injective; ext u
        rw [RingHom.id_apply, map_smulₛₗ]
        simp only [LinearIsometryEquiv.apply_symm_apply, LinearMap.mkContinuous_apply,
          LinearMap.coe_mk, AddHom.coe_mk]
        change dirHDConeForm hMB (starRingEnd ℂ w.1, -(starRingEnd ℂ w.2)) (c • v) u =
          starRingEnd ℂ c * dirHDConeForm hMB (starRingEnd ℂ w.1, -(starRingEnd ℂ w.2)) v u
        have h2 (x : DirHDOSHilbertC m hm lam hlam hMB) :
            dirHDConeForm hMB (starRingEnd ℂ w.1, -(starRingEnd ℂ w.2)) x u =
              starRingEnd ℂ (dirHDConeForm hMB w u x) := by
          simpa using dirHDConeForm_adj hMB hw u x
        rw [h2 (c • v), dirHDConeForm_smul_right hMB hw, map_mul, h2 v] }
    4 (fun v => by
      change ‖(InnerProductSpace.toDual ℂ (DirHDOSHilbertC m hm lam hlam hMB)).symm _‖ ≤ 4 * ‖v‖
      rw [LinearIsometryEquiv.norm_map]
      exact LinearMap.mkContinuous_norm_le _ (by positivity) _)

lemma dirHDConeClosedC_inner {w : ℂ × ℂ} (hw : w ∈ closedEuclidTube2D)
    (u v : DirHDOSHilbertC m hm lam hlam hMB) :
    ⟪u, dirHDConeClosedC hMB w hw v⟫_ℂ = dirHDConeForm hMB w u v := by
  have h1 : ⟪dirHDConeClosedC hMB w hw v, u⟫_ℂ =
      dirHDConeForm hMB (starRingEnd ℂ w.1, -(starRingEnd ℂ w.2)) v u := by
    change (InnerProductSpace.toDual ℂ (DirHDOSHilbertC m hm lam hlam hMB))
      (dirHDConeClosedC hMB w hw v) u = _
    simp [dirHDConeClosedC]
  rw [← inner_conj_symm, h1, dirHDConeForm_adj hMB hw u v, starRingEnd_self_apply]

theorem dirHDConeClosedC_inner_self {w : ℂ × ℂ} (hw : w ∈ closedEuclidTube2D)
    (u : DirHDOSHilbertC m hm lam hlam hMB) :
    ⟪u, dirHDConeClosedC hMB w hw u⟫_ℂ = ∫ z, coneExpKernel w z ∂(dirHDDiagMeasure hMB u) := by
  rw [dirHDConeClosedC_inner, dirHDConeForm_self]

theorem dirHDConeClosedC_adjoint {w : ℂ × ℂ} (hw : w ∈ closedEuclidTube2D)
    (u v : DirHDOSHilbertC m hm lam hlam hMB) :
    ⟪dirHDConeClosedC hMB w hw u, v⟫_ℂ =
      ⟪u, dirHDConeClosedC hMB (starRingEnd ℂ w.1, -(starRingEnd ℂ w.2)) (closedEuclidTube2D_adj hw) v⟫_ℂ := by
  rw [← inner_conj_symm, dirHDConeClosedC_inner, dirHDConeClosedC_inner, dirHDConeForm_adj hMB hw]

/-- Two bounded linear operators on a complex Hilbert space with equal quadratic forms are equal. -/
lemma clm_eq_of_inner_self_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B : H →L[ℂ] H} (h : ∀ u, ⟪u, A u⟫_ℂ = ⟪u, B u⟫_ℂ) : A = B := by
  have hdiff : ∀ u, ⟪u, (A - B) u⟫_ℂ = 0 := fun u => by
    change ⟪u, A u - B u⟫_ℂ = 0; rw [inner_sub_right, h u, sub_self]
  have hpol : ∀ u v, ⟪u, (A - B) v⟫_ℂ = 0 := fun u v => by
    have h1 := hdiff (u + v); have h2 := hdiff (u - v)
    have h3 := hdiff (u + I • v); have h4 := hdiff (u - I • v)
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I] at h1 h2 h3 h4
    have hcomb : (4 : ℂ) * ⟪u, (A - B) v⟫_ℂ = 0 := by
      have hlin : (4 : ℂ) * ⟪u, (A - B) v⟫_ℂ =
          (⟪u, (A - B) u⟫_ℂ + ⟪v, (A - B) u⟫_ℂ + (⟪u, (A - B) v⟫_ℂ + ⟪v, (A - B) v⟫_ℂ)) -
          (⟪u, (A - B) u⟫_ℂ - ⟪v, (A - B) u⟫_ℂ - (⟪u, (A - B) v⟫_ℂ - ⟪v, (A - B) v⟫_ℂ)) -
          I * ((⟪u, (A - B) u⟫_ℂ + -I * ⟪v, (A - B) u⟫_ℂ + I * (⟪u, (A - B) v⟫_ℂ + -I * ⟪v, (A - B) v⟫_ℂ)) -
            (⟪u, (A - B) u⟫_ℂ - -I * ⟪v, (A - B) u⟫_ℂ - I * (⟪u, (A - B) v⟫_ℂ - -I * ⟪v, (A - B) v⟫_ℂ))) := by
        ring_nf; rw [Complex.I_sq]; ring
      rw [hlin, h1, h2, h3, h4]; ring
    exact (mul_eq_zero.mp hcomb).resolve_left (by norm_num)
  ext v
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hpol ((A - B) v) v))

/-- On Euclidean points `(σ, a)` (`σ ≥ 0`), `dirHDConeClosedC` equals `T_σ U_a^ℂ`. -/
theorem dirHDConeClosedC_real_eq {σ : ℝ} (hσ : 0 ≤ σ) (a : ℝ) :
    dirHDConeClosedC hMB ((σ : ℂ), (a : ℂ)) (by simpa [closedEuclidTube2D] using hσ) =
      ((dirHDTransferSemigroupC m hm lam hlam hMB).op σ hσ).comp
        (dirHDSpaceUnitaryC m hm lam hlam hMB a).toLinearIsometry.toContinuousLinearMap := by
  apply clm_eq_of_inner_self_eq fun u => ?_
  rw [dirHDConeClosedC_inner_self]
  exact (dirHD_inner_transfer_space_eq_integral hMB u hσ a).symm

/-- On Minkowski points `(i t, a)`, `dirHDConeClosedC` equals `e^{-i t H} U_a^ℂ = dirHDSpacetimeUnitaryC t a`. -/
theorem dirHDConeClosedC_minkowski_eq (t a : ℝ) :
    dirHDConeClosedC hMB (I * (t : ℂ), (a : ℂ)) (by change |(a : ℂ).im| ≤ (I * (t : ℂ)).re; simp) =
      (dirHDSpacetimeUnitaryC m hm lam hlam hMB t a).toLinearIsometry.toContinuousLinearMap := by
  apply clm_eq_of_inner_self_eq fun u => ?_
  rw [dirHDConeClosedC_inner_self]
  have h1 := dirHDDiagMeasure_fourier hMB u ((-t : ℝ) + I * (a : ℂ))
  have hU : dirHDSpacetimeU hMB ((-t : ℝ) + I * (a : ℂ)) u =
      dirHDSpacetimeUnitaryC m hm lam hlam hMB t a u := by simp [dirHDSpacetimeU]
  rw [hU] at h1
  change ∫ z, coneExpKernel (I * (t : ℂ), (a : ℂ)) z ∂(dirHDDiagMeasure hMB u) =
    ⟪u, dirHDSpacetimeUnitaryC m hm lam hlam hMB t a u⟫_ℂ
  rw [h1]
  refine integral_congr_ae (ae_of_all _ fun z => ?_); unfold coneExpKernel; congr 1
  have hre : ((starRingEnd ℂ) ((-t : ℝ) + I * (a : ℂ)) * z).re = -t * z.re + a * z.im := by
    simp [Complex.conj_I, Complex.mul_re, Complex.add_re, Complex.mul_im]
  rw [hre]; push_cast; ring

/-- Continuity of `w ↦ dirHDConeForm hMB w u v` on `closedEuclidTube2D`. -/
theorem dirHDConeForm_continuousOn (u v : DirHDOSHilbertC m hm lam hlam hMB) :
    ContinuousOn (fun w : ℂ × ℂ => dirHDConeForm hMB w u v) closedEuclidTube2D := by
  have hdiag_cont (x : DirHDOSHilbertC m hm lam hlam hMB) :
      ContinuousOn (fun w : ℂ × ℂ => ∫ z, coneExpKernel w z ∂(dirHDDiagMeasure hMB x)) closedEuclidTube2D := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : IsFiniteMeasure (dirHDDiagMeasure hMB x) := inferInstance
    exact continuous_of_dominated (bound := fun _ => (1 : ℝ))
      (fun w => (coneExpKernel_integrable hMB w.2 x).aestronglyMeasurable)
      (fun w => (dirHDSpectralMeasure_ae_forward_cone hMB x).mono fun z hz => coneExpKernel_norm_le_one w.2 hz)
      (integrable_const 1) (ae_of_all _ fun z => by unfold coneExpKernel; fun_prop)
  unfold dirHDConeForm
  exact (((hdiag_cont (u + v)).sub (hdiag_cont (u - v))).sub
    (((hdiag_cont (u + I • v)).sub (hdiag_cont (u - I • v))).const_mul I)).const_mul ((4 : ℂ)⁻¹)

/-- Fréchet holomorphy of `w ↦ dirHDConeForm hMB w u v` on `euclidTube2D`. -/
theorem dirHDConeForm_differentiableOn (u v : DirHDOSHilbertC m hm lam hlam hMB) :
    DifferentiableOn ℂ (fun w : ℂ × ℂ => dirHDConeForm hMB w u v) euclidTube2D := by
  have hdiag (x : DirHDOSHilbertC m hm lam hlam hMB) :
      DifferentiableOn ℂ (fun w : ℂ × ℂ => ∫ z, coneExpKernel w z ∂(dirHDDiagMeasure hMB x)) euclidTube2D := by
    set μ := dirHDDiagMeasure hMB x
    have : IsFiniteMeasure μ := inferInstance
    have hae := dirHDSpectralMeasure_ae_forward_cone hMB x
    intro w₀ hw₀
    have hgap : 0 < w₀.1.re - |w₀.2.im| := sub_pos.mpr hw₀
    set δ : ℝ := (w₀.1.re - |w₀.2.im|) / 4
    have hδ : 0 < δ := by positivity
    let f' (z : ℂ) (w : ℂ × ℂ) : (ℂ × ℂ) →L[ℂ] ℂ :=
      coneExpKernel w z • ((-(z.re : ℂ)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        (I * (z.im : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ)
    have hderiv (z : ℂ) (w : ℂ × ℂ) :
        HasFDerivAt (fun s : ℂ × ℂ => coneExpKernel s z) (f' z w) w := by
      have harg : HasFDerivAt (fun s : ℂ × ℂ => -s.1 * (z.re : ℂ) + I * s.2 * (z.im : ℂ))
          ((-(z.re : ℂ)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
            (I * (z.im : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ) w := by
        have h1 : HasFDerivAt (fun s : ℂ × ℂ => (-(z.re : ℂ)) * s.1)
            ((-(z.re : ℂ)) • ContinuousLinearMap.fst ℂ ℂ ℂ) w :=
          (hasFDerivAt_fst (𝕜 := ℂ) (p := w)).const_mul (-(z.re : ℂ))
        have h2 : HasFDerivAt (fun s : ℂ × ℂ => (I * (z.im : ℂ)) * s.2)
            ((I * (z.im : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ) w :=
          (hasFDerivAt_snd (𝕜 := ℂ) (p := w)).const_mul (I * (z.im : ℂ))
        have h12 := h1.add h2
        refine h12.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp only [Pi.add_apply]; ring)
      have hexp := (Complex.hasDerivAt_exp _).hasFDerivAt.comp w harg
      refine hexp.congr_fderiv ?_
      ext <;> simp [f', coneExpKernel, mul_comm]
    have hball_bd : ∀ᵐ z ∂μ, ∀ w ∈ Metric.ball w₀ δ, ‖f' z w‖ ≤ 2 / (Real.exp 1 * δ) :=
      hae.mono fun z hz w hw => by
        have hw_dist : ‖w - w₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have hre_w : w₀.1.re - δ < w.1.re := by
          have h1 : |w.1.re - w₀.1.re| ≤ ‖w.1 - w₀.1‖ := by
            simpa [Complex.sub_re] using Complex.abs_re_le_norm (w.1 - w₀.1)
          have h2 : ‖w.1 - w₀.1‖ ≤ ‖w - w₀‖ := norm_fst_le (w - w₀)
          linarith [(abs_le.mp (h1.trans h2)).1]
        have him_w : |w.2.im| < |w₀.2.im| + δ := by
          have h1 : |w.2.im - w₀.2.im| ≤ ‖w.2 - w₀.2‖ := by
            simpa [Complex.sub_im] using Complex.abs_im_le_norm (w.2 - w₀.2)
          have h2 : ‖w.2 - w₀.2‖ ≤ ‖w - w₀‖ := norm_snd_le (w - w₀)
          have h3 : |w.2.im| - |w₀.2.im| ≤ |w.2.im - w₀.2.im| := abs_sub_abs_le_abs_sub _ _
          linarith
        have hgap_w : 2 * δ ≤ w.1.re - |w.2.im| := by
          have h4δ : 4 * δ = w₀.1.re - |w₀.2.im| := by dsimp only [δ]; ring
          linarith
        have hz_nn : 0 ≤ z.re := (abs_nonneg _).trans hz
        have hexp_bd : ‖coneExpKernel w z‖ ≤ Real.exp (-(δ * z.re)) := by
          rw [coneExpKernel, Complex.norm_exp, coneExpKernel_re]
          refine Real.exp_le_exp.mpr ?_
          have h1 : -(w.2.im * z.im) ≤ |w.2.im| * |z.im| := by rw [← abs_mul]; exact neg_le_abs _
          have h2 : |w.2.im| * |z.im| ≤ |w.2.im| * z.re := mul_le_mul_of_nonneg_left hz (abs_nonneg _)
          nlinarith
        have hlin_bd : ‖(-(z.re : ℂ)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
            (I * (z.im : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ‖ ≤ 2 * z.re := by
          have hfst : ‖ContinuousLinearMap.fst ℂ ℂ ℂ‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by simpa using norm_fst_le p
          have hsnd : ‖ContinuousLinearMap.snd ℂ ℂ ℂ‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by simpa using norm_snd_le p
          refine (norm_add_le _ _).trans ?_
          have h1 : ‖(-(z.re : ℂ)) • ContinuousLinearMap.fst ℂ ℂ ℂ‖ ≤ z.re := by
            rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hz_nn]
            exact mul_le_of_le_one_right hz_nn hfst
          have h2 : ‖(I * (z.im : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ‖ ≤ z.re := by
            rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
            exact (mul_le_of_le_one_right (abs_nonneg _) hsnd).trans hz
          linarith
        have hxe : δ * z.re * Real.exp (-(δ * z.re)) ≤ Real.exp (-1) := by
          have h2 : δ * z.re ≤ Real.exp (δ * z.re - 1) := by linarith [Real.add_one_le_exp (δ * z.re - 1)]
          calc _ ≤ Real.exp (δ * z.re - 1) * Real.exp (-(δ * z.re)) :=
                mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
            _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
        have hfin : z.re * Real.exp (-(δ * z.re)) ≤ 1 / (Real.exp 1 * δ) := by
          rw [le_div_iff₀ (by positivity)]
          have hmul := mul_le_mul_of_nonneg_left hxe (Real.exp_pos 1).le
          have hexp1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
          nlinarith
        calc ‖f' z w‖ = ‖coneExpKernel w z‖ * ‖(-(z.re : ℂ)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
                (I * (z.im : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ‖ := norm_smul _ _
          _ ≤ Real.exp (-(δ * z.re)) * (2 * z.re) := mul_le_mul hexp_bd hlin_bd (norm_nonneg _) (Real.exp_pos _).le
          _ = 2 * (z.re * Real.exp (-(δ * z.re))) := by ring
          _ ≤ 2 * (1 / (Real.exp 1 * δ)) := mul_le_mul_of_nonneg_left hfin zero_le_two
          _ = 2 / (Real.exp 1 * δ) := by ring
    have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds w₀ hδ)
      (Eventually.of_forall fun w => by unfold coneExpKernel; fun_prop)
      (coneExpKernel_integrable hMB (euclidTube2D_subset_closed hw₀) x)
      (by unfold f' coneExpKernel; fun_prop)
      hball_bd (integrable_const _) (ae_of_all _ fun z w _ => hderiv z w)
    exact hd.differentiableAt.differentiableWithinAt
  unfold dirHDConeForm
  exact (((hdiag (u + v)).sub (hdiag (u - v))).sub
    (((hdiag (u + I • v)).sub (hdiag (u - I • v))).const_mul I)).const_mul ((4 : ℂ)⁻¹)

end ConeOpBase

end

end SymmetryPhysics.QFT2D.Phi42D
