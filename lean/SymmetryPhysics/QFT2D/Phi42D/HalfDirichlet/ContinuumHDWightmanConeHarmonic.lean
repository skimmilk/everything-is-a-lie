/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDWightmanConeBase
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Analytic Continuation and 2D Gaussian Contour Shift for `ISO(2)` Angular Harmonics

Provides the complex-analytic engine for the unconditional proof of `H ≥ |P|` on `DirHDOSHilbertC`:

1. `angularHarmonicHol`, `angularHarmonicHol_differentiableOn`, `angularHarmonicHol_norm_le`:
   holomorphic extension of `⟪u_k, T_t U_a^ℂ u_k⟫_ℂ` to the open 2D Euclidean forward tube
   `euclidTube2D = {w : ℂ × ℂ | |Im w₁| < Re w₀}` with polynomial growth bounds.
2. `angularHarmonicHol_eq_spectral_halfPlane`:
   identification of `angularHarmonicHol` on `{0 < w₀.re} × ℝ` with the joint spectral integral
   `∫ z, exp(-w₀ z.re + i a z.im) ∂μ_{u_k}`.
3. `angularHarmonicHol_gaussian_double_shift` & `angularHarmonicHol_spectral_double_gaussian`:
   two-variable Gaussian contour shift `(t, a) ↦ (t - i τ, s (a - i τ))` inside `euclidTube2D`
   and exact Fubini evaluation of the unshifted double Gaussian integral on the spectral side.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

section ConeHarmonic

variable {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
variable (hMB : DirichletHDMonotoneAndBounded m hm lam hlam)

lemma exists_poly_mul_exp_neg_sq_bound {b M : ℝ} (hb : 0 < b) (hM : 0 ≤ M) (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, (1 + |x| + M) ^ k * Real.exp (-b * x ^ 2) ≤
      A * Real.exp (-(b / 2) * x ^ 2) := by
  let A : ℝ := (2 * (1 + M)) ^ k * (2 + (k.factorial : ℝ) / (b / 2) ^ k)
  refine ⟨A, by positivity, fun x => ?_⟩
  have h1 : 1 + |x| + M ≤ (1 + M) * (1 + |x|) := by nlinarith [abs_nonneg x]
  have h2 : (1 + |x|) ^ k ≤ 2 ^ k * (1 + |x| ^ k) := by
    rcases le_total |x| 1 with h | h
    · have : (1 + |x|) ^ k ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      linarith [show (0 : ℝ) ≤ 2 ^ k * |x| ^ k by positivity]
    · have : (1 + |x|) ^ k ≤ (2 * |x|) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      rw [mul_pow] at this; linarith [show (0 : ℝ) ≤ 2 ^ k by positivity]
  have hexp_split : Real.exp (-b * x ^ 2) = Real.exp (-(b / 2) * x ^ 2) * Real.exp (-(b / 2) * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpow12 : (1 + |x| + M) ^ k ≤ (1 + M) ^ k * (2 ^ k * (1 + |x| ^ k)) :=
    (pow_le_pow_left₀ (by positivity) h1 k).trans (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left h2 (by positivity))
  have h3 : (1 + |x| ^ k) * Real.exp (-(b / 2) * x ^ 2) ≤ 2 + (k.factorial : ℝ) / (b / 2) ^ k := by
    rw [add_mul, one_mul]
    have he1 : Real.exp (-(b / 2) * x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    rcases le_total |x| 1 with h | h
    · have hpow : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) h
      have hmul := mul_le_mul hpow he1 (Real.exp_pos _).le zero_le_one
      linarith [show (0 : ℝ) ≤ (k.factorial : ℝ) / (b / 2) ^ k by positivity]
    · have hx2 : |x| ≤ x ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
      have hfac := Real.pow_div_factorial_le_exp ((b / 2) * x ^ 2) (by positivity) k
      have hkey : |x| ^ k ≤ (k.factorial : ℝ) / (b / 2) ^ k * Real.exp ((b / 2) * x ^ 2) := by
        calc |x| ^ k ≤ (x ^ 2) ^ k := pow_le_pow_left₀ (abs_nonneg x) hx2 k
          _ = (k.factorial : ℝ) / (b / 2) ^ k * (((b / 2) * x ^ 2) ^ k / (k.factorial : ℝ)) := by
              rw [mul_pow]; field_simp [(half_pos hb).ne', (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne']
          _ ≤ (k.factorial : ℝ) / (b / 2) ^ k * Real.exp ((b / 2) * x ^ 2) :=
              mul_le_mul_of_nonneg_left hfac (by positivity)
      have hmul := mul_le_mul_of_nonneg_right hkey (Real.exp_pos (-(b / 2) * x ^ 2)).le
      rw [mul_assoc, ← Real.exp_add, show (b / 2) * x ^ 2 + -(b / 2) * x ^ 2 = 0 by ring, Real.exp_zero, mul_one] at hmul
      linarith
  calc (1 + |x| + M) ^ k * Real.exp (-b * x ^ 2)
      ≤ ((1 + M) ^ k * (2 ^ k * (1 + |x| ^ k))) * (Real.exp (-(b / 2) * x ^ 2) * Real.exp (-(b / 2) * x ^ 2)) := by
        rw [hexp_split]; exact mul_le_mul_of_nonneg_right hpow12 (by positivity)
    _ = (2 * (1 + M)) ^ k * ((1 + |x| ^ k) * Real.exp (-(b / 2) * x ^ 2)) * Real.exp (-(b / 2) * x ^ 2) := by
        rw [mul_pow]; ring
    _ ≤ A * Real.exp (-(b / 2) * x ^ 2) := by dsimp only [A]; gcongr

private lemma differentiableWithinAt_zpow_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : E → ℂ} {s : Set E} {w : E} (hf : DifferentiableWithinAt ℂ f s w)
    (hne : f w ≠ 0) (n : ℤ) : DifferentiableWithinAt ℂ (fun z => (f z) ^ n) s w := by
  cases n with
  | ofNat k =>
    exact (hf.pow k).congr (fun _ _ => by simp) (by simp)
  | negSucc k =>
    have hpow : DifferentiableWithinAt ℂ (fun z => (f z) ^ (k + 1)) s w :=
      (hf.pow (k + 1)).congr (fun _ _ => rfl) rfl
    have hinv := (differentiableAt_inv (pow_ne_zero (k + 1) hne)).comp_differentiableWithinAt w hpow
    exact hinv.congr (fun _ _ => by simp [zpow_negSucc]) (by simp [zpow_negSucc])

/-- Holomorphic extension of `⟪u, T_t U_a^ℂ u⟫_ℂ` to `euclidTube2D` for an angular harmonic of
weight `k : ℤ` shifted by `c > 0`. -/
def angularHarmonicHol (c : ℝ) (_hc : 0 < c) (u : DirHDOSHilbertC m hm lam hlam hMB)
    (k : ℤ) (w : ℂ × ℂ) : ℂ :=
  if _hw : w ∈ euclidTube2D then
    (tubePhase c w) ^ (2 * k) *
      ⟪u, (dirHDTransferSemigroupC m hm lam hlam hMB).holOp (tubeSqrt c w - ((2 * c : ℝ) : ℂ)) u⟫_ℂ
  else 0

lemma angularHarmonicHol_differentiableOn {c : ℝ} (hc : 0 < c)
    (u : DirHDOSHilbertC m hm lam hlam hMB) (k : ℤ) :
    DifferentiableOn ℂ (angularHarmonicHol hMB c hc u k) euclidTube2D := by
  intro w hw
  have h1 : DifferentiableWithinAt ℂ (fun z : ℂ × ℂ => (tubePhase c z) ^ (2 * k)) euclidTube2D w :=
    differentiableWithinAt_zpow_of_ne_zero (tubePhase_differentiableOn hc w hw)
      (tubePhase_ne_zero hc hw) (2 * k)
  have harg : DifferentiableWithinAt ℂ (fun z : ℂ × ℂ => tubeSqrt c z - ((2 * c : ℝ) : ℂ)) euclidTube2D w :=
    (tubeSqrt_differentiableOn hc w hw).sub (differentiableWithinAt_const _)
  have hgt : 0 < (tubeSqrt c w - ((2 * c : ℝ) : ℂ)).re := by
    simpa [Complex.sub_re] using sub_pos.mpr (tubeSqrt_re_gt hc hw)
  have hhol : DifferentiableAt ℂ (fun s : ℂ =>
      ⟪u, (dirHDTransferSemigroupC m hm lam hlam hMB).holOp s u⟫_ℂ)
      (tubeSqrt c w - ((2 * c : ℝ) : ℂ)) := by
    have hdiff := (dirHDTransferSemigroupC m hm lam hlam hMB).holOp_differentiableOn.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hgt)
    have hvec : DifferentiableAt ℂ (fun s : ℂ => (dirHDTransferSemigroupC m hm lam hlam hMB).holOp s u)
        (tubeSqrt c w - ((2 * c : ℝ) : ℂ)) :=
      ((ContinuousLinearMap.apply ℂ (DirHDOSHilbertC m hm lam hlam hMB) u).differentiableAt.comp
        (tubeSqrt c w - ((2 * c : ℝ) : ℂ)) hdiff)
    exact (innerSL ℂ u).differentiableAt.comp (tubeSqrt c w - ((2 * c : ℝ) : ℂ)) hvec
  have h2 : DifferentiableWithinAt ℂ
      ((fun s : ℂ => ⟪u, (dirHDTransferSemigroupC m hm lam hlam hMB).holOp s u⟫_ℂ) ∘
        (fun z : ℂ × ℂ => tubeSqrt c z - ((2 * c : ℝ) : ℂ)))
      euclidTube2D w :=
    hhol.differentiableWithinAt.comp w harg (Set.mapsTo_univ _ _)
  refine (h1.mul h2).congr (fun z hz => ?_) ?_
  · simp [angularHarmonicHol, hz]
  · simp [angularHarmonicHol, hw]

lemma angularHarmonicHol_norm_le {c : ℝ} (hc : 0 < c) (u : DirHDOSHilbertC m hm lam hlam hMB)
    (k : ℤ) {w : ℂ × ℂ} (hw : w ∈ euclidTube2D) :
    ‖angularHarmonicHol hMB c hc u k w‖ ≤
      ‖u‖ ^ 2 * (1 + (‖w.1‖ + ‖w.2‖) / (2 * c)) ^ (2 * k).natAbs := by
  simp only [angularHarmonicHol, dif_pos hw, norm_mul]
  have hgt : 0 < (tubeSqrt c w - ((2 * c : ℝ) : ℂ)).re := by
    simpa [Complex.sub_re] using sub_pos.mpr (tubeSqrt_re_gt hc hw)
  have hinner : ‖⟪u, (dirHDTransferSemigroupC m hm lam hlam hMB).holOp
      (tubeSqrt c w - ((2 * c : ℝ) : ℂ)) u⟫_ℂ‖ ≤ ‖u‖ ^ 2 := by
    calc _ ≤ ‖u‖ * ‖(dirHDTransferSemigroupC m hm lam hlam hMB).holOp
            (tubeSqrt c w - ((2 * c : ℝ) : ℂ)) u‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (1 * ‖u‖) := mul_le_mul_of_nonneg_left
            (((dirHDTransferSemigroupC m hm lam hlam hMB).holOp _).le_opNorm u |>.trans
              (mul_le_mul_of_nonneg_right ((dirHDTransferSemigroupC m hm lam hlam hMB).holOp_norm_le hgt)
                (norm_nonneg u))) (norm_nonneg u)
      _ = ‖u‖ ^ 2 := by ring
  rw [mul_comm (‖u‖ ^ 2)]
  exact mul_le_mul (tubePhase_zpow_norm_le hc (2 * k) hw) hinner (norm_nonneg _) (by positivity)

private lemma laplace_halfPlane_differentiableOn (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hae : ∀ᵐ z ∂μ, 0 ≤ z.re) (a : ℝ) :
    DifferentiableOn ℂ (fun s : ℂ => ∫ z : ℂ, Complex.exp (-s * (z.re : ℂ) + I * (a : ℂ) * (z.im : ℂ)) ∂μ)
      {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  let δ : ℝ := s₀.re / 2
  have hδ : 0 < δ := half_pos hs₀
  have hint (s : ℂ) (hs : 0 ≤ s.re) :
      Integrable (fun z : ℂ => Complex.exp (-s * (z.re : ℂ) + I * (a : ℂ) * (z.im : ℂ))) μ :=
    (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (hae.mono fun z hz => by
        rw [Complex.norm_exp, show (-s * (z.re : ℂ) + I * (a : ℂ) * (z.im : ℂ)).re = -s.re * z.re by
          simp [Complex.add_re, Complex.mul_re]]
        exact Real.exp_le_one_iff.mpr (by nlinarith))
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s z => Complex.exp (-s * (z.re : ℂ) + I * (a : ℂ) * (z.im : ℂ)))
    (F' := fun s z => -(z.re : ℂ) * Complex.exp (-s * (z.re : ℂ) + I * (a : ℂ) * (z.im : ℂ)))
    (bound := fun _ => 1 / (Real.exp 1 * δ))
    (Metric.ball_mem_nhds s₀ hδ)
    (Eventually.of_forall fun s => Continuous.aestronglyMeasurable (by fun_prop))
    (hint s₀ hs₀.le) (Continuous.aestronglyMeasurable (by fun_prop))
    (hae.mono fun z hz s hs => by
      have hsre : δ ≤ s.re := by
        have h1 : |s.re - s₀.re| ≤ ‖s - s₀‖ := Complex.abs_re_le_norm (s - s₀)
        have h2 : ‖s - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
        dsimp only [δ] at h2 ⊢; linarith [(abs_le.mp h1).1]
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hz, Complex.norm_exp,
        show (-s * (z.re : ℂ) + I * (a : ℂ) * (z.im : ℂ)).re = -s.re * z.re by
          simp [Complex.add_re, Complex.mul_re]]
      have hxe : δ * z.re * Real.exp (-(δ * z.re)) ≤ Real.exp (-1) := by
        have h2 : δ * z.re ≤ Real.exp (δ * z.re - 1) := by linarith [Real.add_one_le_exp (δ * z.re - 1)]
        calc _ ≤ Real.exp (δ * z.re - 1) * Real.exp (-(δ * z.re)) :=
              mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
      have hle : z.re * Real.exp (-s.re * z.re) ≤ z.re * Real.exp (-(δ * z.re)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hz
      have hfin : z.re * Real.exp (-(δ * z.re)) ≤ 1 / (Real.exp 1 * δ) := by
        rw [le_div_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left hxe (Real.exp_pos 1).le
        have hexp1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
        nlinarith
      exact hle.trans hfin)
    (integrable_const _)
    (Eventually.of_forall fun z s _ => by
      have h1 : HasDerivAt (fun w : ℂ => -w * (z.re : ℂ) + I * (a : ℂ) * (z.im : ℂ)) (-(z.re : ℂ)) s := by
        simpa using ((hasDerivAt_id s).neg.mul_const (z.re : ℂ)).add_const (I * (a : ℂ) * (z.im : ℂ))
      simpa [mul_comm] using h1.cexp)
  exact hd.2.differentiableAt.differentiableWithinAt

lemma angularHarmonicHol_eq_spectral_halfPlane {r c : ℝ} (hr : 0 < r) (hrc : r < c)
    (P₀ : DiskPolyR2 r) (k : ℤ) {w₀ : ℂ} (hw₀ : 0 < w₀.re) (a : ℝ) :
    angularHarmonicHol hMB c (hr.trans hrc) (angularHarmonicVec hMB hr hrc P₀ k) k (w₀, (a : ℂ)) =
      ∫ z : ℂ, Complex.exp (-w₀ * (z.re : ℂ) + I * (a : ℂ) * (z.im : ℂ)) ∂
        (dirHDDiagMeasure hMB (angularHarmonicVec hMB hr hrc P₀ k)) := by
  have hc : 0 < c := hr.trans hrc
  set u := angularHarmonicVec hMB hr hrc P₀ k
  set μ := dirHDDiagMeasure hMB u
  have : IsFiniteMeasure μ := inferInstance
  have hae : ∀ᵐ z ∂μ, 0 ≤ z.re := by
    rw [ae_iff]; simpa [not_le] using dirHDSpectralMeasure_neg_energy_zero hMB u
  let F₁ : ℂ → ℂ := fun s => angularHarmonicHol hMB c hc u k (s, (a : ℂ))
  let F₂ : ℂ → ℂ := fun s => ∫ z : ℂ, Complex.exp (-s * (z.re : ℂ) + I * (a : ℂ) * (z.im : ℂ)) ∂μ
  have hU_open : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hF1_diff : DifferentiableOn ℂ F₁ {s : ℂ | 0 < s.re} := fun s hs => by
    have hmem : (s, (a : ℂ)) ∈ euclidTube2D := by simpa [euclidTube2D] using hs
    have hmap : DifferentiableAt ℂ (fun z : ℂ => (z, (a : ℂ))) s :=
      differentiableAt_id.prodMk (differentiableAt_const (a : ℂ))
    exact ((angularHarmonicHol_differentiableOn hMB hc u k).differentiableAt
      (isOpen_euclidTube2D.mem_nhds hmem)).comp s hmap |>.differentiableWithinAt
  have hF2_diff : DifferentiableOn ℂ F₂ {s : ℂ | 0 < s.re} :=
    laplace_halfPlane_differentiableOn μ hae a
  have hreal (t : ℝ) (ht : 0 < t) : F₁ (t : ℂ) = F₂ (t : ℂ) := by
    have hmem : ((t : ℂ), (a : ℂ)) ∈ euclidTube2D := by simpa [euclidTube2D] using ht
    have hR : 0 < Real.sqrt ((2 * c + t) ^ 2 + a ^ 2) - 2 * c := by
      have h1 : 2 * c < Real.sqrt ((2 * c + t) ^ 2 + a ^ 2) :=
        calc 2 * c = Real.sqrt ((2 * c) ^ 2) := (Real.sqrt_sq (by linarith)).symm
          _ < Real.sqrt ((2 * c + t) ^ 2 + a ^ 2) := Real.sqrt_lt_sqrt (by positivity) (by nlinarith [sq_nonneg a])
      linarith
    dsimp only [F₁, F₂, angularHarmonicHol]
    rw [dif_pos hmem, tubePhase, tubeSqrt_of_real hc ht a]
    have hsub : ((Real.sqrt ((2 * c + t) ^ 2 + a ^ 2) : ℂ) - ((2 * c : ℝ) : ℂ)) =
        ((Real.sqrt ((2 * c + t) ^ 2 + a ^ 2) - 2 * c : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, (dirHDTransferSemigroupC m hm lam hlam hMB).holOp_ofReal hR]
    have hpol := angularHarmonicVec_inner_transfer_space hMB hr hrc P₀ k ht a
    have hcast : (((2 * c : ℝ) : ℂ) + (t : ℂ)) = ((2 * c + t : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, ← hpol]
    exact dirHD_inner_transfer_space_eq_integral hMB u ht.le a
  have hconv : Convex ℝ {s : ℂ | 0 < s.re} := by
    intro x hx y hy a b ha hb hab
    change 0 < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab; subst hab; simpa using hy
    · nlinarith [show 0 < x.re from hx, show 0 < y.re from hy]
  have hfreq : ∃ᶠ s in 𝓝[≠] (1 : ℂ), F₁ s = F₂ s := by
    rw [Filter.frequently_iff]; intro U hU
    rw [nhdsWithin, Filter.mem_inf_principal] at hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨((1 + ε / 2 : ℝ) : ℂ), hball ?_ ?_, hreal (1 + ε / 2) (by linarith)⟩
    · rw [Metric.mem_ball, dist_eq_norm, show ((1 + ε / 2 : ℝ) : ℂ) - 1 = ((ε / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    · intro h1; have := congr_arg Complex.re h1; simp at this; linarith
  exact (hF1_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
    (hF2_diff.analyticOnNhd hU_open) hconv.isPreconnected (by simp : (1 : ℂ) ∈ {s : ℂ | 0 < s.re}) hfreq hw₀

/-- Two-variable Gaussian contour shift `(t, a) ↦ (t - i τ, s (a - i τ))` inside `euclidTube2D`. -/
lemma angularHarmonicHol_gaussian_double_shift {c : ℝ} (hc : 0 < c)
    (u : DirHDOSHilbertC m hm lam hlam hMB) (k : ℤ)
    {b τ : ℝ} (hb : 0 < b) (hτ : 0 < τ) {s : ℝ} (hs : s = 1 ∨ s = -1) (E₀ p₀ : ℝ) :
    (∫ a : ℝ, Complex.exp (-(b : ℂ) * (a : ℂ) ^ 2 - I * (p₀ : ℂ) * (a : ℂ)) *
      (∫ t : ℝ, Complex.exp (-(b : ℂ) * (t : ℂ) ^ 2 + I * (E₀ : ℂ) * (t : ℂ)) *
        angularHarmonicHol hMB c hc u k ((1 : ℂ) + I * (t : ℂ), (a : ℂ)))) =
    (∫ t : ℝ, Complex.exp (-(b : ℂ) * ((t : ℂ) + (-τ : ℝ) * I) ^ 2 + I * (E₀ : ℂ) * ((t : ℂ) + (-τ : ℝ) * I)) *
      (∫ a : ℝ, Complex.exp (-(b : ℂ) * ((a : ℂ) + (-τ : ℝ) * I) ^ 2 + I * (-(s * p₀) : ℝ) * ((a : ℂ) + (-τ : ℝ) * I)) *
        angularHarmonicHol hMB c hc u k ((1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I),
          (s : ℂ) * ((a : ℂ) + (-τ : ℝ) * I)))) := by
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  set N : ℕ := (2 * k).natAbs
  have hnorm_H {ζ₁ ζ₂ : ℂ} (hmem : ((1 : ℂ) + I * ζ₁, (s : ℂ) * ζ₂) ∈ euclidTube2D) :
      ‖angularHarmonicHol hMB c hc u k ((1 : ℂ) + I * ζ₁, (s : ℂ) * ζ₂)‖ ≤
        ‖u‖ ^ 2 * (1 + (1 + ‖ζ₁‖ + ‖ζ₂‖) / (2 * c)) ^ N := by
    refine (angularHarmonicHol_norm_le hMB hc u k hmem).trans ?_
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ N) (sq_nonneg _)
    have h1 : ‖(1 : ℂ) + I * ζ₁‖ ≤ 1 + ‖ζ₁‖ := (norm_add_le _ _).trans (by simp)
    have h2 : ‖(s : ℂ) * ζ₂‖ = ‖ζ₂‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hs_abs, one_mul]
    rw [h2]; gcongr
  have hshift1 (a : ℝ) :
      (∫ t : ℝ, Complex.exp (-(b : ℂ) * ((t : ℂ) + (-τ : ℝ) * I) ^ 2 +
          I * (E₀ : ℂ) * ((t : ℂ) + (-τ : ℝ) * I)) *
        angularHarmonicHol hMB c hc u k ((1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I), (a : ℂ))) =
      (∫ t : ℝ, Complex.exp (-(b : ℂ) * (t : ℂ) ^ 2 + I * (E₀ : ℂ) * (t : ℂ)) *
        angularHarmonicHol hMB c hc u k ((1 : ℂ) + I * (t : ℂ), (a : ℂ))) := by
    let g₁ : ℂ → ℂ := fun ζ => angularHarmonicHol hMB c hc u k ((1 : ℂ) + I * ζ, (a : ℂ))
    have hg1_in (ζ : ℂ) (hζ : ζ.im < 1) : ((1 : ℂ) + I * ζ, (a : ℂ)) ∈ euclidTube2D := by
      change |(a : ℂ).im| < ((1 : ℂ) + I * ζ).re
      simp only [Complex.ofReal_im, abs_zero, Complex.add_re, Complex.one_re, Complex.mul_re,
        Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub]; linarith
    have hg1_diff : DifferentiableOn ℂ g₁ {ζ : ℂ | ζ.im < 1} := fun ζ hζ => by
      have hmap : DifferentiableAt ℂ (fun z : ℂ => ((1 : ℂ) + I * z, (a : ℂ))) ζ :=
        ((differentiableAt_const (1 : ℂ)).add ((differentiableAt_const I).mul differentiableAt_id)).prodMk
          (differentiableAt_const (a : ℂ))
      exact ((angularHarmonicHol_differentiableOn hMB hc u k).differentiableAt
        (isOpen_euclidTube2D.mem_nhds (hg1_in ζ hζ))).comp ζ hmap |>.differentiableWithinAt
    have h1 := integral_gaussian_shift_im (show -τ < 0 by linarith) hb (g := g₁)
      (C := ‖u‖ ^ 2 * (1 + (1 + |a|) / (2 * c) + 1 / (2 * c)) ^ N) (k := N) (by positivity) E₀
      (hg1_diff.continuousOn.mono fun ζ hζ => show ζ.im < 1 by linarith [hζ.2])
      (hg1_diff.mono fun ζ hζ => show ζ.im < 1 by linarith [hζ.2])
      (fun ζ _ hζ2 => by
        refine (angularHarmonicHol_norm_le hMB hc u k (hg1_in ζ (by linarith))).trans ?_
        have hnz : ‖(1 : ℂ) + I * ζ‖ ≤ 1 + ‖ζ‖ := (norm_add_le _ _).trans (by simp)
        have hna : ‖(a : ℂ)‖ = |a| := by simp
        have hle : 1 + (‖(1 : ℂ) + I * ζ‖ + ‖(a : ℂ)‖) / (2 * c) ≤
            (1 + (1 + |a|) / (2 * c) + 1 / (2 * c)) * (1 + ‖ζ‖) := by
          rw [hna]
          have hdiv : (‖(1 : ℂ) + I * ζ‖ + |a|) / (2 * c) ≤ (1 + |a|) / (2 * c) + ‖ζ‖ / (2 * c) := by
            rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          nlinarith [norm_nonneg ζ, show (0 : ℝ) ≤ (1 + |a|) / (2 * c) by positivity,
            show (0 : ℝ) ≤ 1 / (2 * c) by positivity, show ‖ζ‖ / (2 * c) = 1 / (2 * c) * ‖ζ‖ by ring]
        calc ‖u‖ ^ 2 * (1 + (‖(1 : ℂ) + I * ζ‖ + ‖(a : ℂ)‖) / (2 * c)) ^ N
            ≤ ‖u‖ ^ 2 * ((1 + (1 + |a|) / (2 * c) + 1 / (2 * c)) * (1 + ‖ζ‖)) ^ N :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle N) (sq_nonneg _)
          _ = ‖u‖ ^ 2 * (1 + (1 + |a|) / (2 * c) + 1 / (2 * c)) ^ N * (1 + ‖ζ‖) ^ N := by
              rw [mul_pow]; ring)
    simpa [g₁] using h1
  have hshift2 (t : ℝ) :
      (∫ a : ℝ, Complex.exp (-(b : ℂ) * ((a : ℂ) + (-τ : ℝ) * I) ^ 2 +
          I * (-(s * p₀) : ℝ) * ((a : ℂ) + (-τ : ℝ) * I)) *
        angularHarmonicHol hMB c hc u k ((1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I),
          (s : ℂ) * ((a : ℂ) + (-τ : ℝ) * I))) =
      (∫ a : ℝ, Complex.exp (-(b : ℂ) * (a : ℂ) ^ 2 - I * (p₀ : ℂ) * (a : ℂ)) *
        angularHarmonicHol hMB c hc u k ((1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I), (a : ℂ))) := by
    let g₂ : ℂ → ℂ := fun ζ => angularHarmonicHol hMB c hc u k
      ((1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I), (s : ℂ) * ζ)
    have hg2_in (ζ : ℂ) (hζ : |ζ.im| < 1 + τ) :
        ((1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I), (s : ℂ) * ζ) ∈ euclidTube2D := by
      change |((s : ℂ) * ζ).im| < ((1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I)).re
      have hre : ((1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I)).re = 1 + τ := by simp [Complex.add_re, Complex.mul_re]
      have him : |((s : ℂ) * ζ).im| = |ζ.im| := by simp [Complex.mul_im, abs_mul, hs_abs]
      rw [hre, him]; exact hζ
    have hg2_diff : DifferentiableOn ℂ g₂ {ζ : ℂ | |ζ.im| < 1 + τ} := fun ζ hζ => by
      have hmap : DifferentiableAt ℂ (fun z : ℂ => ((1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I), (s : ℂ) * z)) ζ :=
        (differentiableAt_const _).prodMk ((differentiableAt_const (s : ℂ)).mul differentiableAt_id)
      exact ((angularHarmonicHol_differentiableOn hMB hc u k).differentiableAt
        (isOpen_euclidTube2D.mem_nhds (hg2_in ζ hζ))).comp ζ hmap |>.differentiableWithinAt
    have h2 := integral_gaussian_shift_im (show -τ < 0 by linarith) hb (g := g₂)
      (C := ‖u‖ ^ 2 * (1 + (1 + τ + |t|) / (2 * c) + 1 / (2 * c)) ^ N) (k := N) (by positivity) (-(s * p₀))
      (hg2_diff.continuousOn.mono fun ζ hζ => show |ζ.im| < 1 + τ by rw [abs_lt]; constructor <;> linarith [hζ.1, hζ.2])
      (hg2_diff.mono fun ζ hζ => show |ζ.im| < 1 + τ by rw [abs_lt]; constructor <;> linarith [hζ.1, hζ.2])
      (fun ζ hζ1 hζ2 => by
        refine (hnorm_H (hg2_in ζ (by rw [abs_lt]; constructor <;> linarith))).trans ?_
        have hnt : ‖(t : ℂ) + (-τ : ℝ) * I‖ ≤ |t| + τ :=
          (norm_add_le _ _).trans (by simp [abs_of_pos hτ])
        have hle : 1 + (1 + ‖(t : ℂ) + (-τ : ℝ) * I‖ + ‖ζ‖) / (2 * c) ≤
            (1 + (1 + τ + |t|) / (2 * c) + 1 / (2 * c)) * (1 + ‖ζ‖) := by
          have hdiv : (1 + ‖(t : ℂ) + (-τ : ℝ) * I‖ + ‖ζ‖) / (2 * c) ≤
              (1 + τ + |t|) / (2 * c) + ‖ζ‖ / (2 * c) := by
            rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          nlinarith [norm_nonneg ζ, show (0 : ℝ) ≤ (1 + τ + |t|) / (2 * c) by positivity,
            show (0 : ℝ) ≤ 1 / (2 * c) by positivity, show ‖ζ‖ / (2 * c) = 1 / (2 * c) * ‖ζ‖ by ring]
        calc ‖u‖ ^ 2 * (1 + (1 + ‖(t : ℂ) + (-τ : ℝ) * I‖ + ‖ζ‖) / (2 * c)) ^ N
            ≤ ‖u‖ ^ 2 * ((1 + (1 + τ + |t|) / (2 * c) + 1 / (2 * c)) * (1 + ‖ζ‖)) ^ N :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle N) (sq_nonneg _)
          _ = ‖u‖ ^ 2 * (1 + (1 + τ + |t|) / (2 * c) + 1 / (2 * c)) ^ N * (1 + ‖ζ‖) ^ N := by
              rw [mul_pow]; ring)
    rw [h2]; simp only [g₂, Complex.ofReal_zero, zero_mul, add_zero]
    rcases hs with rfl | rfl
    · refine integral_congr_ae (ae_of_all _ fun a => ?_); dsimp only
      rw [show -(b : ℂ) * (a : ℂ) ^ 2 + I * (-(1 * p₀) : ℝ) * (a : ℂ) =
          -(b : ℂ) * (a : ℂ) ^ 2 - I * (p₀ : ℂ) * (a : ℂ) by push_cast; ring,
        show ((1 : ℝ) : ℂ) * (a : ℂ) = (a : ℂ) by simp]
    · rw [← MeasureTheory.integral_neg_eq_self (fun a : ℝ =>
        Complex.exp (-(b : ℂ) * (a : ℂ) ^ 2 - I * (p₀ : ℂ) * (a : ℂ)) *
          angularHarmonicHol hMB c hc u k ((1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I), (a : ℂ)))]
      refine integral_congr_ae (ae_of_all _ fun a => ?_); dsimp only
      rw [show -(b : ℂ) * (a : ℂ) ^ 2 + I * (-(-1 * p₀) : ℝ) * (a : ℂ) =
          -(b : ℂ) * ((-a : ℝ) : ℂ) ^ 2 - I * (p₀ : ℂ) * ((-a : ℝ) : ℂ) by push_cast; ring,
        show ((-1 : ℝ) : ℂ) * (a : ℂ) = ((-a : ℝ) : ℂ) by push_cast; ring]
  have hH_bd_mid (t a : ℝ) :
      ‖angularHarmonicHol hMB c hc u k ((1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I), (a : ℂ))‖ ≤
        ‖u‖ ^ 2 * (1 + (1 + τ) / (2 * c) + 1 / (2 * c)) ^ N * (1 + |t|) ^ N * (1 + |a|) ^ N := by
    have hmem : ((1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I), (a : ℂ)) ∈ euclidTube2D := by
      change |(a : ℂ).im| < ((1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I)).re
      have hre : ((1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I)).re = 1 + τ := by
        simp [Complex.add_re, Complex.mul_re]
      rw [hre, Complex.ofReal_im, abs_zero]; linarith
    refine (angularHarmonicHol_norm_le hMB hc u k hmem).trans ?_
    have hnt : ‖(1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I)‖ ≤ 1 + τ + |t| := by
      have h1 : ‖(t : ℂ) + (-τ : ℝ) * I‖ ≤ |t| + τ :=
        (norm_add_le (t : ℂ) ((-τ : ℝ) * I)).trans (by simp [abs_of_pos hτ])
      calc ‖(1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I)‖
          ≤ ‖(1 : ℂ)‖ + ‖I * ((t : ℂ) + (-τ : ℝ) * I)‖ := norm_add_le _ _
        _ = 1 + ‖(t : ℂ) + (-τ : ℝ) * I‖ := by simp
        _ ≤ 1 + (|t| + τ) := by linarith
        _ = 1 + τ + |t| := by ring
    have hna : ‖(a : ℂ)‖ = |a| := by simp
    have hle : 1 + (‖(1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I)‖ + ‖(a : ℂ)‖) / (2 * c) ≤
        (1 + (1 + τ) / (2 * c) + 1 / (2 * c)) * (1 + |t|) * (1 + |a|) := by
      rw [hna]
      have h1 : (‖(1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I)‖ + |a|) / (2 * c) ≤
          (1 + τ) / (2 * c) + (|t| + |a|) / (2 * c) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hta : |t| + |a| ≤ (1 + |t|) * (1 + |a|) := by nlinarith [abs_nonneg t, abs_nonneg a]
      have h1ta : 1 ≤ (1 + |t|) * (1 + |a|) := by nlinarith [abs_nonneg t, abs_nonneg a]
      nlinarith [show (0 : ℝ) ≤ (1 + τ) / (2 * c) by positivity,
        show (0 : ℝ) ≤ 1 / (2 * c) by positivity,
        show (|t| + |a|) / (2 * c) = 1 / (2 * c) * (|t| + |a|) by ring]
    calc ‖u‖ ^ 2 * (1 + (‖(1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I)‖ + ‖(a : ℂ)‖) / (2 * c)) ^ N
        ≤ ‖u‖ ^ 2 * ((1 + (1 + τ) / (2 * c) + 1 / (2 * c)) * (1 + |t|) * (1 + |a|)) ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle N) (sq_nonneg _)
      _ = _ := by rw [mul_pow, mul_pow]; ring
  have hfub_mid : Integrable (Function.uncurry fun (a t : ℝ) =>
      Complex.exp (-(b : ℂ) * (a : ℂ) ^ 2 - I * (p₀ : ℂ) * (a : ℂ)) *
      (Complex.exp (-(b : ℂ) * ((t : ℂ) + (-τ : ℝ) * I) ^ 2 + I * (E₀ : ℂ) * ((t : ℂ) + (-τ : ℝ) * I)) *
        angularHarmonicHol hMB c hc u k ((1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I), (a : ℂ))))
      (volume.prod volume) := by
    obtain ⟨A, _, hA⟩ := exists_poly_mul_exp_neg_sq_bound hb (M := 0) le_rfl N
    have hcont_H : Continuous (fun p : ℝ × ℝ =>
        angularHarmonicHol hMB c hc u k ((1 : ℂ) + I * ((p.2 : ℂ) + (-τ : ℝ) * I), (p.1 : ℂ))) :=
      (angularHarmonicHol_differentiableOn hMB hc u k).continuousOn.comp_continuous
        (((continuous_const.add (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_snd).add continuous_const))).prodMk
          (Complex.continuous_ofReal.comp continuous_fst)))
        fun p => by
          change |(p.1 : ℂ).im| < ((1 : ℂ) + I * ((p.2 : ℂ) + (-τ : ℝ) * I)).re
          have hre : ((1 : ℂ) + I * ((p.2 : ℂ) + (-τ : ℝ) * I)).re = 1 + τ := by
            simp [Complex.add_re, Complex.mul_re]
          rw [hre, Complex.ofReal_im, abs_zero]; linarith
    have hmeas : AEStronglyMeasurable (Function.uncurry fun (a t : ℝ) =>
        Complex.exp (-(b : ℂ) * (a : ℂ) ^ 2 - I * (p₀ : ℂ) * (a : ℂ)) *
        (Complex.exp (-(b : ℂ) * ((t : ℂ) + (-τ : ℝ) * I) ^ 2 + I * (E₀ : ℂ) * ((t : ℂ) + (-τ : ℝ) * I)) *
          angularHarmonicHol hMB c hc u k ((1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I), (a : ℂ))))
        (volume.prod volume) :=
      (((by fun_prop : Continuous fun p : ℝ × ℝ =>
          Complex.exp (-(b : ℂ) * (p.1 : ℂ) ^ 2 - I * (p₀ : ℂ) * (p.1 : ℂ)) *
          Complex.exp (-(b : ℂ) * ((p.2 : ℂ) + (-τ : ℝ) * I) ^ 2 + I * (E₀ : ℂ) * ((p.2 : ℂ) + (-τ : ℝ) * I))).mul hcont_H).congr
        fun p => by simp [Function.uncurry, mul_assoc]).aestronglyMeasurable
    let K₀ := ‖u‖ ^ 2 * (1 + (1 + τ) / (2 * c) + 1 / (2 * c)) ^ N * Real.exp (b * τ ^ 2 + E₀ * τ) * A * A
    refine (((integrable_exp_neg_mul_sq (half_pos hb)).mul_prod
        (integrable_exp_neg_mul_sq (half_pos hb))).const_mul K₀).mono' hmeas (ae_of_all _ fun ⟨a, t⟩ => ?_)
    simp only [Function.uncurry, norm_mul, Complex.norm_exp]
    have hre1 : (-(b : ℂ) * (a : ℂ) ^ 2 - I * (p₀ : ℂ) * (a : ℂ)).re = -b * a ^ 2 := by
      simp [sq, Complex.sub_re, Complex.mul_re]
    have hre2 : (-(b : ℂ) * ((t : ℂ) + (-τ : ℝ) * I) ^ 2 + I * (E₀ : ℂ) * ((t : ℂ) + (-τ : ℝ) * I)).re =
        -b * t ^ 2 + (b * τ ^ 2 + E₀ * τ) := by
      simp [sq, Complex.add_re, Complex.mul_re]; ring
    rw [hre1, hre2, Real.exp_add]
    have h1 := hA a; simp only [add_zero] at h1
    have h2 := hA t; simp only [add_zero] at h2
    calc Real.exp (-b * a ^ 2) * (Real.exp (-b * t ^ 2) * Real.exp (b * τ ^ 2 + E₀ * τ) *
            ‖angularHarmonicHol hMB c hc u k ((1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I), (a : ℂ))‖)
        ≤ Real.exp (-b * a ^ 2) * (Real.exp (-b * t ^ 2) * Real.exp (b * τ ^ 2 + E₀ * τ) *
            (‖u‖ ^ 2 * (1 + (1 + τ) / (2 * c) + 1 / (2 * c)) ^ N * (1 + |t|) ^ N * (1 + |a|) ^ N)) := by
          gcongr; exact hH_bd_mid t a
      _ = ‖u‖ ^ 2 * (1 + (1 + τ) / (2 * c) + 1 / (2 * c)) ^ N * Real.exp (b * τ ^ 2 + E₀ * τ) *
            ((1 + |a|) ^ N * Real.exp (-b * a ^ 2)) * ((1 + |t|) ^ N * Real.exp (-b * t ^ 2)) := by ring
      _ ≤ ‖u‖ ^ 2 * (1 + (1 + τ) / (2 * c) + 1 / (2 * c)) ^ N * Real.exp (b * τ ^ 2 + E₀ * τ) *
            (A * Real.exp (-(b / 2) * a ^ 2)) * (A * Real.exp (-(b / 2) * t ^ 2)) := by gcongr
      _ = K₀ * (Real.exp (-(b / 2) * a ^ 2) * Real.exp (-(b / 2) * t ^ 2)) := by dsimp only [K₀]; ring
  simp_rw [← hshift1, ← integral_const_mul]
  rw [integral_integral_swap hfub_mid]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  have hcomm (a : ℝ) : Complex.exp (-(b : ℂ) * (a : ℂ) ^ 2 - I * (p₀ : ℂ) * (a : ℂ)) *
      (Complex.exp (-(b : ℂ) * ((t : ℂ) + (-τ : ℝ) * I) ^ 2 + I * (E₀ : ℂ) * ((t : ℂ) + (-τ : ℝ) * I)) *
        angularHarmonicHol hMB c hc u k ((1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I), (a : ℂ))) =
      Complex.exp (-(b : ℂ) * ((t : ℂ) + (-τ : ℝ) * I) ^ 2 + I * (E₀ : ℂ) * ((t : ℂ) + (-τ : ℝ) * I)) *
      (Complex.exp (-(b : ℂ) * (a : ℂ) ^ 2 - I * (p₀ : ℂ) * (a : ℂ)) *
        angularHarmonicHol hMB c hc u k ((1 : ℂ) + I * ((t : ℂ) + (-τ : ℝ) * I), (a : ℂ))) := by ring
  simp_rw [hcomm]; rw [integral_const_mul, ← hshift2 t, ← integral_const_mul]

/-- Exact spectral evaluation of the unshifted double Gaussian integral of `angularHarmonicHol`. -/
lemma angularHarmonicHol_spectral_double_gaussian {r c : ℝ} (hr : 0 < r) (hrc : r < c)
    (P₀ : DiskPolyR2 r) (k : ℤ) {b : ℝ} (hb : 0 < b) (E₀ p₀ : ℝ) :
    (∫ a : ℝ, Complex.exp (-(b : ℂ) * (a : ℂ) ^ 2 - I * (p₀ : ℂ) * (a : ℂ)) *
      (∫ t : ℝ, Complex.exp (-(b : ℂ) * (t : ℂ) ^ 2 + I * (E₀ : ℂ) * (t : ℂ)) *
        angularHarmonicHol hMB c (hr.trans hrc) (angularHarmonicVec hMB hr hrc P₀ k) k ((1 : ℂ) + I * (t : ℂ), (a : ℂ)))) =
    (((Real.pi / b) * ∫ z : ℂ, Real.exp (-z.re) * Real.exp (-(z.re - E₀) ^ 2 / (4 * b)) *
      Real.exp (-(z.im - p₀) ^ 2 / (4 * b)) ∂(dirHDDiagMeasure hMB (angularHarmonicVec hMB hr hrc P₀ k)) : ℝ) : ℂ) := by
  have hc : 0 < c := hr.trans hrc
  set u := angularHarmonicVec hMB hr hrc P₀ k
  set μ := dirHDDiagMeasure hMB u
  have : IsFiniteMeasure μ := inferInstance
  have hae : ∀ᵐ z ∂μ, 0 ≤ z.re := by
    rw [ae_iff]; simpa [not_le] using dirHDSpectralMeasure_neg_energy_zero hMB u
  have hinner_t (a : ℝ) :
      (∫ t : ℝ, Complex.exp (-(b : ℂ) * (t : ℂ) ^ 2 + I * (E₀ : ℂ) * (t : ℂ)) *
        angularHarmonicHol hMB c hc u k ((1 : ℂ) + I * (t : ℂ), (a : ℂ))) =
      ∫ z : ℂ, (Real.sqrt (Real.pi / b) : ℂ) * Complex.exp (-(z.re : ℂ)) *
        Complex.exp (-(((z.re - E₀) ^ 2 / (4 * b) : ℝ) : ℂ)) * Complex.exp (I * (a : ℂ) * (z.im : ℂ)) ∂μ := by
    have hrew (t : ℝ) : Complex.exp (-(b : ℂ) * (t : ℂ) ^ 2 + I * (E₀ : ℂ) * (t : ℂ)) *
        angularHarmonicHol hMB c hc u k ((1 : ℂ) + I * (t : ℂ), (a : ℂ)) =
        ∫ z : ℂ, (Complex.exp (I * ((E₀ - z.re : ℝ) : ℂ) * (t : ℂ)) * Complex.exp (-(b : ℂ) * (t : ℂ) ^ 2)) *
          (Complex.exp (-(z.re : ℂ)) * Complex.exp (I * (a : ℂ) * (z.im : ℂ))) ∂μ := by
      rw [angularHarmonicHol_eq_spectral_halfPlane hMB hr hrc P₀ k (by simp) a, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_); dsimp only
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1
      push_cast; ring
    simp_rw [hrew]
    have hfub_t : Integrable (Function.uncurry fun (t : ℝ) (z : ℂ) =>
        (Complex.exp (I * ((E₀ - z.re : ℝ) : ℂ) * (t : ℂ)) * Complex.exp (-(b : ℂ) * (t : ℂ) ^ 2)) *
          (Complex.exp (-(z.re : ℂ)) * Complex.exp (I * (a : ℂ) * (z.im : ℂ)))) (volume.prod μ) := by
      refine ((integrable_exp_neg_mul_sq hb).mul_prod (integrable_const (1 : ℝ) (μ := μ))).mono'
        (by unfold Function.uncurry; fun_prop)
        ((Measure.quasiMeasurePreserving_snd (μ := volume) (ν := μ)).ae hae |>.mono fun ⟨t, z⟩ hz => by
          simp only [Function.uncurry, norm_mul, Complex.norm_exp, mul_one]
          have h1 : (I * ((E₀ - z.re : ℝ) : ℂ) * (t : ℂ)).re = 0 := by simp
          have h2 : (-(b : ℂ) * (t : ℂ) ^ 2).re = -b * t ^ 2 := by
            rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
          have h3 : (-(z.re : ℂ)).re = -z.re := by simp
          have h4 : (I * (a : ℂ) * (z.im : ℂ)).re = 0 := by simp
          rw [h1, h2, h3, h4, Real.exp_zero, one_mul, mul_one]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith [show 0 ≤ z.re from hz])))
    rw [integral_integral_swap hfub_t]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [integral_mul_const, fourierIntegral_gaussian (by simpa using hb) ((E₀ - z.re : ℝ) : ℂ)]
    have hsqrt : ((Real.pi : ℂ) / (b : ℂ)) ^ ((1 : ℂ) / 2) = (Real.sqrt (Real.pi / b) : ℂ) := by
      rw [← Complex.ofReal_div, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]; push_cast; rfl
    rw [hsqrt]
    have hexp_eq : Complex.exp (-((E₀ - z.re : ℝ) : ℂ) ^ 2 / (4 * (b : ℂ))) =
        Complex.exp (-(((z.re - E₀) ^ 2 / (4 * b) : ℝ) : ℂ)) := by
      congr 1; push_cast; ring
    rw [hexp_eq]; ring
  simp_rw [hinner_t, ← integral_const_mul]
  have hfub_a : Integrable (Function.uncurry fun (a : ℝ) (z : ℂ) =>
      Complex.exp (-(b : ℂ) * (a : ℂ) ^ 2 - I * (p₀ : ℂ) * (a : ℂ)) *
        ((Real.sqrt (Real.pi / b) : ℂ) * Complex.exp (-(z.re : ℂ)) *
          Complex.exp (-(((z.re - E₀) ^ 2 / (4 * b) : ℝ) : ℂ)) * Complex.exp (I * (a : ℂ) * (z.im : ℂ))))
      (volume.prod μ) := by
    refine (((integrable_exp_neg_mul_sq hb).mul_prod (integrable_const (1 : ℝ) (μ := μ))).const_mul
        (Real.sqrt (Real.pi / b))).mono' (by unfold Function.uncurry; fun_prop)
      ((Measure.quasiMeasurePreserving_snd (μ := volume) (ν := μ)).ae hae |>.mono fun ⟨a, z⟩ hz => by
        simp only [Function.uncurry, norm_mul, Complex.norm_exp, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_one]
        have h1 : (-(b : ℂ) * (a : ℂ) ^ 2 - I * (p₀ : ℂ) * (a : ℂ)).re = -b * a ^ 2 := by
          simp [sq, Complex.sub_re, Complex.mul_re]
        have h2 : (-(z.re : ℂ)).re = -z.re := by simp
        have h3 : (-(((z.re - E₀) ^ 2 / (4 * b) : ℝ) : ℂ)).re = -((z.re - E₀) ^ 2 / (4 * b)) := by
          rw [Complex.neg_re, Complex.ofReal_re]
        have h4 : (I * (a : ℂ) * (z.im : ℂ)).re = 0 := by simp
        rw [h1, h2, h3, h4, Real.exp_zero, mul_one]
        have he1 : Real.exp (-z.re) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [show 0 ≤ z.re from hz])
        have he2 : Real.exp (-((z.re - E₀) ^ 2 / (4 * b))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        have h12 : Real.exp (-z.re) * Real.exp (-((z.re - E₀) ^ 2 / (4 * b))) ≤ 1 :=
          mul_le_one₀ he1 (Real.exp_pos _).le he2
        calc Real.exp (-b * a ^ 2) * (Real.sqrt (Real.pi / b) * Real.exp (-z.re) * Real.exp (-((z.re - E₀) ^ 2 / (4 * b))))
            = Real.sqrt (Real.pi / b) * Real.exp (-b * a ^ 2) * (Real.exp (-z.re) * Real.exp (-((z.re - E₀) ^ 2 / (4 * b)))) := by ring
          _ ≤ Real.sqrt (Real.pi / b) * Real.exp (-b * a ^ 2) * 1 :=
              mul_le_mul_of_nonneg_left h12 (by positivity)
          _ = Real.sqrt (Real.pi / b) * Real.exp (-b * a ^ 2) := mul_one _)
  rw [integral_integral_swap hfub_a]
  have hinner_a (z : ℂ) :
      (∫ a : ℝ, Complex.exp (-(b : ℂ) * (a : ℂ) ^ 2 - I * (p₀ : ℂ) * (a : ℂ)) *
        ((Real.sqrt (Real.pi / b) : ℂ) * Complex.exp (-(z.re : ℂ)) *
          Complex.exp (-(((z.re - E₀) ^ 2 / (4 * b) : ℝ) : ℂ)) * Complex.exp (I * (a : ℂ) * (z.im : ℂ)))) =
      ((Real.pi / b : ℝ) : ℂ) * ((Real.exp (-z.re) * Real.exp (-(z.re - E₀) ^ 2 / (4 * b)) *
        Real.exp (-(z.im - p₀) ^ 2 / (4 * b)) : ℝ) : ℂ) := by
    have hrew (a : ℝ) : Complex.exp (-(b : ℂ) * (a : ℂ) ^ 2 - I * (p₀ : ℂ) * (a : ℂ)) *
        ((Real.sqrt (Real.pi / b) : ℂ) * Complex.exp (-(z.re : ℂ)) *
          Complex.exp (-(((z.re - E₀) ^ 2 / (4 * b) : ℝ) : ℂ)) * Complex.exp (I * (a : ℂ) * (z.im : ℂ))) =
        (Complex.exp (I * ((z.im - p₀ : ℝ) : ℂ) * (a : ℂ)) * Complex.exp (-(b : ℂ) * (a : ℂ) ^ 2)) *
        ((Real.sqrt (Real.pi / b) : ℂ) * Complex.exp (-(z.re : ℂ)) *
          Complex.exp (-(((z.re - E₀) ^ 2 / (4 * b) : ℝ) : ℂ))) := by
      have heq : Complex.exp (-(b : ℂ) * (a : ℂ) ^ 2 - I * (p₀ : ℂ) * (a : ℂ)) *
          Complex.exp (I * (a : ℂ) * (z.im : ℂ)) =
          Complex.exp (I * ((z.im - p₀ : ℝ) : ℂ) * (a : ℂ)) * Complex.exp (-(b : ℂ) * (a : ℂ) ^ 2) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination ((Real.sqrt (Real.pi / b) : ℂ) * Complex.exp (-(z.re : ℂ)) *
        Complex.exp (-(((z.re - E₀) ^ 2 / (4 * b) : ℝ) : ℂ))) * heq
    simp_rw [hrew]
    rw [integral_mul_const, fourierIntegral_gaussian (by simpa using hb) ((z.im - p₀ : ℝ) : ℂ)]
    have hsqrt : ((Real.pi : ℂ) / (b : ℂ)) ^ ((1 : ℂ) / 2) = (Real.sqrt (Real.pi / b) : ℂ) := by
      rw [← Complex.ofReal_div, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]; push_cast; rfl
    rw [hsqrt]
    have hsq : (Real.sqrt (Real.pi / b) : ℂ) * (Real.sqrt (Real.pi / b) : ℂ) = ((Real.pi / b : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_ofNat]
    have hsq' : (Real.sqrt (Real.pi / b) : ℂ) * (Real.sqrt (Real.pi / b) : ℂ) = (Real.pi : ℂ) / (b : ℂ) := by
      rw [hsq, Complex.ofReal_div]
    rw [show -((z.im : ℂ) - (p₀ : ℂ)) ^ 2 / (4 * (b : ℂ)) = -(((z.im : ℂ) - (p₀ : ℂ)) ^ 2 / (4 * (b : ℂ))) by ring,
      show -(((z.re : ℂ) - (E₀ : ℂ)) ^ 2) / (4 * (b : ℂ)) = -(((z.re : ℂ) - (E₀ : ℂ)) ^ 2 / (4 * (b : ℂ))) by ring]
    linear_combination (Complex.exp (-(z.re : ℂ)) * Complex.exp (-(((z.re : ℂ) - (E₀ : ℂ)) ^ 2 / (4 * (b : ℂ)))) *
      Complex.exp (-(((z.im : ℂ) - (p₀ : ℂ)) ^ 2 / (4 * (b : ℂ))))) * hsq'
  simp_rw [hinner_a]
  rw [integral_const_mul, integral_const_mul, Complex.ofReal_mul]
  congr 1
  have hint_r : Integrable (fun z : ℂ => Real.exp (-z.re) * Real.exp (-(z.re - E₀) ^ 2 / (4 * b)) *
      Real.exp (-(z.im - p₀) ^ 2 / (4 * b))) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (hae.mono fun z hz => by
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : Real.exp (-z.re) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h2 : Real.exp (-(z.re - E₀) ^ 2 / (4 * b)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
      have h3 : Real.exp (-(z.im - p₀) ^ 2 / (4 * b)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
      have h12 : Real.exp (-z.re) * Real.exp (-(z.re - E₀) ^ 2 / (4 * b)) ≤ 1 :=
        mul_le_one₀ h1 (Real.exp_pos _).le h2
      exact mul_le_one₀ h12 (Real.exp_pos _).le h3)
  exact Complex.ofRealCLM.integral_comp_comm hint_r

end ConeHarmonic

end

end SymmetryPhysics.QFT2D.Phi42D
