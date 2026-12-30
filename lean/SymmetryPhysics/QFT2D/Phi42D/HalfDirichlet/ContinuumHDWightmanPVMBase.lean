/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDOSRealTime
import SymmetryPhysics.Spacetime.Wigner.ISO2BochnerPolarization

/-!
# 2D Energy–Momentum Bochner Measures and Polarized Spectral Operators on `DirHDOSHilbertC`

Constructs the complex-indexed 2D Minkowski spacetime translation unitary group
`dirHDSpacetimeU hMB w = e^{i w.re H} U_{w.im}^ℂ` on `DirHDOSHilbertC`, its Bochner diagonal
spectral measures `dirHDDiagMeasure hMB u` on `ℂ` (identifying `z : ℂ` with `(E, p) = (z.re, z.im)`),
and the polarized self-adjoint contraction operators `dirHDSnagProj hMB s` commuting with all
spacetime translations.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open SymmetryPhysics.Spacetime.Wigner
open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

section PVMBase

variable {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
variable (hMB : DirichletHDMonotoneAndBounded m hm lam hlam)

/-- Complex-indexed 2D Minkowski spacetime translation unitary group
`U(w) = e^{i w.re H} U_{w.im}^ℂ` on `DirHDOSHilbertC`, so `U(-t + i a) = e^{-i t H} U_a^ℂ`. -/
def dirHDSpacetimeU (w : ℂ) :
    DirHDOSHilbertC m hm lam hlam hMB ≃ₗᵢ[ℂ] DirHDOSHilbertC m hm lam hlam hMB :=
  dirHDSpacetimeUnitaryC m hm lam hlam hMB (-w.re) w.im

lemma dirHDSpacetimeU_zero (u : DirHDOSHilbertC m hm lam hlam hMB) :
    dirHDSpacetimeU hMB 0 u = u := by
  simp only [dirHDSpacetimeU, dirHDSpacetimeUnitaryC, LinearIsometryEquiv.trans_apply,
    Complex.zero_re, neg_zero, Complex.zero_im]
  have h1 : dirHDSpaceUnitaryC m hm lam hlam hMB 0 u = u := by
    change dirHDSpaceCLMC m hm lam hlam hMB 0 u = u
    rw [dirHDSpaceCLMC, dirHDSpaceCLM_zero, HilbertComplexification.complexifyCLM_id]; rfl
  rw [h1]; exact (dirHDTransferSemigroupC m hm lam hlam hMB).unitaryOp_zero u

lemma dirHDSpacetimeU_add (w₁ w₂ : ℂ) (u : DirHDOSHilbertC m hm lam hlam hMB) :
    dirHDSpacetimeU hMB (w₁ + w₂) u = dirHDSpacetimeU hMB w₁ (dirHDSpacetimeU hMB w₂ u) := by
  simp only [dirHDSpacetimeU, Complex.add_re, Complex.add_im, neg_add]
  exact dirHDSpacetimeUnitaryC_add hMB (-w₁.re) w₁.im (-w₂.re) w₂.im u

lemma dirHDSpacetimeU_sub_inner (w₁ w₂ : ℂ) (u v : DirHDOSHilbertC m hm lam hlam hMB) :
    ⟪dirHDSpacetimeU hMB w₁ u, dirHDSpacetimeU hMB w₂ v⟫_ℂ =
      ⟪u, dirHDSpacetimeU hMB (w₂ - w₁) v⟫_ℂ := by
  have h1 := (dirHDSpacetimeU hMB (-w₁)).inner_map_map (dirHDSpacetimeU hMB w₁ u)
    (dirHDSpacetimeU hMB w₂ v)
  rw [← dirHDSpacetimeU_add hMB (-w₁) w₁, ← dirHDSpacetimeU_add hMB (-w₁) w₂,
    neg_add_cancel, dirHDSpacetimeU_zero, neg_add_eq_sub] at h1
  exact h1.symm

lemma dirHDSpacetimeU_strongContinuous (u : DirHDOSHilbertC m hm lam hlam hMB) :
    Continuous (fun w : ℂ => dirHDSpacetimeU hMB w u) := by
  rw [continuous_iff_continuousAt]; intro w₀; rw [Metric.continuousAt_iff]; intro ε hε
  have ht : Continuous (fun t : ℝ => dirHDTimeUnitaryC m hm lam hlam hMB (-t)
      (dirHDSpaceUnitaryC m hm lam hlam hMB w₀.im u)) :=
    (dirHDTimeUnitaryC_strong_continuous hMB _).comp continuous_neg
  have ha : Continuous (fun a : ℝ => dirHDSpaceUnitaryC m hm lam hlam hMB a u) :=
    dirHDSpaceUnitaryC_strong_continuous hMB u
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp (ht.continuousAt (x := w₀.re)) (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp (ha.continuousAt (x := w₀.im)) (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun w hw => ?_⟩
  rw [dist_eq_norm] at hw
  have hre : dist w.re w₀.re < δ₁ := by
    rw [Real.dist_eq]; exact ((Complex.abs_re_le_norm (w - w₀)).trans_lt hw).trans_le (min_le_left _ _)
  have him : dist w.im w₀.im < δ₂ := by
    rw [Real.dist_eq]; exact ((Complex.abs_im_le_norm (w - w₀)).trans_lt hw).trans_le (min_le_right _ _)
  let mid := dirHDTimeUnitaryC m hm lam hlam hMB (-w.re) (dirHDSpaceUnitaryC m hm lam hlam hMB w₀.im u)
  have hA : dist (dirHDSpacetimeU hMB w u) mid < ε / 2 := by
    simp only [dirHDSpacetimeU, dirHDSpacetimeUnitaryC, LinearIsometryEquiv.trans_apply, mid]
    rw [dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm]; exact h2 him
  have hB : dist mid (dirHDSpacetimeU hMB w₀ u) < ε / 2 := h1 hre
  linarith [dist_triangle (dirHDSpacetimeU hMB w u) mid (dirHDSpacetimeU hMB w₀ u)]

private lemma dirHDSpacetimeU_isPosDef (u : DirHDOSHilbertC m hm lam hlam hMB) :
    IsPosDefComplex (fun w : ℂ => ⟪u, dirHDSpacetimeU hMB w u⟫_ℂ) := by
  intro n w c
  let v : DirHDOSHilbertC m hm lam hlam hMB := ∑ i : Fin n, c i • dirHDSpacetimeU hMB (w i) u
  have hsum : (∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * ⟪u, dirHDSpacetimeU hMB (w j - w i) u⟫_ℂ) =
      ⟪v, v⟫_ℂ := by
    dsimp only [v]; rw [sum_inner]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right, dirHDSpacetimeU_sub_inner]; simp only [RCLike.star_def]; ring
  rw [hsum, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
  exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact sq_nonneg _⟩

/-- Diagonal 2D energy–momentum Bochner spectral measure `μ_u` on `ℂ` (`z.re = E`, `z.im = p`)
satisfying `⟪u, e^{i w.re H} U_{w.im}^ℂ u⟫_ℂ = ∫ z, exp(i (w.re z.re + w.im z.im)) ∂μ_u`. -/
def dirHDDiagMeasure (u : DirHDOSHilbertC m hm lam hlam hMB) : Measure ℂ :=
  (bochner_complex ((innerSL ℂ u).continuous.comp (dirHDSpacetimeU_strongContinuous hMB u))
    (dirHDSpacetimeU_isPosDef hMB u)).choose

instance dirHDDiagMeasure_isFinite (u : DirHDOSHilbertC m hm lam hlam hMB) :
    IsFiniteMeasure (dirHDDiagMeasure hMB u) :=
  (bochner_complex ((innerSL ℂ u).continuous.comp (dirHDSpacetimeU_strongContinuous hMB u))
    (dirHDSpacetimeU_isPosDef hMB u)).choose_spec.1.1

theorem dirHDDiagMeasure_fourier (u : DirHDOSHilbertC m hm lam hlam hMB) (w : ℂ) :
    ⟪u, dirHDSpacetimeU hMB w u⟫_ℂ =
      ∫ z : ℂ, Complex.exp (I * (((starRingEnd ℂ w * z).re : ℝ) : ℂ)) ∂(dirHDDiagMeasure hMB u) :=
  (bochner_complex ((innerSL ℂ u).continuous.comp (dirHDSpacetimeU_strongContinuous hMB u))
    (dirHDSpacetimeU_isPosDef hMB u)).choose_spec.1.2 w

theorem dirHDDiagMeasure_univ_real (u : DirHDOSHilbertC m hm lam hlam hMB) :
    (dirHDDiagMeasure hMB u).real Set.univ = ‖u‖ ^ 2 := by
  have h0 := dirHDDiagMeasure_fourier hMB u 0
  rw [dirHDSpacetimeU_zero, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] at h0
  simp only [map_zero, zero_mul, Complex.zero_re, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    integral_const, Complex.real_smul, mul_one] at h0
  have hre := congr_arg Complex.re h0
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
  simpa using hre.symm

lemma dirHDDiagMeasure_smul (c : ℂ) (u : DirHDOSHilbertC m hm lam hlam hMB) :
    dirHDDiagMeasure hMB (c • u) = ENNReal.ofReal (‖c‖ ^ 2) • dirHDDiagMeasure hMB u := by
  have : IsFiniteMeasure (ENNReal.ofReal (‖c‖ ^ 2) • dirHDDiagMeasure hMB u) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  refine measure_eq_of_complexFourier_eq fun w => ?_
  rw [← dirHDDiagMeasure_fourier hMB (c • u) w, map_smul, inner_smul_left, inner_smul_right,
    integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul,
    ← dirHDDiagMeasure_fourier hMB u w, ← mul_assoc, RCLike.conj_mul, Complex.ofReal_pow]; rfl

lemma dirHDDiagMeasure_spacetimeU (w₀ : ℂ) (u : DirHDOSHilbertC m hm lam hlam hMB) :
    dirHDDiagMeasure hMB (dirHDSpacetimeU hMB w₀ u) = dirHDDiagMeasure hMB u := by
  refine measure_eq_of_complexFourier_eq fun w => ?_
  rw [← dirHDDiagMeasure_fourier hMB _ w, ← dirHDDiagMeasure_fourier hMB u w,
    ← dirHDSpacetimeU_add, dirHDSpacetimeU_sub_inner, add_sub_cancel_right]

/-- Complex sesquilinear polarization of `dirHDDiagMeasure`. -/
def dirHDPolarForm (s : Set ℂ) (u v : DirHDOSHilbertC m hm lam hlam hMB) : ℂ :=
  (1 / 4 : ℂ) * ((((dirHDDiagMeasure hMB (u + v)).real s : ℝ) : ℂ) -
    (((dirHDDiagMeasure hMB (u - v)).real s : ℝ) : ℂ) -
    I * ((((dirHDDiagMeasure hMB (u + I • v)).real s : ℝ) : ℂ) -
      (((dirHDDiagMeasure hMB (u - I • v)).real s : ℝ) : ℂ)))

private lemma dirHDDiagMeasure_real_smul (s : Set ℂ) (c : ℂ) (u : DirHDOSHilbertC m hm lam hlam hMB) :
    (dirHDDiagMeasure hMB (c • u)).real s = ‖c‖ ^ 2 * (dirHDDiagMeasure hMB u).real s := by
  rw [dirHDDiagMeasure_smul, Measure.real, Measure.smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]; rfl

lemma dirHDPolarForm_self (s : Set ℂ) (u : DirHDOSHilbertC m hm lam hlam hMB) :
    dirHDPolarForm hMB s u u = (((dirHDDiagMeasure hMB u).real s : ℝ) : ℂ) := by
  dsimp only [dirHDPolarForm]
  have h1 : u + u = (2 : ℂ) • u := by rw [two_smul]
  have h2 : u - u = (0 : ℂ) • u := by simp
  have h3 : u + I • u = (1 + I) • u := by rw [add_smul, one_smul]
  have h4 : u - I • u = (1 - I) • u := by rw [sub_smul, one_smul]
  rw [h1, h2, h3, h4, dirHDDiagMeasure_real_smul, dirHDDiagMeasure_real_smul,
    dirHDDiagMeasure_real_smul, dirHDDiagMeasure_real_smul]
  have hn1 : ‖(1 : ℂ) + I‖ ^ 2 = 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
  have hn2 : ‖(1 : ℂ) - I‖ ^ 2 = 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
  rw [hn1, hn2]; norm_num; ring

lemma dirHDPolarForm_hermitian (s : Set ℂ) (u v : DirHDOSHilbertC m hm lam hlam hMB) :
    dirHDPolarForm hMB s v u = star (dirHDPolarForm hMB s u v) := by
  dsimp only [dirHDPolarForm]
  have h1 : v + u = u + v := add_comm _ _
  have h2 : v - u = (-1 : ℂ) • (u - v) := by simp [sub_eq_add_neg, add_comm]
  have h3 : v + I • u = I • (u - I • v) := by
    rw [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm]
  have h4 : v - I • u = (-I) • (u + I • v) := by
    rw [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul, sub_eq_add_neg, add_comm]
  rw [h1, h2, h3, h4, dirHDDiagMeasure_real_smul, dirHDDiagMeasure_real_smul, dirHDDiagMeasure_real_smul]
  simp [Complex.conj_I, Complex.conj_ofReal]; ring

private lemma dirHDDiagMeasure_diff_add (u v₁ v₂ : DirHDOSHilbertC m hm lam hlam hMB) :
    dirHDDiagMeasure hMB (u + (v₁ + v₂)) + dirHDDiagMeasure hMB (u - v₁) + dirHDDiagMeasure hMB (u - v₂) =
      dirHDDiagMeasure hMB (u - (v₁ + v₂)) + dirHDDiagMeasure hMB (u + v₁) + dirHDDiagMeasure hMB (u + v₂) := by
  refine measure_eq_of_complexFourier_eq fun w => ?_
  have hi (x : DirHDOSHilbertC m hm lam hlam hMB) := integrable_cexp_complex w (dirHDDiagMeasure hMB x)
  rw [integral_add_measure ((hi _).add_measure (hi _)) (hi _), integral_add_measure (hi _) (hi _),
    integral_add_measure ((hi _).add_measure (hi _)) (hi _), integral_add_measure (hi _) (hi _)]
  simp_rw [← dirHDDiagMeasure_fourier hMB _ w]
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]; ring

private lemma dirHDDiagMeasure_diff_real_smul (u v : DirHDOSHilbertC m hm lam hlam hMB) {r : ℝ} (hr : 0 ≤ r) :
    dirHDDiagMeasure hMB (u + (r : ℂ) • v) + ENNReal.ofReal r • dirHDDiagMeasure hMB (u - v) =
      dirHDDiagMeasure hMB (u - (r : ℂ) • v) + ENNReal.ofReal r • dirHDDiagMeasure hMB (u + v) := by
  have : IsFiniteMeasure (ENNReal.ofReal r • dirHDDiagMeasure hMB (u - v)) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have : IsFiniteMeasure (ENNReal.ofReal r • dirHDDiagMeasure hMB (u + v)) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  refine measure_eq_of_complexFourier_eq fun w => ?_
  have hi (x : DirHDOSHilbertC m hm lam hlam hMB) := integrable_cexp_complex w (dirHDDiagMeasure hMB x)
  rw [integral_add_measure (hi _) ((hi _).smul_measure ENNReal.ofReal_ne_top),
    integral_add_measure (hi _) ((hi _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hr, Complex.real_smul, Complex.real_smul]
  simp_rw [← dirHDDiagMeasure_fourier hMB _ w]
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]; ring

private lemma dirHDPolarForm_add_right (s : Set ℂ) (u v₁ v₂ : DirHDOSHilbertC m hm lam hlam hMB) :
    dirHDPolarForm hMB s u (v₁ + v₂) = dirHDPolarForm hMB s u v₁ + dirHDPolarForm hMB s u v₂ := by
  have hreal (x₁ x₂ : DirHDOSHilbertC m hm lam hlam hMB) :
      (dirHDDiagMeasure hMB (u + (x₁ + x₂))).real s - (dirHDDiagMeasure hMB (u - (x₁ + x₂))).real s =
        ((dirHDDiagMeasure hMB (u + x₁)).real s - (dirHDDiagMeasure hMB (u - x₁)).real s) +
        ((dirHDDiagMeasure hMB (u + x₂)).real s - (dirHDDiagMeasure hMB (u - x₂)).real s) := by
    have hm := congr_arg (fun ν : Measure ℂ => ν.real s) (dirHDDiagMeasure_diff_add hMB u x₁ x₂)
    simp only [Measure.real, Measure.coe_add, Pi.add_apply,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
        (measure_ne_top _ _)] at hm
    simp only [Measure.real]; linarith
  have hR : (((dirHDDiagMeasure hMB (u + (v₁ + v₂))).real s : ℝ) : ℂ) -
      (((dirHDDiagMeasure hMB (u - (v₁ + v₂))).real s : ℝ) : ℂ) =
      ((((dirHDDiagMeasure hMB (u + v₁)).real s : ℝ) : ℂ) - (((dirHDDiagMeasure hMB (u - v₁)).real s : ℝ) : ℂ)) +
      ((((dirHDDiagMeasure hMB (u + v₂)).real s : ℝ) : ℂ) - (((dirHDDiagMeasure hMB (u - v₂)).real s : ℝ) : ℂ)) := by
    exact_mod_cast hreal v₁ v₂
  have hI : (((dirHDDiagMeasure hMB (u + I • (v₁ + v₂))).real s : ℝ) : ℂ) -
      (((dirHDDiagMeasure hMB (u - I • (v₁ + v₂))).real s : ℝ) : ℂ) =
      ((((dirHDDiagMeasure hMB (u + I • v₁)).real s : ℝ) : ℂ) - (((dirHDDiagMeasure hMB (u - I • v₁)).real s : ℝ) : ℂ)) +
      ((((dirHDDiagMeasure hMB (u + I • v₂)).real s : ℝ) : ℂ) - (((dirHDDiagMeasure hMB (u - I • v₂)).real s : ℝ) : ℂ)) := by
    rw [smul_add]; exact_mod_cast hreal (I • v₁) (I • v₂)
  dsimp only [dirHDPolarForm]; rw [hR, hI]; ring

private lemma dirHDPolarForm_smul_right (s : Set ℂ) (u v : DirHDOSHilbertC m hm lam hlam hMB) (c : ℂ) :
    dirHDPolarForm hMB s u (c • v) = c * dirHDPolarForm hMB s u v := by
  have hneg (x : DirHDOSHilbertC m hm lam hlam hMB) : dirHDPolarForm hMB s u (-x) = -dirHDPolarForm hMB s u x := by
    dsimp only [dirHDPolarForm]; rw [smul_neg, sub_neg_eq_add, sub_neg_eq_add, ← sub_eq_add_neg, ← sub_eq_add_neg]; ring
  have hI (x : DirHDOSHilbertC m hm lam hlam hMB) : dirHDPolarForm hMB s u (I • x) = I * dirHDPolarForm hMB s u x := by
    dsimp only [dirHDPolarForm]; rw [smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, ← sub_eq_add_neg]
    ring_nf; rw [Complex.I_sq]; ring
  have hreal (x : DirHDOSHilbertC m hm lam hlam hMB) (r : ℝ) :
      dirHDPolarForm hMB s u ((r : ℂ) • x) = (r : ℂ) * dirHDPolarForm hMB s u x := by
    have hnn {t : ℝ} (ht : 0 ≤ t) : dirHDPolarForm hMB s u ((t : ℂ) • x) = (t : ℂ) * dirHDPolarForm hMB s u x := by
      have hd (y : DirHDOSHilbertC m hm lam hlam hMB) :
          (dirHDDiagMeasure hMB (u + (t : ℂ) • y)).real s - (dirHDDiagMeasure hMB (u - (t : ℂ) • y)).real s =
            t * ((dirHDDiagMeasure hMB (u + y)).real s - (dirHDDiagMeasure hMB (u - y)).real s) := by
        have hm := congr_arg (fun ν : Measure ℂ => ν.real s) (dirHDDiagMeasure_diff_real_smul hMB u y ht)
        simp only [Measure.real, Measure.coe_add, Measure.smul_apply, Pi.add_apply, smul_eq_mul,
          ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
          ENNReal.toReal_mul, ENNReal.toReal_ofReal ht] at hm
        simp only [Measure.real]; linarith
      have hR : (((dirHDDiagMeasure hMB (u + (t : ℂ) • x)).real s : ℝ) : ℂ) -
          (((dirHDDiagMeasure hMB (u - (t : ℂ) • x)).real s : ℝ) : ℂ) =
          (t : ℂ) * ((((dirHDDiagMeasure hMB (u + x)).real s : ℝ) : ℂ) -
            (((dirHDDiagMeasure hMB (u - x)).real s : ℝ) : ℂ)) := by exact_mod_cast hd x
      have hIc : (((dirHDDiagMeasure hMB (u + I • ((t : ℂ) • x))).real s : ℝ) : ℂ) -
          (((dirHDDiagMeasure hMB (u - I • ((t : ℂ) • x))).real s : ℝ) : ℂ) =
          (t : ℂ) * ((((dirHDDiagMeasure hMB (u + I • x)).real s : ℝ) : ℂ) -
            (((dirHDDiagMeasure hMB (u - I • x)).real s : ℝ) : ℂ)) := by
        rw [smul_comm]; exact_mod_cast hd (I • x)
      dsimp only [dirHDPolarForm]; rw [hR, hIc]; ring
    rcases le_total 0 r with hr | hr
    · exact hnn hr
    · have h := hnn (neg_nonneg.mpr hr); rw [Complex.ofReal_neg, neg_smul, hneg] at h
      simpa [neg_mul] using congr_arg Neg.neg h
  have hc : c = (c.re : ℂ) + (c.im : ℂ) * I := (Complex.re_add_im c).symm
  conv_lhs => rw [hc, add_smul, mul_smul]
  rw [dirHDPolarForm_add_right, hreal, hreal, hI]
  conv_rhs => rw [hc]
  ring

private lemma dirHDPolarForm_norm_le (s : Set ℂ) (u v : DirHDOSHilbertC m hm lam hlam hMB) :
    ‖dirHDPolarForm hMB s u v‖ ≤ ‖u‖ * ‖v‖ := by
  have hreal_nn (x : DirHDOSHilbertC m hm lam hlam hMB) : 0 ≤ (dirHDDiagMeasure hMB x).real s :=
    ENNReal.toReal_nonneg
  have hcs (x y : DirHDOSHilbertC m hm lam hlam hMB) :
      ‖dirHDPolarForm hMB s x y‖ ^ 2 ≤ (dirHDDiagMeasure hMB x).real s * (dirHDDiagMeasure hMB y).real s := by
    by_cases h0 : dirHDPolarForm hMB s x y = 0
    · rw [h0, norm_zero, zero_pow two_ne_zero]; exact mul_nonneg (hreal_nn x) (hreal_nn y)
    · set B := dirHDPolarForm hMB s x y
      set α : ℂ := star B / (‖B‖ : ℂ)
      have hα_norm : ‖α‖ = 1 := by
        rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_pos_iff.mpr h0).ne']
      have hα_mul : α * B = (‖B‖ : ℂ) := by
        dsimp only [α]; rw [div_mul_eq_mul_div, Complex.star_def, RCLike.conj_mul, sq]
        exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr h0).ne')
      have hquad (t : ℝ) : 0 ≤ (dirHDDiagMeasure hMB y).real s * (t * t) +
          (2 * ‖B‖) * t + (dirHDDiagMeasure hMB x).real s := by
        have hpos : 0 ≤ (dirHDPolarForm hMB s (x + ((t : ℂ) * α) • y) (x + ((t : ℂ) * α) • y)).re := by
          rw [dirHDPolarForm_self, Complex.ofReal_re]; exact hreal_nn _
        have hadd_left (a b c : DirHDOSHilbertC m hm lam hlam hMB) :
            dirHDPolarForm hMB s (a + b) c = dirHDPolarForm hMB s a c + dirHDPolarForm hMB s b c := by
          rw [dirHDPolarForm_hermitian, dirHDPolarForm_add_right, star_add,
            ← dirHDPolarForm_hermitian, ← dirHDPolarForm_hermitian]
        have hsmul_left (a b : DirHDOSHilbertC m hm lam hlam hMB) (z : ℂ) :
            dirHDPolarForm hMB s (z • a) b = star z * dirHDPolarForm hMB s a b := by
          rw [dirHDPolarForm_hermitian, dirHDPolarForm_smul_right, star_mul', ← dirHDPolarForm_hermitian]
        rw [hadd_left, dirHDPolarForm_add_right, dirHDPolarForm_add_right, dirHDPolarForm_smul_right,
          hsmul_left, hsmul_left, dirHDPolarForm_smul_right, dirHDPolarForm_self, dirHDPolarForm_self,
          dirHDPolarForm_hermitian hMB s x y] at hpos
        change 0 ≤ (((dirHDDiagMeasure hMB x).real s : ℝ) + ((t : ℂ) * α) * B +
          (star ((t : ℂ) * α) * star B + star ((t : ℂ) * α) * (((t : ℂ) * α) *
            ((dirHDDiagMeasure hMB y).real s : ℝ)))).re at hpos
        have h1 : ((t : ℂ) * α) * B = ((t * ‖B‖ : ℝ) : ℂ) := by
          rw [mul_assoc, hα_mul, Complex.ofReal_mul]
        have h2 : star ((t : ℂ) * α) * star B = ((t * ‖B‖ : ℝ) : ℂ) := by
          rw [← star_mul', h1, Complex.star_def, Complex.conj_ofReal]
        have h3 : star ((t : ℂ) * α) * ((t : ℂ) * α) = ((t ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, RCLike.conj_mul, norm_mul, Complex.norm_real, hα_norm, mul_one,
            Real.norm_eq_abs, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, sq_abs]
        rw [h1, h2, ← mul_assoc, h3] at hpos
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at hpos
        linarith
      have hdisc := discrim_le_zero hquad
      unfold discrim at hdisc; nlinarith
  have hle : (dirHDDiagMeasure hMB u).real s * (dirHDDiagMeasure hMB v).real s ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul ((measureReal_mono (Set.subset_univ s)).trans_eq (dirHDDiagMeasure_univ_real hMB u))
      ((measureReal_mono (Set.subset_univ s)).trans_eq (dirHDDiagMeasure_univ_real hMB v))
      (hreal_nn v) (sq_nonneg _)
  nlinarith [norm_nonneg (dirHDPolarForm hMB s u v), mul_nonneg (norm_nonneg u) (norm_nonneg v), hcs u v]

/-- Polarized self-adjoint contraction operator `dirHDSnagProj hMB s` on `DirHDOSHilbertC`. -/
def dirHDSnagProj (s : Set ℂ) :
    DirHDOSHilbertC m hm lam hlam hMB →L[ℂ] DirHDOSHilbertC m hm lam hlam hMB :=
  let dualMap (v : DirHDOSHilbertC m hm lam hlam hMB) :
      StrongDual ℂ (DirHDOSHilbertC m hm lam hlam hMB) :=
    LinearMap.mkContinuous
      { toFun := fun u => star (dirHDPolarForm hMB s u v)
        map_add' := fun u₁ u₂ => by
          rw [← dirHDPolarForm_hermitian, dirHDPolarForm_add_right,
            dirHDPolarForm_hermitian hMB s v u₁, dirHDPolarForm_hermitian hMB s v u₂,
            star_star, star_star]
        map_smul' := fun c u => by
          simp only [RingHom.id_apply, smul_eq_mul]
          rw [← dirHDPolarForm_hermitian, dirHDPolarForm_smul_right,
            dirHDPolarForm_hermitian hMB s v u, star_star] }
      ‖v‖ fun u => by
        change ‖star (dirHDPolarForm hMB s u v)‖ ≤ ‖v‖ * ‖u‖
        rw [norm_star, mul_comm]; exact dirHDPolarForm_norm_le hMB s u v
  have hinner (u v : DirHDOSHilbertC m hm lam hlam hMB) :
      ⟪u, (InnerProductSpace.toDual ℂ (DirHDOSHilbertC m hm lam hlam hMB)).symm (dualMap v)⟫_ℂ =
        dirHDPolarForm hMB s u v := by
    rw [← inner_conj_symm]
    change starRingEnd ℂ ((InnerProductSpace.toDual ℂ _) ((InnerProductSpace.toDual ℂ _).symm (dualMap v)) u) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    change star (star (dirHDPolarForm hMB s u v)) = _; exact star_star _
  LinearMap.mkContinuous
    { toFun := fun v => (InnerProductSpace.toDual ℂ (DirHDOSHilbertC m hm lam hlam hMB)).symm (dualMap v)
      map_add' := fun v₁ v₂ => by
        refine ext_inner_left ℂ fun u => ?_
        rw [inner_add_right, hinner, hinner, hinner]
        exact dirHDPolarForm_add_right hMB s u v₁ v₂
      map_smul' := fun c v => by
        refine ext_inner_left ℂ fun u => ?_
        simp only [RingHom.id_apply]; rw [inner_smul_right, hinner, hinner]
        exact dirHDPolarForm_smul_right hMB s u v c }
    1 fun v => by
      rw [one_mul]; change ‖(InnerProductSpace.toDual ℂ _).symm (dualMap v)‖ ≤ ‖v‖
      rw [LinearIsometryEquiv.norm_map]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun u => by
        change ‖star (dirHDPolarForm hMB s u v)‖ ≤ ‖v‖ * ‖u‖
        rw [norm_star, mul_comm]; exact dirHDPolarForm_norm_le hMB s u v

lemma inner_dirHDSnagProj (s : Set ℂ) (u v : DirHDOSHilbertC m hm lam hlam hMB) :
    ⟪u, dirHDSnagProj hMB s v⟫_ℂ = dirHDPolarForm hMB s u v := by
  rw [← inner_conj_symm]
  change starRingEnd ℂ ((InnerProductSpace.toDual ℂ _) (dirHDSnagProj hMB s v) u) = _
  dsimp only [dirHDSnagProj, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [LinearIsometryEquiv.apply_symm_apply]
  dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact star_star _

lemma dirHDSnagProj_selfAdj (s : Set ℂ) :
    ContinuousLinearMap.adjoint (dirHDSnagProj hMB s) = dirHDSnagProj hMB s := by
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, inner_dirHDSnagProj, inner_dirHDSnagProj]
  exact (dirHDPolarForm_hermitian hMB s v u).symm

lemma dirHDSnagProj_comm_spacetimeU (s : Set ℂ) (w : ℂ) :
    dirHDSnagProj hMB s ∘L (dirHDSpacetimeU hMB w).toLinearIsometry.toContinuousLinearMap =
      (dirHDSpacetimeU hMB w).toLinearIsometry.toContinuousLinearMap ∘L dirHDSnagProj hMB s := by
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => ?_
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  have h1 : ⟪u, dirHDSpacetimeU hMB w (dirHDSnagProj hMB s v)⟫_ℂ =
      ⟪dirHDSpacetimeU hMB (-w) u, dirHDSnagProj hMB s v⟫_ℂ := by
    have h := (dirHDSpacetimeU hMB (-w)).inner_map_map u (dirHDSpacetimeU hMB w (dirHDSnagProj hMB s v))
    rw [← dirHDSpacetimeU_add, neg_add_cancel, dirHDSpacetimeU_zero] at h; exact h.symm
  rw [h1, inner_dirHDSnagProj, inner_dirHDSnagProj]
  dsimp only [dirHDPolarForm]
  have hshift (c : ℂ) : dirHDDiagMeasure hMB (u + c • dirHDSpacetimeU hMB w v) =
      dirHDDiagMeasure hMB (dirHDSpacetimeU hMB (-w) u + c • v) := by
    rw [← dirHDDiagMeasure_spacetimeU hMB (-w) (u + c • dirHDSpacetimeU hMB w v),
      map_add, map_smul, ← dirHDSpacetimeU_add, neg_add_cancel, dirHDSpacetimeU_zero]
  have hsub (c : ℂ) : dirHDDiagMeasure hMB (u - c • dirHDSpacetimeU hMB w v) =
      dirHDDiagMeasure hMB (dirHDSpacetimeU hMB (-w) u - c • v) := by
    simpa [sub_eq_add_neg, neg_smul] using hshift (-c)
  have h1' := hshift 1; have h2' := hsub 1; have h3' := hshift I; have h4' := hsub I
  simp only [one_smul] at h1' h2'
  rw [h1', h2', h3', h4']

end PVMBase

end

end SymmetryPhysics.QFT2D.Phi42D
