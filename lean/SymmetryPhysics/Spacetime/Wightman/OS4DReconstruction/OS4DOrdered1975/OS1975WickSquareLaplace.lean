/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975.OS1975WickSquareProp
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Spatial Laplace–Fourier Representation of the 4D Heat-Kernel Propagator

Proves `heatKernelProp4D_eq_laplace`: for every mass `m > 0` and Euclidean displacement
`z : Momentum` with nonzero Euclidean time `z 0 ≠ 0`, the heat-kernel propagator
`heatKernelProp4D m z` equals the spatial Laplace–Fourier integral over the 3D relativistic
on-shell measure `onShellMeasure m`:

`heatKernelProp4D m z = (2 π)⁻³ ∫_{ℝ³} exp(-ω_m(p⃗) |z⁰| + i p⃗ · z⃗) dμ_m(p⃗)`.

The proof combines the Glasher / Cauchy–Schlömilch 1D proper-time identity with the 3D complex
Gaussian Fourier transform and Fubini's theorem.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical NNReal ENNReal

noncomputable section

/-- Glasher / Cauchy–Schlömilch identity:
`∫_{0}^{∞} exp(-(ω u - a / u)²) du = √π / (2 ω)` for all `ω > 0, a > 0`. -/
private lemma integral_exp_glasher {ω a : ℝ} (hω : 0 < ω) (ha : 0 < a) :
    (∫ u in Set.Ioi (0 : ℝ), Real.exp (-((ω * u - a / u) ^ 2))) = Real.sqrt Real.pi / (2 * ω) := by
  let ψ : ℝ → ℝ := fun u => ω * u - a / u
  have hψ_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt ψ (ω + a / u ^ 2) (Set.Ioi 0) u := fun u hu => by
    have hu' : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
    have h1 : HasDerivAt (fun x : ℝ => ω * x - a * x⁻¹) (ω * 1 - a * -(u ^ 2)⁻¹) u :=
      ((hasDerivAt_id u).const_mul ω).sub ((hasDerivAt_inv hu').const_mul a)
    have heq : ψ = fun x => ω * x - a * x⁻¹ := funext fun x => by dsimp only [ψ]; ring
    rw [heq]; refine h1.hasDerivWithinAt.congr_deriv ?_; field_simp [hu']; ring
  have hψ_inj : Set.InjOn ψ (Set.Ioi 0) := fun u₁ hu₁ u₂ hu₂ h => by
    have h1 : 0 < u₁ := Set.mem_Ioi.mp hu₁
    have h2 : 0 < u₂ := Set.mem_Ioi.mp hu₂
    dsimp only [ψ] at h
    have hm : (u₁ - u₂) * (ω * u₁ * u₂ + a) = 0 := by
      have := congrArg (· * (u₁ * u₂)) h
      field_simp [h1.ne', h2.ne'] at this
      linarith
    have hpos : 0 < ω * u₁ * u₂ + a := by positivity
    linarith [(mul_eq_zero.mp hm).resolve_right hpos.ne']
  have hψ_img : ψ '' Set.Ioi (0 : ℝ) = Set.univ := by
    ext y; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_univ, iff_true]
    let d : ℝ := Real.sqrt (y ^ 2 + 4 * ω * a)
    have hd_gt : |y| < d := by
      have hsq : |y| ^ 2 < y ^ 2 + 4 * ω * a := by rw [sq_abs]; linarith [mul_pos hω ha]
      exact (Real.lt_sqrt (abs_nonneg y)).mpr hsq
    have hu_pos : 0 < (y + d) / (2 * ω) := by
      have hlt1 := (abs_lt.mp hd_gt).1
      have hnum : 0 < y + d := by linarith
      positivity
    refine ⟨(y + d) / (2 * ω), hu_pos, ?_⟩
    dsimp only [ψ]
    have hd2 : d ^ 2 = y ^ 2 + 4 * ω * a := Real.sq_sqrt (by positivity)
    field_simp [hω.ne', (show y + d ≠ 0 by linarith [(abs_lt.mp hd_gt).1])]
    nlinarith [hd2]
  have hgauss : (∫ u in Set.Ioi (0 : ℝ), (ω + a / u ^ 2) * Real.exp (-(ψ u) ^ 2)) = Real.sqrt Real.pi := by
    have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hψ_deriv hψ_inj
      (fun y : ℝ => Real.exp (-y ^ 2))
    rw [hψ_img, MeasureTheory.setIntegral_univ] at hchg
    have hval : (∫ y : ℝ, Real.exp (-y ^ 2)) = Real.sqrt Real.pi := by
      simpa using integral_gaussian (1 : ℝ)
    rw [hval] at hchg
    rw [hchg]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    rw [smul_eq_mul, abs_of_pos (by positivity)]
  let φ : ℝ → ℝ := fun u => a / (ω * u)
  have hφ_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (-a / (ω * u ^ 2)) (Set.Ioi 0) u := fun u hu => by
    have hu' : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
    have h1 : HasDerivAt (fun x : ℝ => (a / ω) * x⁻¹) ((a / ω) * -(u ^ 2)⁻¹) u :=
      (hasDerivAt_inv hu').const_mul (a / ω)
    have heq : φ = fun x => (a / ω) * x⁻¹ := funext fun x => by dsimp only [φ]; ring
    rw [heq]; refine h1.hasDerivWithinAt.congr_deriv ?_; field_simp [hω.ne', hu']
  have hφ_inj : Set.InjOn φ (Set.Ioi 0) := fun u₁ hu₁ u₂ hu₂ h => by
    have h1 : 0 < u₁ := Set.mem_Ioi.mp hu₁; have h2 : 0 < u₂ := Set.mem_Ioi.mp hu₂
    dsimp only [φ] at h; rw [div_eq_div_iff (by positivity) (by positivity)] at h
    have hprod : (a * ω) * u₂ = (a * ω) * u₁ := by linarith
    exact (mul_left_cancel₀ (mul_pos ha hω).ne' hprod).symm
  have hφ_img : φ '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext v; simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; dsimp only [φ]; positivity
    · intro hv; refine ⟨a / (ω * v), by positivity, ?_⟩; dsimp only [φ]; field_simp [hω.ne', ha.ne', hv.ne']
  have hinv_eq : (∫ u in Set.Ioi (0 : ℝ), ω * Real.exp (-(ψ u) ^ 2)) =
      ∫ u in Set.Ioi (0 : ℝ), (a / u ^ 2) * Real.exp (-(ψ u) ^ 2) := by
    have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj
      (fun u : ℝ => ω * Real.exp (-(ψ u) ^ 2))
    rw [hφ_img] at hchg; rw [hchg]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    rw [smul_eq_mul, abs_div, abs_neg, abs_of_pos ha, abs_of_pos (by positivity)]
    have hψφ : (ψ (φ u)) ^ 2 = (ψ u) ^ 2 := by
      have hneg : ψ (φ u) = -ψ u := by
        dsimp only [ψ, φ]; field_simp [hω.ne', ha.ne', hu_pos.ne']; ring
      rw [hneg, neg_sq]
    rw [hψφ]; field_simp [hω.ne', hu_pos.ne']
  have hint_tot : IntegrableOn (fun u : ℝ => (ω + a / u ^ 2) * Real.exp (-(ψ u) ^ 2)) (Set.Ioi 0) volume := by
    have hchg := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi hψ_deriv hψ_inj (g := fun y : ℝ => Real.exp (-y ^ 2))).mp
      (by rw [hψ_img, integrableOn_univ]; exact integrable_exp_neg_mul_sq zero_lt_one |>.congr (ae_of_all _ fun y => by simp))
    refine hchg.congr_fun (fun u hu => ?_) measurableSet_Ioi
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    dsimp only; rw [smul_eq_mul, abs_of_pos (by positivity)]
  have hint1 : IntegrableOn (fun u : ℝ => ω * Real.exp (-(ψ u) ^ 2)) (Set.Ioi 0) volume := by
    refine hint_tot.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
    · refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
      have hu' : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
      dsimp only [ψ]; fun_prop (disch := assumption)
    · have hu_pos : 0 < u := Set.mem_Ioi.mp hu
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (by linarith [div_nonneg ha.le (sq_nonneg u)]) (Real.exp_pos _).le
  have hint2 : IntegrableOn (fun u : ℝ => (a / u ^ 2) * Real.exp (-(ψ u) ^ 2)) (Set.Ioi 0) volume := by
    refine hint_tot.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
    · refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
      have hu' : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
      have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu'
      dsimp only [ψ]; fun_prop (disch := assumption)
    · have hu_pos : 0 < u := Set.mem_Ioi.mp hu
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hadd : (∫ u in Set.Ioi (0 : ℝ), (ω + a / u ^ 2) * Real.exp (-(ψ u) ^ 2)) =
      2 * (ω * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(ψ u) ^ 2)) := by
    have hsplit : (fun u : ℝ => (ω + a / u ^ 2) * Real.exp (-(ψ u) ^ 2)) =
        fun u => ω * Real.exp (-(ψ u) ^ 2) + (a / u ^ 2) * Real.exp (-(ψ u) ^ 2) := funext fun u => by ring
    rw [hsplit, integral_add hint1 hint2, ← hinv_eq, integral_const_mul]; ring
  rw [hadd] at hgauss
  exact (eq_div_iff (mul_pos (by norm_num) hω).ne').mpr (by linarith [hgauss])

/-- 1D proper-time Laplace identity:
`∫_{0}^{∞} (4 π s)^{-1/2} exp(-s ω² - t² / (4 s)) ds = exp(-ω |t|) / (2 ω)` for `ω > 0, t ≠ 0`. -/
private lemma integral_heatKernel_1d {ω t : ℝ} (hω : 0 < ω) (ht : t ≠ 0) :
    (∫ s in Set.Ioi (0 : ℝ), (Real.sqrt (4 * Real.pi * s))⁻¹ * Real.exp (-s * ω ^ 2 - t ^ 2 / (4 * s))) =
      Real.exp (-ω * |t|) / (2 * ω) := by
  let sq_f : ℝ → ℝ := fun u => u ^ 2
  have hsq_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt sq_f (2 * u) (Set.Ioi 0) u := fun u _ => by
    simpa using (hasDerivAt_pow 2 u).hasDerivWithinAt
  have hsq_inj : Set.InjOn sq_f (Set.Ioi 0) := fun u₁ hu₁ u₂ hu₂ h => by
    have h1 : 0 < u₁ := Set.mem_Ioi.mp hu₁; have h2 : 0 < u₂ := Set.mem_Ioi.mp hu₂
    dsimp only [sq_f] at h; nlinarith
  have hsq_img : sq_f '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext s; simp only [Set.mem_image, Set.mem_Ioi, sq_f]
    exact ⟨fun ⟨u, hu, heq⟩ => heq ▸ sq_pos_of_pos hu, fun hs => ⟨Real.sqrt s, Real.sqrt_pos.mpr hs, Real.sq_sqrt hs.le⟩⟩
  rw [← hsq_img, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hsq_deriv hsq_inj]
  have hrew : ∀ u ∈ Set.Ioi (0 : ℝ),
      |2 * u| • ((Real.sqrt (4 * Real.pi * sq_f u))⁻¹ * Real.exp (-sq_f u * ω ^ 2 - t ^ 2 / (4 * sq_f u))) =
        ((Real.sqrt Real.pi)⁻¹ * Real.exp (-ω * |t|)) * Real.exp (-((ω * u - (|t| / 2) / u) ^ 2)) := fun u hu => by
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    have hsqrt : Real.sqrt (4 * Real.pi * u ^ 2) = 2 * Real.sqrt Real.pi * u := by
      rw [show 4 * Real.pi * u ^ 2 = (2 * u) ^ 2 * Real.pi by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by positivity)]; ring
    rw [smul_eq_mul, abs_of_pos (by positivity)]
    dsimp only [sq_f]
    rw [hsqrt]
    have hcoef : 2 * u * (2 * Real.sqrt Real.pi * u)⁻¹ = (Real.sqrt Real.pi)⁻¹ := by
      have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hu_pos.ne', hsp]
    have hexp : -u ^ 2 * ω ^ 2 - t ^ 2 / (4 * u ^ 2) = -ω * |t| + -((ω * u - (|t| / 2) / u) ^ 2) := by
      have ht2 : |t| ^ 2 = t ^ 2 := sq_abs t
      field_simp [hu_pos.ne']; nlinarith [ht2]
    rw [hexp, Real.exp_add, ← mul_assoc, hcoef]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul,
    integral_exp_glasher hω (half_pos (abs_pos.mpr ht))]
  have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hω.ne', hsp]

private lemma heatKernelProp4D_pos_of_ne_zero (m : ℝ) {z : Momentum} (hz : z ≠ 0) :
    0 < heatKernelProp4D m z := by
  rw [heatKernelProp4D_eq_u_integral m hz]
  have hr2 : 0 < eucNormSq z := eucNormSq_pos_of_ne_zero hz
  refine mul_pos (by positivity) ?_
  have hint_u := integrableOn_exp_neg_sub (m ^ 2 * eucNormSq z) (by positivity)
  have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi 0 :=
    fun u hu => Set.mem_Ioi.mpr (by linarith [(Set.mem_Icc.mp hu).1])
  have h1' : (∫ _u in Set.Icc (1 : ℝ) 2, Real.exp (-2 - m ^ 2 * eucNormSq z / 4)) ≤
      ∫ u in Set.Icc (1 : ℝ) 2, Real.exp (-u - m ^ 2 * eucNormSq z / (4 * u)) :=
    setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne)) (hint_u.mono_set hsub)
      measurableSet_Icc fun u hu => Real.exp_le_exp.mpr (by
        have hdiv : m ^ 2 * eucNormSq z / (4 * u) ≤ m ^ 2 * eucNormSq z / 4 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [(Set.mem_Icc.mp hu).1])
        linarith [(Set.mem_Icc.mp hu).2])
  have h2' : (∫ u in Set.Icc (1 : ℝ) 2, Real.exp (-u - m ^ 2 * eucNormSq z / (4 * u))) ≤
      ∫ u in Set.Ioi 0, Real.exp (-u - m ^ 2 * eucNormSq z / (4 * u)) :=
    setIntegral_mono_set hint_u (ae_of_all _ fun _ => (Real.exp_pos _).le) (Filter.Eventually.of_forall hsub)
  have hc : (∫ _u in Set.Icc (1 : ℝ) 2, Real.exp (-2 - m ^ 2 * eucNormSq z / 4)) =
      Real.exp (-2 - m ^ 2 * eucNormSq z / 4) := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc]; norm_num
  linarith [Real.exp_pos (-2 - m ^ 2 * eucNormSq z / 4)]

/-- **Spatial Laplace–Fourier Identity for `heatKernelProp4D` (`z 0 ≠ 0`):**
For every `m > 0` and every `z : Momentum` with `z 0 ≠ 0`:
`heatKernelProp4D m z = (2 π)⁻³ ∫_{ℝ³} exp(-ω_m(p⃗) |z⁰| + i p⃗ · z⃗) dμ_m(p⃗)`. -/
theorem heatKernelProp4D_eq_laplace {m : ℝ} (hm : 0 < m) {z : Momentum} (hz0 : z 0 ≠ 0) :
    ((heatKernelProp4D m z : ℝ) : ℂ) =
      (((2 * Real.pi)⁻¹ ^ 3 : ℝ) : ℂ) *
        ∫ p : Fin 3 → ℝ,
          ((Real.exp (-omegaMass m p * |z 0|) : ℝ) : ℂ) *
            Complex.exp (I * ((p 0 * z 1 + p 1 * z 2 + p 2 * z 3 : ℝ) : ℂ))
          ∂(onShellMeasure m) := by
  have h1d (s : ℝ) (hs : 0 < s) (x : ℝ) :
      (∫ q : ℝ, Complex.exp (-((s : ℂ) * (q : ℂ) ^ 2) + I * (x : ℂ) * (q : ℂ))) =
        ((Real.sqrt (Real.pi / s) * Real.exp (-x ^ 2 / (4 * s)) : ℝ) : ℂ) := by
    have hre : 0 < (s : ℂ).re := by simpa using hs
    have h := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I hre (-(x / (2 * s)))
    have heq_f : (fun q : ℝ => Complex.exp (-((s : ℂ) * (q : ℂ) ^ 2) + I * (x : ℂ) * (q : ℂ))) =
        fun q : ℝ => ((Real.exp (-x ^ 2 / (4 * s)) : ℝ) : ℂ) *
          Complex.exp (-(s : ℂ) * ((q : ℂ) + ((-(x / (2 * s)) : ℝ) : ℂ) * I) ^ 2) :=
      funext fun q => by
        rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1
        have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
        push_cast; field_simp [hs0]; ring_nf; rw [Complex.I_sq]; ring
    rw [heq_f, integral_const_mul, h]
    have hsq : ((Real.pi : ℂ) / (s : ℂ)) ^ ((1 : ℂ) / 2) = ((Real.sqrt (Real.pi / s) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
    rw [hsq, ← Complex.ofReal_mul, mul_comm]
  have h3d (s : ℝ) (hs : 0 < s) :
      (∫ p : Fin 3 → ℝ,
        Complex.exp (-((s : ℂ) * ((p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 : ℝ) : ℂ)) +
          I * ((p 0 * z 1 + p 1 * z 2 + p 2 * z 3 : ℝ) : ℂ))) =
      (((Real.sqrt (Real.pi / s)) ^ 3 * Real.exp (-(z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) / (4 * s)) : ℝ) : ℂ) := by
    let φ3 : Fin 3 → ℝ → ℂ := fun b t => Complex.exp (-((s : ℂ) * (t : ℂ) ^ 2) + I * (z b.succ : ℂ) * (t : ℂ))
    have hprod : (fun p : Fin 3 → ℝ =>
        Complex.exp (-((s : ℂ) * ((p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 : ℝ) : ℂ)) +
          I * ((p 0 * z 1 + p 1 * z 2 + p 2 * z 3 : ℝ) : ℂ))) =
        fun p => ∏ b : Fin 3, φ3 b (p b) := funext fun p => by
      dsimp only [φ3]; rw [Fin.prod_univ_three, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hprod, show (volume : Measure (Fin 3 → ℝ)) = Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) from rfl,
      MeasureTheory.integral_fintype_prod_eq_prod, Fin.prod_univ_three]
    dsimp only [φ3]
    rw [h1d s hs, h1d s hs, h1d s hs]
    change (((Real.sqrt (Real.pi / s) * Real.exp (-z 1 ^ 2 / (4 * s)) : ℝ) : ℂ) *
      ((Real.sqrt (Real.pi / s) * Real.exp (-z 2 ^ 2 / (4 * s)) : ℝ) : ℂ)) *
      ((Real.sqrt (Real.pi / s) * Real.exp (-z 3 ^ 2 / (4 * s)) : ℝ) : ℂ) = _
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have hexp_mul :
        Real.exp (-z 1 ^ 2 / (4 * s)) * Real.exp (-z 2 ^ 2 / (4 * s)) * Real.exp (-z 3 ^ 2 / (4 * s)) =
          Real.exp (-(z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) / (4 * s)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc _ = (Real.sqrt (Real.pi / s)) ^ 3 *
          (Real.exp (-z 1 ^ 2 / (4 * s)) * Real.exp (-z 2 ^ 2 / (4 * s)) * Real.exp (-z 3 ^ 2 / (4 * s))) := by ring
      _ = _ := by rw [hexp_mul]
  have hsp_id (s : ℝ) (hs_pos : 0 < s) :
      (Real.sqrt (4 * Real.pi * s))⁻¹ * Real.sqrt (Real.pi / s) ^ 3 =
        (2 * Real.pi) ^ 3 * (4 * Real.pi * s)⁻¹ ^ 2 := by
    have h1 : Real.sqrt (Real.pi / s) = Real.sqrt Real.pi / Real.sqrt s := Real.sqrt_div Real.pi_pos.le s
    have h2 : Real.sqrt (4 * Real.pi * s) = 2 * Real.sqrt Real.pi * Real.sqrt s := by
      rw [show 4 * Real.pi * s = 2 ^ 2 * (Real.pi * s) by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num), Real.sqrt_mul Real.pi_pos.le]; ring
    rw [h1, h2]
    have hsrp : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have hsrs : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs_pos.le
    have hp0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hs0 : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
    have hsrs4 : Real.sqrt s ^ 4 = s ^ 2 := by linear_combination (Real.sqrt s ^ 2 + s) * hsrs
    field_simp [hp0, hs0, Real.pi_pos.ne', hs_pos.ne']
    linear_combination (16 * s ^ 2) * hsrp - (16 * Real.pi) * hsrs4
  rw [onShellMeasure, lorentzInvMeasure, integral_withDensity_eq_integral_toReal_smul
    (continuous_invEnergyDensity hm).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hinner (p : Fin 3 → ℝ) :
      (ENNReal.toReal (ENNReal.ofReal (invEnergyDensity m p))) •
        (((Real.exp (-omegaMass m p * |z 0|) : ℝ) : ℂ) *
          Complex.exp (I * ((p 0 * z 1 + p 1 * z 2 + p 2 * z 3 : ℝ) : ℂ))) =
      ∫ s in Set.Ioi (0 : ℝ),
        (((Real.sqrt (4 * Real.pi * s))⁻¹ * Real.exp (-m ^ 2 * s - z 0 ^ 2 / (4 * s)) : ℝ) : ℂ) *
          Complex.exp (-((s : ℂ) * ((p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 : ℝ) : ℂ)) +
            I * ((p 0 * z 1 + p 1 * z 2 + p 2 * z 3 : ℝ) : ℂ)) := by
    rw [ENNReal.toReal_ofReal (invEnergyDensity_pos hm p).le, Complex.real_smul]
    have h1 := integral_heatKernel_1d (massShellEnergy_pos hm p) hz0
    have hint_s : IntegrableOn (fun s : ℝ => (Real.sqrt (4 * Real.pi * s))⁻¹ *
        Real.exp (-s * (omegaMass m p) ^ 2 - z 0 ^ 2 / (4 * s))) (Set.Ioi 0) volume := by
      have hpos_val : 0 < Real.exp (-omegaMass m p * |z 0|) / (2 * omegaMass m p) := by
        have := massShellEnergy_pos hm p; positivity
      by_contra hnot
      exact hpos_val.ne' (h1 ▸ MeasureTheory.integral_undef hnot)
    have hcoe : ((Real.exp (-omegaMass m p * |z 0|) / (2 * omegaMass m p) : ℝ) : ℂ) =
        ∫ s in Set.Ioi (0 : ℝ),
          (((Real.sqrt (4 * Real.pi * s))⁻¹ * Real.exp (-s * (omegaMass m p) ^ 2 - z 0 ^ 2 / (4 * s)) : ℝ) : ℂ) := by
      rw [← h1]; exact (Complex.ofRealCLM.integral_comp_comm hint_s).symm
    have hmul : (invEnergyDensity m p : ℂ) * ((Real.exp (-omegaMass m p * |z 0|) : ℝ) : ℂ) =
        ((Real.exp (-omegaMass m p * |z 0|) / (2 * omegaMass m p) : ℝ) : ℂ) := by
      unfold invEnergyDensity omegaMass; push_cast; ring
    rw [← mul_assoc, hmul, hcoe, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    have hω2 : (omegaMass m p) ^ 2 = m ^ 2 + (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) := by
      unfold omegaMass massShellEnergy
      rw [Real.sq_sqrt (add_nonneg (sq_nonneg m) (Finset.sum_nonneg fun _ _ => sq_nonneg _)), Fin.sum_univ_three]
    rw [hω2]; simp only [Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp_rw [hinner]
  have hjoint : Integrable (Function.uncurry fun (p : Fin 3 → ℝ) (s : ℝ) =>
      (((Real.sqrt (4 * Real.pi * s))⁻¹ * Real.exp (-m ^ 2 * s - z 0 ^ 2 / (4 * s)) : ℝ) : ℂ) *
        Complex.exp (-((s : ℂ) * ((p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 : ℝ) : ℂ)) +
          I * ((p 0 * z 1 + p 1 * z 2 + p 2 * z 3 : ℝ) : ℂ)))
      (volume.prod (volume.restrict (Set.Ioi 0))) := by
    rw [MeasureTheory.integrable_prod_iff']
    · refine ⟨ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_, ?_⟩
      · have hs_pos : 0 < s := Set.mem_Ioi.mp hs
        have hint3 : Integrable (fun p : Fin 3 → ℝ => Real.exp (-s * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2))) volume := by
          have hp := Integrable.fintype_prod (f := fun (_ : Fin 3) (t : ℝ) => Real.exp (-s * t ^ 2))
            (fun _ => integrable_exp_neg_mul_sq hs_pos)
          rw [volume_pi]
          refine hp.congr (ae_of_all _ fun p => ?_)
          dsimp only; rw [Fin.prod_univ_three, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        refine (hint3.const_mul ((Real.sqrt (4 * Real.pi * s))⁻¹ * Real.exp (-m ^ 2 * s - z 0 ^ 2 / (4 * s)))).mono' ?_
          (ae_of_all _ fun p => ?_)
        · change AEStronglyMeasurable (fun p : Fin 3 → ℝ =>
            (((Real.sqrt (4 * Real.pi * s))⁻¹ * Real.exp (-m ^ 2 * s - z 0 ^ 2 / (4 * s)) : ℝ) : ℂ) *
              Complex.exp (-((s : ℂ) * ((p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 : ℝ) : ℂ)) +
                I * ((p 0 * z 1 + p 1 * z 2 + p 2 * z 3 : ℝ) : ℂ))) volume
          exact (by fun_prop : Continuous fun p : Fin 3 → ℝ => _).aestronglyMeasurable
        · dsimp only [Function.uncurry_def]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_exp]
          simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, neg_mul]
          exact le_rfl
      · have hnorm_int : ∀ s ∈ Set.Ioi (0 : ℝ),
            (∫ p : Fin 3 → ℝ,
              ‖(((Real.sqrt (4 * Real.pi * s))⁻¹ * Real.exp (-m ^ 2 * s - z 0 ^ 2 / (4 * s)) : ℝ) : ℂ) *
                Complex.exp (-((s : ℂ) * ((p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 : ℝ) : ℂ)) +
                  I * ((p 0 * z 1 + p 1 * z 2 + p 2 * z 3 : ℝ) : ℂ))‖) =
            (2 * Real.pi) ^ 3 * ((4 * Real.pi * s)⁻¹ ^ 2 * Real.exp (-m ^ 2 * s - z 0 ^ 2 / (4 * s))) := fun s hs => by
          have hs_pos : 0 < s := Set.mem_Ioi.mp hs
          let g3 : Fin 3 → ℝ → ℝ := fun _ t => Real.exp (-s * t ^ 2)
          have hpt (p : Fin 3 → ℝ) :
              ‖(((Real.sqrt (4 * Real.pi * s))⁻¹ * Real.exp (-m ^ 2 * s - z 0 ^ 2 / (4 * s)) : ℝ) : ℂ) *
                Complex.exp (-((s : ℂ) * ((p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 : ℝ) : ℂ)) +
                  I * ((p 0 * z 1 + p 1 * z 2 + p 2 * z 3 : ℝ) : ℂ))‖ =
              ((Real.sqrt (4 * Real.pi * s))⁻¹ * Real.exp (-m ^ 2 * s - z 0 ^ 2 / (4 * s))) *
                ∏ b : Fin 3, g3 b (p b) := by
            dsimp only [g3]
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_exp,
              Fin.prod_univ_three, ← Real.exp_add, ← Real.exp_add]
            congr 1; congr 1
            simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]; ring
          simp_rw [hpt]
          rw [integral_const_mul,
            show (volume : Measure (Fin 3 → ℝ)) = Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) from rfl,
            MeasureTheory.integral_fintype_prod_eq_prod]
          simp only [g3, integral_gaussian, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          calc _ = ((Real.sqrt (4 * Real.pi * s))⁻¹ * Real.sqrt (Real.pi / s) ^ 3) *
                Real.exp (-m ^ 2 * s - z 0 ^ 2 / (4 * s)) := by ring
            _ = _ := by rw [hsp_id s hs_pos]; ring
        have hz_t : (![z 0, 0, 0, 0] : Momentum) ≠ 0 := fun h => hz0 (by simpa using congrFun h 0)
        have hpos_t : 0 < heatKernelProp4D m ![z 0, 0, 0, 0] := heatKernelProp4D_pos_of_ne_zero m hz_t
        have hint_s : IntegrableOn (fun s : ℝ => (4 * Real.pi * s)⁻¹ ^ 2 *
            Real.exp (-m ^ 2 * s - z 0 ^ 2 / (4 * s))) (Set.Ioi 0) volume := by
          have hnz : (∫ s in Set.Ioi (0 : ℝ), (4 * Real.pi * s)⁻¹ ^ 2 *
              Real.exp (-m ^ 2 * s - z 0 ^ 2 / (4 * s))) ≠ 0 := by
            have heq : eucNormSq ![z 0, 0, 0, 0] = z 0 ^ 2 := by simp [eucNormSq]
            rw [← heq]; exact hpos_t.ne'
          by_contra hnot; exact hnz (MeasureTheory.integral_undef hnot)
        exact (hint_s.const_mul ((2 * Real.pi) ^ 3)).congr
          (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => (hnorm_int s hs).symm)
    · refine ContinuousOn.aestronglyMeasurable (s := Set.univ ×ˢ Set.Ioi (0 : ℝ)) (fun ⟨p, s⟩ ⟨_, hs⟩ => ?_)
        (MeasurableSet.univ.prod measurableSet_Ioi) |>.mono_measure (by rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict])
      have hs' : 4 * s ≠ 0 := by linarith [Set.mem_Ioi.mp hs]
      have hsr : Real.sqrt (4 * Real.pi * s) ≠ 0 := (Real.sqrt_pos.mpr (by have := Set.mem_Ioi.mp hs; positivity)).ne'
      simp only [Function.uncurry_def]
      fun_prop (disch := assumption)
  rw [MeasureTheory.integral_integral_swap hjoint]
  have houter (s : ℝ) (hs : s ∈ Set.Ioi (0 : ℝ)) :
      (∫ p : Fin 3 → ℝ,
        (((Real.sqrt (4 * Real.pi * s))⁻¹ * Real.exp (-m ^ 2 * s - z 0 ^ 2 / (4 * s)) : ℝ) : ℂ) *
          Complex.exp (-((s : ℂ) * ((p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 : ℝ) : ℂ)) +
            I * ((p 0 * z 1 + p 1 * z 2 + p 2 * z 3 : ℝ) : ℂ))) =
      (((2 * Real.pi) ^ 3 * ((4 * Real.pi * s)⁻¹ ^ 2 * Real.exp (-m ^ 2 * s - eucNormSq z / (4 * s))) : ℝ) : ℂ) := by
    have hs_pos : 0 < s := Set.mem_Ioi.mp hs
    rw [integral_const_mul, h3d s hs_pos, ← Complex.ofReal_mul]
    congr 1
    have hexp : Real.exp (-m ^ 2 * s - z 0 ^ 2 / (4 * s)) * Real.exp (-(z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) / (4 * s)) =
        Real.exp (-m ^ 2 * s - eucNormSq z / (4 * s)) := by
      rw [← Real.exp_add]; congr 1; unfold eucNormSq; ring
    calc _ = ((Real.sqrt (4 * Real.pi * s))⁻¹ * Real.sqrt (Real.pi / s) ^ 3) *
          (Real.exp (-m ^ 2 * s - z 0 ^ 2 / (4 * s)) * Real.exp (-(z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) / (4 * s))) := by ring
      _ = _ := by rw [hsp_id s hs_pos, hexp]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi houter]
  have hint_main : IntegrableOn (fun s : ℝ => (4 * Real.pi * s)⁻¹ ^ 2 *
      Real.exp (-m ^ 2 * s - eucNormSq z / (4 * s))) (Set.Ioi 0) volume := by
    by_contra hnot
    exact (heatKernelProp4D_pos_of_ne_zero m (fun h => hz0 (by simp [h]))).ne'
      (MeasureTheory.integral_undef hnot)
  have hcoe_main := Complex.ofRealCLM.integral_comp_comm (hint_main.const_mul ((2 * Real.pi) ^ 3))
  change (∫ s in Set.Ioi (0 : ℝ),
      (((2 * Real.pi) ^ 3 * ((4 * Real.pi * s)⁻¹ ^ 2 * Real.exp (-m ^ 2 * s - eucNormSq z / (4 * s))) : ℝ) : ℂ)) =
    ((∫ s in Set.Ioi (0 : ℝ),
      (2 * Real.pi) ^ 3 * ((4 * Real.pi * s)⁻¹ ^ 2 * Real.exp (-m ^ 2 * s - eucNormSq z / (4 * s))) : ℝ) : ℂ) at hcoe_main
  rw [hcoe_main, integral_const_mul, Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul]
  have hcancel : (2 * Real.pi)⁻¹ ^ 3 * (2 * Real.pi) ^ 3 = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (by positivity)]
  rw [hcancel, Complex.ofReal_one, one_mul]
  rfl

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
