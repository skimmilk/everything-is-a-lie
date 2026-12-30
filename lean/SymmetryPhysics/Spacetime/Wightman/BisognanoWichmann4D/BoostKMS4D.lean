/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D.WeylVonNeumannBW4D

/-!
# Exact Rindler Boost KMS Condition (`β = 2π`) on `ℛ(W_R)` and `𝒫(W_R)`

Proves the exact Bratteli–Robinson analytic-strip KMS boundary condition at inverse boost
temperature `β = 2π` for the vacuum state `ω(X) = ⟪Ω, X Ω⟫_ℂ` under the forward right-wedge
Rindler boost automorphism `α_t(X) = U(Λ₁(t)) X U(Λ₁(-t))` (`boostAut hm t`).

## Sign Convention & Scope
- **Boost sign convention:** `boost01SL2C t` acts as forward Rindler time evolution on `rightWedge`.
  In `n`-particle Fourier–rapidity space, `U_n(Λ₁(t))` multiplies by
  `exp(-2π i t ∑_k ξ(k, 0))`, matching `Δ^{it} = U(Λ₁(-2π t))` and `Δ^{1/2} = exp(2π² ∑_k ξ(k, 0))`.
- **Analytic strip:** `S_{2π} := { z : ℂ | 0 ≤ z.im ∧ z.im ≤ 2 * Real.pi }`, with open interior
  `S_{2π}° := { z : ℂ | 0 < z.im ∧ z.im < 2 * Real.pi }`.
- **Algebras covered:** Both the bounded von Neumann wedge algebra `ℛ(W_R) = 𝒜_W(W_R)''`
  (`boost_kms_vn_4d`) and the unbounded polynomial wedge *-algebra `𝒫(W_R)` (`boost_kms_poly_4d`,
  including explicit smeared field 2-point KMS `boost_kms_field_4d`).
- **Logical relation to Bisognano–Wichmann & Unruh interpretation:** The boost KMS condition at
  `β = 2π` is a strictly weaker consequence of the full Bisognano–Wichmann modular identification
  `S = J · Δ^{1/2}` (proved separately in `WeylVonNeumannBW4D` and `PolynomialWedgeBW4D`). The
  Unruh temperature `T_U = a / (2π)` measured by a uniformly accelerated observer of proper
  acceleration `a` (whose proper time is `τ = t / a`) is a physical interpretation of the
  machine-checked `β = 2π` boost KMS periodicity proved here.
-/

namespace SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Symmetries
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Set
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal

noncomputable section

/-- Closed and open KMS analytic strips of width `β = 2π`. -/
def kmsClosedStrip : Set ℂ := { z : ℂ | 0 ≤ z.im ∧ z.im ≤ 2 * Real.pi }
def kmsOpenStrip : Set ℂ := { z : ℂ | 0 < z.im ∧ z.im < 2 * Real.pi }

/-! ### Section 1: Sector-Level Analytic Strip Estimates (Free of `BosonicFockHilbert`) -/

private def kmsSectorFnAux {m : ℝ} (hm : 0 < m) (n : ℕ)
    (u v : SectorLp (onShellMeasure m) true n) (z : ℂ) : ℂ :=
  ∫ ξ : E3N n, Complex.exp (-2 * Real.pi * I * z * (totalRapDual n ξ : ℂ)) *
    (star (rapidityFourierN hm n u.1 ξ) * rapidityFourierN hm n v.1 ξ)

private lemma norm_exp_kms (z : ℂ) (K : ℝ) :
    ‖Complex.exp (-2 * Real.pi * I * z * (K : ℂ))‖ = Real.exp (2 * Real.pi * z.im * K) := by
  rw [Complex.norm_exp]; congr 1
  rw [← Complex.re_add_im z]; simp only [Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]; ring

private lemma exp_strip_le (K : ℝ) {θ : ℝ} (h0 : 0 ≤ θ) (h2π : θ ≤ 2 * Real.pi) :
    Real.exp (2 * Real.pi * θ * K) ≤ 1 + Real.exp (4 * Real.pi ^ 2 * K) := by
  by_cases hK : 0 ≤ K
  · have h1 : 2 * Real.pi * θ ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_pos]
    have h2 : Real.exp (2 * Real.pi * θ * K) ≤ Real.exp (4 * Real.pi ^ 2 * K) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h1 hK)
    linarith
  · have h1 : 0 ≤ 2 * Real.pi * θ := by positivity
    have h2 : Real.exp (2 * Real.pi * θ * K) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos h1 (le_of_not_ge hK))
    linarith [Real.exp_pos (4 * Real.pi ^ 2 * K)]

private lemma abs_mul_exp_strip_le (K : ℝ) {θ δ : ℝ} (hδ : 0 < δ)
    (hlo : δ ≤ θ) (hhi : θ ≤ 2 * Real.pi - δ) :
    (2 * Real.pi * |K|) * Real.exp (2 * Real.pi * θ * K) ≤
      (1 / δ) * (1 + Real.exp (4 * Real.pi ^ 2 * K)) := by
  by_cases hK : 0 ≤ K
  · rw [abs_of_nonneg hK]
    have h1 : 2 * Real.pi * δ * K ≤ Real.exp (2 * Real.pi * δ * K) := by
      linarith [Real.add_one_le_exp (2 * Real.pi * δ * K)]
    have hθδ : 2 * Real.pi * (θ + δ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_pos]
    have h2 : (2 * Real.pi * δ * K) * Real.exp (2 * Real.pi * θ * K) ≤
        Real.exp (4 * Real.pi ^ 2 * K) := by
      calc (2 * Real.pi * δ * K) * Real.exp (2 * Real.pi * θ * K)
          ≤ Real.exp (2 * Real.pi * δ * K) * Real.exp (2 * Real.pi * θ * K) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (2 * Real.pi * (θ + δ) * K) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (4 * Real.pi ^ 2 * K) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hθδ hK)
    have h3 : (2 * Real.pi * K) * Real.exp (2 * Real.pi * θ * K) ≤ (1 / δ) * Real.exp (4 * Real.pi ^ 2 * K) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hδ]; linarith
    have hpos_d : 0 ≤ 1 / δ := by positivity
    linarith
  · have hKneg : K < 0 := lt_of_not_ge hK
    rw [abs_of_neg hKneg]
    have h1 : 2 * Real.pi * δ * (-K) ≤ Real.exp (2 * Real.pi * δ * (-K)) := by
      linarith [Real.add_one_le_exp (2 * Real.pi * δ * (-K))]
    have hθδ : 0 ≤ 2 * Real.pi * (θ - δ) := by nlinarith [Real.pi_pos]
    have h2 : (2 * Real.pi * δ * (-K)) * Real.exp (2 * Real.pi * θ * K) ≤ 1 := by
      calc (2 * Real.pi * δ * (-K)) * Real.exp (2 * Real.pi * θ * K)
          ≤ Real.exp (2 * Real.pi * δ * (-K)) * Real.exp (2 * Real.pi * θ * K) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (2 * Real.pi * (θ - δ) * K) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hθδ hKneg.le)
    have h3 : (2 * Real.pi * (-K)) * Real.exp (2 * Real.pi * θ * K) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ]; linarith
    have hpos_e : 0 ≤ (1 / δ) * Real.exp (4 * Real.pi ^ 2 * K) := by positivity
    linarith

private lemma l2_cs_sector {m : ℝ} (hm : 0 < m) (n : ℕ) (u v : SectorLp (onShellMeasure m) true n) :
    (∫ ξ : E3N n, ‖star (rapidityFourierN hm n u.1 ξ) * rapidityFourierN hm n v.1 ξ‖) ≤ ‖u‖ * ‖v‖ := by
  have heq : (fun ξ : E3N n => ‖star (rapidityFourierN hm n u.1 ξ) * rapidityFourierN hm n v.1 ξ‖) =
      fun ξ => ‖rapidityFourierN hm n u.1 ξ‖ * ‖rapidityFourierN hm n v.1 ξ‖ := funext fun ξ => by
    rw [norm_mul, norm_star]
  rw [heq]
  have hmem_u : MemLp (fun ξ => ‖rapidityFourierN hm n u.1 ξ‖) (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat]; exact (Lp.memLp (rapidityFourierN hm n u.1)).norm
  have hmem_v : MemLp (fun ξ => ‖rapidityFourierN hm n v.1 ξ‖) (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat]; exact (Lp.memLp (rapidityFourierN hm n v.1)).norm
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2) Real.HolderConjugate.two_two
    (ae_of_all _ fun ξ => norm_nonneg (rapidityFourierN hm n u.1 ξ))
    (ae_of_all _ fun ξ => norm_nonneg (rapidityFourierN hm n v.1 ξ)) hmem_u hmem_v
  have hL2 (w : SectorLp (onShellMeasure m) true n) :
      (∫ ξ : E3N n, ‖rapidityFourierN hm n w.1 ξ‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = ‖w‖ := by
    have h2 : (∫ ξ : E3N n, ‖rapidityFourierN hm n w.1 ξ‖ ^ (2 : ℝ)) = ‖w‖ ^ 2 := by
      change _ = ‖w.1‖ ^ 2; rw [← (rapidityFourierN hm n).norm_map, lp_norm_sq_eq_integral']
      exact integral_congr_ae (ae_of_all _ fun ξ => by norm_cast)
    rw [h2, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg w)]
  rw [hL2 u, hL2 v] at hcs; exact hcs

private lemma integrable_kms_dom_sec {m : ℝ} (hm : 0 < m) (n : ℕ)
    (u v : sectorWeightDomain hm n (fockWeight n)) :
    Integrable (fun ξ : E3N n =>
      (1 + Real.exp (4 * Real.pi ^ 2 * totalRapDual n ξ)) *
        ‖star (rapidityFourierN hm n u.1.1 ξ) * rapidityFourierN hm n v.1.1 ξ‖) volume ∧
    (∫ ξ : E3N n, (1 + Real.exp (4 * Real.pi ^ 2 * totalRapDual n ξ)) *
        ‖star (rapidityFourierN hm n u.1.1 ξ) * rapidityFourierN hm n v.1.1 ξ‖) ≤
      ‖u.1‖ * ‖v.1‖ +
        ‖sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) u‖ *
          ‖sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) v‖ := by
  let wu := sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) u
  let wv := sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) v
  have hi0 : Integrable (fun ξ : E3N n =>
      ‖star (rapidityFourierN hm n u.1.1 ξ) * rapidityFourierN hm n v.1.1 ξ‖) volume :=
    (L2.integrable_inner (𝕜 := ℂ) (rapidityFourierN hm n u.1.1) (rapidityFourierN hm n v.1.1)).norm.congr
      (ae_of_all _ fun ξ => by dsimp only; rw [RCLike.inner_apply, ← Complex.star_def, mul_comm])
  have hwt_ae : (fun ξ : E3N n => ‖star (rapidityFourierN hm n wu.1 ξ) * rapidityFourierN hm n wv.1 ξ‖) =ᵐ[volume]
      (fun ξ : E3N n => Real.exp (4 * Real.pi ^ 2 * totalRapDual n ξ) *
        ‖star (rapidityFourierN hm n u.1.1 ξ) * rapidityFourierN hm n v.1.1 ξ‖) := by
    filter_upwards [rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) u,
      rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) v] with ξ h1 h2
    dsimp only [wu, wv]
    rw [h1, h2, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
      norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (fockWeight_pos n _).le, norm_star]
    have hsq : fockWeight n ξ * fockWeight n ξ = Real.exp (4 * Real.pi ^ 2 * totalRapDual n ξ) := by
      unfold fockWeight; rw [← Real.exp_add]; congr 1; ring
    rw [← hsq]; ring
  have hiδ : Integrable (fun ξ : E3N n => Real.exp (4 * Real.pi ^ 2 * totalRapDual n ξ) *
      ‖star (rapidityFourierN hm n u.1.1 ξ) * rapidityFourierN hm n v.1.1 ξ‖) volume :=
    ((L2.integrable_inner (𝕜 := ℂ) (rapidityFourierN hm n wu.1) (rapidityFourierN hm n wv.1)).norm.congr
      (ae_of_all _ fun ξ => by dsimp only; rw [RCLike.inner_apply, ← Complex.star_def, mul_comm])).congr hwt_ae
  refine ⟨(hi0.add hiδ).congr (ae_of_all _ fun ξ => by simp only [Pi.add_apply]; ring), ?_⟩
  have hadd : (∫ ξ : E3N n, (1 + Real.exp (4 * Real.pi ^ 2 * totalRapDual n ξ)) *
      ‖star (rapidityFourierN hm n u.1.1 ξ) * rapidityFourierN hm n v.1.1 ξ‖) =
      (∫ ξ : E3N n, ‖star (rapidityFourierN hm n u.1.1 ξ) * rapidityFourierN hm n v.1.1 ξ‖) +
      (∫ ξ : E3N n, Real.exp (4 * Real.pi ^ 2 * totalRapDual n ξ) *
        ‖star (rapidityFourierN hm n u.1.1 ξ) * rapidityFourierN hm n v.1.1 ξ‖) := by
    rw [← integral_add hi0 hiδ]; exact integral_congr_ae (ae_of_all _ fun ξ => by dsimp only; ring)
  rw [hadd, ← integral_congr_ae hwt_ae]
  exact add_le_add (l2_cs_sector hm n u.1 v.1) (l2_cs_sector hm n wu wv)

private lemma norm_kmsSectorFnAux_le {m : ℝ} (hm : 0 < m) (n : ℕ)
    (u v : sectorWeightDomain hm n (fockWeight n)) {z : ℂ} (hz : z ∈ kmsClosedStrip) :
    ‖kmsSectorFnAux hm n u.1 v.1 z‖ ≤
      ‖u.1‖ * ‖v.1‖ +
        ‖sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) u‖ *
          ‖sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) v‖ := by
  unfold kmsSectorFnAux
  have hdom := integrable_kms_dom_sec hm n u v
  have haesm : AEStronglyMeasurable (fun ξ : E3N n =>
      Complex.exp (-2 * Real.pi * I * z * (totalRapDual n ξ : ℂ)) *
        (star (rapidityFourierN hm n u.1.1 ξ) * rapidityFourierN hm n v.1.1 ξ)) volume :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_totalRapDual n)))).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable _).star.mul (Lp.aestronglyMeasurable _))
  calc ‖∫ ξ : E3N n, Complex.exp (-2 * Real.pi * I * z * (totalRapDual n ξ : ℂ)) *
          (star (rapidityFourierN hm n u.1.1 ξ) * rapidityFourierN hm n v.1.1 ξ)‖
      ≤ ∫ ξ : E3N n, ‖Complex.exp (-2 * Real.pi * I * z * (totalRapDual n ξ : ℂ)) *
          (star (rapidityFourierN hm n u.1.1 ξ) * rapidityFourierN hm n v.1.1 ξ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ξ : E3N n, (1 + Real.exp (4 * Real.pi ^ 2 * totalRapDual n ξ)) *
          ‖star (rapidityFourierN hm n u.1.1 ξ) * rapidityFourierN hm n v.1.1 ξ‖ := by
        refine integral_mono_ae ?_ hdom.1 (ae_of_all _ fun ξ => by
          dsimp only; rw [norm_mul, norm_exp_kms]
          exact mul_le_mul_of_nonneg_right (exp_strip_le _ hz.1 hz.2) (norm_nonneg _))
        exact hdom.1.mono' haesm.norm (ae_of_all _ fun ξ => by
          rw [norm_norm, norm_mul, norm_exp_kms]
          exact mul_le_mul_of_nonneg_right (exp_strip_le _ hz.1 hz.2) (norm_nonneg _))
    _ ≤ _ := hdom.2

private lemma continuousOn_kmsSectorFnAux {m : ℝ} (hm : 0 < m) (n : ℕ)
    (u v : sectorWeightDomain hm n (fockWeight n)) :
    ContinuousOn (kmsSectorFnAux hm n u.1 v.1) kmsClosedStrip :=
  continuousOn_of_dominated
    (bound := fun ξ => (1 + Real.exp (4 * Real.pi ^ 2 * totalRapDual n ξ)) *
      ‖star (rapidityFourierN hm n u.1.1 ξ) * rapidityFourierN hm n v.1.1 ξ‖)
    (fun z _ => (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_totalRapDual n)))).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable _).star.mul (Lp.aestronglyMeasurable _)))
    (fun z hz => ae_of_all _ fun ξ => by
      rw [norm_mul, norm_exp_kms]
      exact mul_le_mul_of_nonneg_right (exp_strip_le _ hz.1 hz.2) (norm_nonneg _))
    (integrable_kms_dom_sec hm n u v).1
    (ae_of_all _ fun ξ => ((Complex.continuous_exp.comp
      ((continuous_const.mul continuous_id).mul continuous_const)).mul continuous_const).continuousOn)

private def dKmsSectorFnAux {m : ℝ} (hm : 0 < m) (n : ℕ)
    (u v : SectorLp (onShellMeasure m) true n) (z : ℂ) : ℂ :=
  ∫ ξ : E3N n, ((-2 * Real.pi * I * (totalRapDual n ξ : ℂ)) *
    Complex.exp (-2 * Real.pi * I * z * (totalRapDual n ξ : ℂ))) *
    (star (rapidityFourierN hm n u.1 ξ) * rapidityFourierN hm n v.1 ξ)

private lemma hasDerivAt_kms_integrand (K : ℝ) (c w : ℂ) :
    HasDerivAt (fun s : ℂ => Complex.exp (-2 * Real.pi * I * s * (K : ℂ)) * c)
      (((-2 * Real.pi * I * (K : ℂ)) * Complex.exp (-2 * Real.pi * I * w * (K : ℂ))) * c) w := by
  have hlin : HasDerivAt (fun s : ℂ => -2 * Real.pi * I * s * (K : ℂ)) (-2 * Real.pi * I * (K : ℂ)) w := by
    have h1 := ((hasDerivAt_id w).const_mul (-2 * Real.pi * I)).mul_const (K : ℂ)
    simpa [mul_one] using h1
  have hexp := (Complex.hasDerivAt_exp _).comp w hlin
  simpa [mul_comm, mul_left_comm, mul_assoc] using hexp.mul_const c

private lemma hasDerivAt_kmsSectorFnAux {m : ℝ} (hm : 0 < m) (n : ℕ)
    (u v : sectorWeightDomain hm n (fockWeight n))
    {z₀ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hball_im : ∀ w ∈ Metric.ball z₀ δ, δ ≤ w.im ∧ w.im ≤ 2 * Real.pi - δ)
    {z : ℂ} (hz : z ∈ Metric.ball z₀ δ) :
    HasDerivAt (kmsSectorFnAux hm n u.1 v.1) (dKmsSectorFnAux hm n u.1 v.1 z) z ∧
    ‖dKmsSectorFnAux hm n u.1 v.1 z‖ ≤ (1 / δ) *
      (‖u.1‖ * ‖v.1‖ +
        ‖sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) u‖ *
          ‖sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) v‖) := by
  have hdom := integrable_kms_dom_sec hm n u v
  let g : E3N n → ℂ := fun ξ => star (rapidityFourierN hm n u.1.1 ξ) * rapidityFourierN hm n v.1.1 ξ
  have hg_meas : AEStronglyMeasurable g volume :=
    (Lp.aestronglyMeasurable _).star.mul (Lp.aestronglyMeasurable _)
  have hF_meas : ∀ w : ℂ, AEStronglyMeasurable (fun ξ : E3N n =>
      Complex.exp (-2 * Real.pi * I * w * (totalRapDual n ξ : ℂ)) * g ξ) volume := fun w =>
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_totalRapDual n)))).aestronglyMeasurable.mul hg_meas
  have hF'_meas : AEStronglyMeasurable (fun ξ : E3N n =>
      ((-2 * Real.pi * I * (totalRapDual n ξ : ℂ)) *
        Complex.exp (-2 * Real.pi * I * z * (totalRapDual n ξ : ℂ))) * g ξ) volume :=
    (((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_totalRapDual n))).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_totalRapDual n))))).aestronglyMeasurable).mul hg_meas
  have hbound_pt : ∀ (w : ℂ), w ∈ Metric.ball z₀ δ → ∀ ξ : E3N n,
      ‖((-2 * Real.pi * I * (totalRapDual n ξ : ℂ)) *
        Complex.exp (-2 * Real.pi * I * w * (totalRapDual n ξ : ℂ))) * g ξ‖ ≤
      (1 / δ) * ((1 + Real.exp (4 * Real.pi ^ 2 * totalRapDual n ξ)) * ‖g ξ‖) := fun w hw ξ => by
    have him := hball_im w hw
    have hcoeff : ‖(-2 * Real.pi * I * (totalRapDual n ξ : ℂ)) *
        Complex.exp (-2 * Real.pi * I * w * (totalRapDual n ξ : ℂ))‖ =
        (2 * Real.pi * |totalRapDual n ξ|) * Real.exp (2 * Real.pi * w.im * totalRapDual n ξ) := by
      rw [norm_mul, norm_exp_kms, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
        Complex.norm_real, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Real.norm_eq_abs, mul_one]
    rw [norm_mul, hcoeff, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (abs_mul_exp_strip_le _ hδ him.1 him.2) (norm_nonneg _)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure (E3N n)))
    (Metric.isOpen_ball.mem_nhds hz)
    (Eventually.of_forall hF_meas)
    (hdom.1.mono' (hF_meas z) (ae_of_all _ fun ξ => by
      have him := hball_im z hz
      rw [norm_mul, norm_exp_kms]
      exact mul_le_mul_of_nonneg_right (exp_strip_le _ (by linarith) (by linarith)) (norm_nonneg _)))
    hF'_meas
    (ae_of_all _ fun ξ w hw => hbound_pt w hw ξ)
    (hdom.1.const_mul (1 / δ))
    (ae_of_all _ fun ξ w _ => hasDerivAt_kms_integrand (totalRapDual n ξ) (g ξ) w)).2
  refine ⟨hderiv, ?_⟩
  unfold dKmsSectorFnAux
  calc ‖∫ ξ : E3N n, ((-2 * Real.pi * I * (totalRapDual n ξ : ℂ)) *
          Complex.exp (-2 * Real.pi * I * z * (totalRapDual n ξ : ℂ))) * g ξ‖
      ≤ ∫ ξ : E3N n, ‖((-2 * Real.pi * I * (totalRapDual n ξ : ℂ)) *
          Complex.exp (-2 * Real.pi * I * z * (totalRapDual n ξ : ℂ))) * g ξ‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ξ : E3N n, (1 / δ) * ((1 + Real.exp (4 * Real.pi ^ 2 * totalRapDual n ξ)) * ‖g ξ‖) := by
        refine integral_mono_ae ?_ (hdom.1.const_mul (1 / δ)) (ae_of_all _ fun ξ => hbound_pt z hz ξ)
        exact (hdom.1.const_mul (1 / δ)).mono' hF'_meas.norm (ae_of_all _ fun ξ => by
          rw [norm_norm]; exact hbound_pt z hz ξ)
    _ = (1 / δ) * ∫ ξ : E3N n, (1 + Real.exp (4 * Real.pi ^ 2 * totalRapDual n ξ)) * ‖g ξ‖ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hdom.2 (by positivity)

private lemma kmsSectorFnAux_lower {m : ℝ} (hm : 0 < m) (n : ℕ)
    (u v : SectorLp (onShellMeasure m) true n) (t : ℝ) :
    kmsSectorFnAux hm n u v (t : ℂ) = ⟪u.1, fockLpUnitary hm n ⟨boost01SL2C t, 0⟩ v.1⟫_ℂ := by
  unfold kmsSectorFnAux
  rw [← (rapidityFourierN hm n).inner_map_map, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [rapidityFourierN_boost hm n t v.1] with ξ hξ
  rw [hξ, RCLike.inner_apply, ← Complex.star_def]
  have hexp : -2 * Real.pi * I * (t : ℂ) * (totalRapDual n ξ : ℂ) =
      ((-2 * Real.pi * t * totalRapDual n ξ : ℝ) : ℂ) * I := by push_cast; ring
  rw [hexp]; ring

private lemma kmsSectorFnAux_upper {m : ℝ} (hm : 0 < m) (n : ℕ)
    (u v : sectorWeightDomain hm n (fockWeight n)) (t : ℝ) :
    kmsSectorFnAux hm n u.1 v.1 ((t : ℂ) + (2 * Real.pi : ℂ) * I) =
      ⟪(sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) u).1,
        fockLpUnitary hm n ⟨boost01SL2C t, 0⟩
          (sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) v).1⟫_ℂ := by
  unfold kmsSectorFnAux
  rw [← (rapidityFourierN hm n).inner_map_map, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [rapidityFourierN_boost hm n t (sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) v).1,
    rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) u,
    rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) v] with ξ hb hu hv
  rw [hb, hu, hv, RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← Complex.star_def]
  have hexp : Complex.exp (-2 * Real.pi * I * ((t : ℂ) + (2 * Real.pi : ℂ) * I) * (totalRapDual n ξ : ℂ)) =
      (fockWeight n ξ : ℂ) * (fockWeight n ξ : ℂ) * Complex.exp (((-2 * Real.pi * t * totalRapDual n ξ : ℝ) : ℂ) * I) := by
    unfold fockWeight
    rw [← Complex.ofReal_mul, ← Real.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast
    linear_combination -4 * (Real.pi : ℂ) ^ 2 * (totalRapDual n ξ : ℂ) * Complex.I_sq
  rw [hexp]; ring

/-! ### Section 2: Full Fock-Space KMS Analytic Strip Function -/

/-- `n`-particle sector contribution to the KMS analytic strip function `F_{χ, φ}(z)`. -/
def kmsSectorFn {m : ℝ} (hm : 0 < m) (n : ℕ) (χ φ : fockDeltaHalfDomain hm) (z : ℂ) : ℂ :=
  kmsSectorFnAux hm n (χ.1 n) (φ.1 n) z

/-- Full Fock-space KMS analytic strip function `F_{χ, φ}(z)` on `0 ≤ Im z ≤ 2π`. -/
def kmsStripFn {m : ℝ} (hm : 0 < m) (χ φ : fockDeltaHalfDomain hm) (z : ℂ) : ℂ :=
  ∑' n : ℕ, kmsSectorFn hm n χ φ z

private lemma summable_kms_majorant {m : ℝ} (hm : 0 < m) (χ φ : fockDeltaHalfDomain hm) :
    Summable fun n : ℕ => ‖χ.1 n‖ * ‖φ.1 n‖ + ‖(fockDeltaHalf hm χ) n‖ * ‖(fockDeltaHalf hm φ) n‖ := by
  have h1 := (bosonicFockHilbert_summable_norm_sq m χ.1).add (bosonicFockHilbert_summable_norm_sq m φ.1)
  have h2 := (bosonicFockHilbert_summable_norm_sq m (fockDeltaHalf hm χ)).add
    (bosonicFockHilbert_summable_norm_sq m (fockDeltaHalf hm φ))
  refine (h1.add h2).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
  nlinarith [sq_nonneg (‖χ.1 n‖ - ‖φ.1 n‖), sq_nonneg (‖(fockDeltaHalf hm χ) n‖ - ‖(fockDeltaHalf hm φ) n‖)]

lemma norm_kmsSectorFn_le {m : ℝ} (hm : 0 < m) (n : ℕ) (χ φ : fockDeltaHalfDomain hm)
    {z : ℂ} (hz : z ∈ kmsClosedStrip) :
    ‖kmsSectorFn hm n χ φ z‖ ≤ ‖χ.1 n‖ * ‖φ.1 n‖ + ‖(fockDeltaHalf hm χ) n‖ * ‖(fockDeltaHalf hm φ) n‖ :=
  norm_kmsSectorFnAux_le hm n ⟨χ.1 n, χ.2.1 n⟩ ⟨φ.1 n, φ.2.1 n⟩ hz

/-- **Boundedness & Continuity of `kmsStripFn` on the Closed Strip `0 ≤ Im z ≤ 2π`:** -/
theorem kmsStripFn_bounded_continuousOn {m : ℝ} (hm : 0 < m) (χ φ : fockDeltaHalfDomain hm) :
    (∀ z ∈ kmsClosedStrip, ‖kmsStripFn hm χ φ z‖ ≤
      ∑' n : ℕ, (‖χ.1 n‖ * ‖φ.1 n‖ + ‖(fockDeltaHalf hm χ) n‖ * ‖(fockDeltaHalf hm φ) n‖)) ∧
    ContinuousOn (kmsStripFn hm χ φ) kmsClosedStrip := by
  have hsum := summable_kms_majorant hm χ φ
  refine ⟨fun z hz => (norm_tsum_le_tsum_norm (hsum.of_nonneg_of_le (fun _ => norm_nonneg _)
      fun n => norm_kmsSectorFn_le hm n χ φ hz)).trans
      ((hsum.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => norm_kmsSectorFn_le hm n χ φ hz).tsum_le_tsum
        (fun n => norm_kmsSectorFn_le hm n χ φ hz) hsum), ?_⟩
  exact continuousOn_tsum (fun n => continuousOn_kmsSectorFnAux hm n ⟨χ.1 n, χ.2.1 n⟩ ⟨φ.1 n, φ.2.1 n⟩)
    hsum fun n z hz => norm_kmsSectorFn_le hm n χ φ hz

/-- **Holomorphy of `kmsStripFn` on the Open Strip `0 < Im z < 2π`:** -/
theorem kmsStripFn_differentiableOn {m : ℝ} (hm : 0 < m) (χ φ : fockDeltaHalfDomain hm) :
    DifferentiableOn ℂ (kmsStripFn hm χ φ) kmsOpenStrip := by
  intro z₀ hz₀
  set δ : ℝ := min (z₀.im / 2) ((2 * Real.pi - z₀.im) / 2)
  have hδ : 0 < δ := lt_min (by linarith [hz₀.1]) (by linarith [hz₀.2])
  have hball_im (w : ℂ) (hw : w ∈ Metric.ball z₀ δ) : δ ≤ w.im ∧ w.im ≤ 2 * Real.pi - δ := by
    have hdist : |w.im - z₀.im| < δ := (Complex.abs_im_le_norm (w - z₀)).trans_lt (by simpa [dist_eq_norm] using hw)
    rw [abs_lt] at hdist
    have h1 : δ ≤ z₀.im / 2 := min_le_left _ _
    have h2 : δ ≤ (2 * Real.pi - z₀.im) / 2 := min_le_right _ _
    constructor <;> linarith
  have hsum_z0 : Summable fun n : ℕ => kmsSectorFn hm n χ φ z₀ :=
    Summable.of_norm ((summable_kms_majorant hm χ φ).of_nonneg_of_le (fun _ => norm_nonneg _)
      fun n => norm_kmsSectorFn_le hm n χ φ ⟨hz₀.1.le, hz₀.2.le⟩)
  have hdiff_at := hasDerivAt_tsum_of_isPreconnected
    (g := fun n z => kmsSectorFn hm n χ φ z)
    (g' := fun n z => dKmsSectorFnAux hm n (χ.1 n) (φ.1 n) z)
    (u := fun n => (1 / δ) * (‖χ.1 n‖ * ‖φ.1 n‖ + ‖(fockDeltaHalf hm χ) n‖ * ‖(fockDeltaHalf hm φ) n‖))
    (t := Metric.ball z₀ δ) (y₀ := z₀) (y := z₀)
    ((summable_kms_majorant hm χ φ).mul_left (1 / δ))
    Metric.isOpen_ball (convex_ball z₀ δ).isPreconnected
    (fun n z hz => (hasDerivAt_kmsSectorFnAux hm n ⟨χ.1 n, χ.2.1 n⟩ ⟨φ.1 n, φ.2.1 n⟩ hδ hball_im hz).1)
    (fun n z hz => (hasDerivAt_kmsSectorFnAux hm n ⟨χ.1 n, χ.2.1 n⟩ ⟨φ.1 n, φ.2.1 n⟩ hδ hball_im hz).2)
    (Metric.mem_ball_self hδ) hsum_z0 (Metric.mem_ball_self hδ)
  exact hdiff_at.differentiableAt.differentiableWithinAt

/-! ### Section 3: Boundary Values & Exact `β = 2π` Boost KMS Theorems for `ℛ(W_R)` and `𝒫(W_R)` -/

theorem kmsStripFn_lower_boundary {m : ℝ} (hm : 0 < m) (χ φ : fockDeltaHalfDomain hm) (t : ℝ) :
    kmsStripFn hm χ φ (t : ℂ) = ⟪χ.1, boostFock hm t φ.1⟫_ℂ :=
  (tsum_congr fun n => kmsSectorFnAux_lower hm n (χ.1 n) (φ.1 n) t).trans
    (lp.inner_eq_tsum (𝕜 := ℂ) χ.1 (boostFock hm t φ.1)).symm

theorem kmsStripFn_upper_boundary {m : ℝ} (hm : 0 < m) (χ φ : fockDeltaHalfDomain hm) (t : ℝ) :
    kmsStripFn hm χ φ ((t : ℂ) + (2 * Real.pi : ℂ) * I) =
      ⟪fockDeltaHalf hm χ, boostFock hm t (fockDeltaHalf hm φ)⟫_ℂ :=
  (tsum_congr fun n => kmsSectorFnAux_upper hm n ⟨χ.1 n, χ.2.1 n⟩ ⟨φ.1 n, φ.2.1 n⟩ t).trans
    (lp.inner_eq_tsum (𝕜 := ℂ) (fockDeltaHalf hm χ) (boostFock hm t (fockDeltaHalf hm φ))).symm

private lemma clmAdj_inner_left' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (x y : E) : ⟪clmAdj A x, y⟫_ℂ = ⟪x, A y⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left A y x

private lemma clmAdj_inner_right' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (x y : E) : ⟪x, clmAdj A y⟫_ℂ = ⟪A x, y⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right A x y

private lemma boostAut_adj_vac {m : ℝ} (hm : 0 < m) (t : ℝ) (B : FockOp m) :
    clmAdj (boostAut hm t B) (bosonicFockVac m) = boostFock hm t (clmAdj B (bosonicFockVac m)) :=
  ext_inner_left ℂ fun Ψ =>
    (clmAdj_inner_right' (boostAut hm t B) Ψ (bosonicFockVac m)).trans <|
    ((boostFock hm t).inner_map_map (B (boostFock hm (-t) Ψ)) (bosonicFockVac m) |>.symm.trans
      (congr_arg (fun v => ⟪boostFock hm t (B (boostFock hm (-t) Ψ)), v⟫_ℂ) (boostFock_vac hm t))).symm.trans <|
    (clmAdj_inner_right' B (boostFock hm (-t) Ψ) (bosonicFockVac m)).symm.trans <|
    ((boostFock hm t).inner_map_map (boostFock hm (-t) Ψ) (clmAdj B (bosonicFockVac m))).symm.trans <|
    congr_arg (fun v => ⟪v, boostFock hm t (clmAdj B (bosonicFockVac m))⟫_ℂ)
      ((boostFock_add hm t (-t) Ψ).symm.trans ((congr_arg (fun r => boostFock hm r Ψ) (add_neg_cancel t)).trans (boostFock_zero hm Ψ)))

/-- **Exact `β = 2π` Boost KMS Condition for the Von Neumann Wedge Algebra `ℛ(W_R)`:**
For all `A, B ∈ ℛ(W_R)`, there exists a bounded continuous function `F` on `0 ≤ Im z ≤ 2π`,
holomorphic on `0 < Im z < 2π`, with `F(t) = ⟪Ω, A (α_t(B) Ω)⟫_ℂ` and
`F(t + 2π i) = ⟪Ω, α_t(B) (A Ω)⟫_ℂ` for all `t ∈ ℝ`. -/
theorem boost_kms_vn_4d {m : ℝ} (hm : 0 < m) {A B : FockOp m}
    (hA : A ∈ wedgeVNAlgR hm) (hB : B ∈ wedgeVNAlgR hm) :
    ∃ F : ℂ → ℂ, (∃ C : ℝ, ∀ z ∈ kmsClosedStrip, ‖F z‖ ≤ C) ∧
      ContinuousOn F kmsClosedStrip ∧ DifferentiableOn ℂ F kmsOpenStrip ∧
      (∀ t : ℝ, F (t : ℂ) = ⟪bosonicFockVac m, A (boostAut hm t B (bosonicFockVac m))⟫_ℂ) ∧
      (∀ t : ℝ, F ((t : ℂ) + (2 * Real.pi : ℂ) * I) =
        ⟪bosonicFockVac m, boostAut hm t B (A (bosonicFockVac m))⟫_ℂ) :=
  let hcommL : wedgeVNAlgR hm ⊆ opCommutant (weylAlgL hm) :=
    opCommutant_anti (weylAlgL_subset_commutant_weylAlgR hm)
  (commutant_weylAlgL_mem_deltaHalfDomain hm (hcommL (wedgeVNAlgR_adjoint hm hA))).elim fun hAd hAeq =>
    (commutant_weylAlgL_mem_deltaHalfDomain hm (hcommL hB)).elim fun hBd hBeq =>
      let χ : fockDeltaHalfDomain hm := ⟨clmAdj A (bosonicFockVac m), hAd⟩
      let φ : fockDeltaHalfDomain hm := ⟨B (bosonicFockVac m), hBd⟩
      let hbc := kmsStripFn_bounded_continuousOn hm χ φ
      let hδχ : fockDeltaHalf hm χ = wedgeConjFock hm (A (bosonicFockVac m)) :=
        ((wedgeConjFock_involutive hm _).symm.trans (congr_arg (wedgeConjFock hm) hAeq)).trans
          (congr_arg (fun T : FockOp m => wedgeConjFock hm (T (bosonicFockVac m))) (clmAdj_adj A))
      let hδφ : fockDeltaHalf hm φ = wedgeConjFock hm (clmAdj B (bosonicFockVac m)) :=
        (wedgeConjFock_involutive hm _).symm.trans (congr_arg (wedgeConjFock hm) hBeq)
      ⟨kmsStripFn hm χ φ, ⟨_, hbc.1⟩, hbc.2, kmsStripFn_differentiableOn hm χ φ,
        fun t => (kmsStripFn_lower_boundary hm χ φ t).trans <|
          (clmAdj_inner_left' A (bosonicFockVac m) (boostFock hm t (B (bosonicFockVac m)))).trans <|
          congr_arg (fun v => ⟪bosonicFockVac m, A (boostFock hm t (B v))⟫_ℂ) (boostFock_vac hm (-t)).symm,
        fun t => (kmsStripFn_upper_boundary hm χ φ t).trans <|
          (congr_arg₂ (fun u v => ⟪u, boostFock hm t v⟫_ℂ) hδχ hδφ).trans <|
          (congr_arg (fun v => ⟪wedgeConjFock hm (A (bosonicFockVac m)), v⟫_ℂ)
            (wedgeConjFock_comm_boost hm t (clmAdj B (bosonicFockVac m))).symm).trans <|
          (wedgeConjFock_inner hm _ _).trans <|
          (congr_arg (fun v => ⟪v, A (bosonicFockVac m)⟫_ℂ) (boostAut_adj_vac hm t B).symm).trans <|
          clmAdj_inner_left' (boostAut hm t B) (bosonicFockVac m) (A (bosonicFockVac m))⟩

/-- **Exact `β = 2π` Boost KMS Condition for the Polynomial Wedge *-Algebra `𝒫(W_R)`:**
For all `A, B ∈ 𝒫(W_R)`, there exists a bounded continuous function `F` on `0 ≤ Im z ≤ 2π`,
holomorphic on `0 < Im z < 2π`, with `F(t) = ⟪A* Ω, U(Λ₁(t)) B Ω⟫_ℂ` and
`F(t + 2π i) = ⟪U(Λ₁(t)) B* Ω, A Ω⟫_ℂ` for all `t ∈ ℝ`. -/
theorem boost_kms_poly_4d {m : ℝ} (hm : 0 < m)
    {A B : bosonicFockDomain m →ₗ[ℂ] bosonicFockDomain m}
    (hA : IsLocalPoly hm rightWedge A) (hB : IsLocalPoly hm rightWedge B) :
    ∃ F : ℂ → ℂ, (∃ C : ℝ, ∀ z ∈ kmsClosedStrip, ‖F z‖ ≤ C) ∧
      ContinuousOn F kmsClosedStrip ∧ DifferentiableOn ℂ F kmsOpenStrip ∧
      (∀ t : ℝ, F (t : ℂ) = ⟪(polyAdj hm hA (vacDom m) : BosonicFockHilbert m),
        boostFock hm t (B (vacDom m) : BosonicFockHilbert m)⟫_ℂ) ∧
      (∀ t : ℝ, F ((t : ℂ) + (2 * Real.pi : ℂ) * I) =
        ⟪boostFock hm t (polyAdj hm hB (vacDom m) : BosonicFockHilbert m),
          (A (vacDom m) : BosonicFockHilbert m)⟫_ℂ) :=
  (poly_mem_fockDeltaHalfDomain hm (polyAdj_mem hm hA)).elim fun hAd hAeq =>
    (poly_mem_fockDeltaHalfDomain hm hB).elim fun hBd hBeq =>
      let χ : fockDeltaHalfDomain hm := ⟨(polyAdj hm hA (vacDom m) : BosonicFockHilbert m), hAd⟩
      let φ : fockDeltaHalfDomain hm := ⟨(B (vacDom m) : BosonicFockHilbert m), hBd⟩
      let hbc := kmsStripFn_bounded_continuousOn hm χ φ
      let hA_adj_adj : polyAdj hm (polyAdj_mem hm hA) = A :=
        polyAdj_unique hm (polyAdj_mem hm hA) fun u v =>
          ((inner_conj_symm _ _).symm.trans (congr_arg (starRingEnd ℂ) (polyAdj_inner hm hA v u).symm)).trans
            (inner_conj_symm _ _)
      let hδχ : fockDeltaHalf hm χ = wedgeConjFock hm (A (vacDom m) : BosonicFockHilbert m) :=
        ((wedgeConjFock_involutive hm _).symm.trans (congr_arg (wedgeConjFock hm) hAeq)).trans
          (congr_arg (fun T : bosonicFockDomain m →ₗ[ℂ] bosonicFockDomain m =>
            wedgeConjFock hm (T (vacDom m) : BosonicFockHilbert m)) hA_adj_adj)
      let hδφ : fockDeltaHalf hm φ = wedgeConjFock hm (polyAdj hm hB (vacDom m) : BosonicFockHilbert m) :=
        (wedgeConjFock_involutive hm _).symm.trans (congr_arg (wedgeConjFock hm) hBeq)
      ⟨kmsStripFn hm χ φ, ⟨_, hbc.1⟩, hbc.2, kmsStripFn_differentiableOn hm χ φ,
        kmsStripFn_lower_boundary hm χ φ,
        fun t => (kmsStripFn_upper_boundary hm χ φ t).trans <|
          (congr_arg₂ (fun u v => ⟪u, boostFock hm t v⟫_ℂ) hδχ hδφ).trans <|
          (congr_arg (fun v => ⟪wedgeConjFock hm (A (vacDom m) : BosonicFockHilbert m), v⟫_ℂ)
            (wedgeConjFock_comm_boost hm t _).symm).trans <|
          wedgeConjFock_inner hm _ _⟩

private lemma poincareTestAct_boost_conj (t : ℝ) (g : TestFn4D) :
    poincareTestAct ⟨boost01SL2C t, 0⟩ (conjTestFn g) =
      conjTestFn (poincareTestAct ⟨boost01SL2C t, 0⟩ g) := by
  ext x; simp [poincareTestAct, conjTestFn_apply]

private lemma boostFock_field_vac {m : ℝ} (hm : 0 < m) (t : ℝ) (g : TestFn4D) :
    boostFock hm t (freeScalarDomainOp hm g (vacDom m) : BosonicFockHilbert m) =
      (freeScalarDomainOp hm (poincareTestAct ⟨boost01SL2C t, 0⟩ g) (vacDom m) : BosonicFockHilbert m) :=
  (boostFock_domainOp hm t g (vacDom m)).trans
    (congr_arg (fun d : bosonicFockDomain m =>
      (freeScalarDomainOp hm (poincareTestAct ⟨boost01SL2C t, 0⟩ g) d : BosonicFockHilbert m))
      (Subtype.ext (boostFock_vac hm t)))

private lemma field_inner_adj_vac {m : ℝ} (hm : 0 < m) (h : TestFn4D) (v : bosonicFockDomain m) :
    ⟪(freeScalarDomainOp hm (conjTestFn h) (vacDom m) : BosonicFockHilbert m), (v : BosonicFockHilbert m)⟫_ℂ =
      ⟪bosonicFockVac m, (freeScalarDomainOp hm h v : BosonicFockHilbert m)⟫_ℂ :=
  (freeScalarDomainOp_adj hm (conjTestFn h) (vacDom m) v).trans
    (congr_arg (fun k : TestFn4D => ⟪bosonicFockVac m, (freeScalarDomainOp hm k v : BosonicFockHilbert m)⟫_ℂ)
      (by ext x; simp [conjTestFn_apply]))

/-- **Explicit Smeared-Field 2-Point `β = 2π` Boost KMS Condition:**
For any `f, g : TestFn4D` supported in `rightWedge`, `F(t) = ⟪Ω, φ(f) φ(Λ₁(t) g) Ω⟫_ℂ` and
`F(t + 2π i) = ⟪Ω, φ(Λ₁(t) g) φ(f) Ω⟫_ℂ`. -/
theorem boost_kms_field_4d {m : ℝ} (hm : 0 < m) {f g : TestFn4D}
    (hf : Function.support f ⊆ rightWedge) (hg : Function.support g ⊆ rightWedge) :
    ∃ F : ℂ → ℂ, (∃ C : ℝ, ∀ z ∈ kmsClosedStrip, ‖F z‖ ≤ C) ∧
      ContinuousOn F kmsClosedStrip ∧ DifferentiableOn ℂ F kmsOpenStrip ∧
      (∀ t : ℝ, F (t : ℂ) = ⟪bosonicFockVac m,
        (freeScalarDomainOp hm f (freeScalarDomainOp hm (poincareTestAct ⟨boost01SL2C t, 0⟩ g) (vacDom m)) :
          BosonicFockHilbert m)⟫_ℂ) ∧
      (∀ t : ℝ, F ((t : ℂ) + (2 * Real.pi : ℂ) * I) = ⟪bosonicFockVac m,
        (freeScalarDomainOp hm (poincareTestAct ⟨boost01SL2C t, 0⟩ g) (freeScalarDomainOp hm f (vacDom m)) :
          BosonicFockHilbert m)⟫_ℂ) :=
  (boost_kms_poly_4d hm (IsLocalPoly.field f hf) (IsLocalPoly.field g hg)).elim fun F hF =>
    let hadj_f : polyAdj hm (IsLocalPoly.field f hf) = freeScalarDomainOp hm (conjTestFn f) :=
      polyAdj_unique hm (IsLocalPoly.field f hf) (freeScalarDomainOp_adj hm f)
    let hadj_g : polyAdj hm (IsLocalPoly.field g hg) = freeScalarDomainOp hm (conjTestFn g) :=
      polyAdj_unique hm (IsLocalPoly.field g hg) (freeScalarDomainOp_adj hm g)
    ⟨F, hF.1, hF.2.1, hF.2.2.1,
      fun t => (hF.2.2.2.1 t).trans <|
        (congr_arg₂ (fun u v => ⟪u, v⟫_ℂ)
          (congr_arg (fun T : bosonicFockDomain m →ₗ[ℂ] bosonicFockDomain m => (T (vacDom m) : BosonicFockHilbert m)) hadj_f)
          (boostFock_field_vac hm t g)).trans <|
        field_inner_adj_vac hm f (freeScalarDomainOp hm (poincareTestAct ⟨boost01SL2C t, 0⟩ g) (vacDom m)),
      fun t => (hF.2.2.2.2 t).trans <|
        (congr_arg (fun u => ⟪u, (freeScalarDomainOp hm f (vacDom m) : BosonicFockHilbert m)⟫_ℂ)
          ((congr_arg (boostFock hm t)
            (congr_arg (fun T : bosonicFockDomain m →ₗ[ℂ] bosonicFockDomain m => (T (vacDom m) : BosonicFockHilbert m)) hadj_g)).trans <|
          (boostFock_field_vac hm t (conjTestFn g)).trans <|
          congr_arg (fun k : TestFn4D => (freeScalarDomainOp hm k (vacDom m) : BosonicFockHilbert m))
            (poincareTestAct_boost_conj t g))).trans <|
        field_inner_adj_vac hm (poincareTestAct ⟨boost01SL2C t, 0⟩ g) (freeScalarDomainOp hm f (vacDom m))⟩

end
end SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
