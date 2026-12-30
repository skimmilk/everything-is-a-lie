/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D.DiracCARVonNeumannBW4D

/-!
# Fermionic `β = 2π` Rindler Boost KMS Condition on `ℛ_CAR(W_R)` and `𝒜_CAR(W_R)`

Proves the exact Bratteli–Robinson analytic-strip KMS boundary condition at inverse boost
temperature `β = 2π` for the Dirac vacuum state `ω(X) = ⟪Ω, X Ω⟫_ℂ` under the forward right-wedge
Rindler boost automorphism `α_t(X) = U(Λ₁(t)) X U(Λ₁(-t))` (`diracBoostAut hm t`).

## Sign Convention & Physical Scope
- **Boost sign convention:** `boost01SL2C t` acts as forward Rindler time evolution on `rightWedge`.
  In `n`-particle Dirac Fourier–rapidity space, `U_n(Λ₁(t))` multiplies every spin/charge slice by
  `exp(-2π i t ∑_k ξ(k, 0))`, matching `Δ^{it} = U(Λ₁(-2π t))` and `Δ^{1/2} = exp(2π² ∑_k ξ(k, 0))`.
- **No extra fermionic minus sign:** Because the vacuum Tomita involution `S(A Ω) = A† Ω` has no
  parity sign twist on the vacuum state, `F(t) = ⟪Ω, A α_t(B) Ω⟫_ℂ` and
  `F(t + 2π i) = ⟪Ω, α_t(B) A Ω⟫_ℂ` hold with a `+` sign for **all** operators `A, B ∈ ℛ_CAR(W_R)`
  (both bosonic/even and fermionic/odd, including `ψ_α(f)` and `ψ_α†(f)`).
- **Analytic strip:** `kmsClosedStrip = { z : ℂ | 0 ≤ z.im ∧ z.im ≤ 2 * Real.pi }`, with open
  interior `kmsOpenStrip = { z : ℂ | 0 < z.im ∧ z.im < 2 * Real.pi }`.
- **Physical interpretation:** The Unruh temperature `T_U = a / (2π)` measured by a uniformly
  accelerated observer of proper acceleration `a` (proper time `τ = t / a`) is a physical
  interpretation of the machine-checked `β = 2π` boost KMS periodicity proved here.
-/

namespace SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Set
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Elementary Strip Bounds & Per-Sector Analytic Kernel -/

/-- Closed and open KMS analytic strips of width `β = 2π`. -/
def kmsClosedStrip : Set ℂ := { z : ℂ | 0 ≤ z.im ∧ z.im ≤ 2 * Real.pi }
def kmsOpenStrip : Set ℂ := { z : ℂ | 0 < z.im ∧ z.im < 2 * Real.pi }

/-- Per-sector KMS analytic strip kernel on `SectorLp (diracModeMeasure m) false n`. -/
def diracKmsSectorKernel {m : ℝ} (hm : 0 < m) (n : ℕ)
    (u v : SectorLp (diracModeMeasure m) false n) (z : ℂ) : ℂ :=
  ∑ bs : Fin n → Bool × Fin 2,
    ∫ ξ : E3N n, Complex.exp (-2 * Real.pi * I * z * (totalRapDual n ξ : ℂ)) *
      (star (diracRapidityFourierN hm n u.1 bs ξ) * diracRapidityFourierN hm n v.1 bs ξ)

/-- `n`-particle sector contribution to the fermionic KMS analytic strip function `F_{χ, φ}(z)`. -/
def diracKmsSectorFn {m : ℝ} (hm : 0 < m) (n : ℕ) (χ φ : diracFockDeltaHalfDomain hm) (z : ℂ) : ℂ :=
  diracKmsSectorKernel hm n (χ.1 n) (φ.1 n) z

/-- Full fermionic Fock-space KMS analytic strip function `F_{χ, φ}(z)` on `0 ≤ Im z ≤ 2π`. -/
def diracKmsStripFn {m : ℝ} (hm : 0 < m) (χ φ : diracFockDeltaHalfDomain hm) (z : ℂ) : ℂ :=
  ∑' n : ℕ, diracKmsSectorFn hm n χ φ z

private lemma norm_exp_dirac_kms (z : ℂ) (K : ℝ) :
    ‖Complex.exp (-2 * Real.pi * I * z * (K : ℂ))‖ = Real.exp (2 * Real.pi * z.im * K) := by
  rw [Complex.norm_exp]; congr 1
  rw [← Complex.re_add_im z]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

private lemma norm_deriv_dirac_kms (z : ℂ) (K : ℝ) :
    ‖(-2 * Real.pi * I * (K : ℂ)) * Complex.exp (-2 * Real.pi * I * z * (K : ℂ))‖ =
      (2 * Real.pi * |K|) * Real.exp (2 * Real.pi * z.im * K) := by
  rw [norm_mul, norm_exp_dirac_kms]
  congr 1
  rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
    Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, mul_one]

private lemma dirac_exp_strip_le (K : ℝ) {θ : ℝ} (h0 : 0 ≤ θ) (h2π : θ ≤ 2 * Real.pi) :
    Real.exp (2 * Real.pi * θ * K) ≤ 1 + Real.exp (4 * Real.pi ^ 2 * K) := by
  by_cases hK : 0 ≤ K
  · have hle : 2 * Real.pi * θ * K ≤ 4 * Real.pi ^ 2 * K := by
      have h1 : 2 * Real.pi * θ ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_pos]
      exact mul_le_mul_of_nonneg_right h1 hK
    linarith [Real.exp_le_exp.mpr hle]
  · have hK' : K < 0 := not_le.mp hK
    have hle : 2 * Real.pi * θ * K ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) h0) hK'.le
    linarith [Real.exp_le_one_iff.mpr hle, Real.exp_pos (4 * Real.pi ^ 2 * K)]

private lemma dirac_abs_mul_exp_strip_le (K : ℝ) {θ δ : ℝ} (hδ : 0 < δ)
    (hlo : δ ≤ θ) (hhi : θ ≤ 2 * Real.pi - δ) :
    (2 * Real.pi * |K|) * Real.exp (2 * Real.pi * θ * K) ≤
      (1 / δ) * (1 + Real.exp (4 * Real.pi ^ 2 * K)) := by
  by_cases hK : 0 ≤ K
  · rw [abs_of_nonneg hK]
    have h1 : 2 * Real.pi * δ * K ≤ Real.exp (2 * Real.pi * δ * K) := by
      linarith [Real.add_one_le_exp (2 * Real.pi * δ * K)]
    have hle : 2 * Real.pi * (θ + δ) * K ≤ 4 * Real.pi ^ 2 * K := by
      have hθ : 2 * Real.pi * (θ + δ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_pos]
      exact mul_le_mul_of_nonneg_right hθ hK
    have h2 : (2 * Real.pi * δ * K) * Real.exp (2 * Real.pi * θ * K) ≤ Real.exp (4 * Real.pi ^ 2 * K) := by
      calc (2 * Real.pi * δ * K) * Real.exp (2 * Real.pi * θ * K)
          ≤ Real.exp (2 * Real.pi * δ * K) * Real.exp (2 * Real.pi * θ * K) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (2 * Real.pi * (θ + δ) * K) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (4 * Real.pi ^ 2 * K) := Real.exp_le_exp.mpr hle
    have h3 : (2 * Real.pi * K) * Real.exp (2 * Real.pi * θ * K) ≤ (1 / δ) * Real.exp (4 * Real.pi ^ 2 * K) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hδ]; linarith
    linarith [show (0 : ℝ) ≤ 1 / δ by positivity]
  · have hK' : K < 0 := not_le.mp hK
    rw [abs_of_neg hK']
    have h1 : 2 * Real.pi * δ * (-K) ≤ Real.exp (2 * Real.pi * δ * (-K)) := by
      linarith [Real.add_one_le_exp (2 * Real.pi * δ * (-K))]
    have hle : 2 * Real.pi * (θ - δ) * K ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) (by linarith)) hK'.le
    have h2 : (2 * Real.pi * δ * (-K)) * Real.exp (2 * Real.pi * θ * K) ≤ 1 := by
      calc (2 * Real.pi * δ * (-K)) * Real.exp (2 * Real.pi * θ * K)
          ≤ Real.exp (2 * Real.pi * δ * (-K)) * Real.exp (2 * Real.pi * θ * K) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (2 * Real.pi * (θ - δ) * K) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ 1 := Real.exp_le_one_iff.mpr hle
    have h3 : (2 * Real.pi * (-K)) * Real.exp (2 * Real.pi * θ * K) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ]; linarith
    linarith [show (0 : ℝ) ≤ (1 / δ) * Real.exp (4 * Real.pi ^ 2 * K) by positivity]

private lemma dirac_slice_L2_cs {m : ℝ} (hm : 0 < m) (n : ℕ)
    (u v : SectorLp (diracModeMeasure m) false n) (bs : Fin n → Bool × Fin 2) :
    (∫ ξ : E3N n, ‖star (diracRapidityFourierN hm n u.1 bs ξ) * diracRapidityFourierN hm n v.1 bs ξ‖) ≤
      (‖diracRapidityFourierN hm n u.1 bs‖ ^ 2 + ‖diracRapidityFourierN hm n v.1 bs‖ ^ 2) / 2 := by
  have heq : (fun ξ : E3N n => ‖star (diracRapidityFourierN hm n u.1 bs ξ) * diracRapidityFourierN hm n v.1 bs ξ‖) =
      fun ξ => ‖diracRapidityFourierN hm n u.1 bs ξ‖ * ‖diracRapidityFourierN hm n v.1 bs ξ‖ :=
    funext fun ξ => by rw [norm_mul, norm_star]
  rw [heq]
  have hmem (w : Lp ℂ 2 (volume : Measure (E3N n))) :
      MemLp (fun ξ : E3N n => ‖w ξ‖) (ENNReal.ofReal 2) volume := by
    simpa [ENNReal.ofReal_ofNat] using (Lp.memLp w).norm
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2) Real.HolderConjugate.two_two
    (ae_of_all _ fun ξ => norm_nonneg _) (ae_of_all _ fun ξ => norm_nonneg _)
    (hmem (diracRapidityFourierN hm n u.1 bs)) (hmem (diracRapidityFourierN hm n v.1 bs))
  have hL2 (w : Lp ℂ 2 (volume : Measure (E3N n))) :
      (∫ ξ : E3N n, ‖w ξ‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = ‖w‖ := by
    have h2 : (∫ ξ : E3N n, ‖w ξ‖ ^ (2 : ℝ)) = ‖w‖ ^ 2 := by
      rw [lp_norm_sq_eq_integral']; exact integral_congr_ae (ae_of_all _ fun ξ => by norm_cast)
    rw [h2, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg w)]
  rw [hL2, hL2] at hcs
  nlinarith [sq_nonneg (‖diracRapidityFourierN hm n u.1 bs‖ - ‖diracRapidityFourierN hm n v.1 bs‖)]

private lemma ae_exp_mul_norm_slice {m : ℝ} (hm : 0 < m) (n : ℕ)
    (u v : diracSectorDeltaHalfDomain hm n) (bs : Fin n → Bool × Fin 2) :
    (fun ξ : E3N n => Real.exp (4 * Real.pi ^ 2 * totalRapDual n ξ) *
        ‖star (diracRapidityFourierN hm n u.1.1 bs ξ) * diracRapidityFourierN hm n v.1.1 bs ξ‖) =ᵐ[volume]
      fun ξ => ‖star (diracRapidityFourierN hm n (diracSectorDeltaHalf hm n u).1 bs ξ) *
        diracRapidityFourierN hm n (diracSectorDeltaHalf hm n v).1 bs ξ‖ := by
  have hmul (a : ℝ) (z₁ z₂ : ℂ) (ha : 0 ≤ a) :
      (a * a) * ‖star z₁ * z₂‖ = ‖star ((a : ℂ) * z₁) * ((a : ℂ) * z₂)‖ := by
    have ha' : star (a : ℂ) = (a : ℂ) := Complex.conj_ofReal a
    rw [star_mul', ha', norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ha]; ring
  filter_upwards [diracRapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) u bs,
    diracRapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) v bs] with ξ h1 h2
  have hsq : fockWeight n ξ * fockWeight n ξ = Real.exp (4 * Real.pi ^ 2 * totalRapDual n ξ) := by
    unfold fockWeight; rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2, ← hsq]
  exact hmul (fockWeight n ξ) _ _ (fockWeight_pos n ξ).le

private lemma integrable_dirac_kms_slice_sector {m : ℝ} (hm : 0 < m) (n : ℕ)
    (u v : diracSectorDeltaHalfDomain hm n) (bs : Fin n → Bool × Fin 2) :
    Integrable (fun ξ : E3N n =>
      (1 + Real.exp (4 * Real.pi ^ 2 * totalRapDual n ξ)) *
        ‖star (diracRapidityFourierN hm n u.1.1 bs ξ) * diracRapidityFourierN hm n v.1.1 bs ξ‖) volume ∧
    (∫ ξ : E3N n, (1 + Real.exp (4 * Real.pi ^ 2 * totalRapDual n ξ)) *
        ‖star (diracRapidityFourierN hm n u.1.1 bs ξ) * diracRapidityFourierN hm n v.1.1 bs ξ‖) ≤
      (‖diracRapidityFourierN hm n u.1.1 bs‖ ^ 2 + ‖diracRapidityFourierN hm n v.1.1 bs‖ ^ 2 +
       ‖diracRapidityFourierN hm n (diracSectorDeltaHalf hm n u).1 bs‖ ^ 2 +
       ‖diracRapidityFourierN hm n (diracSectorDeltaHalf hm n v).1 bs‖ ^ 2) / 2 := by
  have hi0 : Integrable (fun ξ : E3N n => ‖star (diracRapidityFourierN hm n u.1.1 bs ξ) *
      diracRapidityFourierN hm n v.1.1 bs ξ‖) volume :=
    (L2.integrable_inner (𝕜 := ℂ) (diracRapidityFourierN hm n u.1.1 bs)
      (diracRapidityFourierN hm n v.1.1 bs)).norm.congr
      (ae_of_all _ fun ξ => by dsimp only; rw [RCLike.inner_apply, ← Complex.star_def, mul_comm])
  have haeδ := ae_exp_mul_norm_slice hm n u v bs
  have hiδ : Integrable (fun ξ : E3N n => Real.exp (4 * Real.pi ^ 2 * totalRapDual n ξ) *
      ‖star (diracRapidityFourierN hm n u.1.1 bs ξ) * diracRapidityFourierN hm n v.1.1 bs ξ‖) volume :=
    ((L2.integrable_inner (𝕜 := ℂ) (diracRapidityFourierN hm n (diracSectorDeltaHalf hm n u).1 bs)
      (diracRapidityFourierN hm n (diracSectorDeltaHalf hm n v).1 bs)).norm.congr
      (ae_of_all _ fun ξ => by dsimp only; rw [RCLike.inner_apply, ← Complex.star_def, mul_comm])).congr haeδ.symm
  refine ⟨(hi0.add hiδ).congr (ae_of_all _ fun ξ => by simp only [Pi.add_apply]; ring), ?_⟩
  have hadd : (∫ ξ : E3N n, (1 + Real.exp (4 * Real.pi ^ 2 * totalRapDual n ξ)) *
      ‖star (diracRapidityFourierN hm n u.1.1 bs ξ) * diracRapidityFourierN hm n v.1.1 bs ξ‖) =
      (∫ ξ : E3N n, ‖star (diracRapidityFourierN hm n u.1.1 bs ξ) * diracRapidityFourierN hm n v.1.1 bs ξ‖) +
      (∫ ξ : E3N n, ‖star (diracRapidityFourierN hm n (diracSectorDeltaHalf hm n u).1 bs ξ) *
        diracRapidityFourierN hm n (diracSectorDeltaHalf hm n v).1 bs ξ‖) := by
    rw [← integral_congr_ae haeδ, ← integral_add hi0 hiδ]
    exact integral_congr_ae (ae_of_all _ fun ξ => by dsimp only; ring)
  rw [hadd]
  have h1 := dirac_slice_L2_cs hm n u.1 v.1 bs
  have h2 := dirac_slice_L2_cs hm n (diracSectorDeltaHalf hm n u) (diracSectorDeltaHalf hm n v) bs
  linarith

private lemma sum_slice_bounds_sector {m : ℝ} (hm : 0 < m) (n : ℕ)
    (u v : diracSectorDeltaHalfDomain hm n) :
    (∑ bs : Fin n → Bool × Fin 2,
      (‖diracRapidityFourierN hm n u.1.1 bs‖ ^ 2 + ‖diracRapidityFourierN hm n v.1.1 bs‖ ^ 2 +
       ‖diracRapidityFourierN hm n (diracSectorDeltaHalf hm n u).1 bs‖ ^ 2 +
       ‖diracRapidityFourierN hm n (diracSectorDeltaHalf hm n v).1 bs‖ ^ 2) / 2) =
      (‖u.1‖ ^ 2 + ‖v.1‖ ^ 2 + ‖diracSectorDeltaHalf hm n u‖ ^ 2 + ‖diracSectorDeltaHalf hm n v‖ ^ 2) / 2 := by
  have hnorm (w : SectorLp (diracModeMeasure m) false n) :
      (∑ bs : Fin n → Bool × Fin 2, ‖diracRapidityFourierN hm n w.1 bs‖ ^ 2) = ‖w‖ ^ 2 := by
    change _ = ‖w.1‖ ^ 2; rw [← (diracRapidityFourierN hm n).norm_map, PiLp.norm_sq_eq_of_L2]
  simp_rw [← Finset.sum_div, Finset.sum_add_distrib, hnorm]

private lemma norm_diracKmsSectorKernel_le {m : ℝ} (hm : 0 < m) (n : ℕ)
    (u v : diracSectorDeltaHalfDomain hm n) {z : ℂ} (hz : z ∈ kmsClosedStrip) :
    ‖diracKmsSectorKernel hm n u.1 v.1 z‖ ≤
      (‖u.1‖ ^ 2 + ‖v.1‖ ^ 2 + ‖diracSectorDeltaHalf hm n u‖ ^ 2 + ‖diracSectorDeltaHalf hm n v‖ ^ 2) / 2 := by
  unfold diracKmsSectorKernel
  calc ‖∑ bs : Fin n → Bool × Fin 2, ∫ ξ : E3N n, Complex.exp (-2 * Real.pi * I * z * (totalRapDual n ξ : ℂ)) *
          (star (diracRapidityFourierN hm n u.1.1 bs ξ) * diracRapidityFourierN hm n v.1.1 bs ξ)‖
      ≤ ∑ bs : Fin n → Bool × Fin 2, ‖∫ ξ : E3N n, Complex.exp (-2 * Real.pi * I * z * (totalRapDual n ξ : ℂ)) *
          (star (diracRapidityFourierN hm n u.1.1 bs ξ) * diracRapidityFourierN hm n v.1.1 bs ξ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ bs : Fin n → Bool × Fin 2,
          (‖diracRapidityFourierN hm n u.1.1 bs‖ ^ 2 + ‖diracRapidityFourierN hm n v.1.1 bs‖ ^ 2 +
           ‖diracRapidityFourierN hm n (diracSectorDeltaHalf hm n u).1 bs‖ ^ 2 +
           ‖diracRapidityFourierN hm n (diracSectorDeltaHalf hm n v).1 bs‖ ^ 2) / 2 := by
        refine Finset.sum_le_sum fun bs _ => (norm_integral_le_integral_norm _).trans ?_
        have hdom := integrable_dirac_kms_slice_sector hm n u v bs
        refine (integral_mono_ae ?_ hdom.1 (ae_of_all _ fun ξ => by
          rw [norm_mul, norm_exp_dirac_kms]
          exact mul_le_mul_of_nonneg_right (dirac_exp_strip_le _ hz.1 hz.2) (norm_nonneg _))).trans hdom.2
        exact hdom.1.mono'
          (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_totalRapDual n)))).aestronglyMeasurable.mul
            ((Lp.aestronglyMeasurable _).star.mul (Lp.aestronglyMeasurable _))).norm)
          (ae_of_all _ fun ξ => by
            rw [norm_norm, norm_mul, norm_exp_dirac_kms]
            exact mul_le_mul_of_nonneg_right (dirac_exp_strip_le _ hz.1 hz.2) (norm_nonneg _))
    _ = _ := sum_slice_bounds_sector hm n u v

private lemma diracKmsSectorKernel_continuousOn {m : ℝ} (hm : 0 < m) (n : ℕ)
    (u v : diracSectorDeltaHalfDomain hm n) :
    ContinuousOn (diracKmsSectorKernel hm n u.1 v.1) kmsClosedStrip :=
  continuousOn_finsetSum Finset.univ fun bs _ => continuousOn_of_dominated
    (bound := fun ξ => (1 + Real.exp (4 * Real.pi ^ 2 * totalRapDual n ξ)) *
      ‖star (diracRapidityFourierN hm n u.1.1 bs ξ) * diracRapidityFourierN hm n v.1.1 bs ξ‖)
    (fun z _ => (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_totalRapDual n)))).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable _).star.mul (Lp.aestronglyMeasurable _)))
    (fun z hz => ae_of_all _ fun ξ => by
      rw [norm_mul, norm_exp_dirac_kms]
      exact mul_le_mul_of_nonneg_right (dirac_exp_strip_le _ hz.1 hz.2) (norm_nonneg _))
    (integrable_dirac_kms_slice_sector hm n u v bs).1
    (ae_of_all _ fun ξ => ((Complex.continuous_exp.comp ((continuous_const.mul continuous_id).mul continuous_const)).mul
      continuous_const).continuousOn)

private def diracKmsSectorDeriv {m : ℝ} (hm : 0 < m) (n : ℕ)
    (u v : SectorLp (diracModeMeasure m) false n) (z : ℂ) : ℂ :=
  ∑ bs : Fin n → Bool × Fin 2,
    ∫ ξ : E3N n, ((-2 * Real.pi * I * (totalRapDual n ξ : ℂ)) *
      Complex.exp (-2 * Real.pi * I * z * (totalRapDual n ξ : ℂ))) *
      (star (diracRapidityFourierN hm n u.1 bs ξ) * diracRapidityFourierN hm n v.1 bs ξ)

private lemma hasDerivAt_dirac_kms_integrand (K : ℝ) (c : ℂ) (w : ℂ) :
    HasDerivAt (fun s : ℂ => Complex.exp (-2 * Real.pi * I * s * (K : ℂ)) * c)
      (((-2 * Real.pi * I * (K : ℂ)) * Complex.exp (-2 * Real.pi * I * w * (K : ℂ))) * c) w := by
  have hlin : HasDerivAt (fun s : ℂ => -2 * Real.pi * I * s * (K : ℂ)) (-2 * Real.pi * I * (K : ℂ)) w := by
    simpa using ((hasDerivAt_id w).const_mul (-2 * Real.pi * I)).mul_const (K : ℂ)
  simpa [mul_comm, mul_left_comm, mul_assoc] using ((Complex.hasDerivAt_exp _).comp w hlin).mul_const c

private lemma diracKmsSectorKernel_hasDerivAt_and_bound {m : ℝ} (hm : 0 < m) (n : ℕ)
    (u v : diracSectorDeltaHalfDomain hm n) {z₀ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hball_im : ∀ z ∈ Metric.ball z₀ δ, δ ≤ z.im ∧ z.im ≤ 2 * Real.pi - δ)
    {z : ℂ} (hz : z ∈ Metric.ball z₀ δ) :
    HasDerivAt (diracKmsSectorKernel hm n u.1 v.1) (diracKmsSectorDeriv hm n u.1 v.1 z) z ∧
    ‖diracKmsSectorDeriv hm n u.1 v.1 z‖ ≤
      (1 / δ) * ((‖u.1‖ ^ 2 + ‖v.1‖ ^ 2 + ‖diracSectorDeltaHalf hm n u‖ ^ 2 +
        ‖diracSectorDeltaHalf hm n v‖ ^ 2) / 2) := by
  have hslice (bs : Fin n → Bool × Fin 2) :
      HasDerivAt (fun w : ℂ => ∫ ξ : E3N n, Complex.exp (-2 * Real.pi * I * w * (totalRapDual n ξ : ℂ)) *
          (star (diracRapidityFourierN hm n u.1.1 bs ξ) * diracRapidityFourierN hm n v.1.1 bs ξ))
        (∫ ξ : E3N n, ((-2 * Real.pi * I * (totalRapDual n ξ : ℂ)) *
          Complex.exp (-2 * Real.pi * I * z * (totalRapDual n ξ : ℂ))) *
          (star (diracRapidityFourierN hm n u.1.1 bs ξ) * diracRapidityFourierN hm n v.1.1 bs ξ)) z := by
    let g : E3N n → ℂ := fun ξ => star (diracRapidityFourierN hm n u.1.1 bs ξ) * diracRapidityFourierN hm n v.1.1 bs ξ
    have hdom := integrable_dirac_kms_slice_sector hm n u v bs
    have hF_meas (w : ℂ) : AEStronglyMeasurable (fun ξ : E3N n =>
        Complex.exp (-2 * Real.pi * I * w * (totalRapDual n ξ : ℂ)) * g ξ) volume :=
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_totalRapDual n)))).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable _).star.mul (Lp.aestronglyMeasurable _))
    have hF'_meas : AEStronglyMeasurable (fun ξ : E3N n =>
        ((-2 * Real.pi * I * (totalRapDual n ξ : ℂ)) *
          Complex.exp (-2 * Real.pi * I * z * (totalRapDual n ξ : ℂ))) * g ξ) volume :=
      (((Complex.continuous_ofReal.comp (continuous_totalRapDual n)).const_mul _).mul
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_totalRapDual n))))).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable _).star.mul (Lp.aestronglyMeasurable _))
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure (E3N n)))
      (Metric.isOpen_ball.mem_nhds hz)
      (Eventually.of_forall hF_meas)
      (hdom.1.mono' (hF_meas z) (ae_of_all _ fun ξ => by
        rw [norm_mul, norm_exp_dirac_kms]; have him := hball_im z hz
        exact mul_le_mul_of_nonneg_right (dirac_exp_strip_le _ (by linarith) (by linarith)) (norm_nonneg _)))
      hF'_meas
      (ae_of_all _ fun ξ w hw => by
        have him := hball_im w hw
        rw [norm_mul, norm_deriv_dirac_kms, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (dirac_abs_mul_exp_strip_le _ hδ him.1 him.2) (norm_nonneg _))
      (hdom.1.const_mul (1 / δ))
      (ae_of_all _ fun ξ w _ => hasDerivAt_dirac_kms_integrand (totalRapDual n ξ) (g ξ) w)).2
  have hderiv : HasDerivAt (diracKmsSectorKernel hm n u.1 v.1) (diracKmsSectorDeriv hm n u.1 v.1 z) z :=
    HasDerivAt.fun_sum fun bs _ => hslice bs
  have him := hball_im z hz
  have hbd : ‖diracKmsSectorDeriv hm n u.1 v.1 z‖ ≤
      (1 / δ) * ((‖u.1‖ ^ 2 + ‖v.1‖ ^ 2 + ‖diracSectorDeltaHalf hm n u‖ ^ 2 +
        ‖diracSectorDeltaHalf hm n v‖ ^ 2) / 2) := by
    calc ‖diracKmsSectorDeriv hm n u.1 v.1 z‖
        ≤ ∑ bs : Fin n → Bool × Fin 2, ‖∫ ξ : E3N n, ((-2 * Real.pi * I * (totalRapDual n ξ : ℂ)) *
            Complex.exp (-2 * Real.pi * I * z * (totalRapDual n ξ : ℂ))) *
            (star (diracRapidityFourierN hm n u.1.1 bs ξ) * diracRapidityFourierN hm n v.1.1 bs ξ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ bs : Fin n → Bool × Fin 2, (1 / δ) *
            ((‖diracRapidityFourierN hm n u.1.1 bs‖ ^ 2 + ‖diracRapidityFourierN hm n v.1.1 bs‖ ^ 2 +
              ‖diracRapidityFourierN hm n (diracSectorDeltaHalf hm n u).1 bs‖ ^ 2 +
              ‖diracRapidityFourierN hm n (diracSectorDeltaHalf hm n v).1 bs‖ ^ 2) / 2) := by
          refine Finset.sum_le_sum fun bs _ => (norm_integral_le_integral_norm _).trans ?_
          have hdom := integrable_dirac_kms_slice_sector hm n u v bs
          refine (integral_mono_ae ?_ (hdom.1.const_mul (1 / δ)) (ae_of_all _ fun ξ => by
            dsimp only; rw [norm_mul, norm_deriv_dirac_kms, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (dirac_abs_mul_exp_strip_le _ hδ him.1 him.2) (norm_nonneg _))).trans ?_
          · exact (hdom.1.const_mul (1 / δ)).mono'
              (((((Complex.continuous_ofReal.comp (continuous_totalRapDual n)).const_mul _).mul
                (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_totalRapDual n))))).aestronglyMeasurable.mul
                ((Lp.aestronglyMeasurable _).star.mul (Lp.aestronglyMeasurable _))).norm) (ae_of_all _ fun ξ => by
                dsimp only; rw [norm_norm, norm_mul, norm_deriv_dirac_kms, ← mul_assoc]
                exact mul_le_mul_of_nonneg_right (dirac_abs_mul_exp_strip_le _ hδ him.1 him.2) (norm_nonneg _))
          · rw [integral_const_mul]
            exact mul_le_mul_of_nonneg_left hdom.2 (by positivity)
      _ = _ := by rw [← Finset.mul_sum, sum_slice_bounds_sector]
  exact ⟨hderiv, hbd⟩

private lemma diracKmsSectorKernel_lower {m : ℝ} (hm : 0 < m) (n : ℕ)
    (u v : SectorLp (diracModeMeasure m) false n) (t : ℝ) :
    diracKmsSectorKernel hm n u v (t : ℂ) = ⟪u, diracSectorUnitary hm n ⟨boost01SL2C t, 0⟩ v⟫_ℂ := by
  change ∑ bs : Fin n → Bool × Fin 2, ∫ ξ : E3N n, _ =
    ⟪u.1, diracLpUnitary hm n ⟨boost01SL2C t, 0⟩ v.1⟫_ℂ
  rw [← (diracRapidityFourierN hm n).inner_map_map, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun bs _ => ?_
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [diracRapidityFourierN_boost hm n t v.1 bs] with ξ hξ
  rw [hξ, RCLike.inner_apply, ← Complex.star_def]
  have hexp : -2 * Real.pi * I * (t : ℂ) * (totalRapDual n ξ : ℂ) =
      ((-2 * Real.pi * t * totalRapDual n ξ : ℝ) : ℂ) * I := by push_cast; ring
  rw [hexp]; ring

private lemma diracKmsSectorKernel_upper {m : ℝ} (hm : 0 < m) (n : ℕ)
    (u v : diracSectorDeltaHalfDomain hm n) (t : ℝ) :
    diracKmsSectorKernel hm n u.1 v.1 ((t : ℂ) + (2 * Real.pi : ℂ) * I) =
      ⟪diracSectorDeltaHalf hm n u, diracSectorUnitary hm n ⟨boost01SL2C t, 0⟩ (diracSectorDeltaHalf hm n v)⟫_ℂ := by
  change ∑ bs : Fin n → Bool × Fin 2, ∫ ξ : E3N n, _ =
    ⟪(diracSectorDeltaHalf hm n u).1, diracLpUnitary hm n ⟨boost01SL2C t, 0⟩ (diracSectorDeltaHalf hm n v).1⟫_ℂ
  rw [← (diracRapidityFourierN hm n).inner_map_map, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun bs _ => ?_
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [diracRapidityFourierN_boost hm n t (diracSectorDeltaHalf hm n v).1 bs,
    diracRapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) u bs,
    diracRapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) v bs] with ξ hb hu hv
  rw [hb, hu, hv, RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← Complex.star_def]
  have hexp : Complex.exp (-2 * Real.pi * I * ((t : ℂ) + (2 * Real.pi : ℂ) * I) * (totalRapDual n ξ : ℂ)) =
      (fockWeight n ξ : ℂ) * (fockWeight n ξ : ℂ) * Complex.exp (((-2 * Real.pi * t * totalRapDual n ξ : ℝ) : ℂ) * I) := by
    unfold fockWeight
    rw [← Complex.ofReal_mul, ← Real.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast
    linear_combination -4 * (Real.pi : ℂ) ^ 2 * (totalRapDual n ξ : ℂ) * Complex.I_sq
  rw [hexp]; ring

/-! ### Section 2: Full Fock-Space Strip Function, Boundary Values & `β = 2π` Boost KMS Theorems -/

private def diracKmsMaj {m : ℝ} (hm : 0 < m) (χ φ : diracFockDeltaHalfDomain hm) (n : ℕ) : ℝ :=
  (‖χ.1 n‖ ^ 2 + ‖φ.1 n‖ ^ 2 + ‖(diracFockDeltaHalf hm χ) n‖ ^ 2 + ‖(diracFockDeltaHalf hm φ) n‖ ^ 2) / 2

private lemma summable_dirac_kms_maj {m : ℝ} (hm : 0 < m) (χ φ : diracFockDeltaHalfDomain hm) :
    Summable (diracKmsMaj hm χ φ) := by
  have h1 := (fermionicFockHilbert_summable_norm_sq m χ.1).add (fermionicFockHilbert_summable_norm_sq m φ.1)
  have h2 := (fermionicFockHilbert_summable_norm_sq m (diracFockDeltaHalf hm χ)).add
    (fermionicFockHilbert_summable_norm_sq m (diracFockDeltaHalf hm φ))
  exact ((h1.add h2).div_const 2).congr fun n => by unfold diracKmsMaj; ring

lemma norm_diracKmsSectorFn_le {m : ℝ} (hm : 0 < m) (n : ℕ) (χ φ : diracFockDeltaHalfDomain hm)
    {z : ℂ} (hz : z ∈ kmsClosedStrip) :
    ‖diracKmsSectorFn hm n χ φ z‖ ≤ diracKmsMaj hm χ φ n :=
  norm_diracKmsSectorKernel_le hm n ⟨χ.1 n, χ.2.1 n⟩ ⟨φ.1 n, φ.2.1 n⟩ hz

/-- **Boundedness & Continuity of `diracKmsStripFn` on `0 ≤ Im z ≤ 2π`:** -/
theorem diracKmsStripFn_bounded_continuousOn {m : ℝ} (hm : 0 < m) (χ φ : diracFockDeltaHalfDomain hm) :
    (∀ z ∈ kmsClosedStrip, ‖diracKmsStripFn hm χ φ z‖ ≤ ∑' n : ℕ, diracKmsMaj hm χ φ n) ∧
    ContinuousOn (diracKmsStripFn hm χ φ) kmsClosedStrip := by
  have hsum := summable_dirac_kms_maj hm χ φ
  refine ⟨fun z hz => (norm_tsum_le_tsum_norm (hsum.of_nonneg_of_le (fun _ => norm_nonneg _)
      fun n => norm_diracKmsSectorFn_le hm n χ φ hz)).trans
      ((hsum.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => norm_diracKmsSectorFn_le hm n χ φ hz).tsum_le_tsum
        (fun n => norm_diracKmsSectorFn_le hm n χ φ hz) hsum),
    continuousOn_tsum (fun n => diracKmsSectorKernel_continuousOn hm n ⟨χ.1 n, χ.2.1 n⟩ ⟨φ.1 n, φ.2.1 n⟩)
      hsum fun n z hz => norm_diracKmsSectorFn_le hm n χ φ hz⟩

/-- **Holomorphy of `diracKmsStripFn` on `0 < Im z < 2π`:** -/
theorem diracKmsStripFn_differentiableOn {m : ℝ} (hm : 0 < m) (χ φ : diracFockDeltaHalfDomain hm) :
    DifferentiableOn ℂ (diracKmsStripFn hm χ φ) kmsOpenStrip := by
  intro z₀ hz₀
  set δ : ℝ := min (z₀.im / 2) ((2 * Real.pi - z₀.im) / 2)
  have hδ : 0 < δ := lt_min (by linarith [hz₀.1]) (by linarith [hz₀.2])
  have hball_im (z : ℂ) (hz : z ∈ Metric.ball z₀ δ) : δ ≤ z.im ∧ z.im ≤ 2 * Real.pi - δ := by
    have hdist : |z.im - z₀.im| < δ := (Complex.abs_im_le_norm (z - z₀)).trans_lt (by simpa [dist_eq_norm] using hz)
    rw [abs_lt] at hdist
    have h1 : δ ≤ z₀.im / 2 := min_le_left _ _
    have h2 : δ ≤ (2 * Real.pi - z₀.im) / 2 := min_le_right _ _
    constructor <;> linarith
  have hsum_z0 : Summable fun n : ℕ => diracKmsSectorFn hm n χ φ z₀ :=
    Summable.of_norm ((summable_dirac_kms_maj hm χ φ).of_nonneg_of_le (fun _ => norm_nonneg _)
      fun n => norm_diracKmsSectorFn_le hm n χ φ ⟨hz₀.1.le, hz₀.2.le⟩)
  exact (hasDerivAt_tsum_of_isPreconnected
    (g := fun n z => diracKmsSectorFn hm n χ φ z)
    (g' := fun n z => diracKmsSectorDeriv hm n (χ.1 n) (φ.1 n) z)
    (u := fun n => (1 / δ) * diracKmsMaj hm χ φ n)
    (t := Metric.ball z₀ δ) (y₀ := z₀) (y := z₀)
    ((summable_dirac_kms_maj hm χ φ).mul_left (1 / δ))
    Metric.isOpen_ball (convex_ball z₀ δ).isPreconnected
    (fun n z hz => (diracKmsSectorKernel_hasDerivAt_and_bound hm n ⟨χ.1 n, χ.2.1 n⟩ ⟨φ.1 n, φ.2.1 n⟩ hδ hball_im hz).1)
    (fun n z hz => (diracKmsSectorKernel_hasDerivAt_and_bound hm n ⟨χ.1 n, χ.2.1 n⟩ ⟨φ.1 n, φ.2.1 n⟩ hδ hball_im hz).2)
    (Metric.mem_ball_self hδ) hsum_z0 (Metric.mem_ball_self hδ)).differentiableAt.differentiableWithinAt

theorem diracKmsStripFn_lower_boundary {m : ℝ} (hm : 0 < m) (χ φ : diracFockDeltaHalfDomain hm) (t : ℝ) :
    diracKmsStripFn hm χ φ (t : ℂ) = ⟪χ.1, diracBoostFock hm t φ.1⟫_ℂ :=
  (tsum_congr fun n => diracKmsSectorKernel_lower hm n (χ.1 n) (φ.1 n) t).trans
    (lp.inner_eq_tsum (𝕜 := ℂ) χ.1 (diracBoostFock hm t φ.1)).symm

theorem diracKmsStripFn_upper_boundary {m : ℝ} (hm : 0 < m) (χ φ : diracFockDeltaHalfDomain hm) (t : ℝ) :
    diracKmsStripFn hm χ φ ((t : ℂ) + (2 * Real.pi : ℂ) * I) =
      ⟪diracFockDeltaHalf hm χ, diracBoostFock hm t (diracFockDeltaHalf hm φ)⟫_ℂ :=
  (tsum_congr fun n => diracKmsSectorKernel_upper hm n ⟨χ.1 n, χ.2.1 n⟩ ⟨φ.1 n, φ.2.1 n⟩ t).trans
    (lp.inner_eq_tsum (𝕜 := ℂ) (diracFockDeltaHalf hm χ) (diracBoostFock hm t (diracFockDeltaHalf hm φ))).symm

private lemma hilbert_kms_lower_step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B B_t : H →L[ℂ] H) (U : H ≃ₗᵢ[ℂ] H) (Ω : H) (hBtΩ : B_t Ω = U (B Ω)) :
    ⟪A.adjoint Ω, U (B Ω)⟫_ℂ = ⟪Ω, A (B_t Ω)⟫_ℂ := by
  rw [ContinuousLinearMap.adjoint_inner_left, hBtΩ]

private lemma hilbert_kms_upper_step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B B_t : H →L[ℂ] H) (U : H ≃ₗᵢ[ℂ] H) (J : H ≃ₗᵢ⋆[ℂ] H) (Ω : H)
    (hJU : ∀ x, J (U x) = U (J x)) (hJ_inv : ∀ x, J (J x) = x)
    (hJ_inner : ∀ x y, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ)
    (δχ δφ : H) (hAeq : J δχ = A.adjoint.adjoint Ω) (hBeq : J δφ = B.adjoint Ω)
    (hBt_adj : B_t.adjoint Ω = U (B.adjoint Ω)) :
    ⟪δχ, U δφ⟫_ℂ = ⟪Ω, B_t (A Ω)⟫_ℂ := by
  have hδχ : δχ = J (A Ω) := by
    have h1 := congr_arg J hAeq; rw [hJ_inv, ContinuousLinearMap.adjoint_adjoint] at h1; exact h1
  have hδφ : δφ = J (B.adjoint Ω) := by
    have h1 := congr_arg J hBeq; rw [hJ_inv] at h1; exact h1
  rw [hδχ, hδφ, ← hJU, hJ_inner, ← hBt_adj, ContinuousLinearMap.adjoint_inner_left]

/-- **Fermionic `β = 2π` Boost KMS Condition for `ℛ_CAR(W_R)` (Even & Odd Operators, No Extra Minus Sign):**
For all `A, B ∈ ℛ_CAR(W_R)` (including odd fermionic operators), there exists a bounded continuous
function `F` on `0 ≤ Im z ≤ 2π`, holomorphic on `0 < Im z < 2π`, such that for all `t ∈ ℝ`,
`F(t) = ⟪Ω, A (α_t(B) Ω)⟫_ℂ` and `F(t + 2π i) = ⟪Ω, α_t(B) (A Ω)⟫_ℂ`. -/
theorem dirac_boost_kms_vn_4d {m : ℝ} (hm : 0 < m)
    {A B : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m}
    (hA : A ∈ carVNAlgR hm) (hB : B ∈ carVNAlgR hm) :
    ∃ F : ℂ → ℂ, (∃ C : ℝ, ∀ z ∈ kmsClosedStrip, ‖F z‖ ≤ C) ∧
      ContinuousOn F kmsClosedStrip ∧ DifferentiableOn ℂ F kmsOpenStrip ∧
      (∀ t : ℝ, F (t : ℂ) = ⟪fermionicFockVac m, A (diracBoostAut hm t B (fermionicFockVac m))⟫_ℂ) ∧
      (∀ t : ℝ, F ((t : ℂ) + (2 * Real.pi : ℂ) * I) =
        ⟪fermionicFockVac m, diracBoostAut hm t B (A (fermionicFockVac m))⟫_ℂ) :=
  have hcommL : carVNAlgR hm ⊆ diracOpCommutant (carAlgLTwisted hm) :=
    diracOpCommutant_anti (carAlgLTwisted_subset_commutant_carAlgR hm)
  Exists.elim (commutant_carAlgLTwisted_mem_deltaHalfDomain hm (hcommL (carVNAlgR_adjoint hm hA))) fun hAd hAeq =>
  Exists.elim (commutant_carAlgLTwisted_mem_deltaHalfDomain hm (hcommL hB)) fun hBd hBeq =>
    let χ : diracFockDeltaHalfDomain hm := ⟨A.adjoint (fermionicFockVac m), hAd⟩
    let φ : diracFockDeltaHalfDomain hm := ⟨B (fermionicFockVac m), hBd⟩
    let hbc := diracKmsStripFn_bounded_continuousOn hm χ φ
    ⟨diracKmsStripFn hm χ φ, ⟨_, hbc.1⟩, hbc.2, diracKmsStripFn_differentiableOn hm χ φ,
      fun t => (diracKmsStripFn_lower_boundary hm χ φ t).trans
        (hilbert_kms_lower_step A B (diracBoostAut hm t B) (diracBoostFock hm t) (fermionicFockVac m)
          ((diracBoostAut_apply hm t B (fermionicFockVac m)).trans
            (congr_arg (diracBoostFock hm t) (congr_arg B (diracBoostFock_vac hm (-t)))))),
      fun t => (diracKmsStripFn_upper_boundary hm χ φ t).trans
        (hilbert_kms_upper_step A B (diracBoostAut hm t B) (diracBoostFock hm t) (diracWedgeConjFock hm)
          (fermionicFockVac m) (diracWedgeConjFock_comm_boost hm t) (diracWedgeConjFock_involutive hm)
          (diracWedgeConjFock_inner hm) (diracFockDeltaHalf hm χ) (diracFockDeltaHalf hm φ) hAeq hBeq
          (((congr_arg (fun T : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m => T (fermionicFockVac m))
            (diracBoostAut_adjoint hm t B)).trans (diracBoostAut_apply hm t B.adjoint (fermionicFockVac m))).trans
            (congr_arg (diracBoostFock hm t) (congr_arg B.adjoint (diracBoostFock_vac hm (-t))))))⟩

/-- **Fermionic `β = 2π` Boost KMS Condition for `𝒜_CAR(W_R)`:** -/
theorem dirac_boost_kms_carAlg_4d {m : ℝ} (hm : 0 < m)
    {A B : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m}
    (hA : A ∈ carAlgR hm) (hB : B ∈ carAlgR hm) :
    ∃ F : ℂ → ℂ, (∃ C : ℝ, ∀ z ∈ kmsClosedStrip, ‖F z‖ ≤ C) ∧
      ContinuousOn F kmsClosedStrip ∧ DifferentiableOn ℂ F kmsOpenStrip ∧
      (∀ t : ℝ, F (t : ℂ) = ⟪fermionicFockVac m, A (diracBoostAut hm t B (fermionicFockVac m))⟫_ℂ) ∧
      (∀ t : ℝ, F ((t : ℂ) + (2 * Real.pi : ℂ) * I) =
        ⟪fermionicFockVac m, diracBoostAut hm t B (A (fermionicFockVac m))⟫_ℂ) :=
  dirac_boost_kms_vn_4d hm (diracSubset_bicommutant (carAlgR hm) hA) (diracSubset_bicommutant (carAlgR hm) hB)

/-- **Explicit Smeared Dirac Field 2-Point `β = 2π` Boost KMS Condition (`ψ_α†(f)` and `ψ_β(g)`):**
For any `α, β : Fin 4` and `f, g : TestFn4D` supported in `rightWedge`, the charge-conserving
odd-operator 2-point function `F(t) = ⟪Ω, ψ_α†(f) α_t(ψ_β(g)) Ω⟫_ℂ` extends to `0 ≤ Im z ≤ 2π` with
`F(t + 2π i) = ⟪Ω, α_t(ψ_β(g)) ψ_α†(f) Ω⟫_ℂ` (with `+` sign, no extra minus sign). -/
theorem dirac_boost_kms_field_4d {m : ℝ} (hm : 0 < m) (α β : Fin 4) {f g : TestFn4D}
    (hf : Function.support f ⊆ rightWedge) (hg : Function.support g ⊆ rightWedge) :
    ∃ F : ℂ → ℂ, (∃ C : ℝ, ∀ z ∈ kmsClosedStrip, ‖F z‖ ≤ C) ∧
      ContinuousOn F kmsClosedStrip ∧ DifferentiableOn ℂ F kmsOpenStrip ∧
      (∀ t : ℝ, F (t : ℂ) = ⟪fermionicFockVac m,
        diracFieldAdjCLM hm α f (diracBoostAut hm t (diracFieldCLM hm β g) (fermionicFockVac m))⟫_ℂ) ∧
      (∀ t : ℝ, F ((t : ℂ) + (2 * Real.pi : ℂ) * I) = ⟪fermionicFockVac m,
        diracBoostAut hm t (diracFieldCLM hm β g) (diracFieldAdjCLM hm α f (fermionicFockVac m))⟫_ℂ) :=
  dirac_boost_kms_carAlg_4d hm (diracFieldAdjCLM_mem_carAlgR hm α hf) (diracFieldCLM_mem_carAlgR hm β hg)

end
end SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D
