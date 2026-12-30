/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.BianeBridgeAndInit

/-!
# `U(N)` Heat-Kernel Convolution Semigroup and `U(1)` Integer-Winding Integrals

Establishes:
1. `u1_heatKernel_zpow_integral` and `u1_heatKernel_zpow_shift_integral`: exact shifted `U(1)`
   heat-kernel integrals against `(z : ℂ) ^ d` for arbitrary integer winding `d : ℤ`.
2. `uNHeatKernel_conv`: exact all-`N` (`N ≥ 1`) continuum `U(N)` heat-kernel convolution semigroup
   law `∫ X, uNHeatKernel N A₁ (W * X⁻¹) * uNHeatKernel N A₂ X ∂(uNHaarMeasure N) = uNHeatKernel N (A₁ + A₂) W`.
-/

namespace SymmetryPhysics.YangMills2D.LevyMasterField

open scoped Matrix Real ENNReal BigOperators
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.CompactLie SymmetryPhysics.Lie
open SymmetryPhysics.YangMills2D.CompactGroup SymmetryPhysics.YangMills2D.SUN
open SymmetryPhysics.YangMills2D.AbelianContinuum
open SymmetryPhysics.YangMills2D.UNHeatEquation

noncomputable section

/-- Exact `U(1)` heat-kernel integral against `(z : ℂ) ^ d` for any integer `d : ℤ`. -/
theorem u1_heatKernel_zpow_integral (d : ℤ) {A : ℝ} (hA : 0 < A) :
    ∫ z : Circle, heatKernelG u1YM2DSystem A z * (z : ℂ) ^ d ∂circleHaarMeasure =
      (Real.exp (-A * (d : ℝ) ^ 2 / 2) : ℂ) := by
  have hstar (z : Circle) : (z : ℂ) ^ d = star (u1YM2DSystem.char (-d) z) := by
    simp only [u1YM2DSystem, zpow_neg, Complex.star_def, map_inv₀, map_zpow₀,
      ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_zpow, inv_inv]
  have ha : Summable fun m : ℤ => ‖(u1YM2DSystem.dim m : ℂ) * (Real.exp (-A * u1YM2DSystem.casimir m) : ℂ)‖ * (u1YM2DSystem.dim m : ℝ) :=
    (u1YM2DSystem.heat_summable A hA).congr fun m => by
      rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; ring
  have hb : Summable fun m : ℤ => ‖(if m = -d then (1 : ℂ) else 0)‖ * (u1YM2DSystem.dim m : ℝ) :=
    summable_of_ne_finset_zero (s := {-d}) fun m hm => by simp [Finset.mem_singleton.not.mp hm]
  have hglue := hasSum_integral_char_star_glue u1YM2DSystem ha hb (fun W => hasSum_heatKernelG u1YM2DSystem hA W)
    (fun W => (hasSum_ite_eq (-d) (star (u1YM2DSystem.char (-d) W))).congr_fun fun m => by by_cases hm : m = -d <;> simp [hm])
  have heval := (hglue.congr_fun fun m => by by_cases hm : m = -d <;> simp only [hm, ↓reduceIte, mul_one, mul_zero]).unique
    (hasSum_ite_eq (-d) ((u1YM2DSystem.dim (-d) : ℂ) * (Real.exp (-A * u1YM2DSystem.casimir (-d)) : ℂ)))
  have hI : ∫ z : Circle, heatKernelG u1YM2DSystem A z * (z : ℂ) ^ d ∂circleHaarMeasure =
      ∫ W : U1Group, heatKernelG u1YM2DSystem A W * star (u1YM2DSystem.char (-d) W) ∂u1YM2DSystem.μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun z => by dsimp only; rw [hstar z])
  rw [hI, heval]; simp only [u1YM2DSystem, Nat.cast_one, one_mul, Int.cast_neg]; congr 2; ring

/-- Exact shifted `U(1)` heat-kernel integral against `(z : ℂ) ^ d` for any `d : ℤ` and `c : Circle`. -/
theorem u1_heatKernel_zpow_shift_integral (d : ℤ) {A : ℝ} (hA : 0 < A) (c : Circle) :
    ∫ z : Circle, heatKernelG u1YM2DSystem A (z * c) * (z : ℂ) ^ d ∂circleHaarMeasure =
      ((c⁻¹ : Circle) : ℂ) ^ d * (Real.exp (-A * (d : ℝ) ^ 2 / 2) : ℂ) := by
  rw [← integral_mul_right_eq_self (fun z : Circle => heatKernelG u1YM2DSystem A (z * c) * (z : ℂ) ^ d) c⁻¹]
  have hrew : (fun z : Circle => heatKernelG u1YM2DSystem A (z * c⁻¹ * c) * ((z * c⁻¹ : Circle) : ℂ) ^ d) =
      fun z => ((c⁻¹ : Circle) : ℂ) ^ d * (heatKernelG u1YM2DSystem A z * (z : ℂ) ^ d) := funext fun z => by
    rw [mul_assoc, inv_mul_cancel, mul_one, Circle.coe_mul, mul_zpow]; ring
  rw [hrew, integral_const_mul, u1_heatKernel_zpow_integral d hA]

private lemma circle_exp_mul_mod {N : ℕ} (hN : 1 ≤ N) (r₁ r₂ : ℕ) :
    Circle.exp (2 * Real.pi * (r₁ : ℝ) / (N : ℝ)) * Circle.exp (2 * Real.pi * (r₂ : ℝ) / (N : ℝ)) =
      Circle.exp (2 * Real.pi * (((r₁ + r₂) % N : ℕ) : ℝ) / (N : ℝ)) := by
  rw [← Circle.exp_add]; apply Subtype.ext; rw [Circle.coe_exp, Circle.coe_exp]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq : (r₁ : ℂ) + (r₂ : ℂ) = (((r₁ + r₂) % N : ℕ) : ℂ) + (N : ℂ) * (((r₁ + r₂) / N : ℕ) : ℂ) := by
    have h1 : (r₁ : ℂ) + (r₂ : ℂ) = (N : ℂ) * (((r₁ + r₂) / N : ℕ) : ℂ) + (((r₁ + r₂) % N : ℕ) : ℂ) := by
      exact_mod_cast (Nat.div_add_mod (r₁ + r₂) N).symm
    exact h1.trans (add_comm _ _)
  have harg : ((2 * Real.pi * (r₁ : ℝ) / (N : ℝ) + 2 * Real.pi * (r₂ : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * (((r₁ + r₂) % N : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I +
        ((((r₁ + r₂) / N : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_ofNat, Int.cast_natCast]
    field_simp [hN0]; exact hq
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma suNCenterZeta_inv_pow_mod {N : ℕ} (hN : 1 ≤ N) (r₁ r₂ : ℕ) :
    ((suNCenterZeta N)⁻¹) ^ r₁ * ((suNCenterZeta N)⁻¹) ^ r₂ = ((suNCenterZeta N)⁻¹) ^ ((r₁ + r₂) % N) := by
  rw [← pow_add]
  have hpowN : ((suNCenterZeta N)⁻¹) ^ N = 1 := by rw [inv_pow, suNCenterZeta_pow hN, inv_one]
  conv_lhs => rw [← Nat.div_add_mod (r₁ + r₂) N, pow_add, pow_mul, hpowN, one_pow, one_mul]

private lemma suNCenterZeta_inv_pow_comm {N : ℕ} (hN : 1 ≤ N) (X : CompactSU N) (k : ℕ) :
    ((suNCenterZeta N)⁻¹) ^ k * X = X * ((suNCenterZeta N)⁻¹) ^ k := by
  have hc : (suNCenterZeta N)⁻¹ * X = X * (suNCenterZeta N)⁻¹ := by
    simpa [mul_assoc] using (congrArg (fun Y => (suNCenterZeta N)⁻¹ * Y * (suNCenterZeta N)⁻¹) (suNCenterZeta_center hN X)).symm
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, hc, mul_assoc]

private lemma u1_heatKernel_shift_conv {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (z c₁ c₂ : Circle) :
    ∫ w : Circle, heatKernelG u1YM2DSystem A₁ (z * w⁻¹ * c₁) * heatKernelG u1YM2DSystem A₂ (w * c₂)
        ∂circleHaarMeasure =
      heatKernelG u1YM2DSystem (A₁ + A₂) (z * (c₁ * c₂)) := by
  rw [← integral_mul_right_eq_self (fun w : Circle =>
    heatKernelG u1YM2DSystem A₁ (z * w⁻¹ * c₁) * heatKernelG u1YM2DSystem A₂ (w * c₂)) c₂⁻¹]
  have hf : (fun w : Circle => heatKernelG u1YM2DSystem A₁ (z * (w * c₂⁻¹)⁻¹ * c₁) *
        heatKernelG u1YM2DSystem A₂ (w * c₂⁻¹ * c₂)) =
      fun w => heatKernelG u1YM2DSystem A₁ ((z * (c₁ * c₂)) * w⁻¹) * heatKernelG u1YM2DSystem A₂ w := by
    funext w; congr 1
    · congr 1; rw [mul_inv_rev, inv_inv]; ac_rfl
    · congr 1; rw [mul_assoc, inv_mul_cancel, mul_one]
  rw [hf]; exact convG_heatKernelG u1YM2DSystem hA₁ hA₂ (z * (c₁ * c₂))

private lemma group_shift_id {G : Type*} [Group G] (U ζ₁ ζ₂ V : G)
    (hcomm : ∀ X : G, ζ₂ * X = X * ζ₂) :
    ζ₁ * (U * (ζ₂⁻¹ * V)⁻¹) = ((ζ₁ * ζ₂) * U) * V⁻¹ := by
  calc ζ₁ * (U * (ζ₂⁻¹ * V)⁻¹) = ζ₁ * (U * (V⁻¹ * ζ₂)) := by rw [mul_inv_rev, inv_inv]
    _ = ζ₁ * ((U * V⁻¹) * ζ₂) := by rw [mul_assoc U V⁻¹ ζ₂]
    _ = ζ₁ * (ζ₂ * (U * V⁻¹)) := by rw [← hcomm (U * V⁻¹)]
    _ = ((ζ₁ * ζ₂) * U) * V⁻¹ := by rw [← mul_assoc ζ₁ ζ₂, ← mul_assoc (ζ₁ * ζ₂) U V⁻¹]

private lemma suN_heatKernel_shift_conv_aux {N : ℕ} (h2 : 2 ≤ N) {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (U ζ₁ ζ₂ : CompactSU N) (hcomm : ∀ X : CompactSU N, ζ₂ * X = X * ζ₂) :
    ∫ V : CompactSU N, heatKernelG (suNYM2DSystem N h2) A₁ (ζ₁ * (U * V⁻¹)) *
        heatKernelG (suNYM2DSystem N h2) A₂ (ζ₂ * V) ∂(suNHaarMeasure N) =
      heatKernelG (suNYM2DSystem N h2) (A₁ + A₂) ((ζ₁ * ζ₂) * U) := by
  rw [← integral_mul_left_eq_self (fun V : CompactSU N =>
    heatKernelG (suNYM2DSystem N h2) A₁ (ζ₁ * (U * V⁻¹)) *
      heatKernelG (suNYM2DSystem N h2) A₂ (ζ₂ * V)) ζ₂⁻¹]
  have hg : (fun V : CompactSU N => heatKernelG (suNYM2DSystem N h2) A₁ (ζ₁ * (U * (ζ₂⁻¹ * V)⁻¹)) *
        heatKernelG (suNYM2DSystem N h2) A₂ (ζ₂ * (ζ₂⁻¹ * V))) =
      fun V => heatKernelG (suNYM2DSystem N h2) A₁ (((ζ₁ * ζ₂) * U) * V⁻¹) *
        heatKernelG (suNYM2DSystem N h2) A₂ V := funext fun V => by
    rw [group_shift_id U ζ₁ ζ₂ V hcomm, mul_inv_cancel_left]
  rw [hg]
  exact convG_heatKernelG (suNYM2DSystem N h2) hA₁ hA₂ ((ζ₁ * ζ₂) * U)

private lemma suN_heatKernel_shift_conv {N : ℕ} (h2 : 2 ≤ N) {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (U : CompactSU N) (r₁ r₂ : ℕ) :
    ∫ V : CompactSU N, heatKernelG (suNYM2DSystem N h2) A₁ (((suNCenterZeta N)⁻¹) ^ r₁ * (U * V⁻¹)) *
        heatKernelG (suNYM2DSystem N h2) A₂ (((suNCenterZeta N)⁻¹) ^ r₂ * V) ∂(suNHaarMeasure N) =
      heatKernelG (suNYM2DSystem N h2) (A₁ + A₂) (((suNCenterZeta N)⁻¹) ^ ((r₁ + r₂) % N) * U) := by
  have hN : 1 ≤ N := by omega
  exact (suN_heatKernel_shift_conv_aux h2 hA₁ hA₂ U (((suNCenterZeta N)⁻¹) ^ r₁) (((suNCenterZeta N)⁻¹) ^ r₂)
    (fun X => suNCenterZeta_inv_pow_comm hN X r₂)).trans (by rw [suNCenterZeta_inv_pow_mod hN])

/-- **Exact All-`N` (`N ≥ 1`) `U(N)` Heat-Kernel Convolution Semigroup Law:**
`∫ X, uNHeatKernel N A₁ (W * X⁻¹) * uNHeatKernel N A₂ X ∂(uNHaarMeasure N) = uNHeatKernel N (A₁ + A₂) W`. -/
theorem uNHeatKernel_conv {N : ℕ} (hN : 1 ≤ N) {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (W : CompactU N) :
    ∫ X : CompactU N, uNHeatKernel N A₁ (W * X⁻¹) * uNHeatKernel N A₂ X ∂(uNHaarMeasure N) =
      uNHeatKernel N (A₁ + A₂) W := by
  have hcont : Continuous fun X : CompactU N => uNHeatKernel N A₁ (W * X⁻¹) * uNHeatKernel N A₂ X :=
    ((continuous_uNHeatKernel hN hA₁).comp (continuous_const.mul continuous_inv)).mul (continuous_uNHeatKernel hN hA₂)
  rw [uNHaarMeasure, integral_map (continuous_u1MulSUN N).aemeasurable hcont.aestronglyMeasurable]
  by_cases h2 : 2 ≤ N
  · obtain ⟨⟨z, U⟩, rfl⟩ := u1MulSUN_surjective hN W
    let ζc (r : Fin N) : Circle := Circle.exp (2 * Real.pi * (r.1 : ℝ) / (N : ℝ))
    let ζs (r : Fin N) : CompactSU N := ((suNCenterZeta N)⁻¹) ^ r.1
    have hA1N : 0 < A₁ / (N : ℝ) := div_pos hA₁ (by positivity)
    have hA2N : 0 < A₂ / (N : ℝ) := div_pos hA₂ (by positivity)
    have hrew : (fun p : Circle × CompactSU N =>
          uNHeatKernel N A₁ (u1MulSUN N (z, U) * (u1MulSUN N p)⁻¹) * uNHeatKernel N A₂ (u1MulSUN N p)) =
        fun p => ((1 / (N : ℝ) : ℝ) : ℂ) ^ 2 * ∑ r₁ : Fin N, ∑ r₂ : Fin N,
          (heatKernelG u1YM2DSystem (A₁ / (N : ℝ)) (z * p.1⁻¹ * ζc r₁) * heatKernelG u1YM2DSystem (A₂ / (N : ℝ)) (p.1 * ζc r₂)) *
          (heatKernelG (suNYM2DSystem N h2) A₁ (ζs r₁ * (U * p.2⁻¹)) * heatKernelG (suNYM2DSystem N h2) A₂ (ζs r₂ * p.2)) := by
      funext p
      rw [← map_inv, ← map_mul]; change uNHeatKernel N A₁ (u1MulSUN N (z * p.1⁻¹, U * p.2⁻¹)) * _ = _
      rw [uNHeatKernel_u1MulSUN h2, uNHeatKernel_u1MulSUN h2, sq, mul_mul_mul_comm, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r₂ _ => by ring
    have hint_term (r₁ r₂ : Fin N) : Integrable (fun p : Circle × CompactSU N =>
        (heatKernelG u1YM2DSystem (A₁ / (N : ℝ)) (z * p.1⁻¹ * ζc r₁) * heatKernelG u1YM2DSystem (A₂ / (N : ℝ)) (p.1 * ζc r₂)) *
        (heatKernelG (suNYM2DSystem N h2) A₁ (ζs r₁ * (U * p.2⁻¹)) * heatKernelG (suNYM2DSystem N h2) A₂ (ζs r₂ * p.2)))
        (circleHaarMeasure.prod (suNHaarMeasure N)) :=
      ((((continuous_heatKernelG u1YM2DSystem hA1N).comp ((continuous_const.mul continuous_fst.inv).mul continuous_const)).mul
        ((continuous_heatKernelG u1YM2DSystem hA2N).comp (continuous_fst.mul continuous_const))).mul
       (((continuous_heatKernelG (suNYM2DSystem N h2) hA₁).comp (continuous_const.mul (continuous_const.mul continuous_snd.inv))).mul
        ((continuous_heatKernelG (suNYM2DSystem N h2) hA₂).comp (continuous_const.mul continuous_snd)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hrew, integral_const_mul, integral_finsetSum Finset.univ fun r₁ _ => integrable_finsetSum Finset.univ fun r₂ _ => hint_term r₁ r₂]
    have hterm (r₁ r₂ : Fin N) :
        ∫ p : Circle × CompactSU N,
          (heatKernelG u1YM2DSystem (A₁ / (N : ℝ)) (z * p.1⁻¹ * ζc r₁) * heatKernelG u1YM2DSystem (A₂ / (N : ℝ)) (p.1 * ζc r₂)) *
          (heatKernelG (suNYM2DSystem N h2) A₁ (ζs r₁ * (U * p.2⁻¹)) * heatKernelG (suNYM2DSystem N h2) A₂ (ζs r₂ * p.2))
          ∂(circleHaarMeasure.prod (suNHaarMeasure N)) =
        heatKernelG u1YM2DSystem ((A₁ + A₂) / (N : ℝ)) (z * ζc ⟨(r₁.1 + r₂.1) % N, Nat.mod_lt _ (by omega)⟩) *
        heatKernelG (suNYM2DSystem N h2) (A₁ + A₂) (ζs ⟨(r₁.1 + r₂.1) % N, Nat.mod_lt _ (by omega)⟩ * U) := by
      rw [integral_prod_mul (f := fun w : Circle => heatKernelG u1YM2DSystem (A₁ / (N : ℝ)) (z * w⁻¹ * ζc r₁) * heatKernelG u1YM2DSystem (A₂ / (N : ℝ)) (w * ζc r₂))
        (g := fun V : CompactSU N => heatKernelG (suNYM2DSystem N h2) A₁ (ζs r₁ * (U * V⁻¹)) * heatKernelG (suNYM2DSystem N h2) A₂ (ζs r₂ * V))]
      congr 1
      · exact (u1_heatKernel_shift_conv hA1N hA2N z (ζc r₁) (ζc r₂)).trans (by
          rw [← add_div, circle_exp_mul_mod hN])
      · exact suN_heatKernel_shift_conv h2 hA₁ hA₂ U r₁.1 r₂.1
    have hsum_eq : ∑ r₁ : Fin N, ∫ p : Circle × CompactSU N, ∑ r₂ : Fin N,
          (heatKernelG u1YM2DSystem (A₁ / (N : ℝ)) (z * p.1⁻¹ * ζc r₁) * heatKernelG u1YM2DSystem (A₂ / (N : ℝ)) (p.1 * ζc r₂)) *
          (heatKernelG (suNYM2DSystem N h2) A₁ (ζs r₁ * (U * p.2⁻¹)) * heatKernelG (suNYM2DSystem N h2) A₂ (ζs r₂ * p.2))
          ∂(circleHaarMeasure.prod (suNHaarMeasure N)) =
        (N : ℂ) * ∑ r : Fin N, heatKernelG u1YM2DSystem ((A₁ + A₂) / (N : ℝ)) (z * ζc r) *
          heatKernelG (suNYM2DSystem N h2) (A₁ + A₂) (ζs r * U) := by
      have h1 : ∀ r₁ : Fin N, ∫ p : Circle × CompactSU N, ∑ r₂ : Fin N,
            (heatKernelG u1YM2DSystem (A₁ / (N : ℝ)) (z * p.1⁻¹ * ζc r₁) * heatKernelG u1YM2DSystem (A₂ / (N : ℝ)) (p.1 * ζc r₂)) *
            (heatKernelG (suNYM2DSystem N h2) A₁ (ζs r₁ * (U * p.2⁻¹)) * heatKernelG (suNYM2DSystem N h2) A₂ (ζs r₂ * p.2))
            ∂(circleHaarMeasure.prod (suNHaarMeasure N)) =
          ∑ r : Fin N, heatKernelG u1YM2DSystem ((A₁ + A₂) / (N : ℝ)) (z * ζc r) *
            heatKernelG (suNYM2DSystem N h2) (A₁ + A₂) (ζs r * U) := fun r₁ => by
        rw [integral_finsetSum Finset.univ fun r₂ _ => hint_term r₁ r₂]
        simp_rw [hterm]
        let e : Fin N ≃ Fin N :=
          { toFun := fun r₂ => ⟨(r₁.1 + r₂.1) % N, Nat.mod_lt _ (by omega)⟩
            invFun := fun s => ⟨(s.1 + N - r₁.1) % N, Nat.mod_lt _ (by omega)⟩
            left_inv := fun r₂ => Fin.ext (by
              have hr1 := r₁.isLt; have hr2 := r₂.isLt
              change ((r₁.1 + r₂.1) % N + N - r₁.1) % N = r₂.1
              by_cases hlt : r₁.1 + r₂.1 < N
              · have hm : (r₁.1 + r₂.1) % N = r₁.1 + r₂.1 := Nat.mod_eq_of_lt hlt
                rw [hm, show r₁.1 + r₂.1 + N - r₁.1 = r₂.1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr2]
              · have hm : (r₁.1 + r₂.1) % N = r₁.1 + r₂.1 - N := by
                  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                rw [hm, show r₁.1 + r₂.1 - N + N - r₁.1 = r₂.1 by omega, Nat.mod_eq_of_lt hr2])
            right_inv := fun s => Fin.ext (by
              have hr1 := r₁.isLt; have hs := s.isLt
              change (r₁.1 + (s.1 + N - r₁.1) % N) % N = s.1
              by_cases hle : r₁.1 ≤ s.1
              · have hm : (s.1 + N - r₁.1) % N = s.1 - r₁.1 := by
                  rw [show s.1 + N - r₁.1 = (s.1 - r₁.1) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [hm, show r₁.1 + (s.1 - r₁.1) = s.1 by omega, Nat.mod_eq_of_lt hs]
              · have hm : (s.1 + N - r₁.1) % N = s.1 + N - r₁.1 := Nat.mod_eq_of_lt (by omega)
                rw [hm, show r₁.1 + (s.1 + N - r₁.1) = s.1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hs]) }
        exact Fintype.sum_equiv e _ _ fun _ => rfl
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_eq, uNHeatKernel_u1MulSUN h2]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hN0]; rfl
  · obtain rfl : N = 1 := by omega
    have hW0 : W.1 0 0 ∈ Metric.sphere (0 : ℂ) 1 := u1Entry_mem_circle W
    let zW : Circle := ⟨W.1 0 0, hW0⟩
    have hrew : (fun p : Circle × CompactSU 1 => uNHeatKernel 1 A₁ (W * (u1MulSUN 1 p)⁻¹) * uNHeatKernel 1 A₂ (u1MulSUN 1 p)) =
        fun p => (heatKernelG u1YM2DSystem A₁ (zW * p.1⁻¹) * heatKernelG u1YM2DSystem A₂ p.1) * (1 : ℂ) := funext fun p => by
      have hp2 : p.2.1 0 0 = 1 := by have hd : p.2.1.det = 1 := p.2.2.2; simpa [Matrix.det_fin_one] using hd
      have h00 : (u1MulSUN 1 p).1 0 0 = (p.1 : ℂ) := by change (p.1 : ℂ) * p.2.1 0 0 = (p.1 : ℂ); rw [hp2, mul_one]
      have hmul00 : (W * (u1MulSUN 1 p)⁻¹).1 0 0 = (zW * p.1⁻¹ : Circle) := by
        change ∑ k : Fin 1, W.1 0 k * star ((u1MulSUN 1 p).1 0 k) = _
        simp only [Fin.sum_univ_one, h00, Complex.star_def, ← Circle.coe_inv_eq_conj]; rfl
      unfold uNHeatKernel; simp only [show ¬(2 ≤ 1) by omega, ↓reduceDIte, mul_one]
      congr 1
      · congr 1; exact Subtype.ext hmul00
      · congr 1; exact Subtype.ext h00
    rw [hrew, integral_prod_mul (f := fun z : Circle => heatKernelG u1YM2DSystem A₁ (zW * z⁻¹) * heatKernelG u1YM2DSystem A₂ z)
      (g := fun _ : CompactSU 1 => (1 : ℂ))]
    have hc := convG_heatKernelG u1YM2DSystem hA₁ hA₂ zW
    have h1 : ∫ _ : CompactSU 1, (1 : ℂ) ∂(suNHaarMeasure 1) = 1 := by simp
    rw [h1, mul_one]; exact hc.trans (by unfold uNHeatKernel; simp [zW])

end
end SymmetryPhysics.YangMills2D.LevyMasterField
