/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import SymmetryPhysics.QFT2D.Phi42D.GFFAndTorus.HeatKernel

/-!
# Physicists' Hermite Polynomials & Exact Gaussian Orthogonality

Provides the elementary analytic theory of physicists' Hermite polynomials `physHermite n ξ`
used to construct the orthonormal tower of continuum higher Landau levels of `diracOp2E` on `T²`:

1. **Definition & Differential/Ladder Identities (`physHermite`, `hasDerivAt_physHermite`,
   `physHermite_ladder`):** proves `H'_{n+1}(ξ) = 2(n+1) H_n(ξ)` and
   `2ξ H_n(ξ) - H'_n(ξ) = H_{n+1}(ξ)`.
2. **Polynomial Growth & Gaussian Summability (`abs_physHermite_le`,
   `integrable_pow_abs_mul_exp_neg_sq`, `summable_poly_exp_neg_sq`):** proves
   `|H_n(ξ)| ≤ C (1 + |ξ|)^n` and Gaussian integrability/summability against `exp(-a ξ²)`.
3. **Exact Gaussian Orthogonality (`integral_physHermite_mul_exp_neg_sq`):** proves
   `∫_{-∞}^∞ H_m(ξ) H_n(ξ) e^{-ξ²} dξ = δ_{m, n} · 2^n n! √π` by integration by parts.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.FullTorus

open scoped Real BigOperators
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-- Physicists' Hermite polynomial `H_n(ξ)` defined by `H_0 = 1`, `H_1(ξ) = 2ξ`, and
`H_{n+2}(ξ) = 2ξ H_{n+1}(ξ) - 2(n+1) H_n(ξ)`. -/
def physHermite : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, ξ => 2 * ξ
  | n + 2, ξ => 2 * ξ * physHermite (n + 1) ξ - 2 * ((n + 1 : ℕ) : ℝ) * physHermite n ξ

lemma physHermite_zero (ξ : ℝ) : physHermite 0 ξ = 1 := rfl
lemma physHermite_one (ξ : ℝ) : physHermite 1 ξ = 2 * ξ := rfl
lemma physHermite_succ_succ (n : ℕ) (ξ : ℝ) :
    physHermite (n + 2) ξ = 2 * ξ * physHermite (n + 1) ξ - 2 * ((n + 1 : ℕ) : ℝ) * physHermite n ξ := rfl

/-- Exact derivative identity `H'_{n+1}(ξ) = 2(n+1) H_n(ξ)` (and `H'_0(ξ) = 0`). -/
theorem hasDerivAt_physHermite : ∀ (n : ℕ) (ξ : ℝ),
    HasDerivAt (physHermite n) (if n = 0 then 0 else 2 * (n : ℝ) * physHermite (n - 1) ξ) ξ
  | 0, ξ => by simpa [physHermite] using hasDerivAt_const ξ (1 : ℝ)
  | 1, ξ => by
      have h : HasDerivAt (fun x : ℝ => 2 * x) (2 * 1) ξ := (hasDerivAt_id ξ).const_mul 2
      simpa [physHermite] using h
  | n + 2, ξ => by
      have h1 := hasDerivAt_physHermite (n + 1) ξ
      have h0 := hasDerivAt_physHermite n ξ
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at h1
      have hx : HasDerivAt (fun x : ℝ => 2 * x) 2 ξ := by simpa using (hasDerivAt_id ξ).const_mul 2
      have hprod : HasDerivAt (fun x : ℝ => 2 * x * physHermite (n + 1) x)
          (2 * physHermite (n + 1) ξ + 2 * ξ * (2 * ((n + 1 : ℕ) : ℝ) * physHermite n ξ)) ξ :=
        hx.mul h1
      have hsub := hprod.sub (h0.const_mul (2 * ((n + 1 : ℕ) : ℝ)))
      have hval : 2 * physHermite (n + 1) ξ + 2 * ξ * (2 * ((n + 1 : ℕ) : ℝ) * physHermite n ξ) -
          2 * ((n + 1 : ℕ) : ℝ) * (if n = 0 then 0 else 2 * (n : ℝ) * physHermite (n - 1) ξ) =
          2 * ((n + 2 : ℕ) : ℝ) * physHermite (n + 1) ξ := by
        cases n with
        | zero => simp [physHermite]; ring
        | succ k =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          have hrec := physHermite_succ_succ k ξ
          push_cast at hrec ⊢; linear_combination -2 * ((k : ℝ) + 2) * hrec
      have hsub' : HasDerivAt (physHermite (n + 2))
          (2 * ((n + 2 : ℕ) : ℝ) * physHermite (n + 1) ξ) ξ := by
        rw [← hval]
        exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun x => physHermite_succ_succ n x)
      simpa using hsub'

lemma continuous_physHermite (n : ℕ) : Continuous (physHermite n) :=
  continuous_iff_continuousAt.mpr fun ξ => (hasDerivAt_physHermite n ξ).continuousAt

/-- Exact ladder identity `2 ξ H_n(ξ) - H'_n(ξ) = H_{n+1}(ξ)`. -/
lemma physHermite_ladder (n : ℕ) (ξ : ℝ) :
    2 * ξ * physHermite n ξ - (if n = 0 then 0 else 2 * (n : ℝ) * physHermite (n - 1) ξ) =
      physHermite (n + 1) ξ := by
  cases n with
  | zero => simp [physHermite]
  | succ k => simp [physHermite_succ_succ]

/-- Polynomial growth bound `|H_n(ξ)| ≤ C · (1 + |ξ|)^n`. -/
theorem abs_physHermite_le (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ, |physHermite n ξ| ≤ C * (1 + |ξ|) ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact ⟨1, one_pos, fun ξ => by simp [physHermite]⟩
    | 1 => exact ⟨2, by norm_num, fun ξ => by
        rw [physHermite_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), pow_one]
        linarith [abs_nonneg ξ]⟩
    | k + 2 =>
      obtain ⟨C1, hC1, h1⟩ := ih (k + 1) (by omega)
      obtain ⟨C0, hC0, h0⟩ := ih k (by omega)
      let C : ℝ := 2 * C1 + 2 * ((k + 1 : ℕ) : ℝ) * C0
      refine ⟨C, by positivity, fun ξ => ?_⟩
      rw [physHermite_succ_succ]
      have hge1 : (1 : ℝ) ≤ 1 + |ξ| := by linarith [abs_nonneg ξ]
      have hpow1 : (1 + |ξ|) ^ k ≤ (1 + |ξ|) ^ (k + 2) := pow_le_pow_right₀ hge1 (by omega)
      have hpow2 : |ξ| * (1 + |ξ|) ^ (k + 1) ≤ (1 + |ξ|) ^ (k + 2) := by
        calc |ξ| * (1 + |ξ|) ^ (k + 1) ≤ (1 + |ξ|) * (1 + |ξ|) ^ (k + 1) :=
              mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith [abs_nonneg ξ]) (k + 1))
          _ = (1 + |ξ|) ^ (k + 2) := by ring
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by positivity : (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ))]
      have ha : 2 * |ξ| * |physHermite (k + 1) ξ| ≤ 2 * C1 * (1 + |ξ|) ^ (k + 2) := by
        calc 2 * |ξ| * |physHermite (k + 1) ξ|
            ≤ 2 * |ξ| * (C1 * (1 + |ξ|) ^ (k + 1)) :=
              mul_le_mul_of_nonneg_left (h1 ξ) (mul_nonneg (by norm_num) (abs_nonneg ξ))
          _ = 2 * C1 * (|ξ| * (1 + |ξ|) ^ (k + 1)) := by ring
          _ ≤ 2 * C1 * (1 + |ξ|) ^ (k + 2) := mul_le_mul_of_nonneg_left hpow2 (by positivity)
      have hb : 2 * ((k + 1 : ℕ) : ℝ) * |physHermite k ξ| ≤ 2 * ((k + 1 : ℕ) : ℝ) * C0 * (1 + |ξ|) ^ (k + 2) := by
        calc 2 * ((k + 1 : ℕ) : ℝ) * |physHermite k ξ|
            ≤ 2 * ((k + 1 : ℕ) : ℝ) * (C0 * (1 + |ξ|) ^ k) :=
              mul_le_mul_of_nonneg_left (h0 ξ) (by positivity)
          _ = 2 * ((k + 1 : ℕ) : ℝ) * C0 * (1 + |ξ|) ^ k := by ring
          _ ≤ 2 * ((k + 1 : ℕ) : ℝ) * C0 * (1 + |ξ|) ^ (k + 2) := mul_le_mul_of_nonneg_left hpow1 (by positivity)
      dsimp [C]; linarith

/-- Uniform polynomial-Gaussian decay bound: `∃ M ≥ 0, ∀ ξ, (1 + |ξ|)^p * exp(-a ξ²) ≤ M`. -/
lemma exists_bound_pow_abs_mul_exp_neg_sq (p : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : ℝ, (1 + |ξ|) ^ p * Real.exp (-a * ξ ^ 2) ≤ M := by
  have hlim : Tendsto (fun t : ℝ => (1 + t) ^ p * Real.exp (-a * t ^ 2)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ => (2 : ℝ) ^ p * ((a ^ p)⁻¹ * ((a * t ^ 2) ^ p * Real.exp (-(a * t ^ 2))))) atTop (𝓝 0) := by
      simpa using (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p).comp
        (Tendsto.const_mul_atTop ha (tendsto_pow_atTop two_ne_zero))).const_mul (a ^ p)⁻¹).const_mul ((2 : ℝ) ^ p)
    refine squeeze_zero' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; positivity) ?_ h2
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hne : a ^ p ≠ 0 := pow_ne_zero p ha.ne'
    have hpow : (1 + t) ^ p ≤ (2 * t) ^ p := pow_le_pow_left₀ (by linarith) (by linarith) p
    have ht2 : t ^ p ≤ (t ^ 2) ^ p := pow_le_pow_left₀ (by linarith) (by nlinarith) p
    have hsimp : (2 : ℝ) ^ p * ((a ^ p)⁻¹ * ((a * t ^ 2) ^ p * Real.exp (-(a * t ^ 2)))) =
        (2 : ℝ) ^ p * (t ^ 2) ^ p * Real.exp (-a * t ^ 2) := by
      rw [mul_pow, neg_mul]; field_simp [hne]
    rw [hsimp]
    rw [mul_pow] at hpow
    exact mul_le_mul_of_nonneg_right (hpow.trans (mul_le_mul_of_nonneg_left ht2 (by positivity))) (Real.exp_pos _).le
  obtain ⟨R, hR⟩ := (hlim.eventually (gt_mem_nhds one_pos)).exists_forall_of_atTop
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max R 0)).exists_bound_of_continuousOn
    (f := fun t : ℝ => (1 + t) ^ p * Real.exp (-a * t ^ 2)) (by fun_prop : Continuous _).continuousOn
  refine ⟨max (max M0 1) 0, le_max_right _ _, fun ξ => ?_⟩
  by_cases hle : |ξ| ≤ max R 0
  · have h1' := hM0 |ξ| ⟨abs_nonneg ξ, hle⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (by linarith [abs_nonneg ξ]) p) (Real.exp_pos _).le)] at h1'
    simpa [sq_abs] using h1'.trans ((le_max_left M0 1).trans (le_max_left _ 0))
  · push Not at hle
    simpa [sq_abs] using (hR |ξ| (le_trans (le_max_left R 0) hle.le)).le.trans ((le_max_right M0 1).trans (le_max_left _ 0))

lemma integrable_pow_abs_mul_exp_neg_sq (p : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun ξ : ℝ => (1 + |ξ|) ^ p * Real.exp (-a * ξ ^ 2)) volume := by
  have h1 : Integrable (fun ξ : ℝ => Real.exp (-(a / 2) * ξ ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < a / 2)).congr (Eventually.of_forall fun ξ => by ring_nf)
  obtain ⟨M, _, hM⟩ := exists_bound_pow_abs_mul_exp_neg_sq p (a := a / 2) (by positivity)
  refine (h1.const_mul M).mono' ((by fun_prop : Continuous _).aestronglyMeasurable)
    (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (by linarith [abs_nonneg ξ]) p) (Real.exp_pos _).le)]
  have hexp : Real.exp (-a * ξ ^ 2) = Real.exp (-(a / 2) * ξ ^ 2) * Real.exp (-(a / 2) * ξ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hM ξ) (Real.exp_pos _).le

lemma summable_poly_exp_neg_sq {a : ℝ} (ha : 0 < a) (p : ℕ) :
    Summable (fun k : ℤ => (1 + |(k : ℝ)|) ^ p * Real.exp (-a * (k : ℝ) ^ 2)) := by
  have h1 : Summable (fun k : ℤ => Real.exp (-(a / 2) * (k : ℝ) ^ 2)) := by
    refine (summable_exp_neg_sub_sq (t := (2 * a)⁻¹) (by positivity) 0).congr fun k => ?_
    congr 1; field_simp [ha.ne']; ring
  obtain ⟨M, _, hM⟩ := exists_bound_pow_abs_mul_exp_neg_sq p (a := a / 2) (by positivity)
  refine (h1.mul_left M).of_nonneg_of_le
    (fun k => mul_nonneg (pow_nonneg (by linarith [abs_nonneg (k : ℝ)]) p) (Real.exp_pos _).le) fun k => ?_
  have hexp : Real.exp (-a * (k : ℝ) ^ 2) = Real.exp (-(a / 2) * (k : ℝ) ^ 2) * Real.exp (-(a / 2) * (k : ℝ) ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hM (k : ℝ)) (Real.exp_pos _).le

lemma integrable_physHermite_mul_exp (m n : ℕ) :
    Integrable (fun ξ : ℝ => physHermite m ξ * physHermite n ξ * Real.exp (-(ξ ^ 2))) volume := by
  obtain ⟨Cm, hCm, hm⟩ := abs_physHermite_le m
  obtain ⟨Cn, hCn, hn⟩ := abs_physHermite_le n
  refine ((integrable_pow_abs_mul_exp_neg_sq (m + n) zero_lt_one).const_mul (Cm * Cn)).mono'
    (((continuous_physHermite m).mul (continuous_physHermite n)).mul
      (Real.continuous_exp.comp (continuous_pow 2).neg)).aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), show -1 * ξ ^ 2 = -(ξ ^ 2) by ring, pow_add]
  have hprod := mul_le_mul (hm ξ) (hn ξ) (abs_nonneg _) (by positivity)
  calc |physHermite m ξ| * |physHermite n ξ| * Real.exp (-(ξ ^ 2))
      ≤ (Cm * (1 + |ξ|) ^ m * (Cn * (1 + |ξ|) ^ n)) * Real.exp (-(ξ ^ 2)) :=
        mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
    _ = Cm * Cn * ((1 + |ξ|) ^ m * (1 + |ξ|) ^ n * Real.exp (-(ξ ^ 2))) := by ring

/-- **Exact Gaussian Orthogonality of Physicists' Hermite Polynomials:**
`∫_{-∞}^∞ H_m(ξ) H_n(ξ) e^{-ξ²} dξ = δ_{m, n} · 2^n n! √π`. -/
theorem integral_physHermite_mul_exp_neg_sq (m n : ℕ) :
    ∫ ξ : ℝ, physHermite m ξ * physHermite n ξ * Real.exp (-(ξ ^ 2)) =
      if m = n then (2 : ℝ) ^ n * (n.factorial : ℝ) * Real.sqrt Real.pi else 0 := by
  have hibp : ∀ k l : ℕ,
      ∫ ξ : ℝ, physHermite k ξ * physHermite (l + 1) ξ * Real.exp (-(ξ ^ 2)) =
      (if k = 0 then 0 else 2 * (k : ℝ) * ∫ ξ : ℝ, physHermite (k - 1) ξ * physHermite l ξ * Real.exp (-(ξ ^ 2))) := fun k l => by
    let F : ℝ → ℝ := fun ξ => physHermite k ξ * physHermite l ξ * Real.exp (-(ξ ^ 2))
    let f' : ℝ → ℝ := fun ξ =>
      (if k = 0 then 0 else 2 * (k : ℝ) * physHermite (k - 1) ξ) * physHermite l ξ * Real.exp (-(ξ ^ 2)) -
      physHermite k ξ * physHermite (l + 1) ξ * Real.exp (-(ξ ^ 2))
    have hderiv : ∀ ξ : ℝ, HasDerivAt F (f' ξ) ξ := fun ξ => by
      have hk := hasDerivAt_physHermite k ξ
      have hl := hasDerivAt_physHermite l ξ
      have he : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2))) (-2 * ξ * Real.exp (-(ξ ^ 2))) ξ := by
        have h1 := ((hasDerivAt_pow 2 ξ).neg).exp
        have hval : Real.exp (-(ξ ^ 2)) * -((2 : ℕ) * ξ ^ (2 - 1)) = -2 * ξ * Real.exp (-(ξ ^ 2)) := by
          norm_num; ring
        simpa only [Pi.neg_apply, hval] using h1
      have hall : HasDerivAt F
          (((if k = 0 then 0 else 2 * (k : ℝ) * physHermite (k - 1) ξ) * physHermite l ξ +
            physHermite k ξ * (if l = 0 then 0 else 2 * (l : ℝ) * physHermite (l - 1) ξ)) * Real.exp (-(ξ ^ 2)) +
            physHermite k ξ * physHermite l ξ * (-2 * ξ * Real.exp (-(ξ ^ 2)))) ξ := (hk.mul hl).mul he
      have hfeq : ((if k = 0 then 0 else 2 * (k : ℝ) * physHermite (k - 1) ξ) * physHermite l ξ +
          physHermite k ξ * (if l = 0 then 0 else 2 * (l : ℝ) * physHermite (l - 1) ξ)) * Real.exp (-(ξ ^ 2)) +
          physHermite k ξ * physHermite l ξ * (-2 * ξ * Real.exp (-(ξ ^ 2))) = f' ξ := by
        dsimp only [f']
        have hlad := physHermite_ladder l ξ
        linear_combination -(physHermite k ξ * Real.exp (-(ξ ^ 2))) * hlad
      rwa [hfeq] at hall
    have hF_lim : Tendsto F atTop (𝓝 0) ∧ Tendsto F atBot (𝓝 0) := by
      obtain ⟨Ck, hCk, hkb⟩ := abs_physHermite_le k
      obtain ⟨Cl, hCl, hlb⟩ := abs_physHermite_le l
      have hdecay : ∀ (flt : Filter ℝ), Tendsto (fun ξ : ℝ => |ξ|) flt atTop → Tendsto F flt (𝓝 0) := fun flt hflt => by
        have hdom : Tendsto (fun ξ : ℝ => Ck * Cl * ((1 + |ξ|) ^ (k + l) * Real.exp (-(ξ ^ 2)))) flt (𝓝 0) := by
          have h1 : Tendsto (fun t : ℝ => (1 + t) ^ (k + l) * Real.exp (-(t ^ 2))) atTop (𝓝 0) := by
            have h2 : Tendsto (fun t : ℝ => (2 : ℝ) ^ (k + l) * ((t ^ 2) ^ (k + l) * Real.exp (-(t ^ 2)))) atTop (𝓝 0) := by
              simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + l)).comp
                (tendsto_pow_atTop two_ne_zero)).const_mul ((2 : ℝ) ^ (k + l))
            refine squeeze_zero'
              (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; positivity) ?_ h2
            filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
            have hpow : (1 + t) ^ (k + l) ≤ (2 * t) ^ (k + l) := pow_le_pow_left₀ (by linarith) (by linarith) _
            have ht2 : t ^ (k + l) ≤ (t ^ 2) ^ (k + l) := pow_le_pow_left₀ (by linarith) (by nlinarith) _
            rw [mul_pow] at hpow
            exact (mul_le_mul_of_nonneg_right (hpow.trans (mul_le_mul_of_nonneg_left ht2 (by positivity)))
              (Real.exp_pos _).le).trans_eq (by ring)
          simpa [sq_abs] using (h1.comp hflt).const_mul (Ck * Cl)
        refine squeeze_zero_norm' (Eventually.of_forall fun ξ => ?_) hdom
        rw [Real.norm_eq_abs]; dsimp [F]
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), pow_add]
        have hprod := mul_le_mul (hkb ξ) (hlb ξ) (abs_nonneg _) (by positivity)
        calc |physHermite k ξ| * |physHermite l ξ| * Real.exp (-(ξ ^ 2))
            ≤ (Ck * (1 + |ξ|) ^ k * (Cl * (1 + |ξ|) ^ l)) * Real.exp (-(ξ ^ 2)) :=
              mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
          _ = Ck * Cl * ((1 + |ξ|) ^ k * (1 + |ξ|) ^ l * Real.exp (-(ξ ^ 2))) := by ring
      exact ⟨hdecay atTop tendsto_abs_atTop_atTop, hdecay atBot tendsto_abs_atBot_atTop⟩
    have hA_int : Integrable (fun ξ => (if k = 0 then 0 else 2 * (k : ℝ) * physHermite (k - 1) ξ) *
        physHermite l ξ * Real.exp (-(ξ ^ 2))) volume := by
      split_ifs
      · simp
      · simpa [mul_assoc] using (integrable_physHermite_mul_exp (k - 1) l).const_mul (2 * (k : ℝ))
    have hf'_int : Integrable f' volume := hA_int.sub (integrable_physHermite_mul_exp k (l + 1))
    have hzero : ∫ ξ : ℝ, f' ξ = 0 := by
      have htot := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hf'_int hF_lim.2 hF_lim.1
      linarith
    have hsub := integral_sub hA_int (integrable_physHermite_mul_exp k (l + 1))
    have heq : ∫ ξ : ℝ, physHermite k ξ * physHermite (l + 1) ξ * Real.exp (-(ξ ^ 2)) =
        ∫ ξ : ℝ, (if k = 0 then 0 else 2 * (k : ℝ) * physHermite (k - 1) ξ) * physHermite l ξ * Real.exp (-(ξ ^ 2)) := by
      dsimp only [f'] at hzero; linarith
    rw [heq]; split_ifs with hk0
    · simp
    · simp_rw [mul_assoc]; rw [integral_const_mul, integral_const_mul]
  induction n generalizing m with
  | zero =>
    cases m with
    | zero =>
      have hg : ∫ ξ : ℝ, Real.exp (-(ξ ^ 2)) = Real.sqrt Real.pi := by
        simpa using integral_gaussian (1 : ℝ)
      simp [physHermite, hg]
    | succ k =>
      have hsym : ∫ ξ : ℝ, physHermite (k + 1) ξ * physHermite 0 ξ * Real.exp (-(ξ ^ 2)) =
          ∫ ξ : ℝ, physHermite 0 ξ * physHermite (k + 1) ξ * Real.exp (-(ξ ^ 2)) :=
        integral_congr_ae (Eventually.of_forall fun ξ => by ring)
      rw [hsym, hibp 0 k]; simp
  | succ n ih =>
    cases m with
    | zero => rw [hibp 0 n]; simp
    | succ m =>
      rw [hibp (m + 1) n]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, ih m]
      by_cases hmn : m = n
      · subst hmn; simp only [↓reduceIte, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]; ring
      · simp [hmn]

end

end SymmetryPhysics.QFT2D.Schwinger2D.FullTorus
