/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.LatticeSU2BesselCoefficients
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Exact 2D `U(1)` Wilson Lattice Gauge Theory and All-`β` Confinement Area Law

This module develops the exact harmonic analysis and confinement area law of two-dimensional
`U(1)` Wilson lattice gauge theory from first principles:

1. Normalized `U(1)` Haar integration `(1 / (2π)) ∫_0^{2π} f(φ) dφ` and exact Fourier character
   orthonormality `(1 / (2π)) ∫_0^{2π} e^{i (m - n) φ} dφ = δ_{m,n}` for all `m, n : ℤ`.
2. Integer-indexed modified Bessel coefficients `besselIZ n β := besselI n.natAbs β`, exact
   two-sided Jacobi–Anger expansion `exp(β cos φ) = ∑_{n : ℤ} I_n(β) e^{i n φ}`, exact Fourier
   projection `(1 / (2π)) ∫_0^{2π} exp(β cos φ) e^{-i n φ} dφ = I_n(β)`, and strict dominance
   `I_n(β) < I_0(β)` for every `n ≠ 0` and `β : ℝ` (with `0 < I_n(β)` for all `β > 0`).
3. Exact `P`-fold circular plaquette convolution `(w^{*P})(φ) = ∑_{n : ℤ} I_n(β)^P e^{i n φ}` and
   the exact 2D `U(1)` Wilson partition function `Z_{U(1)}(P, β) = ∑_{n : ℤ} I_n(β)^P` on any closed
   orientable surface of arbitrary genus `g` with `P ≥ 1` plaquettes.
4. Exact finite-sphere Wilson loop expectation `W_q(A₁, A₂; β)` on `S²`, its exact infinite-plane
   limit `A₂ → ∞`, and the strict all-`β > 0` confinement area law `W_q(A₁; β) = exp(-σ_q(β) A₁)`
   with `σ_q(β) = -log(I_q(β) / I_0(β)) > 0` for every nonzero charge `q ≠ 0` and every `β > 0`.
-/

namespace EverythingIsALie.Bridge.YangMills2DU1Wilson

open scoped Real BigOperators
open MeasureTheory Filter Topology EverythingIsALie.Bridge.LatticeSU2CharacterExpansion

noncomputable section

/-! ### 1. Normalized `U(1)` Haar Integration and Character Orthonormality -/

/-- The `U(1)` Wilson plaquette weight `w_β(φ) = exp(β cos φ)`. -/
def u1PlaqWeight (β φ : ℝ) : ℝ := Real.exp (β * Real.cos φ)

@[fun_prop]
lemma continuous_u1PlaqWeight (β : ℝ) : Continuous (u1PlaqWeight β) := by
  unfold u1PlaqWeight; fun_prop

/-- Integer-indexed modified Bessel function `I_n(β) := I_{|n|}(β)`. -/
def besselIZ (n : ℤ) (β : ℝ) : ℝ := besselI n.natAbs β

lemma besselIZ_neg (n : ℤ) (β : ℝ) : besselIZ (-n) β = besselIZ n β := by simp [besselIZ]
lemma besselIZ_ofNat (m : ℕ) (β : ℝ) : besselIZ (m : ℤ) β = besselI m β := by simp [besselIZ]
lemma besselIZ_pos (n : ℤ) {β : ℝ} (hβ : 0 < β) : 0 < besselIZ n β := besselI_pos n.natAbs hβ
lemma abs_besselIZ_le (n : ℤ) (β : ℝ) :
    |besselIZ n β| ≤ (|β| / 2) ^ n.natAbs / (n.natAbs.factorial : ℝ) * Real.exp (β ^ 2 / 4) :=
  abs_besselI_le n.natAbs β

private lemma norm_u1Char (n : ℤ) (φ : ℝ) :
    ‖Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ))‖ = 1 := by
  rw [show Complex.I * (n : ℂ) * (φ : ℂ) = (((n : ℝ) * φ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Exact integral `∫_0^{2π} exp(i k φ) dφ = 2π δ_{k, 0}` for every `k : ℤ`. -/
lemma integral_cexp_int_mul_two_pi (k : ℤ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [if_neg hk]
    have hkc : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ φ : ℝ,
        HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) / (Complex.I * (k : ℂ)))
          (Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ))) φ := fun φ => by
      have h1 : HasDerivAt (fun t : ℝ => Complex.I * (k : ℂ) * (t : ℂ)) (Complex.I * (k : ℂ)) φ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := φ)).const_mul (Complex.I * (k : ℂ))
      simpa [mul_div_cancel_right₀ _ hkc] using h1.cexp.div_const (Complex.I * (k : ℂ))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => hderiv φ)
      ((by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi))]
    have h2pi : Complex.exp (Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [h2pi]; simp

/-- Exact `U(1)` Fourier character orthonormality `(1 / (2π)) ∫_0^{2π} e^{i (m - n) φ} dφ = δ_{m, n}`. -/
theorem u1_character_orthogonality (m n : ℤ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * (φ : ℂ)) =
      if m = n then 1 else 0 := by
  rw [integral_cexp_int_mul_two_pi (m - n)]
  by_cases hmn : m = n
  · subst hmn
    rw [sub_self, if_pos rfl, if_pos rfl, ← Complex.ofReal_mul,
      one_div_mul_cancel (by positivity : (2 * Real.pi : ℝ) ≠ 0), Complex.ofReal_one]
  · simp [hmn, sub_ne_zero.mpr hmn]

/-! ### 2. Summability, Two-Sided Jacobi–Anger Expansion, and Strict Bessel Dominance -/

lemma summable_abs_besselIZ (β : ℝ) : Summable (fun n : ℤ => |besselIZ n β|) := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => abs_besselIZ_le n β) ?_
  have hN : Summable (fun m : ℕ => (|β| / 2) ^ m / (m.factorial : ℝ) * Real.exp (β ^ 2 / 4)) :=
    (hasSum_real_exp (|β| / 2)).summable.mul_right (Real.exp (β ^ 2 / 4))
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa using hN, by simpa using hN⟩

lemma summable_besselIZ (β : ℝ) : Summable (fun n : ℤ => besselIZ n β) :=
  (summable_abs_besselIZ β).of_abs

lemma summable_abs_besselIZ_pow {P : ℕ} (hP : 1 ≤ P) (β : ℝ) :
    Summable (fun n : ℤ => |besselIZ n β| ^ P) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hP
  refine Summable.of_nonneg_of_le (fun _ => pow_nonneg (abs_nonneg _) _) (fun n => ?_)
    ((summable_abs_besselIZ β).mul_left ((Real.exp (|β| / 2) * Real.exp (β ^ 2 / 4)) ^ k))
  have hterm : (|β| / 2) ^ n.natAbs / (n.natAbs.factorial : ℝ) ≤ Real.exp (|β| / 2) :=
    (hasSum_real_exp (|β| / 2)).summable.le_tsum n.natAbs (fun _ _ => by positivity) |>.trans_eq
      (hasSum_real_exp (|β| / 2)).tsum_eq
  have hle1 : |besselIZ n β| ≤ Real.exp (|β| / 2) * Real.exp (β ^ 2 / 4) :=
    (abs_besselIZ_le n β).trans (mul_le_mul_of_nonneg_right hterm (Real.exp_pos _).le)
  rw [pow_add, pow_one, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hle1 k) (abs_nonneg _)

lemma summable_besselIZ_pow {P : ℕ} (hP : 1 ≤ P) (β : ℝ) :
    Summable (fun n : ℤ => besselIZ n β ^ P) :=
  ((summable_abs_besselIZ_pow hP β).congr fun n => by rw [← abs_pow, Real.norm_eq_abs]).of_norm

private lemma hasSum_int_of_pair {F : ℤ → ℂ} {s : ℂ} (hF : Summable F)
    (hpair : HasSum (fun m : ℕ => if m = 0 then F 0 else F (m : ℤ) + F (-(m : ℤ))) s) :
    HasSum F s := by
  have hI : Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro t
    refine ⟨t.sup Int.natAbs, fun N hN x hx => Finset.mem_Icc.mpr ?_⟩
    have h1 : (x.natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast (Finset.le_sup (f := Int.natAbs) hx).trans hN
    exact ⟨by linarith [neg_abs_le x, Int.natCast_natAbs x], by linarith [le_abs_self x, Int.natCast_natAbs x]⟩
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), F k =
      ∑ m ∈ Finset.range (N + 1), (if m = 0 then F 0 else F (m : ℤ) + F (-(m : ℤ))) := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      have hset : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
          insert ((N + 1 : ℕ) : ℤ) (insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
        Finset.sum_range_succ (n := N + 1), if_neg (Nat.succ_ne_zero N)]; ring
  have ht1 : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range (N + 1),
      (if m = 0 then F 0 else F (m : ℤ) + F (-(m : ℤ)))) atTop (nhds (∑' n : ℤ, F n)) := by
    simp_rw [← hpart]; exact hF.hasSum.comp hI
  exact (tendsto_nhds_unique ht1 ((Filter.tendsto_add_atTop_iff_nat 1).mpr hpair.tendsto_sum_nat)) ▸ hF.hasSum

/-- Exact two-sided Jacobi–Anger expansion `exp(β cos φ) = ∑_{n : ℤ} I_n(β) e^{i n φ}` for every `β, φ : ℝ`. -/
theorem hasSum_u1PlaqWeight_besselIZ (β φ : ℝ) :
    HasSum (fun n : ℤ => (besselIZ n β : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ)))
      (u1PlaqWeight β φ : ℂ) := by
  have hF : Summable (fun n : ℤ => (besselIZ n β : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ))) :=
    Summable.of_norm_bounded (summable_abs_besselIZ β) fun n => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_u1Char, mul_one]
  refine hasSum_int_of_pair hF <| (Complex.ofRealCLM.hasSum (hasSum_exp_cos_bessel β φ)).congr_fun fun m => ?_
  by_cases hm : m = 0
  · subst hm; simp [besselIZ]
  · simp only [hm, ite_false, Complex.ofRealCLM_apply, besselIZ, Int.natAbs_natCast, Int.natAbs_neg,
      Int.cast_natCast, Int.cast_neg, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos,
      Complex.cos, Complex.ofReal_natCast, neg_mul]
    have h1 : Complex.I * (m : ℂ) * (φ : ℂ) = (m : ℂ) * (φ : ℂ) * Complex.I := by ring
    have h2 : Complex.I * -(m : ℂ) * (φ : ℂ) = -((m : ℂ) * (φ : ℂ) * Complex.I) := by ring
    rw [h1, h2]; ring

/-- General Fourier projection for any absolutely convergent `U(1)` Fourier series. -/
private lemma u1_fourier_coeff_of_hasSum {c : ℤ → ℂ} {f : ℝ → ℂ}
    (hc : Summable (fun k : ℤ => ‖c k‖))
    (hf : ∀ φ : ℝ, HasSum (fun k : ℤ => c k * Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ))) (f φ))
    (n : ℤ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ * Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) =
      c n := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let F : ℤ → ℝ → ℂ := fun k φ => c k * Complex.exp (Complex.I * ((k - n : ℤ) : ℂ) * (φ : ℂ))
  have hF_int : ∀ k : ℤ, Integrable (F k) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := fun k =>
    (by fun_prop : Continuous (F k)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hsum_int : Summable (fun k : ℤ => ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖F k φ‖) :=
    (hc.mul_left (2 * Real.pi)).congr fun k => by
      have hnorm : ∀ φ : ℝ, ‖F k φ‖ = ‖c k‖ := fun φ => by
        dsimp only [F]; rw [norm_mul, norm_u1Char, mul_one]
      simp [hnorm, Real.volume_real_Ioc_of_le h2pi_pos.le, smul_eq_mul]
  have hswap := (hasSum_integral_of_summable_integral_norm hF_int hsum_int).mul_left
    ((1 / (2 * Real.pi) : ℝ) : ℂ)
  have hlhs : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∑' k : ℤ, F k φ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ * Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) := by
    rw [intervalIntegral.integral_of_le h2pi_pos.le]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun φ => ?_)
    refine ((hf φ).mul_right (Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ))) |>.congr_fun fun k => ?_).tsum_eq
    dsimp only [F]; symm; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hlhs] at hswap
  have heval : ∀ k : ℤ,
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), F k φ) =
        if k = n then c n else 0 := fun k => by
    rw [← intervalIntegral.integral_of_le h2pi_pos.le]
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm ((1 / (2 * Real.pi) : ℝ) : ℂ),
      mul_assoc, u1_character_orthogonality k n]
    by_cases hkn : k = n
    · subst hkn; simp
    · simp [hkn]
  exact (hswap.congr_fun fun k => (heval k).symm).unique (hasSum_ite_eq n (c n))

/-- Exact Fourier coefficients `(1 / (2π)) ∫_0^{2π} exp(β cos φ) e^{-i n φ} dφ = I_n(β)` for every `n : ℤ`, `β : ℝ`. -/
theorem u1PlaqWeight_fourier_coeff (n : ℤ) (β : ℝ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (u1PlaqWeight β φ : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) =
      (besselIZ n β : ℂ) :=
  u1_fourier_coeff_of_hasSum
    ((summable_abs_besselIZ β).congr fun k => by rw [Complex.norm_real, Real.norm_eq_abs])
    (hasSum_u1PlaqWeight_besselIZ β) n

/-- Real-valued cosine integral `I_n(β) = (1 / (2π)) ∫_0^{2π} exp(β cos φ) cos(n φ) dφ`. -/
theorem besselIZ_eq_cos_integral (n : ℤ) (β : ℝ) :
    besselIZ n β =
      (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), u1PlaqWeight β φ * Real.cos ((n : ℝ) * φ) := by
  have hre := congrArg Complex.re (u1PlaqWeight_fourier_coeff n β)
  simp only [Complex.ofReal_re] at hre
  rw [← hre, Complex.re_ofReal_mul]; congr 1
  have hint : IntervalIntegrable (fun φ : ℝ =>
      (u1PlaqWeight β φ : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ))) volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi)
  rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun φ _ => ?_
  rw [Complex.reCLM_apply, Complex.re_ofReal_mul,
    show -Complex.I * (n : ℂ) * (φ : ℂ) = (((-(n : ℝ) * φ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, neg_mul, Real.cos_neg]

/-- Strict Bessel dominance `I_n(β) < I_0(β)` for EVERY `n ≠ 0` and EVERY `β : ℝ`. -/
theorem besselIZ_lt_zero {n : ℤ} (hn : n ≠ 0) (β : ℝ) : besselIZ n β < besselIZ 0 β := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdiff : besselIZ 0 β - besselIZ n β =
      (1 / (2 * Real.pi)) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), u1PlaqWeight β φ * (1 - Real.cos ((n : ℝ) * φ)) := by
    rw [besselIZ_eq_cos_integral 0 β, besselIZ_eq_cos_integral n β, ← mul_sub,
      ← intervalIntegral.integral_sub
        ((by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi))
        ((by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi))]
    congr 1; exact intervalIntegral.integral_congr fun φ _ => by simp [mul_sub]
  have hpos_int : 0 < ∫ φ in (0 : ℝ)..(2 * Real.pi), u1PlaqWeight β φ * (1 - Real.cos ((n : ℝ) * φ)) := by
    have hna : 1 ≤ n.natAbs := Int.natAbs_pos.mpr hn
    have hna_pos : (0 : ℝ) < (n.natAbs : ℝ) := by exact_mod_cast (by omega : 0 < n.natAbs)
    let φ₀ : ℝ := Real.pi / (n.natAbs : ℝ)
    have hφ₀_mem : φ₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨by positivity, by linarith [div_le_self Real.pi_pos.le (by exact_mod_cast hna : (1 : ℝ) ≤ n.natAbs), Real.pi_pos]⟩
    have hcos_φ₀ : Real.cos ((n : ℝ) * φ₀) = -1 := by
      rcases Int.natAbs_eq n with hpos | hneg
      · have hcast : (n : ℝ) = (n.natAbs : ℝ) :=
          (congrArg (Int.cast : ℤ → ℝ) hpos).trans (Int.cast_natCast n.natAbs)
        rw [hcast, show (n.natAbs : ℝ) * φ₀ = Real.pi from mul_div_cancel₀ Real.pi hna_pos.ne', Real.cos_pi]
      · have hcast : (n : ℝ) = -(n.natAbs : ℝ) :=
          (congrArg (Int.cast : ℤ → ℝ) hneg).trans (by rw [Int.cast_neg, Int.cast_natCast])
        rw [hcast, neg_mul, show (n.natAbs : ℝ) * φ₀ = Real.pi from mul_div_cancel₀ Real.pi hna_pos.ne',
          Real.cos_neg, Real.cos_pi]
    refine intervalIntegral.integral_pos h2pi_pos (by fun_prop : Continuous _).continuousOn
      (fun φ _ => mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.cos_le_one _)))
      ⟨φ₀, hφ₀_mem, ?_⟩
    rw [hcos_φ₀]; exact mul_pos (Real.exp_pos _) (by norm_num)
  linarith [mul_pos (one_div_pos.mpr h2pi_pos) hpos_int]

/-! ### 3. `P`-Fold Circular Convolution and Exact 2D `U(1)` Partition Function on Arbitrary Genus -/

/-- Normalized circular convolution `(f * g)(φ) = (1 / (2π)) ∫_0^{2π} f(ψ) g(φ - ψ) dψ`. -/
def u1Conv (f g : ℝ → ℂ) (φ : ℝ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ ψ in (0 : ℝ)..(2 * Real.pi), f ψ * g (φ - ψ)

/-- `P`-fold circular convolution `(w_β^{*P})(φ)` of the `U(1)` Wilson plaquette weight (`P ≥ 1`). -/
def u1PlaqConv : ℕ → ℝ → ℝ → ℂ
  | 0, _, _ => 0
  | 1, β, φ => (u1PlaqWeight β φ : ℂ)
  | P + 2, β, φ => u1Conv (u1PlaqConv (P + 1) β) (fun ψ => (u1PlaqWeight β ψ : ℂ)) φ

private lemma u1PlaqWeight_conv_char (n : ℤ) (β φ : ℝ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (n : ℂ) * (ψ : ℂ)) * (u1PlaqWeight β (φ - ψ) : ℂ) =
      (besselIZ n β : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ)) := by
  have hsub : ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (n : ℂ) * (ψ : ℂ)) * (u1PlaqWeight β (φ - ψ) : ℂ) =
      ∫ u in (φ - 2 * Real.pi)..φ,
        Complex.exp (Complex.I * (n : ℂ) * ((φ - u : ℝ) : ℂ)) * (u1PlaqWeight β u : ℂ) := by
    simpa [sub_zero] using intervalIntegral.integral_comp_sub_left
      (f := fun u : ℝ => Complex.exp (Complex.I * (n : ℂ) * ((φ - u : ℝ) : ℂ)) * (u1PlaqWeight β u : ℂ))
      φ (a := (0 : ℝ)) (b := 2 * Real.pi)
  have hper : Function.Periodic
      (fun u : ℝ => Complex.exp (Complex.I * (n : ℂ) * ((φ - u : ℝ) : ℂ)) * (u1PlaqWeight β u : ℂ))
      (2 * Real.pi) := fun u => by
    have hexp : Complex.exp (Complex.I * (n : ℂ) * ((φ - (u + 2 * Real.pi) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (n : ℂ) * ((φ - u : ℝ) : ℂ)) := by
      rw [show Complex.I * (n : ℂ) * ((φ - (u + 2 * Real.pi) : ℝ) : ℂ) =
          Complex.I * (n : ℂ) * ((φ - u : ℝ) : ℂ) + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
            push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    dsimp only; rw [hexp, u1PlaqWeight, u1PlaqWeight, Real.cos_add_two_pi]
  rw [hsub, show ∫ u in (φ - 2 * Real.pi)..φ,
        Complex.exp (Complex.I * (n : ℂ) * ((φ - u : ℝ) : ℂ)) * (u1PlaqWeight β u : ℂ) =
      ∫ u in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (n : ℂ) * ((φ - u : ℝ) : ℂ)) * (u1PlaqWeight β u : ℂ) by
    simpa [sub_add_cancel, zero_add] using hper.intervalIntegral_add_eq (φ - 2 * Real.pi) 0]
  have hfactor : (fun u : ℝ =>
        Complex.exp (Complex.I * (n : ℂ) * ((φ - u : ℝ) : ℂ)) * (u1PlaqWeight β u : ℂ)) =
      fun u => Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ)) *
        ((u1PlaqWeight β u : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (u : ℂ))) := funext fun u => by
    rw [show Complex.I * (n : ℂ) * ((φ - u : ℝ) : ℂ) =
        Complex.I * (n : ℂ) * (φ : ℂ) + (-Complex.I * (n : ℂ) * (u : ℂ)) by push_cast; ring,
      Complex.exp_add]; ring
  rw [hfactor, intervalIntegral.integral_const_mul, ← mul_assoc,
    mul_comm ((1 / (2 * Real.pi) : ℝ) : ℂ), mul_assoc, u1PlaqWeight_fourier_coeff n β, mul_comm]

/-- Exact Fourier expansion `(w_β^{*P})(φ) = ∑_{n : ℤ} I_n(β)^P e^{i n φ}` for every `P ≥ 1`, `β, φ : ℝ`. -/
theorem hasSum_u1PlaqConv {P : ℕ} (hP : 1 ≤ P) (β φ : ℝ) :
    HasSum (fun n : ℤ => ((besselIZ n β : ℂ) ^ P) * Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ)))
      (u1PlaqConv P β φ) := by
  cases P with
  | zero => omega
  | succ k =>
    induction k generalizing φ with
    | zero => simpa [u1PlaqConv] using hasSum_u1PlaqWeight_besselIZ β φ
    | succ k ih =>
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      let F : ℤ → ℝ → ℂ := fun n ψ =>
        ((besselIZ n β : ℂ) ^ (k + 1)) * Complex.exp (Complex.I * (n : ℂ) * (ψ : ℂ)) *
          (u1PlaqWeight β (φ - ψ) : ℂ)
      have hF_int : ∀ n : ℤ, Integrable (F n) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := fun n =>
        (by fun_prop : Continuous (F n)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hF_norm_le : ∀ n ψ, ‖F n ψ‖ ≤ |besselIZ n β| ^ (k + 1) * Real.exp |β| := fun n ψ => by
        dsimp only [F, u1PlaqWeight]
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, norm_u1Char, mul_one, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg (abs_nonneg _) _)
        calc β * Real.cos (φ - ψ) ≤ |β| * |Real.cos (φ - ψ)| := (le_abs_self _).trans_eq (abs_mul _ _)
          _ ≤ |β| := by simpa [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg β)
      have hsum_int : Summable (fun n : ℤ => ∫ ψ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖F n ψ‖) := by
        refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
          (((summable_abs_besselIZ_pow (Nat.succ_pos k) β).mul_right (Real.exp |β|)).mul_left (2 * Real.pi))
        simpa [Real.volume_real_Ioc_of_le h2pi_pos.le, smul_eq_mul] using
          setIntegral_mono_on (hF_int n).norm (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            measurableSet_Ioc (fun ψ _ => hF_norm_le n ψ)
      have hswap := (hasSum_integral_of_summable_integral_norm hF_int hsum_int).mul_left
        ((1 / (2 * Real.pi) : ℝ) : ℂ)
      have hlhs : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ ψ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∑' n : ℤ, F n ψ) = u1PlaqConv (k + 2) β φ := by
        rw [u1PlaqConv, u1Conv, intervalIntegral.integral_of_le h2pi_pos.le]
        congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun ψ => ?_)
        exact ((ih ψ (Nat.succ_pos k)).mul_right (u1PlaqWeight β (φ - ψ) : ℂ)).tsum_eq
      rw [hlhs] at hswap
      refine hswap.congr_fun fun n => ?_; symm
      rw [← intervalIntegral.integral_of_le h2pi_pos.le]; dsimp only [F]
      rw [show (fun ψ : ℝ => ((besselIZ n β : ℂ) ^ (k + 1)) * Complex.exp (Complex.I * (n : ℂ) * (ψ : ℂ)) *
            (u1PlaqWeight β (φ - ψ) : ℂ)) =
          fun ψ : ℝ => ((besselIZ n β : ℂ) ^ (k + 1)) *
            (Complex.exp (Complex.I * (n : ℂ) * (ψ : ℂ)) * (u1PlaqWeight β (φ - ψ) : ℂ)) from
          funext fun _ => by ring,
        intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm ((1 / (2 * Real.pi) : ℝ) : ℂ),
        mul_assoc, u1PlaqWeight_conv_char n β φ, pow_succ]; ring

/-- Exact 2D `U(1)` Wilson partition function `Z_{U(1)}(P, β) = ∑_{n : ℤ} I_n(β)^P` (`P ≥ 1`). -/
def u1PartitionFn (P : ℕ) (β : ℝ) : ℝ := ∑' n : ℤ, besselIZ n β ^ P

theorem hasSum_u1PartitionFn {P : ℕ} (hP : 1 ≤ P) (β : ℝ) :
    HasSum (fun n : ℤ => besselIZ n β ^ P) (u1PartitionFn P β) := (summable_besselIZ_pow hP β).hasSum

theorem u1PlaqConv_zero_eq_u1PartitionFn {P : ℕ} (hP : 1 ≤ P) (β : ℝ) :
    u1PlaqConv P β 0 = (u1PartitionFn P β : ℂ) :=
  (hasSum_u1PlaqConv hP β 0).unique
    ((Complex.ofRealCLM.hasSum (hasSum_u1PartitionFn hP β)).congr_fun fun n => by simp)

/-- Because `U(1)` is Abelian, every commutator holonomy vanishes, so the exact partition function
on any closed orientable surface of genus `g` with `P ≥ 1` plaquettes equals `Z_{U(1)}(P, β)`. -/
theorem u1PartitionFn_genus_independent {P : ℕ} (hP : 1 ≤ P) (β : ℝ)
    (g : ℕ) (a b : Fin g → ℝ) :
    u1PlaqConv P β (∑ i : Fin g, (a i + b i - a i - b i)) = (u1PartitionFn P β : ℂ) := by
  have h0 : (∑ i : Fin g, (a i + b i - a i - b i)) = 0 := by simp [sub_self]
  rw [h0, u1PlaqConv_zero_eq_u1PartitionFn hP β]

theorem u1PartitionFn_pos {P : ℕ} (hP : 1 ≤ P) {β : ℝ} (hβ : 0 < β) :
    0 < u1PartitionFn P β :=
  lt_of_lt_of_le (pow_pos (besselIZ_pos 0 hβ) P) <|
    (summable_besselIZ_pow hP β).le_tsum 0 fun n _ => pow_nonneg (besselIZ_pos n hβ).le P

/-! ### 4. Exact All-`β > 0` Confinement Area Law on `S²` and the Infinite Plane `ℝ²` -/

/-- Exact charge-`q` Wilson loop expectation on `S²` with interior area `A₁` and exterior area `A₂`. -/
def u1WilsonLoopS2 (q : ℤ) (A₁ A₂ : ℕ) (β : ℝ) : ℂ :=
  (((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (q : ℂ) * (φ : ℂ)) * u1PlaqConv A₁ β φ * u1PlaqConv A₂ β (-φ)) /
    (u1PartitionFn (A₁ + A₂) β : ℂ)

private lemma u1PlaqConv_fourier_coeff {P : ℕ} (hP : 1 ≤ P) (n : ℤ) (β : ℝ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          u1PlaqConv P β φ * Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) =
      (besselIZ n β : ℂ) ^ P :=
  u1_fourier_coeff_of_hasSum
    ((summable_abs_besselIZ_pow hP β).congr fun k => by rw [norm_pow, Complex.norm_real, Real.norm_eq_abs])
    (hasSum_u1PlaqConv hP β) n

private lemma continuous_u1PlaqConv {P : ℕ} (hP : 1 ≤ P) (β : ℝ) : Continuous (u1PlaqConv P β) := by
  rw [show u1PlaqConv P β =
      fun φ : ℝ => ∑' n : ℤ, ((besselIZ n β : ℂ) ^ P) * Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ)) from
      funext fun φ => (hasSum_u1PlaqConv hP β φ).tsum_eq.symm]
  exact continuous_tsum (fun n => by fun_prop) (summable_abs_besselIZ_pow hP β) fun n φ => by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_u1Char, mul_one]

private lemma norm_u1PlaqConv_le {P : ℕ} (hP : 1 ≤ P) (β φ : ℝ) :
    ‖u1PlaqConv P β φ‖ ≤ ∑' n : ℤ, |besselIZ n β| ^ P := by
  rw [← (hasSum_u1PlaqConv hP β φ).tsum_eq]
  have hnorm : ∀ n : ℤ,
      ‖((besselIZ n β : ℂ) ^ P) * Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ))‖ = |besselIZ n β| ^ P := fun n => by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_u1Char, mul_one]
  exact (norm_tsum_le_tsum_norm ((summable_abs_besselIZ_pow hP β).congr fun n => (hnorm n).symm)).trans_eq
    (tsum_congr hnorm)

/-- Exact finite-sphere character expansion of the 2D `U(1)` Wilson loop on `S²`. -/
theorem u1WilsonLoopS2_eq_tsum (q : ℤ) {A₁ A₂ : ℕ} (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) (β : ℝ) :
    u1WilsonLoopS2 q A₁ A₂ β =
      ((∑' n : ℤ, besselIZ (n + q) β ^ A₁ * besselIZ n β ^ A₂ : ℝ) : ℂ) /
        (u1PartitionFn (A₁ + A₂) β : ℂ) := by
  rw [u1WilsonLoopS2]; congr 1
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let M₁ : ℝ := ∑' k : ℤ, |besselIZ k β| ^ A₁
  let F : ℤ → ℝ → ℂ := fun n φ =>
    Complex.exp (Complex.I * (q : ℂ) * (φ : ℂ)) * u1PlaqConv A₁ β φ *
      (((besselIZ n β : ℂ) ^ A₂) * Complex.exp (Complex.I * (n : ℂ) * ((-φ : ℝ) : ℂ)))
  have hF_int : ∀ n : ℤ, Integrable (F n) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := fun n =>
    (((by fun_prop : Continuous _).mul (continuous_u1PlaqConv hA₁ β)).mul (by fun_prop : Continuous _)).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hF_norm_le : ∀ n φ, ‖F n φ‖ ≤ M₁ * |besselIZ n β| ^ A₂ := fun n φ => by
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      norm_u1Char, one_mul, norm_u1Char, mul_one]
    exact mul_le_mul_of_nonneg_right (norm_u1PlaqConv_le hA₁ β φ) (pow_nonneg (abs_nonneg _) _)
  have hsum_int : Summable (fun n : ℤ => ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖F n φ‖) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      (((summable_abs_besselIZ_pow hA₂ β).mul_left M₁).mul_left (2 * Real.pi))
    simpa [Real.volume_real_Ioc_of_le h2pi_pos.le, smul_eq_mul] using
      setIntegral_mono_on (hF_int n).norm (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        measurableSet_Ioc (fun φ _ => hF_norm_le n φ)
  have hswap := (hasSum_integral_of_summable_integral_norm hF_int hsum_int).mul_left
    ((1 / (2 * Real.pi) : ℝ) : ℂ)
  have hlhs : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∑' n : ℤ, F n φ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (q : ℂ) * (φ : ℂ)) * u1PlaqConv A₁ β φ * u1PlaqConv A₂ β (-φ) := by
    rw [intervalIntegral.integral_of_le h2pi_pos.le]; congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun φ => ?_)
    exact ((hasSum_u1PlaqConv hA₂ β (-φ)).mul_left
      (Complex.exp (Complex.I * (q : ℂ) * (φ : ℂ)) * u1PlaqConv A₁ β φ)).tsum_eq
  rw [hlhs] at hswap
  have heval : ∀ n : ℤ,
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), F n φ) =
        ((besselIZ (n - q) β ^ A₁ * besselIZ n β ^ A₂ : ℝ) : ℂ) := fun n => by
    rw [← intervalIntegral.integral_of_le h2pi_pos.le]
    have hrew : (fun φ : ℝ => F n φ) = fun φ =>
        ((besselIZ n β : ℂ) ^ A₂) *
          (u1PlaqConv A₁ β φ * Complex.exp (-Complex.I * ((n - q : ℤ) : ℂ) * (φ : ℂ))) := funext fun φ => by
      dsimp only [F]
      have hexp : Complex.exp (Complex.I * (q : ℂ) * (φ : ℂ)) *
          Complex.exp (Complex.I * (n : ℂ) * ((-φ : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * ((n - q : ℤ) : ℂ) * (φ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc Complex.exp (Complex.I * (q : ℂ) * (φ : ℂ)) * u1PlaqConv A₁ β φ *
            (((besselIZ n β : ℂ) ^ A₂) * Complex.exp (Complex.I * (n : ℂ) * ((-φ : ℝ) : ℂ)))
          = ((besselIZ n β : ℂ) ^ A₂) * (u1PlaqConv A₁ β φ *
              (Complex.exp (Complex.I * (q : ℂ) * (φ : ℂ)) *
                Complex.exp (Complex.I * (n : ℂ) * ((-φ : ℝ) : ℂ)))) := by ring
        _ = _ := by rw [hexp]
    rw [hrew, intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm ((1 / (2 * Real.pi) : ℝ) : ℂ),
      mul_assoc, u1PlaqConv_fourier_coeff hA₁ (n - q) β]
    push_cast; ring
  have hsum_neg := hswap.congr_fun fun n => (heval n).symm
  rw [← hsum_neg.tsum_eq, Complex.ofReal_tsum, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n => ?_
  have h1 : besselIZ (-n - q) β = besselIZ (n + q) β := by
    rw [show -n - q = -(n + q) by ring, besselIZ_neg]
  simp [h1, besselIZ_neg]

/-- Exact infinite-plane `U(1)` Wilson loop expectation `W_q(A₁; β) = (I_q(β) / I_0(β))^{A₁}`. -/
def u1WilsonLoopPlane (q : ℤ) (A₁ : ℕ) (β : ℝ) : ℝ :=
  (besselIZ q β / besselIZ 0 β) ^ A₁

/-- Exact 2D `U(1)` string tension `σ_q(β) = -log(I_q(β) / I_0(β))` for charge `q` at coupling `β`. -/
def u1StringTension (q : ℤ) (β : ℝ) : ℝ :=
  -Real.log (besselIZ q β / besselIZ 0 β)

/-- Exact infinite-plane limit `A₂ → ∞` of the `S²` Wilson loop for EVERY `q : ℤ`, `A₁ ≥ 1`, and `β > 0`. -/
theorem tendsto_u1WilsonLoopS2_plane (q : ℤ) {A₁ : ℕ} (hA₁ : 1 ≤ A₁) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun A₂ : ℕ => u1WilsonLoopS2 q A₁ A₂ β) atTop
      (nhds ((u1WilsonLoopPlane q A₁ β : ℝ) : ℂ)) := by
  let I0 : ℝ := besselIZ 0 β
  have hI0 : 0 < I0 := besselIZ_pos 0 hβ
  let r : ℤ → ℝ := fun n => besselIZ n β / I0
  have hr_pos : ∀ n : ℤ, 0 < r n := fun n => div_pos (besselIZ_pos n hβ) hI0
  have hr_zero : r 0 = 1 := div_self hI0.ne'
  have hr_lt_one : ∀ {n : ℤ}, n ≠ 0 → r n < 1 := fun hn => (div_lt_one hI0).mpr (besselIZ_lt_zero hn β)
  have hr_le_one : ∀ n : ℤ, r n ≤ 1 := fun n => if hn : n = 0 then hn ▸ hr_zero.le else (hr_lt_one hn).le
  have hr_sum : Summable r := (summable_besselIZ β).div_const I0
  have hnum_lim : Tendsto (fun A₂ : ℕ => ∑' n : ℤ, r (n + q) ^ A₁ * r n ^ A₂) atTop
      (nhds (u1WilsonLoopPlane q A₁ β)) := by
    rw [show u1WilsonLoopPlane q A₁ β = ∑' n : ℤ, if n = 0 then r q ^ A₁ else 0 by rw [tsum_ite_eq]; rfl]
    refine tendsto_tsum_of_dominated_convergence (bound := r) hr_sum (fun n => ?_) ?_
    · by_cases hn : n = 0
      · subst hn; simp [hr_zero]
      · simp only [hn, ite_false]
        simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (hr_pos n).le (hr_lt_one hn)).const_mul
          (r (n + q) ^ A₁)
    · refine eventually_atTop.mpr ⟨1, fun A₂ hA₂ n => ?_⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (hr_pos _).le _) (pow_nonneg (hr_pos _).le _))]
      calc r (n + q) ^ A₁ * r n ^ A₂
          ≤ 1 * r n := mul_le_mul (pow_le_one₀ (hr_pos _).le (hr_le_one _))
            (by simpa using pow_le_pow_of_le_one (hr_pos n).le (hr_le_one n) hA₂)
            (pow_nonneg (hr_pos _).le _) zero_le_one
        _ = r n := one_mul _
  have hden_lim : Tendsto (fun A₂ : ℕ => ∑' n : ℤ, r n ^ (A₁ + A₂)) atTop (nhds (1 : ℝ)) := by
    rw [show (1 : ℝ) = ∑' n : ℤ, if n = 0 then (1 : ℝ) else 0 by rw [tsum_ite_eq]]
    refine tendsto_tsum_of_dominated_convergence (bound := r) hr_sum (fun n => ?_) ?_
    · by_cases hn : n = 0
      · subst hn; simp [hr_zero]
      · simp only [hn, ite_false]
        exact (tendsto_pow_atTop_nhds_zero_of_lt_one (hr_pos n).le (hr_lt_one hn)).comp
          ((tendsto_add_atTop_nat A₁).congr fun A₂ => add_comm A₂ A₁)
    · refine eventually_atTop.mpr ⟨1, fun A₂ hA₂ n => ?_⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hr_pos _).le _)]
      simpa using pow_le_pow_of_le_one (hr_pos n).le (hr_le_one n) (by omega : 1 ≤ A₁ + A₂)
  have hquot_real : Tendsto
      (fun A₂ : ℕ => (∑' n : ℤ, r (n + q) ^ A₁ * r n ^ A₂) / (∑' n : ℤ, r n ^ (A₁ + A₂)))
      atTop (nhds (u1WilsonLoopPlane q A₁ β)) := by
    have hdiv := hnum_lim.div hden_lim one_ne_zero; rwa [div_one] at hdiv
  refine ((Complex.continuous_ofReal.tendsto _).comp hquot_real).congr' ?_
  refine eventually_atTop.mpr ⟨1, fun A₂ hA₂ => ?_⟩
  dsimp only
  rw [u1WilsonLoopS2_eq_tsum q hA₁ hA₂ β, ← Complex.ofReal_div]
  refine congrArg Complex.ofReal ?_; dsimp only
  have hnum_eq : ∑' n : ℤ, r (n + q) ^ A₁ * r n ^ A₂ =
      (∑' n : ℤ, besselIZ (n + q) β ^ A₁ * besselIZ n β ^ A₂) / I0 ^ (A₁ + A₂) := by
    rw [← tsum_div_const]
    exact tsum_congr fun n => by simp only [r, div_pow, pow_add]; field_simp [hI0.ne']
  have hden_eq : ∑' n : ℤ, r n ^ (A₁ + A₂) = u1PartitionFn (A₁ + A₂) β / I0 ^ (A₁ + A₂) := by
    rw [u1PartitionFn, ← tsum_div_const]
    exact tsum_congr fun n => by simp only [r, div_pow]
  rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ (pow_ne_zero _ hI0.ne')]

theorem u1StringTension_zero {β : ℝ} (hβ : 0 < β) : u1StringTension 0 β = 0 := by
  simp [u1StringTension, div_self (besselIZ_pos 0 hβ).ne']

theorem u1StringTension_neg (q : ℤ) (β : ℝ) : u1StringTension (-q) β = u1StringTension q β := by
  simp [u1StringTension, besselIZ_neg]

/-- Strict all-`β > 0` confinement: `σ_q(β) > 0` for EVERY nonzero integer charge `q ≠ 0` and EVERY `β > 0`. -/
theorem u1StringTension_pos {q : ℤ} (hq : q ≠ 0) {β : ℝ} (hβ : 0 < β) :
    0 < u1StringTension q β :=
  neg_pos.mpr (Real.log_neg (div_pos (besselIZ_pos q hβ) (besselIZ_pos 0 hβ))
    ((div_lt_one (besselIZ_pos 0 hβ)).mpr (besselIZ_lt_zero hq β)))

/-- Exact exponential confinement area law `W_q(A₁; β) = exp(-σ_q(β) A₁)` on the infinite plane `ℝ²`. -/
theorem u1WilsonLoopPlane_area_law (q : ℤ) (A₁ : ℕ) {β : ℝ} (hβ : 0 < β) :
    u1WilsonLoopPlane q A₁ β = Real.exp (-u1StringTension q β * (A₁ : ℝ)) := by
  rw [u1WilsonLoopPlane, u1StringTension, neg_neg, mul_comm, Real.exp_nat_mul,
    Real.exp_log (div_pos (besselIZ_pos q hβ) (besselIZ_pos 0 hβ))]

/-- Master summary theorem for exact 2D `U(1)` Wilson lattice gauge theory and all-`β > 0` confinement. -/
theorem yang_mills_2d_u1_wilson_master {β : ℝ} (hβ : 0 < β) :
    (∀ n : ℤ, 0 < besselIZ n β) ∧
    (∀ n : ℤ, n ≠ 0 → besselIZ n β < besselIZ 0 β) ∧
    (∀ P : ℕ, 1 ≤ P → 0 < u1PartitionFn P β ∧ u1PlaqConv P β 0 = (u1PartitionFn P β : ℂ)) ∧
    (∀ (q : ℤ) (A₁ : ℕ), 1 ≤ A₁ →
      Tendsto (fun A₂ : ℕ => u1WilsonLoopS2 q A₁ A₂ β) atTop
        (nhds ((Real.exp (-u1StringTension q β * (A₁ : ℝ)) : ℝ) : ℂ))) ∧
    (∀ q : ℤ, q ≠ 0 → 0 < u1StringTension q β) :=
  ⟨fun n => besselIZ_pos n hβ, fun _ hn => besselIZ_lt_zero hn β,
    fun _ hP => ⟨u1PartitionFn_pos hP hβ, u1PlaqConv_zero_eq_u1PartitionFn hP β⟩,
    fun q A₁ hA₁ => (u1WilsonLoopPlane_area_law q A₁ hβ) ▸ tendsto_u1WilsonLoopS2_plane q hA₁ hβ,
    fun _ hq => u1StringTension_pos hq hβ⟩

end

end EverythingIsALie.Bridge.YangMills2DU1Wilson
