/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral.JacobiThetaRect
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd

/-!
# Iterated Finite-Mode Spectral Ratio for the Twisted 2D Torus Dirac Operator

Proves the two analytic limit steps linking the finite-mode Dirac eigenvalue product on the
rectangular torus `T²(L₁, L₂)` (`ρ = L₂ / L₁ > 0`) to the gauge-invariant Jacobi theta determinant
`exp(-2π ρ β₁²) |ϑ₁(β₂ + iρ β₁ | iρ) / η(iρ)|²`:

1. **Inner `n`-mode product limit (`tendsto_inner_euler_ratio`):** uses `Complex.tendsto_euler_sin_prod`
   to show that for any `(x, y), (x₀, y₀) ∈ ℝ²` with `sin(π (x₀ + i y₀)) ≠ 0`,
   `(∏_{n=-M}^M ((n + x)² + y²)) / (∏_{n=-M}^M ((n + x₀)² + y₀²)) → |sin(π (x + i y))|² / |sin(π (x₀ + i y₀))|²`.
2. **Outer `m`-mode product limit with local gauge-restoring counterterm
   (`tendsto_outer_sin_ratio_eq_theta_ratio`):** proves that for all `(β₁, β₂) ∈ ℝ²` and all
   non-singular `(β₁⁰, β₂⁰) ∉ ℤ²`,
   `exp(-2π ρ (β₁² - (β₁⁰)²)) * ∏_{m=-N}^N (|sin(π (β₂ + iρ (m + β₁)))|² / |sin(π (β₂⁰ + iρ (m + β₁⁰)))|²)
     → (exp(-2π ρ β₁²) |ϑ₁(β₂ + iρ β₁ | iρ)|²) / (exp(-2π ρ (β₁⁰)²) |ϑ₁(β₂⁰ + iρ β₁⁰ | iρ)|²)`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral

open scoped Real BigOperators
open Filter _root_.Topology

noncomputable section

/-! ### 1. Exact Inner `n ∈ [-M, M]` Finite-Mode Ratio via Euler's Sine Product -/

private lemma prod_Icc_neg_eq_euler_norm_sq (x y : ℝ) (M : ℕ) :
    ∏ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ((n + x) ^ 2 + y ^ 2) =
      ((∏ j ∈ Finset.range M, ((j : ℝ) + 1) ^ 4) / Real.pi ^ 2) *
        ‖(Real.pi : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)) *
          ∏ j ∈ Finset.range M, ((1 : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ)) ^ 2 / ((j : ℂ) + 1) ^ 2)‖ ^ 2 := by
  set z : ℂ := (x : ℂ) + Complex.I * (y : ℂ)
  have hnorm0 : x ^ 2 + y ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [z, sq]
  have hpair : ∀ j : ℕ,
      (((j + 1 : ℕ) + x) ^ 2 + y ^ 2) * ((-((j + 1 : ℕ) : ℝ) + x) ^ 2 + y ^ 2) =
        ((j : ℝ) + 1) ^ 4 * ‖(1 : ℂ) - z ^ 2 / ((j : ℂ) + 1) ^ 2‖ ^ 2 := fun j => by
    set k : ℝ := (j : ℝ) + 1
    have hk : k ≠ 0 := by positivity
    have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
    have hfac : ((1 : ℂ) - z ^ 2 / (k : ℂ) ^ 2) = (((k : ℂ) + z) * ((k : ℂ) - z)) / (k : ℂ) ^ 2 := by
      field_simp [hkC]; ring
    rw [show ((j + 1 : ℕ) : ℝ) = k by dsimp [k]; push_cast; ring,
      show ((j : ℂ) + 1) = (k : ℂ) by dsimp [k]; push_cast; ring,
      hfac, norm_div, norm_mul, norm_pow, div_pow, mul_pow, pow_right_comm,
      Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ k)]
    have h1 : ‖(k : ℂ) + z‖ ^ 2 = (k + x) ^ 2 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [z, sq]
    have h2 : ‖(k : ℂ) - z‖ ^ 2 = (-k + x) ^ 2 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [z, sq]; ring
    rw [h1, h2, show (k ^ 2) ^ 2 = k ^ 4 by ring]
    field_simp [hk]
  have hsplit : ∏ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ((n + x) ^ 2 + y ^ 2) =
      (x ^ 2 + y ^ 2) * ∏ j ∈ Finset.range M,
        ((((j + 1 : ℕ) + x) ^ 2 + y ^ 2) * ((-((j + 1 : ℕ) : ℝ) + x) ^ 2 + y ^ 2)) := by
    induction M with
    | zero => simp
    | succ m ih =>
      have hsub : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
          insert ((m + 1 : ℕ) : ℤ) (insert (-((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : ((m + 1 : ℕ) : ℤ) ∉ insert (-((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot2 : -((m + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      rw [hsub, Finset.prod_insert hnot1, Finset.prod_insert hnot2, ih, Finset.prod_range_succ]
      push_cast; ring
  rw [hsplit, Finset.prod_congr rfl fun j _ => hpair j, Finset.prod_mul_distrib,
    hnorm0, norm_mul, norm_mul, norm_prod, mul_pow, mul_pow, ← Finset.prod_pow,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  field_simp [hpi]

/-- **Exact Inner `n ∈ [-M, M]` Finite-Mode Spectral Ratio Limit:**
for all `(x, y), (x₀, y₀) ∈ ℝ²` with `sin(π (x₀ + i y₀)) ≠ 0`,
`(∏_{n=-M}^M ((n + x)² + y²)) / (∏_{n=-M}^M ((n + x₀)² + y₀²)) → |sin(π (x + i y))|² / |sin(π (x₀ + i y₀))|²`. -/
theorem tendsto_inner_euler_ratio (x y x₀ y₀ : ℝ)
    (h0 : Complex.sin ((Real.pi : ℂ) * ((x₀ : ℂ) + Complex.I * (y₀ : ℂ))) ≠ 0) :
    Tendsto (fun M : ℕ =>
      (∏ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ((n + x) ^ 2 + y ^ 2)) /
      (∏ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ((n + x₀) ^ 2 + y₀ ^ 2))) atTop
      (nhds (‖Complex.sin ((Real.pi : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)))‖ ^ 2 /
        ‖Complex.sin ((Real.pi : ℂ) * ((x₀ : ℂ) + Complex.I * (y₀ : ℂ)))‖ ^ 2)) := by
  have hnum := ((Complex.tendsto_euler_sin_prod ((x : ℂ) + Complex.I * (y : ℂ))).norm).pow 2
  have hden := ((Complex.tendsto_euler_sin_prod ((x₀ : ℂ) + Complex.I * (y₀ : ℂ))).norm).pow 2
  have hden_ne : ‖Complex.sin ((Real.pi : ℂ) * ((x₀ : ℂ) + Complex.I * (y₀ : ℂ)))‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)
  refine (hnum.div hden hden_ne).congr fun M => ?_
  rw [prod_Icc_neg_eq_euler_norm_sq x y M, prod_Icc_neg_eq_euler_norm_sq x₀ y₀ M]
  have hfac_pos : 0 < (∏ j ∈ Finset.range M, ((j : ℝ) + 1) ^ 4) / Real.pi ^ 2 :=
    div_pos (Finset.prod_pos fun j _ => by positivity) (sq_pos_of_pos Real.pi_pos)
  exact (mul_div_mul_left _ _ hfac_pos.ne').symm

/-! ### 2. Exact Outer `m ∈ [-N, N]` Limit & Gauge-Restoring Counterterm -/

private lemma norm_sin_pi_complex_pos_im (x y : ℝ) :
    4 * ‖Complex.sin ((Real.pi : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)))‖ ^ 2 =
      Real.exp (2 * Real.pi * y) *
        ‖1 - Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) - 2 * Real.pi * (y : ℂ))‖ ^ 2 := by
  have hsin : (2 : ℂ) * Complex.sin ((Real.pi : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))) =
      Complex.I * Complex.exp ((Real.pi : ℂ) * (y : ℂ) - Real.pi * Complex.I * (x : ℂ)) *
        (1 - Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) - 2 * Real.pi * (y : ℂ))) := by
    rw [Complex.sin]
    have h1 : Complex.exp ((Real.pi : ℂ) * (y : ℂ) - Real.pi * Complex.I * (x : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) - 2 * Real.pi * (y : ℂ)) =
        Complex.exp ((Real.pi : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1
      linear_combination -(Real.pi : ℂ) * (y : ℂ) * Complex.I_mul_I
    have h2 : Complex.exp ((Real.pi : ℂ) * (y : ℂ) - Real.pi * Complex.I * (x : ℂ)) =
        Complex.exp (-((Real.pi : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))) * Complex.I) := by
      congr 1
      linear_combination (Real.pi : ℂ) * (y : ℂ) * Complex.I_mul_I
    rw [mul_sub, mul_one, mul_assoc Complex.I, h1, h2]; ring
  have hnorm := congrArg (fun w : ℂ => ‖w‖ ^ 2) hsin
  simp only [norm_mul, Complex.norm_I, Complex.norm_ofNat, mul_pow, one_mul,
    Complex.norm_exp, ← Real.exp_nat_mul] at hnorm
  have hre : ((Real.pi : ℂ) * (y : ℂ) - Real.pi * Complex.I * (x : ℂ)).re = Real.pi * y := by
    simp [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  rw [hre] at hnorm
  have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
  have h2y : ((2 : ℕ) : ℝ) * (Real.pi * y) = 2 * Real.pi * y := by push_cast; ring
  rw [h4, h2y] at hnorm; exact hnorm

private lemma norm_sin_pi_complex_neg_im (x y : ℝ) :
    4 * ‖Complex.sin ((Real.pi : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)))‖ ^ 2 =
      Real.exp (-2 * Real.pi * y) *
        ‖1 - Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ)) + 2 * Real.pi * (y : ℂ))‖ ^ 2 := by
  have h := norm_sin_pi_complex_pos_im (-x) (-y)
  have hneg : Complex.sin ((Real.pi : ℂ) * (((-x : ℝ) : ℂ) + Complex.I * ((-y : ℝ) : ℂ))) =
      -Complex.sin ((Real.pi : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))) := by
    rw [← Complex.sin_neg]; congr 1; push_cast; ring
  rw [hneg, norm_neg] at h
  rw [h]
  congr 1
  · congr 1; ring
  · congr 1; congr 1; congr 1; congr 1; push_cast; ring

private lemma norm_jacobiTheta1Rect_div_eta_prod {ρ : ℝ} (hρ : 0 < ρ) (β₁ β₂ : ℝ) :
    let z : ℂ := (β₂ : ℂ) + Complex.I * (ρ : ℂ) * (β₁ : ℂ)
    ‖jacobiTheta1Rect ρ z / (dedekindEtaRect ρ : ℂ)‖ ^ 2 =
      Real.exp (-Real.pi * ρ / 3) * (4 * ‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2) *
        ∏' m : ℕ, (‖1 - Complex.exp (2 * Real.pi * Complex.I * z - 2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ))‖ ^ 2 *
          ‖1 - Complex.exp (-(2 * Real.pi * Complex.I * z) - 2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ))‖ ^ 2) := by
  intro z
  set q : ℝ := Real.exp (-Real.pi * ρ)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  set g1 : ℕ → ℂ := fun m => 1 - Complex.exp (-2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ))
  set g2 : ℕ → ℂ := fun m => 1 - Complex.exp (2 * Real.pi * Complex.I * z - 2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ))
  set g3 : ℕ → ℂ := fun m => 1 - Complex.exp (-(2 * Real.pi * Complex.I * z) - 2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ))
  have hmp1 : Multipliable g1 := (multipliable_one_sub_qsq hq0 hq1).congr fun m => by
    dsimp [g1, q]; rw [← Complex.ofReal_pow, ← Real.exp_nat_mul, Complex.ofReal_exp]
    congr 2; push_cast; ring
  have hmp2 : Multipliable g2 := (multipliable_one_add_geom hq0 hq1
      (-((q : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z)))).congr fun m => by
    dsimp [g2, q]
    rw [neg_mul, mul_assoc ((Real.exp (-Real.pi * ρ) : ℝ) : ℂ), mul_comm (Complex.exp _),
      ← mul_assoc, ← pow_succ', ← Complex.ofReal_pow, ← Real.exp_nat_mul, Complex.ofReal_exp,
      ← sub_eq_add_neg, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hmp3 : Multipliable g3 := (multipliable_one_add_geom hq0 hq1
      (-((q : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * z))))).congr fun m => by
    dsimp [g3, q]
    rw [neg_mul, mul_assoc ((Real.exp (-Real.pi * ρ) : ℝ) : ℂ), mul_comm (Complex.exp _),
      ← mul_assoc, ← pow_succ', ← Complex.ofReal_pow, ← Real.exp_nat_mul, Complex.ofReal_exp,
      ← sub_eq_add_neg, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hsplit : (∏' m : ℕ, (g1 m * g2 m * g3 m)) = (∏' m : ℕ, g1 m) * (∏' m : ℕ, (g2 m * g3 m)) := by
    rw [(hmp1.mul hmp2).tprod_mul hmp3, hmp1.tprod_mul hmp2, mul_assoc, hmp2.tprod_mul hmp3]
  have heta_eq : (dedekindEtaRect ρ : ℂ) = ((Real.exp (-Real.pi * ρ / 12) : ℝ) : ℂ) * (∏' m : ℕ, g1 m) := by
    unfold dedekindEtaRect
    rw [Complex.ofReal_mul]
    congr 1
    have hmpR : Multipliable (fun m : ℕ => 1 - Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ))) := by
      refine multipliable_one_add_of_summable (f := fun m : ℕ => -Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ))) ?_
      have hlt : Real.exp (-2 * Real.pi * ρ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
      refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left
        (Real.exp (-2 * Real.pi * ρ))).congr fun m => ?_
      rw [norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    have hmap : ((∏' m : ℕ, (1 - Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ))) : ℝ) : ℂ) =
        ∏' m : ℕ, ((1 - Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) :=
      (hmpR.hasProd.map Complex.ofRealHom.toMonoidHom Complex.continuous_ofReal).tprod_eq.symm
    rw [hmap]
    refine tprod_congr fun m => by dsimp [g1]; push_cast; rfl
  have hg1_ne : (∏' m : ℕ, g1 m) ≠ 0 := by
    have hne : (dedekindEtaRect ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (dedekindEtaRect_pos hρ).ne'
    rw [heta_eq] at hne; exact right_ne_zero_of_mul hne
  have hdiv : jacobiTheta1Rect ρ z / (dedekindEtaRect ρ : ℂ) =
      ((2 * Real.exp (-Real.pi * ρ / 6) : ℝ) : ℂ) * Complex.sin ((Real.pi : ℂ) * z) *
        (∏' m : ℕ, (g2 m * g3 m)) := by
    unfold jacobiTheta1Rect
    change ((2 * Real.exp (-Real.pi * ρ / 4) : ℝ) : ℂ) * Complex.sin ((Real.pi : ℂ) * z) *
        (∏' m : ℕ, (g1 m * g2 m * g3 m)) / (dedekindEtaRect ρ : ℂ) = _
    rw [hsplit, heta_eq]
    have hexp_ne : ((Real.exp (-Real.pi * ρ / 12) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    have hexp_div : ((2 * Real.exp (-Real.pi * ρ / 4) : ℝ) : ℂ) / ((Real.exp (-Real.pi * ρ / 12) : ℝ) : ℂ) =
        ((2 * Real.exp (-Real.pi * ρ / 6) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div]
      congr 1; rw [mul_div_assoc, ← Real.exp_sub]; congr 2; ring
    rw [← hexp_div]
    field_simp [hexp_ne, hg1_ne]
  have hnorm_prod : ‖∏' m : ℕ, (g2 m * g3 m)‖ ^ 2 = ∏' m : ℕ, (‖g2 m‖ ^ 2 * ‖g3 m‖ ^ 2) := by
    have hmp23 := hmp2.mul hmp3
    have hlim1 := ((hmp23.hasProd.tendsto_prod_nat).norm).pow 2
    have hmp_sq : Multipliable (fun m : ℕ => ‖g2 m‖ ^ 2 * ‖g3 m‖ ^ 2) := by
      let φ : ℂ →* ℝ :=
        { toFun := fun u : ℂ => ‖u‖ ^ 2
          map_one' := by simp
          map_mul' := fun a b => by rw [norm_mul, mul_pow] }
      have h := hmp23.hasProd.map φ (continuous_norm.pow 2)
      exact ⟨_, h.congr_fun fun m => by change _ = ‖g2 m * g3 m‖ ^ 2; rw [norm_mul, mul_pow]⟩
    have hlim2 := hmp_sq.hasProd.tendsto_prod_nat
    refine tendsto_nhds_unique hlim1 (hlim2.congr fun N => ?_)
    rw [norm_prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun m _ => by rw [norm_mul, mul_pow]
  rw [hdiv, norm_mul, norm_mul, mul_pow, mul_pow, hnorm_prod,
    Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.exp (-Real.pi * ρ / 6)),
    mul_pow, ← Real.exp_nat_mul]
  have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
  have h3 : ((2 : ℕ) : ℝ) * (-Real.pi * ρ / 6) = -Real.pi * ρ / 3 := by push_cast; ring
  rw [h4, h3]; ring

private lemma tendsto_outer_sin_prod_unit {ρ : ℝ} (hρ : 0 < ρ) (β₁ β₂ : ℝ) :
    Tendsto (fun N : ℕ =>
      (∏ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (4 * ‖Complex.sin ((Real.pi : ℂ) * ((β₂ : ℂ) + Complex.I * (ρ : ℂ) * ((m : ℂ) + (β₁ : ℂ))))‖ ^ 2)) /
      Real.exp (2 * Real.pi * ρ * ((N : ℝ) * ((N : ℝ) + 1) + β₁ ^ 2))) atTop
      (nhds (Real.exp (Real.pi * ρ / 3) *
        (Real.exp (-2 * Real.pi * ρ * β₁ ^ 2) *
          ‖jacobiTheta1Rect ρ ((β₂ : ℂ) + Complex.I * (ρ : ℂ) * (β₁ : ℂ)) / (dedekindEtaRect ρ : ℂ)‖ ^ 2))) := by
  -- First prove for `β₁ ∈ ℝ` directly by expressing each pair `(m, -m)` cleanly!
  set z : ℂ := (β₂ : ℂ) + Complex.I * (ρ : ℂ) * (β₁ : ℂ)
  have hpair : ∀ m : ℕ,
      (4 * ‖Complex.sin ((Real.pi : ℂ) * ((β₂ : ℂ) + Complex.I * (ρ : ℂ) * (((m + 1 : ℕ) : ℂ) + (β₁ : ℂ))))‖ ^ 2) *
      (4 * ‖Complex.sin ((Real.pi : ℂ) * ((β₂ : ℂ) + Complex.I * (ρ : ℂ) * ((-((m + 1 : ℕ) : ℂ)) + (β₁ : ℂ))))‖ ^ 2) =
      Real.exp (4 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ)) *
        (‖1 - Complex.exp (2 * Real.pi * Complex.I * z - 2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ))‖ ^ 2 *
         ‖1 - Complex.exp (-(2 * Real.pi * Complex.I * z) - 2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ))‖ ^ 2) := fun m => by
    have hpos := norm_sin_pi_complex_pos_im β₂ (ρ * (((m + 1 : ℕ) : ℝ) + β₁))
    have hneg := norm_sin_pi_complex_neg_im β₂ (ρ * (-((m + 1 : ℕ) : ℝ) + β₁))
    have ha1 : (β₂ : ℂ) + Complex.I * (ρ : ℂ) * (((m + 1 : ℕ) : ℂ) + (β₁ : ℂ)) =
        (β₂ : ℂ) + Complex.I * ((ρ * (((m + 1 : ℕ) : ℝ) + β₁) : ℝ) : ℂ) := by push_cast; ring
    have ha2 : (β₂ : ℂ) + Complex.I * (ρ : ℂ) * (-((m + 1 : ℕ) : ℂ) + (β₁ : ℂ)) =
        (β₂ : ℂ) + Complex.I * ((ρ * (-((m + 1 : ℕ) : ℝ) + β₁) : ℝ) : ℂ) := by push_cast; ring
    have he1 : 2 * Real.pi * Complex.I * (β₂ : ℂ) - 2 * Real.pi * ((ρ * (((m + 1 : ℕ) : ℝ) + β₁) : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * z - 2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ) := by
      dsimp [z]; push_cast; linear_combination -2 * (Real.pi : ℂ) * (ρ : ℂ) * (β₁ : ℂ) * Complex.I_mul_I
    have he2 : -(2 * Real.pi * Complex.I * (β₂ : ℂ)) + 2 * Real.pi * ((ρ * (-((m + 1 : ℕ) : ℝ) + β₁) : ℝ) : ℂ) =
        -(2 * Real.pi * Complex.I * z) - 2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ) := by
      dsimp [z]; push_cast; linear_combination 2 * (Real.pi : ℂ) * (ρ : ℂ) * (β₁ : ℂ) * Complex.I_mul_I
    rw [ha1, ha2, hpos, hneg, he1, he2]
    have hexp_sum : Real.exp (2 * Real.pi * (ρ * (((m + 1 : ℕ) : ℝ) + β₁))) *
        Real.exp (-2 * Real.pi * (ρ * (-((m + 1 : ℕ) : ℝ) + β₁))) =
        Real.exp (4 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (2 * Real.pi * (ρ * (((m + 1 : ℕ) : ℝ) + β₁))) *
          ‖1 - Complex.exp (2 * Real.pi * Complex.I * z - 2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ))‖ ^ 2 *
          (Real.exp (-2 * Real.pi * (ρ * (-((m + 1 : ℕ) : ℝ) + β₁))) *
          ‖1 - Complex.exp (-(2 * Real.pi * Complex.I * z) - 2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ))‖ ^ 2)
        = (Real.exp (2 * Real.pi * (ρ * (((m + 1 : ℕ) : ℝ) + β₁))) *
            Real.exp (-2 * Real.pi * (ρ * (-((m + 1 : ℕ) : ℝ) + β₁)))) *
          (‖1 - Complex.exp (2 * Real.pi * Complex.I * z - 2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ))‖ ^ 2 *
           ‖1 - Complex.exp (-(2 * Real.pi * Complex.I * z) - 2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ))‖ ^ 2) := by ring
      _ = _ := by rw [hexp_sum]
  have hsum_exp : ∀ N : ℕ, ∏ m ∈ Finset.range N, Real.exp (4 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ)) =
      Real.exp (2 * Real.pi * ρ * ((N : ℝ) * ((N : ℝ) + 1))) := fun N => by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, ← Real.exp_add]; congr 1; push_cast; ring
  have hsplit : ∀ N : ℕ,
      (∏ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (4 * ‖Complex.sin ((Real.pi : ℂ) * ((β₂ : ℂ) + Complex.I * (ρ : ℂ) * ((m : ℂ) + (β₁ : ℂ))))‖ ^ 2)) /
      Real.exp (2 * Real.pi * ρ * ((N : ℝ) * ((N : ℝ) + 1) + β₁ ^ 2)) =
      Real.exp (-2 * Real.pi * ρ * β₁ ^ 2) * (4 * ‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2) *
        ∏ m ∈ Finset.range N,
          (‖1 - Complex.exp (2 * Real.pi * Complex.I * z - 2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ))‖ ^ 2 *
           ‖1 - Complex.exp (-(2 * Real.pi * Complex.I * z) - 2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ))‖ ^ 2) := fun N => by
    have hprod_Icc : ∏ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (4 * ‖Complex.sin ((Real.pi : ℂ) * ((β₂ : ℂ) + Complex.I * (ρ : ℂ) * ((m : ℂ) + (β₁ : ℂ))))‖ ^ 2) =
        (4 * ‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2) *
          ∏ m ∈ Finset.range N,
            ((4 * ‖Complex.sin ((Real.pi : ℂ) * ((β₂ : ℂ) + Complex.I * (ρ : ℂ) * (((m + 1 : ℕ) : ℂ) + (β₁ : ℂ))))‖ ^ 2) *
             (4 * ‖Complex.sin ((Real.pi : ℂ) * ((β₂ : ℂ) + Complex.I * (ρ : ℂ) * ((-((m + 1 : ℕ) : ℂ)) + (β₁ : ℂ))))‖ ^ 2)) := by
      induction N with
      | zero => simp [z]
      | succ n ih =>
        have hsub : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
            insert ((n + 1 : ℕ) : ℤ) (insert (-((n + 1 : ℕ) : ℤ)) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot1 : ((n + 1 : ℕ) : ℤ) ∉ insert (-((n + 1 : ℕ) : ℤ)) (Finset.Icc (-(n : ℤ)) (n : ℤ)) := by
          simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have hnot2 : -((n + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
          simp only [Finset.mem_Icc]; omega
        rw [hsub, Finset.prod_insert hnot1, Finset.prod_insert hnot2, ih, Finset.prod_range_succ]
        push_cast; ring
    rw [hprod_Icc, Finset.prod_congr rfl fun m _ => hpair m, Finset.prod_mul_distrib, hsum_exp N]
    have hden : Real.exp (2 * Real.pi * ρ * ((N : ℝ) * ((N : ℝ) + 1) + β₁ ^ 2)) =
        Real.exp (2 * Real.pi * ρ * ((N : ℝ) * ((N : ℝ) + 1))) * Real.exp (2 * Real.pi * ρ * β₁ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hden, show Real.exp (-2 * Real.pi * ρ * β₁ ^ 2) = (Real.exp (2 * Real.pi * ρ * β₁ ^ 2))⁻¹ by
      rw [← Real.exp_neg]; congr 1; ring]
    have h1 : Real.exp (2 * Real.pi * ρ * ((N : ℝ) * ((N : ℝ) + 1))) ≠ 0 := (Real.exp_pos _).ne'
    have h2 : Real.exp (2 * Real.pi * ρ * β₁ ^ 2) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [h1, h2]
  -- Now take `N → ∞` using multipliability of the infinite product!
  set q : ℝ := Real.exp (-Real.pi * ρ)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  set g2 : ℕ → ℂ := fun m => 1 - Complex.exp (2 * Real.pi * Complex.I * z - 2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ))
  set g3 : ℕ → ℂ := fun m => 1 - Complex.exp (-(2 * Real.pi * Complex.I * z) - 2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ))
  have hmp2 : Multipliable g2 := (multipliable_one_add_geom hq0 hq1
      (-((q : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z)))).congr fun m => by
    dsimp [g2, q]
    rw [neg_mul, mul_assoc ((Real.exp (-Real.pi * ρ) : ℝ) : ℂ), mul_comm (Complex.exp _),
      ← mul_assoc, ← pow_succ', ← Complex.ofReal_pow, ← Real.exp_nat_mul, Complex.ofReal_exp,
      ← sub_eq_add_neg, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hmp3 : Multipliable g3 := (multipliable_one_add_geom hq0 hq1
      (-((q : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * z))))).congr fun m => by
    dsimp [g3, q]
    rw [neg_mul, mul_assoc ((Real.exp (-Real.pi * ρ) : ℝ) : ℂ), mul_comm (Complex.exp _),
      ← mul_assoc, ← pow_succ', ← Complex.ofReal_pow, ← Real.exp_nat_mul, Complex.ofReal_exp,
      ← sub_eq_add_neg, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hmp_sq : Multipliable (fun m : ℕ => ‖g2 m‖ ^ 2 * ‖g3 m‖ ^ 2) := by
    let φ : ℂ →* ℝ :=
      { toFun := fun u : ℂ => ‖u‖ ^ 2
        map_one' := by simp
        map_mul' := fun a b => by rw [norm_mul, mul_pow] }
    have h := (hmp2.mul hmp3).hasProd.map φ (continuous_norm.pow 2)
    exact ⟨_, h.congr_fun fun m => by change _ = ‖g2 m * g3 m‖ ^ 2; rw [norm_mul, mul_pow]⟩
  have hlim := (hmp_sq.hasProd.tendsto_prod_nat).const_mul
    (Real.exp (-2 * Real.pi * ρ * β₁ ^ 2) * (4 * ‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2))
  have htarget : Real.exp (-2 * Real.pi * ρ * β₁ ^ 2) * (4 * ‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2) *
      (∏' m : ℕ, (‖g2 m‖ ^ 2 * ‖g3 m‖ ^ 2)) =
      Real.exp (Real.pi * ρ / 3) * (Real.exp (-2 * Real.pi * ρ * β₁ ^ 2) *
        ‖jacobiTheta1Rect ρ z / (dedekindEtaRect ρ : ℂ)‖ ^ 2) := by
    rw [norm_jacobiTheta1Rect_div_eta_prod hρ β₁ β₂]
    have hcan : Real.exp (Real.pi * ρ / 3) * Real.exp (-Real.pi * ρ / 3) = 1 := by
      rw [← Real.exp_add, show Real.pi * ρ / 3 + -Real.pi * ρ / 3 = 0 by ring, Real.exp_zero]
    calc Real.exp (-2 * Real.pi * ρ * β₁ ^ 2) * (4 * ‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2) *
          (∏' m : ℕ, (‖g2 m‖ ^ 2 * ‖g3 m‖ ^ 2))
        = 1 * (Real.exp (-2 * Real.pi * ρ * β₁ ^ 2) * (4 * ‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2) *
            (∏' m : ℕ, (‖g2 m‖ ^ 2 * ‖g3 m‖ ^ 2))) := (one_mul _).symm
      _ = (Real.exp (Real.pi * ρ / 3) * Real.exp (-Real.pi * ρ / 3)) *
          (Real.exp (-2 * Real.pi * ρ * β₁ ^ 2) * (4 * ‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2) *
            (∏' m : ℕ, (‖g2 m‖ ^ 2 * ‖g3 m‖ ^ 2))) := by rw [hcan]
      _ = _ := by ring
  rw [htarget] at hlim
  exact hlim.congr fun N => (hsplit N).symm

/-- **Exact Outer `m ∈ [-N, N]` Iterated Spectral Ratio Limit with Local Schwinger Counterterm:**
for every `ρ > 0`, every `(β₁, β₂) ∈ ℝ²`, and every non-singular reference `(β₁⁰, β₂⁰) ∉ ℤ²`,
multiplying the symmetric outer product of inner sine-product ratios by the exact local
gauge-restoring Schwinger mass counterterm `exp(-2π ρ (β₁² - (β₁⁰)²))` converges as `N → ∞` to
`(exp(-2π ρ β₁²) |ϑ₁(β₂ + iρ β₁ | iρ) / η(iρ)|²) / (exp(-2π ρ (β₁⁰)²) |ϑ₁(β₂⁰ + iρ β₁⁰ | iρ) / η(iρ)|²)`. -/
theorem tendsto_outer_sin_ratio_eq_theta_ratio {ρ : ℝ} (hρ : 0 < ρ)
    (β₁ β₂ β₁₀ β₂₀ : ℝ)
    (href : ¬ ((∃ m : ℤ, β₁₀ = m) ∧ (∃ n : ℤ, β₂₀ = n))) :
    Tendsto (fun N : ℕ =>
      Real.exp (-2 * Real.pi * ρ * (β₁ ^ 2 - β₁₀ ^ 2)) *
        ∏ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (‖Complex.sin ((Real.pi : ℂ) * ((β₂ : ℂ) + Complex.I * (ρ : ℂ) * ((m : ℂ) + (β₁ : ℂ))))‖ ^ 2 /
           ‖Complex.sin ((Real.pi : ℂ) * ((β₂₀ : ℂ) + Complex.I * (ρ : ℂ) * ((m : ℂ) + (β₁₀ : ℂ))))‖ ^ 2))
      atTop
      (nhds ((Real.exp (-2 * Real.pi * ρ * β₁ ^ 2) *
          ‖jacobiTheta1Rect ρ ((β₂ : ℂ) + Complex.I * (ρ : ℂ) * (β₁ : ℂ)) / (dedekindEtaRect ρ : ℂ)‖ ^ 2) /
        (Real.exp (-2 * Real.pi * ρ * β₁₀ ^ 2) *
          ‖jacobiTheta1Rect ρ ((β₂₀ : ℂ) + Complex.I * (ρ : ℂ) * (β₁₀ : ℂ)) / (dedekindEtaRect ρ : ℂ)‖ ^ 2))) := by
  have hden_ne : Real.exp (Real.pi * ρ / 3) *
      (Real.exp (-2 * Real.pi * ρ * β₁₀ ^ 2) *
        ‖jacobiTheta1Rect ρ ((β₂₀ : ℂ) + Complex.I * (ρ : ℂ) * (β₁₀ : ℂ)) / (dedekindEtaRect ρ : ℂ)‖ ^ 2) ≠ 0 := by
    have hθ_ne : jacobiTheta1Rect ρ ((β₂₀ : ℂ) + Complex.I * (ρ : ℂ) * (β₁₀ : ℂ)) ≠ 0 := by
      intro h0
      obtain ⟨n, m, hnm⟩ := (jacobiTheta1Rect_eq_zero_iff hρ _).mp h0
      have hre := congrArg Complex.re hnm
      have him := congrArg Complex.im hnm
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.intCast_re,
        Complex.intCast_im, zero_mul, mul_zero, one_mul, sub_zero, add_zero, zero_add] at hre him
      exact href ⟨⟨m, by nlinarith⟩, ⟨n, hre⟩⟩
    have hη_ne : (dedekindEtaRect ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (dedekindEtaRect_pos hρ).ne'
    exact mul_ne_zero (Real.exp_pos _).ne'
      (mul_ne_zero (Real.exp_pos _).ne' (pow_ne_zero 2 (norm_ne_zero_iff.mpr (div_ne_zero hθ_ne hη_ne))))
  have hquot := (tendsto_outer_sin_prod_unit hρ β₁ β₂).div (tendsto_outer_sin_prod_unit hρ β₁₀ β₂₀) hden_ne
  rw [mul_div_mul_left _ _ (Real.exp_pos _).ne'] at hquot
  refine hquot.congr fun N => ?_
  dsimp only [Pi.div_apply]
  rw [Finset.prod_div_distrib]
  have h4 : ∀ f : ℤ → ℝ, ∏ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (4 * f m) =
      4 ^ (Finset.Icc (-(N : ℤ)) (N : ℤ)).card * ∏ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f m := fun f => by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  rw [h4, h4]
  have h4ne : (4 : ℝ) ^ (Finset.Icc (-(N : ℤ)) (N : ℤ)).card ≠ 0 := by positivity
  have hexp_ratio : Real.exp (2 * Real.pi * ρ * ((N : ℝ) * ((N : ℝ) + 1) + β₁₀ ^ 2)) /
      Real.exp (2 * Real.pi * ρ * ((N : ℝ) * ((N : ℝ) + 1) + β₁ ^ 2)) =
      Real.exp (-2 * Real.pi * ρ * (β₁ ^ 2 - β₁₀ ^ 2)) := by
    rw [← Real.exp_sub]; congr 1; ring
  have he1 : Real.exp (2 * Real.pi * ρ * ((N : ℝ) * ((N : ℝ) + 1) + β₁ ^ 2)) ≠ 0 := (Real.exp_pos _).ne'
  have he2 : Real.exp (2 * Real.pi * ρ * ((N : ℝ) * ((N : ℝ) + 1) + β₁₀ ^ 2)) ≠ 0 := (Real.exp_pos _).ne'
  rw [← hexp_ratio]
  field_simp [h4ne, he1, he2]

end

end SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral
