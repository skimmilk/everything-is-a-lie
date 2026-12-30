/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral.TorusDiracSpectrum
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral.FlatSpectralRatio
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Flat-Connection 2D Torus Fermion Determinant & Exact Parseval Holonomy Integrals

Derives the exact normalized flat-connection fermion determinant `detFlat L₁ L₂ ν α` on the
rectangular torus `T²(L₁, L₂)` (`L₁, L₂ > 0`, modular parameter `τ = i L₂ / L₁`) directly from
the discrete spectrum `λ_{m, n}(a)` of `D_a` proved in `TorusDiracSpectrum.lean`:

1. **Finite-Mode Spectral-Ratio Derivation (`innerModeProd`, `tendsto_innerModeProd_ratio`,
   `tendsto_iterated_spectral_ratio_eq_detFlat_ratio`):** proves that taking the iterated
   finite-mode spectral ratio of `|λ_{m, n}(a)|²` (inner `n ∈ [-M, M]` via Euler's sine product,
   outer `m ∈ [-N, N]`) multiplied by the exact local gauge-restoring Schwinger mass counterterm
   `exp(-2π (L₂/L₁) ((ν₁ + α₁)² - (ν₁⁰ + α₁⁰)²))` converges to `detFlat(ν, α) / detFlat(ν⁰, α⁰)`.
2. **Positivity, Vanishing Criterion, Periodicity & Modular `S`-Invariance (`detFlat_nonneg`,
   `detFlat_eq_zero_iff`, `detFlat_periodic`, `detFlat_modular_S_invariance`,
   `continuous_detFlat`):** proves `detFlat ≥ 0`, exact vanishing iff `(ν₁ + α₁, ν₂ + α₂) ∈ ℤ²`,
   exact `ℤ²` large-gauge holonomy periodicity, and exact `L₁ ↔ L₂` modular `S`-invariance.
3. **Exact Parseval & Gaussian Holonomy Integrals (`integral_detFlat_alpha2`,
   `integral_detFlat_alpha2_antiperiodic`, `integral_detFlat_unitSquare`):** evaluates
   `∫₀¹ detFlat(α₁, α₂) dα₂` in closed form (recovering `ϑ₃(0 | 2i L₂/L₁) / |η(i L₂/L₁)|²` at
   `ν₁ + α₁ = 1/2`), and proves `∫₀¹ ∫₀¹ detFlat(α₁, α₂) dα₂ dα₁ = 1 / (√(2 L₂/L₁) |η(i L₂/L₁)|²) > 0`,
   strictly independent of the spin structure `(ν₁, ν₂)`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral

open scoped Real BigOperators ComplexConjugate
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D

noncomputable section

/-! ### 1. Exact Finite-Mode Spectral Ratio Derivation of `detFlat` -/

/-- Inner finite-mode spectral product `∏_{n=-M}^M |λ_{m, n}(ν, α)|²` for fixed `m ∈ ℤ`. -/
def innerModeProd (L₁ L₂ : ℝ) (ν α : ℝ × ℝ) (m : ℤ) (M : ℕ) : ℝ :=
  ∏ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖diracEigRect L₁ L₂ ν α m n‖ ^ 2

/-- Gauge-invariant flat-connection fermion determinant on `T²(L₁, L₂)` (`ρ = L₂ / L₁`):
`detFlat(ν, α) = exp(-2π ρ (ν₁ + α₁)²) |ϑ₁((ν₂ + α₂) + iρ (ν₁ + α₁) | iρ) / η(iρ)|²`. -/
def detFlat (L₁ L₂ : ℝ) (ν α : ℝ × ℝ) : ℝ :=
  let ρ : ℝ := L₂ / L₁
  Real.exp (-2 * Real.pi * ρ * (ν.1 + α.1) ^ 2) *
    ‖jacobiTheta1Rect ρ (((ν.2 + α.2 : ℝ) : ℂ) + Complex.I * (ρ : ℂ) * ((ν.1 + α.1 : ℝ) : ℂ)) /
      (dedekindEtaRect ρ : ℂ)‖ ^ 2

/-- **Inner `M → ∞` Finite-Mode Spectral Ratio Limit of `D_a`:**
for every `L₁, L₂ > 0`, `m ∈ ℤ`, and non-singular reference `(ν₀, α₀)` (`(ν₀.1 + α₀.1, ν₀.2 + α₀.2) ∉ ℤ²`),
`innerModeProd L₁ L₂ ν α m M / innerModeProd L₁ L₂ ν₀ α₀ m M` converges to
`|sin(π ((ν₂ + α₂) + i (L₂/L₁)(m + ν₁ + α₁)))|² / |sin(π ((ν₂⁰ + α₂⁰) + i (L₂/L₁)(m + ν₁⁰ + α₁⁰)))|²`. -/
theorem tendsto_innerModeProd_ratio {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (ν α ν₀ α₀ : ℝ × ℝ) (href : ¬ ((∃ k : ℤ, ν₀.1 + α₀.1 = k) ∧ (∃ l : ℤ, ν₀.2 + α₀.2 = l)))
    (m : ℤ) :
    let ρ : ℝ := L₂ / L₁
    Tendsto (fun M : ℕ => innerModeProd L₁ L₂ ν α m M / innerModeProd L₁ L₂ ν₀ α₀ m M) atTop
      (nhds (‖Complex.sin ((Real.pi : ℂ) * (((ν.2 + α.2 : ℝ) : ℂ) +
          Complex.I * (ρ : ℂ) * ((m : ℂ) + ((ν.1 + α.1 : ℝ) : ℂ))))‖ ^ 2 /
        ‖Complex.sin ((Real.pi : ℂ) * (((ν₀.2 + α₀.2 : ℝ) : ℂ) +
          Complex.I * (ρ : ℂ) * ((m : ℂ) + ((ν₀.1 + α₀.1 : ℝ) : ℂ))))‖ ^ 2)) := by
  intro ρ
  have hρ : 0 < ρ := div_pos hL₂ hL₁
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * (((ν₀.2 + α₀.2 : ℝ) : ℂ) +
      Complex.I * ((ρ * ((m : ℝ) + (ν₀.1 + α₀.1)) : ℝ) : ℂ))) ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := Complex.sin_eq_zero_iff.mp h0
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hz : (((ν₀.2 + α₀.2 : ℝ) : ℂ) + Complex.I * ((ρ * ((m : ℝ) + (ν₀.1 + α₀.1)) : ℝ) : ℂ)) = (n : ℂ) :=
      mul_left_cancel₀ hpiC (by linear_combination hn)
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.intCast_re,
      Complex.intCast_im, zero_mul, mul_zero, one_mul, sub_zero, add_zero, zero_add] at hre him
    have hm0 : (m : ℝ) + (ν₀.1 + α₀.1) = 0 := (mul_eq_zero.mp him).resolve_left hρ.ne'
    exact href ⟨⟨-m, by push_cast; linarith⟩, ⟨n, hre⟩⟩
  have hlim := tendsto_inner_euler_ratio (ν.2 + α.2) (ρ * ((m : ℝ) + (ν.1 + α.1)))
    (ν₀.2 + α₀.2) (ρ * ((m : ℝ) + (ν₀.1 + α₀.1))) hsin_ne
  have hnorm_fac : ∀ (ν' α' : ℝ × ℝ) (n : ℤ),
      ‖diracEigRect L₁ L₂ ν' α' m n‖ ^ 2 =
        (2 * Real.pi / L₂) ^ 2 * (((n : ℝ) + (ν'.2 + α'.2)) ^ 2 + (ρ * ((m : ℝ) + (ν'.1 + α'.1))) ^ 2) := fun ν' α' n => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [diracEigRect, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul,
      sub_zero, add_zero, zero_add]
    dsimp [ρ]; field_simp [hL₁.ne', hL₂.ne']; ring
  have harg_eq : ∀ (ν' α' : ℝ × ℝ),
      (((ν'.2 + α'.2 : ℝ) : ℂ) + Complex.I * ((ρ * ((m : ℝ) + (ν'.1 + α'.1)) : ℝ) : ℂ)) =
        (((ν'.2 + α'.2 : ℝ) : ℂ) + Complex.I * (ρ : ℂ) * ((m : ℂ) + ((ν'.1 + α'.1 : ℝ) : ℂ))) := fun ν' α' => by
    push_cast; ring
  rw [harg_eq ν α, harg_eq ν₀ α₀] at hlim
  refine hlim.congr fun M => ?_
  unfold innerModeProd
  simp_rw [hnorm_fac, Finset.prod_mul_distrib, Finset.prod_const]
  have hcne : ((2 * Real.pi / L₂) ^ 2) ^ (Finset.Icc (-(M : ℤ)) (M : ℤ)).card ≠ 0 := by positivity
  exact (mul_div_mul_left _ _ hcne).symm

/-- **Exact Iterated Finite-Mode Spectral Ratio Derivation of `detFlat`:**
multiplying the outer symmetric product `∏_{m=-N}^N r_m` of the `M → ∞` inner spectral ratios of
`D_a` by the exact local gauge-restoring Schwinger mass counterterm
`exp(-2π (L₂/L₁) ((ν₁ + α₁)² - (ν₁⁰ + α₁⁰)²))` converges as `N → ∞` to `detFlat(ν, α) / detFlat(ν⁰, α⁰)`. -/
theorem tendsto_iterated_spectral_ratio_eq_detFlat_ratio {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (ν α ν₀ α₀ : ℝ × ℝ) (href : ¬ ((∃ k : ℤ, ν₀.1 + α₀.1 = k) ∧ (∃ l : ℤ, ν₀.2 + α₀.2 = l))) :
    let ρ : ℝ := L₂ / L₁
    Tendsto (fun N : ℕ =>
      Real.exp (-2 * Real.pi * ρ * ((ν.1 + α.1) ^ 2 - (ν₀.1 + α₀.1) ^ 2)) *
        ∏ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (‖Complex.sin ((Real.pi : ℂ) * (((ν.2 + α.2 : ℝ) : ℂ) +
              Complex.I * (ρ : ℂ) * ((m : ℂ) + ((ν.1 + α.1 : ℝ) : ℂ))))‖ ^ 2 /
           ‖Complex.sin ((Real.pi : ℂ) * (((ν₀.2 + α₀.2 : ℝ) : ℂ) +
              Complex.I * (ρ : ℂ) * ((m : ℂ) + ((ν₀.1 + α₀.1 : ℝ) : ℂ))))‖ ^ 2))
      atTop
      (nhds (detFlat L₁ L₂ ν α / detFlat L₁ L₂ ν₀ α₀)) :=
  tendsto_outer_sin_ratio_eq_theta_ratio (div_pos hL₂ hL₁) (ν.1 + α.1) (ν.2 + α.2) (ν₀.1 + α₀.1) (ν₀.2 + α₀.2) href

/-! ### 2. Positivity, Vanishing Criterion, Periodicity & Modular `S`-Invariance -/

theorem detFlat_nonneg (L₁ L₂ : ℝ) (ν α : ℝ × ℝ) : 0 ≤ detFlat L₁ L₂ ν α := by
  unfold detFlat; positivity

/-- **Exact Vanishing Criterion for `detFlat`:**
`detFlat L₁ L₂ ν α = 0 ↔ (ν₁ + α₁, ν₂ + α₂) ∈ ℤ²` (matching `diracEigRect_zero_iff` identically!). -/
theorem detFlat_eq_zero_iff {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (ν α : ℝ × ℝ) :
    detFlat L₁ L₂ ν α = 0 ↔
      (∃ m : ℤ, ν.1 + α.1 = (m : ℝ)) ∧ (∃ n : ℤ, ν.2 + α.2 = (n : ℝ)) := by
  have hρ : 0 < L₂ / L₁ := div_pos hL₂ hL₁
  have hη : (dedekindEtaRect (L₂ / L₁) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (dedekindEtaRect_pos hρ).ne'
  unfold detFlat
  rw [mul_eq_zero, or_iff_right (Real.exp_pos _).ne', sq_eq_zero_iff, norm_eq_zero,
    div_eq_zero_iff, or_iff_left hη, jacobiTheta1Rect_eq_zero_iff hρ]
  constructor
  · rintro ⟨n, m, hnm⟩
    have hre := congrArg Complex.re hnm
    have him := congrArg Complex.im hnm
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.intCast_re,
      Complex.intCast_im, zero_mul, mul_zero, one_mul, sub_zero, add_zero, zero_add] at hre him
    exact ⟨⟨m, by nlinarith⟩, ⟨n, hre⟩⟩
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    exact ⟨n, m, by rw [hm, hn]; push_cast; ring⟩

/-- **Exact Large-Gauge `ℤ²`-Periodicity of `detFlat` in Holonomy `(α₁, α₂)`.** -/
theorem detFlat_periodic {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (ν α : ℝ × ℝ) :
    detFlat L₁ L₂ ν (α.1 + 1, α.2) = detFlat L₁ L₂ ν α ∧
    detFlat L₁ L₂ ν (α.1, α.2 + 1) = detFlat L₁ L₂ ν α := by
  have hρ : 0 < L₂ / L₁ := div_pos hL₂ hL₁
  set ρ : ℝ := L₂ / L₁
  constructor
  · unfold detFlat
    have hz : (((ν.2 + α.2 : ℝ) : ℂ) + Complex.I * (ρ : ℂ) * ((ν.1 + (α.1 + 1) : ℝ) : ℂ)) =
        (((ν.2 + α.2 : ℝ) : ℂ) + Complex.I * (ρ : ℂ) * ((ν.1 + α.1 : ℝ) : ℂ)) + Complex.I * (ρ : ℂ) := by
      push_cast; ring
    change Real.exp (-2 * Real.pi * ρ * (ν.1 + (α.1 + 1)) ^ 2) *
        ‖jacobiTheta1Rect ρ (((ν.2 + α.2 : ℝ) : ℂ) + Complex.I * (ρ : ℂ) * ((ν.1 + (α.1 + 1) : ℝ) : ℂ)) /
          (dedekindEtaRect ρ : ℂ)‖ ^ 2 = _
    rw [hz, jacobiTheta1Rect_add_I_mul hρ, mul_div_assoc, norm_mul, norm_neg, Complex.norm_exp,
      mul_pow, ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 2
    have hre : ((Real.pi : ℂ) * (ρ : ℂ) - 2 * Real.pi * Complex.I *
        (((ν.2 + α.2 : ℝ) : ℂ) + Complex.I * (ρ : ℂ) * ((ν.1 + α.1 : ℝ) : ℂ))).re =
        Real.pi * ρ + 2 * Real.pi * ρ * (ν.1 + α.1) := by
      simp [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    rw [hre]; push_cast; ring
  · unfold detFlat
    have hz : (((ν.2 + (α.2 + 1) : ℝ) : ℂ) + Complex.I * (ρ : ℂ) * ((ν.1 + α.1 : ℝ) : ℂ)) =
        (((ν.2 + α.2 : ℝ) : ℂ) + Complex.I * (ρ : ℂ) * ((ν.1 + α.1 : ℝ) : ℂ)) + 1 := by
      push_cast; ring
    change Real.exp (-2 * Real.pi * ρ * (ν.1 + α.1) ^ 2) *
        ‖jacobiTheta1Rect ρ (((ν.2 + (α.2 + 1) : ℝ) : ℂ) + Complex.I * (ρ : ℂ) * ((ν.1 + α.1 : ℝ) : ℂ)) /
          (dedekindEtaRect ρ : ℂ)‖ ^ 2 = _
    rw [hz, jacobiTheta1Rect_add_one hρ, neg_div, norm_neg]

/-- **Exact Modular `S`-Invariance of `detFlat` (`L₁ ↔ L₂`, `(ν₁, α₁) ↔ (ν₂, α₂)`):**
connects the `τ = i L₂ / L₁` and `τ' = i L₁ / L₂` theta-to-eta representations identically. -/
theorem detFlat_modular_S_invariance {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (ν α : ℝ × ℝ) :
    detFlat L₁ L₂ ν α = detFlat L₂ L₁ (ν.2, ν.1) (α.2, α.1) := by
  have hρ : 0 < L₂ / L₁ := div_pos hL₂ hL₁
  have hinv : (L₂ / L₁)⁻¹ = L₁ / L₂ := inv_div L₂ L₁
  unfold detFlat
  simpa [hinv] using detFlat_modular_S_core hρ (ν.1 + α.1) (ν.2 + α.2)

theorem continuous_detFlat {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (ν : ℝ × ℝ) :
    Continuous (detFlat L₁ L₂ ν) := by
  have hρ : 0 < L₂ / L₁ := div_pos hL₂ hL₁
  unfold detFlat
  have hz : Continuous (fun α : ℝ × ℝ =>
      (((ν.2 + α.2 : ℝ) : ℂ) + Complex.I * ((L₂ / L₁ : ℝ) : ℂ) * ((ν.1 + α.1 : ℝ) : ℂ))) :=
    (Complex.continuous_ofReal.comp (continuous_const.add continuous_snd)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.add continuous_fst)))
  exact (Real.continuous_exp.comp (continuous_const.mul ((continuous_const.add continuous_fst).pow 2))).mul
    ((((continuous_jacobiTheta1Rect hρ).comp hz).div_const _).norm.pow 2)

/-! ### 3. Exact Parseval & Gaussian Holonomy Integrals of `detFlat` -/

private lemma summable_exp_neg_pi_quad {c : ℝ} (hc : 0 < c) (s : ℝ) :
    Summable (fun k : ℤ => Real.exp (-c * ((k : ℝ) + s) ^ 2)) := by
  have hbd : ∀ k : ℤ, Real.exp (-c * ((k : ℝ) + s) ^ 2) ≤
      Real.exp (2 * c * s ^ 2) * Real.exp (-(c / 2) * (k : ℝ) ^ 2) := fun k => by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ ((k : ℝ) + 2 * s) ^ 2 := sq_nonneg _
    nlinarith
  have hnat : Summable (fun n : ℕ => Real.exp (-(c / 2) * (n : ℝ) ^ 2)) := by
    have hlt : Real.exp (-(c / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
      (summable_geometric_of_lt_one (Real.exp_pos _).le hlt)
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      cases n with
      | zero => simp
      | succ m =>
        have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        nlinarith
    nlinarith
  have hint : Summable (fun k : ℤ => Real.exp (-(c / 2) * (k : ℝ) ^ 2)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hnat, hnat.congr fun n => by simp⟩
  exact Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hbd (hint.mul_left _)

/-- **Exact Single-Holonomy Parseval Evaluation of `detFlat`:**
for every `L₁, L₂ > 0`, spin structure `ν`, and fixed `α₁ ∈ ℝ`,
`∫ α₂ in 0..1, detFlat L₁ L₂ ν (α₁, α₂) = |η(i L₂/L₁)|⁻² ∑'_{k : ℤ} exp(-2π (L₂/L₁) (k + 1/2 + ν₁ + α₁)²)`. -/
theorem integral_detFlat_alpha2 {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (ν : ℝ × ℝ) (α₁ : ℝ) :
    let ρ : ℝ := L₂ / L₁
    ∫ α₂ in (0 : ℝ)..1, detFlat L₁ L₂ ν (α₁, α₂) =
      (dedekindEtaRect ρ)⁻¹ ^ 2 *
        ∑' k : ℤ, Real.exp (-2 * Real.pi * ρ * ((k : ℝ) + 1 / 2 + ν.1 + α₁) ^ 2) := by
  intro ρ
  have hρ : 0 < ρ := div_pos hL₂ hL₁
  have hη_pos : 0 < dedekindEtaRect ρ := dedekindEtaRect_pos hρ
  set β₁ : ℝ := ν.1 + α₁
  let c : ℤ → ℂ := fun k => (-1 : ℂ) ^ k * ((Real.exp (-Real.pi * ρ * ((k : ℝ) + 1 / 2 + β₁) ^ 2) : ℝ) : ℂ)
  have hnorm_c : ∀ k : ℤ, ‖c k‖ = Real.exp (-Real.pi * ρ * ((k : ℝ) + 1 / 2 + β₁) ^ 2) := fun k => by
    dsimp [c]; rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hsum_c : Summable (fun k : ℤ => ‖c k‖) :=
    (summable_exp_neg_pi_quad (mul_pos Real.pi_pos hρ) (1 / 2 + β₁)).congr fun k => by
      rw [hnorm_c]; congr 1; ring
  have hseries : ∀ α₂ : ℝ,
      detFlat L₁ L₂ ν (α₁, α₂) =
        (dedekindEtaRect ρ)⁻¹ ^ 2 *
          ‖∑' k : ℤ, c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((ν.2 + α₂ : ℝ) : ℂ))‖ ^ 2 := fun α₂ => by
    unfold detFlat
    have hpull : ((Real.exp (-Real.pi * ρ * β₁ ^ 2) : ℝ) : ℂ) *
        jacobiTheta1Rect ρ (((ν.2 + α₂ : ℝ) : ℂ) + Complex.I * (ρ : ℂ) * (β₁ : ℂ)) =
        (-Complex.I) * Complex.exp (Real.pi * Complex.I * ((ν.2 + α₂ : ℝ) : ℂ)) *
          ∑' k : ℤ, c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((ν.2 + α₂ : ℝ) : ℂ)) := by
      rw [jacobiTheta1Rect_eq_tsum hρ,
        mul_left_comm ((Real.exp (-Real.pi * ρ * β₁ ^ 2) : ℝ) : ℂ) (-Complex.I),
        mul_assoc (-Complex.I)]
      congr 1
      rw [← tsum_mul_left, ← tsum_mul_left]; refine tsum_congr fun k => ?_
      dsimp [c]
      rw [Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_exp]
      have harg : 2 * Real.pi * Complex.I * (((k : ℝ) + 1 / 2 : ℝ) : ℂ) *
            (((ν.2 + α₂ : ℝ) : ℂ) + Complex.I * (ρ : ℂ) * (β₁ : ℂ)) =
          (-2 * Real.pi * (ρ : ℂ) * (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * (β₁ : ℂ)) +
            (Real.pi * Complex.I * ((ν.2 + α₂ : ℝ) : ℂ) +
              2 * Real.pi * Complex.I * (k : ℂ) * ((ν.2 + α₂ : ℝ) : ℂ)) := by
        push_cast; linear_combination 2 * (Real.pi : ℂ) * (ρ : ℂ) * ((k : ℂ) + 1 / 2) * (β₁ : ℂ) * Complex.I_mul_I
      rw [harg, Complex.exp_add, Complex.exp_add]
      have hquad : Complex.exp ((-Real.pi * ρ * β₁ ^ 2 : ℝ) : ℂ) *
            Complex.exp ((-Real.pi * ρ * ((k : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) *
            Complex.exp (-2 * Real.pi * (ρ : ℂ) * (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * (β₁ : ℂ)) =
          Complex.exp ((-Real.pi * ρ * ((k : ℝ) + 1 / 2 + β₁) ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      calc Complex.exp ((-Real.pi * ρ * β₁ ^ 2 : ℝ) : ℂ) *
            ((-1 : ℂ) ^ k * Complex.exp ((-Real.pi * ρ * ((k : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) *
              (Complex.exp (-2 * Real.pi * (ρ : ℂ) * (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * (β₁ : ℂ)) *
                (Complex.exp (Real.pi * Complex.I * ((ν.2 + α₂ : ℝ) : ℂ)) *
                  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((ν.2 + α₂ : ℝ) : ℂ)))))
          = (-1 : ℂ) ^ k *
            (Complex.exp ((-Real.pi * ρ * β₁ ^ 2 : ℝ) : ℂ) *
              Complex.exp ((-Real.pi * ρ * ((k : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) *
              Complex.exp (-2 * Real.pi * (ρ : ℂ) * (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * (β₁ : ℂ))) *
            (Complex.exp (Real.pi * Complex.I * ((ν.2 + α₂ : ℝ) : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((ν.2 + α₂ : ℝ) : ℂ))) := by ring
        _ = _ := by rw [hquad]; ring
    have hnorm := congrArg (fun w : ℂ => ‖w‖ ^ 2) hpull
    have hunit : ‖(-Complex.I) * Complex.exp (Real.pi * Complex.I * ((ν.2 + α₂ : ℝ) : ℂ))‖ = 1 := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_exp]
      have hre : (Real.pi * Complex.I * ((ν.2 + α₂ : ℝ) : ℂ)).re = 0 := by
        simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      rw [hre, Real.exp_zero]
    rw [norm_mul, norm_mul, mul_pow, mul_pow, hunit, one_pow, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul] at hnorm
    have h2b : ((2 : ℕ) : ℝ) * (-Real.pi * ρ * β₁ ^ 2) = -2 * Real.pi * ρ * β₁ ^ 2 := by
      push_cast; ring
    rw [h2b] at hnorm
    change Real.exp (-2 * Real.pi * ρ * β₁ ^ 2) *
        ‖jacobiTheta1Rect ρ (((ν.2 + α₂ : ℝ) : ℂ) + Complex.I * (ρ : ℂ) * (β₁ : ℂ)) /
          (dedekindEtaRect ρ : ℂ)‖ ^ 2 = _
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg hη_pos.le,
      div_eq_inv_mul, ← inv_pow]
    calc Real.exp (-2 * Real.pi * ρ * β₁ ^ 2) *
          ((dedekindEtaRect ρ)⁻¹ ^ 2 * ‖jacobiTheta1Rect ρ (((ν.2 + α₂ : ℝ) : ℂ) + Complex.I * (ρ : ℂ) * (β₁ : ℂ))‖ ^ 2)
        = (dedekindEtaRect ρ)⁻¹ ^ 2 *
          (Real.exp (-2 * Real.pi * ρ * β₁ ^ 2) *
            ‖jacobiTheta1Rect ρ (((ν.2 + α₂ : ℝ) : ℂ) + Complex.I * (ρ : ℂ) * (β₁ : ℂ))‖ ^ 2) := by ring
      _ = _ := by rw [hnorm]
  let S : ℝ → ℂ := fun α₂ => ∑' k : ℤ, c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((ν.2 + α₂ : ℝ) : ℂ))
  have hsum_pair : Summable (fun p : ℤ × ℤ => ‖c p.1‖ * ‖c p.2‖) :=
    hsum_c.mul_of_nonneg hsum_c (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hS_sq : ∀ α₂ : ℝ, ‖S α₂‖ ^ 2 =
      (∑' p : ℤ × ℤ, c p.1 * conj (c p.2) *
        Complex.exp (2 * Real.pi * Complex.I * ((((p.1 - p.2 : ℤ) : ℝ) * (α₂ + ν.2) / 1 : ℝ) : ℂ))).re := fun α₂ => by
    have hnorm_e : ∀ (k : ℤ), ‖c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((ν.2 + α₂ : ℝ) : ℂ))‖ = ‖c k‖ := fun k => by
      rw [norm_mul, Complex.norm_exp]
      have hre : (2 * Real.pi * Complex.I * (k : ℂ) * ((ν.2 + α₂ : ℝ) : ℂ)).re = 0 := by
        simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      rw [hre, Real.exp_zero, mul_one]
    have hs1 : Summable (fun k : ℤ => ‖c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((ν.2 + α₂ : ℝ) : ℂ))‖) := by
      simpa only [hnorm_e] using hsum_c
    have hs2 : Summable (fun k : ℤ => ‖conj (c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((ν.2 + α₂ : ℝ) : ℂ)))‖) := by
      simpa only [Complex.norm_conj, hnorm_e] using hsum_c
    have hmul : S α₂ * conj (S α₂) =
        ∑' p : ℤ × ℤ, c p.1 * conj (c p.2) *
          Complex.exp (2 * Real.pi * Complex.I * ((((p.1 - p.2 : ℤ) : ℝ) * (α₂ + ν.2) / 1 : ℝ) : ℂ)) := by
      dsimp [S]
      rw [Complex.conj_tsum, tsum_mul_tsum_of_summable_norm hs1 hs2]
      refine tsum_congr fun ⟨k, l⟩ => ?_
      change c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((ν.2 + α₂ : ℝ) : ℂ)) *
          conj (c l * Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * ((ν.2 + α₂ : ℝ) : ℂ))) =
        c k * conj (c l) *
          Complex.exp (2 * Real.pi * Complex.I * ((((k - l : ℤ) : ℝ) * (α₂ + ν.2) / 1 : ℝ) : ℂ))
      have hce : conj (Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * ((ν.2 + α₂ : ℝ) : ℂ))) =
          Complex.exp (2 * Real.pi * (-Complex.I) * (l : ℂ) * ((ν.2 + α₂ : ℝ) : ℂ)) := by
        rw [← Complex.exp_conj]; congr 1
        simp [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
      rw [map_mul, hce]
      calc c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((ν.2 + α₂ : ℝ) : ℂ)) *
            (conj (c l) * Complex.exp (2 * Real.pi * (-Complex.I) * (l : ℂ) * ((ν.2 + α₂ : ℝ) : ℂ)))
          = c k * conj (c l) *
            (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((ν.2 + α₂ : ℝ) : ℂ)) *
              Complex.exp (2 * Real.pi * (-Complex.I) * (l : ℂ) * ((ν.2 + α₂ : ℝ) : ℂ))) := by ring
        _ = _ := by rw [← Complex.exp_add]; congr 2; push_cast; ring
    have hnsq : (‖S α₂‖ ^ 2 : ℝ) = (S α₂ * conj (S α₂)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hnsq, hmul]
  have hint_S : ∫ α₂ in (0 : ℝ)..1, ‖S α₂‖ ^ 2 =
      ∑' k : ℤ, Real.exp (-2 * Real.pi * ρ * ((k : ℝ) + 1 / 2 + β₁) ^ 2) := by
    simp_rw [hS_sq]
    let g : ℤ × ℤ → ℝ → ℂ := fun p α₂ =>
      c p.1 * conj (c p.2) *
        Complex.exp (2 * Real.pi * Complex.I * ((((p.1 - p.2 : ℤ) : ℝ) * (α₂ + ν.2) / 1 : ℝ) : ℂ))
    have hnorm_g : ∀ p α₂, ‖g p α₂‖ = ‖c p.1‖ * ‖c p.2‖ := fun p α₂ => by
      dsimp [g]; rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_exp]
      have hre : (2 * Real.pi * Complex.I * ((((p.1 - p.2 : ℤ) : ℝ) * (α₂ + ν.2) / 1 : ℝ) : ℂ)).re = 0 := by
        simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      rw [hre, Real.exp_zero, mul_one]
    have hre_tsum : ∀ α₂ : ℝ, (∑' p : ℤ × ℤ, g p α₂).re = ∑' p : ℤ × ℤ, (g p α₂).re := fun α₂ => by
      have hs : Summable (fun p : ℤ × ℤ => g p α₂) :=
        Summable.of_norm (by simpa only [hnorm_g] using hsum_pair)
      exact (Complex.reCLM.hasSum hs.hasSum).tsum_eq.symm
    change ∫ α₂ in (0 : ℝ)..1, (∑' p : ℤ × ℤ, g p α₂).re = _
    simp_rw [hre_tsum]
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hswap : ∫ α₂ in Set.Ioc (0 : ℝ) 1, (∑' p : ℤ × ℤ, (g p α₂).re) =
        ∑' p : ℤ × ℤ, ∫ α₂ in Set.Ioc (0 : ℝ) 1, (g p α₂).re := by
      refine integral_tsum (fun p => (by dsimp [g]; fun_prop : Continuous fun α₂ => (g p α₂).re).aestronglyMeasurable) ?_
      have hle : ∀ p : ℤ × ℤ, ∫⁻ α₂ in Set.Ioc (0 : ℝ) 1, ‖(g p α₂).re‖ₑ ≤ ENNReal.ofReal (‖c p.1‖ * ‖c p.2‖) := fun p => by
        calc ∫⁻ α₂ in Set.Ioc (0 : ℝ) 1, ‖(g p α₂).re‖ₑ
            ≤ ∫⁻ _α₂ in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (‖c p.1‖ * ‖c p.2‖) := by
              refine lintegral_mono fun α₂ => ?_
              rw [Real.enorm_eq_ofReal_abs]
              exact ENNReal.ofReal_le_ofReal ((Complex.abs_re_le_norm (g p α₂)).trans_eq (hnorm_g p α₂))
          _ = ENNReal.ofReal (‖c p.1‖ * ‖c p.2‖) := by simp [Real.volume_Ioc]
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum_pair]
      exact ENNReal.ofReal_ne_top
    rw [hswap]
    have heval : ∀ p : ℤ × ℤ, ∫ α₂ in Set.Ioc (0 : ℝ) 1, (g p α₂).re =
        if p.1 = p.2 then Real.exp (-2 * Real.pi * ρ * ((p.1 : ℝ) + 1 / 2 + β₁) ^ 2) else 0 := fun p => by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      have hre_int : ∫ α₂ in (0 : ℝ)..1, (g p α₂).re = (∫ α₂ in (0 : ℝ)..1, g p α₂).re :=
        Complex.reCLM.intervalIntegral_comp_comm (f := g p)
          ((by dsimp [g]; fun_prop : Continuous _).intervalIntegrable 0 1)
      rw [hre_int]
      dsimp [g]
      rw [intervalIntegral.integral_const_mul, intervalIntegral_cexp_two_pi_I_int zero_lt_one (p.1 - p.2) ν.2]
      by_cases h : p.1 = p.2
      · rw [if_pos (sub_eq_zero.mpr h), if_pos h, h, Complex.ofReal_one, mul_one,
          Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, hnorm_c, ← Real.exp_nat_mul]
        congr 1; push_cast; ring
      · rw [if_neg (sub_ne_zero.mpr h), if_neg h, mul_zero, Complex.zero_re]
    simp_rw [heval]
    have hts : Summable (fun k : ℤ => Real.exp (-2 * Real.pi * ρ * ((k : ℝ) + 1 / 2 + β₁) ^ 2)) := by
      have h := summable_exp_neg_pi_quad (show 0 < 2 * Real.pi * ρ by positivity) (1 / 2 + β₁)
      exact h.congr fun k => by congr 1; ring
    have hsum_d : HasSum (fun p : ℤ × ℤ => if p.1 = p.2 then Real.exp (-2 * Real.pi * ρ * ((p.1 : ℝ) + 1 / 2 + β₁) ^ 2) else 0)
        (∑' k : ℤ, Real.exp (-2 * Real.pi * ρ * ((k : ℝ) + 1 / 2 + β₁) ^ 2)) := by
      let eDiag : ℤ ≃ {p : ℤ × ℤ | p.1 = p.2} :=
        Equiv.ofBijective (fun k : ℤ => (⟨(k, k), rfl⟩ : {p : ℤ × ℤ | p.1 = p.2}))
          ⟨fun _ _ h => congrArg (fun x => x.1.1) h, fun ⟨⟨a, b⟩, hab⟩ => ⟨a, Subtype.ext (Prod.ext rfl hab)⟩⟩
      have hsub : HasSum (fun x : {p : ℤ × ℤ | p.1 = p.2} => Real.exp (-2 * Real.pi * ρ * ((x.1.1 : ℝ) + 1 / 2 + β₁) ^ 2))
          (∑' k : ℤ, Real.exp (-2 * Real.pi * ρ * ((k : ℝ) + 1 / 2 + β₁) ^ 2)) :=
        eDiag.hasSum_iff.mp hts.hasSum
      have hcomp := (hasSum_subtype_iff_indicator (s := {p : ℤ × ℤ | p.1 = p.2})
        (f := fun p : ℤ × ℤ => Real.exp (-2 * Real.pi * ρ * ((p.1 : ℝ) + 1 / 2 + β₁) ^ 2))).mp hsub
      exact hcomp.congr_fun fun p => by
        by_cases hp : p.1 = p.2
        · rw [Set.indicator_of_mem (show p ∈ {p : ℤ × ℤ | p.1 = p.2} from hp), if_pos hp]
        · rw [Set.indicator_of_notMem (show p ∉ {p : ℤ × ℤ | p.1 = p.2} from hp), if_neg hp]
    exact hsum_d.tsum_eq
  simp_rw [hseries, intervalIntegral.integral_const_mul]
  congr 1
  exact hint_S.trans (tsum_congr fun k => by dsimp [β₁]; congr 1; ring)

/-- **Exact Antiperiodic Single-Holonomy Evaluation (`ν₁ + α₁ = 1/2`):**
recovers `ϑ₃(0 | 2 i L₂ / L₁) / |η(i L₂ / L₁)|² = |η(i L₂ / L₁)|⁻² ∑_{n ∈ ℤ} q^{2 n²}`. -/
theorem integral_detFlat_alpha2_antiperiodic {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (ν : ℝ × ℝ) (α₁ : ℝ) (hanti : ν.1 + α₁ = 1 / 2) :
    let ρ : ℝ := L₂ / L₁
    ∫ α₂ in (0 : ℝ)..1, detFlat L₁ L₂ ν (α₁, α₂) =
      (dedekindEtaRect ρ)⁻¹ ^ 2 * ∑' n : ℤ, Real.exp (-2 * Real.pi * ρ * (n : ℝ) ^ 2) ∧
    (dedekindEtaRect ρ)⁻¹ ^ 2 * ∑' n : ℤ, Real.exp (-2 * Real.pi * ρ * (n : ℝ) ^ 2) =
      (jacobiTheta₂ 0 (2 * Complex.I * (ρ : ℂ))).re / (dedekindEtaRect ρ) ^ 2 := by
  intro ρ
  have hρ : 0 < ρ := div_pos hL₂ hL₁
  have h1 := integral_detFlat_alpha2 hL₁ hL₂ ν α₁
  have hshift : (∑' k : ℤ, Real.exp (-2 * Real.pi * ρ * ((k : ℝ) + 1 / 2 + ν.1 + α₁) ^ 2)) =
      ∑' n : ℤ, Real.exp (-2 * Real.pi * ρ * (n : ℝ) ^ 2) := by
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun n : ℤ => Real.exp (-2 * Real.pi * ρ * (n : ℝ) ^ 2))]
    refine tsum_congr fun k => ?_
    change Real.exp (-2 * Real.pi * ρ * ((k : ℝ) + 1 / 2 + ν.1 + α₁) ^ 2) =
      Real.exp (-2 * Real.pi * ρ * (((k + 1 : ℤ) : ℝ)) ^ 2)
    have heq : (k : ℝ) + 1 / 2 + ν.1 + α₁ = ((k + 1 : ℤ) : ℝ) := by push_cast; linarith
    rw [heq]
  have ht2 : (jacobiTheta₂ 0 (2 * Complex.I * (ρ : ℂ))).re =
      ∑' n : ℤ, Real.exp (-2 * Real.pi * ρ * (n : ℝ) ^ 2) := by
    unfold jacobiTheta₂
    have hs := (summable_jacobiTheta₂_term_iff 0 (2 * Complex.I * (ρ : ℂ))).mpr (by simp [hρ])
    have hre := (Complex.reCLM.hasSum hs.hasSum).tsum_eq.symm
    change Complex.reCLM (∑' n : ℤ, jacobiTheta₂_term n 0 (2 * Complex.I * (ρ : ℂ))) = _
    rw [hre]; refine tsum_congr fun n => ?_
    change (jacobiTheta₂_term n 0 (2 * Complex.I * (ρ : ℂ))).re = _
    dsimp [jacobiTheta₂_term]
    have harg : 2 * Real.pi * Complex.I * (n : ℂ) * 0 +
        Real.pi * Complex.I * (n : ℂ) ^ 2 * (2 * Complex.I * (ρ : ℂ)) =
        ((-2 * Real.pi * ρ * (n : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast; linear_combination 2 * (Real.pi : ℂ) * (ρ : ℂ) * (n : ℂ) ^ 2 * Complex.I_mul_I
    rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re]
  exact ⟨by rw [h1, hshift], by rw [ht2, inv_pow, div_eq_inv_mul]⟩

/-- **Exact Full-Holonomy Parseval–Gaussian Integral of `detFlat` over `[0, 1]²`:**
for every `L₁, L₂ > 0` and EVERY spin structure `ν = (ν₁, ν₂) ∈ ℝ²`,
`∫ α₁ in 0..1, ∫ α₂ in 0..1, detFlat L₁ L₂ ν (α₁, α₂) = 1 / (√(2 L₂ / L₁) |η(i L₂ / L₁)|²) > 0`,
strictly positive and strictly independent of the spin structure `ν`! -/
theorem integral_detFlat_unitSquare {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (ν : ℝ × ℝ) :
    let ρ : ℝ := L₂ / L₁
    ∫ α₁ in (0 : ℝ)..1, ∫ α₂ in (0 : ℝ)..1, detFlat L₁ L₂ ν (α₁, α₂) =
      1 / (Real.sqrt (2 * ρ) * (dedekindEtaRect ρ) ^ 2) := by
  intro ρ
  have hρ : 0 < ρ := div_pos hL₂ hL₁
  have h2ρ : 0 < 2 * Real.pi * ρ := by positivity
  simp_rw [integral_detFlat_alpha2 hL₁ hL₂ ν, intervalIntegral.integral_const_mul]
  have hswap : ∫ α₁ in (0 : ℝ)..1, (∑' k : ℤ, Real.exp (-2 * Real.pi * ρ * ((k : ℝ) + 1 / 2 + ν.1 + α₁) ^ 2)) =
      ∑' k : ℤ, ∫ α₁ in (0 : ℝ)..1, Real.exp (-2 * Real.pi * ρ * ((k : ℝ) + 1 / 2 + ν.1 + α₁) ^ 2) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hts := integral_tsum (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
      (f := fun (k : ℤ) (α₁ : ℝ) => Real.exp (-2 * Real.pi * ρ * ((k : ℝ) + 1 / 2 + ν.1 + α₁) ^ 2))
      (fun k => (by fun_prop : Continuous _).aestronglyMeasurable) ?_
    · rw [hts]; exact tsum_congr fun k => (intervalIntegral.integral_of_le zero_le_one).symm
    · have hbd : ∀ (k : ℤ) (α₁ : ℝ), α₁ ∈ Set.Ioc (0 : ℝ) 1 →
          Real.exp (-2 * Real.pi * ρ * ((k : ℝ) + 1 / 2 + ν.1 + α₁) ^ 2) ≤
            Real.exp (8 * Real.pi * ρ * ((1 / 2 + ν.1) ^ 2 + 1)) *
              Real.exp (-(Real.pi * ρ) * (k : ℝ) ^ 2) := fun k α₁ hα₁ => by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        set s : ℝ := 1 / 2 + ν.1 + α₁
        have hs : s ^ 2 ≤ 2 * ((1 / 2 + ν.1) ^ 2 + 1) := by
          have hα : α₁ ^ 2 ≤ 1 := by nlinarith [hα₁.1, hα₁.2]
          have hsq : 0 ≤ (1 / 2 + ν.1 - α₁) ^ 2 := sq_nonneg _
          dsimp [s]; nlinarith
        have hq : 0 ≤ ((k : ℝ) + 2 * s) ^ 2 := sq_nonneg _
        have hks : (k : ℝ) + 1 / 2 + ν.1 + α₁ = (k : ℝ) + s := by dsimp [s]; ring
        rw [hks]
        have hpiρ : 0 < Real.pi * ρ := mul_pos Real.pi_pos hρ
        have hineq : -(2 * ((k : ℝ) + s) ^ 2) ≤ 4 * s ^ 2 - (k : ℝ) ^ 2 := by nlinarith [hq]
        have hineq2 : 4 * s ^ 2 ≤ 8 * ((1 / 2 + ν.1) ^ 2 + 1) := by linarith
        nlinarith [hpiρ, hineq, hineq2]
      have hsum_k : Summable (fun k : ℤ => Real.exp (8 * Real.pi * ρ * ((1 / 2 + ν.1) ^ 2 + 1)) *
          Real.exp (-(Real.pi * ρ) * (k : ℝ) ^ 2)) := by
        simpa [add_zero, neg_mul] using (summable_exp_neg_pi_quad (mul_pos Real.pi_pos hρ) 0).mul_left _
      have hle : ∀ k : ℤ, ∫⁻ α₁ in Set.Ioc (0 : ℝ) 1,
          ‖Real.exp (-2 * Real.pi * ρ * ((k : ℝ) + 1 / 2 + ν.1 + α₁) ^ 2)‖ₑ ≤
          ENNReal.ofReal (Real.exp (8 * Real.pi * ρ * ((1 / 2 + ν.1) ^ 2 + 1)) *
            Real.exp (-(Real.pi * ρ) * (k : ℝ) ^ 2)) := fun k => by
        calc ∫⁻ α₁ in Set.Ioc (0 : ℝ) 1, ‖Real.exp (-2 * Real.pi * ρ * ((k : ℝ) + 1 / 2 + ν.1 + α₁) ^ 2)‖ₑ
            ≤ ∫⁻ _α₁ in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (8 * Real.pi * ρ * ((1 / 2 + ν.1) ^ 2 + 1)) *
                Real.exp (-(Real.pi * ρ) * (k : ℝ) ^ 2)) := by
              refine setLIntegral_mono_ae measurable_const.aemeasurable
                (ae_of_all _ fun α₁ hα₁ => ?_)
              rw [Real.enorm_eq_ofReal (Real.exp_pos _).le]
              exact ENNReal.ofReal_le_ofReal (hbd k α₁ hα₁)
          _ = _ := by simp [Real.volume_Ioc]
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum_k]
      exact ENNReal.ofReal_ne_top
  rw [hswap]
  set c : ℝ := 1 / 2 + ν.1
  have hshift_int : ∀ k : ℤ,
      ∫ α₁ in (0 : ℝ)..1, Real.exp (-2 * Real.pi * ρ * ((k : ℝ) + 1 / 2 + ν.1 + α₁) ^ 2) =
        ∫ u in Set.Ioc ((k : ℝ) + c) ((k : ℝ) + c + 1), Real.exp (-(2 * Real.pi * ρ) * u ^ 2) := fun k => by
    have h := intervalIntegral.integral_comp_add_left
      (fun u : ℝ => Real.exp (-(2 * Real.pi * ρ) * u ^ 2)) ((k : ℝ) + c) (a := 0) (b := 1)
    rw [intervalIntegral.integral_of_le (by linarith : (k : ℝ) + c + 0 ≤ (k : ℝ) + c + 1), add_zero] at h
    rw [← h]; refine intervalIntegral.integral_congr fun α₁ _ => ?_; dsimp [c]; congr 1; ring
  simp_rw [hshift_int]
  have hdisj : Pairwise (fun k₁ k₂ : ℤ => Disjoint (Set.Ioc ((k₁ : ℝ) + c) ((k₁ : ℝ) + c + 1))
      (Set.Ioc ((k₂ : ℝ) + c) ((k₂ : ℝ) + c + 1))) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro u hu₁ hu₂
    have h1 : (k₁ : ℝ) < (k₂ : ℝ) + 1 := by linarith [hu₁.1, hu₂.2]
    have h2 : (k₂ : ℝ) < (k₁ : ℝ) + 1 := by linarith [hu₂.1, hu₁.2]
    have h1z : k₁ < k₂ + 1 := by exact_mod_cast h1
    have h2z : k₂ < k₁ + 1 := by exact_mod_cast h2
    omega
  have hunion : (⋃ k : ℤ, Set.Ioc ((k : ℝ) + c) ((k : ℝ) + c + 1)) = Set.univ := by
    ext u; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_univ, iff_true]
    refine ⟨⌈u - c⌉ - 1, ?_, ?_⟩
    · have := Int.ceil_lt_add_one (u - c); push_cast; linarith
    · have := Int.le_ceil (u - c); push_cast; linarith
  have hgauss_int : Integrable (fun u : ℝ => Real.exp (-(2 * Real.pi * ρ) * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq h2ρ
  have htile := MeasureTheory.integral_iUnion (fun _ => measurableSet_Ioc) hdisj hgauss_int.integrableOn
  rw [hunion, Measure.restrict_univ, integral_gaussian (2 * Real.pi * ρ)] at htile
  rw [← htile]
  have hsqrt : Real.sqrt (Real.pi / (2 * Real.pi * ρ)) = 1 / Real.sqrt (2 * ρ) := by
    rw [show Real.pi / (2 * Real.pi * ρ) = (2 * ρ)⁻¹ by field_simp [Real.pi_ne_zero],
      Real.sqrt_inv, one_div]
  rw [hsqrt, inv_pow]; ring

end

end SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral
