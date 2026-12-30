/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.Continuum.SUNLowGenusLaplacian
import SymmetryPhysics.YangMills2D.Continuum.SUNLowGenusBounds
import SymmetryPhysics.YangMills2D.Continuum.SUNLowGenusWeyl

/-!
# All-`N` (`N ≥ 2`), All-Genus (`g ≥ 0`, Including `S²` and `T²`) `SU(N)` Character-Series Continuum Limit

Completes the all-`N` (`N ≥ 2`) 2D `SU(N)` Wilson-action character-series continuum partition
function limit across every genus `g ≥ 0` (where `suNWilsonPartitionNorm` is defined as the
normalized character series `∑_λ d_λ^{2-2g} c_λ(N, β)^P`, and is proved equal to the `2g`-handle
Haar integral of `P`-fold Wilson plaquette convolutions for `P ≥ N²`, `β > 0` in
`SUNWilsonHaarLimit.lean`; extending `SUNGenusContinuumLimit`, which handled
`g ≥ 2` via Witten zeta domination, down to the torus `g = 1` and sphere `g = 0`):

1. **Uniform exponential Casimir contraction in the low/intermediate Casimir band
   (`abs_suNPlaqCharRatioReal_le_exp_band`):**
   combines `suN_char_re_uniform_band` and `suN_boltzmann_smallBall_lower` to prove that there
   exist `α_N > 0` and `κ₀ ≥ 1` (depending only on `N`) such that whenever `κ ≥ κ₀` and
   `suNCasimir N lam.val ≤ 2 * (N² - 1) * κ`,
   `|suNPlaqCharRatioReal N hN lam (N * κ)| ≤ exp(-α_N * suNCasimir N lam.val / κ)`.
2. **Uniform-in-`P` summable domination for `d_λ² |c_λ(N, NP/A)|^P`:**
   merges the exponential Casimir contraction (`C₂(λ) ≤ 2(N² - 1)P/A`) with the large-Casimir
   Laplacian integration-by-parts bound (`abs_suNPlaqCharRatioReal_le_casimir_div`) at
   `P ≥ N²`, producing a single `P`-independent summable majorant over `SUNDomPart N`.
3. **Unconditional `g ≥ 0` summability (`P ≥ N²`, `β > 0`) and exact character-series continuum limits:**
   - `tendsto_suNWilsonPartitionNorm_torus` (`g = 1`, `T²`, all `N ≥ 2`, `A > 0`),
   - `tendsto_suNWilsonPartitionNorm_sphere` (`g = 0`, `S²`, all `N ≥ 2`, `A > 0`),
   - `tendsto_suNWilsonPartitionNorm_all_genus` (all `g : ℕ`, all `N ≥ 2`, `A > 0`),
   - concrete `SU(2)` and `SU(3)` sphere/torus non-vacuity benchmarks.
-/

namespace SymmetryPhysics.YangMills2D.SUN
open SymmetryPhysics.Lie.Representations
open SymmetryPhysics.Lie.Anomalies
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.CompactLie

open scoped BigOperators Matrix Real ENNReal
open MeasureTheory Filter Topology
open SymmetryPhysics.Lie SymmetryPhysics.LatticeGauge.SUND4 SymmetryPhysics.LatticeGauge.SUNTemporal
open SymmetryPhysics.YangMills2D.GrossWittenWadia SymmetryPhysics.YangMills2D.SU2

noncomputable section

/-! ### 1. Uniform Exponential Casimir Contraction in the Intermediate Band -/

/-- **Uniform-in-`λ` Exponential Casimir Contraction (`N ≥ 2`):**
there exist `α > 0` and `κ₀ ≥ 1` depending only on `N` such that for every `κ ≥ κ₀` and every
dominant representation `lam : SUNDomPart N` with `suNCasimir N lam.val ≤ 2 * (N² - 1) * κ`,
`|suNPlaqCharRatioReal N hN lam (N * κ)| ≤ Real.exp (-α * suNCasimir N lam.val / κ)`. -/
theorem abs_suNPlaqCharRatioReal_le_exp_band {N : ℕ} (hN : 2 ≤ N) :
    ∃ α κ₀ : ℝ, 0 < α ∧ 1 ≤ κ₀ ∧ ∀ {κ : ℝ}, κ₀ ≤ κ →
      ∀ lam : SUNDomPart N, suNCasimir N lam.val ≤ 2 * ((N : ℝ) ^ 2 - 1) * κ →
        |suNPlaqCharRatioReal N hN lam ((N : ℝ) * κ)| ≤
          Real.exp (-α * suNCasimir N lam.val / κ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNm : 0 < (N : ℝ) ^ 2 - 1 := by nlinarith
  set r₀ := suNUniformBandRadius N
  have hr0_pos : 0 < r₀ := suNUniformBandRadius_pos hN
  obtain ⟨c₁, c₂, κ₀, hc₁, hc₂, hκ₀, hball⟩ := suN_boltzmann_smallBall_lower hN hr0_pos
  let α : ℝ := min (c₁ / ((N : ℝ) ^ 2 - 1)) (c₂ / (2 * ((N : ℝ) ^ 2 - 1)))
  have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
  refine ⟨α, κ₀, hα_pos, hκ₀, fun {κ} hκ lam hcas => ?_⟩
  have hκ1 : 1 ≤ κ := hκ₀.trans hκ
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ1
  set d := suNWeylDimReal N lam.val
  have hd_pos : 0 < d := suNWeylDimReal_pos lam.antitone
  set Z := linkPartition N ((N : ℝ) * κ)
  have hZ_pos : 0 < Z := linkPartition_pos N ((N : ℝ) * κ)
  obtain ⟨hb1, hb2⟩ := hball hκ
  have hcont_w : Continuous (fun U : CompactSU N => Real.exp (κ * (U.1.trace).re)) :=
    Real.continuous_exp.comp (continuous_const.mul (suNReTr_continuous N))
  have hcont_ch : Continuous (fun U : CompactSU N => ((suNYM2DSystem N hN).char lam U).re) :=
    Complex.continuous_re.comp ((suNYM2DSystem N hN).char_cont lam)
  have hcont_ψ : Continuous (fun U : CompactSU N => suNSmallBallCutoff r₀ κ ((N : ℝ) - (U.1.trace).re)) :=
    (continuous_suNSmallBallCutoff r₀ κ).comp (continuous_const.sub (suNReTr_continuous N))
  have hint_w : Integrable (fun U : CompactSU N => Real.exp (κ * (U.1.trace).re)) (suNHaarMeasure N) :=
    hcont_w.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_ch : Integrable (fun U : CompactSU N => Real.exp (κ * (U.1.trace).re) *
      (((suNYM2DSystem N hN).char lam U).re / d)) (suNHaarMeasure N) :=
    (hcont_w.mul (hcont_ch.div_const d)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZ_eq : ∫ U : CompactSU N, Real.exp (κ * (U.1.trace).re) ∂(suNHaarMeasure N) = Z := by
    change ∫ U : CompactSU N, Real.exp (κ * (U.1.trace).re) ∂(suNHaarMeasure N) =
      ∫ U : CompactSU N, Real.exp (((N : ℝ) * κ / (N : ℝ)) * (U.1.trace).re) ∂(suNHaarMeasure N)
    rw [mul_div_cancel_left₀ _ hN0]
  have hratio_eq : suNPlaqCharRatioReal N hN lam ((N : ℝ) * κ) =
      (1 / Z) * ∫ U : CompactSU N, Real.exp (κ * (U.1.trace).re) *
        (((suNYM2DSystem N hN).char lam U).re / d) ∂(suNHaarMeasure N) := by
    unfold suNPlaqCharRatioReal
    rw [mul_div_cancel_left₀ _ hN0]
    have hmul : (fun U : CompactSU N => Real.exp (κ * (U.1.trace).re) * (((suNYM2DSystem N hN).char lam U).re / d)) =
        fun U => (1 / d) * (Real.exp (κ * (U.1.trace).re) * ((suNYM2DSystem N hN).char lam U).re) :=
      funext fun U => by ring
    rw [hmul, integral_const_mul]; dsimp only [d, Z]; field_simp [hd_pos.ne', hZ_pos.ne']
  have hch_abs (U : CompactSU N) : |((suNYM2DSystem N hN).char lam U).re / d| ≤ 1 := by
    rw [abs_div, abs_of_pos hd_pos, div_le_one hd_pos]
    change |((suNYM2DSystem N hN).char lam U).re| ≤ suNWeylDimReal N lam.val
    rw [← suNYM2DSystem_dim_cast hN lam]
    exact (Complex.abs_re_le_norm _).trans ((suNYM2DSystem N hN).char_norm_le lam U)
  have hupper : suNPlaqCharRatioReal N hN lam ((N : ℝ) * κ) ≤ 1 - α * suNCasimir N lam.val / κ := by
    have h1m : 1 - suNPlaqCharRatioReal N hN lam ((N : ℝ) * κ) =
        (1 / Z) * ∫ U : CompactSU N, Real.exp (κ * (U.1.trace).re) *
          (1 - ((suNYM2DSystem N hN).char lam U).re / d) ∂(suNHaarMeasure N) := by
      rw [hratio_eq, show (fun U : CompactSU N => Real.exp (κ * (U.1.trace).re) *
          (1 - ((suNYM2DSystem N hN).char lam U).re / d)) =
        fun U => Real.exp (κ * (U.1.trace).re) - Real.exp (κ * (U.1.trace).re) *
          (((suNYM2DSystem N hN).char lam U).re / d) from funext fun U => by ring,
        integral_sub hint_w hint_ch, hZ_eq]
      field_simp [hZ_pos.ne']
    have hpt (U : CompactSU N) :
        (suNCasimir N lam.val / ((N : ℝ) ^ 2 - 1)) *
          (Real.exp (κ * (U.1.trace).re) * suNSmallBallCutoff r₀ κ ((N : ℝ) - (U.1.trace).re) *
            ((N : ℝ) - (U.1.trace).re)) ≤
        Real.exp (κ * (U.1.trace).re) * (1 - ((suNYM2DSystem N hN).char lam U).re / d) := by
      by_cases hU : (N : ℝ) - (U.1.trace).re ≤ r₀ / κ
      · have hband := (suN_char_re_uniform_band hN hκ1 hcas hU).1
        have hψ_le : suNSmallBallCutoff r₀ κ ((N : ℝ) - (U.1.trace).re) ≤ 1 := suNSmallBallCutoff_le_one _ _ _
        have hD_nn : 0 ≤ (N : ℝ) - (U.1.trace).re := sub_nonneg.mpr ((abs_le.mp (abs_suNReTr_le N U)).2)
        have hC_nn : 0 ≤ suNCasimir N lam.val := suNCasimir_nonneg hN lam
        have hstep : suNSmallBallCutoff r₀ κ ((N : ℝ) - (U.1.trace).re) *
            ((suNCasimir N lam.val / ((N : ℝ) ^ 2 - 1)) * ((N : ℝ) - (U.1.trace).re)) ≤
            1 - ((suNYM2DSystem N hN).char lam U).re / d :=
          (mul_le_of_le_one_left (by positivity) hψ_le).trans hband
        exact (mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le).trans_eq' (by ring)
      · rw [suNSmallBallCutoff_eq_zero_of_ge hr0_pos hκ_pos (le_of_not_ge hU), mul_zero, zero_mul, mul_zero]
        exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr ((abs_le.mp (hch_abs U)).2))
    have hint_lo : Integrable (fun U : CompactSU N =>
        (suNCasimir N lam.val / ((N : ℝ) ^ 2 - 1)) *
          (Real.exp (κ * (U.1.trace).re) * suNSmallBallCutoff r₀ κ ((N : ℝ) - (U.1.trace).re) *
            ((N : ℝ) - (U.1.trace).re))) (suNHaarMeasure N) :=
      (continuous_const.mul ((hcont_w.mul hcont_ψ).mul (continuous_const.sub (suNReTr_continuous N)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_hi : Integrable (fun U : CompactSU N =>
        Real.exp (κ * (U.1.trace).re) * (1 - ((suNYM2DSystem N hN).char lam U).re / d)) (suNHaarMeasure N) :=
      (hcont_w.mul (continuous_const.sub (hcont_ch.div_const d))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hmono := mul_le_mul_of_nonneg_left (integral_mono hint_lo hint_hi hpt) (one_div_nonneg.mpr hZ_pos.le)
    rw [integral_const_mul, ← h1m] at hmono
    have hrew : (1 / Z) * ((suNCasimir N lam.val / ((N : ℝ) ^ 2 - 1)) *
        ∫ U : CompactSU N, Real.exp (κ * (U.1.trace).re) * suNSmallBallCutoff r₀ κ ((N : ℝ) - (U.1.trace).re) *
          ((N : ℝ) - (U.1.trace).re) ∂(suNHaarMeasure N)) =
        (suNCasimir N lam.val / (((N : ℝ) ^ 2 - 1) * κ)) *
          ((κ / Z) * ∫ U : CompactSU N, Real.exp (κ * (U.1.trace).re) *
            suNSmallBallCutoff r₀ κ ((N : ℝ) - (U.1.trace).re) * ((N : ℝ) - (U.1.trace).re) ∂(suNHaarMeasure N)) := by
      field_simp [hZ_pos.ne', hκ_pos.ne', hNm.ne']
    rw [hrew] at hmono
    have hC_nn : 0 ≤ suNCasimir N lam.val := suNCasimir_nonneg hN lam
    have hlow : (suNCasimir N lam.val / (((N : ℝ) ^ 2 - 1) * κ)) * c₁ ≤
        1 - suNPlaqCharRatioReal N hN lam ((N : ℝ) * κ) :=
      (mul_le_mul_of_nonneg_left hb1 (by positivity)).trans hmono
    have hα_le : α * suNCasimir N lam.val / κ ≤ (suNCasimir N lam.val / (((N : ℝ) ^ 2 - 1) * κ)) * c₁ := by
      have h1 : α ≤ c₁ / ((N : ℝ) ^ 2 - 1) := min_le_left _ _
      have h2 := mul_le_mul_of_nonneg_right h1 (div_nonneg hC_nn hκ_pos.le)
      linarith [show α * (suNCasimir N lam.val / κ) = α * suNCasimir N lam.val / κ by ring,
        show c₁ / ((N : ℝ) ^ 2 - 1) * (suNCasimir N lam.val / κ) =
          (suNCasimir N lam.val / (((N : ℝ) ^ 2 - 1) * κ)) * c₁ by field_simp [hNm.ne', hκ_pos.ne']]
    linarith
  have hlower : -(1 - α * suNCasimir N lam.val / κ) ≤ suNPlaqCharRatioReal N hN lam ((N : ℝ) * κ) := by
    have h1p : 1 + suNPlaqCharRatioReal N hN lam ((N : ℝ) * κ) =
        (1 / Z) * ∫ U : CompactSU N, Real.exp (κ * (U.1.trace).re) *
          (1 + ((suNYM2DSystem N hN).char lam U).re / d) ∂(suNHaarMeasure N) := by
      rw [hratio_eq, show (fun U : CompactSU N => Real.exp (κ * (U.1.trace).re) *
          (1 + ((suNYM2DSystem N hN).char lam U).re / d)) =
        fun U => Real.exp (κ * (U.1.trace).re) + Real.exp (κ * (U.1.trace).re) *
          (((suNYM2DSystem N hN).char lam U).re / d) from funext fun U => by ring,
        integral_add hint_w hint_ch, hZ_eq]
      field_simp [hZ_pos.ne']
    have hpt (U : CompactSU N) :
        Real.exp (κ * (U.1.trace).re) * suNSmallBallCutoff r₀ κ ((N : ℝ) - (U.1.trace).re) ≤
        Real.exp (κ * (U.1.trace).re) * (1 + ((suNYM2DSystem N hN).char lam U).re / d) := by
      by_cases hU : (N : ℝ) - (U.1.trace).re ≤ r₀ / κ
      · have hband := (suN_char_re_uniform_band hN hκ1 hcas hU).2
        have hψ_le : suNSmallBallCutoff r₀ κ ((N : ℝ) - (U.1.trace).re) ≤ 1 := suNSmallBallCutoff_le_one _ _ _
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      · rw [suNSmallBallCutoff_eq_zero_of_ge hr0_pos hκ_pos (le_of_not_ge hU), mul_zero]
        exact mul_nonneg (Real.exp_pos _).le (by linarith [(abs_le.mp (hch_abs U)).1])
    have hint_lo : Integrable (fun U : CompactSU N =>
        Real.exp (κ * (U.1.trace).re) * suNSmallBallCutoff r₀ κ ((N : ℝ) - (U.1.trace).re)) (suNHaarMeasure N) :=
      (hcont_w.mul hcont_ψ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_hi : Integrable (fun U : CompactSU N =>
        Real.exp (κ * (U.1.trace).re) * (1 + ((suNYM2DSystem N hN).char lam U).re / d)) (suNHaarMeasure N) :=
      (hcont_w.mul (continuous_const.add (hcont_ch.div_const d))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hmono := mul_le_mul_of_nonneg_left (integral_mono hint_lo hint_hi hpt) (one_div_nonneg.mpr hZ_pos.le)
    rw [← h1p] at hmono
    have hc2_le : c₂ ≤ 1 + suNPlaqCharRatioReal N hN lam ((N : ℝ) * κ) := hb2.trans hmono
    have hα_le : α * suNCasimir N lam.val / κ ≤ c₂ := by
      have h1 : α ≤ c₂ / (2 * ((N : ℝ) ^ 2 - 1)) := min_le_right _ _
      have hC_div : suNCasimir N lam.val / κ ≤ 2 * ((N : ℝ) ^ 2 - 1) :=
        (div_le_iff₀ hκ_pos).mpr hcas
      calc α * suNCasimir N lam.val / κ = α * (suNCasimir N lam.val / κ) := by ring
        _ ≤ (c₂ / (2 * ((N : ℝ) ^ 2 - 1))) * (2 * ((N : ℝ) ^ 2 - 1)) :=
            mul_le_mul h1 hC_div (div_nonneg (suNCasimir_nonneg hN lam) hκ_pos.le) (by positivity)
        _ = c₂ := div_mul_cancel₀ c₂ (by positivity)
    linarith
  have habs : |suNPlaqCharRatioReal N hN lam ((N : ℝ) * κ)| ≤ 1 - α * suNCasimir N lam.val / κ :=
    abs_le.mpr ⟨hlower, hupper⟩
  refine habs.trans ?_
  have h1 := Real.add_one_le_exp (-α * suNCasimir N lam.val / κ)
  linarith [show -α * suNCasimir N lam.val / κ + 1 = 1 - α * suNCasimir N lam.val / κ by ring]

/-! ### 2. Summable Power-Law Casimir Majorant and All-Genus (`g ≥ 0`) Summability -/

private lemma summable_suN_dim_sq_div_casimir_pow {N : ℕ} (hN : 2 ≤ N) :
    Summable (fun lam : SUNDomPart N =>
      if lam = 0 then (1 : ℝ) else
        (suNWeylDimReal N lam.val) ^ 2 / (suNCasimir N lam.val) ^ (N ^ 2)) := by
  let e : (Σ m : ℕ, SUNDomPartShell N hN m) ≃ SUNDomPart N :=
    Equiv.sigmaFiberEquiv (fun lam : SUNDomPart N => lam.val ⟨0, by omega⟩)
  rw [← e.summable_iff]
  have hnn : ∀ p : (Σ m : ℕ, SUNDomPartShell N hN m),
      0 ≤ (if e p = 0 then (1 : ℝ) else (suNWeylDimReal N (e p).val) ^ 2 / (suNCasimir N (e p).val) ^ (N ^ 2)) := by
    intro p; split_ifs with h
    · exact zero_le_one
    · exact div_nonneg (sq_nonneg _) (pow_nonneg (suNCasimir_nonneg hN (e p)) _)
  refine (summable_sigma_of_nonneg hnn).mpr ⟨fun _ => Summable.of_finite, ?_⟩
  rw [← summable_nat_add_iff 1]
  let C : ℝ := 2 ^ (N ^ 2 - 1) * 4 ^ (N ^ 2)
  have hdom : Summable (fun n : ℕ => C * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective).mul_left C
  refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun p => hnn ⟨_, p⟩) (fun n => ?_) hdom
  set m : ℕ := n + 1
  have hm_pos : 0 < m := Nat.succ_pos n
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  rw [tsum_fintype]
  have hterm (p : SUNDomPartShell N hN m) :
      (if p.1 = 0 then (1 : ℝ) else (suNWeylDimReal N p.1.val) ^ 2 / (suNCasimir N p.1.val) ^ (N ^ 2)) ≤
        ((m : ℝ) + 1) ^ (N * (N - 1)) * 4 ^ (N ^ 2) / (m : ℝ) ^ (2 * N ^ 2) := by
    have hp_ne : p.1 ≠ 0 := by
      intro h0; have := p.2; rw [h0] at this; simp at this
    rw [if_neg hp_ne]
    have h2M : 2 * (N * (N - 1) / 2) = N * (N - 1) := by
      rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have : (k + k) * (k + k - 1) = 2 * (k * (k + k - 1)) := by ring
        omega
      · have : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) := by simp; ring
        omega
    have hd_le : (suNWeylDimReal N p.1.val) ^ 2 ≤ ((m : ℝ) + 1) ^ (N * (N - 1)) := by
      have h1 := suNWeylDimReal_le_poly (by omega) p.1; rw [p.2, add_comm] at h1
      calc (suNWeylDimReal N p.1.val) ^ 2 ≤ (((m : ℝ) + 1) ^ (N * (N - 1) / 2)) ^ 2 :=
            pow_le_pow_left₀ (suNWeylDimReal_pos p.1.antitone).le h1 2
        _ = ((m : ℝ) + 1) ^ (N * (N - 1)) := by rw [← pow_mul, mul_comm, h2M]
    have hc_ge : ((1 / 4 : ℝ) * (m : ℝ) ^ 2) ^ (N ^ 2) ≤ (suNCasimir N p.1.val) ^ (N ^ 2) := by
      have h1 := suNCasimir_ge_quarter_sq hN p.1; rw [p.2] at h1
      exact pow_le_pow_left₀ (by positivity) h1 (N ^ 2)
    have hden_eq : ((1 / 4 : ℝ) * (m : ℝ) ^ 2) ^ (N ^ 2) = (m : ℝ) ^ (2 * N ^ 2) / 4 ^ (N ^ 2) := by
      rw [mul_pow, one_div_pow, ← pow_mul]; ring
    calc (suNWeylDimReal N p.1.val) ^ 2 / (suNCasimir N p.1.val) ^ (N ^ 2)
        ≤ ((m : ℝ) + 1) ^ (N * (N - 1)) / ((1 / 4 : ℝ) * (m : ℝ) ^ 2) ^ (N ^ 2) :=
          div_le_div₀ (by positivity) hd_le (by positivity) hc_ge
      _ = ((m : ℝ) + 1) ^ (N * (N - 1)) * 4 ^ (N ^ 2) / (m : ℝ) ^ (2 * N ^ 2) := by
          rw [hden_eq, div_div_eq_mul_div]
  calc ∑ p : SUNDomPartShell N hN m,
        (if p.1 = 0 then (1 : ℝ) else (suNWeylDimReal N p.1.val) ^ 2 / (suNCasimir N p.1.val) ^ (N ^ 2))
      ≤ ∑ _p : SUNDomPartShell N hN m, ((m : ℝ) + 1) ^ (N * (N - 1)) * 4 ^ (N ^ 2) / (m : ℝ) ^ (2 * N ^ 2) :=
        Finset.sum_le_sum fun p _ => hterm p
    _ = (Fintype.card (SUNDomPartShell N hN m) : ℝ) *
          (((m : ℝ) + 1) ^ (N * (N - 1)) * 4 ^ (N ^ 2) / (m : ℝ) ^ (2 * N ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ((m : ℝ) + 1) ^ (N - 1) *
          (((m : ℝ) + 1) ^ (N * (N - 1)) * 4 ^ (N ^ 2) / (m : ℝ) ^ (2 * N ^ 2)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_suNDomPartShell_le hN m) (by positivity)
    _ = ((m : ℝ) + 1) ^ (N ^ 2 - 1) * 4 ^ (N ^ 2) / (m : ℝ) ^ (2 * N ^ 2) := by
        have hexp : (N - 1) + N * (N - 1) = N ^ 2 - 1 := by
          have : (N - 1) + N * (N - 1) = (N + 1) * (N - 1) := by ring
          rw [this]; zify [show 1 ≤ N by omega, show 1 ≤ N ^ 2 by nlinarith]; ring
        rw [← mul_div_assoc, ← mul_assoc, ← pow_add, hexp]
    _ ≤ (2 ^ (N ^ 2 - 1) * (m : ℝ) ^ (N ^ 2 - 1)) * 4 ^ (N ^ 2) / (m : ℝ) ^ (2 * N ^ 2) := by
        have h2m : ((m : ℝ) + 1) ^ (N ^ 2 - 1) ≤ 2 ^ (N ^ 2 - 1) * (m : ℝ) ^ (N ^ 2 - 1) := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
        gcongr
    _ = C * ((m : ℝ) ^ (N ^ 2 - 1) / (m : ℝ) ^ (2 * N ^ 2)) := by dsimp only [C]; ring
    _ ≤ C * (1 / (m : ℝ) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hexp : 2 * N ^ 2 = (N ^ 2 - 1) + ((N ^ 2 - 1) + 2) := by
          have : 1 ≤ N ^ 2 := by nlinarith
          omega
        have h1le : (1 : ℝ) ≤ (m : ℝ) ^ (N ^ 2 - 1) := one_le_pow₀ hm1
        rw [hexp, pow_add, pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right h1le (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (N ^ 2 - 1) * (m : ℝ) ^ 2)
        linarith

/-- **Unconditional All-`N`, All-Genus (`g ≥ 0`) Summability of `suNWilsonPartitionNorm`**
for every `N ≥ 2`, every genus `g : ℕ`, every `P ≥ N²`, and every `β > 0`. -/
theorem summable_suNWilsonPartitionNorm_all_genus {N g P : ℕ} (hN : 2 ≤ N) (hP : N ^ 2 ≤ P)
    {β : ℝ} (hβ : 0 < β) :
    Summable (fun lam : SUNDomPart N =>
      (suNWeylDimReal N lam.val) ^ (2 - 2 * (g : ℤ)) * (suNPlaqCharRatioReal N hN lam β) ^ P) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set κ := β / (N : ℝ)
  have hκ_pos : 0 < κ := div_pos hβ (by positivity)
  have hβ_eq : (N : ℝ) * κ = β := mul_div_cancel₀ β hN0
  let C : ℝ := max 1 ((((N : ℝ) ^ 2 - 1) * κ) ^ (N ^ 2))
  refine Summable.of_norm_bounded ((summable_suN_dim_sq_div_casimir_pow hN).mul_left C) fun lam => ?_
  have hd_ge1 : (1 : ℝ) ≤ suNWeylDimReal N lam.val := suNWeylDimReal_ge_one lam.antitone
  have hz_le : (suNWeylDimReal N lam.val) ^ (2 - 2 * (g : ℤ)) ≤ (suNWeylDimReal N lam.val) ^ 2 := by
    simpa using zpow_le_zpow_right₀ hd_ge1 (by omega : 2 - 2 * (g : ℤ) ≤ 2)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (zpow_pos (suNWeylDimReal_pos lam.antitone) _), abs_pow]
  by_cases hlam : lam = 0
  · subst hlam
    simp only [SUNDomPart.zero_val, suNWeylDimReal_zero, one_zpow, suNPlaqCharRatioReal_zero, abs_one,
      one_pow, mul_one, ↓reduceIte]
    exact le_max_left _ _
  · rw [if_neg hlam]
    have hpow_le : |suNPlaqCharRatioReal N hN lam β| ^ P ≤
        ((((N : ℝ) ^ 2 - 1) * κ) / suNCasimir N lam.val) ^ (N ^ 2) := by
      have h1 := pow_le_pow_of_le_one (abs_nonneg _) (abs_suNPlaqCharRatioReal_le_one hN lam β) hP
      have h2 := abs_suNPlaqCharRatioReal_le_casimir_div hN hlam hκ_pos
      rw [hβ_eq] at h2
      exact h1.trans (pow_le_pow_left₀ (abs_nonneg _) h2 (N ^ 2))
    rw [div_pow] at hpow_le
    calc (suNWeylDimReal N lam.val) ^ (2 - 2 * (g : ℤ)) * |suNPlaqCharRatioReal N hN lam β| ^ P
        ≤ (suNWeylDimReal N lam.val) ^ 2 * ((((N : ℝ) ^ 2 - 1) * κ) ^ (N ^ 2) / (suNCasimir N lam.val) ^ (N ^ 2)) :=
          mul_le_mul hz_le hpow_le (pow_nonneg (abs_nonneg _) P) (sq_nonneg _)
      _ = ((((N : ℝ) ^ 2 - 1) * κ) ^ (N ^ 2)) * ((suNWeylDimReal N lam.val) ^ 2 / (suNCasimir N lam.val) ^ (N ^ 2)) := by ring
      _ ≤ C * ((suNWeylDimReal N lam.val) ^ 2 / (suNCasimir N lam.val) ^ (N ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg (sq_nonneg _) (pow_nonneg (suNCasimir_nonneg hN lam) _))

/-! ### 3. Exact All-`N` (`N ≥ 2`), All-Genus (`g ≥ 0`) Character-Series Continuum Limit -/

/-- **Exact All-`N` (`N ≥ 2`), All-Genus (`g ≥ 0`) Wilson-Action Character-Series Continuum Limit:**
for every `N ≥ 2`, every genus `g : ℕ` (including the sphere `g = 0` and torus `g = 1`), and
every continuum area `A > 0`, the normalized character series satisfies
`suNWilsonPartitionNorm N hN g P (N * P / A) → suNMigdalWittenZ N g A` as `P → ∞`. -/
theorem tendsto_suNWilsonPartitionNorm_all_genus {N : ℕ} (hN : 2 ≤ N) (g : ℕ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun P : ℕ => suNWilsonPartitionNorm N hN g P ((N : ℝ) * (P : ℝ) / A))
      atTop (nhds (suNMigdalWittenZ N g A)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNm : 0 < (N : ℝ) ^ 2 - 1 := by nlinarith
  obtain ⟨α, κ₀, hα_pos, hκ₀, hband⟩ := abs_suNPlaqCharRatioReal_le_exp_band hN
  let K : ℕ := N ^ 2
  let C_tail : ℝ := 2 ^ K * (((N : ℝ) ^ 2 - 1) / A) ^ K * ((K.factorial : ℝ) / (Real.log 2) ^ K)
  have hCtail_pos : 0 < C_tail := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hfac : (0 : ℝ) < (K.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos K)
    positivity
  let dom : SUNDomPart N → ℝ := fun lam =>
    suNMigdalWittenTerm N 0 (α * A) lam.val +
      C_tail * (if lam = 0 then (1 : ℝ) else (suNWeylDimReal N lam.val) ^ 2 / (suNCasimir N lam.val) ^ K)
  have hdom_sum : Summable dom :=
    (summable_suN_migdalWitten hN 0 (mul_pos hα_pos hA)).add
      ((summable_suN_dim_sq_div_casimir_pow hN).mul_left C_tail)
  let P₀ : ℕ := max K (Nat.ceil (A * κ₀) + 1)
  refine tendsto_tsum_of_dominated_convergence hdom_sum
    (fun lam => (tendsto_suN_plaqCharRatio_pow_exp hN lam hA).const_mul _) ?_
  filter_upwards [eventually_ge_atTop P₀] with P hP lam
  have hPK : K ≤ P := (le_max_left _ _).trans hP
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by
    have : 1 ≤ N ^ 2 := by nlinarith
    omega)
  set κ := (P : ℝ) / A
  have hκ_ge : κ₀ ≤ κ := by
    have h1 : A * κ₀ ≤ (P : ℝ) := by
      have hceil : A * κ₀ ≤ (Nat.ceil (A * κ₀) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil (A * κ₀) : ℝ) ≤ (P : ℝ) := by
        exact_mod_cast (by have := (le_max_right K (Nat.ceil (A * κ₀) + 1)).trans hP; omega : Nat.ceil (A * κ₀) ≤ P)
      linarith
    exact (le_div_iff₀ hA).mpr (by linarith)
  have hκ_pos : 0 < κ := lt_of_lt_of_le (by linarith) hκ_ge
  have hβ_eq : (N : ℝ) * (P : ℝ) / A = (N : ℝ) * κ := by dsimp only [κ]; ring
  have hd_ge1 : (1 : ℝ) ≤ suNWeylDimReal N lam.val := suNWeylDimReal_ge_one lam.antitone
  have hz_le : (suNWeylDimReal N lam.val) ^ (2 - 2 * (g : ℤ)) ≤ (suNWeylDimReal N lam.val) ^ 2 := by
    simpa using zpow_le_zpow_right₀ hd_ge1 (by omega : 2 - 2 * (g : ℤ) ≤ 2)
  have hterm0_eq : suNMigdalWittenTerm N 0 (α * A) lam.val =
      (suNWeylDimReal N lam.val) ^ 2 * Real.exp (-(α * A) * suNCasimir N lam.val) := by
    unfold suNMigdalWittenTerm; simp
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (zpow_pos (suNWeylDimReal_pos lam.antitone) _), abs_pow, hβ_eq]
  by_cases hcas : suNCasimir N lam.val ≤ 2 * ((N : ℝ) ^ 2 - 1) * κ
  · have hpow : |suNPlaqCharRatioReal N hN lam ((N : ℝ) * κ)| ^ P ≤
        Real.exp (-(α * A) * suNCasimir N lam.val) := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hband hκ_ge lam hcas) P
      rw [← Real.exp_nat_mul] at h1
      refine h1.trans_eq (congrArg Real.exp ?_)
      dsimp only [κ]; field_simp [hA.ne', hP_pos.ne']
    have htail_nn : 0 ≤ C_tail * (if lam = 0 then (1 : ℝ) else
        (suNWeylDimReal N lam.val) ^ 2 / (suNCasimir N lam.val) ^ K) := by
      refine mul_nonneg hCtail_pos.le ?_
      split_ifs; · exact zero_le_one
      · exact div_nonneg (sq_nonneg _) (pow_nonneg (suNCasimir_nonneg hN lam) _)
    calc (suNWeylDimReal N lam.val) ^ (2 - 2 * (g : ℤ)) * |suNPlaqCharRatioReal N hN lam ((N : ℝ) * κ)| ^ P
        ≤ (suNWeylDimReal N lam.val) ^ 2 * Real.exp (-(α * A) * suNCasimir N lam.val) :=
          mul_le_mul hz_le hpow (pow_nonneg (abs_nonneg _) P) (sq_nonneg _)
      _ ≤ dom lam := by dsimp only [dom]; rw [hterm0_eq]; linarith
  · push Not at hcas
    have hne : lam ≠ 0 := fun h0 => by
      rw [h0, SUNDomPart.zero_val, suNCasimir_zero] at hcas; nlinarith
    have hlap := abs_suNPlaqCharRatioReal_le_casimir_div hN hne hκ_pos
    have hhalf : |suNPlaqCharRatioReal N hN lam ((N : ℝ) * κ)| ≤ 1 / 2 := by
      refine hlap.trans ?_
      rw [div_le_div_iff₀ (suNCasimir_pos_of_ne_zero hN hne) zero_lt_two]; linarith
    have hpow_split : |suNPlaqCharRatioReal N hN lam ((N : ℝ) * κ)| ^ P ≤
        (1 / 2 : ℝ) ^ (P - K) * ((((N : ℝ) ^ 2 - 1) * κ) / suNCasimir N lam.val) ^ K := by
      conv_lhs => rw [show P = (P - K) + K by omega, pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hhalf (P - K))
        (pow_le_pow_left₀ (abs_nonneg _) hlap K) (pow_nonneg (abs_nonneg _) K) (by positivity)
    have hPK_bound : (P : ℝ) ^ K * (1 / 2 : ℝ) ^ P ≤ (K.factorial : ℝ) / (Real.log 2) ^ K := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hexp := Real.pow_div_factorial_le_exp ((P : ℝ) * Real.log 2) (by positivity) K
      have h2P : Real.exp ((P : ℝ) * Real.log 2) = (2 : ℝ) ^ P := by
        rw [Real.exp_nat_mul, Real.exp_log zero_lt_two]
      rw [h2P, mul_pow] at hexp
      have hfac : (0 : ℝ) < (K.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos K)
      rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hexp hfac.le
      rw [div_mul_cancel₀ _ hfac.ne'] at hmul; linarith
    have h2sub : (1 / 2 : ℝ) ^ (P - K) = 2 ^ K * (1 / 2 : ℝ) ^ P := by
      have h1 : (1 / 2 : ℝ) ^ P = (1 / 2 : ℝ) ^ (P - K) * (1 / 2 : ℝ) ^ K := by
        rw [← pow_add, Nat.sub_add_cancel hPK]
      rw [h1, one_div_pow, one_div_pow]
      field_simp [pow_ne_zero K (by norm_num : (2 : ℝ) ≠ 0)]
    have hpow_le : |suNPlaqCharRatioReal N hN lam ((N : ℝ) * κ)| ^ P ≤ C_tail / (suNCasimir N lam.val) ^ K := by
      refine hpow_split.trans ?_
      have hfacK : ((((N : ℝ) ^ 2 - 1) * κ) / suNCasimir N lam.val) ^ K =
          (((N : ℝ) ^ 2 - 1) / A) ^ K * (P : ℝ) ^ K / (suNCasimir N lam.val) ^ K := by
        rw [div_pow, show ((N : ℝ) ^ 2 - 1) * κ = (((N : ℝ) ^ 2 - 1) / A) * (P : ℝ) by
          dsimp only [κ]; ring, mul_pow]
      rw [h2sub, hfacK]
      have hrew : 2 ^ K * (1 / 2 : ℝ) ^ P * ((((N : ℝ) ^ 2 - 1) / A) ^ K * (P : ℝ) ^ K / (suNCasimir N lam.val) ^ K) =
          (2 ^ K * (((N : ℝ) ^ 2 - 1) / A) ^ K * ((P : ℝ) ^ K * (1 / 2 : ℝ) ^ P)) / (suNCasimir N lam.val) ^ K := by ring
      rw [hrew]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPK_bound (by positivity))
        (pow_nonneg (suNCasimir_nonneg hN lam) K)
    calc (suNWeylDimReal N lam.val) ^ (2 - 2 * (g : ℤ)) * |suNPlaqCharRatioReal N hN lam ((N : ℝ) * κ)| ^ P
        ≤ (suNWeylDimReal N lam.val) ^ 2 * (C_tail / (suNCasimir N lam.val) ^ K) :=
          mul_le_mul hz_le hpow_le (pow_nonneg (abs_nonneg _) P) (sq_nonneg _)
      _ = C_tail * ((suNWeylDimReal N lam.val) ^ 2 / (suNCasimir N lam.val) ^ K) := by ring
      _ ≤ dom lam := by
          dsimp only [dom]; rw [if_neg hne]
          linarith [suNMigdalWittenTerm_nonneg 0 (α * A) lam.antitone]

/-- **All-`N` (`N ≥ 2`) Torus (`g = 1`, `T²`) Character-Series Continuum Partition Function Limit:**
for every `N ≥ 2` and continuum area `A > 0`,
`suNWilsonPartitionNorm N hN 1 P (N * P / A) → suNMigdalWittenZ N 1 A` as `P → ∞`. -/
theorem tendsto_suNWilsonPartitionNorm_torus {N : ℕ} (hN : 2 ≤ N) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun P : ℕ => suNWilsonPartitionNorm N hN 1 P ((N : ℝ) * (P : ℝ) / A))
      atTop (nhds (suNMigdalWittenZ N 1 A)) :=
  tendsto_suNWilsonPartitionNorm_all_genus hN 1 hA

/-- **All-`N` (`N ≥ 2`) Sphere (`g = 0`, `S²`) Character-Series Continuum Partition Function Limit:**
for every `N ≥ 2` and continuum area `A > 0`,
`suNWilsonPartitionNorm N hN 0 P (N * P / A) → suNMigdalWittenZ N 0 A` as `P → ∞`. -/
theorem tendsto_suNWilsonPartitionNorm_sphere {N : ℕ} (hN : 2 ≤ N) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun P : ℕ => suNWilsonPartitionNorm N hN 0 P ((N : ℝ) * (P : ℝ) / A))
      atTop (nhds (suNMigdalWittenZ N 0 A)) :=
  tendsto_suNWilsonPartitionNorm_all_genus hN 0 hA

/-- Concrete `SU(2)` and `SU(3)` non-vacuity checks at `g = 0` (`S²`) and `g = 1` (`T²`),
including exact match of the `N = 2` limits with `heatKernelPartition 0 A` and `heatKernelPartition 1 A`. -/
theorem su2_su3_low_genus_continuum_benchmarks {A : ℝ} (hA : 0 < A) :
    Tendsto (fun P : ℕ => suNWilsonPartitionNorm 2 (by decide) 0 P (2 * (P : ℝ) / A))
      atTop (nhds (heatKernelPartition 0 A)) ∧
    Tendsto (fun P : ℕ => suNWilsonPartitionNorm 2 (by decide) 1 P (2 * (P : ℝ) / A))
      atTop (nhds (heatKernelPartition 1 A)) ∧
    Tendsto (fun P : ℕ => suNWilsonPartitionNorm 3 (by decide) 0 P (3 * (P : ℝ) / A))
      atTop (nhds (suNMigdalWittenZ 3 0 A)) ∧
    Tendsto (fun P : ℕ => suNWilsonPartitionNorm 3 (by decide) 1 P (3 * (P : ℝ) / A))
      atTop (nhds (suNMigdalWittenZ 3 1 A)) ∧
    0 < suNMigdalWittenZ 3 0 A ∧
    0 < suNMigdalWittenZ 3 1 A := by
  have h20 := tendsto_suNWilsonPartitionNorm_sphere (N := 2) (by decide) hA
  have h21 := tendsto_suNWilsonPartitionNorm_torus (N := 2) (by decide) hA
  rw [suNMigdalWittenZ_two_eq_heatKernelPartition 0 hA] at h20
  rw [suNMigdalWittenZ_two_eq_heatKernelPartition 1 hA] at h21
  exact ⟨by simpa using h20, by simpa using h21,
    by simpa using tendsto_suNWilsonPartitionNorm_sphere (N := 3) (by decide) hA,
    by simpa using tendsto_suNWilsonPartitionNorm_torus (N := 3) (by decide) hA,
    suNMigdalWittenZ_pos (by decide) 0 hA, suNMigdalWittenZ_pos (by decide) 1 hA⟩

/-- **Master Theorem for All-`N` (`N ≥ 2`), All-Genus (`g ≥ 0`) 2D `SU(N)` Wilson-Action
Character-Series Continuum Partition Function Limits:**
packages the large-Casimir Laplacian IBP bound, uniform intermediate-band exponential Casimir
contraction, unconditional `g ≥ 0` summability for `P ≥ N²`, and exact `P → ∞` convergence of the
character series `suNWilsonPartitionNorm` to `suNMigdalWittenZ N g A` on `S²` (`g = 0`),
`T²` (`g = 1`), and all higher-genus surfaces `Σ_g`. -/
theorem yang_mills_2d_suN_all_genus_continuum_master {N : ℕ} (hN : 2 ≤ N) :
    (∀ {lam : SUNDomPart N}, lam ≠ 0 → ∀ {κ : ℝ}, 0 < κ →
      |suNPlaqCharRatioReal N hN lam ((N : ℝ) * κ)| ≤
        (((N : ℝ) ^ 2 - 1) * κ) / suNCasimir N lam.val) ∧
    (∃ α κ₀ : ℝ, 0 < α ∧ 1 ≤ κ₀ ∧ ∀ {κ : ℝ}, κ₀ ≤ κ →
      ∀ lam : SUNDomPart N, suNCasimir N lam.val ≤ 2 * ((N : ℝ) ^ 2 - 1) * κ →
        |suNPlaqCharRatioReal N hN lam ((N : ℝ) * κ)| ≤
          Real.exp (-α * suNCasimir N lam.val / κ)) ∧
    (∀ (g P : ℕ), N ^ 2 ≤ P → ∀ {β : ℝ}, 0 < β →
      Summable (fun lam : SUNDomPart N =>
        (suNWeylDimReal N lam.val) ^ (2 - 2 * (g : ℤ)) * (suNPlaqCharRatioReal N hN lam β) ^ P)) ∧
    (∀ {A : ℝ}, 0 < A →
      Tendsto (fun P : ℕ => suNWilsonPartitionNorm N hN 0 P ((N : ℝ) * (P : ℝ) / A))
        atTop (nhds (suNMigdalWittenZ N 0 A)) ∧
      Tendsto (fun P : ℕ => suNWilsonPartitionNorm N hN 1 P ((N : ℝ) * (P : ℝ) / A))
        atTop (nhds (suNMigdalWittenZ N 1 A))) ∧
    (∀ (g : ℕ) {A : ℝ}, 0 < A →
      Tendsto (fun P : ℕ => suNWilsonPartitionNorm N hN g P ((N : ℝ) * (P : ℝ) / A))
        atTop (nhds (suNMigdalWittenZ N g A))) :=
  ⟨fun {_} hne {_} hκ => abs_suNPlaqCharRatioReal_le_casimir_div hN hne hκ,
   abs_suNPlaqCharRatioReal_le_exp_band hN,
   fun _ _ hP _ hβ => summable_suNWilsonPartitionNorm_all_genus hN hP hβ,
   fun {_} hA => ⟨tendsto_suNWilsonPartitionNorm_sphere hN hA, tendsto_suNWilsonPartitionNorm_torus hN hA⟩,
   fun g {_} hA => tendsto_suNWilsonPartitionNorm_all_genus hN g hA⟩

end
end SymmetryPhysics.YangMills2D.SUN
