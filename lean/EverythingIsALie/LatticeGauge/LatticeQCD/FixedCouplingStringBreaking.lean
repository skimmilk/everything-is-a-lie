/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.LatticeQCD.StaticLightWalks
import EverythingIsALie.LatticeGauge.SUN.D4CoupledAreaLaw

/-!
# Fixed-Coupling Dynamical-Quark String Breaking in 4D `SU(N)` Wilson Lattice QCD

Proves fixed-coupling dynamical-quark string breaking in 4D `SU(N)` Wilson-fermion Lattice QCD
(`N ≥ 2`, `N_f = 2 * NfPairs ≥ 2`, including physical `SU(3), N_f = 2`) uniformly for ALL spatial
separations `R` and ALL odd Euclidean times `T = 2 * n + 1` (`n : ℕ`) at a SINGLE FIXED `(β, κ)`
lying in both `InCoupledQCDWindow N (2 * NfPairs) β κ` and `InStrongCouplingWindow β`:

1. **OS Log-Convexity Lower Bound (`os_log_convex_lower`):**
   Any sequence `f : ℕ → ℝ` with `0 < f 0`, `0 < f 1`, and `f n ^ 2 ≤ f (n - 1) * f (n + 1)`
   for `n ≥ 1` obeys `f 0 * (f 1 / f 0) ^ n ≤ f n` for all `n : ℕ`.
2. **Infinite-Volume Bulk OS Log-Convexity (`qcdTwoMesonStaticLightBulk_os_log_convex`):**
   Passes finite-slab crossing-link Grassmann+gauge OS positivity and Cauchy–Schwarz on `symL4`
   to the infinite-volume bulk limit `qcdTwoMesonStaticLightBulk N NfPairs β κ R n`.
3. **Uniform `R`-Independent Exponential Lower Bound & Fixed-Coupling String Breaking:**
   Evaluates `n = 0` (`T = 1`) and `n = 1` (`T = 3`) static-light bounds throughout
   `InCoupledQCDWindow` to obtain `(N : ℝ) ^ 2 * exp (-2 * (-log (sqrt 2 * κ)) * (2n + 1))`
   uniformly in `R, n`, strictly beating the pure-gauge `SU(N)` Wilson-loop area law at the exact
   same fixed `β` for all `R ≥ R_c` and all `n : ℕ`, with a physical `SU(3), N_f = 2` benchmark
   and master theorem `qcd_4d_fixed_coupling_string_breaking_master`.
-/

namespace EverythingIsALie.LatticeGauge.WilsonFermions4D
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.SU2D4 EverythingIsALie.LatticeGauge.SUND4
open EverythingIsALie.LatticeGauge.SUNTemporal EverythingIsALie.LatticeGauge.SUND4Coupled
open EverythingIsALie.LatticeGauge.SUND4Bulk EverythingIsALie.LatticeGauge.SUND4OSBulk
open EverythingIsALie.LatticeGauge.Z2D4Thermo
open EverythingIsALie.LatticeGauge.SU2D4Bulk (BoxZ4 centeredBox embedSiteZ4 IsBoxExhaustion)
open EverythingIsALie.Lie Filter Topology MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

/-! ### 1. OS Log-Convexity Exponential Lower Bound -/

section OSLogConvexity

theorem os_log_convex_pos_and_step {f : ℕ → ℝ} (hf0 : 0 < f 0) (hf1 : 0 < f 1)
    (hconv : ∀ n : ℕ, 1 ≤ n → f n ^ 2 ≤ f (n - 1) * f (n + 1)) :
    ∀ n : ℕ, 0 < f n ∧ (f 1 / f 0) * f n ≤ f (n + 1) := by
  intro n; induction n with
  | zero => exact ⟨hf0, by rw [div_mul_cancel₀ _ hf0.ne']⟩
  | succ k ih =>
    have hr : 0 < f 1 / f 0 := div_pos hf1 hf0
    have hfk1 : 0 < f (k + 1) := lt_of_lt_of_le (mul_pos hr ih.1) ih.2
    have hsq := hconv (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    simp only [Nat.add_sub_cancel] at hsq
    refine ⟨hfk1, ?_⟩
    have hmul : (f 1 / f 0) * f k * f (k + 1) ≤ f k * f (k + 2) :=
      (mul_le_mul_of_nonneg_right ih.2 hfk1.le).trans (by rwa [sq] at hsq)
    nlinarith [ih.1]

/-- **OS Log-Convexity Exponential Lower Bound:** if `f` is log-convex with `f 0 > 0, f 1 > 0`,
then `f 0 * (f 1 / f 0) ^ n ≤ f n` for ALL `n : ℕ`. -/
theorem os_log_convex_lower {f : ℕ → ℝ} (hf0 : 0 < f 0) (hf1 : 0 < f 1)
    (hconv : ∀ n : ℕ, 1 ≤ n → f n ^ 2 ≤ f (n - 1) * f (n + 1)) :
    ∀ n : ℕ, f 0 * (f 1 / f 0) ^ n ≤ f n := by
  have hstep := os_log_convex_pos_and_step hf0 hf1 hconv
  intro n; induction n with
  | zero => simp
  | succ k ih =>
    calc f 0 * (f 1 / f 0) ^ (k + 1) = (f 1 / f 0) * (f 0 * (f 1 / f 0) ^ k) := by ring
      _ ≤ (f 1 / f 0) * f k := mul_le_mul_of_nonneg_left ih (div_pos hf1 hf0).le
      _ ≤ f (k + 1) := (hstep k).2

end OSLogConvexity

/-! ### 2. Infinite-Volume Bulk OS Reality, Positivity & Log-Convexity -/

section BulkOSLogConvexity

private abbrev sbBoxL (R n₀ k : ℕ) : Fin 4 → ℕ :=
  symL4 (R + 2 * k + 4) (2 * k + 4) (2 * k + 4) (n₀ + k + 4)

private def sbCrossLink (R n₀ k x0 : ℕ) (hx0 : x0 ≤ R + 2 * k + 4) :
    CrossLink4D (R + 2 * k + 4) (2 * k + 4) (2 * k + 4) (n₀ + k + 4) :=
  ⟨mkLink4D (fun ρ => match ρ with
    | 0 => ⟨x0, by show x0 < R + 2 * k + 4 + 1; omega⟩
    | 1 => ⟨k + 2, by show k + 2 < 2 * k + 4 + 1; omega⟩
    | 2 => ⟨k + 2, by show k + 2 < 2 * k + 4 + 1; omega⟩
    | 3 => ⟨n₀ + k + 4, by show n₀ + k + 4 < 2 * (n₀ + k + 4) + 2; omega⟩)
    3 (by show n₀ + k + 4 < 2 * (n₀ + k + 4) + 1; omega), rfl, rfl⟩

/-- **Infinite-Volume Reality, Positivity & OS Log-Convexity of the Two-Meson Correlator.** -/
theorem qcdTwoMesonStaticLightBulk_os_log_convex (N NfPairs : ℕ) (hNf : 1 ≤ NfPairs) {β κ : ℝ}
    (hW : InCoupledQCDWindow N (2 * NfPairs) β κ) (hκ0 : 0 ≤ κ) (R : ℕ) :
    (∀ n : ℕ, (qcdTwoMesonStaticLightBulk N NfPairs β κ R n).im = 0 ∧ 0 ≤ (qcdTwoMesonStaticLightBulk N NfPairs β κ R n).re) ∧
    (∀ n : ℕ, 1 ≤ n → (qcdTwoMesonStaticLightBulk N NfPairs β κ R n).re ^ 2 ≤
      (qcdTwoMesonStaticLightBulk N NfPairs β κ R (n - 1)).re * (qcdTwoMesonStaticLightBulk N NfPairs β κ R (n + 1)).re) := by
  have hκ : |κ| < 1 / 8 := by linarith [hW.2.2.1]
  have hβ0 : 0 ≤ β / (N : ℝ) := div_nonneg hW.1 (Nat.cast_nonneg N)
  have hSlabLim : ∀ (n₀ t₁ t₂ : ℕ) (_ht₁ : t₁ ≤ n₀ + 1) (_ht₂ : t₂ ≤ n₀ + 1) (m : ℕ),
      t₁ + t₂ + 1 = 2 * m + 1 →
        Tendsto (fun k : ℕ => osCrossPairingNum N (2 * NfPairs) (β / (N : ℝ)) κ
            (twoMesonCrossM (sbCrossLink R n₀ k (k + 2) (by omega)) (sbCrossLink R n₀ k (R + k + 2) (by omega)))
            (twoMesonPosOp hNf (sbCrossLink R n₀ k (k + 2) (by omega)) (sbCrossLink R n₀ k (R + k + 2) (by omega)) t₁ (by omega))
            (twoMesonPosOp hNf (sbCrossLink R n₀ k (k + 2) (by omega)) (sbCrossLink R n₀ k (R + k + 2) (by omega)) t₂ (by omega)) /
            (qcdPartitionFnCoupled N (sbBoxL R n₀ k) β κ (2 * NfPairs) : ℂ))
          atTop (nhds (qcdTwoMesonStaticLightBulk N NfPairs β κ R m)) := by
    intro n₀ t₁ t₂ ht₁ ht₂ m hlen
    let lo : ℕ → SiteZ4 := fun k ρ => if ρ = 3 then -((n₀ + k + 4 : ℕ) : ℤ) else -((k + 2 : ℕ) : ℤ)
    have hExh : IsBoxExhaustion lo (sbBoxL R n₀) := ⟨fun ρ => by rw [tendsto_atBot]; intro b; rw [Filter.eventually_atTop]; refine ⟨(-b).toNat, fun k hk => ?_⟩; fin_cases ρ <;> simp [lo] <;> omega,
      fun ρ => by rw [tendsto_atTop]; intro b; rw [Filter.eventually_atTop]; refine ⟨b.toNat, fun k hk => ?_⟩; fin_cases ρ <;> simp [lo, sbBoxL, symL4] <;> omega⟩
    have hSlabBound : ∀ k (U : Config4D N (sbBoxL R n₀ k)) (e : CrossLink4D (R + 2 * k + 4) (2 * k + 4) (2 * k + 4) (n₀ + k + 4)),
        ‖staticLightSlab U κ e t₁ t₂ (by omega) (by omega)‖ ≤ 2 * (N : ℝ) ^ 2 := fun k U e => by
      unfold staticLightSlab
      have hprop : ∀ a b : Fin N, ‖(wilsonDirac U κ)⁻¹ ((posSiteAbove e t₂ (by omega)).1, 0, b) (reflectSite4D (posSiteAbove e t₁ (by omega)).1, 0, a)‖ ≤ 2 := fun a b => by
        have h2 := quarkPropBlock_opNorm_le U hκ (posSiteAbove e t₂ (by omega)).1 (reflectSite4D (posSiteAbove e t₁ (by omega)).1)
        have h3 : ‖(wilsonDirac U κ)⁻¹ ((posSiteAbove e t₂ (by omega)).1, 0, b) (reflectSite4D (posSiteAbove e t₁ (by omega)).1, 0, a)‖ ≤ ‖matOp (quarkPropBlock U κ (posSiteAbove e t₂ (by omega)).1 (reflectSite4D (posSiteAbove e t₁ (by omega)).1))‖ :=
          norm_matrix_entry_le_matOp (quarkPropBlock U κ (posSiteAbove e t₂ (by omega)).1 (reflectSite4D (posSiteAbove e t₁ (by omega)).1)) (0, b) (0, a)
        have h4 : (8 * |κ|) ^ dist1 (posSiteAbove e t₂ (by omega)).1 (reflectSite4D (posSiteAbove e t₁ (by omega)).1) ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
        exact h3.trans (h2.trans (by rw [div_le_iff₀ (by linarith)]; linarith [hW.2.2.1]))
      calc ‖∑ a : Fin N, ∑ b : Fin N, (fullCrossTempLine U e t₁ t₂ (by omega) (by omega)).1 a b * (wilsonDirac U κ)⁻¹ _ _‖
          ≤ ∑ a : Fin N, ∑ b : Fin N, (1 : ℝ) * 2 := (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => by rw [norm_mul]; exact mul_le_mul (norm_suN_entry_le_one N _ a b) (hprop a b) (norm_nonneg _) zero_le_one))
        _ = 2 * (N : ℝ) ^ 2 := by simp [sq]; ring
    rw [Metric.tendsto_atTop]; intro ε hε
    have hq_lt : 16 * |κ| < 1 := by linarith [hW.2.2.1]
    have hM_ex : ∃ M : ℕ, 8 * (N : ℝ) ^ 2 * (16 * |κ|) ^ M < ε / 3 ∧ (4 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * ((8 * |κ|) ^ M / (1 - 8 * |κ|)))) < ε / 3 := by
      have h1 : Tendsto (fun M : ℕ => 8 * (N : ℝ) ^ 2 * (16 * |κ|) ^ M) atTop (nhds 0) := by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq_lt).const_mul (8 * (N : ℝ) ^ 2)
      have h2 : Tendsto (fun M : ℕ => 4 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * ((8 * |κ|) ^ M / (1 - 8 * |κ|)))) atTop (nhds 0) := by
        simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by linarith : 8 * |κ| < 1)).div_const (1 - 8 * |κ|)).const_mul ((N : ℝ) ^ 2)).const_mul (4 * (N : ℝ) ^ 2)
      rcases Metric.tendsto_atTop.mp h1 (ε / 3) (by positivity) with ⟨M₁, hM₁⟩
      rcases Metric.tendsto_atTop.mp h2 (ε / 3) (by positivity) with ⟨M₂, hM₂⟩
      refine ⟨max M₁ M₂, ?_, ?_⟩
      · have := hM₁ (max M₁ M₂) (le_max_left _ _); rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      · have := hM₂ (max M₁ M₂) (le_max_right _ _)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) (div_nonneg (by positivity) (by linarith))))] at this
    obtain ⟨M, hM1, hM2⟩ := hM_ex
    have hBulkM := tendsto_qcdExpectBox_arbitrary_exhaustion N (2 * NfPairs) hExh (twoMesonTruncObs N κ R (-(t₁ : ℤ)) (2 * m + 1) M) hW
    rcases Metric.tendsto_atTop.mp hBulkM (ε / 3) (by positivity) with ⟨K₁, hK₁⟩
    refine ⟨max K₁ M, fun k hk => ?_⟩
    have hZpos : 0 < qcdPartitionFnCoupled N (sbBoxL R n₀ k) β κ (2 * NfPairs) := by rw [qcdPartitionFnCoupled_eq_qcdPartitionFn]; exact qcdPartitionFn_pos N _ (β / (N : ℝ)) hκ NfPairs
    have hmar : ∀ (x0 : ℕ) (hx0 : x0 = k + 2 ∨ x0 = R + k + 2) (ρ : Fin 4),
        M ≤ ((posSiteAbove (sbCrossLink R n₀ k x0 (by omega)) t₂ (by omega)).1 ρ).1 ∧ ((posSiteAbove (sbCrossLink R n₀ k x0 (by omega)) t₂ (by omega)).1 ρ).1 + M ≤ sbBoxL R n₀ k ρ := fun x0 hx0 ρ => by
      have hMk : M ≤ k := (le_max_right K₁ M).trans hk
      fin_cases ρ <;> simp [sbCrossLink, posSiteAbove, sbBoxL, symL4, linkDst4D, mkLink4D, step4D, Function.update] <;> omega
    have hanc : ∀ (x0 r : ℕ) (hx0 : x0 = r + k + 2) (hb : x0 ≤ R + 2 * k + 4),
        embedSiteZ4 (lo k) (reflectSite4D (posSiteAbove (sbCrossLink R n₀ k x0 hb) t₁ (by omega)).1) = mesonAnchor r (-(t₁ : ℤ)) := fun x0 r hx0 hb => by
      funext ρ; fin_cases ρ
      · simp [embedSiteZ4, lo, reflectSite4D, posSiteAbove, sbCrossLink, linkDst4D, mkLink4D, step4D, mesonAnchor]; omega
      · simp [embedSiteZ4, lo, reflectSite4D, posSiteAbove, sbCrossLink, linkDst4D, mkLink4D, step4D, mesonAnchor]
      · simp [embedSiteZ4, lo, reflectSite4D, posSiteAbove, sbCrossLink, linkDst4D, mkLink4D, step4D, mesonAnchor]
      · have h3 : (reflectSite4D (posSiteAbove (sbCrossLink R n₀ k x0 hb) t₁ (by omega)).1 3).1 = 2 * (n₀ + k + 4) + 1 - ((n₀ + k + 4) + 1 + t₁) := rfl
        change -((n₀ + k + 4 : ℕ) : ℤ) + ((reflectSite4D (posSiteAbove (sbCrossLink R n₀ k x0 hb) t₁ (by omega)).1 3).1 : ℤ) = -(t₁ : ℤ)
        rw [h3]; omega
    let e₀ := sbCrossLink R n₀ k (k + 2) (by omega); let eR := sbCrossLink R n₀ k (R + k + 2) (by omega)
    have hdiff_box : ‖osCrossPairingNum N (2 * NfPairs) (β / (N : ℝ)) κ (twoMesonCrossM e₀ eR)
          (twoMesonPosOp hNf e₀ eR t₁ (by omega)) (twoMesonPosOp hNf e₀ eR t₂ (by omega)) / (qcdPartitionFnCoupled N (sbBoxL R n₀ k) β κ (2 * NfPairs) : ℂ) -
        qcdExpectBox N (2 * NfPairs) ⟨lo k, sbBoxL R n₀ k⟩ β κ (twoMesonTruncObs N κ R (-(t₁ : ℤ)) (2 * m + 1) M)‖ ≤
        4 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * ((8 * |κ|) ^ M / (1 - 8 * |κ|))) := by
      rw [osCrossPairingNum_twoMeson_eq hNf β hκ0 hκ]; unfold qcdExpectBox; rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZpos, div_le_iff₀ hZpos]
      have hwt_pos : ∀ U : Config4D N (sbBoxL R n₀ k), 0 ≤ boltzmann4D N β U * (wilsonDirac U κ).det.re ^ (2 * NfPairs) := fun U =>
        mul_nonneg (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
      have hwt_cont : Continuous (fun U : Config4D N (sbBoxL R n₀ k) => boltzmann4D N β U * (wilsonDirac U κ).det.re ^ (2 * NfPairs)) :=
        (continuous_finsetProd _ fun p _ => (continuous_linkWeight N β).comp (continuous_plaqHol4D N p)).mul ((Complex.continuous_re.comp (continuous_wilsonDirac_det κ)).pow _)
      have hslab_cont : ∀ e, Continuous (fun U : Config4D N (sbBoxL R n₀ k) => staticLightSlab U κ e t₁ t₂ (by omega) (by omega)) := fun e => by
        unfold staticLightSlab; refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => Continuous.mul ?_ (continuous_quarkPropBlock_entry hκ _ _ (0, b) (0, a))
        have hpos_c : ∀ t ht, Continuous (fun U : Config4D N (sbBoxL R n₀ k) => posTempLine U e t ht) := fun t ht => by
          induction t with | zero => exact continuous_const | succ j ih =>
            have : (fun U : Config4D N (sbBoxL R n₀ k) => posTempLine U e (j + 1) ht) = fun U => posTempLine U e j (by omega) * U _ := funext fun U => prodPath_succ_right _
            rw [this]; exact (ih (by omega)).mul (continuous_apply _)
        exact (continuous_suN_entry N a b).comp (((((hpos_c t₁ (by omega)).comp reflectConfigSUN4D_continuous).inv).mul (continuous_apply _)).mul (hpos_c t₂ (by omega)))
      have hI1 : Integrable (fun U : Config4D N (sbBoxL R n₀ k) => star (staticLightSlab U κ e₀ t₁ t₂ (by omega) (by omega)) * staticLightSlab U κ eR t₁ t₂ (by omega) (by omega) * ((boltzmann4D N β U * (wilsonDirac U κ).det.re ^ (2 * NfPairs) : ℝ) : ℂ)) (μConfig4D N (sbBoxL R n₀ k)) :=
        integrable_of_continuous_config4D (((continuous_star.comp (hslab_cont e₀)).mul (hslab_cont eR)).mul (Complex.continuous_ofReal.comp hwt_cont))
      have hI2 : Integrable (fun U : Config4D N (sbBoxL R n₀ k) => (twoMesonTruncObs N κ R (-(t₁ : ℤ)) (2 * m + 1) M).1 (extendBoxSUN (lo k) U) * ((boltzmann4D N β U * (wilsonDirac U κ).det.re ^ (2 * NfPairs) : ℝ) : ℂ)) (μConfig4D N (sbBoxL R n₀ k)) :=
        integrable_of_continuous_config4D (((twoMesonTruncObs N κ R (-(t₁ : ℤ)) (2 * m + 1) M).cont_box (lo k) (sbBoxL R n₀ k)).mul (Complex.continuous_ofReal.comp hwt_cont))
      dsimp only; rw [← integral_sub hI1 hI2]
      calc ‖∫ U, _ ∂(μConfig4D N (sbBoxL R n₀ k))‖ ≤ ∫ U, ‖_‖ ∂(μConfig4D N (sbBoxL R n₀ k)) := norm_integral_le_integral_norm _
        _ ≤ ∫ U, (4 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * ((8 * |κ|) ^ M / (1 - 8 * |κ|)))) * (boltzmann4D N β U * (wilsonDirac U κ).det.re ^ (2 * NfPairs)) ∂(μConfig4D N (sbBoxL R n₀ k)) :=
          integral_mono (hI1.sub hI2).norm (integrable_of_continuous_config4D (continuous_const.mul hwt_cont)) fun U => by
            simp only [Pi.sub_apply]; rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hwt_pos U)]
            refine mul_le_mul_of_nonneg_right ?_ (hwt_pos U)
            let s0 := staticLightSlab U κ e₀ t₁ t₂ (by omega) (by omega)
            let sR := staticLightSlab U κ eR t₁ t₂ (by omega) (by omega)
            let tr0 := staticLightTrunc N κ (mesonAnchor 0 (-(t₁ : ℤ))) (2 * m + 1) M (extendBoxSUN (lo k) U)
            let trR := staticLightTrunc N κ (mesonAnchor R (-(t₁ : ℤ))) (2 * m + 1) M (extendBoxSUN (lo k) U)
            change ‖star s0 * sR - star tr0 * trR‖ ≤ _
            rw [show star s0 * sR - star tr0 * trR = star (s0 - tr0) * sR + star tr0 * (sR - trR) by rw [star_sub]; ring]
            have hd0 : ‖s0 - tr0‖ ≤ (N : ℝ) ^ 2 * ((8 * |κ|) ^ M / (1 - 8 * |κ|)) := by
              dsimp only [s0, tr0]; rw [← hlen, ← hanc (k + 2) 0 (by omega) (by omega)]; exact norm_staticLightSlab_sub_trunc_le (lo k) U hκ e₀ t₁ t₂ M (by omega) (by omega) (hmar _ (Or.inl rfl))
            have hdR : ‖sR - trR‖ ≤ (N : ℝ) ^ 2 * ((8 * |κ|) ^ M / (1 - 8 * |κ|)) := by
              dsimp only [sR, trR]; rw [← hlen, ← hanc (R + k + 2) R (by omega) (by omega)]; exact norm_staticLightSlab_sub_trunc_le (lo k) U hκ eR t₁ t₂ M (by omega) (by omega) (hmar _ (Or.inr rfl))
            have hN_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
              rcases Nat.eq_zero_or_pos N with rfl | hNpos
              · simp
              · have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
                nlinarith
            have htr0_bd : ‖tr0‖ ≤ 2 * (N : ℝ) ^ 2 := (norm_staticLightTrunc_le N hW.2.2.1 _ _ M _).trans (by linarith)
            have htail_nn : 0 ≤ (N : ℝ) ^ 2 * ((8 * |κ|) ^ M / (1 - 8 * |κ|)) := mul_nonneg (by positivity) (div_nonneg (by positivity) (by linarith))
            calc ‖star (s0 - tr0) * sR + star tr0 * (sR - trR)‖ ≤ ‖s0 - tr0‖ * ‖sR‖ + ‖tr0‖ * ‖sR - trR‖ := by
                  simpa only [norm_mul, norm_star] using norm_add_le (star (s0 - tr0) * sR) (star tr0 * (sR - trR))
              _ ≤ ((N : ℝ) ^ 2 * ((8 * |κ|) ^ M / (1 - 8 * |κ|))) * (2 * (N : ℝ) ^ 2) + (2 * (N : ℝ) ^ 2) * ((N : ℝ) ^ 2 * ((8 * |κ|) ^ M / (1 - 8 * |κ|))) :=
                  add_le_add (mul_le_mul hd0 (hSlabBound k U eR) (norm_nonneg _) htail_nn) (mul_le_mul htr0_bd hdR (norm_nonneg _) (by positivity))
              _ = 4 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * ((8 * |κ|) ^ M / (1 - 8 * |κ|))) := by ring
        _ = _ := by rw [integral_const_mul]; rfl
    have hK := hK₁ k ((le_max_left K₁ M).trans hk); rw [dist_eq_norm] at hK ⊢
    have hB := (tendsto_qcdTwoMesonTrunc_bulk N NfPairs hW R (-(t₁ : ℤ)) m).2 M
    rw [norm_sub_rev] at hB
    have htri := norm_add_le (osCrossPairingNum N (2 * NfPairs) (β / (N : ℝ)) κ (twoMesonCrossM e₀ eR) (twoMesonPosOp hNf e₀ eR t₁ (by omega)) (twoMesonPosOp hNf e₀ eR t₂ (by omega)) / (qcdPartitionFnCoupled N (sbBoxL R n₀ k) β κ (2 * NfPairs) : ℂ) - qcdExpectBox N (2 * NfPairs) ⟨lo k, sbBoxL R n₀ k⟩ β κ (twoMesonTruncObs N κ R (-(t₁ : ℤ)) (2 * m + 1) M))
      (qcdExpectBox N (2 * NfPairs) ⟨lo k, sbBoxL R n₀ k⟩ β κ (twoMesonTruncObs N κ R (-(t₁ : ℤ)) (2 * m + 1) M) - qcdBulkExpect N (2 * NfPairs) β κ (twoMesonTruncObs N κ R (-(t₁ : ℤ)) (2 * m + 1) M))
    have htri2 := norm_add_le (osCrossPairingNum N (2 * NfPairs) (β / (N : ℝ)) κ (twoMesonCrossM e₀ eR) (twoMesonPosOp hNf e₀ eR t₁ (by omega)) (twoMesonPosOp hNf e₀ eR t₂ (by omega)) / (qcdPartitionFnCoupled N (sbBoxL R n₀ k) β κ (2 * NfPairs) : ℂ) - qcdBulkExpect N (2 * NfPairs) β κ (twoMesonTruncObs N κ R (-(t₁ : ℤ)) (2 * m + 1) M))
      (qcdBulkExpect N (2 * NfPairs) β κ (twoMesonTruncObs N κ R (-(t₁ : ℤ)) (2 * m + 1) M) - qcdTwoMesonStaticLightBulk N NfPairs β κ R m)
    simp only [sub_add_sub_cancel] at htri htri2; linarith
  have hOpCont : ∀ (Lx Ly Lz T t : ℕ) (ht : t ≤ T) (e₀ eR : CrossLink4D Lx Ly Lz T) (ab : Fin N × Fin N) (S),
      Continuous (fun U : SUNConfig4D N (symL4 Lx Ly Lz T) => twoMesonPosOp hNf e₀ eR t ht ab U S) := fun Lx Ly Lz T t ht e₀ eR ab S => by
    have hpos_c : ∀ e, Continuous (fun U : SUNConfig4D N (symL4 Lx Ly Lz T) => posTempLine U e t ht) := fun e => by
      induction t with | zero => exact continuous_const | succ j ih =>
        have : (fun U : SUNConfig4D N (symL4 Lx Ly Lz T) => posTempLine U e (j + 1) ht) = fun U => posTempLine U e j (by omega) * U _ := funext fun U => prodPath_succ_right _
        rw [this]; exact (ih (by omega)).mul (continuous_apply _)
    exact continuous_grassmann_mul (fun V => by simp only [Grassmann.sum_apply, Grassmann.smul_apply]; exact continuous_finsetSum _ fun c _ => (continuous_star.comp ((continuous_suN_entry N _ _).comp (hpos_c e₀))).mul continuous_const)
      (fun V => by simp only [Grassmann.sum_apply, Grassmann.smul_apply]; exact continuous_finsetSum _ fun c _ => ((continuous_suN_entry N _ _).comp (hpos_c eR)).mul continuous_const) S
  have hOpSupp : ∀ (Lx Ly Lz T t : ℕ) (ht : t ≤ T) (e₀ eR : CrossLink4D Lx Ly Lz T) (ab : Fin N × Fin N)
      (uC₁ uC₂ : CrossConfigSUN4D N Lx Ly Lz T) (uP uM₁ uM₂ : PosConfigSUN4D N Lx Ly Lz T),
      twoMesonPosOp hNf e₀ eR t ht ab (mergeConfigSUN4D uC₁ uP uM₁) = twoMesonPosOp hNf e₀ eR t ht ab (mergeConfigSUN4D uC₂ uP uM₂) :=
    fun _ _ _ _ t ht e₀ eR ab uC₁ uC₂ uP uM₁ uM₂ => by
      simp only [twoMesonPosOp]; rw [posTempLine_supp e₀ t ht uC₁ uC₂ uP uM₁ uM₂, posTempLine_supp eR t ht uC₁ uC₂ uP uM₁ uM₂]
  have hC_cont : ∀ (Lx Ly Lz T : ℕ) (e₀ eR : CrossLink4D Lx Ly Lz T) (r a : Fin N × Fin N),
      Continuous (fun g : CrossConfigSUN4D N Lx Ly Lz T => twoMesonCrossC e₀ eR g r a) := fun _ _ _ _ e₀ eR r a =>
    (continuous_star.comp ((continuous_suN_entry N _ _).comp (continuous_apply e₀))).mul ((continuous_suN_entry N _ _).comp (continuous_apply eR))
  have hM_cont : ∀ (Lx Ly Lz T : ℕ) (e₀ eR : CrossLink4D Lx Ly Lz T) (a a' : Fin N × Fin N),
      Continuous (fun uC : CrossConfigSUN4D N Lx Ly Lz T => twoMesonCrossM e₀ eR uC a a') := fun _ _ _ _ e₀ eR a a' =>
    ((continuous_suN_entry N _ _).comp ((continuous_apply e₀).inv)).mul ((continuous_suN_entry N _ _).comp (continuous_apply eR))
  refine ⟨fun n => ?_, fun n hn => ?_⟩
  · have hT := hSlabLim n n n (by omega) (by omega) n (by omega)
    have hpt : ∀ k, (osCrossPairingNum N (2 * NfPairs) (β / (N : ℝ)) κ
          (twoMesonCrossM (sbCrossLink R n k (k + 2) (by omega)) (sbCrossLink R n k (R + k + 2) (by omega)))
          (twoMesonPosOp hNf (sbCrossLink R n k (k + 2) (by omega)) (sbCrossLink R n k (R + k + 2) (by omega)) n (by omega))
          (twoMesonPosOp hNf (sbCrossLink R n k (k + 2) (by omega)) (sbCrossLink R n k (R + k + 2) (by omega)) n (by omega)) /
          (qcdPartitionFnCoupled N (sbBoxL R n k) β κ (2 * NfPairs) : ℂ)).im = 0 ∧
        0 ≤ (osCrossPairingNum N (2 * NfPairs) (β / (N : ℝ)) κ
          (twoMesonCrossM (sbCrossLink R n k (k + 2) (by omega)) (sbCrossLink R n k (R + k + 2) (by omega)))
          (twoMesonPosOp hNf (sbCrossLink R n k (k + 2) (by omega)) (sbCrossLink R n k (R + k + 2) (by omega)) n (by omega))
          (twoMesonPosOp hNf (sbCrossLink R n k (k + 2) (by omega)) (sbCrossLink R n k (R + k + 2) (by omega)) n (by omega)) /
          (qcdPartitionFnCoupled N (sbBoxL R n k) β κ (2 * NfPairs) : ℂ)).re := fun k => by
      have hZpos : 0 < qcdPartitionFnCoupled N (sbBoxL R n k) β κ (2 * NfPairs) := by
        rw [qcdPartitionFnCoupled_eq_qcdPartitionFn]; exact qcdPartitionFn_pos N _ (β / (N : ℝ)) hκ NfPairs
      let e₀ := sbCrossLink R n k (k + 2) (by omega); let eR := sbCrossLink R n k (R + k + 2) (by omega)
      have hOS := wilson_qcd_4d_cross_grassmann_os_nonneg N (2 * NfPairs) hβ0 κ (hC_cont _ _ _ _ e₀ eR) (hM_cont _ _ _ _ e₀ eR) (twoMesonCrossM_fac e₀ eR) (hOpCont _ _ _ _ n (by omega) e₀ eR) (hOpSupp _ _ _ _ n (by omega) e₀ eR)
      rw [Complex.div_ofReal_im, Complex.div_ofReal_re, hOS.1, zero_div]; exact ⟨rfl, div_nonneg hOS.2 hZpos.le⟩
    exact ⟨tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hT) (tendsto_const_nhds.congr fun k => (hpt k).1.symm),
      ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hT) (Filter.Eventually.of_forall fun k => (hpt k).2)⟩
  · have hT0 := hSlabLim n (n - 1) (n - 1) (by omega) (by omega) (n - 1) (by omega)
    have hT1 := hSlabLim n (n - 1) (n + 1) (by omega) (by omega) n (by omega)
    have hT2 := hSlabLim n (n + 1) (n + 1) (by omega) (by omega) (n + 1) (by omega)
    have hCS_k : ∀ k, ‖osCrossPairingNum N (2 * NfPairs) (β / (N : ℝ)) κ
          (twoMesonCrossM (sbCrossLink R n k (k + 2) (by omega)) (sbCrossLink R n k (R + k + 2) (by omega)))
          (twoMesonPosOp hNf (sbCrossLink R n k (k + 2) (by omega)) (sbCrossLink R n k (R + k + 2) (by omega)) (n - 1) (by omega))
          (twoMesonPosOp hNf (sbCrossLink R n k (k + 2) (by omega)) (sbCrossLink R n k (R + k + 2) (by omega)) (n + 1) (by omega)) /
          (qcdPartitionFnCoupled N (sbBoxL R n k) β κ (2 * NfPairs) : ℂ)‖ ^ 2 ≤
        (osCrossPairingNum N (2 * NfPairs) (β / (N : ℝ)) κ
          (twoMesonCrossM (sbCrossLink R n k (k + 2) (by omega)) (sbCrossLink R n k (R + k + 2) (by omega)))
          (twoMesonPosOp hNf (sbCrossLink R n k (k + 2) (by omega)) (sbCrossLink R n k (R + k + 2) (by omega)) (n - 1) (by omega))
          (twoMesonPosOp hNf (sbCrossLink R n k (k + 2) (by omega)) (sbCrossLink R n k (R + k + 2) (by omega)) (n - 1) (by omega)) /
          (qcdPartitionFnCoupled N (sbBoxL R n k) β κ (2 * NfPairs) : ℂ)).re *
        (osCrossPairingNum N (2 * NfPairs) (β / (N : ℝ)) κ
          (twoMesonCrossM (sbCrossLink R n k (k + 2) (by omega)) (sbCrossLink R n k (R + k + 2) (by omega)))
          (twoMesonPosOp hNf (sbCrossLink R n k (k + 2) (by omega)) (sbCrossLink R n k (R + k + 2) (by omega)) (n + 1) (by omega))
          (twoMesonPosOp hNf (sbCrossLink R n k (k + 2) (by omega)) (sbCrossLink R n k (R + k + 2) (by omega)) (n + 1) (by omega)) /
          (qcdPartitionFnCoupled N (sbBoxL R n k) β κ (2 * NfPairs) : ℂ)).re := fun k => by
      have hZpos : 0 < qcdPartitionFnCoupled N (sbBoxL R n k) β κ (2 * NfPairs) := by
        rw [qcdPartitionFnCoupled_eq_qcdPartitionFn]; exact qcdPartitionFn_pos N _ (β / (N : ℝ)) hκ NfPairs
      let e₀ := sbCrossLink R n k (k + 2) (by omega); let eR := sbCrossLink R n k (R + k + 2) (by omega)
      have hCS := wilson_qcd_4d_cross_grassmann_os_cauchy_schwarz N (2 * NfPairs) hβ0 κ (hC_cont _ _ _ _ e₀ eR) (hM_cont _ _ _ _ e₀ eR) (twoMesonCrossM_fac e₀ eR)
        (hOpCont _ _ _ _ (n - 1) (by omega) e₀ eR) (hOpSupp _ _ _ _ (n - 1) (by omega) e₀ eR) (hOpCont _ _ _ _ (n + 1) (by omega) e₀ eR) (hOpSupp _ _ _ _ (n + 1) (by omega) e₀ eR)
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZpos, div_pow, Complex.div_ofReal_re, Complex.div_ofReal_re, div_mul_div_comm, ← sq]
      exact div_le_div_of_nonneg_right hCS (sq_nonneg _)
    have hlim : ‖qcdTwoMesonStaticLightBulk N NfPairs β κ R n‖ ^ 2 ≤ (qcdTwoMesonStaticLightBulk N NfPairs β κ R (n - 1)).re * (qcdTwoMesonStaticLightBulk N NfPairs β κ R (n + 1)).re :=
      le_of_tendsto_of_tendsto (hT1.norm.pow 2) ((Complex.continuous_re.continuousAt.tendsto.comp hT0).mul (Complex.continuous_re.continuousAt.tendsto.comp hT2)) (Filter.Eventually.of_forall hCS_k)
    exact (sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact Complex.abs_re_le_norm _)).trans hlim

end BulkOSLogConvexity

/-! ### 3. Uniform Fixed-Coupling Exponential Lower Bound -/

section FixedCouplingLowerBound

private lemma slWalkEnd_time_ge : ∀ {m : ℕ} (z : SiteZ4) (s : Fin m → Fin 4 × Bool), z 3 - (m : ℤ) ≤ slWalkEnd z s 3
  | 0, _, _ => by simp [slWalkEnd]
  | m + 1, z, s => by
    have ih := slWalkEnd_time_ge (slWalkStep z (s 0)) (Fin.tail s)
    have h1 : z 3 - 1 ≤ slWalkStep z (s 0) 3 := by
      rcases s 0 with ⟨μ, b⟩; by_cases h : (3 : Fin 4) = μ
      · subst h; cases b <;> simp [slWalkStep]; omega
      · simp [slWalkStep, h]
    simp only [slWalkEnd]; omega

private lemma slWalkEnd_eq_down_unique : ∀ {m : ℕ} (z : SiteZ4) (s : Fin m → Fin 4 × Bool),
    slWalkEnd z s 3 = z 3 - (m : ℤ) → s = fun _ => (3, true)
  | 0, _, _, _ => funext fun i => i.elim0
  | m + 1, z, s, heq => by
    have hih := slWalkEnd_time_ge (slWalkStep z (s 0)) (Fin.tail s)
    have h1 : z 3 - 1 ≤ slWalkStep z (s 0) 3 := by
      rcases s 0 with ⟨μ, b⟩; by_cases h : (3 : Fin 4) = μ
      · subst h; cases b <;> simp [slWalkStep]; omega
      · simp [slWalkStep, h]
    simp only [slWalkEnd] at heq
    have hs0_t : slWalkStep z (s 0) 3 = z 3 - 1 := by omega
    have hs0 : s 0 = (3, true) := by
      rcases hs : s 0 with ⟨μ, b⟩; rw [hs] at hs0_t
      by_cases h : (3 : Fin 4) = μ
      · subst h; cases b
        · simp [slWalkStep] at hs0_t; omega
        · rfl
      · simp [slWalkStep, h] at hs0_t; omega
    have htail : Fin.tail s = fun _ => (3, true) := slWalkEnd_eq_down_unique (slWalkStep z (s 0)) (Fin.tail s) (by omega)
    funext i; refine Fin.cases hs0 (fun j => congrFun htail j) i

private lemma staticLightStepTerm_eq_zero_of_lt (N : ℕ) (κ : ℝ) (x : SiteZ4) {len m : ℕ} (hm : m < len) (U : LinkZ4 → CompactSU N) :
    staticLightStepTerm N κ x len m U = 0 := by
  unfold staticLightStepTerm; rw [Finset.sum_eq_zero, mul_zero]; intro s _
  rw [if_neg]; intro heq; have := congrFun heq 3; have hge := slWalkEnd_time_ge (siteStep3 x len) s
  simp [siteStep3] at this hge; omega

private lemma staticLightStepTerm_self (N : ℕ) (κ : ℝ) (x : SiteZ4) (len : ℕ) (U : LinkZ4 → CompactSU N) :
    staticLightStepTerm N κ x len len U = (N : ℂ) * ((2 * κ : ℝ) : ℂ) ^ len := by
  let s₀ : Fin len → Fin 4 × Bool := fun _ => (3, true)
  have hend : ∀ (k : ℕ) (z : SiteZ4), slWalkEnd (siteStep3 z k) (fun _ : Fin k => (3, true)) = z := fun k => by
    induction k with
    | zero => intro z; funext ρ; by_cases h : ρ = 3 <;> simp [slWalkEnd, siteStep3, h]
    | succ j ih =>
      intro z; simp only [slWalkEnd]
      have hw : slWalkStep (siteStep3 z (j + 1)) (3, true) = siteStep3 z j := by funext ρ; by_cases h : ρ = 3 <;> simp [slWalkStep, siteStep3, h]; omega
      rw [hw]; exact ih z
  have hspin : ∀ k : ℕ, slWalkSpin (fun _ : Fin k => (3, true)) 0 0 = (2 : ℂ) ^ k := fun k => by
    induction k with
    | zero => simp [slWalkSpin]
    | succ j ih =>
      simp only [slWalkSpin, Matrix.mul_apply, Fin.sum_univ_four, slStepSpin, ↓reduceIte, γE]
      have h0 : (1 + !![(1 : ℂ), 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]) 0 0 = 2 := by simp; norm_num
      have h1 : (1 + !![(1 : ℂ), 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]) 0 1 = 0 := by simp
      have h2 : (1 + !![(1 : ℂ), 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]) 0 2 = 0 := by simp
      have h3 : (1 + !![(1 : ℂ), 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]) 0 3 = 0 := by simp
      rw [h0, h1, h2, h3]; simp only [zero_mul, add_zero]
      change 2 * slWalkSpin (fun _ : Fin j => (3, true)) 0 0 = _; rw [ih]; ring
  have hhol : ∀ k : ℕ, slWalkHol U (siteStep3 x k) (fun _ : Fin k => (3, true)) = (tempLineZ4 U x k)⁻¹ := fun k => by
    induction k with
    | zero => simp [slWalkHol, tempLineZ4]
    | succ j ih =>
      have hw : slWalkStep (siteStep3 x (j + 1)) (3, true) = siteStep3 x j := by funext ρ; by_cases h : ρ = 3 <;> simp [slWalkStep, siteStep3, h]; omega
      simp only [slWalkHol, slStepGauge, slStepLink, ↓reduceIte, hw, tempLineZ4, mul_inv_rev]; exact congrArg (_ * ·) ih
  unfold staticLightStepTerm
  rw [Finset.sum_eq_single s₀ (fun s _ hne => by rw [if_neg]; intro heq; exact hne (slWalkEnd_eq_down_unique (siteStep3 x len) s (by have h3 := congrFun heq 3; have hs3 : siteStep3 x len 3 = x 3 + (len : ℤ) := if_pos rfl; omega))) (fun hm => absurd (Finset.mem_univ _) hm),
    if_pos (hend len x), hspin len, hhol len, mul_inv_cancel, show (1 : CompactSU N).1.trace = (N : ℂ) by simp [Matrix.trace]]
  push_cast; rw [mul_pow]; ring

private lemma norm_staticLightTrunc_sub_lead_le (N : ℕ) {κ : ℝ} (hκ : |κ| ≤ 1 / 32) (x : SiteZ4) {len M : ℕ} (hM : len < M) (U : LinkZ4 → CompactSU N) :
    ‖staticLightTrunc N κ x len M U - (N : ℂ) * ((2 * κ : ℝ) : ℂ) ^ len‖ ≤ 2 * (N : ℝ) * (16 * |κ|) ^ (len + 1) := by
  have hsplit : staticLightTrunc N κ x len (len + 1) U = (N : ℂ) * ((2 * κ : ℝ) : ℂ) ^ len := by
    unfold staticLightTrunc; rw [Finset.sum_range_succ, Finset.sum_eq_zero fun m hm => staticLightStepTerm_eq_zero_of_lt N κ x (Finset.mem_range.mp hm) U, zero_add, staticLightStepTerm_self]
  rw [← hsplit]; exact norm_staticLightTrunc_sub_le N hκ x len hM U

private lemma qcdBulkExpect_re_bounds (N NfPairs : ℕ) {β κ : ℝ} (hW : InCoupledQCDWindow N (2 * NfPairs) β κ)
    (F : LocalLinkObs N) {a b : ℝ} (hF : ∀ U, a ≤ (F.1 U).re ∧ (F.1 U).re ≤ b) :
    a ≤ (qcdBulkExpect N (2 * NfPairs) β κ F).re ∧ (qcdBulkExpect N (2 * NfPairs) β κ F).re ≤ b := by
  have hT := Complex.continuous_re.continuousAt.tendsto.comp (tendsto_qcdExpectBox_arbitrary_exhaustion N (2 * NfPairs) centeredBox_isBoxExhaustion F hW)
  have hκ : |κ| < 1 / 8 := by linarith [hW.2.2.1]
  have hbox : ∀ k, a ≤ (qcdExpectBox N (2 * NfPairs) (centeredBox k) β κ F).re ∧ (qcdExpectBox N (2 * NfPairs) (centeredBox k) β κ F).re ≤ b := fun k => by
    have hZpos : 0 < qcdPartitionFnCoupled N (centeredBox k).L β κ (2 * NfPairs) := by rw [qcdPartitionFnCoupled_eq_qcdPartitionFn]; exact qcdPartitionFn_pos N _ (β / (N : ℝ)) hκ NfPairs
    have hwt_pos : ∀ U : Config4D N (centeredBox k).L, 0 ≤ boltzmann4D N β U * (wilsonDirac U κ).det.re ^ (2 * NfPairs) := fun U =>
      mul_nonneg (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
    have hwt_cont : Continuous (fun U : Config4D N (centeredBox k).L => boltzmann4D N β U * (wilsonDirac U κ).det.re ^ (2 * NfPairs)) :=
      (continuous_finsetProd _ fun p _ => (continuous_linkWeight N β).comp (continuous_plaqHol4D N p)).mul ((Complex.continuous_re.comp (continuous_wilsonDirac_det κ)).pow _)
    rw [(qcdExpectBox_re_im N (2 * NfPairs) (centeredBox k) β κ F).1]; unfold qcdExpectBoxReal
    rw [le_div_iff₀ hZpos, div_le_iff₀ hZpos]
    constructor
    · calc a * qcdPartitionFnCoupled N (centeredBox k).L β κ (2 * NfPairs) = ∫ U, a * (boltzmann4D N β U * (wilsonDirac U κ).det.re ^ (2 * NfPairs)) ∂(μConfig4D N _) := by rw [integral_const_mul]; rfl
        _ ≤ _ := integral_mono (integrable_of_continuous_config4D (continuous_const.mul hwt_cont)) (integrable_of_continuous_config4D ((Complex.continuous_re.comp (F.cont_box _ _)).mul hwt_cont)) fun U => mul_le_mul_of_nonneg_right (hF _).1 (hwt_pos U)
    · calc _ ≤ ∫ U, b * (boltzmann4D N β U * (wilsonDirac U κ).det.re ^ (2 * NfPairs)) ∂(μConfig4D N _) :=
          integral_mono (integrable_of_continuous_config4D ((Complex.continuous_re.comp (F.cont_box _ _)).mul hwt_cont)) (integrable_of_continuous_config4D (continuous_const.mul hwt_cont)) fun U => mul_le_mul_of_nonneg_right (hF _).2 (hwt_pos U)
        _ = b * qcdPartitionFnCoupled N (centeredBox k).L β κ (2 * NfPairs) := by rw [integral_const_mul]; rfl
  exact ⟨ge_of_tendsto hT (Filter.Eventually.of_forall fun k => (hbox k).1), le_of_tendsto hT (Filter.Eventually.of_forall fun k => (hbox k).2)⟩

/-- **Uniform Fixed-Coupling `R`-Independent Exponential Lower Bound** for the infinite-volume
two-meson broken-string correlator across ALL `R, n : ℕ` throughout `InCoupledQCDWindow`. -/
theorem qcdTwoMesonStaticLightBulk_exp_lower {N NfPairs : ℕ} (hN : 2 ≤ N) (hNf : 1 ≤ NfPairs)
    {β κ : ℝ} (hW : InCoupledQCDWindow N (2 * NfPairs) β κ) (hκ_pos : 0 < κ) (R n : ℕ) :
    (N : ℝ) ^ 2 * Real.exp (-2 * (-Real.log (Real.sqrt 2 * κ)) * ((2 * n + 1 : ℕ) : ℝ)) ≤
      (qcdTwoMesonStaticLightBulk N NfPairs β κ R n).re := by
  have hκ_small : (2 : ℝ) ^ 53 * κ ≤ 1 / 2 := by simpa [abs_of_pos hκ_pos] using hW.2.2.2.1
  have h0_bounds : 2 * (N : ℝ) ^ 2 * κ ^ 2 ≤ (qcdTwoMesonStaticLightBulk N NfPairs β κ R 0).re ∧
      (qcdTwoMesonStaticLightBulk N NfPairs β κ R 0).re ≤ 7 * (N : ℝ) ^ 2 * κ ^ 2 := by
    have hT := Complex.continuous_re.continuousAt.tendsto.comp (tendsto_qcdTwoMesonTrunc_bulk N NfPairs hW R 0 0).1
    have hpt : ∀ M ≥ 2, ∀ U, 2 * (N : ℝ) ^ 2 * κ ^ 2 ≤ ((twoMesonTruncObs N κ R 0 1 M).1 U).re ∧ ((twoMesonTruncObs N κ R 0 1 M).1 U).re ≤ 7 * (N : ℝ) ^ 2 * κ ^ 2 := fun M hM U => by
      have hd : ∀ x, ‖staticLightTrunc N κ x 1 M U - ((2 * (N : ℝ) * κ : ℝ) : ℂ)‖ ≤ (1 / 2) * (N : ℝ) * κ := fun x => by
        have h1 := norm_staticLightTrunc_sub_lead_le N hW.2.2.1 x (len := 1) (M := M) (by omega) U
        rw [show (N : ℂ) * ((2 * κ : ℝ) : ℂ) ^ 1 = ((2 * (N : ℝ) * κ : ℝ) : ℂ) by push_cast; ring, abs_of_pos hκ_pos] at h1
        have h2 : 2 * (16 : ℝ) ^ 2 * κ ≤ 1 / 2 := by nlinarith
        calc _ ≤ 2 * (N : ℝ) * (16 * κ) ^ 2 := h1
          _ = (2 * (16 : ℝ) ^ 2 * κ) * ((N : ℝ) * κ) := by ring
          _ ≤ (1 / 2) * ((N : ℝ) * κ) := mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = (1 / 2) * (N : ℝ) * κ := by ring
      have hcomp : ∀ x, (3 / 2) * (N : ℝ) * κ ≤ (staticLightTrunc N κ x 1 M U).re ∧ |(staticLightTrunc N κ x 1 M U).im| ≤ (1 / 2) * (N : ℝ) * κ ∧ ‖staticLightTrunc N κ x 1 M U‖ ≤ (5 / 2) * (N : ℝ) * κ := fun x => by
        have h := hd x
        have hre : |(staticLightTrunc N κ x 1 M U).re - 2 * (N : ℝ) * κ| ≤ (1 / 2) * (N : ℝ) * κ :=
          le_trans (by simpa using Complex.abs_re_le_norm (staticLightTrunc N κ x 1 M U - ((2 * (N : ℝ) * κ : ℝ) : ℂ))) h
        have him : |(staticLightTrunc N κ x 1 M U).im| ≤ (1 / 2) * (N : ℝ) * κ :=
          le_trans (by simpa using Complex.abs_im_le_norm (staticLightTrunc N κ x 1 M U - ((2 * (N : ℝ) * κ : ℝ) : ℂ))) h
        have hnm : ‖staticLightTrunc N κ x 1 M U‖ ≤ (5 / 2) * (N : ℝ) * κ := by
          have := norm_add_le (staticLightTrunc N κ x 1 M U - ((2 * (N : ℝ) * κ : ℝ) : ℂ)) ((2 * (N : ℝ) * κ : ℝ) : ℂ)
          rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this; linarith
        exact ⟨by linarith [(abs_le.mp hre).1], him, hnm⟩
      obtain ⟨hr0, hi0, hn0⟩ := hcomp (mesonAnchor 0 0); obtain ⟨hrR, hiR, hnR⟩ := hcomp (mesonAnchor R 0)
      change _ ≤ (star (staticLightTrunc N κ (mesonAnchor 0 0) 1 M U) * staticLightTrunc N κ (mesonAnchor R 0) 1 M U).re ∧
        (star (staticLightTrunc N κ (mesonAnchor 0 0) 1 M U) * staticLightTrunc N κ (mesonAnchor R 0) 1 M U).re ≤ _
      constructor
      · have hre_eq : (star (staticLightTrunc N κ (mesonAnchor 0 0) 1 M U) * staticLightTrunc N κ (mesonAnchor R 0) 1 M U).re =
            (staticLightTrunc N κ (mesonAnchor 0 0) 1 M U).re * (staticLightTrunc N κ (mesonAnchor R 0) 1 M U).re +
            (staticLightTrunc N κ (mesonAnchor 0 0) 1 M U).im * (staticLightTrunc N κ (mesonAnchor R 0) 1 M U).im := by simp [Complex.mul_re]
        rw [hre_eq]
        have habs : |((staticLightTrunc N κ (mesonAnchor 0 0) 1 M U).im) * ((staticLightTrunc N κ (mesonAnchor R 0) 1 M U).im)| ≤ ((1 / 2) * (N : ℝ) * κ) ^ 2 := by
          rw [abs_mul, sq]; exact mul_le_mul hi0 hiR (abs_nonneg _) (by positivity)
        nlinarith [(abs_le.mp habs).1, mul_le_mul hr0 hrR (by positivity) (le_trans (by positivity) hr0)]
      · have hle : (star (staticLightTrunc N κ (mesonAnchor 0 0) 1 M U) * staticLightTrunc N κ (mesonAnchor R 0) 1 M U).re ≤ ‖staticLightTrunc N κ (mesonAnchor 0 0) 1 M U‖ * ‖staticLightTrunc N κ (mesonAnchor R 0) 1 M U‖ := by
          rw [← norm_star, ← norm_mul]; exact Complex.re_le_norm _
        exact hle.trans (by nlinarith [mul_le_mul hn0 hnR (norm_nonneg _) (by positivity)])
    exact ⟨ge_of_tendsto hT (Filter.eventually_atTop.mpr ⟨2, fun M hM => (qcdBulkExpect_re_bounds N NfPairs hW _ (hpt M hM)).1⟩),
      le_of_tendsto hT (Filter.eventually_atTop.mpr ⟨2, fun M hM => (qcdBulkExpect_re_bounds N NfPairs hW _ (hpt M hM)).2⟩)⟩
  have h1_lower : 48 * (N : ℝ) ^ 2 * κ ^ 6 ≤ (qcdTwoMesonStaticLightBulk N NfPairs β κ R 1).re := by
    have hT := Complex.continuous_re.continuousAt.tendsto.comp (tendsto_qcdTwoMesonTrunc_bulk N NfPairs hW R 0 1).1
    have hpt : ∀ M ≥ 4, ∀ U, 48 * (N : ℝ) ^ 2 * κ ^ 6 ≤ ((twoMesonTruncObs N κ R 0 3 M).1 U).re := fun M hM U => by
      have hd : ∀ x, ‖staticLightTrunc N κ x 3 M U - ((8 * (N : ℝ) * κ ^ 3 : ℝ) : ℂ)‖ ≤ (N : ℝ) * κ ^ 3 := fun x => by
        have h1 := norm_staticLightTrunc_sub_lead_le N hW.2.2.1 x (len := 3) (M := M) (by omega) U
        rw [show (N : ℂ) * ((2 * κ : ℝ) : ℂ) ^ 3 = ((8 * (N : ℝ) * κ ^ 3 : ℝ) : ℂ) by push_cast; ring, abs_of_pos hκ_pos] at h1
        have h2 : 2 * (16 : ℝ) ^ 4 * κ ≤ 1 := by nlinarith
        calc _ ≤ 2 * (N : ℝ) * (16 * κ) ^ 4 := h1
          _ = (2 * (16 : ℝ) ^ 4 * κ) * ((N : ℝ) * κ ^ 3) := by ring
          _ ≤ 1 * ((N : ℝ) * κ ^ 3) := mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = (N : ℝ) * κ ^ 3 := one_mul _
      have hcomp : ∀ x, 7 * (N : ℝ) * κ ^ 3 ≤ (staticLightTrunc N κ x 3 M U).re ∧ |(staticLightTrunc N κ x 3 M U).im| ≤ (N : ℝ) * κ ^ 3 := fun x => by
        have h := hd x
        have hre : |(staticLightTrunc N κ x 3 M U).re - 8 * (N : ℝ) * κ ^ 3| ≤ (N : ℝ) * κ ^ 3 :=
          le_trans (by simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm (staticLightTrunc N κ x 3 M U - ((8 * (N : ℝ) * κ ^ 3 : ℝ) : ℂ))) h
        have him : |(staticLightTrunc N κ x 3 M U).im| ≤ (N : ℝ) * κ ^ 3 :=
          le_trans (by simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using Complex.abs_im_le_norm (staticLightTrunc N κ x 3 M U - ((8 * (N : ℝ) * κ ^ 3 : ℝ) : ℂ))) h
        exact ⟨by linarith [(abs_le.mp hre).1], him⟩
      obtain ⟨hr0, hi0⟩ := hcomp (mesonAnchor 0 0); obtain ⟨hrR, hiR⟩ := hcomp (mesonAnchor R 0)
      change _ ≤ (star (staticLightTrunc N κ (mesonAnchor 0 0) 3 M U) * staticLightTrunc N κ (mesonAnchor R 0) 3 M U).re
      have hre_eq : (star (staticLightTrunc N κ (mesonAnchor 0 0) 3 M U) * staticLightTrunc N κ (mesonAnchor R 0) 3 M U).re =
          (staticLightTrunc N κ (mesonAnchor 0 0) 3 M U).re * (staticLightTrunc N κ (mesonAnchor R 0) 3 M U).re +
          (staticLightTrunc N κ (mesonAnchor 0 0) 3 M U).im * (staticLightTrunc N κ (mesonAnchor R 0) 3 M U).im := by simp [Complex.mul_re]
      rw [hre_eq]
      have habs : |(staticLightTrunc N κ (mesonAnchor 0 0) 3 M U).im * (staticLightTrunc N κ (mesonAnchor R 0) 3 M U).im| ≤ ((N : ℝ) * κ ^ 3) ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul hi0 hiR (abs_nonneg _) (by positivity)
      nlinarith [(abs_le.mp habs).1, mul_le_mul hr0 hrR (by positivity) (le_trans (by positivity) hr0)]
    exact ge_of_tendsto hT (Filter.eventually_atTop.mpr ⟨4, fun M hM => (qcdBulkExpect_re_bounds N NfPairs hW _ (fun U => ⟨hpt M hM U, (Complex.re_le_norm _).trans ((twoMesonTruncObs N κ R 0 3 M).norm_le_bound U)⟩)).1⟩)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hf0_pos : 0 < (qcdTwoMesonStaticLightBulk N NfPairs β κ R 0).re := lt_of_lt_of_le (by positivity) h0_bounds.1
  have hf1_pos : 0 < (qcdTwoMesonStaticLightBulk N NfPairs β κ R 1).re := lt_of_lt_of_le (by positivity) h1_lower
  have hratio : 4 * κ ^ 4 ≤ (qcdTwoMesonStaticLightBulk N NfPairs β κ R 1).re / (qcdTwoMesonStaticLightBulk N NfPairs β κ R 0).re := by
    rw [le_div_iff₀ hf0_pos]; nlinarith [h0_bounds.2, h1_lower]
  have hconv := (qcdTwoMesonStaticLightBulk_os_log_convex N NfPairs hNf hW hκ_pos.le R).2
  have hpow := os_log_convex_lower hf0_pos hf1_pos hconv n
  have hexp : (N : ℝ) ^ 2 * Real.exp (-2 * (-Real.log (Real.sqrt 2 * κ)) * ((2 * n + 1 : ℕ) : ℝ)) = 2 * (N : ℝ) ^ 2 * κ ^ 2 * (4 * κ ^ 4) ^ n := by
    have hsq : (Real.sqrt 2 * κ) ^ 2 = 2 * κ ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
    rw [show -2 * (-Real.log (Real.sqrt 2 * κ)) * ((2 * n + 1 : ℕ) : ℝ) = ((2 * (2 * n + 1) : ℕ) : ℝ) * Real.log (Real.sqrt 2 * κ) by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log (by positivity : 0 < Real.sqrt 2 * κ), pow_mul, hsq, pow_succ (2 * κ ^ 2) (2 * n), pow_mul, show (2 * κ ^ 2) ^ 2 = 4 * κ ^ 4 by ring]
    ring
  calc (N : ℝ) ^ 2 * Real.exp (-2 * (-Real.log (Real.sqrt 2 * κ)) * ((2 * n + 1 : ℕ) : ℝ))
      = 2 * (N : ℝ) ^ 2 * κ ^ 2 * (4 * κ ^ 4) ^ n := hexp
    _ ≤ (qcdTwoMesonStaticLightBulk N NfPairs β κ R 0).re * ((qcdTwoMesonStaticLightBulk N NfPairs β κ R 1).re / (qcdTwoMesonStaticLightBulk N NfPairs β κ R 0).re) ^ n :=
        mul_le_mul h0_bounds.1 (pow_le_pow_left₀ (by positivity) hratio n) (by positivity) hf0_pos.le
    _ ≤ (qcdTwoMesonStaticLightBulk N NfPairs β κ R n).re := hpow

end FixedCouplingLowerBound

/-! ### 4. Fixed-Coupling Contrast Against Pure-Gauge Area Law, `SU(3)` Benchmark & Master Theorem -/

section MasterStringBreaking

/-- Every positive `β` in `InCoupledQCDWindow` automatically lies in the pure-gauge strong-coupling
area-law window `InStrongCouplingWindow β`. -/
theorem inStrongCouplingWindow_of_inCoupledQCDWindow {N Nf : ℕ} {β κ : ℝ}
    (hW : InCoupledQCDWindow N Nf β κ) (hβ_pos : 0 < β) : InStrongCouplingWindow β := by
  refine ⟨hβ_pos, ?_⟩
  have he5 : Real.exp 5 ≤ (4 : ℝ) ^ 5 := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_nonneg 1) exp_one_le_four 5
  have he2β : 0 ≤ Real.exp (2 * β) - 1 := by linarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ 2 * β)]
  unfold suNCoupledDecayBase
  have h1 : (2 : ℝ) ^ 45 * Real.exp 5 ≤ 6 * ((2 : ℝ) ^ 32) ^ 4 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_right h1 he2β
  linarith [hW.2.1]

/-- **Fixed-Coupling Dynamical-Quark String Breaking Master Theorem in 4D `SU(N)` Lattice QCD:**
For ALL `N ≥ 2` (including `SU(3)`) and ALL `N_f = 2 * NfPairs ≥ 2`, there exists a SINGLE FIXED
coupling pair `(β, κ)` in `InCoupledQCDWindow N (2 * NfPairs) β κ ∩ InStrongCouplingWindow β` and
strictly positive `R, n`-independent constants `c₀, M_HL > 0` and breaking threshold `R_c : ℕ`
such that for ALL spatial separations `R ≥ R_c` and ALL odd Euclidean times `T = 2 * n + 1`:
1. The infinite-volume two-meson broken-string correlator obeys the `R`-independent lower bound
   `c₀ * exp (-2 * M_HL * (2 * n + 1)) ≤ (qcdTwoMesonStaticLightBulk N NfPairs β κ R n).re`;
2. At the EXACT SAME FIXED `β`, the pure-gauge `SU(N)` Wilson loop obeys the volume-uniform area law
   `‖wilsonExpect4D N L R (2 * n + 1) ... β‖ ≤ exp (-suNCoupledStringTension β * (R * (2 * n + 1)))`;
3. For ALL `R ≥ R_c`, ALL `n : ℕ`, and ALL 4D boxes `L` containing the `R × (2 * n + 1)` loop,
   the dynamical-quark broken-string correlator STRICTLY EXCEEDS the pure-gauge Wilson-loop bound. -/
theorem qcd_4d_fixed_coupling_string_breaking_master (N NfPairs : ℕ) (hN : 2 ≤ N) (hNf : 1 ≤ NfPairs) :
    ∃ β κ c₀ M_HL : ℝ, ∃ R_c : ℕ,
      0 < β ∧ 0 < κ ∧ 0 < c₀ ∧ 0 < M_HL ∧
      InCoupledQCDWindow N (2 * NfPairs) β κ ∧ InStrongCouplingWindow β ∧
      (∀ (R n : ℕ), c₀ * Real.exp (-2 * M_HL * ((2 * n + 1 : ℕ) : ℝ)) ≤
        (qcdTwoMesonStaticLightBulk N NfPairs β κ R n).re) ∧
      (∀ (L : Fin 4 → ℕ) (R n : ℕ), 1 ≤ R → ∀ (hR : R ≤ L 0) (hT : 2 * n + 1 ≤ L 3)
        (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)),
        ‖wilsonExpect4D N L R (2 * n + 1) hR hT y₀ z₀ β‖ ≤
          Real.exp (-suNCoupledStringTension β * ((R * (2 * n + 1) : ℕ) : ℝ))) ∧
      (∀ (L : Fin 4 → ℕ) (R n : ℕ), R_c ≤ R → ∀ (hR : R ≤ L 0) (hT : 2 * n + 1 ≤ L 3)
        (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)),
        ‖wilsonExpect4D N L R (2 * n + 1) hR hT y₀ z₀ β‖ <
          (qcdTwoMesonStaticLightBulk N NfPairs β κ R n).re) := by
  obtain ⟨β, κ, hβ_pos, hκ_pos, hW⟩ := exists_inCoupledQCDWindow N (2 * NfPairs)
  have hStr := inStrongCouplingWindow_of_inCoupledQCDWindow hW hβ_pos
  have hσ_pos := suNCoupledStringTension_pos hStr
  let c₀ : ℝ := (N : ℝ) ^ 2
  let M_HL : ℝ := -Real.log (Real.sqrt 2 * κ)
  have hM_pos : 0 < M_HL := by
    have hlt : Real.sqrt 2 * κ < 1 := by nlinarith [Real.sqrt_le_iff.mpr ⟨by norm_num, (by norm_num : (2 : ℝ) ≤ 2 ^ 2)⟩, hW.2.2.1, abs_of_pos hκ_pos]
    unfold M_HL; linarith [Real.log_neg (by positivity) hlt]
  let R_c : ℕ := Nat.floor (2 * M_HL / suNCoupledStringTension β) + 1
  have hRc_pos : 1 ≤ R_c := Nat.succ_le_succ (Nat.zero_le _)
  refine ⟨β, κ, c₀, M_HL, R_c, hβ_pos, hκ_pos, by positivity, hM_pos, hW, hStr, ?_, ?_, ?_⟩
  · intro R n; exact qcdTwoMesonStaticLightBulk_exp_lower hN hNf hW hκ_pos R n
  · intro L R n hR1 hR hT y₀ z₀
    exact wilsonExpect4D_area_law_uniform hN hStr L R (2 * n + 1) hR1 (by omega) hR hT y₀ z₀
  · intro L R n hRc hR hT y₀ z₀
    have hR1 : 1 ≤ R := hRc_pos.trans hRc
    have hPG := wilsonExpect4D_area_law_uniform hN hStr L R (2 * n + 1) hR1 (by omega) hR hT y₀ z₀
    have hQCD := qcdTwoMesonStaticLightBulk_exp_lower hN hNf hW hκ_pos R n
    have hRc_gt : 2 * M_HL / suNCoupledStringTension β < (R : ℝ) := by
      have h1 : 2 * M_HL / suNCoupledStringTension β < (R_c : ℝ) := by simp only [R_c, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
      exact lt_of_lt_of_le h1 (by exact_mod_cast hRc)
    have hRσ : 2 * M_HL < suNCoupledStringTension β * (R : ℝ) := by rw [div_lt_iff₀ hσ_pos] at hRc_gt; linarith
    have hTpos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
    have hexp_lt : Real.exp (-suNCoupledStringTension β * ((R * (2 * n + 1) : ℕ) : ℝ)) < Real.exp (-2 * M_HL * ((2 * n + 1 : ℕ) : ℝ)) := by
      apply Real.exp_lt_exp.mpr; push_cast; nlinarith
    have hc0_ge : (1 : ℝ) ≤ c₀ := by dsimp only [c₀]; have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
                                     nlinarith
    have hmul_le : Real.exp (-2 * M_HL * ((2 * n + 1 : ℕ) : ℝ)) ≤ c₀ * Real.exp (-2 * M_HL * ((2 * n + 1 : ℕ) : ℝ)) :=
      le_mul_of_one_le_left (Real.exp_nonneg _) hc0_ge
    exact lt_of_le_of_lt hPG (lt_of_lt_of_le (lt_of_lt_of_le hexp_lt hmul_le) hQCD)

/-- **Physical `SU(3)`, `N_f = 2` Fixed-Coupling String Breaking Benchmark.** -/
theorem su3_nf2_fixed_coupling_string_breaking_benchmark :
    ∃ β κ c₀ M_HL : ℝ, ∃ R_c : ℕ,
      0 < β ∧ 0 < κ ∧ 0 < c₀ ∧ 0 < M_HL ∧
      InCoupledQCDWindow 3 2 β κ ∧ InStrongCouplingWindow β ∧
      (∀ (R n : ℕ), c₀ * Real.exp (-2 * M_HL * ((2 * n + 1 : ℕ) : ℝ)) ≤
        (qcdTwoMesonStaticLightBulk 3 1 β κ R n).re) ∧
      (∀ (L : Fin 4 → ℕ) (R n : ℕ), R_c ≤ R → ∀ (hR : R ≤ L 0) (hT : 2 * n + 1 ≤ L 3)
        (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)),
        ‖wilsonExpect4D 3 L R (2 * n + 1) hR hT y₀ z₀ β‖ <
          (qcdTwoMesonStaticLightBulk 3 1 β κ R n).re) := by
  obtain ⟨β, κ, c₀, M_HL, R_c, h1, h2, h3, h4, h5, h6, h7, _, h9⟩ :=
    qcd_4d_fixed_coupling_string_breaking_master 3 1 (by omega) (by omega)
  exact ⟨β, κ, c₀, M_HL, R_c, h1, h2, h3, h4, h5, h6, h7, h9⟩

end MasterStringBreaking

end
end EverythingIsALie.LatticeGauge.WilsonFermions4D
