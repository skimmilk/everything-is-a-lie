/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Continuum.SUNCharQuadraticApprox

/-!
# Exact All-`N`, All-Representation `β → ∞` Plaquette Character Asymptotics for 2D `SU(N)` Yang–Mills

For every `N ≥ 2` and every irreducible representation `lam : SUNDomPart N`:

1. **Normalized Plaquette Character Ratio (`suNPlaqCharRatio`, `suNPlaqCharRatioReal`):**
   defines the normalized Wilson plaquette character coefficient, proves it is purely real by Haar
   inversion invariance, identifies it with `irrepEigenvalue`, establishes `|ratio| ≤ 1` (and
   strict contraction `≤ 1 - exp(-2 β)` for `lam ≠ 0`), and verifies exact matches at the trivial
   (`lam = 0`, ratio `1`) and fundamental (`lam = fundDomPart`, ratio `fundEigenvalue`) sectors.
2. **Exact `β → ∞` Continuum Asymptotics (`tendsto_suN_plaqCharRatio_asymp`,
   `tendsto_suN_plaqCharRatio_pow_exp`):**
   combines `suN_char_re_quadratic_approx` with exponential Boltzmann tail suppression and
   `tendsto_suN_fundEigenvalue_asymp` to prove
   `(β / N) * (1 - suNPlaqCharRatioReal N hN lam β) → suNCasimir N lam.val` as `β → ∞`, and
   `(suNPlaqCharRatioReal N hN lam (N * P / A)) ^ P → exp(-A * suNCasimir N lam.val)` as `P → ∞`.
-/

namespace EverythingIsALie.YangMills2D.SUN
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open scoped BigOperators Matrix Real ENNReal
open MeasureTheory Filter Topology
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SUND4 EverythingIsALie.LatticeGauge.SUNTemporal
open EverythingIsALie.YangMills2D.GrossWittenWadia

noncomputable section

/-! ### 1. Normalized Plaquette Character Ratio, Reality, and Exact Bounds -/

/-- Normalized single-plaquette Wilson character ratio for any irreducible `SU(N)` representation `lam`. -/
def suNPlaqCharRatio (N : ℕ) (hN : 2 ≤ N) (lam : SUNDomPart N) (β : ℝ) : ℂ :=
  (1 / ((suNWeylDimReal N lam.val : ℂ) * (linkPartition N β : ℂ))) *
    ∫ U : CompactSU N,
      (Real.exp ((β / (N : ℝ)) * (U.1.trace).re) : ℂ) *
        star ((suNYM2DSystem N hN).char lam U) ∂(suNHaarMeasure N)

/-- Real form of `suNPlaqCharRatio`. -/
def suNPlaqCharRatioReal (N : ℕ) (hN : 2 ≤ N) (lam : SUNDomPart N) (β : ℝ) : ℝ :=
  (1 / (suNWeylDimReal N lam.val * linkPartition N β)) *
    ∫ U : CompactSU N,
      Real.exp ((β / (N : ℝ)) * (U.1.trace).re) *
        ((suNYM2DSystem N hN).char lam U).re ∂(suNHaarMeasure N)

private lemma linkWeight_eq_exp_reTr (N : ℕ) (β : ℝ) (U : CompactSU N) :
    linkWeight N β U = Real.exp ((β / (N : ℝ)) * (U.1.trace).re) := rfl

private lemma integral_exp_star_char_eq_char {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N) (β : ℝ) :
    ∫ U : CompactSU N,
        (Real.exp ((β / (N : ℝ)) * (U.1.trace).re) : ℂ) *
          star ((suNYM2DSystem N hN).char lam U) ∂(suNHaarMeasure N) =
      ∫ U : CompactSU N,
        (Real.exp ((β / (N : ℝ)) * (U.1.trace).re) : ℂ) *
          (suNYM2DSystem N hN).char lam U ∂(suNHaarMeasure N) := by
  have hmp : MeasurePreserving (MeasurableEquiv.inv (CompactSU N)) (suNHaarMeasure N) (suNHaarMeasure N) :=
    measurePreserving_inv_suN N
  rw [← hmp.integral_comp' (g := fun U : CompactSU N =>
    (Real.exp ((β / (N : ℝ)) * (U.1.trace).re) : ℂ) * (suNYM2DSystem N hN).char lam U)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  have htr : (U⁻¹.1.trace).re = (U.1.trace).re := by
    have h := linkWeight_inv N 1 U; unfold linkWeight suNReTr at h
    exact mul_left_cancel₀ (one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))) (Real.exp_injective h)
  simp only [MeasurableEquiv.inv_apply, htr, (suNYM2DSystem N hN).char_inv]

/-- `suNPlaqCharRatio` is purely real and equals `suNPlaqCharRatioReal` for all `N ≥ 2`, `lam`, `β`. -/
theorem suNPlaqCharRatio_eq_ofReal {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N) (β : ℝ) :
    suNPlaqCharRatio N hN lam β = (suNPlaqCharRatioReal N hN lam β : ℂ) := by
  unfold suNPlaqCharRatio suNPlaqCharRatioReal
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul]
  congr 1
  have hconj : starRingEnd ℂ
      (∫ U : CompactSU N, (Real.exp ((β / (N : ℝ)) * (U.1.trace).re) : ℂ) *
        star ((suNYM2DSystem N hN).char lam U) ∂(suNHaarMeasure N)) =
      ∫ U : CompactSU N, (Real.exp ((β / (N : ℝ)) * (U.1.trace).re) : ℂ) *
        star ((suNYM2DSystem N hN).char lam U) ∂(suNHaarMeasure N) := by
    rw [← integral_conj]
    have heq : (fun U : CompactSU N => starRingEnd ℂ
        ((Real.exp ((β / (N : ℝ)) * (U.1.trace).re) : ℂ) * star ((suNYM2DSystem N hN).char lam U))) =
        fun U => (Real.exp ((β / (N : ℝ)) * (U.1.trace).re) : ℂ) * (suNYM2DSystem N hN).char lam U :=
      funext fun U => by rw [map_mul, Complex.conj_ofReal, Complex.star_def, starRingEnd_self_apply]
    rw [heq, integral_exp_star_char_eq_char hN lam β]
  have him : (∫ U : CompactSU N, (Real.exp ((β / (N : ℝ)) * (U.1.trace).re) : ℂ) *
      star ((suNYM2DSystem N hN).char lam U) ∂(suNHaarMeasure N)).im = 0 := by
    have h := congrArg Complex.im hconj; simp only [Complex.conj_im] at h; linarith
  have hre : (∫ U : CompactSU N, (Real.exp ((β / (N : ℝ)) * (U.1.trace).re) : ℂ) *
      star ((suNYM2DSystem N hN).char lam U) ∂(suNHaarMeasure N)).re =
      ∫ U : CompactSU N, Real.exp ((β / (N : ℝ)) * (U.1.trace).re) *
        ((suNYM2DSystem N hN).char lam U).re ∂(suNHaarMeasure N) := by
    have hint : Integrable (fun U : CompactSU N =>
        (Real.exp ((β / (N : ℝ)) * (U.1.trace).re) : ℂ) *
          star ((suNYM2DSystem N hN).char lam U)) (suNHaarMeasure N) :=
      ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (suNReTr_continuous N)))).mul
        (continuous_star.comp ((suNYM2DSystem N hN).char_cont lam))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have h := Complex.reCLM.integral_comp_comm hint
    change ∫ U, ((Real.exp ((β / (N : ℝ)) * (U.1.trace).re) : ℂ) *
        star ((suNYM2DSystem N hN).char lam U)).re ∂(suNHaarMeasure N) =
      (∫ U, (Real.exp ((β / (N : ℝ)) * (U.1.trace).re) : ℂ) *
        star ((suNYM2DSystem N hN).char lam U) ∂(suNHaarMeasure N)).re at h
    rw [← h]; exact integral_congr_ae (Filter.Eventually.of_forall fun U => by
      dsimp only
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.star_def, Complex.conj_re])
  exact Complex.ext (by rw [Complex.ofReal_re, hre]) (by rw [Complex.ofReal_im, him])

/-- Exact identification of `suNPlaqCharRatio` with `irrepEigenvalue`. -/
theorem suNPlaqCharRatio_eq_irrepEigenvalue {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N) (β : ℝ) :
    suNPlaqCharRatio N hN lam β = irrepEigenvalue hN lam.val (lam.dom hN) β := by
  unfold suNPlaqCharRatio irrepEigenvalue
  rw [integral_exp_star_char_eq_char hN lam β]
  have hdim : (Module.finrank ℂ (SUNIrrepSpace N lam.val) : ℂ) = (suNWeylDimReal N lam.val : ℂ) := by
    rw [← Complex.ofReal_natCast, finrank_suNIrrepSpace_eq_suNWeylDimReal hN lam.val (lam.dom hN)]
  have hker (W : CompactSU N) :
      (linkKernel N β 1 W : ℂ) * suNSchurClassFn N hN lam.val W =
        (linkPartition N β : ℂ)⁻¹ *
          ((Real.exp ((β / (N : ℝ)) * (W.1.trace).re) : ℂ) * (suNYM2DSystem N hN).char lam W) := by
    rw [suNSchurClassFn_eq_irrep_char hN lam.val (lam.dom hN) W]
    have hk : linkKernel N β 1 W = Real.exp ((β / (N : ℝ)) * (W.1.trace).re) / linkPartition N β := by
      unfold linkKernel; rw [one_mul, linkWeight_inv]; rfl
    rw [hk, Complex.ofReal_div]; change _ = _ * (_ * LinearMap.trace ℂ _ _); ring
  simp_rw [hker, integral_const_mul, hdim]; ring

/-- Universal bound `|suNPlaqCharRatioReal N hN lam β| ≤ 1` for all `N ≥ 2`, `lam`, `β`. -/
theorem abs_suNPlaqCharRatioReal_le_one {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N) (β : ℝ) :
    |suNPlaqCharRatioReal N hN lam β| ≤ 1 := by
  have hd_pos : 0 < suNWeylDimReal N lam.val := suNWeylDimReal_pos lam.antitone
  have hZ_pos : 0 < linkPartition N β := linkPartition_pos N β
  have hcont_w : Continuous (fun U : CompactSU N => Real.exp ((β / (N : ℝ)) * (U.1.trace).re)) :=
    Real.continuous_exp.comp (continuous_const.mul (suNReTr_continuous N))
  have hint : Integrable (fun U : CompactSU N =>
      Real.exp ((β / (N : ℝ)) * (U.1.trace).re) * ((suNYM2DSystem N hN).char lam U).re) (suNHaarMeasure N) :=
    (hcont_w.mul (Complex.continuous_re.comp ((suNYM2DSystem N hN).char_cont lam))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hbound : ‖∫ U : CompactSU N, Real.exp ((β / (N : ℝ)) * (U.1.trace).re) *
      ((suNYM2DSystem N hN).char lam U).re ∂(suNHaarMeasure N)‖ ≤
      suNWeylDimReal N lam.val * linkPartition N β := by
    calc ‖∫ U : CompactSU N, Real.exp ((β / (N : ℝ)) * (U.1.trace).re) *
            ((suNYM2DSystem N hN).char lam U).re ∂(suNHaarMeasure N)‖
        ≤ ∫ U : CompactSU N, ‖Real.exp ((β / (N : ℝ)) * (U.1.trace).re) *
            ((suNYM2DSystem N hN).char lam U).re‖ ∂(suNHaarMeasure N) := norm_integral_le_integral_norm _
      _ ≤ ∫ U : CompactSU N, suNWeylDimReal N lam.val *
            Real.exp ((β / (N : ℝ)) * (U.1.trace).re) ∂(suNHaarMeasure N) := by
          refine integral_mono hint.norm
            ((hcont_w.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _) fun U => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hch : |((suNYM2DSystem N hN).char lam U).re| ≤ suNWeylDimReal N lam.val := by
            rw [← suNYM2DSystem_dim_cast hN lam]
            exact (Complex.abs_re_le_norm _).trans ((suNYM2DSystem N hN).char_norm_le lam U)
          exact (mul_le_mul_of_nonneg_left hch (Real.exp_pos _).le).trans_eq (mul_comm _ _)
      _ = suNWeylDimReal N lam.val * linkPartition N β := by rw [integral_const_mul]; rfl
  rw [suNPlaqCharRatioReal, abs_mul, abs_of_pos (one_div_pos.mpr (mul_pos hd_pos hZ_pos)), ← Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq
    (one_div_mul_cancel (mul_ne_zero hd_pos.ne' hZ_pos.ne'))

theorem norm_suNPlaqCharRatio_le_one {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N) (β : ℝ) :
    ‖suNPlaqCharRatio N hN lam β‖ ≤ 1 := by
  rw [suNPlaqCharRatio_eq_ofReal, Complex.norm_real, Real.norm_eq_abs]
  exact abs_suNPlaqCharRatioReal_le_one hN lam β

/-- Strict contraction `|suNPlaqCharRatioReal N hN lam β| ≤ 1 - exp(-2 β)` for nontrivial `lam ≠ 0`. -/
theorem abs_suNPlaqCharRatioReal_le_contraction {N : ℕ} (hN : 2 ≤ N) {lam : SUNDomPart N}
    (hne : lam ≠ 0) {β : ℝ} (hβ : 0 ≤ β) :
    |suNPlaqCharRatioReal N hN lam β| ≤ 1 - Real.exp (-2 * β) := by
  have h := norm_irrepEigenvalue_le hN (lam.dom hN) (fun hv => hne (SUNDomPart.ext hv)) hβ
  rwa [← suNPlaqCharRatio_eq_irrepEigenvalue hN lam β, suNPlaqCharRatio_eq_ofReal,
    Complex.norm_real, Real.norm_eq_abs] at h

/-- Trivial representation check: `suNPlaqCharRatioReal N hN 0 β = 1`. -/
theorem suNPlaqCharRatioReal_zero {N : ℕ} (hN : 2 ≤ N) (β : ℝ) :
    suNPlaqCharRatioReal N hN 0 β = 1 := by
  have hch0 (U : CompactSU N) : ((suNYM2DSystem N hN).char 0 U).re = 1 := by
    have h1 : (suNYM2DSystem N hN).char 0 U = 1 := by
      change LinearMap.trace ℂ _ (suNGroupIrrep N hN 0 _ U) = 1
      rw [← suNSchurClassFn_eq_irrep_char hN 0 ((0 : SUNDomPart N).dom hN) U]
      exact suNSchurClassFn_zero hN U
    rw [h1, Complex.one_re]
  unfold suNPlaqCharRatioReal
  simp_rw [SUNDomPart.zero_val, suNWeylDimReal_zero, one_mul, hch0, mul_one]
  exact one_div_mul_cancel (linkPartition_pos N β).ne'

/-- Fundamental representation check: `suNPlaqCharRatioReal N hN (fundDomPart hN) β = fundEigenvalue N β`. -/
theorem suNPlaqCharRatioReal_fund {N : ℕ} (hN : 2 ≤ N) (β : ℝ) :
    suNPlaqCharRatioReal N hN (fundDomPart hN) β = fundEigenvalue N β := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hZ0 : linkPartition N β ≠ 0 := (linkPartition_pos N β).ne'
  unfold suNPlaqCharRatioReal fundEigenvalue
  change (1 / (suNWeylDimReal N (fundPart N) * linkPartition N β)) *
      ∫ U : CompactSU N, Real.exp ((β / (N : ℝ)) * (U.1.trace).re) *
        ((suNYM2DSystem N hN).char (fundDomPart hN) U).re ∂(suNHaarMeasure N) = _
  rw [suNWeylDimReal_fund hN]; simp_rw [suNYM2DSystem_char_fund hN]
  have hker (W : CompactSU N) : linkKernel N β 1 W * suNReTr N W =
      (linkPartition N β)⁻¹ * (Real.exp ((β / (N : ℝ)) * (W.1.trace).re) * (W.1.trace).re) := by
    unfold linkKernel suNReTr; rw [one_mul, linkWeight_inv, linkWeight_eq_exp_reTr]; ring
  simp_rw [hker, integral_const_mul]; field_simp [hN0, hZ0]

/-! ### 2. Boltzmann Tail Suppression and Exact `β → ∞` Plaquette Character Asymptotics -/

private lemma boltzmann_tail_bound_hr {N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℝ, 0 < m ∧ ∀ {κ : ℝ}, 0 < κ →
      (∫ U : CompactSU N, Set.indicator {W : CompactSU N | ε < (N : ℝ) - (W.1.trace).re}
          (fun W => Real.exp (κ * (W.1.trace).re)) U ∂(suNHaarMeasure N)) /
        (∫ U : CompactSU N, Real.exp (κ * (U.1.trace).re) ∂(suNHaarMeasure N)) ≤
      (1 / m) * Real.exp (-(κ * ε / 2)) := by
  let B : Set (CompactSU N) := {W | (N : ℝ) - (W.1.trace).re < ε / 2}
  let A : Set (CompactSU N) := {W | ε < (N : ℝ) - (W.1.trace).re}
  have hD_cont : Continuous (fun W : CompactSU N => (N : ℝ) - (W.1.trace).re) := continuous_const.sub (suNReTr_continuous N)
  have hB_open : IsOpen B := isOpen_lt hD_cont continuous_const
  have hA_open : IsOpen A := isOpen_lt continuous_const hD_cont
  have h1_mem : (1 : CompactSU N) ∈ B := by
    change (N : ℝ) - ((1 : CompactSU N).1.trace).re < ε / 2
    rw [show ((1 : CompactSU N).1.trace).re = (N : ℝ) from suNReTr_one N]; linarith
  let m : ℝ := (suNHaarMeasure N).real B
  have hm_pos : 0 < m := by
    dsimp only [m]; rw [Measure.real_def, ENNReal.toReal_pos_iff]
    exact ⟨pos_iff_ne_zero.mpr (hB_open.measure_ne_zero (suNHaarMeasure N) ⟨1, h1_mem⟩), measure_lt_top _ B⟩
  refine ⟨m, hm_pos, fun {κ} hκ => ?_⟩
  have hint_exp : Integrable (fun W : CompactSU N => Real.exp (κ * (W.1.trace).re)) (suNHaarMeasure N) :=
    (Real.continuous_exp.comp (continuous_const.mul (suNReTr_continuous N))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hden_ge : m * Real.exp (κ * ((N : ℝ) - ε / 2)) ≤ ∫ U : CompactSU N, Real.exp (κ * (U.1.trace).re) ∂(suNHaarMeasure N) := by
    simpa [m, integral_indicator_const _ hB_open.measurableSet, smul_eq_mul] using
      integral_mono ((integrable_const (Real.exp (κ * ((N : ℝ) - ε / 2)))).indicator hB_open.measurableSet) hint_exp fun W => by
        by_cases hW : W ∈ B
        · rw [Set.indicator_of_mem hW]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by change (N : ℝ) - W.1.trace.re < ε / 2 at hW; linarith) hκ.le)
        · rw [Set.indicator_of_notMem hW]; exact (Real.exp_pos _).le
  have hnum_le : ∫ U : CompactSU N, A.indicator (fun W => Real.exp (κ * (W.1.trace).re)) U ∂(suNHaarMeasure N) ≤ Real.exp (κ * ((N : ℝ) - ε)) := by
    simpa [integral_const, probReal_univ] using
      integral_mono (hint_exp.indicator hA_open.measurableSet) (integrable_const (Real.exp (κ * ((N : ℝ) - ε)))) fun W => by
        by_cases hW : W ∈ A
        · rw [Set.indicator_of_mem hW]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by change ε < (N : ℝ) - W.1.trace.re at hW; linarith) hκ.le)
        · rw [Set.indicator_of_notMem hW]; exact (Real.exp_pos _).le
  exact (div_le_div₀ (Real.exp_nonneg _) hnum_le (mul_pos hm_pos (Real.exp_pos _)) hden_ge).trans_eq <| by
    rw [show Real.exp (κ * ((N : ℝ) - ε)) / (m * Real.exp (κ * ((N : ℝ) - ε / 2))) =
        (1 / m) * (Real.exp (κ * ((N : ℝ) - ε)) / Real.exp (κ * ((N : ℝ) - ε / 2))) by ring, ← Real.exp_sub]; congr 2; ring

private lemma tendsto_mul_exp_neg_zero_hr {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => x * Real.exp (-(c * x))) atTop (nhds 0) := by
  have hlim : Tendsto (fun x : ℝ => 2 / c ^ 2 * x⁻¹) atTop (nhds 0) := by
    have h := tendsto_inv_atTop_zero.const_mul (2 / c ^ 2); rwa [mul_zero] at h
  refine squeeze_zero' (eventually_atTop.mpr ⟨0, fun x hx => mul_nonneg hx (Real.exp_nonneg _)⟩)
    (eventually_atTop.mpr ⟨1, fun x hx => ?_⟩) hlim
  have hx0 : 0 < x := by linarith
  have hcx : 0 ≤ c * x := by positivity
  have hexp_ge : (c * x) ^ 2 / 2 ≤ Real.exp (c * x) := by
    have hsum := Real.sum_le_exp_of_nonneg hcx 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum; norm_num at hsum; linarith
  have hinv : Real.exp (-(c * x)) ≤ 2 / (c * x) ^ 2 := by
    rw [Real.exp_neg, le_div_iff₀ (sq_pos_of_pos (mul_pos hc hx0)), inv_mul_le_iff₀ (Real.exp_pos _)]; linarith
  exact (mul_le_mul_of_nonneg_left hinv hx0.le).trans_eq (by field_simp [hc.ne', hx0.ne'])

/-- **Exact All-`N`, All-Representation `β → ∞` Plaquette Character Asymptotic Limit:**
for every `N ≥ 2` and every irreducible representation `lam : SUNDomPart N`,
`(β / N) * (1 - suNPlaqCharRatioReal N hN lam β) → suNCasimir N lam.val` as `β → ∞`. -/
theorem tendsto_suN_plaqCharRatio_asymp {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N) :
    Tendsto (fun β : ℝ => (β / (N : ℝ)) * (1 - suNPlaqCharRatioReal N hN lam β))
      atTop (nhds (suNCasimir N lam.val)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set d := suNWeylDimReal N lam.val
  have hd_pos : 0 < d := suNWeylDimReal_pos lam.antitone
  set c₀ : ℝ := ((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))
  have hc₀_pos : 0 < c₀ := div_pos (by nlinarith) (by positivity)
  set q : ℝ := 2 * d * suNCasimir N lam.val / ((N : ℝ) ^ 2 - 1)
  have hq_nn : 0 ≤ q := div_nonneg (mul_nonneg (mul_nonneg zero_le_two hd_pos.le) (suNCasimir_nonneg hN lam)) (by nlinarith)
  set r_cas : ℝ := suNCasimir N lam.val / c₀
  have hq_eq : q / d = r_cas / (N : ℝ) := by
    have hden : (N : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    simp only [q, r_cas, c₀]; field_simp [hd_pos.ne', hNpos.ne', hden]
  obtain ⟨C, hC_nn, hquad⟩ := suN_char_re_quadratic_approx hN lam
  have hmain_lim : Tendsto (fun β : ℝ => r_cas * ((β / (N : ℝ)) * (1 - fundEigenvalue N β)))
      atTop (nhds (suNCasimir N lam.val)) := by
    have h := (tendsto_suN_fundEigenvalue_asymp hN).const_mul r_cas
    rwa [show r_cas * c₀ = suNCasimir N lam.val by simp only [r_cas]; field_simp [hc₀_pos.ne']] at h
  rw [Metric.tendsto_atTop]; intro δ hδ
  let C₁ : ℝ := C + 1; have hC₁_pos : 0 < C₁ := by linarith
  let ε : ℝ := min (1 / (N : ℝ) ^ 2) ((d * δ / (6 * C₁ * (N : ℝ) * (c₀ + 1))) ^ 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (sq_pos_of_pos (by positivity))
  have hε_le_N : ε ≤ 1 / (N : ℝ) ^ 2 := min_le_left _ _
  have hsqrt_ε : Real.sqrt ε ≤ d * δ / (6 * C₁ * (N : ℝ) * (c₀ + 1)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ d * δ / (6 * C₁ * (N : ℝ) * (c₀ + 1)))]
    exact Real.sqrt_le_sqrt (min_le_right _ _)
  obtain ⟨m, hm_pos, htail⟩ := boltzmann_tail_bound_hr (N := N) hε_pos
  let M_out : ℝ := 2 * d + q * (2 * (N : ℝ)); have hMout_pos : 0 < M_out := by positivity
  have htail_lim : Tendsto (fun β : ℝ => (M_out / (d * m)) * ((β / (N : ℝ)) * Real.exp (-((ε / 2) * (β / (N : ℝ))))))
      atTop (nhds 0) := by
    simpa using ((tendsto_mul_exp_neg_zero_hr (half_pos hε_pos)).comp (Tendsto.atTop_div_const hNpos tendsto_id)).const_mul (M_out / (d * m))
  obtain ⟨B₁, hB₁⟩ := (Metric.tendsto_atTop.mp hmain_lim) (δ / 3) (by linarith)
  obtain ⟨B₂, hB₂⟩ := (Metric.tendsto_atTop.mp (tendsto_suN_fundEigenvalue_asymp hN)) 1 zero_lt_one
  obtain ⟨B₃, hB₃⟩ := (Metric.tendsto_atTop.mp htail_lim) (δ / 3) (by linarith)
  refine ⟨max (max B₁ B₂) (max B₃ 1), fun β hβ => ?_⟩
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one ((le_max_right B₃ 1).trans ((le_max_right _ _).trans hβ))
  have hκ_pos : 0 < β / (N : ℝ) := div_pos hβ_pos hNpos
  set κ := β / (N : ℝ); set Z := linkPartition N β; have hZ_pos : 0 < Z := linkPartition_pos N β
  have hcont_w : Continuous (fun W : CompactSU N => Real.exp (κ * (W.1.trace).re)) :=
    Real.continuous_exp.comp (continuous_const.mul (suNReTr_continuous N))
  have hint_w : Integrable (fun W : CompactSU N => Real.exp (κ * (W.1.trace).re)) (suNHaarMeasure N) :=
    hcont_w.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_tr : Integrable (fun W : CompactSU N => Real.exp (κ * (W.1.trace).re) * (W.1.trace).re) (suNHaarMeasure N) :=
    (hcont_w.mul (suNReTr_continuous N)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_D : Integrable (fun W : CompactSU N => Real.exp (κ * (W.1.trace).re) * ((N : ℝ) - (W.1.trace).re)) (suNHaarMeasure N) :=
    (hcont_w.mul (continuous_const.sub (suNReTr_continuous N))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_ch : Integrable (fun W : CompactSU N => Real.exp (κ * (W.1.trace).re) * ((suNYM2DSystem N hN).char lam W).re) (suNHaarMeasure N) :=
    (hcont_w.mul (Complex.continuous_re.comp ((suNYM2DSystem N hN).char_cont lam))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let E : CompactSU N → ℝ := fun W => (d - ((suNYM2DSystem N hN).char lam W).re) - q * ((N : ℝ) - (W.1.trace).re)
  have hint_E : Integrable (fun W : CompactSU N => Real.exp (κ * (W.1.trace).re) * E W) (suNHaarMeasure N) :=
    ((hcont_w.mul (((continuous_const.sub (Complex.continuous_re.comp ((suNYM2DSystem N hN).char_cont lam))).sub
      (continuous_const.mul (continuous_const.sub (suNReTr_continuous N)))))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hD_int : ∫ W : CompactSU N, Real.exp (κ * (W.1.trace).re) * ((N : ℝ) - (W.1.trace).re) ∂(suNHaarMeasure N) =
      (N : ℝ) * Z * (1 - fundEigenvalue N β) := by
    have hf : fundEigenvalue N β = (1 / ((N : ℝ) * Z)) *
        ∫ W : CompactSU N, Real.exp (κ * (W.1.trace).re) * (W.1.trace).re ∂(suNHaarMeasure N) := by
      rw [← suNPlaqCharRatioReal_fund hN β]; unfold suNPlaqCharRatioReal
      change (1 / (suNWeylDimReal N (fundPart N) * Z)) *
        ∫ U : CompactSU N, Real.exp (κ * (U.1.trace).re) * ((suNYM2DSystem N hN).char (fundDomPart hN) U).re ∂(suNHaarMeasure N) = _
      rw [suNWeylDimReal_fund hN]; simp_rw [suNYM2DSystem_char_fund hN]
    rw [show (fun W : CompactSU N => Real.exp (κ * (W.1.trace).re) * ((N : ℝ) - (W.1.trace).re)) =
        fun W => (N : ℝ) * Real.exp (κ * (W.1.trace).re) - Real.exp (κ * (W.1.trace).re) * (W.1.trace).re from funext fun _ => by ring,
      integral_sub (hint_w.const_mul _) hint_tr, integral_const_mul, hf]
    change (N : ℝ) * Z - _ = _; field_simp [hNpos.ne', hZ_pos.ne']
  have hdiff_id : κ * (1 - suNPlaqCharRatioReal N hN lam β) - r_cas * (κ * (1 - fundEigenvalue N β)) =
      (κ / (d * Z)) * ∫ W : CompactSU N, Real.exp (κ * (W.1.trace).re) * E W ∂(suNHaarMeasure N) := by
    have hint_sub : Integrable (fun W : CompactSU N => d * Real.exp (κ * (W.1.trace).re) -
        Real.exp (κ * (W.1.trace).re) * ((suNYM2DSystem N hN).char lam W).re) (suNHaarMeasure N) :=
      (hint_w.const_mul d).sub hint_ch
    have hrew : (fun W : CompactSU N => Real.exp (κ * (W.1.trace).re) * E W) =
        fun W => (d * Real.exp (κ * (W.1.trace).re) - Real.exp (κ * (W.1.trace).re) * ((suNYM2DSystem N hN).char lam W).re) -
          q * (Real.exp (κ * (W.1.trace).re) * ((N : ℝ) - (W.1.trace).re)) := funext fun W => by dsimp only [E]; ring
    rw [hrew, integral_sub hint_sub (hint_D.const_mul q), integral_sub (hint_w.const_mul d) hint_ch,
      integral_const_mul, integral_const_mul, hD_int]
    have hZeq : ∫ W : CompactSU N, Real.exp (κ * (W.1.trace).re) ∂(suNHaarMeasure N) = Z := rfl
    have hcheq : ∫ W : CompactSU N, Real.exp (κ * (W.1.trace).re) * ((suNYM2DSystem N hN).char lam W).re ∂(suNHaarMeasure N) =
        d * Z * suNPlaqCharRatioReal N hN lam β := by
      set I := ∫ W : CompactSU N, Real.exp (κ * (W.1.trace).re) * ((suNYM2DSystem N hN).char lam W).re ∂(suNHaarMeasure N)
      have hsr : suNPlaqCharRatioReal N hN lam β = (1 / (d * Z)) * I := rfl
      rw [hsr]; field_simp [hd_pos.ne', hZ_pos.ne']
    rw [hZeq, hcheq, show q = d * r_cas / (N : ℝ) by field_simp [hd_pos.ne', hNpos.ne'] at hq_eq ⊢; linarith]
    field_simp [hd_pos.ne', hZ_pos.ne', hNpos.ne']
  let A : Set (CompactSU N) := {W | ε < (N : ℝ) - (W.1.trace).re}
  have hA_open : IsOpen A := isOpen_lt continuous_const (continuous_const.sub (suNReTr_continuous N))
  have hE_bound : |∫ W : CompactSU N, Real.exp (κ * (W.1.trace).re) * E W ∂(suNHaarMeasure N)| ≤
      (C * Real.sqrt ε) * ((N : ℝ) * Z * (1 - fundEigenvalue N β)) +
      M_out * ∫ U, A.indicator (fun W => Real.exp (κ * (W.1.trace).re)) U ∂(suNHaarMeasure N) := by
    calc |∫ W : CompactSU N, Real.exp (κ * (W.1.trace).re) * E W ∂(suNHaarMeasure N)|
        = ‖∫ W : CompactSU N, Real.exp (κ * (W.1.trace).re) * E W ∂(suNHaarMeasure N)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ W : CompactSU N, ‖Real.exp (κ * (W.1.trace).re) * E W‖ ∂(suNHaarMeasure N) := norm_integral_le_integral_norm _
      _ ≤ ∫ W : CompactSU N, ((C * Real.sqrt ε) * (Real.exp (κ * (W.1.trace).re) * ((N : ℝ) - (W.1.trace).re)) +
            M_out * A.indicator (fun U => Real.exp (κ * (U.1.trace).re)) W) ∂(suNHaarMeasure N) := by
          refine integral_mono hint_E.norm ((hint_D.const_mul _).add ((hint_w.indicator hA_open.measurableSet).const_mul _)) fun W => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have habs_tr : |(W.1.trace).re| ≤ (N : ℝ) := abs_suNReTr_le N W
          have hD_nn : 0 ≤ (N : ℝ) - (W.1.trace).re := by linarith [(abs_le.mp habs_tr).2]
          by_cases hW : W ∈ A
          · rw [Set.indicator_of_mem hW]
            have hE_out : |E W| ≤ M_out := by
              have hch : |((suNYM2DSystem N hN).char lam W).re| ≤ d := by
                change |((suNYM2DSystem N hN).char lam W).re| ≤ suNWeylDimReal N lam.val
                rw [← suNYM2DSystem_dim_cast hN lam]
                exact (Complex.abs_re_le_norm _).trans ((suNYM2DSystem N hN).char_norm_le lam W)
              have hD_le2N : (N : ℝ) - (W.1.trace).re ≤ 2 * (N : ℝ) := by linarith [(abs_le.mp habs_tr).1]
              calc |E W| ≤ |d - ((suNYM2DSystem N hN).char lam W).re| + |q * ((N : ℝ) - (W.1.trace).re)| := abs_sub _ _
                _ ≤ (|d| + |((suNYM2DSystem N hN).char lam W).re|) + q * ((N : ℝ) - (W.1.trace).re) := by
                    rw [abs_mul, abs_of_nonneg hq_nn, abs_of_nonneg hD_nn]; exact add_le_add (abs_sub _ _) le_rfl
                _ ≤ 2 * d + q * (2 * (N : ℝ)) := by rw [abs_of_pos hd_pos]; nlinarith
            nlinarith [Real.exp_pos (κ * (W.1.trace).re), mul_nonneg (mul_nonneg hC_nn (Real.sqrt_nonneg ε)) (mul_nonneg (Real.exp_pos (κ * (W.1.trace).re)).le hD_nn)]
          · rw [Set.indicator_of_notMem hW, mul_zero, add_zero]
            have hD_le : (N : ℝ) - (W.1.trace).re ≤ ε := not_lt.mp hW
            have hqW : |E W| ≤ C * Real.sqrt ε * ((N : ℝ) - (W.1.trace).re) :=
              (hquad W (hD_le.trans hε_le_N)).trans (by
                have h1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hD_le) hD_nn
                linarith [mul_le_mul_of_nonneg_left h1 hC_nn])
            exact (mul_le_mul_of_nonneg_left hqW (Real.exp_pos _).le).trans_eq (by ring)
      _ = (C * Real.sqrt ε) * ((N : ℝ) * Z * (1 - fundEigenvalue N β)) +
          M_out * ∫ U, A.indicator (fun W => Real.exp (κ * (W.1.trace).re)) U ∂(suNHaarMeasure N) := by
          rw [integral_add (hint_D.const_mul _) ((hint_w.indicator hA_open.measurableSet).const_mul _),
            integral_const_mul, integral_const_mul, hD_int]
  have herr_le : |κ * (1 - suNPlaqCharRatioReal N hN lam β) - r_cas * (κ * (1 - fundEigenvalue N β))| ≤
      (C * Real.sqrt ε * (N : ℝ) / d) * (κ * (1 - fundEigenvalue N β)) +
      (M_out / (d * m)) * (κ * Real.exp (-((ε / 2) * κ))) := by
    rw [hdiff_id, abs_mul, abs_of_pos (by positivity : 0 < κ / (d * Z))]
    have hmul := mul_le_mul_of_nonneg_left hE_bound (by positivity : 0 ≤ κ / (d * Z))
    have ht : (∫ U, A.indicator (fun W => Real.exp (κ * (W.1.trace).re)) U ∂(suNHaarMeasure N)) / Z ≤
        (1 / m) * Real.exp (-((ε / 2) * κ)) := by
      have h0 := htail hκ_pos
      change (∫ U, A.indicator (fun W => Real.exp (κ * (W.1.trace).re)) U ∂(suNHaarMeasure N)) / Z ≤
        (1 / m) * Real.exp (-(κ * ε / 2)) at h0
      rwa [show κ * ε / 2 = (ε / 2) * κ by ring] at h0
    have hrew : κ / (d * Z) * ((C * Real.sqrt ε) * ((N : ℝ) * Z * (1 - fundEigenvalue N β)) +
        M_out * ∫ U, A.indicator (fun W => Real.exp (κ * (W.1.trace).re)) U ∂(suNHaarMeasure N)) =
        (C * Real.sqrt ε * (N : ℝ) / d) * (κ * (1 - fundEigenvalue N β)) +
        (M_out / d) * (κ * ((∫ U, A.indicator (fun W => Real.exp (κ * (W.1.trace).re)) U ∂(suNHaarMeasure N)) / Z)) := by
      field_simp [hd_pos.ne', hZ_pos.ne']
    rw [hrew] at hmul
    have ht2 : (M_out / d) * (κ * ((∫ U, A.indicator (fun W => Real.exp (κ * (W.1.trace).re)) U ∂(suNHaarMeasure N)) / Z)) ≤
        (M_out / (d * m)) * (κ * Real.exp (-((ε / 2) * κ))) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hκ_pos.le) (by positivity : 0 ≤ M_out / d)).trans_eq (by ring)
    linarith
  have h1_lt : |r_cas * (κ * (1 - fundEigenvalue N β)) - suNCasimir N lam.val| < δ / 3 := by
    have h := hB₁ β ((le_max_left B₁ B₂).trans ((le_max_left _ _).trans hβ)); rwa [Real.dist_eq] at h
  have h2_le : κ * (1 - fundEigenvalue N β) ≤ c₀ + 1 := by
    have h := hB₂ β ((le_max_right B₁ B₂).trans ((le_max_left _ _).trans hβ)); rw [Real.dist_eq, abs_lt] at h; linarith
  have h3_lt : (M_out / (d * m)) * (κ * Real.exp (-((ε / 2) * κ))) < δ / 3 := by
    have h := hB₃ β ((le_max_left B₃ 1).trans ((le_max_right _ _).trans hβ))
    rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h
  have hterm1_le : (C * Real.sqrt ε * (N : ℝ) / d) * (κ * (1 - fundEigenvalue N β)) ≤ δ / 6 := by
    have h1m_nn : 0 ≤ κ * (1 - fundEigenvalue N β) := by
      have hb := fundEigenvalue_bounds hN hβ_pos; exact mul_nonneg hκ_pos.le (by linarith [hb.2.1, hb.2.2])
    have hC_le : C ≤ C₁ := by linarith
    calc (C * Real.sqrt ε * (N : ℝ) / d) * (κ * (1 - fundEigenvalue N β))
        ≤ (C₁ * (d * δ / (6 * C₁ * (N : ℝ) * (c₀ + 1))) * (N : ℝ) / d) * (c₀ + 1) := by gcongr
      _ = δ / 6 := by
          have hc1 : c₀ + 1 ≠ 0 := by linarith
          field_simp [hC₁_pos.ne', hNpos.ne', hd_pos.ne', hc1]
  rw [Real.dist_eq]
  calc |κ * (1 - suNPlaqCharRatioReal N hN lam β) - suNCasimir N lam.val|
      ≤ |κ * (1 - suNPlaqCharRatioReal N hN lam β) - r_cas * (κ * (1 - fundEigenvalue N β))| +
        |r_cas * (κ * (1 - fundEigenvalue N β)) - suNCasimir N lam.val| := abs_sub_le _ _ _
    _ < δ := by linarith

/-- Every normalized plaquette character ratio converges to `1` as `β → ∞`. -/
theorem tendsto_suN_plaqCharRatio_one {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N) :
    Tendsto (fun β : ℝ => suNPlaqCharRatioReal N hN lam β) atTop (nhds 1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hinv : Tendsto (fun β : ℝ => (N : ℝ) / β) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (N : ℝ)
  have hprod := hinv.mul (tendsto_suN_plaqCharRatio_asymp hN lam); rw [zero_mul] at hprod
  have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub hprod; rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ; field_simp [hNpos.ne', hβ.ne']; ring

/-- **Exact All-`N`, All-Representation Exponential Continuum Limit:**
for every `N ≥ 2`, `lam : SUNDomPart N`, and `A > 0`,
`(suNPlaqCharRatioReal N hN lam (N * P / A)) ^ P → exp(-A * suNCasimir N lam.val)` as `P → ∞`. -/
theorem tendsto_suN_plaqCharRatio_pow_exp {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N)
    {A : ℝ} (hA : 0 < A) :
    Tendsto (fun P : ℕ => (suNPlaqCharRatioReal N hN lam ((N : ℝ) * (P : ℝ) / A)) ^ P)
      atTop (nhds (Real.exp (-A * suNCasimir N lam.val))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hβ_top : Tendsto (fun P : ℕ => (N : ℝ) * (P : ℝ) / A) atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hNpos).atTop_div_const hA
  have hr_lim : Tendsto (fun P : ℕ => suNPlaqCharRatioReal N hN lam ((N : ℝ) * (P : ℝ) / A)) atTop (nhds 1) :=
    (tendsto_suN_plaqCharRatio_one hN lam).comp hβ_top
  have hP1m : Tendsto (fun P : ℕ => (P : ℝ) * (1 - suNPlaqCharRatioReal N hN lam ((N : ℝ) * (P : ℝ) / A)))
      atTop (nhds (A * suNCasimir N lam.val)) := by
    have h := ((tendsto_suN_plaqCharRatio_asymp hN lam).comp hβ_top).const_mul A
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with P _; dsimp only [Function.comp_apply]; field_simp [hNpos.ne', hA.ne']
  have hlog : Tendsto (fun P : ℕ => (P : ℝ) * Real.log (suNPlaqCharRatioReal N hN lam ((N : ℝ) * (P : ℝ) / A)))
      atTop (nhds (-A * suNCasimir N lam.val)) := by
    have hhi : Tendsto (fun P : ℕ => -((P : ℝ) * (1 - suNPlaqCharRatioReal N hN lam ((N : ℝ) * (P : ℝ) / A))))
        atTop (nhds (-A * suNCasimir N lam.val)) := by simpa [neg_mul] using hP1m.neg
    have hlo : Tendsto (fun P : ℕ => -((P : ℝ) * (1 - suNPlaqCharRatioReal N hN lam ((N : ℝ) * (P : ℝ) / A))) /
        suNPlaqCharRatioReal N hN lam ((N : ℝ) * (P : ℝ) / A)) atTop (nhds (-A * suNCasimir N lam.val)) := by
      have h := hhi.div hr_lim one_ne_zero; rw [div_one] at h; exact h
    have hpos : ∀ᶠ P : ℕ in atTop, 0 < suNPlaqCharRatioReal N hN lam ((N : ℝ) * (P : ℝ) / A) :=
      hr_lim.eventually (Ioi_mem_nhds one_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hpos] with P hP
      set r := suNPlaqCharRatioReal N hN lam ((N : ℝ) * (P : ℝ) / A)
      have hmul := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hP) (Nat.cast_nonneg (α := ℝ) P)
      have heq : (P : ℝ) * (1 - r⁻¹) = -((P : ℝ) * (1 - r)) / r := by field_simp [hP.ne']; ring
      linarith
    · filter_upwards [hpos] with P hP
      have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hP) (Nat.cast_nonneg (α := ℝ) P)
      linarith
  have hexp := (Real.continuous_exp.tendsto _).comp hlog
  refine hexp.congr' ?_
  filter_upwards [hr_lim.eventually (Ioi_mem_nhds one_pos)] with P hP
  dsimp only [Function.comp_apply]; rw [Real.exp_nat_mul, Real.exp_log hP]

end
end EverythingIsALie.YangMills2D.SUN
