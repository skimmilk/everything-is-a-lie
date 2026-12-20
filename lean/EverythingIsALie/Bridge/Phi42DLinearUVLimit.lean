/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DGaussianIBP

/-!
# `L²` / `L⁴` Product Convergence and UV Limits for Smeared Linear and Cubic Wick Powers

Provides reusable `L²` / `L⁴` product convergence lemmas and proves UV-cutoff convergence of:
- smeared linear field powers `W_N(1, h)^p → phiSmeared(h)^p` in `L⁴(gffMeasure m hm)` (`p ≤ 3`),
- Fourier-projected cubic Wick powers `W_N(3, fourierPartialSum N u) → :φ³:(u)` in `L²(gffMeasure m hm)`.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Algebraic Even-Power and `L²`/`L⁴` Product Convergence Helpers -/

lemma add_pow_even_le (q : ℕ) (a b : ℝ) :
    (a + b) ^ (2 * q) ≤ (2 : ℝ) ^ (2 * q) * (a ^ (2 * q) + b ^ (2 * q)) := by
  have he : ∀ t : ℝ, |t| ^ (2 * q) = t ^ (2 * q) := fun t => by rw [pow_mul, sq_abs, ← pow_mul]
  rw [← he]; rcases le_total |a| |b| with hl | hl
  · have h1 := (pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le a b).trans (by linarith : _ ≤ 2 * |b|)) (2 * q)).trans_eq (by rw [mul_pow, he])
    have ha : 0 ≤ a ^ (2 * q) := by rw [pow_mul]; positivity
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 * q)]
  · have h1 := (pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le a b).trans (by linarith : _ ≤ 2 * |a|)) (2 * q)).trans_eq (by rw [mul_pow, he])
    have hb : 0 ≤ b ^ (2 * q) := by rw [pow_mul]; positivity
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 * q)]

lemma sub_pow_even_le (q : ℕ) (a b : ℝ) :
    (a - b) ^ (2 * q) ≤ (2 : ℝ) ^ (2 * q) * (a ^ (2 * q) + b ^ (2 * q)) := by
  have hneg : (-b) ^ (2 * q) = b ^ (2 * q) := by rw [pow_mul, neg_sq, ← pow_mul]
  simpa only [sub_eq_add_neg, hneg] using add_pow_even_le q a (-b)

lemma integrable_mul_of_sq' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf2 : Integrable (fun ω => (f ω) ^ 2) μ) (hg2 : Integrable (fun ω => (g ω) ^ 2) μ) :
    Integrable (fun ω => f ω * g ω) μ :=
  integrable_mul_of_sq hf hg (by simpa only [sq_abs] using hf2) (by simpa only [sq_abs] using hg2)

lemma integrable_sub_pow_even {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (q : ℕ) {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfq : Integrable (fun ω => (f ω) ^ (2 * q)) μ) (hgq : Integrable (fun ω => (g ω) ^ (2 * q)) μ) :
    Integrable (fun ω => (f ω - g ω) ^ (2 * q)) μ :=
  ((hfq.add hgq).const_mul ((2 : ℝ) ^ (2 * q))).mono' ((hf.sub hg).pow_const (2 * q)).aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      have hnn : 0 ≤ (f ω - g ω) ^ (2 * q) := by rw [pow_mul]; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]; dsimp only [Pi.add_apply]; exact sub_pow_even_le q (f ω) (g ω))

lemma integral_pow_even_le_sub_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (q : ℕ) {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfq : Integrable (fun ω => (f ω) ^ (2 * q)) μ) (hgq : Integrable (fun ω => (g ω) ^ (2 * q)) μ) :
    ∫ ω, (f ω) ^ (2 * q) ∂μ ≤
      (2 : ℝ) ^ (2 * q) * (∫ ω, (f ω - g ω) ^ (2 * q) ∂μ) + (2 : ℝ) ^ (2 * q) * (∫ ω, (g ω) ^ (2 * q) ∂μ) := by
  have hd := integrable_sub_pow_even q hf hg hfq hgq
  have hle := integral_mono hfq ((hd.const_mul ((2 : ℝ) ^ (2 * q))).add (hgq.const_mul ((2 : ℝ) ^ (2 * q)))) fun ω => by
    dsimp only [Pi.add_apply]
    have := add_pow_even_le q (f ω - g ω) (g ω)
    simpa only [sub_add_cancel, mul_add] using this
  have hadd := integral_add (hd.const_mul ((2 : ℝ) ^ (2 * q))) (hgq.const_mul ((2 : ℝ) ^ (2 * q)))
  simp only [Pi.add_apply, integral_const_mul] at hadd hle
  linarith

theorem tendsto_integral_mul_of_L2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {X : ℕ → α → ℝ} {X₀ : α → ℝ} {Y : ℕ → α → ℝ} {Y₀ : α → ℝ}
    (hXm : ∀ N, Measurable (X N)) (hX0m : Measurable X₀)
    (hYm : ∀ N, Measurable (Y N)) (hY0m : Measurable Y₀)
    (hX2 : ∀ N, Integrable (fun ω => (X N ω) ^ 2) μ) (hX02 : Integrable (fun ω => (X₀ ω) ^ 2) μ)
    (hY2 : ∀ N, Integrable (fun ω => (Y N ω) ^ 2) μ) (hY02 : Integrable (fun ω => (Y₀ ω) ^ 2) μ)
    (hXlim : Tendsto (fun N => ∫ ω, (X N ω - X₀ ω) ^ 2 ∂μ) atTop (nhds 0))
    (hYlim : Tendsto (fun N => ∫ ω, (Y N ω - Y₀ ω) ^ 2 ∂μ) atTop (nhds 0)) :
    Tendsto (fun N => ∫ ω, X N ω * Y N ω ∂μ) atTop (nhds (∫ ω, X₀ ω * Y₀ ω ∂μ)) := by
  have hdiff_le : ∀ N, |∫ ω, X N ω * Y N ω ∂μ - ∫ ω, X₀ ω * Y₀ ω ∂μ| ≤
      Real.sqrt (∫ ω, (X N ω - X₀ ω) ^ 2 ∂μ) *
        Real.sqrt (4 * (∫ ω, (Y N ω - Y₀ ω) ^ 2 ∂μ) + 4 * (∫ ω, (Y₀ ω) ^ 2 ∂μ)) +
      Real.sqrt (∫ ω, (X₀ ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (Y N ω - Y₀ ω) ^ 2 ∂μ) := fun N => by
    have h1 := integrable_mul_of_sq' (hXm N) (hYm N) (hX2 N) (hY2 N)
    have h2 := integrable_mul_of_sq' hX0m hY0m hX02 hY02
    have hXd : Integrable (fun ω => (X N ω - X₀ ω) ^ 2) μ := by simpa using integrable_sub_pow_even 1 (hXm N) hX0m (hX2 N) hX02
    have hYd : Integrable (fun ω => (Y N ω - Y₀ ω) ^ 2) μ := by simpa using integrable_sub_pow_even 1 (hYm N) hY0m (hY2 N) hY02
    have hXm' : Measurable (fun ω => X N ω - X₀ ω) := (hXm N).sub hX0m
    have hYm' : Measurable (fun ω => Y N ω - Y₀ ω) := (hYm N).sub hY0m
    have h3 := integrable_mul_of_sq' hXm' (hYm N) hXd (hY2 N)
    have h4 := integrable_mul_of_sq' hX0m hYm' hX02 hYd
    have hsplit : ∫ ω, X N ω * Y N ω ∂μ - ∫ ω, X₀ ω * Y₀ ω ∂μ =
        (∫ ω, (X N ω - X₀ ω) * Y N ω ∂μ) + ∫ ω, X₀ ω * (Y N ω - Y₀ ω) ∂μ := by
      rw [← integral_sub h1 h2, ← integral_add h3 h4]
      exact integral_congr_ae (Eventually.of_forall fun ω => by ring)
    rw [hsplit]
    have hcs1 := integral_mul_cauchy_schwarz hXm' (hYm N) hXd (hY2 N)
    have hcs2 := integral_mul_cauchy_schwarz hX0m hYm' hX02 hYd
    have ha1 : |∫ ω, (X N ω - X₀ ω) * Y N ω ∂μ| ≤
        Real.sqrt (∫ ω, (X N ω - X₀ ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (Y N ω) ^ 2 ∂μ) := by
      rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, ← Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
      exact Real.sqrt_le_sqrt hcs1
    have ha2 : |∫ ω, X₀ ω * (Y N ω - Y₀ ω) ∂μ| ≤
        Real.sqrt (∫ ω, (X₀ ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (Y N ω - Y₀ ω) ^ 2 ∂μ) := by
      rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, ← Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
      exact Real.sqrt_le_sqrt hcs2
    have hYbd := integral_pow_even_le_sub_add 1 (hYm N) hY0m (hY2 N) hY02
    norm_num at hYbd
    exact (abs_add_le _ _).trans (add_le_add (ha1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hYbd) (Real.sqrt_nonneg _))) ha2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => by simpa [Real.norm_eq_abs] using hdiff_le N) ?_
  have h1 : Tendsto (fun N => Real.sqrt (∫ ω, (X N ω - X₀ ω) ^ 2 ∂μ)) atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hXlim
  have h2 : Tendsto (fun N => Real.sqrt (4 * (∫ ω, (Y N ω - Y₀ ω) ^ 2 ∂μ) + 4 * (∫ ω, (Y₀ ω) ^ 2 ∂μ)))
      atTop (nhds (Real.sqrt (4 * (∫ ω, (Y₀ ω) ^ 2 ∂μ)))) := by
    simpa only [Function.comp_def, mul_zero, zero_add] using (Real.continuous_sqrt.tendsto _).comp
      ((hYlim.const_mul 4).add tendsto_const_nhds)
  have h3 : Tendsto (fun N => Real.sqrt (∫ ω, (Y N ω - Y₀ ω) ^ 2 ∂μ)) atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hYlim
  simpa [zero_mul, mul_zero, add_zero] using (h1.mul h2).add (h3.const_mul _)

theorem tendsto_L2_mul_of_L4 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A : ℕ → α → ℝ} {A₀ : α → ℝ} {B : ℕ → α → ℝ} {B₀ : α → ℝ}
    (hAm : ∀ N, Measurable (A N)) (hA0m : Measurable A₀)
    (hBm : ∀ N, Measurable (B N)) (hB0m : Measurable B₀)
    (hA4 : ∀ N, Integrable (fun ω => (A N ω) ^ 4) μ) (hA04 : Integrable (fun ω => (A₀ ω) ^ 4) μ)
    (hB4 : ∀ N, Integrable (fun ω => (B N ω) ^ 4) μ) (hB04 : Integrable (fun ω => (B₀ ω) ^ 4) μ)
    (hAlim : Tendsto (fun N => ∫ ω, (A N ω - A₀ ω) ^ 4 ∂μ) atTop (nhds 0))
    (hBlim : Tendsto (fun N => ∫ ω, (B N ω - B₀ ω) ^ 4 ∂μ) atTop (nhds 0)) :
    Tendsto (fun N => ∫ ω, (A N ω * B N ω - A₀ ω * B₀ ω) ^ 2 ∂μ) atTop (nhds 0) := by
  have hbd : ∀ N, ∫ ω, (A N ω * B N ω - A₀ ω * B₀ ω) ^ 2 ∂μ ≤
      2 * Real.sqrt (∫ ω, (A N ω - A₀ ω) ^ 4 ∂μ) *
        Real.sqrt (16 * (∫ ω, (B N ω - B₀ ω) ^ 4 ∂μ) + 16 * (∫ ω, (B₀ ω) ^ 4 ∂μ)) +
      2 * Real.sqrt (∫ ω, (A₀ ω) ^ 4 ∂μ) * Real.sqrt (∫ ω, (B N ω - B₀ ω) ^ 4 ∂μ) := fun N => by
    have hdA : Integrable (fun ω => (A N ω - A₀ ω) ^ 4) μ := by simpa using integrable_sub_pow_even 2 (hAm N) hA0m (hA4 N) hA04
    have hdB : Integrable (fun ω => (B N ω - B₀ ω) ^ 4) μ := by simpa using integrable_sub_pow_even 2 (hBm N) hB0m (hB4 N) hB04
    have hAm2 : Measurable (fun ω => (A N ω - A₀ ω) ^ 2) := ((hAm N).sub hA0m).pow_const 2
    have hBm2 : Measurable (fun ω => (B N ω - B₀ ω) ^ 2) := ((hBm N).sub hB0m).pow_const 2
    have hsq_sq : ∀ f : α → ℝ, (fun ω => ((f ω) ^ 2) ^ 2) = fun ω => (f ω) ^ 4 := fun _ => funext fun _ => by ring
    have ht1_int := integrable_mul_of_sq' hAm2 ((hBm N).pow_const 2)
      (by simpa only [hsq_sq] using hdA) (by simpa only [hsq_sq] using hB4 N)
    have ht2_int := integrable_mul_of_sq' (hA0m.pow_const 2) hBm2
      (by simpa only [hsq_sq] using hA04) (by simpa only [hsq_sq] using hdB)
    have hpt : ∀ ω, (A N ω * B N ω - A₀ ω * B₀ ω) ^ 2 ≤
        2 * ((A N ω - A₀ ω) ^ 2 * (B N ω) ^ 2) + 2 * ((A₀ ω) ^ 2 * (B N ω - B₀ ω) ^ 2) := fun ω => by
      have h1 : A N ω * B N ω - A₀ ω * B₀ ω = (A N ω - A₀ ω) * B N ω + A₀ ω * (B N ω - B₀ ω) := by ring
      rw [h1]; nlinarith [sq_nonneg ((A N ω - A₀ ω) * B N ω - A₀ ω * (B N ω - B₀ ω))]
    have hlhs_int : Integrable (fun ω => (A N ω * B N ω - A₀ ω * B₀ ω) ^ 2) μ :=
      ((ht1_int.const_mul 2).add (ht2_int.const_mul 2)).mono'
        ((((hAm N).mul (hBm N)).sub (hA0m.mul hB0m)).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]; exact hpt ω)
    have hle := integral_mono hlhs_int ((ht1_int.const_mul 2).add (ht2_int.const_mul 2)) fun ω => by
      dsimp only [Pi.add_apply]; exact hpt ω
    have hadd := integral_add (ht1_int.const_mul 2) (ht2_int.const_mul 2)
    simp only [Pi.add_apply, integral_const_mul] at hadd hle
    have hcs1 := integral_mul_cauchy_schwarz hAm2 ((hBm N).pow_const 2)
      (by simpa only [hsq_sq] using hdA) (by simpa only [hsq_sq] using hB4 N)
    have hcs2 := integral_mul_cauchy_schwarz (hA0m.pow_const 2) hBm2
      (by simpa only [hsq_sq] using hA04) (by simpa only [hsq_sq] using hdB)
    simp only [hsq_sq] at hcs1 hcs2
    have hr1 : ∫ ω, (A N ω - A₀ ω) ^ 2 * (B N ω) ^ 2 ∂μ ≤
        Real.sqrt (∫ ω, (A N ω - A₀ ω) ^ 4 ∂μ) * Real.sqrt (∫ ω, (B N ω) ^ 4 ∂μ) := by
      rw [← Real.sqrt_sq (integral_nonneg fun _ => by positivity), ← Real.sqrt_mul (integral_nonneg fun _ => by positivity)]
      exact Real.sqrt_le_sqrt hcs1
    have hr2 : ∫ ω, (A₀ ω) ^ 2 * (B N ω - B₀ ω) ^ 2 ∂μ ≤
        Real.sqrt (∫ ω, (A₀ ω) ^ 4 ∂μ) * Real.sqrt (∫ ω, (B N ω - B₀ ω) ^ 4 ∂μ) := by
      rw [← Real.sqrt_sq (integral_nonneg fun _ => by positivity), ← Real.sqrt_mul (integral_nonneg fun _ => by positivity)]
      exact Real.sqrt_le_sqrt hcs2
    have hBbd := integral_pow_even_le_sub_add 2 (hBm N) hB0m (hB4 N) hB04
    norm_num at hBbd
    have h1 := hr1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hBbd) (Real.sqrt_nonneg _))
    linarith
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hbd ?_
  have h1 : Tendsto (fun N => Real.sqrt (∫ ω, (A N ω - A₀ ω) ^ 4 ∂μ)) atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hAlim
  have h2 : Tendsto (fun N => Real.sqrt (16 * (∫ ω, (B N ω - B₀ ω) ^ 4 ∂μ) + 16 * (∫ ω, (B₀ ω) ^ 4 ∂μ)))
      atTop (nhds (Real.sqrt (16 * (∫ ω, (B₀ ω) ^ 4 ∂μ)))) := by
    simpa only [Function.comp_def, mul_zero, zero_add] using (Real.continuous_sqrt.tendsto _).comp
      ((hBlim.const_mul 16).add tendsto_const_nhds)
  have h3 : Tendsto (fun N => Real.sqrt (∫ ω, (B N ω - B₀ ω) ^ 4 ∂μ)) atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hBlim
  simpa [zero_mul, mul_zero, add_zero] using ((h1.const_mul 2).mul h2).add (h3.const_mul _)

/-! ### 2. UV Convergence of Smeared Linear Powers and Fourier-Projected Cubic Wick Powers -/

theorem tendsto_wickSmeared_one_pow2q (m : ℝ) (hm : 0 < m) (q : ℕ) (hq : 1 ≤ q)
    {h : ℝ × ℝ → ℝ} (hh_meas : Measurable h) {M : ℝ} (hM : 0 ≤ M) (hh_bd : ∀ y ∈ unitSquare, |h y| ≤ M) :
    Integrable (fun ω => (phiSmeared m hm hh_meas hM hh_bd ω) ^ (2 * q)) (gffMeasure m hm) ∧
    Tendsto (fun N => ∫ ω, (wickSmeared m N 1 h ω - phiSmeared m hm hh_meas hM hh_bd ω) ^ (2 * q) ∂gffMeasure m hm)
      atTop (nhds 0) := by
  have hhc := fun N => gff_hypercontractivity_wickSmeared_sub_limit m hm N (by omega : 1 ≤ 1) q hq
    hh_meas hM hh_bd (phiSmeared_ae_eq m hm hh_meas hM hh_bd)
  have hW0_int : Integrable (fun ω => (wickSmeared m 0 1 h ω) ^ (2 * q)) (gffMeasure m hm) :=
    memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all (memLp_wickSmeared m hm 0 1 hh_meas hM hh_bd) (2 * q) 1 (by simp))
  have hphi_int : Integrable (fun ω => (phiSmeared m hm hh_meas hM hh_bd ω) ^ (2 * q)) (gffMeasure m hm) := by
    refine (((hhc 0).1.add hW0_int).const_mul ((2 : ℝ) ^ (2 * q))).mono'
      ((measurable_phiSmeared m hm hh_meas hM hh_bd).pow_const (2 * q)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    have hnn : 0 ≤ (phiSmeared m hm hh_meas hM hh_bd ω) ^ (2 * q) := by rw [pow_mul]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]; dsimp only [Pi.add_apply]
    have hle := add_pow_even_le q (phiSmeared m hm hh_meas hM hh_bd ω - wickSmeared m 0 1 h ω) (wickSmeared m 0 1 h ω)
    simpa only [sub_add_cancel] using hle
  refine ⟨hphi_int, ?_⟩
  have hev : ∀ N, (fun ω => (wickSmeared m N 1 h ω - phiSmeared m hm hh_meas hM hh_bd ω) ^ (2 * q)) =
      fun ω => (phiSmeared m hm hh_meas hM hh_bd ω - wickSmeared m N 1 h ω) ^ (2 * q) := fun N => funext fun ω => by
    rw [pow_mul, pow_mul, show (wickSmeared m N 1 h ω - phiSmeared m hm hh_meas hM hh_bd ω) ^ 2 =
      (phiSmeared m hm hh_meas hM hh_bd ω - wickSmeared m N 1 h ω) ^ 2 by ring]
  simp_rw [hev]
  refine squeeze_zero (fun N => integral_nonneg fun ω => by rw [pow_mul]; positivity) (fun N => (hhc N).2) ?_
  have hinv : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hinner := ((hinv.const_mul (wickConvConst m 1 * ∫ x in unitSquare, h x ^ 2)).const_mul ((2 * (q : ℝ) - 1) ^ 1)).pow q
  have h0 : (((2 * (q : ℝ) - 1) ^ 1 * (wickConvConst m 1 * (∫ x in unitSquare, h x ^ 2) * 0)) ^ q) = 0 := by
    simp [zero_pow (by omega : q ≠ 0)]
  rw [h0] at hinner
  exact hinner.congr fun N => by ring

theorem tendsto_wickSmeared_one_pow_L4 (m : ℝ) (hm : 0 < m)
    {h : ℝ × ℝ → ℝ} (hh_meas : Measurable h) {M : ℝ} (hM : 0 ≤ M) (hh_bd : ∀ y ∈ unitSquare, |h y| ≤ M)
    (p : ℕ) (hp : p ≤ 3) :
    Integrable (fun ω => ((phiSmeared m hm hh_meas hM hh_bd ω) ^ p) ^ 4) (gffMeasure m hm) ∧
    Tendsto (fun N => ∫ ω, ((wickSmeared m N 1 h ω) ^ p - (phiSmeared m hm hh_meas hM hh_bd ω) ^ p) ^ 4 ∂gffMeasure m hm)
      atTop (nhds 0) := by
  let X : ℕ → GFFSample → ℝ := fun N => wickSmeared m N 1 h
  let X₀ : GFFSample → ℝ := phiSmeared m hm hh_meas hM hh_bd
  have hX_meas : ∀ N, Measurable (X N) := fun N => by
    obtain ⟨I, c, _, he⟩ := isModePoly_wickSmeared m N 1 hh_meas hM hh_bd
    rw [show X N = fun ω => ∑ α ∈ I, c α * ∏ k : box2D N, (ω k.1) ^ (α k) from funext he]
    exact Finset.measurable_sum I fun β _ =>
      measurable_const.mul (Finset.measurable_prod _ fun k _ => (measurable_pi_apply k.1).pow_const (β k))
  have hX0_meas : Measurable X₀ := measurable_phiSmeared m hm hh_meas hM hh_bd
  have h2 := tendsto_wickSmeared_one_pow2q m hm 2 (by omega) hh_meas hM hh_bd
  have h4 := tendsto_wickSmeared_one_pow2q m hm 4 (by omega) hh_meas hM hh_bd
  have h6 := tendsto_wickSmeared_one_pow2q m hm 6 (by omega) hh_meas hM hh_bd
  have h8 := tendsto_wickSmeared_one_pow2q m hm 8 (by omega) hh_meas hM hh_bd
  have hX_int : ∀ N r : ℕ, Integrable (fun ω => (X N ω) ^ r) (gffMeasure m hm) := fun N r =>
    memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all (memLp_wickSmeared m hm N 1 hh_meas hM hh_bd) r 1 (by simp))
  match p with
  | 0 => simp
  | 1 => simpa [X, X₀] using h2
  | 2 =>
    refine ⟨by simpa only [← pow_mul] using h4.1, ?_⟩
    have hbd : ∀ N, ∫ ω, ((X N ω) ^ 2 - (X₀ ω) ^ 2) ^ 4 ∂gffMeasure m hm ≤
        Real.sqrt (∫ ω, (X N ω - X₀ ω) ^ 8 ∂gffMeasure m hm) *
          Real.sqrt (256 * (256 * ∫ ω, (X N ω - X₀ ω) ^ 8 ∂gffMeasure m hm + 256 * ∫ ω, (X₀ ω) ^ 8 ∂gffMeasure m hm) +
            256 * ∫ ω, (X₀ ω) ^ 8 ∂gffMeasure m hm) := fun N => by
      have hfac : ∀ ω, ((X N ω) ^ 2 - (X₀ ω) ^ 2) ^ 4 = (X N ω - X₀ ω) ^ 4 * (X N ω + X₀ ω) ^ 4 := fun ω => by ring
      simp_rw [hfac]
      have hA_meas : Measurable (fun ω => (X N ω - X₀ ω) ^ 4) := ((hX_meas N).sub hX0_meas).pow_const 4
      have hB_meas : Measurable (fun ω => (X N ω + X₀ ω) ^ 4) := ((hX_meas N).add hX0_meas).pow_const 4
      have hA_int : Integrable (fun ω => ((X N ω - X₀ ω) ^ 4) ^ 2) (gffMeasure m hm) :=
        (integrable_sub_pow_even 4 (hX_meas N) hX0_meas (hX_int N 8) h4.1).congr (Eventually.of_forall fun _ => by ring)
      have hB_int : Integrable (fun ω => ((X N ω + X₀ ω) ^ 4) ^ 2) (gffMeasure m hm) :=
        (((hX_int N 8).add h4.1).const_mul ((2 : ℝ) ^ 8)).mono' (hB_meas.pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← pow_mul]; dsimp only [Pi.add_apply]
            exact add_pow_even_le 4 (X N ω) (X₀ ω))
      have hcs := integral_mul_cauchy_schwarz hA_meas hB_meas hA_int hB_int
      have hB_le : ∫ ω, ((X N ω + X₀ ω) ^ 4) ^ 2 ∂gffMeasure m hm ≤
          256 * (∫ ω, (X N ω) ^ 8 ∂gffMeasure m hm) + 256 * (∫ ω, (X₀ ω) ^ 8 ∂gffMeasure m hm) := by
        have h4_1 : Integrable (fun ω => (X₀ ω) ^ 8) (gffMeasure m hm) := h4.1
        have hle := integral_mono hB_int (((hX_int N 8).const_mul 256).add (h4_1.const_mul 256)) fun ω => by
          rw [← pow_mul]; dsimp only [Pi.add_apply]
          have := add_pow_even_le 4 (X N ω) (X₀ ω); norm_num at this ⊢; linarith
        have hadd := integral_add ((hX_int N 8).const_mul 256) (h4_1.const_mul 256)
        simp only [Pi.add_apply, integral_const_mul] at hadd hle; linarith
      have hX8 := integral_pow_even_le_sub_add 4 (hX_meas N) hX0_meas (hX_int N 8) h4.1
      norm_num at hX8
      have hsq : ∫ ω, (X N ω - X₀ ω) ^ 4 * (X N ω + X₀ ω) ^ 4 ∂gffMeasure m hm ≤
          Real.sqrt (∫ ω, (X N ω - X₀ ω) ^ 8 ∂gffMeasure m hm) *
            Real.sqrt (∫ ω, ((X N ω + X₀ ω) ^ 4) ^ 2 ∂gffMeasure m hm) := by
        have hpow8 : (fun ω => ((X N ω - X₀ ω) ^ 4) ^ 2) = fun ω => (X N ω - X₀ ω) ^ 8 := funext fun _ => by ring
        rw [hpow8] at hcs
        rw [← Real.sqrt_sq (integral_nonneg fun _ => by positivity), ← Real.sqrt_mul (integral_nonneg fun _ => by positivity)]
        exact Real.sqrt_le_sqrt hcs
      exact hsq.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _))
    refine squeeze_zero (fun _ => integral_nonneg fun _ => by positivity) hbd ?_
    have h1 : Tendsto (fun N => Real.sqrt (∫ ω, (X N ω - X₀ ω) ^ 8 ∂gffMeasure m hm)) atTop (nhds 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h4.2
    have h2 : Tendsto (fun N => Real.sqrt (256 * (256 * ∫ ω, (X N ω - X₀ ω) ^ 8 ∂gffMeasure m hm +
        256 * ∫ ω, (X₀ ω) ^ 8 ∂gffMeasure m hm) + 256 * ∫ ω, (X₀ ω) ^ 8 ∂gffMeasure m hm))
        atTop (nhds (Real.sqrt (256 * (256 * ∫ ω, (X₀ ω) ^ 8 ∂gffMeasure m hm) + 256 * ∫ ω, (X₀ ω) ^ 8 ∂gffMeasure m hm))) := by
      simpa only [Function.comp_def, mul_zero, zero_add] using (Real.continuous_sqrt.tendsto _).comp
        ((((h4.2.const_mul 256).add tendsto_const_nhds).const_mul 256).add tendsto_const_nhds)
    simpa [zero_mul] using h1.mul h2
  | 3 =>
    refine ⟨by simpa only [← pow_mul] using h6.1, ?_⟩
    have hbd : ∀ N, ∫ ω, ((X N ω) ^ 3 - (X₀ ω) ^ 3) ^ 4 ∂gffMeasure m hm ≤
        16 * Real.sqrt (∫ ω, (X N ω - X₀ ω) ^ 8 ∂gffMeasure m hm) *
          Real.sqrt (256 * ((2 : ℝ) ^ 16 * ∫ ω, (X N ω - X₀ ω) ^ 16 ∂gffMeasure m hm +
            (2 : ℝ) ^ 16 * ∫ ω, (X₀ ω) ^ 16 ∂gffMeasure m hm) + 256 * ∫ ω, (X₀ ω) ^ 16 ∂gffMeasure m hm) := fun N => by
      have hpt : ∀ ω, ((X N ω) ^ 3 - (X₀ ω) ^ 3) ^ 4 ≤
          16 * ((X N ω - X₀ ω) ^ 4 * ((X N ω) ^ 2 + (X₀ ω) ^ 2) ^ 4) := fun ω => by
        have hfac : (X N ω) ^ 3 - (X₀ ω) ^ 3 = (X N ω - X₀ ω) * ((X N ω) ^ 2 + X N ω * X₀ ω + (X₀ ω) ^ 2) := by ring
        rw [hfac, mul_pow]
        have hq : |(X N ω) ^ 2 + X N ω * X₀ ω + (X₀ ω) ^ 2| ≤ 2 * ((X N ω) ^ 2 + (X₀ ω) ^ 2) := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg (X N ω + X₀ ω), sq_nonneg (X N ω - X₀ ω)]
        have hq4 : ((X N ω) ^ 2 + X N ω * X₀ ω + (X₀ ω) ^ 2) ^ 4 ≤ 16 * ((X N ω) ^ 2 + (X₀ ω) ^ 2) ^ 4 := by
          have := pow_le_pow_left₀ (abs_nonneg _) hq 4
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul, mul_pow] at this
          norm_num at this; exact this
        have hnn : 0 ≤ (X N ω - X₀ ω) ^ 4 := by positivity
        nlinarith
      have hA_meas : Measurable (fun ω => (X N ω - X₀ ω) ^ 4) := ((hX_meas N).sub hX0_meas).pow_const 4
      have hB_meas : Measurable (fun ω => ((X N ω) ^ 2 + (X₀ ω) ^ 2) ^ 4) := (((hX_meas N).pow_const 2).add (hX0_meas.pow_const 2)).pow_const 4
      have hA_int : Integrable (fun ω => ((X N ω - X₀ ω) ^ 4) ^ 2) (gffMeasure m hm) :=
        (integrable_sub_pow_even 4 (hX_meas N) hX0_meas (hX_int N 8) h4.1).congr (Eventually.of_forall fun _ => by ring)
      have hB_int : Integrable (fun ω => (((X N ω) ^ 2 + (X₀ ω) ^ 2) ^ 4) ^ 2) (gffMeasure m hm) :=
        (((hX_int N 16).add h8.1).const_mul 256).mono' (hB_meas.pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← pow_mul]; dsimp only [Pi.add_apply]
            have := add_pow_even_le 4 ((X N ω) ^ 2) ((X₀ ω) ^ 2)
            simp only [← pow_mul] at this; norm_num at this; exact this)
      have hprod_int := integrable_mul_of_sq' hA_meas hB_meas hA_int hB_int
      have hlhs_int : Integrable (fun ω => ((X N ω) ^ 3 - (X₀ ω) ^ 3) ^ 4) (gffMeasure m hm) :=
        (hprod_int.const_mul 16).mono' ((((hX_meas N).pow_const 3).sub (hX0_meas.pow_const 3)).pow_const 4).aestronglyMeasurable
          (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt ω)
      have hle := integral_mono hlhs_int (hprod_int.const_mul 16) hpt
      rw [integral_const_mul] at hle
      have hcs := integral_mul_cauchy_schwarz hA_meas hB_meas hA_int hB_int
      have hB_le : ∫ ω, (((X N ω) ^ 2 + (X₀ ω) ^ 2) ^ 4) ^ 2 ∂gffMeasure m hm ≤
          256 * (∫ ω, (X N ω) ^ 16 ∂gffMeasure m hm) + 256 * (∫ ω, (X₀ ω) ^ 16 ∂gffMeasure m hm) := by
        have h8_1 : Integrable (fun ω => (X₀ ω) ^ 16) (gffMeasure m hm) := h8.1
        have h1 := integral_mono hB_int (((hX_int N 16).const_mul 256).add (h8_1.const_mul 256)) fun ω => by
          rw [← pow_mul]; dsimp only [Pi.add_apply]
          have := add_pow_even_le 4 ((X N ω) ^ 2) ((X₀ ω) ^ 2)
          simp only [← pow_mul] at this; norm_num at this ⊢; linarith
        have hadd := integral_add ((hX_int N 16).const_mul 256) (h8_1.const_mul 256)
        simp only [Pi.add_apply, integral_const_mul] at hadd h1; linarith
      have hX16 : ∫ ω, (X N ω) ^ 16 ∂gffMeasure m hm ≤
          (2 : ℝ) ^ 16 * (∫ ω, (X N ω - X₀ ω) ^ 16 ∂gffMeasure m hm) + (2 : ℝ) ^ 16 * (∫ ω, (X₀ ω) ^ 16 ∂gffMeasure m hm) :=
        integral_pow_even_le_sub_add 8 (hX_meas N) hX0_meas (hX_int N 16) h8.1
      have hsq : ∫ ω, (X N ω - X₀ ω) ^ 4 * ((X N ω) ^ 2 + (X₀ ω) ^ 2) ^ 4 ∂gffMeasure m hm ≤
          Real.sqrt (∫ ω, (X N ω - X₀ ω) ^ 8 ∂gffMeasure m hm) *
            Real.sqrt (∫ ω, (((X N ω) ^ 2 + (X₀ ω) ^ 2) ^ 4) ^ 2 ∂gffMeasure m hm) := by
        have hpow8 : (fun ω => ((X N ω - X₀ ω) ^ 4) ^ 2) = fun ω => (X N ω - X₀ ω) ^ 8 := funext fun _ => by ring
        rw [hpow8] at hcs
        rw [← Real.sqrt_sq (integral_nonneg fun _ => by positivity), ← Real.sqrt_mul (integral_nonneg fun _ => by positivity)]
        exact Real.sqrt_le_sqrt hcs
      have hB_le' : ∫ ω, (((X N ω) ^ 2 + (X₀ ω) ^ 2) ^ 4) ^ 2 ∂gffMeasure m hm ≤
          256 * ((2 : ℝ) ^ 16 * ∫ ω, (X N ω - X₀ ω) ^ 16 ∂gffMeasure m hm +
            (2 : ℝ) ^ 16 * ∫ ω, (X₀ ω) ^ 16 ∂gffMeasure m hm) + 256 * ∫ ω, (X₀ ω) ^ 16 ∂gffMeasure m hm := by
        linarith
      have hfinal := hsq.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB_le') (Real.sqrt_nonneg _))
      linarith
    refine squeeze_zero (fun _ => integral_nonneg fun _ => by positivity) hbd ?_
    have h1 : Tendsto (fun N => Real.sqrt (∫ ω, (X N ω - X₀ ω) ^ 8 ∂gffMeasure m hm)) atTop (nhds 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h4.2
    have h2 : Tendsto (fun N => Real.sqrt (256 * ((2 : ℝ) ^ 16 * ∫ ω, (X N ω - X₀ ω) ^ 16 ∂gffMeasure m hm +
        (2 : ℝ) ^ 16 * ∫ ω, (X₀ ω) ^ 16 ∂gffMeasure m hm) + 256 * ∫ ω, (X₀ ω) ^ 16 ∂gffMeasure m hm))
        atTop (nhds (Real.sqrt (256 * ((2 : ℝ) ^ 16 * ∫ ω, (X₀ ω) ^ 16 ∂gffMeasure m hm) +
          256 * ∫ ω, (X₀ ω) ^ 16 ∂gffMeasure m hm))) := by
      simpa only [Function.comp_def, mul_zero, zero_add] using (Real.continuous_sqrt.tendsto _).comp
        ((((h8.2.const_mul ((2 : ℝ) ^ 16)).add tendsto_const_nhds).const_mul 256).add tendsto_const_nhds)
    simpa [zero_mul] using (h1.const_mul 16).mul h2
  | p + 4 => omega

theorem integral_wickSmeared_three_sq_le (m : ℝ) (hm : 0 < m) (N : ℕ)
    {h : ℝ × ℝ → ℝ} (hh_meas : Measurable h) {M : ℝ} (hM : 0 ≤ M) (hh_bd : ∀ y ∈ unitSquare, |h y| ≤ M) :
    ∫ ω, (wickSmeared m N 3 h ω) ^ 2 ∂gffMeasure m hm ≤
      (4 * wickConvConst m 3 + 24 * (gffEig m (0, 0))⁻¹ ^ 3) * ∫ y in unitSquare, (h y) ^ 2 := by
  have hWN := memLp_wickSmeared m hm N 3 hh_meas hM hh_bd 2 (by simp)
  have hW0 := memLp_wickSmeared m hm 0 3 hh_meas hM hh_bd 2 (by simp)
  have hsub1 : ∫ ω, (wickSmeared m N 3 h ω - wickSmeared m 0 3 h ω) ^ 2 ∂gffMeasure m hm ≤
      wickConvConst m 3 * ∫ y in unitSquare, (h y) ^ 2 := by
    simpa using integral_wickSmeared_sub_sq_le m hm (Nat.zero_le N) (by omega : 1 ≤ 3) hh_meas hM hh_bd
  have h0_eq : ∫ ω, (wickSmeared m 0 3 h ω) ^ 2 ∂gffMeasure m hm =
      6 * (gffEig m (0, 0))⁻¹ ^ 3 * (∫ y in unitSquare, h y) ^ 2 := by
    have hmul := integral_wickSmeared_mul m hm (le_refl 0) 3 3 hh_meas hh_meas hM hM hh_bd hh_bd
    simp only [↓reduceIte, Nat.factorial, Nat.succ_eq_add_one, Nat.cast_mul, mul_one] at hmul
    have hbox0 : box2D 0 = {(0, 0)} := by ext ⟨a, b⟩; simp [box2D]
    have hcov0 : ∀ x y, gffCov m 0 x y = (gffEig m (0, 0))⁻¹ := fun x y => by
      simp [gffCov, hbox0]
    have hsq_eq : (fun ω => (wickSmeared m 0 3 h ω) ^ 2) = fun ω => wickSmeared m 0 3 h ω * wickSmeared m 0 3 h ω :=
      funext fun _ => sq _
    rw [hsq_eq, hmul]; simp_rw [hcov0]
    have hinner : ∀ x, ∫ y in unitSquare, (gffEig m (0, 0))⁻¹ ^ 3 * (h x * h y) =
        ((gffEig m (0, 0))⁻¹ ^ 3 * ∫ y in unitSquare, h y) * h x := fun x => by
      rw [show (fun y => (gffEig m (0, 0))⁻¹ ^ 3 * (h x * h y)) = fun y => ((gffEig m (0, 0))⁻¹ ^ 3 * h x) * h y from
        funext fun _ => by ring, integral_const_mul]; ring
    simp_rw [hinner, integral_const_mul]; norm_num; ring
  have hcs_h : (∫ y in unitSquare, h y) ^ 2 ≤ ∫ y in unitSquare, (h y) ^ 2 := by
    have hint_h2 : IntegrableOn (fun y => (h y) ^ 2) unitSquare volume :=
      (integrableOn_const (C := M ^ 2) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
        (hh_meas.pow_const 2).aestronglyMeasurable ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hh_bd y hy) 2)
    have hcs := integral_mul_cauchy_schwarz (μ := volume.restrict unitSquare) (Y := fun _ => (1 : ℝ)) hh_meas measurable_const
      hint_h2 (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top))
    simpa [Measure.real_def, volume_unitSquare] using hcs
  have h0_le : ∫ ω, (wickSmeared m 0 3 h ω) ^ 2 ∂gffMeasure m hm ≤
      6 * (gffEig m (0, 0))⁻¹ ^ 3 * ∫ y in unitSquare, (h y) ^ 2 := by
    rw [h0_eq]; exact mul_le_mul_of_nonneg_left hcs_h (by have := gffEig_pos hm (0, 0); positivity)
  have hmeas_W : ∀ K, Measurable (wickSmeared m K 3 h) := fun K => by
    obtain ⟨I, c, _, he⟩ := isModePoly_wickSmeared m K 3 hh_meas hM hh_bd
    rw [show wickSmeared m K 3 h = fun ω => ∑ α ∈ I, c α * ∏ k : box2D K, (ω k.1) ^ (α k) from funext he]
    exact Finset.measurable_sum I fun β _ =>
      measurable_const.mul (Finset.measurable_prod _ fun k _ => (measurable_pi_apply k.1).pow_const (β k))
  have hsplit := integral_pow_even_le_sub_add 1 (hmeas_W N) (hmeas_W 0) hWN.integrable_sq hW0.integrable_sq
  norm_num at hsplit; linarith

theorem tendsto_wickSmeared_three_fourierPartialSum_L2 (L R : ℕ) (hL : 2 * R + 2 ≤ L)
    (m : ℝ) (hm : 0 < m) (f : TestFnR2) (hf : f.SupportedIn R) :
    let u := torusEmbed L f.toFun
    let W3₀ := wickSmeared3LimitRep m hm (measurable_torusEmbed L f.measurable) f.supNorm_nonneg
      (fun y _ => abs_torusEmbed_le L f.abs_le_supNorm y)
    Tendsto (fun N => ∫ ω, (wickSmeared m N 3 (fourierPartialSum N u) ω - W3₀ ω) ^ 2 ∂gffMeasure m hm)
      atTop (nhds 0) := by
  intro u W3₀
  have hu_meas : Measurable u := measurable_torusEmbed L f.measurable
  have hu_bd : ∀ y ∈ unitSquare, |u y| ≤ f.supNorm := fun y _ => abs_torusEmbed_le L f.abs_le_supNorm y
  have hW3₀_int : Integrable (fun ω => (W3₀ ω) ^ 2) (gffMeasure m hm) :=
    (Lp.memLp (wickSmearedLimit m hm (by omega : 1 ≤ 3) hu_meas f.supNorm_nonneg hu_bd)).integrable_sq.congr
      ((wickSmeared3LimitRep_ae_eq m hm hu_meas f.supNorm_nonneg hu_bd).symm.mono fun ω hω => by
        dsimp only [W3₀]; rw [hω])
  have hbound : ∀ N, ∫ ω, (wickSmeared m N 3 (fourierPartialSum N u) ω - W3₀ ω) ^ 2 ∂gffMeasure m hm ≤
      4 * (4 * wickConvConst m 3 + 24 * (gffEig m (0, 0))⁻¹ ^ 3) * (∫ y in unitSquare, (fourierPartialSum N u y - u y) ^ 2) +
      4 * (wickConvConst m 3 * (∫ y in unitSquare, (u y) ^ 2) * ((N : ℝ) + 1)⁻¹) := fun N => by
    have hP_cont : Continuous (fourierPartialSum N u) :=
      continuous_finsetSum (box2D N) fun j _ => (continuous_const (y := fourierCoeff2D u j)).mul (continuous_fourierBasis2D j)
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn hP_cont.continuousOn
    have hP_bd : ∀ y ∈ unitSquare, |fourierPartialSum N u y| ≤ max C 0 := fun y hy =>
      (by simpa [Real.norm_eq_abs] using hC y hy : |_| ≤ C).trans (le_max_left _ _)
    have hD_bd : ∀ y ∈ unitSquare, |fourierPartialSum N u y - u y| ≤ max C 0 + f.supNorm := fun y hy =>
      (abs_sub _ _).trans (add_le_add (hP_bd y hy) (hu_bd y hy))
    have hlin : ∀ ω, wickSmeared m N 3 (fourierPartialSum N u) ω - wickSmeared m N 3 u ω =
        wickSmeared m N 3 (fun y => fourierPartialSum N u y - u y) ω := fun ω => by
      unfold wickSmeared
      have hwc : Continuous (fun y => wickPoly 3 (gffVar m N) (gffCutoff N ω y)) :=
        (continuous_wickPoly 3 _).comp (continuous_finsetSum (box2D N) fun k _ => (continuous_const (y := ω k)).mul (continuous_fourierBasis2D k))
      obtain ⟨Cw, hCw⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn hwc.continuousOn
      have hi1 : IntegrableOn (fun y => wickPoly 3 (gffVar m N) (gffCutoff N ω y) * fourierPartialSum N u y) unitSquare volume :=
        (hwc.mul hP_cont).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      have hi2 : IntegrableOn (fun y => wickPoly 3 (gffVar m N) (gffCutoff N ω y) * u y) unitSquare volume :=
        (integrableOn_const (C := max Cw 0 * f.supNorm) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
          (hwc.measurable.mul hu_meas).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul ((by simpa [Real.norm_eq_abs] using hCw y hy : |_| ≤ Cw).trans (le_max_left _ _))
              (hu_bd y hy) (abs_nonneg _) (le_max_right _ _))
      rw [← integral_sub hi1 hi2]; exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    have hD_meas : Measurable (fun y => fourierPartialSum N u y - u y) := hP_cont.measurable.sub hu_meas
    have h1_int := (memLp_wickSmeared m hm N 3 hD_meas
      (add_nonneg (le_max_right _ _) f.supNorm_nonneg) hD_bd 2 (by simp)).integrable_sq
    have hWN_int := (memLp_wickSmeared m hm N 3 hu_meas f.supNorm_nonneg hu_bd 2 (by simp)).integrable_sq
    have hWP_int := (memLp_wickSmeared m hm N 3 hP_cont.measurable (le_max_right _ _) hP_bd 2 (by simp)).integrable_sq
    have hmeas_W : ∀ (g : ℝ × ℝ → ℝ) (hg : Measurable g) (K : ℝ) (hK : 0 ≤ K) (hgb : ∀ y ∈ unitSquare, |g y| ≤ K),
        Measurable (wickSmeared m N 3 g) := fun g hg K hK hgb => by
      obtain ⟨I, c, _, he⟩ := isModePoly_wickSmeared m N 3 hg hK hgb
      rw [show wickSmeared m N 3 g = fun ω => ∑ α ∈ I, c α * ∏ k : box2D N, (ω k.1) ^ (α k) from funext he]
      exact Finset.measurable_sum I fun β _ =>
        measurable_const.mul (Finset.measurable_prod _ fun k _ => (measurable_pi_apply k.1).pow_const (β k))
    have h2_int : Integrable (fun ω => (wickSmeared m N 3 u ω - W3₀ ω) ^ 2) (gffMeasure m hm) := by
      simpa using integrable_sub_pow_even 1 (hmeas_W u hu_meas f.supNorm f.supNorm_nonneg hu_bd)
        (measurable_wickSmeared3LimitRep m hm hu_meas f.supNorm_nonneg hu_bd) hWN_int hW3₀_int
    have hlhs_int : Integrable (fun ω => (wickSmeared m N 3 (fourierPartialSum N u) ω - W3₀ ω) ^ 2) (gffMeasure m hm) := by
      simpa using integrable_sub_pow_even 1 (hmeas_W _ hP_cont.measurable (max C 0) (le_max_right _ _) hP_bd)
        (measurable_wickSmeared3LimitRep m hm hu_meas f.supNorm_nonneg hu_bd) hWP_int hW3₀_int
    have hsplit := integral_mono hlhs_int ((h1_int.const_mul 4).add (h2_int.const_mul 4)) fun ω => by
      dsimp only [Pi.add_apply]
      have hsub : wickSmeared m N 3 (fourierPartialSum N u) ω - W3₀ ω =
          wickSmeared m N 3 (fun y => fourierPartialSum N u y - u y) ω + (wickSmeared m N 3 u ω - W3₀ ω) := by
        rw [← hlin ω]; ring
      rw [hsub]; have := add_pow_even_le 1 (wickSmeared m N 3 (fun y => fourierPartialSum N u y - u y) ω)
        (wickSmeared m N 3 u ω - W3₀ ω); norm_num at this; linarith
    have hadd := integral_add (h1_int.const_mul 4) (h2_int.const_mul 4)
    simp only [Pi.add_apply, integral_const_mul] at hadd hsplit
    have ht1 := integral_wickSmeared_three_sq_le m hm N hD_meas
      (add_nonneg (le_max_right _ _) f.supNorm_nonneg) hD_bd
    have ht2 : ∫ ω, (wickSmeared m N 3 u ω - W3₀ ω) ^ 2 ∂gffMeasure m hm ≤
        wickConvConst m 3 * (∫ y in unitSquare, (u y) ^ 2) * ((N : ℝ) + 1)⁻¹ := by
      have hnorm := norm_sq_wickSmearedLp_sub_limit_le m hm N (by omega : 1 ≤ 3) hu_meas f.supNorm_nonneg hu_bd
      have hsq : ‖wickSmearedLp m hm N 3 hu_meas f.supNorm_nonneg hu_bd -
          wickSmearedLimit m hm (by omega : 1 ≤ 3) hu_meas f.supNorm_nonneg hu_bd‖ ^ 2 =
          ∫ ω, (wickSmeared m N 3 u ω - W3₀ ω) ^ 2 ∂gffMeasure m hm := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (wickSmearedLp m hm N 3 hu_meas f.supNorm_nonneg hu_bd)
            (wickSmearedLimit m hm (by omega : 1 ≤ 3) hu_meas f.supNorm_nonneg hu_bd),
          MemLp.coeFn_toLp (memLp_wickSmeared m hm N 3 hu_meas f.supNorm_nonneg hu_bd 2 (by simp)),
          wickSmeared3LimitRep_ae_eq m hm hu_meas f.supNorm_nonneg hu_bd] with ω hsub h1 h2
        rw [hsub, Pi.sub_apply]; dsimp only [wickSmearedLp, W3₀]
        rw [h1, ← h2, RCLike.inner_apply, conj_trivial, sq]
      rwa [hsq] at hnorm
    linarith
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hbound ?_
  have h1 := (tendsto_fourierPartialSum_L2 L R hL f hf).const_mul (4 * (4 * wickConvConst m 3 + 24 * (gffEig m (0, 0))⁻¹ ^ 3))
  have hinv : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h2 := (hinv.const_mul (wickConvConst m 3 * ∫ y in unitSquare, (u y) ^ 2)).const_mul 4
  have h2' : Tendsto (fun N : ℕ => 4 * (wickConvConst m 3 * (∫ y in unitSquare, (u y) ^ 2) * ((N : ℝ) + 1)⁻¹)) atTop (nhds 0) := by
    simpa [mul_zero] using h2.congr fun N => by ring
  simpa [mul_zero, add_zero] using h1.add h2'

end

end EverythingIsALie.Bridge.Phi42D
