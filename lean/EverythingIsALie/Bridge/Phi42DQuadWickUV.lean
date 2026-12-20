/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DSchwingerDyson

/-!
# `L^{2q}` Product Convergence and Fourier-Projected Wick Limits

Provides reusable `L^{2q}` convergence lemmas for smeared Wick powers of arbitrary order `n ≥ 1`,
`phi4Measure` integrability from `L²(gffMeasure)`, `L⁸` convergence of linear field powers
`W_N(1, h)^p` (`p ≤ 2`), and `L²` convergence of Fourier-projected products
`W_N(d, v * fourierPartialSum N u) → :φ^d:(v * u)`.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

theorem measurable_wickSmeared_box2D (m : ℝ) (N n : ℕ) {f : ℝ × ℝ → ℝ}
    (hf_m : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ y ∈ unitSquare, |f y| ≤ M) :
    Measurable (wickSmeared m N n f) := by
  obtain ⟨I, c, _, he⟩ := isModePoly_wickSmeared m N n hf_m hM hf_bd
  rw [show wickSmeared m N n f = fun ω => ∑ α ∈ I, c α * ∏ k : box2D N, (ω k.1) ^ (α k) from funext he]
  exact Finset.measurable_sum I fun β _ =>
    measurable_const.mul (Finset.measurable_prod _ fun k _ => (measurable_pi_apply k.1).pow_const (β k))

/-- Product convergence in `L^{2q}` from convergence of both factors in `L^{4q}`. -/
theorem tendsto_L2q_mul_of_L4q {α : Type*} [MeasurableSpace α] {μ : Measure α} (q : ℕ)
    {A : ℕ → α → ℝ} {A₀ : α → ℝ} {B : ℕ → α → ℝ} {B₀ : α → ℝ}
    (hAm : ∀ N, Measurable (A N)) (hA0m : Measurable A₀)
    (hBm : ∀ N, Measurable (B N)) (hB0m : Measurable B₀)
    (hA4q : ∀ N, Integrable (fun ω => (A N ω) ^ (4 * q)) μ) (hA04q : Integrable (fun ω => (A₀ ω) ^ (4 * q)) μ)
    (hB4q : ∀ N, Integrable (fun ω => (B N ω) ^ (4 * q)) μ) (hB04q : Integrable (fun ω => (B₀ ω) ^ (4 * q)) μ)
    (hAlim : Tendsto (fun N => ∫ ω, (A N ω - A₀ ω) ^ (4 * q) ∂μ) atTop (nhds 0))
    (hBlim : Tendsto (fun N => ∫ ω, (B N ω - B₀ ω) ^ (4 * q) ∂μ) atTop (nhds 0)) :
    Tendsto (fun N => ∫ ω, (A N ω * B N ω - A₀ ω * B₀ ω) ^ (2 * q) ∂μ) atTop (nhds 0) := by
  let c2 : ℝ := (2 : ℝ) ^ (2 * q)
  let c4 : ℝ := (2 : ℝ) ^ (4 * q)
  have h4q : 4 * q = 2 * (2 * q) := by omega
  have hsq_eq : ∀ f : α → ℝ, (fun ω => ((f ω) ^ (2 * q)) ^ 2) = fun ω => (f ω) ^ (4 * q) :=
    fun _ => funext fun _ => by rw [← pow_mul]; congr 1; omega
  have hbd : ∀ N, ∫ ω, (A N ω * B N ω - A₀ ω * B₀ ω) ^ (2 * q) ∂μ ≤
      c2 * Real.sqrt (∫ ω, (A N ω - A₀ ω) ^ (4 * q) ∂μ) *
        Real.sqrt (c4 * (∫ ω, (B N ω - B₀ ω) ^ (4 * q) ∂μ) + c4 * (∫ ω, (B₀ ω) ^ (4 * q) ∂μ)) +
      c2 * Real.sqrt (∫ ω, (A₀ ω) ^ (4 * q) ∂μ) * Real.sqrt (∫ ω, (B N ω - B₀ ω) ^ (4 * q) ∂μ) := fun N => by
    have hdA : Integrable (fun ω => (A N ω - A₀ ω) ^ (4 * q)) μ := by
      rw [h4q]; exact integrable_sub_pow_even (2 * q) (hAm N) hA0m (by rw [← h4q]; exact hA4q N) (by rw [← h4q]; exact hA04q)
    have hdB : Integrable (fun ω => (B N ω - B₀ ω) ^ (4 * q)) μ := by
      rw [h4q]; exact integrable_sub_pow_even (2 * q) (hBm N) hB0m (by rw [← h4q]; exact hB4q N) (by rw [← h4q]; exact hB04q)
    have hAm' : Measurable (fun ω => (A N ω - A₀ ω) ^ (2 * q)) := ((hAm N).sub hA0m).pow_const (2 * q)
    have hBm' : Measurable (fun ω => (B N ω - B₀ ω) ^ (2 * q)) := ((hBm N).sub hB0m).pow_const (2 * q)
    have ht1 := integrable_mul_of_sq' hAm' ((hBm N).pow_const (2 * q))
      (by simpa only [hsq_eq] using hdA) (by simpa only [hsq_eq] using hB4q N)
    have ht2 := integrable_mul_of_sq' (hA0m.pow_const (2 * q)) hBm'
      (by simpa only [hsq_eq] using hA04q) (by simpa only [hsq_eq] using hdB)
    have hpt : ∀ ω, (A N ω * B N ω - A₀ ω * B₀ ω) ^ (2 * q) ≤
        c2 * ((A N ω - A₀ ω) ^ (2 * q) * (B N ω) ^ (2 * q)) +
        c2 * ((A₀ ω) ^ (2 * q) * (B N ω - B₀ ω) ^ (2 * q)) := fun ω => by
      have h1 : A N ω * B N ω - A₀ ω * B₀ ω = (A N ω - A₀ ω) * B N ω + A₀ ω * (B N ω - B₀ ω) := by ring
      rw [h1]; have := add_pow_even_le q ((A N ω - A₀ ω) * B N ω) (A₀ ω * (B N ω - B₀ ω))
      simp only [mul_pow, mul_add] at this; exact this
    have hlhs : Integrable (fun ω => (A N ω * B N ω - A₀ ω * B₀ ω) ^ (2 * q)) μ :=
      ((ht1.const_mul c2).add (ht2.const_mul c2)).mono'
        ((((hAm N).mul (hBm N)).sub (hA0m.mul hB0m)).pow_const (2 * q)).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          have hnn : 0 ≤ (A N ω * B N ω - A₀ ω * B₀ ω) ^ (2 * q) := by rw [pow_mul]; positivity
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]; dsimp only [Pi.add_apply]; exact hpt ω)
    have hle := integral_mono hlhs ((ht1.const_mul c2).add (ht2.const_mul c2)) fun ω => by
      dsimp only [Pi.add_apply]; exact hpt ω
    have hadd := integral_add (ht1.const_mul c2) (ht2.const_mul c2)
    simp only [Pi.add_apply, integral_const_mul] at hadd hle
    have hcs1 := integral_mul_cauchy_schwarz hAm' ((hBm N).pow_const (2 * q))
      (by simpa only [hsq_eq] using hdA) (by simpa only [hsq_eq] using hB4q N)
    have hcs2 := integral_mul_cauchy_schwarz (hA0m.pow_const (2 * q)) hBm'
      (by simpa only [hsq_eq] using hA04q) (by simpa only [hsq_eq] using hdB)
    simp only [hsq_eq] at hcs1 hcs2
    have hnn1 : 0 ≤ ∫ ω, (A N ω - A₀ ω) ^ (2 * q) * (B N ω) ^ (2 * q) ∂μ :=
      integral_nonneg fun ω => by rw [pow_mul, pow_mul]; positivity
    have hnn2 : 0 ≤ ∫ ω, (A₀ ω) ^ (2 * q) * (B N ω - B₀ ω) ^ (2 * q) ∂μ :=
      integral_nonneg fun ω => by rw [pow_mul, pow_mul]; positivity
    have hr1 : ∫ ω, (A N ω - A₀ ω) ^ (2 * q) * (B N ω) ^ (2 * q) ∂μ ≤
        Real.sqrt (∫ ω, (A N ω - A₀ ω) ^ (4 * q) ∂μ) * Real.sqrt (∫ ω, (B N ω) ^ (4 * q) ∂μ) := by
      rw [← Real.sqrt_sq hnn1, ← Real.sqrt_mul (integral_nonneg fun ω => by rw [h4q, pow_mul]; positivity)]
      exact Real.sqrt_le_sqrt hcs1
    have hr2 : ∫ ω, (A₀ ω) ^ (2 * q) * (B N ω - B₀ ω) ^ (2 * q) ∂μ ≤
        Real.sqrt (∫ ω, (A₀ ω) ^ (4 * q) ∂μ) * Real.sqrt (∫ ω, (B N ω - B₀ ω) ^ (4 * q) ∂μ) := by
      rw [← Real.sqrt_sq hnn2, ← Real.sqrt_mul (integral_nonneg fun ω => by rw [h4q, pow_mul]; positivity)]
      exact Real.sqrt_le_sqrt hcs2
    have hBbd : ∫ ω, (B N ω) ^ (4 * q) ∂μ ≤
        c4 * (∫ ω, (B N ω - B₀ ω) ^ (4 * q) ∂μ) + c4 * (∫ ω, (B₀ ω) ^ (4 * q) ∂μ) := by
      have hsub := integral_pow_even_le_sub_add (2 * q) (hBm N) hB0m
        (by rw [← h4q]; exact hB4q N) (by rw [← h4q]; exact hB04q)
      simpa only [← h4q, c4] using hsub
    have hc2_nn : 0 ≤ c2 := by positivity
    have hr1' := hr1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hBbd) (Real.sqrt_nonneg _))
    nlinarith
  refine squeeze_zero (fun _ => integral_nonneg fun _ => by rw [pow_mul]; positivity) hbd ?_
  have h1 : Tendsto (fun N => Real.sqrt (∫ ω, (A N ω - A₀ ω) ^ (4 * q) ∂μ)) atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hAlim
  have h2 : Tendsto (fun N => Real.sqrt (c4 * (∫ ω, (B N ω - B₀ ω) ^ (4 * q) ∂μ) + c4 * (∫ ω, (B₀ ω) ^ (4 * q) ∂μ)))
      atTop (nhds (Real.sqrt (c4 * (∫ ω, (B₀ ω) ^ (4 * q) ∂μ)))) := by
    simpa only [Function.comp_def, mul_zero, zero_add] using (Real.continuous_sqrt.tendsto _).comp
      ((hBlim.const_mul c4).add tendsto_const_nhds)
  have h3 : Tendsto (fun N => Real.sqrt (∫ ω, (B N ω - B₀ ω) ^ (4 * q) ∂μ)) atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hBlim
  simpa [zero_mul, mul_zero, add_zero] using ((h1.const_mul c2).mul h2).add (h3.const_mul _)

/-- General `L^{2q}` convergence and integrability of continuum smeared Wick powers of order `n ≥ 1`. -/
theorem tendsto_wickSmeared_pow2q (m : ℝ) (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) (q : ℕ) (hq : 1 ≤ q)
    {f : ℝ × ℝ → ℝ} (hf_m : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ y ∈ unitSquare, |f y| ≤ M)
    {W₀ : GFFSample → ℝ} (hW₀_m : Measurable W₀)
    (hW₀_ae : W₀ =ᵐ[gffMeasure m hm] (wickSmearedLimit m hm hn hf_m hM hf_bd : GFFSample → ℝ)) :
    Integrable (fun ω => (W₀ ω) ^ (2 * q)) (gffMeasure m hm) ∧
    Tendsto (fun N => ∫ ω, (wickSmeared m N n f ω - W₀ ω) ^ (2 * q) ∂gffMeasure m hm) atTop (nhds 0) := by
  have hhc := fun N => gff_hypercontractivity_wickSmeared_sub_limit m hm N hn q hq hf_m hM hf_bd hW₀_ae
  have hW0_int : Integrable (fun ω => (wickSmeared m 0 n f ω) ^ (2 * q)) (gffMeasure m hm) :=
    memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all (memLp_wickSmeared m hm 0 n hf_m hM hf_bd) (2 * q) 1 (by simp))
  have hL_int : Integrable (fun ω => (W₀ ω) ^ (2 * q)) (gffMeasure m hm) := by
    refine (((hhc 0).1.add hW0_int).const_mul ((2 : ℝ) ^ (2 * q))).mono' (hW₀_m.pow_const (2 * q)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    have hnn : 0 ≤ (W₀ ω) ^ (2 * q) := by rw [pow_mul]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]; dsimp only [Pi.add_apply]
    simpa only [sub_add_cancel] using add_pow_even_le q (W₀ ω - wickSmeared m 0 n f ω) (wickSmeared m 0 n f ω)
  refine ⟨hL_int, ?_⟩
  have hev : ∀ N, (fun ω => (wickSmeared m N n f ω - W₀ ω) ^ (2 * q)) =
      fun ω => (W₀ ω - wickSmeared m N n f ω) ^ (2 * q) := fun N => funext fun ω => by
    rw [pow_mul, pow_mul, show (wickSmeared m N n f ω - W₀ ω) ^ 2 = (W₀ ω - wickSmeared m N n f ω) ^ 2 by ring]
  simp_rw [hev]
  refine squeeze_zero (fun N => integral_nonneg fun ω => by rw [pow_mul]; positivity) (fun N => (hhc N).2) ?_
  have hinv : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hinner := ((hinv.const_mul (wickConvConst m n * ∫ x in unitSquare, f x ^ 2)).const_mul ((2 * (q : ℝ) - 1) ^ n)).pow q
  have h0 : (((2 * (q : ℝ) - 1) ^ n * (wickConvConst m n * (∫ x in unitSquare, f x ^ 2) * 0)) ^ q) = 0 := by
    simp [zero_pow (by omega : q ≠ 0)]
  rw [h0] at hinner; exact hinner.congr fun N => by ring

/-- Any measurable function in `L²(gffMeasure)` is integrable with respect to `phi4Measure`. -/
theorem integrable_phi4Measure_of_gff_sq {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {F : GFFSample → ℝ} (hF_m : Measurable F)
    (hF_sq : Integrable (fun ω => (F ω) ^ 2) (gffMeasure m hm)) :
    Integrable F (phi4Measure m hm lam hlam) := by
  unfold phi4Measure
  refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  have hdens_m : Measurable (fun ω => Real.toNNReal (Real.exp (-lam * wickActionLimitRep m hm ω))) :=
    (Real.continuous_exp.measurable.comp ((measurable_wickActionLimitRep m hm).const_mul (-lam))).real_toNNReal
  have hnn : (fun ω => ENNReal.ofReal (Real.exp (-lam * wickActionLimitRep m hm ω))) =
      fun ω => ((Real.toNNReal (Real.exp (-lam * wickActionLimitRep m hm ω)) : ℝ≥0) : ℝ≥0∞) := rfl
  rw [hnn, integrable_withDensity_iff_integrable_smul hdens_m]
  have hE_sq : Integrable (fun ω => (Real.exp (-lam * wickActionLimitRep m hm ω)) ^ 2) (gffMeasure m hm) :=
    (integrable_exp_neg_wickActionLimit m hm (α := 2 * lam) (by positivity)).1.congr
      (Eventually.of_forall fun ω => by dsimp only; rw [sq, ← Real.exp_add]; congr 1; ring)
  exact (integrable_mul_of_sq'
    (Real.continuous_exp.measurable.comp ((measurable_wickActionLimitRep m hm).const_mul (-lam)))
    hF_m hE_sq hF_sq).congr (Eventually.of_forall fun ω => by
      simp [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos _).le])

/-- Any measurable observable with finite `2 * max r 1`-th GFF moment has integrable `r`-th power under `phi4Measure`. -/
theorem integrable_phi4Measure_pow_of_gff {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {F : GFFSample → ℝ} (hF_m : Measurable F) (r : ℕ)
    (hF_hi : Integrable (fun ω => (F ω) ^ (2 * max r 1)) (gffMeasure m hm)) :
    Integrable (fun ω => (F ω) ^ r) (phi4Measure m hm lam hlam) := by
  refine integrable_phi4Measure_of_gff_sq hm hlam (hF_m.pow_const r) ?_
  refine (hF_hi.add (integrable_const (1 : ℝ))).mono' ((hF_m.pow_const r).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← pow_mul]; dsimp only [Pi.add_apply]
  have hmul : r * 2 ≤ 2 * max r 1 := by omega
  rcases le_or_gt |F ω| 1 with h1 | h1
  · have hle : (F ω) ^ (r * 2) ≤ 1 := by
      rw [show r * 2 = 2 * r by omega, pow_mul, ← sq_abs, ← pow_mul]
      exact pow_le_one₀ (abs_nonneg _) h1
    linarith [show 0 ≤ (F ω) ^ (2 * max r 1) by rw [pow_mul]; positivity]
  · have hle : (F ω) ^ (r * 2) ≤ (F ω) ^ (2 * max r 1) := by
      rw [show r * 2 = 2 * r by omega, pow_mul, pow_mul, ← sq_abs, ← pow_mul, ← pow_mul]
      exact pow_le_pow_right₀ h1.le (by omega)
    linarith

/-- `L⁸` UV convergence of smeared linear field powers `W_N(1, h)^p → phiSmeared(h)^p` for `p ≤ 2`. -/
theorem tendsto_wickSmeared_one_pow_L8 (m : ℝ) (hm : 0 < m)
    {h : ℝ × ℝ → ℝ} (hh_m : Measurable h) {M : ℝ} (hM : 0 ≤ M) (hh_bd : ∀ y ∈ unitSquare, |h y| ≤ M)
    (p : ℕ) (hp : p ≤ 2) :
    Integrable (fun ω => ((phiSmeared m hm hh_m hM hh_bd ω) ^ p) ^ 8) (gffMeasure m hm) ∧
    Tendsto (fun N => ∫ ω, ((wickSmeared m N 1 h ω) ^ p - (phiSmeared m hm hh_m hM hh_bd ω) ^ p) ^ 8 ∂gffMeasure m hm)
      atTop (nhds 0) := by
  match p with
  | 0 => simp
  | 1 => simpa using tendsto_wickSmeared_one_pow2q m hm 4 (by omega) hh_m hM hh_bd
  | 2 =>
    have h8 := tendsto_wickSmeared_one_pow2q m hm 8 (by omega) hh_m hM hh_bd
    have hX_int : ∀ N, Integrable (fun ω => (wickSmeared m N 1 h ω) ^ 16) (gffMeasure m hm) := fun N =>
      memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all (memLp_wickSmeared m hm N 1 hh_m hM hh_bd) 16 1 (by simp))
    refine ⟨by simpa only [← pow_mul] using h8.1, ?_⟩
    have hmul := tendsto_L2q_mul_of_L4q 4
      (fun N => measurable_wickSmeared_box2D m N 1 hh_m hM hh_bd) (measurable_phiSmeared m hm hh_m hM hh_bd)
      (fun N => measurable_wickSmeared_box2D m N 1 hh_m hM hh_bd) (measurable_phiSmeared m hm hh_m hM hh_bd)
      hX_int h8.1 hX_int h8.1 h8.2 h8.2
    simpa only [sq] using hmul
  | p + 3 => omega

/-- Uniform `L²` bound on `wickSmeared m N d h` in terms of `∫ h²` for every `d ≥ 1`. -/
theorem integral_wickSmeared_sq_le (m : ℝ) (hm : 0 < m) (N : ℕ) {d : ℕ} (hd : 1 ≤ d)
    {h : ℝ × ℝ → ℝ} (hh_m : Measurable h) {M : ℝ} (hM : 0 ≤ M) (hh_bd : ∀ y ∈ unitSquare, |h y| ≤ M) :
    ∫ ω, (wickSmeared m N d h ω) ^ 2 ∂gffMeasure m hm ≤
      (4 * wickConvConst m d + 4 * (d.factorial : ℝ) * (gffEig m (0, 0))⁻¹ ^ d) * ∫ y in unitSquare, (h y) ^ 2 := by
  have hWN := (memLp_wickSmeared m hm N d hh_m hM hh_bd 2 (by simp)).integrable_sq
  have hW0 := (memLp_wickSmeared m hm 0 d hh_m hM hh_bd 2 (by simp)).integrable_sq
  have hsub1 : ∫ ω, (wickSmeared m N d h ω - wickSmeared m 0 d h ω) ^ 2 ∂gffMeasure m hm ≤
      wickConvConst m d * ∫ y in unitSquare, (h y) ^ 2 := by
    simpa using integral_wickSmeared_sub_sq_le m hm (Nat.zero_le N) hd hh_m hM hh_bd
  have h0_eq : ∫ ω, (wickSmeared m 0 d h ω) ^ 2 ∂gffMeasure m hm =
      (d.factorial : ℝ) * (gffEig m (0, 0))⁻¹ ^ d * (∫ y in unitSquare, h y) ^ 2 := by
    have hmul := integral_wickSmeared_mul m hm (le_refl 0) d d hh_m hh_m hM hM hh_bd hh_bd
    simp only [↓reduceIte] at hmul
    have hbox0 : box2D 0 = {(0, 0)} := by ext ⟨a, b⟩; simp [box2D]
    have hcov0 : ∀ x y, gffCov m 0 x y = (gffEig m (0, 0))⁻¹ := fun x y => by simp [gffCov, hbox0]
    rw [show (fun ω => (wickSmeared m 0 d h ω) ^ 2) = fun ω => wickSmeared m 0 d h ω * wickSmeared m 0 d h ω from
      funext fun _ => sq _, hmul]
    simp_rw [hcov0]
    have hinner : ∀ x, ∫ y in unitSquare, (gffEig m (0, 0))⁻¹ ^ d * (h x * h y) =
        ((gffEig m (0, 0))⁻¹ ^ d * ∫ y in unitSquare, h y) * h x := fun x => by
      rw [show (fun y => (gffEig m (0, 0))⁻¹ ^ d * (h x * h y)) = fun y => ((gffEig m (0, 0))⁻¹ ^ d * h x) * h y from
        funext fun _ => by ring, integral_const_mul]; ring
    simp_rw [hinner, integral_const_mul]; ring
  have hcs_h : (∫ y in unitSquare, h y) ^ 2 ≤ ∫ y in unitSquare, (h y) ^ 2 := by
    have hint_h2 : IntegrableOn (fun y => (h y) ^ 2) unitSquare volume :=
      (integrableOn_const (C := M ^ 2) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
        (hh_m.pow_const 2).aestronglyMeasurable ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hh_bd y hy) 2)
    simpa [Measure.real_def, volume_unitSquare] using
      integral_mul_cauchy_schwarz (μ := volume.restrict unitSquare) (Y := fun _ => (1 : ℝ)) hh_m measurable_const
        hint_h2 (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top))
  have h0_le : ∫ ω, (wickSmeared m 0 d h ω) ^ 2 ∂gffMeasure m hm ≤
      (d.factorial : ℝ) * (gffEig m (0, 0))⁻¹ ^ d * ∫ y in unitSquare, (h y) ^ 2 := by
    rw [h0_eq]; exact mul_le_mul_of_nonneg_left hcs_h (by have := gffEig_pos hm (0, 0); positivity)
  have hsplit := integral_pow_even_le_sub_add 1 (measurable_wickSmeared_box2D m N d hh_m hM hh_bd)
    (measurable_wickSmeared_box2D m 0 d hh_m hM hh_bd) hWN hW0
  norm_num at hsplit; linarith

/-- `L²` convergence of `wickSmeared m N d (v * fourierPartialSum N u)` to `:φ^d:(v * u)`. -/
theorem tendsto_wickSmeared_mul_fourierPartialSum_L2 (L R : ℕ) (hL : 2 * R + 2 ≤ L)
    (m : ℝ) (hm : 0 < m) {d : ℕ} (hd : 1 ≤ d) (f g : TestFnR2) (hg : g.SupportedIn R)
    {W₀ : GFFSample → ℝ} (hW₀_m : Measurable W₀)
    (hW₀_ae : W₀ =ᵐ[gffMeasure m hm] (wickSmearedLimit m hm hd
      (show Measurable (fun y => torusEmbed L f.toFun y * torusEmbed L g.toFun y) from
        (measurable_torusEmbed L f.measurable).mul (measurable_torusEmbed L g.measurable))
      (mul_nonneg f.supNorm_nonneg g.supNorm_nonneg)
      (fun y _ => by
        rw [abs_mul]
        exact mul_le_mul (abs_torusEmbed_le L f.abs_le_supNorm y)
          (abs_torusEmbed_le L g.abs_le_supNorm y) (abs_nonneg _) f.supNorm_nonneg) : GFFSample → ℝ)) :
    let u := torusEmbed L g.toFun
    let v := torusEmbed L f.toFun
    Tendsto (fun N => ∫ ω, (wickSmeared m N d (fun y => v y * fourierPartialSum N u y) ω - W₀ ω) ^ 2 ∂gffMeasure m hm)
      atTop (nhds 0) := by
  intro u v
  have hu_m : Measurable u := measurable_torusEmbed L g.measurable
  have hv_m : Measurable v := measurable_torusEmbed L f.measurable
  have hvu_m : Measurable (fun y => v y * u y) := hv_m.mul hu_m
  have hvu_bd : ∀ y ∈ unitSquare, |v y * u y| ≤ f.supNorm * g.supNorm := fun y _ => by
    rw [abs_mul]; exact mul_le_mul (abs_torusEmbed_le L f.abs_le_supNorm y)
      (abs_torusEmbed_le L g.abs_le_supNorm y) (abs_nonneg _) f.supNorm_nonneg
  have hW₀_int : Integrable (fun ω => (W₀ ω) ^ 2) (gffMeasure m hm) :=
    (Lp.memLp (wickSmearedLimit m hm hd hvu_m (mul_nonneg f.supNorm_nonneg g.supNorm_nonneg) hvu_bd)).integrable_sq.congr
      (hW₀_ae.symm.mono fun ω hω => by simp only [hω])
  have hbound : ∀ N, ∫ ω, (wickSmeared m N d (fun y => v y * fourierPartialSum N u y) ω - W₀ ω) ^ 2 ∂gffMeasure m hm ≤
      4 * (4 * wickConvConst m d + 4 * (d.factorial : ℝ) * (gffEig m (0, 0))⁻¹ ^ d) * f.supNorm ^ 2 *
        (∫ y in unitSquare, (fourierPartialSum N u y - u y) ^ 2) +
      4 * (wickConvConst m d * (∫ y in unitSquare, (v y * u y) ^ 2) * ((N : ℝ) + 1)⁻¹) := fun N => by
    have hP_cont : Continuous (fourierPartialSum N u) :=
      continuous_finsetSum (box2D N) fun j _ => (continuous_const (y := fourierCoeff2D u j)).mul (continuous_fourierBasis2D j)
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn hP_cont.continuousOn
    have hP_bd : ∀ y ∈ unitSquare, |fourierPartialSum N u y| ≤ max C 0 := fun y hy =>
      (by simpa [Real.norm_eq_abs] using hC y hy : |_| ≤ C).trans (le_max_left _ _)
    have hvP_bd : ∀ y ∈ unitSquare, |v y * fourierPartialSum N u y| ≤ f.supNorm * max C 0 := fun y hy => by
      rw [abs_mul]; exact mul_le_mul (abs_torusEmbed_le L f.abs_le_supNorm y) (hP_bd y hy) (abs_nonneg _) f.supNorm_nonneg
    have hD_bd : ∀ y ∈ unitSquare, |v y * (fourierPartialSum N u y - u y)| ≤ f.supNorm * (max C 0 + g.supNorm) := fun y hy => by
      rw [abs_mul]; exact mul_le_mul (abs_torusEmbed_le L f.abs_le_supNorm y)
        ((abs_sub _ _).trans (add_le_add (hP_bd y hy) (abs_torusEmbed_le L g.abs_le_supNorm y))) (abs_nonneg _) f.supNorm_nonneg
    have hD_m : Measurable (fun y => v y * (fourierPartialSum N u y - u y)) := hv_m.mul (hP_cont.measurable.sub hu_m)
    have hlin : ∀ ω, wickSmeared m N d (fun y => v y * fourierPartialSum N u y) ω - wickSmeared m N d (fun y => v y * u y) ω =
        wickSmeared m N d (fun y => v y * (fourierPartialSum N u y - u y)) ω := fun ω => by
      unfold wickSmeared
      have hwc : Continuous (fun y => wickPoly d (gffVar m N) (gffCutoff N ω y)) :=
        (continuous_wickPoly d _).comp (continuous_finsetSum (box2D N) fun k _ => (continuous_const (y := ω k)).mul (continuous_fourierBasis2D k))
      obtain ⟨Cw, hCw⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn hwc.continuousOn
      have hi1 : IntegrableOn (fun y => wickPoly d (gffVar m N) (gffCutoff N ω y) * (v y * fourierPartialSum N u y)) unitSquare volume :=
        (integrableOn_const (C := max Cw 0 * (f.supNorm * max C 0)) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
          (hwc.measurable.mul (hv_m.mul hP_cont.measurable)).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul ((by simpa [Real.norm_eq_abs] using hCw y hy : |_| ≤ Cw).trans (le_max_left _ _))
              (hvP_bd y hy) (abs_nonneg _) (le_max_right _ _))
      have hi2 : IntegrableOn (fun y => wickPoly d (gffVar m N) (gffCutoff N ω y) * (v y * u y)) unitSquare volume :=
        (integrableOn_const (C := max Cw 0 * (f.supNorm * g.supNorm)) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
          (hwc.measurable.mul hvu_m).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul ((by simpa [Real.norm_eq_abs] using hCw y hy : |_| ≤ Cw).trans (le_max_left _ _))
              (hvu_bd y hy) (abs_nonneg _) (le_max_right _ _))
      rw [← integral_sub hi1 hi2]; exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    have h1_int := (memLp_wickSmeared m hm N d hD_m (mul_nonneg f.supNorm_nonneg (add_nonneg (le_max_right _ _) g.supNorm_nonneg)) hD_bd 2 (by simp)).integrable_sq
    have hWN_int := (memLp_wickSmeared m hm N d hvu_m (mul_nonneg f.supNorm_nonneg g.supNorm_nonneg) hvu_bd 2 (by simp)).integrable_sq
    have hvP_m : Measurable (fun y => v y * fourierPartialSum N u y) := hv_m.mul hP_cont.measurable
    have hWP_int := (memLp_wickSmeared m hm N d hvP_m (mul_nonneg f.supNorm_nonneg (le_max_right _ _)) hvP_bd 2 (by simp)).integrable_sq
    have h2_int : Integrable (fun ω => (wickSmeared m N d (fun y => v y * u y) ω - W₀ ω) ^ 2) (gffMeasure m hm) := by
      simpa using integrable_sub_pow_even 1 (measurable_wickSmeared_box2D m N d hvu_m (mul_nonneg f.supNorm_nonneg g.supNorm_nonneg) hvu_bd) hW₀_m hWN_int hW₀_int
    have hlhs_int : Integrable (fun ω => (wickSmeared m N d (fun y => v y * fourierPartialSum N u y) ω - W₀ ω) ^ 2) (gffMeasure m hm) := by
      simpa using integrable_sub_pow_even 1 (measurable_wickSmeared_box2D m N d hvP_m (mul_nonneg f.supNorm_nonneg (le_max_right _ _)) hvP_bd) hW₀_m hWP_int hW₀_int
    have hsplit := integral_mono hlhs_int ((h1_int.const_mul 4).add (h2_int.const_mul 4)) fun ω => by
      dsimp only [Pi.add_apply]
      have hsub : wickSmeared m N d (fun y => v y * fourierPartialSum N u y) ω - W₀ ω =
          wickSmeared m N d (fun y => v y * (fourierPartialSum N u y - u y)) ω + (wickSmeared m N d (fun y => v y * u y) ω - W₀ ω) := by
        rw [← hlin ω]; ring
      rw [hsub]; have := add_pow_even_le 1 (wickSmeared m N d (fun y => v y * (fourierPartialSum N u y - u y)) ω)
        (wickSmeared m N d (fun y => v y * u y) ω - W₀ ω); norm_num at this; linarith
    have hadd := integral_add (h1_int.const_mul 4) (h2_int.const_mul 4)
    simp only [Pi.add_apply, integral_const_mul] at hadd hsplit
    have ht1 := integral_wickSmeared_sq_le m hm N hd hD_m (mul_nonneg f.supNorm_nonneg (add_nonneg (le_max_right _ _) g.supNorm_nonneg)) hD_bd
    have hL2_v : ∫ y in unitSquare, (v y * (fourierPartialSum N u y - u y)) ^ 2 ≤
        f.supNorm ^ 2 * ∫ y in unitSquare, (fourierPartialSum N u y - u y) ^ 2 := by
      have hiD : IntegrableOn (fun y => (fourierPartialSum N u y - u y) ^ 2) unitSquare volume :=
        (integrableOn_const (C := (max C 0 + g.supNorm) ^ 2) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
          ((hP_cont.measurable.sub hu_m).pow_const 2).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hP_bd y hy) (abs_torusEmbed_le L g.abs_le_supNorm y))) 2)
      have hivD : IntegrableOn (fun y => (v y * (fourierPartialSum N u y - u y)) ^ 2) unitSquare volume :=
        (hiD.const_mul (f.supNorm ^ 2)).mono' (hD_m.pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow, ← sq_abs (v y)]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (abs_torusEmbed_le L f.abs_le_supNorm y) 2) (sq_nonneg _))
      rw [← integral_const_mul]
      exact integral_mono hivD (hiD.const_mul (f.supNorm ^ 2)) fun y => by
        rw [mul_pow, ← sq_abs (v y)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (abs_torusEmbed_le L f.abs_le_supNorm y) 2) (sq_nonneg _)
    have ht2 : ∫ ω, (wickSmeared m N d (fun y => v y * u y) ω - W₀ ω) ^ 2 ∂gffMeasure m hm ≤
        wickConvConst m d * (∫ y in unitSquare, (v y * u y) ^ 2) * ((N : ℝ) + 1)⁻¹ := by
      have hnorm := norm_sq_wickSmearedLp_sub_limit_le m hm N hd hvu_m (mul_nonneg f.supNorm_nonneg g.supNorm_nonneg) hvu_bd
      have hsq : ‖wickSmearedLp m hm N d hvu_m (mul_nonneg f.supNorm_nonneg g.supNorm_nonneg) hvu_bd -
          wickSmearedLimit m hm hd hvu_m (mul_nonneg f.supNorm_nonneg g.supNorm_nonneg) hvu_bd‖ ^ 2 =
          ∫ ω, (wickSmeared m N d (fun y => v y * u y) ω - W₀ ω) ^ 2 ∂gffMeasure m hm := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (wickSmearedLp m hm N d hvu_m (mul_nonneg f.supNorm_nonneg g.supNorm_nonneg) hvu_bd)
            (wickSmearedLimit m hm hd hvu_m (mul_nonneg f.supNorm_nonneg g.supNorm_nonneg) hvu_bd),
          MemLp.coeFn_toLp (memLp_wickSmeared m hm N d hvu_m (mul_nonneg f.supNorm_nonneg g.supNorm_nonneg) hvu_bd 2 (by simp)),
          hW₀_ae] with ω hsub h1 h2
        rw [hsub, Pi.sub_apply]; dsimp only [wickSmearedLp]; rw [h1, ← h2, RCLike.inner_apply, conj_trivial, sq]
      rwa [hsq] at hnorm
    have hc_nn : 0 ≤ 4 * wickConvConst m d + 4 * (d.factorial : ℝ) * (gffEig m (0, 0))⁻¹ ^ d := by
      have hwc : 0 ≤ wickConvConst m d := by
        have := integral_wickSmeared_sub_sq_le m hm (le_refl 0) hd (f := fun _ => 1) measurable_const zero_le_one (fun _ _ => by simp)
        simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), integral_zero, one_pow, setIntegral_const,
          Measure.real_def, volume_unitSquare, ENNReal.toReal_one, smul_eq_mul, mul_one] at this
        have hpos : (0 : ℝ) < ((0 : ℕ) : ℝ) + 1 := by norm_num
        nlinarith [inv_pos.mpr hpos]
      have := gffEig_pos hm (0, 0); positivity
    have ht1' := ht1.trans (mul_le_mul_of_nonneg_left hL2_v hc_nn)
    linarith
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hbound ?_
  have h1 := (tendsto_fourierPartialSum_L2 L R hL g hg).const_mul
    (4 * (4 * wickConvConst m d + 4 * (d.factorial : ℝ) * (gffEig m (0, 0))⁻¹ ^ d) * f.supNorm ^ 2)
  have hinv : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h2_raw := (hinv.const_mul (wickConvConst m d * ∫ y in unitSquare, (v y * u y) ^ 2)).const_mul 4
  have h2 : Tendsto (fun N : ℕ => 4 * (wickConvConst m d * (∫ y in unitSquare, (v y * u y) ^ 2) * ((N : ℝ) + 1)⁻¹)) atTop (nhds 0) := by
    simpa [mul_zero] using h2_raw.congr fun N => by ring
  simpa [mul_zero, add_zero] using h1.add h2

end

end EverythingIsALie.Bridge.Phi42D
