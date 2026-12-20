/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DHypercontractivity

/-!
# Nelson's Estimate, Exponential Integrability `e^{-lam V} ∈ L^p`, and Boltzmann-Weight `L^p` Convergence

Proves Nelson's exponential integrability theorem for the 2D Euclidean `φ⁴₂` interaction
`V = ∫_{[0,1]²} :φ⁴(x): dx` (and for any nonnegative smeared interaction `∫ :φ⁴: f` with
`0 ≤ f ≤ 1`), uniformly across all UV cutoffs `N : ℕ`:

1. **Pointwise Wick lower bound (`wickPoly_four_ge`, `wickSmeared_four_ge_log`):**
   `wickPoly 4 v t = (t² - 3 v)² - 6 v² ≥ -6 v²`, yielding
   `wickSmeared m N 4 f ω ≥ -nelsonLogConst m * (1 + log (N + 1))²` for every `0 ≤ f ≤ 1`.
2. **Nelson super-exponential lower tail (`nelson_tail_bound_abstract`):** combines the pointwise
   lower bound, Markov's inequality, and sharp fourth-chaos hypercontractivity to obtain
   `μ({X ≤ -(A (1 + log(N + 1))² + 1)}) ≤ 2 exp (-c (N + 1)^{1/4})`.
3. **Nelson's Theorem (`integrable_exp_neg_wickActionLimit`, `integrable_exp_neg_wickSmearedLimit`,
   `integrable_exp_neg_wickAction_uniform`):** proves `Integrable (fun ω => Real.exp (-α * V ω))`
   for EVERY `m > 0` and EVERY `α ≥ 0`, with a uniform bound across all UV cutoffs `N : ℕ`.
4. **Boltzmann-weight `L^p` convergence (`tendsto_integral_abs_exp_sub_pow`):** proves
   `e^{-lam V_N} → e^{-lam V}` in `L^p(gffMeasure m hm)` for every `lam ≥ 0` and every `p ≥ 1`.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Pointwise Fourth-Order Wick Lower Bound and Logarithmic UV Growth -/

/-- Pointwise algebraic lower bound `W_4(v, t) = (t² - 3 v)² - 6 v² ≥ -6 v²`. -/
theorem wickPoly_four_ge (v t : ℝ) : -6 * v ^ 2 ≤ wickPoly 4 v t := by
  rw [wickPoly_four]; nlinarith [sq_nonneg (t ^ 2 - 3 * v)]

/-- Explicit logarithmic-growth constant `A_m = 6 (m⁻² + 2 / π²)²` in Nelson's lower bound. -/
def nelsonLogConst (m : ℝ) : ℝ := 6 * ((m ^ 2)⁻¹ + 2 / Real.pi ^ 2) ^ 2

theorem nelsonLogConst_pos {m : ℝ} (hm : 0 < m) : 0 < nelsonLogConst m := by
  unfold nelsonLogConst; positivity

private lemma integrableOn_unitSquare_of_bd {f : ℝ × ℝ → ℝ} (hf : Measurable f) {M : ℝ}
    (hbd : ∀ x ∈ unitSquare, |f x| ≤ M) : IntegrableOn f unitSquare volume :=
  (integrableOn_const (C := M) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono' hf.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_unitSquare).mono fun x hx => by simpa [Real.norm_eq_abs] using hbd x hx)

/-- Pointwise lower bound on any nonnegative smeared fourth Wick power `∫ :φ_N⁴: f`. -/
theorem wickSmeared_four_ge (m : ℝ) (N : ℕ) {f : ℝ × ℝ → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (_hM : 0 ≤ M) (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M)
    (hf_nonneg : ∀ x ∈ unitSquare, 0 ≤ f x) (ω : GFFSample) :
    -6 * (gffVar m N) ^ 2 * (∫ x in unitSquare, f x) ≤ wickSmeared m N 4 f ω := by
  have hcont : Continuous fun x : ℝ × ℝ => wickPoly 4 (gffVar m N) (gffCutoff N ω x) :=
    (continuous_wickPoly 4 _).comp (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_fourierBasis2D k))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn hcont.continuousOn
  have hwick_int : IntegrableOn (fun x => wickPoly 4 (gffVar m N) (gffCutoff N ω x) * f x) unitSquare volume :=
    integrableOn_unitSquare_of_bd (hcont.measurable.mul hf_meas) (M := max C 0 * M) fun x hx => by
      rw [abs_mul]; exact mul_le_mul ((by simpa [Real.norm_eq_abs] using hC x hx : |_| ≤ C).trans (le_max_left _ _))
        (hf_bd x hx) (abs_nonneg _) (le_max_right _ _)
  rw [← integral_const_mul]
  exact setIntegral_mono_on ((integrableOn_unitSquare_of_bd hf_meas hf_bd).const_mul _) hwick_int
    measurableSet_unitSquare fun x hx => mul_le_mul_of_nonneg_right (wickPoly_four_ge (gffVar m N) (gffCutoff N ω x)) (hf_nonneg x hx)

/-- Pointwise logarithmic UV lower bound on `wickSmeared m N 4 f` for any `0 ≤ f ≤ 1`. -/
theorem wickSmeared_four_ge_log (m : ℝ) (hm : 0 < m) (N : ℕ) {f : ℝ × ℝ → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M)
    (hf_nonneg : ∀ x ∈ unitSquare, 0 ≤ f x) (hf_le_one : ∀ x ∈ unitSquare, f x ≤ 1) (ω : GFFSample) :
    -(nelsonLogConst m * (1 + Real.log ((N : ℝ) + 1)) ^ 2) ≤ wickSmeared m N 4 f ω := by
  have hlog_nn : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hvar_le : gffVar m N ≤ ((m ^ 2)⁻¹ + 2 / Real.pi ^ 2) * (1 + Real.log ((N : ℝ) + 1)) := by
    nlinarith [gffVar_le_log m hm N, inv_nonneg.mpr (sq_nonneg m), div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg Real.pi)]
  have hvar_sq : 6 * (gffVar m N) ^ 2 ≤ nelsonLogConst m * (1 + Real.log ((N : ℝ) + 1)) ^ 2 := by
    unfold nelsonLogConst; have hsq := pow_le_pow_left₀ (gffVar_pos hm N).le hvar_le 2; rw [mul_pow] at hsq; linarith
  have hint_le_one : ∫ x in unitSquare, f x ≤ 1 :=
    (setIntegral_mono_on (integrableOn_unitSquare_of_bd hf_meas hf_bd)
      (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)) measurableSet_unitSquare hf_le_one).trans_eq
      (by simp [Measure.real_def])
  exact (by nlinarith [sq_nonneg (gffVar m N)] :
    -(nelsonLogConst m * (1 + Real.log ((N : ℝ) + 1)) ^ 2) ≤ -6 * (gffVar m N) ^ 2 * (∫ x in unitSquare, f x)).trans
    (wickSmeared_four_ge m N hf_meas hM hf_bd hf_nonneg ω)

/-- Pointwise lower bound `-6 (gffVar m N)² ≤ wickAction m N 4 ω` for all `N, ω`. -/
theorem wickAction_four_ge (m : ℝ) (N : ℕ) (ω : GFFSample) :
    -6 * (gffVar m N) ^ 2 ≤ wickAction m N 4 ω := by
  simpa [wickAction, Measure.real_def] using
    wickSmeared_four_ge m N (f := fun _ => 1) measurable_const zero_le_one
      (fun _ _ => by simp) (fun _ _ => zero_le_one) ω

/-- Pointwise logarithmic lower bound `-(nelsonLogConst m * (1 + log(N + 1))²) ≤ wickAction m N 4 ω`. -/
theorem wickAction_four_ge_log (m : ℝ) (hm : 0 < m) (N : ℕ) (ω : GFFSample) :
    -(nelsonLogConst m * (1 + Real.log ((N : ℝ) + 1)) ^ 2) ≤ wickAction m N 4 ω :=
  wickSmeared_four_ge_log m hm N (f := fun _ => 1) measurable_const zero_le_one
    (fun _ _ => by simp) (fun _ _ => zero_le_one) (fun _ _ => le_rfl) ω

/-! ### 2. Abstract Nelson Super-Exponential Tail and Uniform Exponential Integrability -/

/-- Decay rate constant `c(B) = (log 2 / 2) * (2 B)^{-1/4} > 0` in Nelson's tail bound. -/
def nelsonTailRate (B : ℝ) : ℝ :=
  (Real.log 2 / 2) * (2 * B) ^ (-(1 / 4 : ℝ))

theorem nelsonTailRate_pos {B : ℝ} (hB : 0 < B) : 0 < nelsonTailRate B :=
  mul_pos (div_pos (Real.log_pos (by norm_num)) two_pos) (Real.rpow_pos_of_pos (by positivity) _)

/-- **Abstract Nelson Super-Exponential Lower Tail:** if `X` is approximated at every cutoff `N`
by `Y_N ≥ -A (1 + log(N + 1))²` with fourth-chaos hypercontractivity rate `B / (N + 1)`, then
`μ({X ≤ -(A (1 + log(N + 1))² + 1)}) ≤ 2 exp (-nelsonTailRate B * (N + 1)^{1/4})`. -/
theorem nelson_tail_bound_abstract (m : ℝ) (hm : 0 < m) {A B : ℝ} (_hA : 0 < A) (hB : 1 ≤ B)
    {X : GFFSample → ℝ} (_hX_meas : Measurable X)
    (happrox : ∀ N : ℕ, ∃ Y : GFFSample → ℝ,
      (∀ ω, -(A * (1 + Real.log ((N : ℝ) + 1)) ^ 2) ≤ Y ω) ∧
      (∀ p : ℕ, 1 ≤ p →
        Integrable (fun ω => (X ω - Y ω) ^ (2 * p)) (gffMeasure m hm) ∧
        ∫ ω, (X ω - Y ω) ^ (2 * p) ∂gffMeasure m hm ≤
          ((2 * p - 1 : ℝ) ^ 4 * (B * ((N : ℝ) + 1)⁻¹)) ^ p))
    (N : ℕ) :
    (gffMeasure m hm) {ω | X ω ≤ -(A * (1 + Real.log ((N : ℝ) + 1)) ^ 2 + 1)} ≤
      ENNReal.ofReal (2 * Real.exp (-nelsonTailRate B * ((N : ℝ) + 1) ^ (1 / 4 : ℝ))) := by
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set t : ℝ := (((N : ℝ) + 1) / (2 * B)) ^ (1 / 4 : ℝ) / 2
  have ht_pos : 0 < t := by positivity
  have ht_eq : Real.log 2 * t = nelsonTailRate B * ((N : ℝ) + 1) ^ (1 / 4 : ℝ) := by
    unfold nelsonTailRate; simp only [t]
    rw [show (((N : ℝ) + 1) / (2 * B)) ^ (1 / 4 : ℝ) = ((N : ℝ) + 1) ^ (1 / 4 : ℝ) * (2 * B) ^ (-(1 / 4 : ℝ)) by
      rw [div_eq_mul_inv, Real.mul_rpow hN1_pos.le (by positivity), Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]]
    ring
  set p : ℕ := ⌊t⌋₊
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hp : 1 ≤ p
  · obtain ⟨Y, hY_lb, hY_hc⟩ := happrox N; obtain ⟨hint, hbound⟩ := hY_hc p hp
    have hsub_set : {ω | X ω ≤ -(A * (1 + Real.log ((N : ℝ) + 1)) ^ 2 + 1)} ⊆ {ω | (1 : ℝ) ≤ (X ω - Y ω) ^ (2 * p)} := fun ω hω => by
      have : 1 ≤ -(X ω - Y ω) := by linarith [hY_lb ω, show X ω ≤ -(A * (1 + Real.log ((N : ℝ) + 1)) ^ 2 + 1) from hω]
      change (1 : ℝ) ≤ (X ω - Y ω) ^ (2 * p); rw [pow_mul]; exact one_le_pow₀ (by nlinarith)
    have hmarkov : (gffMeasure m hm) {ω | (1 : ℝ) ≤ (X ω - Y ω) ^ (2 * p)} ≤
        ENNReal.ofReal (∫ ω, (X ω - Y ω) ^ (2 * p) ∂gffMeasure m hm) := by
      have hmul := mul_meas_ge_le_lintegral₀ (μ := gffMeasure m hm)
        (f := fun ω => ENNReal.ofReal ((X ω - Y ω) ^ (2 * p))) hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal 1
      rw [one_mul, ← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun ω => by change (0 : ℝ) ≤ (X ω - Y ω) ^ (2 * p); rw [pow_mul]; positivity)] at hmul
      exact (measure_mono fun ω hω => ENNReal.one_le_ofReal.mpr hω).trans hmul
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have h2p1_nn : (0 : ℝ) ≤ 2 * (p : ℝ) - 1 := by linarith
    have hbase : (2 * (p : ℝ) - 1) ^ 4 * (B * ((N : ℝ) + 1)⁻¹) ≤ (1 / 2 : ℝ) := by
      have h2p_le : 2 * (p : ℝ) - 1 ≤ (((N : ℝ) + 1) / (2 * B)) ^ (1 / 4 : ℝ) := by
        have := Nat.floor_le ht_pos.le; simp only [t] at this; linarith
      have hpow4 : (2 * (p : ℝ) - 1) ^ 4 ≤ ((N : ℝ) + 1) / (2 * B) :=
        (pow_le_pow_left₀ h2p1_nn h2p_le 4).trans_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num)
      exact (mul_le_mul_of_nonneg_right hpow4 (by positivity)).trans_eq (by field_simp [hB_pos.ne', hN1_pos.ne'])
    have hpow_le : ((2 * (p : ℝ) - 1) ^ 4 * (B * ((N : ℝ) + 1)⁻¹)) ^ p ≤
        2 * Real.exp (-nelsonTailRate B * ((N : ℝ) + 1) ^ (1 / 4 : ℝ)) := by
      have h1 : ((2 * (p : ℝ) - 1) ^ 4 * (B * ((N : ℝ) + 1)⁻¹)) ^ p ≤ (1 / 2 : ℝ) ^ p :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg h2p1_nn 4) (by positivity)) hbase p
      have h2 : (1 / 2 : ℝ) ^ p = Real.exp (-(Real.log 2) * (p : ℝ)) := by
        rw [one_div, inv_pow, ← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ p), Real.log_pow, ← Real.exp_neg]; congr 1; ring
      have hp_gt : t - 1 < (p : ℝ) := by linarith [Nat.lt_floor_add_one t]
      rw [h2] at h1
      refine h1.trans ((Real.exp_le_exp.mpr (by nlinarith : -(Real.log 2) * (p : ℝ) ≤ Real.log 2 + -(Real.log 2 * t))).trans_eq ?_)
      rw [Real.exp_add, Real.exp_log two_pos, ht_eq]; congr 2; ring
    exact (measure_mono hsub_set).trans (hmarkov.trans (ENNReal.ofReal_le_ofReal (hbound.trans hpow_le)))
  · have ht_lt : t < 1 := by
      have hfl : ⌊t⌋₊ = 0 := by omega
      have hlt := Nat.lt_floor_add_one t; rw [hfl] at hlt; simpa using hlt
    have hge_one : (1 : ℝ) ≤ 2 * Real.exp (-nelsonTailRate B * ((N : ℝ) + 1) ^ (1 / 4 : ℝ)) := by
      rw [show -nelsonTailRate B * ((N : ℝ) + 1) ^ (1 / 4 : ℝ) = -(Real.log 2 * t) by linarith [ht_eq]]
      exact (Real.one_le_exp (by nlinarith : 0 ≤ Real.log 2 + -(Real.log 2 * t))).trans_eq (by rw [Real.exp_add, Real.exp_log two_pos])
    exact ((measure_mono (Set.subset_univ _)).trans_eq measure_univ).trans (ENNReal.one_le_ofReal.mpr hge_one)

private lemma summable_nelson_series {A c α : ℝ} (hA : 0 < A) (hc : 0 < c) (hα : 0 ≤ α) :
    Summable (fun k : ℕ =>
      Real.exp (α * (A * ((k : ℝ) + 3) ^ 2 + 1)) * (2 * Real.exp (-c * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ k))) := by
  set r : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ); set δ : ℝ := r - 1; set C₁ : ℝ := c * δ ^ 3 / 48
  have hδ : 0 < δ := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num))
  have hC₁ : 0 < C₁ := by positivity
  set K₀ : ℕ := max 6 (⌈(α * A * 4 + α + 1) / C₁⌉₊ + 1)
  rw [← summable_nat_add_iff K₀]
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_)
    (((summable_geometric_of_lt_one (Real.exp_pos (-1)).le (by rw [Real.exp_lt_one_iff]; norm_num)).comp_injective
      (add_left_injective K₀)).mul_left 2)
  set k : ℕ := j + K₀
  have hk6 : 6 ≤ k := le_trans (le_max_left _ _) (Nat.le_add_left K₀ j)
  have hk_r : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
  have hpow_ge : ((k.choose 3 : ℕ) : ℝ) * δ ^ 3 ≤ r ^ k := by
    rw [show r = δ + 1 by ring, add_pow]
    simpa [one_pow, mul_one, mul_comm] using Finset.single_le_sum (f := fun i => δ ^ i * (1 : ℝ) ^ (k - i) * (k.choose i : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega : 3 < k + 1))
  have hchoose3 : ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2)) / 6 ≤ ((k.choose 3 : ℕ) : ℝ) := by
    have hnat : k * (k - 1) * (k - 2) = 6 * k.choose 3 := by
      have h3 := Nat.descFactorial_eq_factorial_mul_choose k 3
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial, Nat.sub_zero, mul_one] at h3
      have hcomm : (k - 2) * ((k - 1) * k) = k * (k - 1) * (k - 2) := by ring
      omega
    have h1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
    have h2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ k)]; simp
    have hcast : (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) = 6 * ((k.choose 3 : ℕ) : ℝ) := by rw [← h1, ← h2]; exact_mod_cast hnat
    linarith
  have hcub : (k : ℝ) ^ 3 / 8 ≤ (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
    nlinarith [mul_le_mul (by linarith : (k : ℝ) / 2 ≤ (k : ℝ) - 1) (by linarith : (k : ℝ) / 2 ≤ (k : ℝ) - 2) (by positivity) (by linarith)]
  have hrk : C₁ * (k : ℝ) ^ 3 ≤ c * r ^ k := by
    have h4 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (by linarith : (k : ℝ) ^ 3 / 48 ≤ _) (pow_nonneg hδ.le 3)).trans hpow_ge) hc.le
    calc C₁ * (k : ℝ) ^ 3 = c * ((k : ℝ) ^ 3 / 48 * δ ^ 3) := by simp only [C₁]; ring
      _ ≤ c * r ^ k := h4
  have hC1k : α * A * 4 + α + 1 ≤ C₁ * (k : ℝ) := by
    have hlt : ⌈(α * A * 4 + α + 1) / C₁⌉₊ < k := by have : ⌈(α * A * 4 + α + 1) / C₁⌉₊ + 1 ≤ K₀ := le_max_right _ _; omega
    linarith [(div_lt_iff₀ hC₁).mp ((Nat.le_ceil _).trans_lt (by exact_mod_cast hlt : _ < (k : ℝ)))]
  have hquad : α * (A * ((k : ℝ) + 3) ^ 2 + 1) + (k : ℝ) ≤ C₁ * (k : ℝ) ^ 3 := by
    have h1 : α * (A * ((k : ℝ) + 3) ^ 2 + 1) + (k : ℝ) ≤ (α * A * 4 + α + 1) * (k : ℝ) ^ 2 := by
      nlinarith [mul_nonneg hα hA.le, sq_nonneg (k : ℝ), show ((k : ℝ) + 3) ^ 2 ≤ 4 * (k : ℝ) ^ 2 by nlinarith]
    linarith [mul_le_mul_of_nonneg_right hC1k (sq_nonneg (k : ℝ))]
  dsimp only [Function.comp_apply]
  rw [show Real.exp (α * (A * ((k : ℝ) + 3) ^ 2 + 1)) * (2 * Real.exp (-c * r ^ k)) =
      2 * Real.exp (α * (A * ((k : ℝ) + 3) ^ 2 + 1) + (-c * r ^ k)) by rw [Real.exp_add]; ring, ← Real.exp_nat_mul]
  simpa [mul_neg, mul_one] using mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    have hkeq : (k : ℝ) = (j : ℝ) + (K₀ : ℝ) := by simp [k]
    linarith)) (by norm_num : (0 : ℝ) ≤ 2)

/-- Explicit uniform upper bound `nelsonExpBound A B α` on `∫ exp (-α X)` depending only on `(A, B, α)`. -/
def nelsonExpBound (A B α : ℝ) : ℝ :=
  Real.exp (α * (A * 4 + 1)) +
    ∑' k : ℕ, Real.exp (α * (A * ((k : ℝ) + 3) ^ 2 + 1)) *
      (2 * Real.exp (-nelsonTailRate B * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ k))

/-- **Abstract Uniform Nelson Exponential Integrability Theorem:**
for any measurable `X` satisfying the uniform fourth-chaos approximation hypothesis with
constants `(A, B)`, `exp (-α X)` is integrable for EVERY `α ≥ 0` with integral bounded by
`nelsonExpBound A B α`. -/
theorem nelson_exp_integrable_abstract (m : ℝ) (hm : 0 < m) {A B : ℝ} (hA : 0 < A) (hB : 1 ≤ B)
    {X : GFFSample → ℝ} (hX_meas : Measurable X)
    (happrox : ∀ N : ℕ, ∃ Y : GFFSample → ℝ,
      (∀ ω, -(A * (1 + Real.log ((N : ℝ) + 1)) ^ 2) ≤ Y ω) ∧
      (∀ p : ℕ, 1 ≤ p →
        Integrable (fun ω => (X ω - Y ω) ^ (2 * p)) (gffMeasure m hm) ∧
        ∫ ω, (X ω - Y ω) ^ (2 * p) ∂gffMeasure m hm ≤
          ((2 * p - 1 : ℝ) ^ 4 * (B * ((N : ℝ) + 1)⁻¹)) ^ p))
    {α : ℝ} (hα : 0 ≤ α) :
    Integrable (fun ω => Real.exp (-α * X ω)) (gffMeasure m hm) ∧
      ∫ ω, Real.exp (-α * X ω) ∂gffMeasure m hm ≤ nelsonExpBound A B α := by
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  let u : ℕ → ℝ := fun k => A * ((k : ℝ) + 2) ^ 2 + 1
  have hu_tail : ∀ k : ℕ,
      (gffMeasure m hm) {ω | X ω ≤ -u k} ≤
        ENNReal.ofReal (2 * Real.exp (-nelsonTailRate B * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ k)) := by
    intro k
    let N_k : ℕ := 2 ^ k
    have hlog_le : 1 + Real.log ((N_k : ℝ) + 1) ≤ (k : ℝ) + 2 := by
      have h1 : (N_k : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by
        simp only [N_k, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
        linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]
      have h2 : Real.log ((N_k : ℝ) + 1) ≤ ((k + 1 : ℕ) : ℝ) * Real.log 2 :=
        (Real.log_le_log (by positivity) h1).trans_eq (Real.log_pow 2 (k + 1))
      have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
      push_cast at h2; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hu_ge : A * (1 + Real.log ((N_k : ℝ) + 1)) ^ 2 + 1 ≤ u k := by
      have hsq := pow_le_pow_left₀
        (by linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N_k] : (1 : ℝ) ≤ (N_k : ℝ) + 1)])
        hlog_le 2
      simp only [u]; nlinarith
    have hpow_ge : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ k ≤ ((N_k : ℝ) + 1) ^ (1 / 4 : ℝ) := by
      rw [show ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ k = ((2 : ℝ) ^ k) ^ (1 / 4 : ℝ) by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num), mul_comm]]
      exact Real.rpow_le_rpow (by positivity) (by simp [N_k]) (by norm_num)
    refine (measure_mono fun ω (hω : X ω ≤ -u k) => show X ω ≤ -(A * (1 + Real.log ((N_k : ℝ) + 1)) ^ 2 + 1) by
      linarith).trans ((nelson_tail_bound_abstract m hm hA hB hX_meas happrox N_k).trans ?_)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [nelsonTailRate_pos hB_pos])) (by norm_num))
  let E₀ : Set GFFSample := {ω | -u 0 < X ω}
  let E : ℕ → Set GFFSample := fun k => {ω | -u (k + 1) < X ω ∧ X ω ≤ -u k}
  have hcover : ∀ ω : GFFSample, ω ∈ E₀ ∪ ⋃ k : ℕ, E k := by
    intro ω; by_cases h0 : -u 0 < X ω
    · exact Or.inl h0
    · right; push Not at h0
      have hex : ∃ k : ℕ, -u k < X ω := by
        obtain ⟨k, hk⟩ := exists_nat_gt (|X ω| / A)
        refine ⟨k, ?_⟩
        have h1 : |X ω| < (k : ℝ) * A := (div_lt_iff₀ hA).mp hk
        have h2 : (k : ℝ) ≤ ((k : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
        simp only [u]; nlinarith [neg_le_abs (X ω)]
      let m₀ := Nat.find hex
      have hm₀_spec : -u m₀ < X ω := Nat.find_spec hex
      have hm₀_pos : 0 < m₀ := by
        by_contra h
        have hm0 : m₀ = 0 := by omega
        rw [hm0] at hm₀_spec; linarith
      have hprev : X ω ≤ -u (m₀ - 1) := by have := Nat.find_min hex (by omega : m₀ - 1 < m₀); linarith
      exact Set.mem_iUnion.mpr ⟨m₀ - 1, by rwa [Nat.sub_add_cancel hm₀_pos], hprev⟩
  have hmeas_E₀ : MeasurableSet E₀ := measurableSet_lt measurable_const hX_meas
  have hmeas_E : ∀ k : ℕ, MeasurableSet (E k) := fun k =>
    (measurableSet_lt measurable_const hX_meas).inter (measurableSet_le hX_meas measurable_const)
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (Real.exp (-α * X ω)) ∂gffMeasure m hm ≤
      ENNReal.ofReal (nelsonExpBound A B α) := by
    have hpt : ∀ ω, ENNReal.ofReal (Real.exp (-α * X ω)) ≤
        Set.indicator E₀ (fun _ => ENNReal.ofReal (Real.exp (α * u 0))) ω +
          ∑' k : ℕ, Set.indicator (E k) (fun _ => ENNReal.ofReal (Real.exp (α * u (k + 1)))) ω := fun ω => by
      rcases hcover ω with h0 | hU
      · refine le_trans ?_ le_self_add
        rw [Set.indicator_of_mem h0]
        change -u 0 < X ω at h0
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hU
        refine le_trans ?_ (le_add_of_nonneg_left zero_le)
        refine le_trans ?_ (ENNReal.le_tsum k)
        rw [Set.indicator_of_mem hk]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [hk.1]))
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (-α * X ω)) ∂gffMeasure m hm
        ≤ (∫⁻ ω, Set.indicator E₀ (fun _ => ENNReal.ofReal (Real.exp (α * u 0))) ω ∂gffMeasure m hm) +
            ∑' k : ℕ, ∫⁻ ω, Set.indicator (E k) (fun _ => ENNReal.ofReal (Real.exp (α * u (k + 1)))) ω
              ∂gffMeasure m hm := by
          rw [← lintegral_tsum fun k => (measurable_const.indicator (hmeas_E k)).aemeasurable,
            ← lintegral_add_left (measurable_const.indicator hmeas_E₀)]
          exact lintegral_mono hpt
      _ ≤ ENNReal.ofReal (Real.exp (α * u 0)) +
            ∑' k : ℕ, ENNReal.ofReal (Real.exp (α * u (k + 1)) *
              (2 * Real.exp (-nelsonTailRate B * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ k))) := by
          refine add_le_add ?_ (ENNReal.tsum_le_tsum fun k => ?_)
          · rw [lintegral_indicator hmeas_E₀, setLIntegral_const]
            calc ENNReal.ofReal (Real.exp (α * u 0)) * (gffMeasure m hm) E₀
                ≤ ENNReal.ofReal (Real.exp (α * u 0)) * (gffMeasure m hm) Set.univ := by gcongr; exact Set.subset_univ _
              _ = ENNReal.ofReal (Real.exp (α * u 0)) := by rw [measure_univ, mul_one]
          · rw [lintegral_indicator (hmeas_E k), setLIntegral_const, ENNReal.ofReal_mul (Real.exp_pos _).le]
            exact mul_le_mul_right ((measure_mono fun _ hω => hω.2).trans (hu_tail k)) _
      _ = ENNReal.ofReal (nelsonExpBound A B α) := by
          have hu0 : u 0 = A * 4 + 1 := by simp only [u, Nat.cast_zero, zero_add]; ring
          have huk : ∀ k : ℕ, u (k + 1) = A * ((k : ℝ) + 3) ^ 2 + 1 := fun k => by
            simp only [u, Nat.cast_add, Nat.cast_one]; ring
          simp_rw [hu0, huk]
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
              (summable_nelson_series hA (nelsonTailRate_pos hB_pos) hα),
            ← ENNReal.ofReal_add (Real.exp_pos _).le (tsum_nonneg fun _ => by positivity)]
          rfl
  have hint : Integrable (fun ω => Real.exp (-α * X ω)) (gffMeasure m hm) := by
    refine ⟨(Real.continuous_exp.measurable.comp (measurable_const.mul hX_meas)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show (∫⁻ ω, ‖Real.exp (-α * X ω)‖ₑ ∂gffMeasure m hm) =
        ∫⁻ ω, ENNReal.ofReal (Real.exp (-α * X ω)) ∂gffMeasure m hm from
      lintegral_congr fun _ => Real.enorm_eq_ofReal (Real.exp_pos _).le]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ => by positivity))).mp hlint_le

/-! ### 3. Concrete Nelson's Theorems for `V`, `V_+`, Uniform Cutoffs `V_N`, and `L^p` Convergence -/

/-- Canonical measurable representative of the continuum `φ⁴₂` Wick action `∫_{[0,1]²} :φ⁴(x): dx`. -/
def wickActionLimitRep (m : ℝ) (hm : 0 < m) : GFFSample → ℝ :=
  (Lp.aestronglyMeasurable (wickActionLimit m hm (by omega : 1 ≤ 4))).mk _

theorem measurable_wickActionLimitRep (m : ℝ) (hm : 0 < m) :
    Measurable (wickActionLimitRep m hm) :=
  (Lp.aestronglyMeasurable (wickActionLimit m hm (by omega : 1 ≤ 4))).stronglyMeasurable_mk.measurable

theorem wickActionLimitRep_ae_eq (m : ℝ) (hm : 0 < m) :
    wickActionLimitRep m hm =ᵐ[gffMeasure m hm]
      (wickActionLimit m hm (by omega : 1 ≤ 4) : GFFSample → ℝ) :=
  (Lp.aestronglyMeasurable (wickActionLimit m hm (by omega : 1 ≤ 4))).ae_eq_mk.symm

/-- Canonical measurable representative of any smeared continuum fourth Wick power `∫ :φ⁴: f`. -/
def wickSmearedLimitRep (m : ℝ) (hm : 0 < m) {f : ℝ × ℝ → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M) :
    GFFSample → ℝ :=
  (Lp.aestronglyMeasurable (wickSmearedLimit m hm (by omega : 1 ≤ 4) hf_meas hM hf_bd)).mk _

theorem measurable_wickSmearedLimitRep (m : ℝ) (hm : 0 < m) {f : ℝ × ℝ → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M) :
    Measurable (wickSmearedLimitRep m hm hf_meas hM hf_bd) :=
  (Lp.aestronglyMeasurable _).stronglyMeasurable_mk.measurable

theorem wickSmearedLimitRep_ae_eq (m : ℝ) (hm : 0 < m) {f : ℝ × ℝ → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M) :
    wickSmearedLimitRep m hm hf_meas hM hf_bd =ᵐ[gffMeasure m hm]
      (wickSmearedLimit m hm (by omega : 1 ≤ 4) hf_meas hM hf_bd : GFFSample → ℝ) :=
  (Lp.aestronglyMeasurable _).ae_eq_mk.symm

/-- **Nelson's Theorem for any nonnegative smeared fourth Wick power `0 ≤ f ≤ 1`.** -/
theorem integrable_exp_neg_wickSmearedLimit (m : ℝ) (hm : 0 < m) {f : ℝ × ℝ → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M)
    (hf_nonneg : ∀ x ∈ unitSquare, 0 ≤ f x) (hf_le_one : ∀ x ∈ unitSquare, f x ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) :
    Integrable (fun ω => Real.exp (-α * wickSmearedLimitRep m hm hf_meas hM hf_bd ω))
        (gffMeasure m hm) ∧
      ∫ ω, Real.exp (-α * wickSmearedLimitRep m hm hf_meas hM hf_bd ω) ∂gffMeasure m hm ≤
        nelsonExpBound (nelsonLogConst m) (max (wickConvConst m 4) 1) α := by
  have hint_f2 : ∫ x in unitSquare, (f x) ^ 2 ≤ 1 := by
    have hf2_int : IntegrableOn (fun x => (f x) ^ 2) unitSquare volume := by
      refine (integrableOn_const (C := M ^ 2) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
        (hf_meas.pow_const 2).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_unitSquare] with x hx
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hf_bd x hx) 2
    calc ∫ x in unitSquare, (f x) ^ 2
        ≤ ∫ _x in unitSquare, (1 : ℝ) := setIntegral_mono_on hf2_int
            (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top))
            measurableSet_unitSquare fun x hx => by nlinarith [hf_nonneg x hx, hf_le_one x hx]
      _ = 1 := by simp [Measure.real_def]
  refine nelson_exp_integrable_abstract m hm (nelsonLogConst_pos hm) (le_max_right _ _)
    (measurable_wickSmearedLimitRep m hm hf_meas hM hf_bd) (fun N => ?_) hα
  refine ⟨wickSmeared m N 4 f, wickSmeared_four_ge_log m hm N hf_meas hM hf_bd hf_nonneg hf_le_one,
    fun p hp => ?_⟩
  obtain ⟨hint, hbd⟩ := gff_hypercontractivity_wickSmeared_sub_limit m hm N (by omega : 1 ≤ 4) p hp
    hf_meas hM hf_bd (wickSmearedLimitRep_ae_eq m hm hf_meas hM hf_bd)
  refine ⟨hint, hbd.trans ?_⟩
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h2p1_nn : (0 : ℝ) ≤ (2 * (p : ℝ) - 1) ^ 4 := pow_nonneg (by linarith) 4
  have hwc_le : wickConvConst m 4 * (∫ x in unitSquare, (f x) ^ 2) ≤ max (wickConvConst m 4) 1 :=
    (mul_le_mul_of_nonneg_left hint_f2 (wickConvConst_nonneg m hm 4)).trans (by rw [mul_one]; exact le_max_left _ _)
  exact pow_le_pow_left₀ (mul_nonneg h2p1_nn (mul_nonneg (mul_nonneg (wickConvConst_nonneg m hm 4)
    (integral_nonneg fun _ => sq_nonneg _)) (by positivity)))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwc_le (by positivity)) h2p1_nn) p

/-- **Nelson's Theorem for the continuum `φ⁴₂` Wick action:**
for EVERY `m > 0` and EVERY `α ≥ 0`, `exp (-α * wickActionLimitRep m hm)` is integrable under
`gffMeasure m hm`. -/
theorem integrable_exp_neg_wickActionLimit (m : ℝ) (hm : 0 < m) {α : ℝ} (hα : 0 ≤ α) :
    Integrable (fun ω => Real.exp (-α * wickActionLimitRep m hm ω)) (gffMeasure m hm) ∧
      ∫ ω, Real.exp (-α * wickActionLimitRep m hm ω) ∂gffMeasure m hm ≤
        nelsonExpBound (nelsonLogConst m) (max (wickConvConst m 4) 1) α :=
  integrable_exp_neg_wickSmearedLimit m hm (f := fun _ => 1) measurable_const zero_le_one
    (fun _ _ => by simp) (fun _ _ => zero_le_one) (fun _ _ => le_rfl) hα

/-- **Uniform Nelson Exponential Integrability across all UV cutoffs `M : ℕ`.** -/
theorem integrable_exp_neg_wickAction_uniform (m : ℝ) (hm : 0 < m) (M : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    Integrable (fun ω => Real.exp (-α * wickAction m M 4 ω)) (gffMeasure m hm) ∧
      ∫ ω, Real.exp (-α * wickAction m M 4 ω) ∂gffMeasure m hm ≤
        nelsonExpBound (nelsonLogConst m) (max (wickConvConst m 4) 1) α := by
  have hM_meas : Measurable (wickAction m M 4) := by
    obtain ⟨I, c, _, he⟩ := isModePoly_wickSmeared m M 4 (f := fun _ => 1) measurable_const zero_le_one (fun _ _ => by simp)
    rw [show wickAction m M 4 = fun ω => ∑ α ∈ I, c α * ∏ k : box2D M, (ω k.1) ^ (α k) from funext he]
    exact Finset.measurable_sum I fun β _ =>
      measurable_const.mul (Finset.measurable_prod _ fun k _ => (measurable_pi_apply k.1).pow_const (β k))
  refine nelson_exp_integrable_abstract m hm (nelsonLogConst_pos hm) (le_max_right _ _) hM_meas (fun N => ?_) hα
  by_cases hNM : N ≤ M
  · refine ⟨wickAction m N 4, wickAction_four_ge_log m hm N, fun p hp => ?_⟩
    have hdiff_mem : ∀ q : ℝ≥0∞, q ≠ ∞ →
        MemLp (fun ω => wickAction m M 4 ω - wickAction m N 4 ω) q (gffMeasure m hm) := fun q hq =>
      (memLp_wickSmeared m hm M 4 measurable_const zero_le_one (fun _ _ => by simp) q hq).sub
        (memLp_wickSmeared m hm N 4 measurable_const zero_le_one (fun _ _ => by simp) q hq)
    refine ⟨memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all hdiff_mem (2 * p) 1 (by simp)), ?_⟩
    have hhc := gff_hypercontractivity_modePoly m hm (box2D M) 4 p hp
      (isModePoly_wickSmeared_sub m hNM 4 (f := fun _ => 1) measurable_const zero_le_one (fun _ _ => by simp))
    have hL2 := integral_wickSmeared_sub_sq_le m hm hNM (by omega : 1 ≤ 4) (f := fun _ => 1)
      measurable_const zero_le_one (fun _ _ => by simp)
    simp only [one_pow, setIntegral_const, Measure.real_def, volume_unitSquare, smul_eq_mul,
      ENNReal.toReal_one, mul_one] at hL2
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have h2p1_nn : (0 : ℝ) ≤ (2 * (p : ℝ) - 1) ^ 4 := pow_nonneg (by linarith) 4
    exact hhc.trans (pow_le_pow_left₀ (mul_nonneg h2p1_nn (integral_nonneg fun _ => sq_nonneg _))
      (mul_le_mul_of_nonneg_left (hL2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) h2p1_nn) p)
  · refine ⟨wickAction m M 4, fun ω => ?_, fun p hp => ?_⟩
    · have hlog_mono : 1 + Real.log ((M : ℝ) + 1) ≤ 1 + Real.log ((N : ℝ) + 1) := by
        linarith [Real.log_le_log (by positivity) (by exact_mod_cast (by omega : M + 1 ≤ N + 1) : (M : ℝ) + 1 ≤ (N : ℝ) + 1)]
      have hsq := pow_le_pow_left₀
        (by linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M] : (1 : ℝ) ≤ (M : ℝ) + 1)]) hlog_mono 2
      have hle : -(nelsonLogConst m * (1 + Real.log ((N : ℝ) + 1)) ^ 2) ≤
          -(nelsonLogConst m * (1 + Real.log ((M : ℝ) + 1)) ^ 2) := by nlinarith [nelsonLogConst_pos hm]
      exact hle.trans (wickAction_four_ge_log m hm M ω)
    · rw [show (fun ω => (wickAction m M 4 ω - wickAction m M 4 ω) ^ (2 * p)) = fun _ => 0 from
        funext fun _ => by rw [sub_self, zero_pow (by omega)], integral_zero]
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      exact ⟨integrable_zero _ _ _, pow_nonneg (mul_nonneg (pow_nonneg (by linarith) 4) (by positivity)) p⟩

private lemma abs_exp_sub_exp_le (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ |a - b| * (Real.exp a + Real.exp b) := by
  have hle : ∀ x y : ℝ, x ≤ y → Real.exp y - Real.exp x ≤ (y - x) * (Real.exp x + Real.exp y) := fun x y hxy => by
    have h1 : (x - y) + 1 ≤ Real.exp (x - y) := Real.add_one_le_exp (x - y)
    rw [show Real.exp y - Real.exp x = Real.exp y * (1 - Real.exp (x - y)) by
      rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]]
    have h4 : Real.exp y * (1 - Real.exp (x - y)) ≤ Real.exp y * (y - x) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos y).le
    nlinarith [Real.exp_pos x, Real.exp_pos y]
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]; exact hle a b hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
      abs_of_nonneg (sub_nonneg.mpr hba), add_comm (Real.exp a)]; exact hle b a hba

/-- **`L^p(gffMeasure m hm)` convergence of Boltzmann weights `e^{-lam V_N} → e^{-lam V}`:**
for every `m > 0`, `lam ≥ 0`, and `p ≥ 1`, `∫ |e^{-lam V_N} - e^{-lam V}|^p → 0` as `N → ∞`. -/
theorem tendsto_integral_abs_exp_sub_pow (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    (p : ℕ) (hp : 1 ≤ p) :
    Tendsto (fun N : ℕ =>
      ∫ ω, |Real.exp (-lam * wickAction m N 4 ω) - Real.exp (-lam * wickActionLimitRep m hm ω)| ^ p
        ∂gffMeasure m hm) atTop (nhds 0) := by
  set C_exp : ℝ := nelsonExpBound (nelsonLogConst m) (max (wickConvConst m 4) 1) (2 * (p : ℝ) * lam)
  have hpt : ∀ N : ℕ, ∀ ω : GFFSample,
      |Real.exp (-lam * wickAction m N 4 ω) - Real.exp (-lam * wickActionLimitRep m hm ω)| ^ p ≤
        lam ^ p * |wickActionLimitRep m hm ω - wickAction m N 4 ω| ^ p *
          (Real.exp (-lam * wickAction m N 4 ω) + Real.exp (-lam * wickActionLimitRep m hm ω)) ^ p := fun N ω => by
    have h1 := abs_exp_sub_exp_le (-lam * wickAction m N 4 ω) (-lam * wickActionLimitRep m hm ω)
    rw [show |-lam * wickAction m N 4 ω - -lam * wickActionLimitRep m hm ω| =
      lam * |wickActionLimitRep m hm ω - wickAction m N 4 ω| by
        rw [show -lam * wickAction m N 4 ω - -lam * wickActionLimitRep m hm ω =
          lam * (wickActionLimitRep m hm ω - wickAction m N 4 ω) by ring, abs_mul, abs_of_nonneg hlam]] at h1
    exact (pow_le_pow_left₀ (abs_nonneg _) h1 p).trans_eq (by rw [mul_pow, mul_pow])
  have hbound : ∀ N : ℕ,
      ∫ ω, |Real.exp (-lam * wickAction m N 4 ω) - Real.exp (-lam * wickActionLimitRep m hm ω)| ^ p
        ∂gffMeasure m hm ≤
        lam ^ p * (2 ^ p * Real.sqrt (2 * C_exp)) *
          Real.sqrt (((2 * (p : ℝ) - 1) ^ 4 * (wickConvConst m 4 * ((N : ℝ) + 1)⁻¹)) ^ p) := fun N => by
    obtain ⟨hdiff_int, hdiff_bd⟩ := gff_hypercontractivity_wickSmeared_sub_limit m hm N
      (by omega : 1 ≤ 4) p hp (f := fun _ => 1) measurable_const zero_le_one (fun _ _ => by simp)
      (wickActionLimitRep_ae_eq m hm)
    simp only [one_pow, setIntegral_const, Measure.real_def, volume_unitSquare, smul_eq_mul,
      ENNReal.toReal_one, mul_one] at hdiff_bd
    have hN_asm : AEStronglyMeasurable (wickAction m N 4) (gffMeasure m hm) :=
      (memLp_wickSmeared m hm N 4 measurable_const zero_le_one (fun _ _ => by simp) 2 (by simp)).aestronglyMeasurable
    have hdiff_L2 : MemLp (fun ω => |wickActionLimitRep m hm ω - wickAction m N 4 ω| ^ p) 2 (gffMeasure m hm) := by
      refine (memLp_two_iff_integrable_sq
        (((measurable_wickActionLimitRep m hm).aestronglyMeasurable.sub hN_asm).norm.pow p)).mpr ?_
      refine hdiff_int.congr (Eventually.of_forall fun ω => ?_)
      simp only [Pi.pow_apply, Pi.sub_apply, Real.norm_eq_abs, wickAction]
      rw [← pow_mul, mul_comm p 2, pow_mul, pow_mul, sq_abs]
    have hexp_N := integrable_exp_neg_wickAction_uniform m hm N (α := 2 * (p : ℝ) * lam) (by positivity)
    have hexp_L := integrable_exp_neg_wickActionLimit m hm (α := 2 * (p : ℝ) * lam) (by positivity)
    have hsum_sq : ∀ ω, ((Real.exp (-lam * wickAction m N 4 ω) +
        Real.exp (-lam * wickActionLimitRep m hm ω)) ^ p) ^ 2 ≤
        (2 ^ (2 * p) : ℝ) * (Real.exp (-(2 * (p : ℝ) * lam) * wickAction m N 4 ω) +
          Real.exp (-(2 * (p : ℝ) * lam) * wickActionLimitRep m hm ω)) := fun ω => by
      have hmax : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ (2 * p) ≤ (2 : ℝ) ^ (2 * p) * (a ^ (2 * p) + b ^ (2 * p)) := fun a b ha hb => by
        rcases le_total a b with h | h
        · exact ((pow_le_pow_left₀ (add_nonneg ha hb) (by linarith : a + b ≤ 2 * b) _).trans_eq (mul_pow _ _ _)).trans
            (mul_le_mul_of_nonneg_left (by linarith [pow_nonneg ha (2 * p)]) (by positivity))
        · exact ((pow_le_pow_left₀ (add_nonneg ha hb) (by linarith : a + b ≤ 2 * a) _).trans_eq (mul_pow _ _ _)).trans
            (mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hb (2 * p)]) (by positivity))
      have he1 : ∀ x : ℝ, Real.exp (-lam * x) ^ (2 * p) = Real.exp (-(2 * (p : ℝ) * lam) * x) := fun x => by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hm_e := hmax (Real.exp (-lam * wickAction m N 4 ω)) (Real.exp (-lam * wickActionLimitRep m hm ω))
        (Real.exp_pos _).le (Real.exp_pos _).le
      rw [he1, he1] at hm_e; simpa [← pow_mul, mul_comm p 2] using hm_e
    have hsum_asm : AEStronglyMeasurable (fun ω => (Real.exp (-lam * wickAction m N 4 ω) +
        Real.exp (-lam * wickActionLimitRep m hm ω)) ^ p) (gffMeasure m hm) :=
      ((Real.continuous_exp.comp_aestronglyMeasurable (hN_asm.const_mul (-lam))).add
        (Real.continuous_exp.comp_aestronglyMeasurable
          ((measurable_wickActionLimitRep m hm).aestronglyMeasurable.const_mul (-lam)))).pow p
    have hsum_L2 : MemLp (fun ω => (Real.exp (-lam * wickAction m N 4 ω) +
        Real.exp (-lam * wickActionLimitRep m hm ω)) ^ p) 2 (gffMeasure m hm) :=
      (memLp_two_iff_integrable_sq hsum_asm).mpr (((hexp_N.1.add hexp_L.1).const_mul ((2 : ℝ) ^ (2 * p))).mono'
        (hsum_asm.pow 2) (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hsum_sq ω))
    have hcs : ∫ ω, |wickActionLimitRep m hm ω - wickAction m N 4 ω| ^ p *
        (Real.exp (-lam * wickAction m N 4 ω) + Real.exp (-lam * wickActionLimitRep m hm ω)) ^ p ∂gffMeasure m hm ≤
        Real.sqrt (∫ ω, (wickActionLimitRep m hm ω - wickAction m N 4 ω) ^ (2 * p) ∂gffMeasure m hm) *
        Real.sqrt (∫ ω, ((Real.exp (-lam * wickAction m N 4 ω) + Real.exp (-lam * wickActionLimitRep m hm ω)) ^ p) ^ 2 ∂gffMeasure m hm) := by
      have hinner := abs_real_inner_le_norm (hdiff_L2.toLp _) (hsum_L2.toLp _)
      rw [show inner ℝ (hdiff_L2.toLp _) (hsum_L2.toLp _) = ∫ ω, |wickActionLimitRep m hm ω - wickAction m N 4 ω| ^ p *
            (Real.exp (-lam * wickAction m N 4 ω) + Real.exp (-lam * wickActionLimitRep m hm ω)) ^ p ∂gffMeasure m hm by
          rw [L2.inner_def]; refine integral_congr_ae ?_
          filter_upwards [hdiff_L2.coeFn_toLp, hsum_L2.coeFn_toLp] with ω h1 h2; rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm],
        show ‖hdiff_L2.toLp _‖ = Real.sqrt (∫ ω, (wickActionLimitRep m hm ω - wickAction m N 4 ω) ^ (2 * p) ∂gffMeasure m hm) by
          rw [norm_eq_sqrt_real_inner, L2.inner_def]; congr 1; refine integral_congr_ae ?_
          filter_upwards [hdiff_L2.coeFn_toLp] with ω h1; rw [h1, RCLike.inner_apply, conj_trivial, ← sq, ← pow_mul, mul_comm p 2, pow_mul, sq_abs, ← pow_mul],
        show ‖hsum_L2.toLp _‖ = Real.sqrt (∫ ω, ((Real.exp (-lam * wickAction m N 4 ω) + Real.exp (-lam * wickActionLimitRep m hm ω)) ^ p) ^ 2 ∂gffMeasure m hm) by
          rw [norm_eq_sqrt_real_inner, L2.inner_def]; congr 1; refine integral_congr_ae ?_
          filter_upwards [hsum_L2.coeFn_toLp] with ω h1; rw [h1, RCLike.inner_apply, conj_trivial, sq]] at hinner
      exact (le_abs_self _).trans hinner
    have hsqrt_sum : Real.sqrt (∫ ω, ((Real.exp (-lam * wickAction m N 4 ω) +
        Real.exp (-lam * wickActionLimitRep m hm ω)) ^ p) ^ 2 ∂gffMeasure m hm) ≤ 2 ^ p * Real.sqrt (2 * C_exp) := by
      have hsum_int_le : ∫ ω, ((Real.exp (-lam * wickAction m N 4 ω) +
          Real.exp (-lam * wickActionLimitRep m hm ω)) ^ p) ^ 2 ∂gffMeasure m hm ≤ (2 : ℝ) ^ (2 * p) * (2 * C_exp) :=
        (integral_mono hsum_L2.integrable_sq ((hexp_N.1.add hexp_L.1).const_mul _) hsum_sq).trans (by
          rw [integral_const_mul]; dsimp only [Pi.add_apply]; rw [integral_add hexp_N.1 hexp_L.1]; gcongr; linarith [hexp_N.2, hexp_L.2])
      exact (Real.sqrt_le_sqrt hsum_int_le).trans_eq (by
        rw [Real.sqrt_mul (by positivity), show (2 : ℝ) ^ (2 * p) = ((2 : ℝ) ^ p) ^ 2 by rw [mul_comm, pow_mul], Real.sqrt_sq (by positivity)])
    have hprod_int : Integrable (fun ω => lam ^ p * |wickActionLimitRep m hm ω - wickAction m N 4 ω| ^ p *
        (Real.exp (-lam * wickAction m N 4 ω) + Real.exp (-lam * wickActionLimitRep m hm ω)) ^ p) (gffMeasure m hm) := by
      simpa [mul_assoc] using (hdiff_L2.integrable_mul hsum_L2).const_mul (lam ^ p)
    have hlhs_int : Integrable (fun ω => |Real.exp (-lam * wickAction m N 4 ω) -
        Real.exp (-lam * wickActionLimitRep m hm ω)| ^ p) (gffMeasure m hm) :=
      hprod_int.mono' (((Real.continuous_exp.comp_aestronglyMeasurable (hN_asm.const_mul (-lam))).sub
        (Real.continuous_exp.comp_aestronglyMeasurable ((measurable_wickActionLimitRep m hm).aestronglyMeasurable.const_mul (-lam)))).norm.pow p)
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) p)]; exact hpt N ω)
    calc ∫ ω, |Real.exp (-lam * wickAction m N 4 ω) - Real.exp (-lam * wickActionLimitRep m hm ω)| ^ p ∂gffMeasure m hm
        ≤ lam ^ p * ∫ ω, |wickActionLimitRep m hm ω - wickAction m N 4 ω| ^ p *
            (Real.exp (-lam * wickAction m N 4 ω) + Real.exp (-lam * wickActionLimitRep m hm ω)) ^ p ∂gffMeasure m hm := by
          rw [← integral_const_mul]; simpa [mul_assoc] using integral_mono hlhs_int hprod_int (hpt N)
      _ ≤ lam ^ p * (Real.sqrt (∫ ω, (wickActionLimitRep m hm ω - wickAction m N 4 ω) ^ (2 * p) ∂gffMeasure m hm) * (2 ^ p * Real.sqrt (2 * C_exp))) :=
          mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hsqrt_sum (Real.sqrt_nonneg _))) (pow_nonneg hlam p)
      _ ≤ lam ^ p * (2 ^ p * Real.sqrt (2 * C_exp)) *
            Real.sqrt (((2 * (p : ℝ) - 1) ^ 4 * (wickConvConst m 4 * ((N : ℝ) + 1)⁻¹)) ^ p) :=
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdiff_bd)
            (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p) (Real.sqrt_nonneg (2 * C_exp)))) (pow_nonneg hlam p)).trans_eq (by ring)
  refine squeeze_zero (fun _ => integral_nonneg fun _ => pow_nonneg (abs_nonneg _) p) hbound ?_
  have hinv : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have hinner : Tendsto (fun N : ℕ => ((2 * (p : ℝ) - 1) ^ 4 * (wickConvConst m 4 * ((N : ℝ) + 1)⁻¹)) ^ p)
      atTop (nhds 0) := by
    simpa [mul_zero, zero_pow (by omega : p ≠ 0)] using
      ((hinv.const_mul (wickConvConst m 4)).const_mul ((2 * (p : ℝ) - 1) ^ 4)).pow p
  simpa [Real.sqrt_zero, mul_zero] using
    ((Real.continuous_sqrt.tendsto 0).comp hinner).const_mul (lam ^ p * (2 ^ p * Real.sqrt (2 * C_exp)))

end

end EverythingIsALie.Bridge.Phi42D
