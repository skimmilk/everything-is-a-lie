/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.LargeN.GrossWittenWadiaEmpirical
import EverythingIsALie.YangMills2D.LargeN.GrossWittenWadiaQuantile

/-!
# Circle Quantile Perturbation Lower Bound for Gross–Witten–Wadia

Establishes `exists_circle_quantile_lower_bound`: for any admissible circle density `ρ`
supported on `(-s π, s π]` (`0 < s < 1`) with uniform bounds `0 < m ≤ ρ ≤ M`, the equal-mass
quantile configuration `q_i = a_i` (`i : Fin N`) has the property that EVERY perturbed tuple
`α : Fin N → ℝ` within `|α_i - q_i| ≤ c_δ / N²` satisfies:

- `fourierCosMode ρ 1 - C₁ / N ≤ (1 / N) ∑_i cos(α_i)`,
- `logEnergy ρ - C₂ (1 + log N) / N ≤ (1 / N²) log ‖uNWeylDenom N α‖²`,
- `0 < ‖uNWeylDenom N α‖²`.
-/

namespace EverythingIsALie.YangMills2D.GrossWittenWadia
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open MeasureTheory Set Filter Topology Real
open EverythingIsALie.Lie
open scoped BigOperators Real

noncomputable section

private lemma sin_ge_jordan {u : ℝ} (hu0 : 0 ≤ u) (hupi : u ≤ Real.pi) :
    (2 / Real.pi) * min u (Real.pi - u) ≤ Real.sin u := by
  rcases le_total u (Real.pi / 2) with h | h
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans (Real.mul_le_sin hu0 h)
  · rw [← Real.sin_pi_sub]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans
      (Real.mul_le_sin (by linarith) (by linarith))

private lemma log_one_sub_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -(2 * x) ≤ Real.log (1 - x) := by
  have h1mx : 0 < 1 - x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mx)
  rw [Real.log_inv] at h
  have h2 : (1 - x)⁻¹ - 1 ≤ 2 * x := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀' h1mx]; nlinarith
  linarith

private lemma logSineKernel_symm (x y : ℝ) : logSineKernel (x - y) = logSineKernel (y - x) := by
  simp only [logSineKernel]
  rw [show (x - y) / 2 = -((y - x) / 2) by ring, Real.sin_neg, mul_neg, abs_neg]

private lemma logSineKernel_cell_upper_bound {s L s_edge t d N_real : ℝ}
    (hs1 : s < 1) (hL : 0 < L) (hse : 0 < s_edge) (hN : 0 < N_real)
    (hse_def : s_edge = (2 / Real.pi) * min (Real.pi / 2) ((1 - s) * Real.pi))
    (ht0 : 0 < t) (htd : t < d) (hd_le : d ≤ 2 * s * Real.pi)
    (hgap : d - t ≤ 2 * L / N_real) :
    logSineKernel t ≤ logSineKernel d + L / (s_edge * N_real) := by
  have hd_lt_2pi : d < 2 * Real.pi := by nlinarith [Real.pi_pos]
  have hsin_t : 0 < Real.sin (t / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_d : 0 < Real.sin (d / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [logSineKernel, logSineKernel, abs_of_pos (mul_pos two_pos hsin_t), abs_of_pos (mul_pos two_pos hsin_d)]
  rcases le_or_gt d Real.pi with hpi_le | hpi_gt
  · have hsm := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith : t / 2 ≤ d / 2)
    linarith [Real.log_le_log (mul_pos two_pos hsin_t) (by linarith : 2 * Real.sin (t / 2) ≤ 2 * Real.sin (d / 2)),
      show 0 ≤ L / (s_edge * N_real) by positivity]
  · have hsin_ge : s_edge ≤ Real.sin (d / 2) := by
      have hmin : min (Real.pi / 2) ((1 - s) * Real.pi) ≤ min (d / 2) (Real.pi - d / 2) :=
        le_min ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans (by linarith))
      rw [hse_def]
      exact (mul_le_mul_of_nonneg_left hmin (by positivity)).trans (sin_ge_jordan (by linarith) (by linarith))
    have hlip := Real.abs_sin_sub_sin_le (t / 2) (d / 2)
    have hsin_ub : Real.sin (t / 2) ≤ Real.sin (d / 2) * (1 + L / (s_edge * N_real)) := by
      have h1 : Real.sin (t / 2) ≤ Real.sin (d / 2) + L / N_real := by
        rw [abs_of_neg (by linarith : t / 2 - d / 2 < 0)] at hlip
        linarith [(abs_le.mp hlip).2, show (2 * L / N_real) / 2 = L / N_real by ring]
      have h2 : L / N_real ≤ Real.sin (d / 2) * (L / (s_edge * N_real)) := by
        have hmul := mul_le_mul_of_nonneg_right hsin_ge (show 0 ≤ L / (s_edge * N_real) by positivity)
        have heq : s_edge * (L / (s_edge * N_real)) = L / N_real := by field_simp [hse.ne', hN.ne']
        linarith
      linarith
    have hlog := Real.log_le_log (mul_pos two_pos hsin_t)
      (show 2 * Real.sin (t / 2) ≤ (2 * Real.sin (d / 2)) * (1 + L / (s_edge * N_real)) by linarith)
    rw [Real.log_mul (mul_pos two_pos hsin_d).ne' (by positivity)] at hlog
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + L / (s_edge * N_real))]

/-- Cell contribution to `logEnergy ρ` on quantile blocks `[a r, a (r + 1)] × [a r', a (r' + 1)]`. -/
private def quantileCell (ρ : ℝ → ℝ) (a : ℕ → ℝ) (N : ℕ) (r r' : Fin N) : ℝ :=
  ∫ x in (a r.1)..(a (r.1 + 1)), ρ x * ∫ y in (a r'.1)..(a (r'.1 + 1)), logSineKernel (x - y) * ρ y

private lemma quantile_cos_lower_bound {s L c_δ : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hL : 0 < L) (hcδ : 0 < c_δ) {ρ : ℝ → ℝ} (hρ : GWWAdmissibleDensity ρ)
    (hsupp : ∀ θ, θ ∉ Ioc (-(s * Real.pi)) (s * Real.pi) → ρ θ = 0)
    {N : ℕ} (hN : 2 ≤ N) {a : ℕ → ℝ} (ha0 : a 0 = -(s * Real.pi)) (haN : a N = s * Real.pi)
    (ha_mono : ∀ k l, k ≤ l → l ≤ N → a k ≤ a l)
    (ha_mass : ∀ k < N, ∫ t in (a k)..(a (k + 1)), ρ t = 1 / (N : ℝ))
    (ha_step : ∀ k < N, a (k + 1) - a k ≤ L / (N : ℝ))
    {α : Fin N → ℝ} (hα : ∀ i : Fin N, |α i - a i.1| ≤ c_δ / (N : ℝ) ^ 2) :
    fourierCosMode ρ 1 - (L + c_δ) / (N : ℝ) ≤ (1 / (N : ℝ)) * ∑ i : Fin N, Real.cos (α i) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hρ_int_all : Integrable ρ volume := by
    have hrew : ρ = (Ioc (-Real.pi) Real.pi).indicator ρ := funext fun θ => by
      by_cases h : θ ∈ Ioc (-Real.pi) Real.pi
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h, hsupp θ fun hs => h ⟨by nlinarith [Real.pi_pos, hs.1], by nlinarith [Real.pi_pos, hs.2]⟩]
    rw [hrew, integrable_indicator_iff measurableSet_Ioc]; exact hρ.boundedOnCircle.integrableOn
  have hcos_split : fourierCosMode ρ 1 = ∑ r : Fin N, ∫ x in (a r.1)..(a (r.1 + 1)), Real.cos x * ρ x := by
    unfold fourierCosMode; simp only [Nat.cast_one, one_mul]
    rw [intervalIntegral.integral_of_le hpi]
    have hsub : Ioc (-(s * Real.pi)) (s * Real.pi) ⊆ Ioc (-Real.pi) Real.pi := fun θ hθ =>
      ⟨by nlinarith [Real.pi_pos, hθ.1], by nlinarith [Real.pi_pos, hθ.2]⟩
    rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioc.nullMeasurableSet hsub
      (ae_of_all _ fun θ hθ => by rw [hsupp θ hθ.2, mul_zero]),
      ← intervalIntegral.integral_of_le (by nlinarith [Real.pi_pos] : -(s * Real.pi) ≤ s * Real.pi),
      ← ha0, ← haN, ← intervalIntegral.sum_integral_adjacent_intervals (fun k _ =>
        (hρ_int_all.bdd_mul (c := 1) Real.continuous_cos.aestronglyMeasurable
          (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one x)).intervalIntegrable),
      ← Fin.sum_univ_eq_sum_range]
  rw [hcos_split, Finset.mul_sum]
  have hC1_eq : (L + c_δ) / (N : ℝ) = ∑ _r : Fin N, (1 / (N : ℝ)) * ((L + c_δ) / (N : ℝ)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hNpos.ne']
  rw [hC1_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  have hc_le : ∀ x ∈ Icc (a r.1) (a (r.1 + 1)), Real.cos x ≤ Real.cos (α r) + (L + c_δ) / (N : ℝ) := fun x hx => by
    have h1 := Real.abs_cos_sub_cos_le x (α r)
    have h2 : |x - α r| ≤ L / (N : ℝ) + c_δ / (N : ℝ) ^ 2 := by
      calc |x - α r| = |(x - a r.1) - (α r - a r.1)| := by ring_nf
        _ ≤ |x - a r.1| + |α r - a r.1| := abs_sub _ _
        _ ≤ L / (N : ℝ) + c_δ / (N : ℝ) ^ 2 := add_le_add
            (by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2, ha_step r.1 r.isLt]) (hα r)
    have h3 : c_δ / (N : ℝ) ^ 2 ≤ c_δ / (N : ℝ) :=
      div_le_div_of_nonneg_left hcδ.le hNpos (by nlinarith)
    linarith [(abs_le.mp (h1.trans h2)).2, show (L + c_δ) / (N : ℝ) = L / (N : ℝ) + c_δ / (N : ℝ) by ring]
  have hmono : ∫ x in (a r.1)..(a (r.1 + 1)), Real.cos x * ρ x ≤
      ∫ x in (a r.1)..(a (r.1 + 1)), (Real.cos (α r) + (L + c_δ) / (N : ℝ)) * ρ x :=
    intervalIntegral.integral_mono_on (ha_mono r.1 (r.1 + 1) (Nat.le_succ _) r.isLt)
      (hρ_int_all.bdd_mul (c := 1) Real.continuous_cos.aestronglyMeasurable
        (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one x)).intervalIntegrable
      (hρ_int_all.const_mul _).intervalIntegrable fun x hx => mul_le_mul_of_nonneg_right (hc_le x hx)
        (by by_cases hm' : x ∈ Ioc (-Real.pi) Real.pi
            · exact hρ.nonneg x hm'
            · rw [hsupp x fun h => hm' ⟨by nlinarith [Real.pi_pos, h.1], by nlinarith [Real.pi_pos, h.2]⟩])
  rw [intervalIntegral.integral_const_mul, ha_mass r.1 r.isLt] at hmono; linarith

private lemma quantile_cell_energy_props {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {ρ : ℝ → ℝ} (hρ : GWWAdmissibleDensity ρ)
    (hsupp : ∀ θ, θ ∉ Ioc (-(s * Real.pi)) (s * Real.pi) → ρ θ = 0)
    {N : ℕ} {a : ℕ → ℝ} (ha0 : a 0 = -(s * Real.pi)) (haN : a N = s * Real.pi)
    (ha_mem : ∀ k ≤ N, -(s * Real.pi) ≤ a k ∧ a k ≤ s * Real.pi)
    (ha_mono : ∀ k l, k ≤ l → l ≤ N → a k ≤ a l)
    (ha_mass : ∀ k < N, ∫ t in (a k)..(a (k + 1)), ρ t = 1 / (N : ℝ)) :
    logEnergy ρ = ∑ r : Fin N, ∑ r' : Fin N, quantileCell ρ a N r r' ∧
    ∀ (r r' : Fin N) (B : ℝ),
      (∀ x ∈ Ioo (a r.1) (a (r.1 + 1)), ∀ y ∈ Ioo (a r'.1) (a (r'.1 + 1)), logSineKernel (x - y) ≤ B) →
      quantileCell ρ a N r r' ≤ B / (N : ℝ) ^ 2 := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hρ_int_all : Integrable ρ volume := by
    have hrew : ρ = (Ioc (-Real.pi) Real.pi).indicator ρ := funext fun θ => by
      by_cases h : θ ∈ Ioc (-Real.pi) Real.pi
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h, hsupp θ fun hs => h ⟨by nlinarith [Real.pi_pos, hs.1], by nlinarith [Real.pi_pos, hs.2]⟩]
    rw [hrew, integrable_indicator_iff measurableSet_Ioc]; exact hρ.boundedOnCircle.integrableOn
  have hρ_nn_all : ∀ x, 0 ≤ ρ x := fun x => by
    by_cases h : x ∈ Ioc (-Real.pi) Real.pi
    · exact hρ.nonneg x h
    · rw [hsupp x fun hs => h ⟨by nlinarith [Real.pi_pos, hs.1], by nlinarith [Real.pi_pos, hs.2]⟩]
  have ha_uIcc : ∀ k ≤ N, a k ∈ uIcc (-Real.pi) Real.pi := fun k hk => by
    rw [uIcc_of_le hpi]
    exact ⟨by nlinarith [Real.pi_pos, (ha_mem k hk).1], by nlinarith [Real.pi_pos, (ha_mem k hk).2]⟩
  have hlog_mul_int : ∀ x : ℝ, IntervalIntegrable (fun y => logSineKernel (x - y) * ρ y) volume (-Real.pi) Real.pi := by
    intro x; obtain ⟨Mb, _, hMb⟩ := hρ.boundedOnCircle.bounded
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mpr
      ((((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mp
        (intervalIntegrable_logSineKernel x (-Real.pi) Real.pi)).bdd_mul (c := Mb)
        hρ.boundedOnCircle.aestronglyMeasurable (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
          simpa [Real.norm_eq_abs] using hMb y hy)).congr (ae_of_all _ fun _ => mul_comm _ _))
  have hcell_int : ∀ r' : Fin N,
      IntegrableOn (fun x => ρ x * ∫ y in (a r'.1)..(a (r'.1 + 1)), logSineKernel (x - y) * ρ y)
        (Ioc (-Real.pi) Real.pi) volume := by
    intro r'
    let ρr : ℝ → ℝ := (Ioc (a r'.1) (a (r'.1 + 1))).indicator ρ
    have hρr_bdd : BoundedOnCircle ρr := by
      obtain ⟨Mb, hMb0, hMb⟩ := hρ.boundedOnCircle.bounded
      refine ⟨hρ.boundedOnCircle.aestronglyMeasurable.indicator measurableSet_Ioc,
        ⟨Mb, hMb0, fun y hy => by dsimp only [ρr]; by_cases hm' : y ∈ Ioc (a r'.1) (a (r'.1 + 1)) <;> simp [hm', hMb y hy, hMb0]⟩⟩
    have hpot_r : ∀ x : ℝ, logPotential ρr x = ∫ y in (a r'.1)..(a (r'.1 + 1)), logSineKernel (x - y) * ρ y := fun x => by
      rw [logPotential, intervalIntegral.integral_of_le hpi,
        intervalIntegral.integral_of_le (ha_mono r'.1 (r'.1 + 1) (Nat.le_succ _) r'.isLt)]
      have hsub : Ioc (a r'.1) (a (r'.1 + 1)) ⊆ Ioc (-Real.pi) Real.pi := fun y hy =>
        ⟨by nlinarith [Real.pi_pos, (ha_mem r'.1 r'.isLt.le).1, hy.1],
         by nlinarith [Real.pi_pos, (ha_mem (r'.1 + 1) r'.isLt).2, hy.2]⟩
      rw [show (fun y => logSineKernel (x - y) * ρr y) =
          (Ioc (a r'.1) (a (r'.1 + 1))).indicator (fun y => logSineKernel (x - y) * ρ y) from
        funext fun y => by dsimp only [ρr]; by_cases hy : y ∈ Ioc (a r'.1) (a (r'.1 + 1)) <;> simp [hy],
        setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub]
    simp_rw [← hpot_r]; exact integrableOn_mul_logPotential hρ.boundedOnCircle hρr_bdd
  constructor
  · have hsub_spi : Ioc (-(s * Real.pi)) (s * Real.pi) ⊆ Ioc (-Real.pi) Real.pi := fun θ hθ =>
      ⟨by nlinarith [Real.pi_pos, hθ.1], by nlinarith [Real.pi_pos, hθ.2]⟩
    have hpot_split : ∀ x : ℝ, logPotential ρ x =
        ∑ r' : Fin N, ∫ y in (a r'.1)..(a (r'.1 + 1)), logSineKernel (x - y) * ρ y := fun x => by
      rw [logPotential, intervalIntegral.integral_of_le hpi,
        setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioc.nullMeasurableSet hsub_spi
          (ae_of_all _ fun y hy => by rw [hsupp y hy.2, mul_zero]),
        ← intervalIntegral.integral_of_le (by nlinarith [Real.pi_pos]), ← ha0, ← haN,
        ← intervalIntegral.sum_integral_adjacent_intervals (fun k hk =>
          (hlog_mul_int x).mono_set (uIcc_subset_uIcc (ha_uIcc k hk.le) (ha_uIcc (k + 1) hk))),
        ← Fin.sum_univ_eq_sum_range]
    rw [logEnergy, crossLogEnergy, intervalIntegral.integral_of_le hpi,
      setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioc.nullMeasurableSet hsub_spi
        (ae_of_all _ fun x hx => by rw [hsupp x hx.2, zero_mul]),
      ← intervalIntegral.integral_of_le (by nlinarith [Real.pi_pos]), ← ha0, ← haN,
      ← intervalIntegral.sum_integral_adjacent_intervals (fun k hk =>
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mpr
          (integrableOn_mul_logPotential hρ.boundedOnCircle hρ.boundedOnCircle)).mono_set
          (uIcc_subset_uIcc (ha_uIcc k hk.le) (ha_uIcc (k + 1) hk))),
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hmul_sum : (fun x => ρ x * logPotential ρ x) =
        fun x => ∑ r' : Fin N, ρ x * ∫ y in (a r'.1)..(a (r'.1 + 1)), logSineKernel (x - y) * ρ y :=
      funext fun x => by rw [hpot_split x, Finset.mul_sum]
    rw [hmul_sum, intervalIntegral.integral_finsetSum fun r' _ =>
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mpr (hcell_int r')).mono_set
        (uIcc_subset_uIcc (ha_uIcc r.1 r.isLt.le) (ha_uIcc (r.1 + 1) r.isLt))]
    rfl
  · intro r r' B hB
    unfold quantileCell
    have hinner : ∀ x ∈ Ioo (a r.1) (a (r.1 + 1)),
        (∫ y in (a r'.1)..(a (r'.1 + 1)), logSineKernel (x - y) * ρ y) ≤ B / (N : ℝ) := fun x hx => by
      rw [intervalIntegral.integral_of_le (ha_mono r'.1 (r'.1 + 1) (Nat.le_succ _) r'.isLt),
        integral_Ioc_eq_integral_Ioo]
      have hi : IntegrableOn (fun y => logSineKernel (x - y) * ρ y) (Ioo (a r'.1) (a (r'.1 + 1))) volume :=
        (((hlog_mul_int x).mono_set (uIcc_subset_uIcc (ha_uIcc r'.1 r'.isLt.le) (ha_uIcc (r'.1 + 1) r'.isLt))).1).mono_set Ioo_subset_Ioc_self
      calc ∫ y in Ioo (a r'.1) (a (r'.1 + 1)), logSineKernel (x - y) * ρ y
          ≤ ∫ y in Ioo (a r'.1) (a (r'.1 + 1)), B * ρ y := by
            refine integral_mono_ae hi (hρ_int_all.const_mul B).integrableOn ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
            exact mul_le_mul_of_nonneg_right (hB x hx y hy) (hρ_nn_all y)
        _ = B / (N : ℝ) := by
            rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (ha_mono r'.1 (r'.1 + 1) (Nat.le_succ _) r'.isLt),
              intervalIntegral.integral_const_mul, ha_mass r'.1 r'.isLt]; ring
    rw [intervalIntegral.integral_of_le (ha_mono r.1 (r.1 + 1) (Nat.le_succ _) r.isLt),
      integral_Ioc_eq_integral_Ioo]
    have ho : IntegrableOn (fun x => ρ x * ∫ y in (a r'.1)..(a (r'.1 + 1)), logSineKernel (x - y) * ρ y)
        (Ioo (a r.1) (a (r.1 + 1))) volume :=
      (hcell_int r').mono_set (fun x hx =>
        ⟨by nlinarith [Real.pi_pos, (ha_mem r.1 r.isLt.le).1, hx.1],
         by nlinarith [Real.pi_pos, (ha_mem (r.1 + 1) r.isLt).2, hx.2]⟩)
    calc ∫ x in Ioo (a r.1) (a (r.1 + 1)), ρ x * ∫ y in (a r'.1)..(a (r'.1 + 1)), logSineKernel (x - y) * ρ y
        ≤ ∫ x in Ioo (a r.1) (a (r.1 + 1)), ρ x * (B / (N : ℝ)) := by
          refine integral_mono_ae ho (hρ_int_all.mul_const _).integrableOn ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          exact mul_le_mul_of_nonneg_left (hinner x hx) (hρ_nn_all x)
      _ = B / (N : ℝ) ^ 2 := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (ha_mono r.1 (r.1 + 1) (Nat.le_succ _) r.isLt),
            intervalIntegral.integral_mul_const, ha_mass r.1 r.isLt]; ring

private lemma quantile_sum_combine {N : ℕ} (hN : 2 ≤ N) {L s_edge sin_min : ℝ}
    (hL : 0 < L) (hse : 0 < s_edge) (hsm : 0 < sin_min)
    (I : Fin N → Fin N → ℝ) (a : ℕ → ℝ) (α : Fin N → ℝ)
    (hI_all : ∀ r r' : Fin N, I r r' ≤ Real.log 2 / (N : ℝ) ^ 2)
    (hI_off : ∀ r r' : Fin N, r < r' → r'.1 + 1 < N →
      I r r' ≤ (logSineKernel (a (r'.1 + 1) - a r.1) + L / (s_edge * (N : ℝ))) / (N : ℝ) ^ 2 ∧
      I r' r ≤ (logSineKernel (a (r'.1 + 1) - a r.1) + L / (s_edge * (N : ℝ))) / (N : ℝ) ^ 2)
    (hsin_a : ∀ i j : Fin N, i < j → sin_min / (N : ℝ) ≤ Real.sin ((a j.1 - a i.1) / 2))
    (hpert : ∀ i j : Fin N, i < j →
      0 < Real.sin ((α j - α i) / 2) ∧
        logSineKernel (a j.1 - a i.1) - 1 / (2 * (N : ℝ)) ≤ logSineKernel (α i - α j)) :
    (∑ r : Fin N, ∑ r' : Fin N, I r r') -
        (L / s_edge + 3 * Real.log 2 + 2 * |Real.log (2 * sin_min)| + 3) * (1 + Real.log (N : ℝ)) / (N : ℝ) ≤
      (1 / (N : ℝ) ^ 2) * Real.log (‖uNWeylDenom N α‖ ^ 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  set P1 := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2 ∧ p.2.1 + 1 < N)
  set P2 := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.2 < p.1 ∧ p.1.1 + 1 < N)
  set PB := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => ¬ (p.1 < p.2 ∧ p.2.1 + 1 < N) ∧ ¬ (p.2 < p.1 ∧ p.1.1 + 1 < N))
  set Q := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1.1 + 2 ≤ p.2.1)
  set U := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2)
  have hdisj12 : Disjoint P1 P2 := Finset.disjoint_filter.mpr fun p _ h1 h2 => lt_asymm h1.1 h2.1
  have hdisjB : Disjoint (P1 ∪ P2) PB := Finset.disjoint_left.mpr fun p hp1 hp2 => by
    have ⟨hn1, hn2⟩ := (Finset.mem_filter.mp hp2).2
    rcases Finset.mem_union.mp hp1 with h | h
    · exact hn1 (Finset.mem_filter.mp h).2
    · exact hn2 (Finset.mem_filter.mp h).2
  have hcov : (P1 ∪ P2) ∪ PB = Finset.univ := by
    ext p; simp only [P1, P2, PB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases h1 : p.1 < p.2 ∧ p.2.1 + 1 < N
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : p.2 < p.1 ∧ p.1.1 + 1 < N
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨h1, h2⟩
  have hP1Q_sum : ∀ f : Fin N × Fin N → ℝ,
      ∑ p ∈ P1, (if hp : p.2.1 + 1 < N then f (p.1, ⟨p.2.1 + 1, hp⟩) else 0) = ∑ q ∈ Q, f q := fun f =>
    Finset.sum_bij (fun p hp => (p.1, ⟨p.2.1 + 1, (Finset.mem_filter.mp hp).2.2⟩))
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have : p.1.1 < p.2.1 := (Finset.mem_filter.mp hp).2.1; dsimp; omega⟩)
      (fun _ _ _ _ h => by rw [Prod.mk.injEq] at h; exact Prod.ext h.1 (Fin.ext (by have := congrArg Fin.val h.2; dsimp at this; omega)))
      (fun q hq => ⟨(q.1, ⟨q.2.1 - 1, by have := q.2.isLt; omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by have := (Finset.mem_filter.mp hq).2; dsimp; omega),
          by have := (Finset.mem_filter.mp hq).2; have := q.2.isLt; dsimp; omega⟩,
        Prod.ext rfl (Fin.ext (by have := (Finset.mem_filter.mp hq).2; dsimp; omega))⟩)
      (fun p hp => by simp [(Finset.mem_filter.mp hp).2.2])
  have hP2_swap : ∀ f : Fin N × Fin N → ℝ, ∑ p ∈ P2, f p = ∑ p ∈ P1, f (p.2, p.1) := fun f =>
    Finset.sum_bij (fun p _ => (p.2, p.1))
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp => ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
      (fun _ _ => rfl)
  have hsum_P1 : ∑ p ∈ P1, I p.1 p.2 ≤
      ∑ q ∈ Q, (logSineKernel (a q.2.1 - a q.1.1) + L / (s_edge * (N : ℝ))) / (N : ℝ) ^ 2 := by
    rw [← hP1Q_sum (fun q => (logSineKernel (a q.2.1 - a q.1.1) + L / (s_edge * (N : ℝ))) / (N : ℝ) ^ 2)]
    exact Finset.sum_le_sum fun p hp => by
      rw [dif_pos (Finset.mem_filter.mp hp).2.2]
      exact (hI_off p.1 p.2 (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2).1
  have hsum_P2 : ∑ p ∈ P2, I p.1 p.2 ≤
      ∑ q ∈ Q, (logSineKernel (a q.2.1 - a q.1.1) + L / (s_edge * (N : ℝ))) / (N : ℝ) ^ 2 := by
    rw [hP2_swap (fun p => I p.1 p.2), ← hP1Q_sum (fun q => (logSineKernel (a q.2.1 - a q.1.1) + L / (s_edge * (N : ℝ))) / (N : ℝ) ^ 2)]
    exact Finset.sum_le_sum fun p hp => by
      rw [dif_pos (Finset.mem_filter.mp hp).2.2]
      exact (hI_off p.1 p.2 (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2).2
  have hPB_card : PB.card ≤ 3 * N := by
    let D := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 = p.2)
    let R := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1.1 = N - 1)
    let C := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.2.1 = N - 1)
    have hsub : PB ⊆ D ∪ (R ∪ C) := fun p hp => by
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
      simp only [D, R, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · exact Or.inr (Or.inr (by have := p.2.isLt; omega))
      · exact Or.inl heq
      · exact Or.inr (Or.inl (by have := p.1.isLt; omega))
    have hD : D.card ≤ N := by
      simpa using Finset.card_le_card_of_injOn (s := D) (t := (Finset.univ : Finset (Fin N))) Prod.fst
        (fun _ _ => Finset.mem_univ _) fun p hp q hq h =>
        Prod.ext h ((Finset.mem_filter.mp hp).2.symm.trans (h.trans (Finset.mem_filter.mp hq).2))
    have hR : R.card ≤ N := by
      simpa using Finset.card_le_card_of_injOn (s := R) (t := (Finset.univ : Finset (Fin N))) Prod.snd
        (fun _ _ => Finset.mem_univ _) fun p hp q hq h =>
        Prod.ext (Fin.ext (by have := (Finset.mem_filter.mp hp).2; have := (Finset.mem_filter.mp hq).2; omega)) h
    have hC : C.card ≤ N := by
      simpa using Finset.card_le_card_of_injOn (s := C) (t := (Finset.univ : Finset (Fin N))) Prod.fst
        (fun _ _ => Finset.mem_univ _) fun p hp q hq h =>
        Prod.ext h (Fin.ext (by have := (Finset.mem_filter.mp hp).2; have := (Finset.mem_filter.mp hq).2; omega))
    calc PB.card ≤ (D ∪ (R ∪ C)).card := Finset.card_le_card hsub
      _ ≤ D.card + (R ∪ C).card := Finset.card_union_le _ _
      _ ≤ D.card + (R.card + C.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ 3 * N := by omega
  have hsum_PB : ∑ p ∈ PB, I p.1 p.2 ≤ 3 * Real.log 2 / (N : ℝ) := by
    calc ∑ p ∈ PB, I p.1 p.2 ≤ ∑ _p ∈ PB, Real.log 2 / (N : ℝ) ^ 2 := Finset.sum_le_sum fun p _ => hI_all p.1 p.2
      _ = (PB.card : ℝ) * (Real.log 2 / (N : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((3 * N : ℕ) : ℝ) * (Real.log 2 / (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hPB_card) (by positivity)
      _ = 3 * Real.log 2 / (N : ℝ) := by push_cast; field_simp [hNpos.ne']
  have hQ_sub : Q ⊆ U := fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by have := (Finset.mem_filter.mp hq).2; omega)⟩
  have hU_card : (U.card : ℝ) ≤ (N : ℝ) ^ 2 / 2 := by
    have hswap_nat : U.card = ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.2 < p.1)).card :=
      Finset.card_bij (s := U) (fun p _ => (p.2, p.1))
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun p hp => ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
    have hswap_U : (U.card : ℝ) = (((Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.2 < p.1)).card : ℝ) := by
      exact_mod_cast hswap_nat
    have hdisjU : Disjoint U ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.2 < p.1)) :=
      Finset.disjoint_filter.mpr fun p _ h1 h2 => lt_asymm h1 h2
    have hle : ((U ∪ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.2 < p.1)).card : ℝ) ≤
        ((Finset.univ : Finset (Fin N × Fin N)).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_univ _)
    rw [Finset.card_union_of_disjoint hdisjU, Nat.cast_add, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Nat.cast_mul, ← sq, ← hswap_U] at hle
    linarith
  have hQ_card : (Q.card : ℝ) ≤ (N : ℝ) ^ 2 / 2 := (Nat.cast_le.mpr (Finset.card_le_card hQ_sub)).trans hU_card
  have hU_diff : ∑ q ∈ Q, logSineKernel (a q.2.1 - a q.1.1) ≤
      (∑ p ∈ U, logSineKernel (a p.2.1 - a p.1.1)) + (N : ℝ) * (|Real.log (2 * sin_min)| + Real.log (N : ℝ)) := by
    have hsplit := Finset.sum_sdiff hQ_sub (f := fun p : Fin N × Fin N => logSineKernel (a p.2.1 - a p.1.1))
    have hcard_nat : (U \ Q).card ≤ N := by
      simpa using Finset.card_le_card_of_injOn (s := U \ Q) (t := (Finset.univ : Finset (Fin N)))
        Prod.fst (fun _ _ => Finset.mem_univ _) fun p hp q hq h => by
          have hp1 : p.1.1 < p.2.1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
          have hp2 : ¬ (p.1.1 + 2 ≤ p.2.1) := fun hc => (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
          have hq1 : q.1.1 < q.2.1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).2
          have hq2 : ¬ (q.1.1 + 2 ≤ q.2.1) := fun hc => (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
          have := congrArg Fin.val h; exact Prod.ext h (Fin.ext (by omega))
    have hcard_adj : ((U \ Q).card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcard_nat
    have hlb_adj : -(((U \ Q).card : ℝ) * (|Real.log (2 * sin_min)| + Real.log (N : ℝ))) ≤
        ∑ p ∈ U \ Q, logSineKernel (a p.2.1 - a p.1.1) := by
      rw [show -(((U \ Q).card : ℝ) * (|Real.log (2 * sin_min)| + Real.log (N : ℝ))) =
          ∑ _p ∈ U \ Q, -(|Real.log (2 * sin_min)| + Real.log (N : ℝ)) by rw [Finset.sum_const, nsmul_eq_mul]; ring]
      refine Finset.sum_le_sum fun p hp => ?_
      have hlt := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
      have hsa := hsin_a p.1 p.2 hlt
      have hsa_pos : 0 < Real.sin ((a p.2.1 - a p.1.1) / 2) := lt_of_lt_of_le (by positivity) hsa
      rw [logSineKernel, abs_of_pos (mul_pos two_pos hsa_pos)]
      have hlog := Real.log_le_log (by positivity : 0 < (2 * sin_min) / (N : ℝ))
        (show (2 * sin_min) / (N : ℝ) ≤ 2 * Real.sin ((a p.2.1 - a p.1.1) / 2) by
          linarith [show (2 * sin_min) / (N : ℝ) = 2 * (sin_min / (N : ℝ)) by ring])
      rw [Real.log_div (by positivity) hNpos.ne'] at hlog
      linarith [neg_abs_le (Real.log (2 * sin_min))]
    nlinarith [abs_nonneg (Real.log (2 * sin_min))]
  have hU_pert : ∑ p ∈ U, logSineKernel (a p.2.1 - a p.1.1) ≤
      (∑ p ∈ U, logSineKernel (α p.1 - α p.2)) + (N : ℝ) / 4 := by
    have h1 := Finset.sum_le_sum fun p (hp : p ∈ U) => (hpert p.1 p.2 (Finset.mem_filter.mp hp).2).2
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (U.card : ℝ) * (1 / (2 * (N : ℝ))) ≤ (N : ℝ) / 4 := by
      calc (U.card : ℝ) * (1 / (2 * (N : ℝ))) ≤ ((N : ℝ) ^ 2 / 2) * (1 / (2 * (N : ℝ))) :=
            mul_le_mul_of_nonneg_right hU_card (by positivity)
        _ = (N : ℝ) / 4 := by field_simp [hNpos.ne']; ring
    linarith
  have hU_eq_log : (2 / (N : ℝ) ^ 2) * (∑ p ∈ U, logSineKernel (α p.1 - α p.2)) =
      (1 / (N : ℝ) ^ 2) * Real.log (‖uNWeylDenom N α‖ ^ 2) := by
    have hne : ∀ i j : Fin N, i < j → Real.sin ((α i - α j) / 2) ≠ 0 := fun i j hij => by
      rw [show (α i - α j) / 2 = -((α j - α i) / 2) by ring, Real.sin_neg]
      exact neg_ne_zero.mpr (hpert i j hij).1.ne'
    rw [log_norm_sq_uNWeylDenom_eq_two_mul_sum_lt hne]
    have hsum_eq : ∑ p ∈ U, logSineKernel (α p.1 - α p.2) =
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), logSineKernel (α i - α j) := by
      dsimp only [U]; rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_filter]
    rw [hsum_eq]; ring
  have hsum_all : (∑ r : Fin N, ∑ r' : Fin N, I r r') = (∑ p ∈ P1, I p.1 p.2) + (∑ p ∈ P2, I p.1 p.2) + ∑ p ∈ PB, I p.1 p.2 := by
    rw [← Fintype.sum_prod_type', ← hcov, Finset.sum_union hdisjB, Finset.sum_union hdisj12]
  have hQ_exp : 2 * (∑ q ∈ Q, (logSineKernel (a q.2.1 - a q.1.1) + L / (s_edge * (N : ℝ))) / (N : ℝ) ^ 2) ≤
      (2 / (N : ℝ) ^ 2) * (∑ q ∈ Q, logSineKernel (a q.2.1 - a q.1.1)) + L / (s_edge * (N : ℝ)) := by
    simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]
    have h2 : 2 * ((Q.card : ℝ) * (L / (s_edge * (N : ℝ)) / (N : ℝ) ^ 2)) ≤ L / (s_edge * (N : ℝ)) := by
      calc 2 * ((Q.card : ℝ) * (L / (s_edge * (N : ℝ)) / (N : ℝ) ^ 2))
          ≤ 2 * (((N : ℝ) ^ 2 / 2) * (L / (s_edge * (N : ℝ)) / (N : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ_card (by positivity)) (by norm_num)
        _ = L / (s_edge * (N : ℝ)) := by field_simp [hNpos.ne', hse.ne']
    linarith [show 2 * ((∑ q ∈ Q, logSineKernel (a q.2.1 - a q.1.1)) / (N : ℝ) ^ 2) =
      (2 / (N : ℝ) ^ 2) * (∑ q ∈ Q, logSineKernel (a q.2.1 - a q.1.1)) by ring,
      show (Q.card : ℝ) * L / (s_edge * (N : ℝ)) / (N : ℝ) ^ 2 =
        (Q.card : ℝ) * (L / (s_edge * (N : ℝ)) / (N : ℝ) ^ 2) by ring]
  have hcomb1 : (2 / (N : ℝ) ^ 2) * (∑ q ∈ Q, logSineKernel (a q.2.1 - a q.1.1)) ≤
      (1 / (N : ℝ) ^ 2) * Real.log (‖uNWeylDenom N α‖ ^ 2) +
        (2 * |Real.log (2 * sin_min)| + 2 * Real.log (N : ℝ) + 1 / 2) / (N : ℝ) := by
    have hstep : ∑ q ∈ Q, logSineKernel (a q.2.1 - a q.1.1) ≤
        (∑ p ∈ U, logSineKernel (α p.1 - α p.2)) + (N : ℝ) / 4 +
          (N : ℝ) * (|Real.log (2 * sin_min)| + Real.log (N : ℝ)) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ 2 / (N : ℝ) ^ 2)
    rw [mul_add, mul_add, hU_eq_log] at hmul
    have halg : (2 / (N : ℝ) ^ 2) * ((N : ℝ) / 4) +
        (2 / (N : ℝ) ^ 2) * ((N : ℝ) * (|Real.log (2 * sin_min)| + Real.log (N : ℝ))) =
        (2 * |Real.log (2 * sin_min)| + 2 * Real.log (N : ℝ) + 1 / 2) / (N : ℝ) := by
      field_simp [hNpos.ne']; ring
    linarith
  have hC2_le : L / (s_edge * (N : ℝ)) + 3 * Real.log 2 / (N : ℝ) +
      (2 * |Real.log (2 * sin_min)| + 2 * Real.log (N : ℝ) + 1 / 2) / (N : ℝ) ≤
      (L / s_edge + 3 * Real.log 2 + 2 * |Real.log (2 * sin_min)| + 3) * (1 + Real.log (N : ℝ)) / (N : ℝ) := by
    have hrew : L / (s_edge * (N : ℝ)) = (L / s_edge) / (N : ℝ) := by ring
    rw [hrew, ← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hNpos.le
    nlinarith [show 0 ≤ (L / s_edge + 3 * Real.log 2 + 2 * |Real.log (2 * sin_min)|) * Real.log (N : ℝ) by positivity]
  linarith

/-- For any supported bounded-below-and-above admissible density `ρ` on `(-s π, s π]`,
    there exist quantile configurations `q : Fin N → ℝ` with uniform perturbation tolerance
    `c_δ / N²` achieving `fourierCosMode ρ 1 - O(1/N)` and `logEnergy ρ - O((1 + log N)/N)`. -/
theorem exists_circle_quantile_lower_bound {s m M : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hm : 0 < m) (hmM : m ≤ M) {ρ : ℝ → ℝ} (hρ : GWWAdmissibleDensity ρ)
    (hsupp : ∀ θ, θ ∉ Ioc (-(s * Real.pi)) (s * Real.pi) → ρ θ = 0)
    (hbounds : ∀ θ ∈ Ioc (-(s * Real.pi)) (s * Real.pi), m ≤ ρ θ ∧ ρ θ ≤ M) :
    ∃ (c_δ C₁ C₂ : ℝ) (N₀ : ℕ), 0 < c_δ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 2 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N → ∃ q : Fin N → ℝ, ∀ α : Fin N → ℝ,
        (∀ i : Fin N, |α i - q i| ≤ c_δ / (N : ℝ) ^ 2) →
          fourierCosMode ρ 1 - C₁ / (N : ℝ) ≤ (1 / (N : ℝ)) * ∑ i : Fin N, Real.cos (α i) ∧
          logEnergy ρ - C₂ * (1 + Real.log (N : ℝ)) / (N : ℝ) ≤
            (1 / (N : ℝ) ^ 2) * Real.log (‖uNWeylDenom N α‖ ^ 2) ∧
          0 < ‖uNWeylDenom N α‖ ^ 2 := by
  have hMpos : 0 < M := lt_of_lt_of_le hm hmM
  let L : ℝ := 1 / m
  have hL_pos : 0 < L := by positivity
  let c_s : ℝ := (1 - s) * Real.pi
  have hcs_pos : 0 < c_s := mul_pos (by linarith) Real.pi_pos
  let sin_min : ℝ := (2 / Real.pi) * min (1 / (2 * M)) (c_s / 2)
  have hsm_pos : 0 < sin_min := mul_pos (by positivity) (lt_min (by positivity) (by positivity))
  let s_edge : ℝ := (2 / Real.pi) * min (Real.pi / 2) c_s
  have hse_pos : 0 < s_edge := mul_pos (by positivity) (lt_min (by positivity) hcs_pos)
  let c_δ : ℝ := min (sin_min / 4) (c_s / 4)
  have hcδ_pos : 0 < c_δ := lt_min (by positivity) (by positivity)
  let C₁ : ℝ := L + c_δ
  let C₂ : ℝ := L / s_edge + 3 * Real.log 2 + 2 * |Real.log (2 * sin_min)| + 3
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨c_δ, C₁, C₂, 2, hcδ_pos, by dsimp only [C₁]; positivity, by dsimp only [C₂]; positivity, le_rfl, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  obtain ⟨a, ha0, haN, ha_mem, ha_mono, ha_mass, ha_gap⟩ :=
    exists_circle_quantile_partition hs0 hs1 hm hmM hρ hsupp hbounds hN
  have ha_step : ∀ k < N, a (k + 1) - a k ≤ L / (N : ℝ) := fun k hk => by
    have h := (ha_gap k (k + 1) (Nat.le_succ _) hk).2
    rw [Nat.add_sub_cancel_left, Nat.cast_one] at h
    exact h.trans_eq (by dsimp only [L]; ring)
  obtain ⟨hlog_split, hI_le_const⟩ :=
    quantile_cell_energy_props hs0 hs1 hρ hsupp ha0 haN ha_mem ha_mono ha_mass
  refine ⟨fun i => a i.1, fun α hα => ?_⟩
  have hsin_a : ∀ i j : Fin N, i < j → sin_min / (N : ℝ) ≤ Real.sin ((a j.1 - a i.1) / 2) := fun i j hij => by
    have hlo : 1 / (2 * M * (N : ℝ)) ≤ (a j.1 - a i.1) / 2 := by
      have hg := (ha_gap i.1 j.1 hij.le j.isLt.le).1
      have h1 : (1 : ℝ) ≤ ((j.1 - i.1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hij
      have h2 : 1 / (M * (N : ℝ)) ≤ a j.1 - a i.1 := (div_le_div_of_nonneg_right h1 (by positivity)).trans hg
      linarith [show 1 / (2 * M * (N : ℝ)) = (1 / (M * (N : ℝ))) / 2 by ring]
    have hhi : c_s / (2 * (N : ℝ)) ≤ Real.pi - (a j.1 - a i.1) / 2 := by
      have h1 : a j.1 - a i.1 ≤ 2 * s * Real.pi := by linarith [(ha_mem j.1 j.isLt.le).2, (ha_mem i.1 i.isLt.le).1]
      have h2 : c_s ≤ Real.pi - (a j.1 - a i.1) / 2 := by dsimp only [c_s]; linarith
      have h3 : c_s / (2 * (N : ℝ)) ≤ c_s := div_le_self hcs_pos.le (by linarith)
      linarith
    have hmin : min (1 / (2 * M)) (c_s / 2) / (N : ℝ) ≤ min ((a j.1 - a i.1) / 2) (Real.pi - (a j.1 - a i.1) / 2) :=
      le_min ((div_le_div_of_nonneg_right (min_le_left _ _) hNpos.le).trans (by rw [div_div]; exact hlo))
        ((div_le_div_of_nonneg_right (min_le_right _ _) hNpos.le).trans (by rw [div_div]; exact hhi))
    have hjord := sin_ge_jordan (u := (a j.1 - a i.1) / 2)
      (by linarith [show 0 < 1 / (2 * M * (N : ℝ)) by positivity])
      (by linarith [show 0 < c_s / (2 * (N : ℝ)) by positivity])
    calc sin_min / (N : ℝ) = (2 / Real.pi) * (min (1 / (2 * M)) (c_s / 2) / (N : ℝ)) := by dsimp only [sin_min]; ring
      _ ≤ (2 / Real.pi) * min ((a j.1 - a i.1) / 2) (Real.pi - (a j.1 - a i.1) / 2) :=
          mul_le_mul_of_nonneg_left hmin (by positivity)
      _ ≤ Real.sin ((a j.1 - a i.1) / 2) := hjord
  have hpert : ∀ i j : Fin N, i < j →
      0 < Real.sin ((α j - α i) / 2) ∧
        logSineKernel (a j.1 - a i.1) - 1 / (2 * (N : ℝ)) ≤ logSineKernel (α i - α j) := fun i j hij => by
    have hsa := hsin_a i j hij
    have hsa_pos : 0 < Real.sin ((a j.1 - a i.1) / 2) := lt_of_lt_of_le (by positivity) hsa
    have hdiff_le : |(α j - α i) / 2 - (a j.1 - a i.1) / 2| ≤ c_δ / (N : ℝ) ^ 2 := by
      have hrew : (α j - α i) / 2 - (a j.1 - a i.1) / 2 = ((α j - a j.1) - (α i - a i.1)) / 2 := by ring
      rw [hrew, abs_div, show |(2 : ℝ)| = 2 from abs_of_pos two_pos]
      have htri := (abs_sub (α j - a j.1) (α i - a i.1)).trans (add_le_add (hα j) (hα i))
      linarith
    have hsin_diff : Real.sin ((a j.1 - a i.1) / 2) - c_δ / (N : ℝ) ^ 2 ≤ Real.sin ((α j - α i) / 2) := by
      have h1 := (Real.abs_sin_sub_sin_le ((α j - α i) / 2) ((a j.1 - a i.1) / 2)).trans hdiff_le
      linarith [(abs_le.mp h1).1]
    have hrat : c_δ / (N : ℝ) ^ 2 ≤ (1 / (4 * (N : ℝ))) * Real.sin ((a j.1 - a i.1) / 2) := by
      have hc : c_δ ≤ sin_min / 4 := min_le_left _ _
      calc c_δ / (N : ℝ) ^ 2 ≤ (sin_min / 4) / (N : ℝ) ^ 2 := div_le_div_of_nonneg_right hc (sq_nonneg _)
        _ = (1 / (4 * (N : ℝ))) * (sin_min / (N : ℝ)) := by field_simp [hNpos.ne']
        _ ≤ (1 / (4 * (N : ℝ))) * Real.sin ((a j.1 - a i.1) / 2) := mul_le_mul_of_nonneg_left hsa (by positivity)
    have hfac_ge : (1 - 1 / (4 * (N : ℝ))) * Real.sin ((a j.1 - a i.1) / 2) ≤ Real.sin ((α j - α i) / 2) := by linarith
    have h1m_pos : 0 < 1 - 1 / (4 * (N : ℝ)) := by
      have : 1 / (4 * (N : ℝ)) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hsin_α_pos : 0 < Real.sin ((α j - α i) / 2) := lt_of_lt_of_le (mul_pos h1m_pos hsa_pos) hfac_ge
    refine ⟨hsin_α_pos, ?_⟩
    rw [logSineKernel_symm (α i) (α j), logSineKernel, logSineKernel,
      abs_of_pos (mul_pos two_pos hsa_pos), abs_of_pos (mul_pos two_pos hsin_α_pos)]
    have hlog := Real.log_le_log (mul_pos h1m_pos (mul_pos two_pos hsa_pos))
      (show (1 - 1 / (4 * (N : ℝ))) * (2 * Real.sin ((a j.1 - a i.1) / 2)) ≤ 2 * Real.sin ((α j - α i) / 2) by linarith)
    rw [Real.log_mul h1m_pos.ne' (mul_pos two_pos hsa_pos).ne'] at hlog
    have hlog1m := log_one_sub_ge (x := 1 / (4 * (N : ℝ))) (by positivity)
      (one_div_le_one_div_of_le (show (0 : ℝ) < 2 by norm_num) (by linarith))
    linarith [show 2 * (1 / (4 * (N : ℝ))) = 1 / (2 * (N : ℝ)) by ring]
  have hden_pos : 0 < ‖uNWeylDenom N α‖ ^ 2 := by
    rw [norm_sq_uNWeylDenom_eq_prod_lt]
    refine sq_pos_of_pos (Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_)
    have hsp := (hpert i j (Finset.mem_filter.mp hj).2).1
    rw [show (α i - α j) / 2 = -((α j - α i) / 2) by ring, Real.sin_neg, mul_neg, abs_neg]
    exact abs_pos.mpr (mul_pos two_pos hsp).ne'
  have hI_all : ∀ r r' : Fin N, quantileCell ρ a N r r' ≤ Real.log 2 / (N : ℝ) ^ 2 := fun r r' =>
    hI_le_const r r' (Real.log 2) fun x _ y _ => by
      rw [logSineKernel]
      by_cases h0 : |2 * Real.sin ((x - y) / 2)| = 0
      · rw [h0, Real.log_zero]; exact hlog2_nn
      · exact Real.log_le_log (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0))
          (by rw [abs_mul, abs_of_pos two_pos]; linarith [Real.abs_sin_le_one ((x - y) / 2)])
  have hI_off : ∀ r r' : Fin N, r < r' → ∀ hr' : r'.1 + 1 < N,
      quantileCell ρ a N r r' ≤ (logSineKernel (a (r'.1 + 1) - a r.1) + L / (s_edge * (N : ℝ))) / (N : ℝ) ^ 2 ∧
      quantileCell ρ a N r' r ≤ (logSineKernel (a (r'.1 + 1) - a r.1) + L / (s_edge * (N : ℝ))) / (N : ℝ) ^ 2 := by
    intro r r' hrr' hr'
    have hcell_pt : ∀ x ∈ Ioo (a r.1) (a (r.1 + 1)), ∀ y ∈ Ioo (a r'.1) (a (r'.1 + 1)),
        logSineKernel (y - x) ≤ logSineKernel (a (r'.1 + 1) - a r.1) + L / (s_edge * (N : ℝ)) := fun x hx y hy =>
      logSineKernel_cell_upper_bound hs1 hL_pos hse_pos hNpos rfl
        (by linarith [hx.2, hy.1, ha_mono (r.1 + 1) r'.1 hrr' r'.isLt.le])
        (by linarith [hx.1, hy.2])
        (by linarith [(ha_mem (r'.1 + 1) hr'.le).2, (ha_mem r.1 r.isLt.le).1])
        (by linarith [hx.2, hy.1, ha_step r.1 r.isLt, ha_step r'.1 r'.isLt,
          show 2 * L / (N : ℝ) = L / (N : ℝ) + L / (N : ℝ) by ring])
    exact ⟨hI_le_const r r' _ fun x hx y hy => by rw [logSineKernel_symm]; exact hcell_pt x hx y hy,
      hI_le_const r' r _ fun x hx y hy => hcell_pt y hy x hx⟩
  refine ⟨quantile_cos_lower_bound hs0 hs1 hL_pos hcδ_pos hρ hsupp hN ha0 haN ha_mono ha_mass ha_step hα, ?_, hden_pos⟩
  rw [hlog_split]
  exact quantile_sum_combine hN hL_pos hse_pos hsm_pos (quantileCell ρ a N) a α hI_all hI_off hsin_a hpert

end
end EverythingIsALie.YangMills2D.GrossWittenWadia
