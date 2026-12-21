/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Bridge.YangMills2DDouglasKazakovStrongInnerPotential

/-!
# Strong-Coupling Variational Optimality and Full-Domain Douglas–Kazakov Phase Transition

This module proves exact strong-phase variational optimality
(`dk_strong_area_unique_maximizer`), identifies the exact strong-phase energy
`dkEnergy (dkArea m) (dkStrongDensity m) = dkFreeEnergyStrong (dkArea m)` via the
variational envelope squeeze, and closes the unified full-domain variational
Douglas–Kazakov third-order phase transition theorem for all `A > 0`.

## Main results

- `dk_strong_area_unique_maximizer`: for every `A > π²` (with `m = dkModulus A`)
  and every admissible density `ρ`, `dkEnergy A ρ ≤ dkEnergy A (dkStrongDensity m)`
  with equality iff `ρ =ᵐ[volume] dkStrongDensity m`.
- `dkSaddleDensity`, `dkSaddleDensity_admissible`, `dkSaddleDensity_maximizer`:
  unified optimizer over all `A > 0` (`dkWignerDensity A` for `0 < A ≤ π²`,
  `dkStrongDensity (dkModulus A)` for `A > π²`).
- `dkEnergy_dkSaddleDensity`, `dkEnergy_dkStrongDensity`,
  `dkEnergy_dkStrongDensity_modulus`: exact energy identification on all of `(0, ∞)`.
- `dk_variational_free_energy_eq`, `dk_variational_third_order_phase_transition`:
  unified full-domain variational theorem for all `A > 0`.
-/

namespace EverythingIsALie.Bridge.YangMills2D

open MeasureTheory Set Filter Topology Real
open EverythingIsALie.Bridge.GrossWittenWadia
open scoped Real

/-- Unified variational optimizer of `dkEnergy A` for every `A > 0`. -/
noncomputable def dkSaddleDensity (A : ℝ) : ℝ → ℝ :=
  if A ≤ Real.pi ^ 2 then dkWignerDensity A else dkStrongDensity (dkModulus A)

private lemma dkArea_neg_half_lt_pi_sq : dkArea (-(1 / 2 : ℝ)) < Real.pi ^ 2 := by
  rw [← dkArea_zero]
  exact strictMonoOn_dkArea (mem_Iio.mpr (by norm_num)) (mem_Iio.mpr zero_lt_one) (by norm_num)

private lemma dkModulus_mem_Ioo {A : ℝ} (hA : Real.pi ^ 2 < A) : dkModulus A ∈ Ioo (0 : ℝ) 1 := by
  have hbij := dkModulus_bijOn.1 hA.le
  refine ⟨lt_of_le_of_ne hbij.1 fun h0 => ?_, hbij.2⟩
  have hAe := dkArea_dkModulus (lt_trans dkArea_neg_half_lt_pi_sq hA)
  rw [← h0, dkArea_zero] at hAe; linarith

/-! ### Section 1: Strong-Phase Variational Optimality (`dk_strong_area_unique_maximizer`) -/

private lemma integrable_mul_dkLogPotential {f g : ℝ → ℝ}
    (hf : CompactlySupportedBounded f) (hg : CompactlySupportedBounded g) :
    Integrable (fun x => f x * dkLogPotential g x) volume := by
  obtain ⟨Rf, hRf, hsf⟩ := hf.support_bound
  obtain ⟨Rg, hRg, hsg⟩ := hg.support_bound
  obtain ⟨Mf, hMf0, hMf⟩ := hf.bounded
  obtain ⟨Mg, hMg0, hMg⟩ := hg.bounded
  let R : ℝ := max Rf Rg
  have hR : 0 < R := lt_max_of_lt_left hRf
  let μ := volume.restrict (Icc (-R) R)
  have hpot_meas : AEStronglyMeasurable (dkLogPotential g) μ := by
    have hker : Measurable (fun p : ℝ × ℝ => Real.log |p.1 - p.2|) :=
      Real.measurable_log.comp (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd))
    have hprod : AEStronglyMeasurable (fun p : ℝ × ℝ => Real.log |p.1 - p.2| * g p.2) (μ.prod μ) :=
      hker.aestronglyMeasurable.mul hg.aestronglyMeasurable.restrict.comp_snd
    exact hprod.integral_prod_right'.congr (ae_of_all _ fun x => by
      dsimp only [μ]; rw [dkLogPotential, integral_eq_setIntegral_Ioo_of_support (R := R) (fun y hy => by
        rw [hsg y (lt_of_le_of_lt (le_max_right _ _) hy), mul_zero]),
        ← integral_Ioc_eq_integral_Ioo, ← integral_Icc_eq_integral_Ioc])
  let C : ℝ := Mg * ∫ u in (-2 * R)..(2 * R), abs (Real.log |u|)
  have hC0 : 0 ≤ C := mul_nonneg hMg0 (intervalIntegral.integral_nonneg (by linarith) fun _ _ => abs_nonneg _)
  have hpot_bdd : ∀ x ∈ Icc (-R) R, |dkLogPotential g x| ≤ C := fun x hx => by
    rw [dkLogPotential, integral_eq_setIntegral_Ioo_of_support (R := R) (fun y hy => by
      rw [hsg y (lt_of_le_of_lt (le_max_right _ _) hy), mul_zero]),
      ← integral_Ioc_eq_integral_Ioo]
    have hlog_int : ∀ a b : ℝ, IntervalIntegrable (fun u : ℝ => abs (Real.log |u|)) volume a b := fun a b => by
      simpa [Real.log_abs] using (intervalIntegral.intervalIntegrable_log' (a := a) (b := b)).abs
    have hdom : IntegrableOn (fun y => Mg * abs (Real.log |x - y|)) (Ioc (-R) R) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -R ≤ R)).mp
        ((log_abs_sub_intervalIntegrable x (-R) R).abs.const_mul Mg)
    calc |∫ y in Ioc (-R) R, Real.log |x - y| * g y|
        ≤ ∫ y in Ioc (-R) R, |Real.log |x - y| * g y| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (f := fun y => Real.log |x - y| * g y) (μ := volume.restrict (Ioc (-R) R))
      _ ≤ ∫ y in Ioc (-R) R, Mg * abs (Real.log |x - y|) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hdom (ae_of_all _ fun y => by
            dsimp only; rw [abs_mul, mul_comm]; exact mul_le_mul (hMg y) le_rfl (abs_nonneg _) hMg0)
      _ = Mg * ∫ u in (x - R)..(x + R), abs (Real.log |u|) := by
          rw [← intervalIntegral.integral_of_le (by linarith : -R ≤ R), intervalIntegral.integral_const_mul]
          congr 1
          simpa [sub_neg_eq_add] using
            intervalIntegral.integral_comp_sub_left (fun u => abs (Real.log |u|)) x (a := -R) (b := R)
      _ ≤ C := by
          refine mul_le_mul_of_nonneg_left ?_ hMg0
          have h1 : 0 ≤ ∫ u in (-2 * R)..(x - R), abs (Real.log |u|) :=
            intervalIntegral.integral_nonneg (by linarith [hx.1]) fun _ _ => abs_nonneg _
          have h2 : 0 ≤ ∫ u in (x + R)..(2 * R), abs (Real.log |u|) :=
            intervalIntegral.integral_nonneg (by linarith [hx.2]) fun _ _ => abs_nonneg _
          have hadd1 := intervalIntegral.integral_add_adjacent_intervals
            (hlog_int (-2 * R) (x - R)) (hlog_int (x - R) (x + R))
          have hadd2 := intervalIntegral.integral_add_adjacent_intervals
            (hlog_int (-2 * R) (x + R)) (hlog_int (x + R) (2 * R))
          linarith
  have hmeas_all : AEStronglyMeasurable (fun x => f x * dkLogPotential g x) volume := by
    have hrew : (fun x => f x * dkLogPotential g x) = (Icc (-R) R).indicator (fun x => f x * dkLogPotential g x) :=
      funext fun x => by
        by_cases hx : x ∈ Icc (-R) R
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx, hsf x (by
            rw [mem_Icc, not_and_or, not_le, not_le] at hx
            rcases hx with h | h
            · exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le (by linarith : R < -x) (neg_le_abs x))
            · exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le h (le_abs_self x))), zero_mul]
    rw [hrew, aestronglyMeasurable_indicator_iff measurableSet_Icc]
    exact hf.aestronglyMeasurable.restrict.mul hpot_meas
  have hdom_all : Integrable ((Icc (-R) R).indicator (fun _ : ℝ => Mf * C)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := Mf * C))
  refine hdom_all.mono' hmeas_all (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  by_cases hx : x ∈ Icc (-R) R
  · rw [indicator_of_mem hx, abs_mul]; exact mul_le_mul (hMf x) (hpot_bdd x hx) (abs_nonneg _) hMf0
  · rw [indicator_of_notMem hx, hsf x (by
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with h | h
      · exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le (by linarith : R < -x) (neg_le_abs x))
      · exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le h (le_abs_self x))), zero_mul, abs_zero]

/-- Exact strong-phase variational optimality theorem: for every `A > π²` (with `m = dkModulus A`)
    and every admissible density `ρ`, `dkEnergy A ρ ≤ dkEnergy A (dkStrongDensity m)`,
    with equality iff `ρ =ᵐ[volume] dkStrongDensity m`. -/
theorem dk_strong_area_unique_maximizer {A : ℝ} (hA : Real.pi ^ 2 < A)
    {ρ : ℝ → ℝ} (hρ : DKAdmissibleDensity ρ) :
    dkEnergy A ρ ≤ dkEnergy A (dkStrongDensity (dkModulus A)) ∧
      (dkEnergy A ρ = dkEnergy A (dkStrongDensity (dkModulus A)) ↔
        ρ =ᵐ[volume] dkStrongDensity (dkModulus A)) := by
  let m := dkModulus A
  have hm_mem : m ∈ Ioo (0 : ℝ) 1 := dkModulus_mem_Ioo hA
  have hm0 : 0 < m := hm_mem.1; have hm1 : m < 1 := hm_mem.2
  have hAm : dkArea m = A := dkArea_dkModulus (lt_trans dkArea_neg_half_lt_pi_sq hA)
  let ρ₀ := dkStrongDensity m
  have hρ₀ := dkStrongDensity_admissible hm0 hm1
  have hdiff_csb := hρ.csb.sub hρ₀.csb
  have hmean0 : ∫ h : ℝ, (ρ h - ρ₀ h) = 0 := by
    rw [integral_sub hρ.csb.integrable hρ₀.csb.integrable, hρ.integral_eq_one, hρ₀.integral_eq_one, sub_self]
  have hquad : (∫ h : ℝ, h ^ 2 * ρ h) - (∫ h : ℝ, h ^ 2 * ρ₀ h) = ∫ h : ℝ, h ^ 2 * (ρ h - ρ₀ h) := by
    rw [← integral_sub (hρ.csb.mul_continuous (continuous_pow 2)).integrable
      (hρ₀.csb.mul_continuous (continuous_pow 2)).integrable]
    congr 1; funext h; ring
  have hcross_int : Integrable (fun h => (ρ h - ρ₀ h) * dkLogPotential ρ₀ h) volume :=
    integrable_mul_dkLogPotential hdiff_csb hρ₀.csb
  have hlin : -(A / 2) * (∫ h : ℝ, h ^ 2 * (ρ h - ρ₀ h)) + 2 * dkCrossLogEnergy (fun h => ρ h - ρ₀ h) ρ₀ =
      ∫ h : ℝ, (ρ h - ρ₀ h) * (2 * dkLogPotential ρ₀ h - (A / 2) * h ^ 2 - 2 * dkStrongPotentialConst m) := by
    have hi_q : Integrable (fun h => -(A / 2) * (h ^ 2 * (ρ h - ρ₀ h))) volume :=
      (hdiff_csb.mul_continuous (continuous_pow 2)).integrable.const_mul _
    have hi_c : Integrable (fun h => 2 * ((ρ h - ρ₀ h) * dkLogPotential ρ₀ h)) volume := hcross_int.const_mul 2
    have hi_qc : Integrable (fun h => -(A / 2) * (h ^ 2 * (ρ h - ρ₀ h)) +
        2 * ((ρ h - ρ₀ h) * dkLogPotential ρ₀ h)) volume := hi_q.add hi_c
    have hi_C : Integrable (fun h => (ρ h - ρ₀ h) * (2 * dkStrongPotentialConst m)) volume :=
      hdiff_csb.integrable.mul_const _
    have hsubC : ∫ h : ℝ, (ρ h - ρ₀ h) * (2 * dkStrongPotentialConst m) = 0 := by
      rw [integral_mul_const, hmean0, zero_mul]
    rw [dkCrossLogEnergy, ← integral_const_mul, ← integral_const_mul, ← integral_add hi_q hi_c,
      ← sub_zero (∫ h : ℝ, _), ← hsubC, ← integral_sub hi_qc hi_C]
    congr 1; funext h; ring
  have hexp : dkEnergy A ρ - dkEnergy A ρ₀ =
      (∫ h : ℝ, (ρ h - ρ₀ h) * (2 * dkLogPotential ρ₀ h - (A / 2) * h ^ 2 - 2 * dkStrongPotentialConst m)) +
        dkLogEnergy (fun h => ρ h - ρ₀ h) := by
    rw [show dkEnergy A ρ - dkEnergy A ρ₀ = -(A / 2) * ((∫ h : ℝ, h ^ 2 * ρ h) - (∫ h : ℝ, h ^ 2 * ρ₀ h)) +
      (dkLogEnergy ρ - dkLogEnergy ρ₀) by rw [dkEnergy, dkEnergy]; ring,
      hquad, dkLogEnergy_sub_expansion hρ.csb hρ₀.csb, ← add_assoc, hlin]
  have hfirst_nonpos : (∫ h : ℝ, (ρ h - ρ₀ h) *
      (2 * dkLogPotential ρ₀ h - (A / 2) * h ^ 2 - 2 * dkStrongPotentialConst m)) ≤ 0 := by
    refine integral_nonpos fun h => ?_
    by_cases hlt : |h| < dkB m
    · have hρ0_1 : ρ₀ h = 1 := by dsimp only [ρ₀, dkStrongDensity]; rw [if_pos hlt.le]
      have hgt := dkLogPotential_dkStrongDensity_gt_inner hm0 hm1 hlt
      rw [hAm] at hgt
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hρ.le_one h]) (by linarith)
    · by_cases hle : |h| ≤ dkA m
      · have heq := dkLogPotential_dkStrongDensity_eq_band hm0 hm1 (le_of_not_gt hlt) hle
        rw [hAm] at heq
        change (ρ h - ρ₀ h) * (2 * dkLogPotential ρ₀ h - A / 2 * h ^ 2 - 2 * dkStrongPotentialConst m) ≤ 0
        rw [show 2 * dkLogPotential ρ₀ h - A / 2 * h ^ 2 - 2 * dkStrongPotentialConst m = 0 by linarith,
          mul_zero]
      · have hρ0_0 : ρ₀ h = 0 := dkStrongDensity_eq_zero_of_ge hm0 hm1 (lt_of_not_ge hle).le
        have hlt_out := dkLogPotential_dkStrongDensity_lt_outer hm0 hm1 (lt_of_not_ge hle)
        rw [hAm] at hlt_out
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hρ.nonneg h]) (by linarith)
  have hsec_nonpos := dkLogEnergy_nonpos hdiff_csb hmean0
  refine ⟨by linarith, ⟨fun heq => ((dkLogEnergy_eq_zero_iff hdiff_csb hmean0).mp (by linarith)).mono
    fun _ hh => sub_eq_zero.mp hh, fun hae => ?_⟩⟩
  rw [dkEnergy, integral_congr_ae (hae.mono fun _ hh => by rw [hh]),
    dkLogEnergy_congr_ae hρ.csb hρ₀.csb hae, ← dkEnergy]

/-! ### Section 2: Exact Envelope Squeeze and Unified Full-Domain Variational Theorem -/

lemma dkSaddleDensity_admissible {A : ℝ} (hA : 0 < A) : DKAdmissibleDensity (dkSaddleDensity A) := by
  unfold dkSaddleDensity; split_ifs with hle
  · exact (dkWignerDensity_admissible_iff hA).mpr hle
  · have hm := dkModulus_mem_Ioo (lt_of_not_ge hle)
    exact dkStrongDensity_admissible hm.1 hm.2

lemma dkSaddleDensity_maximizer {A : ℝ} (hA : 0 < A) {ρ : ℝ → ℝ} (hρ : DKAdmissibleDensity ρ) :
    dkEnergy A ρ ≤ dkEnergy A (dkSaddleDensity A) ∧
      (dkEnergy A ρ = dkEnergy A (dkSaddleDensity A) ↔ ρ =ᵐ[volume] dkSaddleDensity A) := by
  unfold dkSaddleDensity; split_ifs with hle
  · rw [dkEnergy_dkWignerDensity hA]; exact dk_small_area_unique_maximizer hA hle hρ
  · exact dk_strong_area_unique_maximizer (lt_of_not_ge hle) hρ

private lemma integral_sq_mul_dkSaddleDensity {A : ℝ} (hA : 0 < A) :
    -(1 / 2 : ℝ) * (∫ h : ℝ, h ^ 2 * dkSaddleDensity A h) = deriv dkFreeEnergy A := by
  have htr := douglas_kazakov_third_order_phase_transition
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hF_d1 : ∀ B > 0, HasDerivAt dkFreeEnergy
      (if B ≤ Real.pi ^ 2 then -(1 / (2 * B)) else dkFreeEnergyDerivStrong B) B := by
    intro B hB
    rcases lt_trichotomy B (Real.pi ^ 2) with hlt | rfl | hgt
    · rw [if_pos hlt.le]
      have hd : HasDerivAt dkFreeEnergyWeak (-(1 / (2 * B))) B :=
        ((hasDerivAt_const B (-(3 / 4 : ℝ))).fun_sub ((Real.hasDerivAt_log hB.ne').const_mul (1 / 2 : ℝ))).congr_deriv
          (by field_simp [hB.ne']; ring)
      exact hd.congr_of_eventuallyEq
        (by filter_upwards [Iio_mem_nhds hlt] with x hx; simp [dkFreeEnergy, (mem_Iio.mp hx).le])
    · rw [if_pos le_rfl]
      have hdiff : DifferentiableAt ℝ dkFreeEnergy (Real.pi ^ 2) :=
        (htr.1.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hpi2)
      simpa [htr.2.2.2.1] using hdiff.hasDerivAt
    · rw [if_neg (not_le.mpr hgt)]
      exact (hasDerivAt_dkFreeEnergyStrong (lt_trans dkArea_neg_half_lt_pi_sq hgt)).congr_of_eventuallyEq
        (by filter_upwards [Ioi_mem_nhds hgt] with x hx; simp [dkFreeEnergy, not_le.mpr (mem_Ioi.mp hx)])
  rw [(hF_d1 A hA).deriv]
  unfold dkSaddleDensity; split_ifs with hle
  · rw [integral_sq_mul_dkWignerDensity hA]; ring
  · have hm := dkModulus_mem_Ioo (lt_of_not_ge hle)
    rw [integral_sq_mul_dkStrongDensity hm.1 hm.2]; rfl

/-- Exact energy equality `dkEnergy A (dkSaddleDensity A) = dkFreeEnergy A` for ALL `A > 0`
    via the variational envelope squeeze. -/
theorem dkEnergy_dkSaddleDensity {A : ℝ} (hA : 0 < A) :
    dkEnergy A (dkSaddleDensity A) = dkFreeEnergy A := by
  let E : ℝ → ℝ := fun B => dkEnergy B (dkSaddleDensity B)
  let M : ℝ → ℝ := fun B => -(1 / 2 : ℝ) * ∫ h : ℝ, h ^ 2 * dkSaddleDensity B h
  have htr := douglas_kazakov_third_order_phase_transition
  have hM_eq : ∀ B ∈ Ioi (0 : ℝ), M B = deriv dkFreeEnergy B := fun B hB => integral_sq_mul_dkSaddleDensity hB
  have hM_cont : ContinuousOn M (Ioi 0) :=
    ((htr.1.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).congr fun B hB => hM_eq B hB)
  have hE_deriv : ∀ B ∈ Ioi (0 : ℝ), HasDerivAt E (M B) B := by
    intro B hB
    rw [hasDerivAt_iff_tendsto_slope]
    refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' ?_
      (show Tendsto (fun C => |M C - M B|) (𝓝[≠] B) (𝓝 0) from by
        have hc : ContinuousAt M B := hM_cont.continuousAt (Ioi_mem_nhds hB)
        simpa [sub_self] using (hc.tendsto.sub_const (M B)).abs.mono_left (nhdsWithin_le_nhds (s := {B}ᶜ))))
    filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds hB))] with C ⟨hCne, hC0⟩
    have hne : C - B ≠ 0 := sub_ne_zero.mpr (mem_compl_singleton_iff.mp hCne)
    have h1 : dkEnergy C (dkSaddleDensity B) ≤ E C :=
      (dkSaddleDensity_maximizer hC0 (dkSaddleDensity_admissible hB)).1
    have h2 : dkEnergy B (dkSaddleDensity C) ≤ E B :=
      (dkSaddleDensity_maximizer hB (dkSaddleDensity_admissible hC0)).1
    have hdiff1 : dkEnergy C (dkSaddleDensity B) - E B = M B * (C - B) := by
      dsimp only [E, M, dkEnergy]; ring
    have hdiff2 : E C - dkEnergy B (dkSaddleDensity C) = M C * (C - B) := by
      dsimp only [E, M, dkEnergy]; ring
    have hlo : M B * (C - B) ≤ E C - E B := by linarith
    have hhi : E C - E B ≤ M C * (C - B) := by linarith
    rw [Real.norm_eq_abs, slope_def_field, abs_le]
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have ha : M C ≤ (E C - E B) / (C - B) := (le_div_iff_of_neg hneg).mpr hhi
      have hb : (E C - E B) / (C - B) ≤ M B := (div_le_iff_of_neg hneg).mpr hlo
      constructor <;> linarith [neg_abs_le (M C - M B), le_abs_self (M C - M B), abs_nonneg (M C - M B)]
    · have ha : M B ≤ (E C - E B) / (C - B) := (le_div_iff₀ hpos).mpr hlo
      have hb : (E C - E B) / (C - B) ≤ M C := (div_le_iff₀ hpos).mpr hhi
      constructor <;> linarith [neg_abs_le (M C - M B), le_abs_self (M C - M B), abs_nonneg (M C - M B)]
  have hF_deriv : ∀ B ∈ Ioi (0 : ℝ), HasDerivAt dkFreeEnergy (M B) B := fun B hB => by
    rw [hM_eq B hB]
    exact ((htr.1.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hB)).hasDerivAt
  have hG_deriv : ∀ B ∈ Ioi (0 : ℝ), HasDerivAt (fun x => E x - dkFreeEnergy x) 0 B := fun B hB =>
    ((hE_deriv B hB).sub (hF_deriv B hB)).congr_deriv (sub_self _)
  have hG_eq : E A - dkFreeEnergy A = E (Real.pi ^ 2) - dkFreeEnergy (Real.pi ^ 2) := by
    have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    rcases lt_trichotomy A (Real.pi ^ 2) with hlt | rfl | hgt
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun x => E x - dkFreeEnergy x) (fun _ => 0) hlt
        (fun x hx => (hG_deriv x (lt_of_lt_of_le hA hx.1)).continuousAt.continuousWithinAt)
        (fun x hx => hG_deriv x (lt_trans hA hx.1))
      have h0 : (E (Real.pi ^ 2) - dkFreeEnergy (Real.pi ^ 2)) - (E A - dkFreeEnergy A) = 0 :=
        (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
      linarith
    · rfl
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun x => E x - dkFreeEnergy x) (fun _ => 0) hgt
        (fun x hx => (hG_deriv x (lt_of_lt_of_le hpi2 hx.1)).continuousAt.continuousWithinAt)
        (fun x hx => hG_deriv x (lt_trans hpi2 hx.1))
      have h0 : (E A - dkFreeEnergy A) - (E (Real.pi ^ 2) - dkFreeEnergy (Real.pi ^ 2)) = 0 :=
        (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hgt.ne')
      linarith
  have hpi : E (Real.pi ^ 2) = dkFreeEnergy (Real.pi ^ 2) := by
    simp [E, dkSaddleDensity, dkFreeEnergy, dkEnergy_dkWignerDensity (sq_pos_of_pos Real.pi_pos)]
  linarith

/-- Exact strong-phase energy identification in modulus form:
    `dkEnergy (dkArea m) (dkStrongDensity m) = dkFreeEnergyStrong (dkArea m)` for `m ∈ (0, 1)`. -/
theorem dkEnergy_dkStrongDensity {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    dkEnergy (dkArea m) (dkStrongDensity m) = dkFreeEnergyStrong (dkArea m) := by
  have hA_gt : Real.pi ^ 2 < dkArea m := by
    rw [← dkArea_zero]; exact strictMonoOn_dkArea (mem_Iio.mpr zero_lt_one) hm1 hm0
  have hA0 : 0 < dkArea m := lt_trans (sq_pos_of_pos Real.pi_pos) hA_gt
  have h := dkEnergy_dkSaddleDensity hA0
  rw [dkSaddleDensity, dkFreeEnergy, if_neg (not_le.mpr hA_gt), if_neg (not_le.mpr hA_gt),
    dkModulus_dkArea ⟨by linarith, hm1⟩] at h
  exact h

/-- Exact strong-phase energy identification in area form:
    `dkEnergy A (dkStrongDensity (dkModulus A)) = dkFreeEnergyStrong A` for `A > π²`. -/
theorem dkEnergy_dkStrongDensity_modulus {A : ℝ} (hA : Real.pi ^ 2 < A) :
    dkEnergy A (dkStrongDensity (dkModulus A)) = dkFreeEnergyStrong A := by
  have h := dkEnergy_dkSaddleDensity (lt_trans (sq_pos_of_pos Real.pi_pos) hA)
  rwa [dkSaddleDensity, dkFreeEnergy, if_neg (not_le.mpr hA), if_neg (not_le.mpr hA)] at h

/-- Unified full-domain variational free-energy theorem for ALL `A > 0`:
    `dkFreeEnergy A` is the exact unique (a.e.) variational maximum of `dkEnergy A`
    over all admissible continuum Young-tableaux row densities `DKAdmissibleDensity ρ`,
    attained by `dkSaddleDensity A` (`dkWignerDensity A` for `0 < A ≤ π²`,
    `dkStrongDensity (dkModulus A)` for `A > π²`). -/
theorem dk_variational_free_energy_eq {A : ℝ} (hA : 0 < A) :
    DKAdmissibleDensity (dkSaddleDensity A) ∧
    dkEnergy A (dkSaddleDensity A) = dkFreeEnergy A ∧
    ∀ ρ : ℝ → ℝ, DKAdmissibleDensity ρ →
      dkEnergy A ρ ≤ dkFreeEnergy A ∧
        (dkEnergy A ρ = dkFreeEnergy A ↔ ρ =ᵐ[volume] dkSaddleDensity A) := by
  have hval := dkEnergy_dkSaddleDensity hA
  refine ⟨dkSaddleDensity_admissible hA, hval, fun ρ hρ => ?_⟩
  rw [← hval]; exact dkSaddleDensity_maximizer hA hρ

/-- Full-domain variational Douglas–Kazakov third-order phase transition theorem:
    for all `A > 0`, `dkFreeEnergy A` is the exact unique variational maximum of
    `dkEnergy A` over `DKAdmissibleDensity`, globally `C²` on `(0, ∞)`, with exact
    third-derivative jump `-2 / π⁶ ≠ 0` at `A_c = π²` and large-area box limit `-1 / 24`. -/
theorem dk_variational_third_order_phase_transition :
    (∀ A > 0, DKAdmissibleDensity (dkSaddleDensity A) ∧
      dkEnergy A (dkSaddleDensity A) = dkFreeEnergy A ∧
      ∀ ρ : ℝ → ℝ, DKAdmissibleDensity ρ →
        dkEnergy A ρ ≤ dkFreeEnergy A ∧
          (dkEnergy A ρ = dkFreeEnergy A ↔ ρ =ᵐ[volume] dkSaddleDensity A)) ∧
    ContDiffOn ℝ 2 dkFreeEnergy (Ioi 0) ∧
    dkFreeEnergy (Real.pi ^ 2) = -(3 / 4 : ℝ) - Real.log Real.pi ∧
    deriv dkFreeEnergy (Real.pi ^ 2) = -(1 / (2 * Real.pi ^ 2)) ∧
    deriv (deriv dkFreeEnergy) (Real.pi ^ 2) = 1 / (2 * Real.pi ^ 4) ∧
    deriv^[3] dkFreeEnergyWeak (Real.pi ^ 2) = -(1 / Real.pi ^ 6) ∧
    deriv^[3] dkFreeEnergyStrong (Real.pi ^ 2) = -(3 / Real.pi ^ 6) ∧
    deriv^[3] dkFreeEnergyStrong (Real.pi ^ 2) - deriv^[3] dkFreeEnergyWeak (Real.pi ^ 2) =
      -(2 / Real.pi ^ 6) ∧
    ¬ DifferentiableAt ℝ (deriv (deriv dkFreeEnergy)) (Real.pi ^ 2) ∧
    Tendsto dkFreeEnergyDerivStrong atTop (nhds (-(1 / 24 : ℝ))) := by
  have hm := douglas_kazakov_elliptic_master
  exact ⟨fun _ hA => dk_variational_free_energy_eq hA,
    hm.2.2.2.2.1.1, hm.2.2.2.2.1.2.1, hm.2.2.2.2.1.2.2.1, hm.2.2.2.2.1.2.2.2.1,
    hm.2.2.2.2.1.2.2.2.2.1, hm.2.2.2.2.1.2.2.2.2.2.1, hm.2.2.2.2.1.2.2.2.2.2.2.1,
    hm.2.2.2.2.1.2.2.2.2.2.2.2, hm.2.2.2.2.2⟩

end EverythingIsALie.Bridge.YangMills2D
