/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveQED2Perturbation.PolarRadialAndAdamIntegral

/-!
# Infinite-Volume Connected Scalar Correlator: IR Integrability & `log(1 / (m_γ ε))` UV Divergence

Defines the exact infinite-volume connected scalar two-point function of the massless 2D Schwinger
model (`QED₂`) from `QED2ClusterFactorization.lean`:
`G_conn(e, θ, x) := infVolScalarTwoPt e θ x - (infVolScalarCondensate e θ)²`
`= Σ² · [(e^{2 K₀(m_γ |x|)} - 1) / 2 + cos(2θ) · (e^{-2 K₀(m_γ |x|)} - 1) / 2]`
(where `Σ = m_γ e^γ / (2π) = 2 c`, `c = infiniteVolumeChiralCondensate e = m_γ e^γ / (4π)`):

1. **Exact `K₀` Closed Forms & `θ`-Difference (`infVolScalarConnectedTwoPt_eq_besselK0`,
   `infVolScalarConnectedTwoPt_sub_zero`):**
   expresses `G_conn(e, θ, x)` in both the `2 c²` and `Σ² / 2` forms and shows that the
   `θ`-independent `Q = 0` UV singularity cancels identically in
   `G_conn(e, θ, x) - G_conn(e, 0, x) = 4 c² sin²(θ) (1 - e^{-2 K₀(m_γ |x|)})`.
2. **IR Integrability (`integrableOn_infVolScalarConnectedTwoPt_uvCutoff`):**
   proves that for every `e ≠ 0`, `θ ∈ ℝ`, and `ε > 0`, both `e^{-2 K₀(m_γ |x|)} - 1` and
   `e^{+2 K₀(m_γ |x|)} - 1` (hence `G_conn(e, θ, ·)`) are integrable on `{x ∈ ℝ² | ε ≤ |x|}`.
3. **Short-Distance `log(1 / (m_γ ε))` UV Divergence (`abs_two_c_sq_exp_two_besselK0_sub_inv_two_pi_sq`,
   `exists_bound_uvCutoff_integral_sub_log`, `tendsto_uvCutoff_integral_atTop`,
   `free_fermion_uv_counterterm_match`):**
   proves `2 c² e^{2 K₀(m_γ r)} = 1 / (2π² r²) + O(m_γ / r)` as `r → 0⁺`, deducing
   `∫_{|x| ≥ ε} G_conn(e, θ, x) d²x = (1 / π) log(1 / (m_γ ε)) + O(1) → +∞` as `ε → 0⁺`.
   Multiplying by `-(1 / 2) m_f²` gives the exact free-fermion vacuum-energy counterterm
   `-(m_f² / (2π)) log(1 / (m_γ ε))`, matching `SineGordonCritical4Pi`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveQED2Perturbation

open scoped Real BigOperators
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.InfiniteVolumeCondensate
open SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization

noncomputable section

/-! ### 1. Exact Infinite-Volume Connected Scalar Two-Point Function `G_conn` -/

/-- Infinite-volume massless scalar condensate `⟨ψ̄ ψ⟩_θ^∞ = (m_γ e^γ / (2π)) cos θ = 2 c cos θ`. -/
def infVolScalarCondensate (e θ : ℝ) : ℝ :=
  2 * infiniteVolumeChiralCondensate e * Real.cos θ

/-- Infinite-volume connected scalar two-point function
`G_conn(e, θ, x) := infVolScalarTwoPt e θ x - (infVolScalarCondensate e θ)²`. -/
def infVolScalarConnectedTwoPt (e θ : ℝ) (x : ℝ × ℝ) : ℝ :=
  infVolScalarTwoPt e θ x - infVolScalarCondensate e θ ^ 2

/-- Short-distance UV-cutoff exterior domain `{x ∈ ℝ² | ε ≤ |x|}`. -/
def uvCutoffSet (ε : ℝ) : Set (ℝ × ℝ) :=
  {x : ℝ × ℝ | ε ≤ euclidDist2D x}

/-- Radial profile of `infVolScalarConnectedTwoPt e θ` for `r > 0`:
`2 c² [cos(2θ) (e^{-2 K₀(m_γ r)} - 1) + (e^{+2 K₀(m_γ r)} - 1)]`. -/
def connectedScalarRadial (e θ r : ℝ) : ℝ :=
  2 * infiniteVolumeChiralCondensate e ^ 2 *
    (Real.cos (2 * θ) * (Real.exp (-2 * besselK0 (schwingerMass e * r)) - 1) +
      (Real.exp (2 * besselK0 (schwingerMass e * r)) - 1))

/-- **Exact Closed Form of `G_conn(e, θ, x)` in Terms of `K₀(m_γ |x|)` (for `e ≠ 0`, `x ≠ 0`):**
gives both the `2 c²` form and the `Σ² / 2` form (`Σ = 2 c = m_γ e^γ / (2π)`). -/
theorem infVolScalarConnectedTwoPt_eq_besselK0 {e : ℝ} (he : e ≠ 0) (θ : ℝ)
    {x : ℝ × ℝ} (hx : x ≠ (0, 0)) :
    infVolScalarConnectedTwoPt e θ x = connectedScalarRadial e θ (euclidDist2D x) ∧
    infVolScalarConnectedTwoPt e θ x =
      (2 * infiniteVolumeChiralCondensate e) ^ 2 *
        ((Real.exp (2 * besselK0 (schwingerMass e * euclidDist2D x)) - 1) / 2 +
          Real.cos (2 * θ) * (Real.exp (-2 * besselK0 (schwingerMass e * euclidDist2D x)) - 1) / 2) := by
  have hm : 0 < schwingerMass e := schwingerMass_pos he
  have h4 := four_pi_yukawaGreen2D_eq_two_besselK0 hm hx
  change 4 * Real.pi * yukawaGreen2D (schwingerMass e) x =
      2 * besselK0 (schwingerMass e * euclidDist2D x) at h4
  have hneg : -4 * Real.pi * yukawaGreen2D (schwingerMass e) x =
      -2 * besselK0 (schwingerMass e * euclidDist2D x) := by linarith
  have hcos : (2 * infiniteVolumeChiralCondensate e * Real.cos θ) ^ 2 =
      infiniteVolumeChiralCondensate e ^ 2 * (2 * Real.cos (2 * θ) + 2) := by
    rw [Real.cos_two_mul]; ring
  have h1 : infVolScalarConnectedTwoPt e θ x = connectedScalarRadial e θ (euclidDist2D x) := by
    unfold infVolScalarConnectedTwoPt infVolScalarTwoPt infVolScalarCondensate connectedScalarRadial
    rw [h4, hneg, hcos]; ring
  exact ⟨h1, by rw [h1]; unfold connectedScalarRadial; ring⟩

/-- **Exact Cancellation of the `Q = 0` UV Singularity in `G_conn(e, θ, x) - G_conn(e, 0, x)`:**
for every `e ≠ 0`, `θ ∈ ℝ`, and `x ≠ 0`:
`G_conn(e, θ, x) - G_conn(e, 0, x) = 4 c² sin²(θ) (1 - e^{-2 K₀(m_γ |x|)})`. -/
theorem infVolScalarConnectedTwoPt_sub_zero {e : ℝ} (he : e ≠ 0) (θ : ℝ)
    {x : ℝ × ℝ} (hx : x ≠ (0, 0)) :
    infVolScalarConnectedTwoPt e θ x - infVolScalarConnectedTwoPt e 0 x =
      4 * infiniteVolumeChiralCondensate e ^ 2 * Real.sin θ ^ 2 *
        (1 - Real.exp (-2 * besselK0 (schwingerMass e * euclidDist2D x))) := by
  rw [(infVolScalarConnectedTwoPt_eq_besselK0 he θ hx).1,
    (infVolScalarConnectedTwoPt_eq_besselK0 he 0 hx).1]
  unfold connectedScalarRadial
  rw [mul_zero, Real.cos_zero, Real.cos_two_mul, Real.cos_sq']
  ring

/-! ### 2. IR Integrability on `{x ∈ ℝ² | ε ≤ |x|}` for Every `ε > 0` -/

private lemma integrableOn_exp_neg_mul_r_Ioi {m R : ℝ} (hm : 0 < m) (hR : 0 < R) :
    IntegrableOn (fun r : ℝ => (m * r + 1) * Real.exp (-(m * r))) (Set.Ioi R) volume := by
  have h1 : IntegrableOn (fun r : ℝ => r * Real.exp (-(m * r))) (Set.Ioi R) volume := by
    have h := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := m)
      (by norm_num) zero_lt_one hm).mono_set (Set.Ioi_subset_Ioi hR.le)
    refine h.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
    have hr0 : 0 ≤ r := (lt_trans hR hr).le
    simp [Real.rpow_one]
  have h2 : IntegrableOn (fun r : ℝ => Real.exp (-(m * r))) (Set.Ioi R) volume := by
    have h := integrableOn_exp_mul_Ioi (a := -m) (by linarith) R
    refine h.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ => ?_)
    dsimp only; congr 1; ring
  exact ((h1.const_mul m).add h2).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ => by
    dsimp only [Pi.add_apply]; ring)

private lemma radial_integrableOn_exp_pm_sub_one {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) :
    IntegrableOn (fun r : ℝ => r * (Real.exp (-2 * besselK0 (m * r)) - 1)) (Set.Ioi ε) volume ∧
    IntegrableOn (fun r : ℝ => r * (Real.exp (2 * besselK0 (m * r)) - 1)) (Set.Ioi ε) volume := by
  set R : ℝ := max ε (2 * Real.pi / m)
  have hεR : ε ≤ R := le_max_left _ _
  have hR0 : 0 < R := lt_of_lt_of_le hε hεR
  have hRpi : 2 * Real.pi / m ≤ R := le_max_right _ _
  have hcont_K : ContinuousOn (fun r : ℝ => besselK0 (m * r)) (Set.Ioi (0 : ℝ)) :=
    continuousOn_besselK0.comp (continuousOn_const.mul continuousOn_id)
      fun r hr => mul_pos hm (Set.mem_Ioi.mp hr)
  have hmeas_neg : AEStronglyMeasurable (fun r : ℝ => r * (Real.exp (-2 * besselK0 (m * r)) - 1))
      (volume.restrict (Set.Ioi ε)) :=
    (ContinuousOn.mul continuousOn_id ((Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (hcont_K.mono (Set.Ioi_subset_Ioi hε.le)))).sub continuousOn_const)).aestronglyMeasurable
      measurableSet_Ioi
  have hmeas_pos : AEStronglyMeasurable (fun r : ℝ => r * (Real.exp (2 * besselK0 (m * r)) - 1))
      (volume.restrict (Set.Ioi ε)) :=
    (ContinuousOn.mul continuousOn_id ((Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (hcont_K.mono (Set.Ioi_subset_Ioi hε.le)))).sub continuousOn_const)).aestronglyMeasurable
      measurableSet_Ioi
  have htail_dom : IntegrableOn (fun r : ℝ =>
      3 * Real.sqrt (2 * Real.pi) / (2 * m) * ((m * r + 1) * Real.exp (-(m * r)))) (Set.Ioi R) volume :=
    (integrableOn_exp_neg_mul_r_Ioi hm hR0).const_mul _
  have hbound_tail : ∀ r ∈ Set.Ioi R,
      2 * besselK0 (m * r) ≤ 1 ∧
      r * (2 * besselK0 (m * r)) ≤ Real.sqrt (2 * Real.pi) / (2 * m) * ((m * r + 1) * Real.exp (-(m * r))) := by
    intro r hr
    have hrR : R < r := Set.mem_Ioi.mp hr
    have hr0 : 0 < r := lt_trans hR0 hrR
    have hmr0 : 0 < m * r := mul_pos hm hr0
    have hmr_ge : 2 * Real.pi ≤ m * r := by
      have h1 : 2 * Real.pi / m < r := lt_of_le_of_lt hRpi hrR
      exact ((div_lt_iff₀ hm).mp h1).le.trans_eq (mul_comm r m)
    have hbd := two_besselK0_le_exp_div_sqrt hmr0
    have hle1 : 2 * besselK0 (m * r) ≤ 1 := by
      have hsq : Real.sqrt (2 * Real.pi / (m * r)) ≤ 1 := by
        rw [Real.sqrt_le_one]; exact (div_le_one hmr0).mpr hmr_ge
      have hex : Real.exp (-(m * r)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc 2 * besselK0 (m * r)
          ≤ Real.sqrt (2 * Real.pi / (m * r)) * Real.exp (-(m * r)) := hbd
        _ ≤ 1 * 1 := mul_le_mul hsq hex (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1
    have hamgm : Real.sqrt (m * r) ≤ (m * r + 1) / 2 := by
      have : 0 ≤ (Real.sqrt (m * r) - 1) ^ 2 := sq_nonneg _
      have hsq : Real.sqrt (m * r) ^ 2 = m * r := Real.sq_sqrt hmr0.le
      nlinarith
    have hr_bd : r * (2 * besselK0 (m * r)) ≤
        Real.sqrt (2 * Real.pi) / (2 * m) * ((m * r + 1) * Real.exp (-(m * r))) := by
      calc r * (2 * besselK0 (m * r))
          ≤ r * (Real.sqrt (2 * Real.pi / (m * r)) * Real.exp (-(m * r))) :=
            mul_le_mul_of_nonneg_left hbd hr0.le
        _ = (Real.sqrt (2 * Real.pi) / m) * Real.sqrt (m * r) * Real.exp (-(m * r)) := by
            rw [Real.sqrt_div (by positivity)]
            have hsq : m * r / Real.sqrt (m * r) = Real.sqrt (m * r) := by
              rw [div_eq_iff (Real.sqrt_pos.mpr hmr0).ne', Real.mul_self_sqrt hmr0.le]
            have hrt : Real.sqrt (m * r) ≠ 0 := (Real.sqrt_pos.mpr hmr0).ne'
            calc r * (Real.sqrt (2 * Real.pi) / Real.sqrt (m * r) * Real.exp (-(m * r)))
                = (Real.sqrt (2 * Real.pi) / m) * (m * r / Real.sqrt (m * r)) * Real.exp (-(m * r)) := by
                  field_simp [hm.ne', hrt]
              _ = (Real.sqrt (2 * Real.pi) / m) * Real.sqrt (m * r) * Real.exp (-(m * r)) := by rw [hsq]
        _ ≤ (Real.sqrt (2 * Real.pi) / m) * ((m * r + 1) / 2) * Real.exp (-(m * r)) := by gcongr
        _ = Real.sqrt (2 * Real.pi) / (2 * m) * ((m * r + 1) * Real.exp (-(m * r))) := by ring
    exact ⟨hle1, hr_bd⟩
  have hIcc_sub : Set.Icc ε R ⊆ Set.Ioi (0 : ℝ) := fun r hr => lt_of_lt_of_le hε hr.1
  constructor
  · rw [← Set.Ioc_union_Ioi_eq_Ioi hεR]
    refine IntegrableOn.union ?_ ?_
    · exact ((ContinuousOn.mul continuousOn_id ((Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (hcont_K.mono hIcc_sub))).sub continuousOn_const)).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
    · refine htail_dom.mono' (hmeas_neg.mono_set (Set.Ioi_subset_Ioi hεR)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := lt_trans hR0 hr
      have hK0 : 0 ≤ 2 * besselK0 (m * r) := by linarith [besselK0_pos (mul_pos hm hr0)]
      have habs : |Real.exp (-2 * besselK0 (m * r)) - 1| ≤ 2 * besselK0 (m * r) := by
        have h1 : Real.exp (-2 * besselK0 (m * r)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have h2 : -2 * besselK0 (m * r) + 1 ≤ Real.exp (-2 * besselK0 (m * r)) := Real.add_one_le_exp _
        rw [abs_of_nonpos (by linarith)]; linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr0]
      calc r * |Real.exp (-2 * besselK0 (m * r)) - 1|
          ≤ r * (2 * besselK0 (m * r)) := mul_le_mul_of_nonneg_left habs hr0.le
        _ ≤ Real.sqrt (2 * Real.pi) / (2 * m) * ((m * r + 1) * Real.exp (-(m * r))) :=
            (hbound_tail r hr).2
        _ ≤ 3 * Real.sqrt (2 * Real.pi) / (2 * m) * ((m * r + 1) * Real.exp (-(m * r))) := by
            have hnn : 0 ≤ Real.sqrt (2 * Real.pi) / (2 * m) * ((m * r + 1) * Real.exp (-(m * r))) := by
              positivity
            have h3 : 3 * Real.sqrt (2 * Real.pi) / (2 * m) * ((m * r + 1) * Real.exp (-(m * r))) =
                3 * (Real.sqrt (2 * Real.pi) / (2 * m) * ((m * r + 1) * Real.exp (-(m * r)))) := by ring
            linarith
  · rw [← Set.Ioc_union_Ioi_eq_Ioi hεR]
    refine IntegrableOn.union ?_ ?_
    · exact ((ContinuousOn.mul continuousOn_id ((Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (hcont_K.mono hIcc_sub))).sub continuousOn_const)).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
    · refine htail_dom.mono' (hmeas_pos.mono_set (Set.Ioi_subset_Ioi hεR)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := lt_trans hR0 hr
      set u := 2 * besselK0 (m * r)
      have hu0 : 0 ≤ u := by linarith [besselK0_pos (mul_pos hm hr0)]
      have hu1 : u ≤ 1 := (hbound_tail r hr).1
      have habs : |Real.exp u - 1| ≤ 3 * u := by
        rw [abs_of_nonneg (by linarith [Real.one_le_exp hu0])]
        have hneg : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
        have hmul := mul_le_mul_of_nonneg_right hneg (Real.exp_pos u).le
        rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
        have he3 : Real.exp u ≤ 3 := (Real.exp_le_exp.mpr hu1).trans (by linarith [Real.exp_one_lt_d9])
        nlinarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr0]
      calc r * |Real.exp u - 1|
          ≤ r * (3 * u) := mul_le_mul_of_nonneg_left habs hr0.le
        _ = 3 * (r * u) := by ring
        _ ≤ 3 * (Real.sqrt (2 * Real.pi) / (2 * m) * ((m * r + 1) * Real.exp (-(m * r)))) :=
            mul_le_mul_of_nonneg_left (hbound_tail r hr).2 (by norm_num)
        _ = 3 * Real.sqrt (2 * Real.pi) / (2 * m) * ((m * r + 1) * Real.exp (-(m * r))) := by ring

private lemma integrableOn_radial_uvCutoff {ε : ℝ} (hε : 0 < ε) {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Set.Ioi (0 : ℝ)))
    (hint : IntegrableOn (fun r : ℝ => r * g r) (Set.Ioi ε) volume) :
    IntegrableOn (fun x : ℝ × ℝ => g (euclidDist2D x)) (uvCutoffSet ε) volume := by
  have hmeas_set : MeasurableSet (uvCutoffSet ε) :=
    measurableSet_le measurable_const (by unfold euclidDist2D; fun_prop)
  rw [← integrable_indicator_iff hmeas_set]
  have hfun : Set.indicator (uvCutoffSet ε) (fun x : ℝ × ℝ => g (euclidDist2D x)) =
      fun x => (if ε ≤ euclidDist2D x then g (euclidDist2D x) else 0) :=
    funext fun x => by by_cases h : ε ≤ euclidDist2D x <;> simp [Set.indicator, uvCutoffSet, h]
  rw [hfun]
  refine integrable_radial_of_Ioi (g := fun r => if ε ≤ r then g r else 0) ?_ ?_
  · have hcomp : ContinuousOn (fun x : ℝ × ℝ => g (euclidDist2D x)) (uvCutoffSet ε) :=
      hcont.comp (by unfold euclidDist2D; fun_prop) fun x hx => lt_of_lt_of_le hε hx
    have hsm : AEStronglyMeasurable (Set.indicator (uvCutoffSet ε) (fun x : ℝ × ℝ => g (euclidDist2D x)))
        volume := (aestronglyMeasurable_indicator_iff hmeas_set).mpr (hcomp.aestronglyMeasurable hmeas_set)
    rwa [hfun] at hsm
  · have hinter : Set.Ici ε ∩ Set.Ioi (0 : ℝ) = Set.Ici ε :=
      Set.inter_eq_left.mpr fun r hr => lt_of_lt_of_le hε hr
    have hcongr : IntegrableOn (fun r : ℝ => Set.indicator (Set.Ici ε) (fun r => r * g r) r)
        (Set.Ioi (0 : ℝ)) volume := by
      rw [integrableOn_indicator_iff measurableSet_Ici, hinter, integrableOn_Ici_iff_integrableOn_Ioi]
      exact hint
    refine hcongr.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ => ?_)
    by_cases h : ε ≤ r <;> simp [h]

/-- **IR Integrability of the Connected Scalar Correlator on `{x ∈ ℝ² | ε ≤ |x|}`:**
for EVERY `e ≠ 0`, `θ ∈ ℝ`, and `ε > 0`, both `e^{-2 K₀(m_γ |x|)} - 1`, `e^{+2 K₀(m_γ |x|)} - 1`,
and `infVolScalarConnectedTwoPt e θ` are integrable on `uvCutoffSet ε`. -/
theorem integrableOn_infVolScalarConnectedTwoPt_uvCutoff {e : ℝ} (he : e ≠ 0) (θ : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun x : ℝ × ℝ => Real.exp (-2 * besselK0 (schwingerMass e * euclidDist2D x)) - 1)
      (uvCutoffSet ε) volume ∧
    IntegrableOn (fun x : ℝ × ℝ => Real.exp (2 * besselK0 (schwingerMass e * euclidDist2D x)) - 1)
      (uvCutoffSet ε) volume ∧
    IntegrableOn (infVolScalarConnectedTwoPt e θ) (uvCutoffSet ε) volume := by
  have hm : 0 < schwingerMass e := schwingerMass_pos he
  have hrad := radial_integrableOn_exp_pm_sub_one hm hε
  have hcont_K : ContinuousOn (fun r : ℝ => besselK0 (schwingerMass e * r)) (Set.Ioi (0 : ℝ)) :=
    continuousOn_besselK0.comp (continuousOn_const.mul continuousOn_id)
      fun r hr => mul_pos hm (Set.mem_Ioi.mp hr)
  have h1 := integrableOn_radial_uvCutoff hε
    ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hcont_K)).sub continuousOn_const)
    hrad.1
  have h2 := integrableOn_radial_uvCutoff hε
    ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hcont_K)).sub continuousOn_const)
    hrad.2
  have hmeas_uv : MeasurableSet (uvCutoffSet ε) :=
    measurableSet_le measurable_const (by unfold euclidDist2D; fun_prop)
  have hcomb : IntegrableOn (fun x : ℝ × ℝ => connectedScalarRadial e θ (euclidDist2D x))
      (uvCutoffSet ε) volume := by
    have h := ((h1.const_mul (Real.cos (2 * θ))).add h2).const_mul (2 * infiniteVolumeChiralCondensate e ^ 2)
    refine h.congr (ae_restrict_of_forall_mem hmeas_uv fun x _ => ?_)
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.comp_apply, connectedScalarRadial]
  have h3 : IntegrableOn (infVolScalarConnectedTwoPt e θ) (uvCutoffSet ε) volume := by
    refine hcomb.congr (ae_restrict_of_forall_mem hmeas_uv fun x hx => ?_)
    have hx0 : x ≠ (0, 0) := by
      rintro rfl; have h0 : euclidDist2D (0, 0) = 0 := by unfold euclidDist2D; simp
      have hle : ε ≤ euclidDist2D (0, 0) := hx
      linarith
    exact (infVolScalarConnectedTwoPt_eq_besselK0 he θ hx0).1.symm
  exact ⟨h1, h2, h3⟩

/-! ### 3. Short-Distance `log(1 / (m_γ ε))` UV Divergence & Free-Fermion Counterterm Match -/

/-- **Exact Short-Distance Singularity of the `Q = 0` Term:**
for every `e ≠ 0` and `0 < r ≤ 1 / m_γ`,
`2 c² e^{2 K₀(m_γ r)} = 1 / (2π² r²) + O(m_γ / r)` with explicit constant `e² m_γ / (π² r)`. -/
theorem abs_two_c_sq_exp_two_besselK0_sub_inv_two_pi_sq {e r : ℝ} (he : e ≠ 0)
    (hr0 : 0 < r) (hr1 : r ≤ 1 / schwingerMass e) :
    |2 * infiniteVolumeChiralCondensate e ^ 2 * Real.exp (2 * besselK0 (schwingerMass e * r)) -
        1 / (2 * Real.pi ^ 2 * r ^ 2)| ≤
      Real.exp 2 * schwingerMass e / (Real.pi ^ 2 * r) := by
  have hm : 0 < schwingerMass e := schwingerMass_pos he
  have hmr0 : 0 < schwingerMass e * r := mul_pos hm hr0
  have hmr1 : schwingerMass e * r ≤ 1 := by
    have := (le_div_iff₀' hm).mp hr1; linarith
  have hbd := abs_exp_two_besselK0_sub_inv_sq hmr0 hmr1
  have h2c : 2 * infiniteVolumeChiralCondensate e ^ 2 =
      schwingerMass e ^ 2 * Real.exp (2 * Real.eulerMascheroniConstant) / (8 * Real.pi ^ 2) := by
    unfold infiniteVolumeChiralCondensate
    have hexp2 : Real.exp Real.eulerMascheroniConstant ^ 2 = Real.exp (2 * Real.eulerMascheroniConstant) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [div_pow, mul_pow, hexp2]; ring
  have hmatch : 2 * infiniteVolumeChiralCondensate e ^ 2 *
      (4 / ((schwingerMass e * r) ^ 2 * Real.exp (2 * Real.eulerMascheroniConstant))) =
      1 / (2 * Real.pi ^ 2 * r ^ 2) := by
    rw [h2c]; field_simp [hm.ne', hr0.ne', Real.pi_ne_zero, (Real.exp_pos _).ne']; ring
  rw [← hmatch, ← mul_sub, abs_mul, abs_of_pos (by
    have := infiniteVolumeChiralCondensate_pos he; positivity)]
  calc 2 * infiniteVolumeChiralCondensate e ^ 2 *
        |Real.exp (2 * besselK0 (schwingerMass e * r)) -
          4 / ((schwingerMass e * r) ^ 2 * Real.exp (2 * Real.eulerMascheroniConstant))|
      ≤ 2 * infiniteVolumeChiralCondensate e ^ 2 *
        (8 * Real.exp 2 / (schwingerMass e * r * Real.exp (2 * Real.eulerMascheroniConstant))) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = Real.exp 2 * schwingerMass e / (Real.pi ^ 2 * r) := by
          rw [h2c]; field_simp [hm.ne', hr0.ne', Real.pi_ne_zero, (Real.exp_pos _).ne']

/-- **Exact Logarithmic UV Divergence of the Unsubtracted Connected Correlator Integral:**
for every `e ≠ 0` and `θ ∈ ℝ`, there exists `C ≥ 0` such that for all `0 < ε ≤ 1 / m_γ`,
`|(∫_{|x| ≥ ε} G_conn(e, θ, x) d²x) - (1 / π) log(1 / (m_γ ε))| ≤ C`.
Multiplying by `-(1 / 2) m_f²` reproduces the exact free-fermion vacuum-energy UV counterterm
`-(m_f² / (2π)) log(1 / (m_γ ε))`. -/
theorem exists_bound_uvCutoff_integral_sub_log {e : ℝ} (he : e ≠ 0) (θ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / schwingerMass e →
      |(∫ x in uvCutoffSet ε, infVolScalarConnectedTwoPt e θ x) -
          (1 / Real.pi) * Real.log (1 / (schwingerMass e * ε))| ≤ C := by
  have hm : 0 < schwingerMass e := schwingerMass_pos he
  set R : ℝ := 1 / schwingerMass e
  have hR : 0 < R := one_div_pos.mpr hm
  set c : ℝ := infiniteVolumeChiralCondensate e
  set T : ℝ := 2 * Real.pi * ∫ r in Set.Ioi R, r * connectedScalarRadial e θ r
  set M : ℝ := 4 * c ^ 2 * R + Real.exp 2 * schwingerMass e / Real.pi ^ 2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨|T| + 2 * Real.pi * M * R, by positivity, fun ε hε hεR => ?_⟩
  have hmeas_uv : MeasurableSet (uvCutoffSet ε) :=
    measurableSet_le measurable_const (by unfold euclidDist2D; fun_prop)
  have hcongr_uv : (∫ x in uvCutoffSet ε, infVolScalarConnectedTwoPt e θ x) =
      ∫ x in uvCutoffSet ε, connectedScalarRadial e θ (euclidDist2D x) := by
    refine setIntegral_congr_fun hmeas_uv fun x hx => ?_
    have hx0 : x ≠ (0, 0) := by
      rintro rfl; have h0 : euclidDist2D (0, 0) = 0 := by unfold euclidDist2D; simp
      have hle : ε ≤ euclidDist2D (0, 0) := hx
      linarith
    exact (infVolScalarConnectedTwoPt_eq_besselK0 he θ hx0).1
  have hpol : (∫ x in uvCutoffSet ε, infVolScalarConnectedTwoPt e θ x) =
      2 * Real.pi * ∫ r in Set.Ioi ε, r * connectedScalarRadial e θ r := by
    rw [hcongr_uv]; exact setIntegral_radial_ge_eq_two_pi_mul hε (connectedScalarRadial e θ)
  have hrad_int : IntegrableOn (fun r : ℝ => r * connectedScalarRadial e θ r) (Set.Ioi ε) volume := by
    have hpm := radial_integrableOn_exp_pm_sub_one hm hε
    have h := ((hpm.1.const_mul (Real.cos (2 * θ))).add hpm.2).const_mul (2 * c ^ 2)
    refine h.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ => ?_)
    dsimp only [Pi.add_apply, connectedScalarRadial, c]; ring
  have hsplit : (∫ r in Set.Ioi ε, r * connectedScalarRadial e θ r) =
      (∫ r in Set.Ioc ε R, r * connectedScalarRadial e θ r) +
      (∫ r in Set.Ioi R, r * connectedScalarRadial e θ r) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hεR,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hrad_int.mono_set Set.Ioc_subset_Ioi_self)
        (hrad_int.mono_set (Set.Ioi_subset_Ioi hεR))]
  have h0_not : (0 : ℝ) ∉ Set.uIcc ε R := by
    rw [Set.uIcc_of_le hεR]; intro h; linarith [h.1]
  have hsing_int : IntegrableOn (fun r : ℝ => 1 / (2 * Real.pi ^ 2 * r)) (Set.Ioc ε R) volume :=
    ((continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun r hr =>
      (mul_pos (by positivity : 0 < 2 * Real.pi ^ 2) (lt_of_lt_of_le hε hr.1)).ne').integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hsing_val : 2 * Real.pi * (∫ r in Set.Ioc ε R, 1 / (2 * Real.pi ^ 2 * r)) =
      (1 / Real.pi) * Real.log (1 / (schwingerMass e * ε)) := by
    have hpull : (∫ r in Set.Ioc ε R, 1 / (2 * Real.pi ^ 2 * r)) =
        (1 / (2 * Real.pi ^ 2)) * ∫ r in ε..R, r⁻¹ := by
      rw [← intervalIntegral.integral_of_le hεR, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      ring
    rw [hpull, integral_inv h0_not]
    have hdiv : R / ε = 1 / (schwingerMass e * ε) := by dsimp [R]; field_simp [hm.ne', hε.ne']
    rw [hdiv]; field_simp [Real.pi_ne_zero]
  have herr_bd : |∫ r in Set.Ioc ε R, (r * connectedScalarRadial e θ r - 1 / (2 * Real.pi ^ 2 * r))| ≤
      M * R := by
    have hnorm := MeasureTheory.norm_integral_le_integral_norm
      (f := fun r : ℝ => r * connectedScalarRadial e θ r - 1 / (2 * Real.pi ^ 2 * r))
      (μ := volume.restrict (Set.Ioc ε R))
    have hpt : ∀ r ∈ Set.Ioc ε R,
        ‖r * connectedScalarRadial e θ r - 1 / (2 * Real.pi ^ 2 * r)‖ ≤ M := fun r hr => by
      have hr0 : 0 < r := lt_trans hε hr.1
      have hdecomp : r * connectedScalarRadial e θ r - 1 / (2 * Real.pi ^ 2 * r) =
          r * (2 * c ^ 2 * Real.cos (2 * θ) * (Real.exp (-2 * besselK0 (schwingerMass e * r)) - 1)) -
          r * (2 * c ^ 2) +
          r * (2 * c ^ 2 * Real.exp (2 * besselK0 (schwingerMass e * r)) - 1 / (2 * Real.pi ^ 2 * r ^ 2)) := by
        unfold connectedScalarRadial; dsimp only [c]; field_simp [hr0.ne']; ring
      rw [Real.norm_eq_abs, hdecomp]
      have h1 : |r * (2 * c ^ 2 * Real.cos (2 * θ) * (Real.exp (-2 * besselK0 (schwingerMass e * r)) - 1))| ≤
          2 * c ^ 2 * R := by
        have hK : 0 < 2 * besselK0 (schwingerMass e * r) := by linarith [besselK0_pos (mul_pos hm hr0)]
        have hex : |Real.exp (-2 * besselK0 (schwingerMass e * r)) - 1| ≤ 1 := by
          rw [abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr (show -2 * besselK0 (schwingerMass e * r) ≤ 0 by linarith)])]
          linarith [Real.exp_pos (-2 * besselK0 (schwingerMass e * r))]
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hr0, abs_of_nonneg (by positivity : 0 ≤ 2 * c ^ 2)]
        calc r * (2 * c ^ 2 * |Real.cos (2 * θ)| * |Real.exp (-2 * besselK0 (schwingerMass e * r)) - 1|)
            ≤ R * (2 * c ^ 2 * 1 * 1) := by gcongr; exact hr.2; exact Real.abs_cos_le_one _
          _ = 2 * c ^ 2 * R := by ring
      have h2 : |r * (2 * c ^ 2)| ≤ 2 * c ^ 2 * R := by
        rw [abs_of_nonneg (by positivity)]; nlinarith [hr.2]
      have h3 : |r * (2 * c ^ 2 * Real.exp (2 * besselK0 (schwingerMass e * r)) - 1 / (2 * Real.pi ^ 2 * r ^ 2))| ≤
          Real.exp 2 * schwingerMass e / Real.pi ^ 2 := by
        rw [abs_mul, abs_of_pos hr0]
        calc r * |2 * c ^ 2 * Real.exp (2 * besselK0 (schwingerMass e * r)) - 1 / (2 * Real.pi ^ 2 * r ^ 2)|
            ≤ r * (Real.exp 2 * schwingerMass e / (Real.pi ^ 2 * r)) :=
              mul_le_mul_of_nonneg_left (abs_two_c_sq_exp_two_besselK0_sub_inv_two_pi_sq he hr0 hr.2) hr0.le
          _ = Real.exp 2 * schwingerMass e / Real.pi ^ 2 := by field_simp [hr0.ne', Real.pi_ne_zero]
      have htri := abs_add_le
        (r * (2 * c ^ 2 * Real.cos (2 * θ) * (Real.exp (-2 * besselK0 (schwingerMass e * r)) - 1)) - r * (2 * c ^ 2))
        (r * (2 * c ^ 2 * Real.exp (2 * besselK0 (schwingerMass e * r)) - 1 / (2 * Real.pi ^ 2 * r ^ 2)))
      have htri2 := abs_sub
        (r * (2 * c ^ 2 * Real.cos (2 * θ) * (Real.exp (-2 * besselK0 (schwingerMass e * r)) - 1)))
        (r * (2 * c ^ 2))
      dsimp only [M]; linarith
    have hmono := setIntegral_mono_on
      ((hrad_int.mono_set Set.Ioc_subset_Ioi_self).sub hsing_int).norm
      (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hpt
    have hconst : (∫ _ in Set.Ioc ε R, M) = (R - ε) * M := by
      simp [Measure.real_def, Real.volume_Ioc, hεR]
    rw [Real.norm_eq_abs] at hnorm
    calc |∫ r in Set.Ioc ε R, (r * connectedScalarRadial e θ r - 1 / (2 * Real.pi ^ 2 * r))|
        ≤ (R - ε) * M := hnorm.trans (hmono.trans_eq hconst)
      _ ≤ M * R := by nlinarith
  have hdiff : (∫ x in uvCutoffSet ε, infVolScalarConnectedTwoPt e θ x) -
      (1 / Real.pi) * Real.log (1 / (schwingerMass e * ε)) =
      T + 2 * Real.pi * ∫ r in Set.Ioc ε R, (r * connectedScalarRadial e θ r - 1 / (2 * Real.pi ^ 2 * r)) := by
    rw [hpol, hsplit, mul_add, ← hsing_val,
      integral_sub (hrad_int.mono_set Set.Ioc_subset_Ioi_self) hsing_int]
    dsimp [T]; ring
  rw [hdiff]
  calc |T + 2 * Real.pi * ∫ r in Set.Ioc ε R, (r * connectedScalarRadial e θ r - 1 / (2 * Real.pi ^ 2 * r))|
      ≤ |T| + |2 * Real.pi * ∫ r in Set.Ioc ε R, (r * connectedScalarRadial e θ r - 1 / (2 * Real.pi ^ 2 * r))| :=
        abs_add_le _ _
    _ = |T| + 2 * Real.pi * |∫ r in Set.Ioc ε R, (r * connectedScalarRadial e θ r - 1 / (2 * Real.pi ^ 2 * r))| := by
        congr 1; rw [abs_mul, abs_of_pos (by positivity)]
    _ ≤ |T| + 2 * Real.pi * (M * R) := by gcongr
    _ = |T| + 2 * Real.pi * M * R := by ring

/-- **Logarithmic Divergence to `+∞` of the Unsubtracted Correlator Integral as `ε → 0⁺`.** -/
theorem tendsto_uvCutoff_integral_atTop {e : ℝ} (he : e ≠ 0) (θ : ℝ) :
    Tendsto (fun ε : ℝ => ∫ x in uvCutoffSet ε, infVolScalarConnectedTwoPt e θ x)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hm : 0 < schwingerMass e := schwingerMass_pos he
  obtain ⟨C, _, hC⟩ := exists_bound_uvCutoff_integral_sub_log he θ
  have hlog : Tendsto (fun ε : ℝ => (1 / Real.pi) * Real.log (1 / (schwingerMass e * ε)) - C)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have hmul : Tendsto (fun ε : ℝ => schwingerMass e * ε) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h := (continuous_const_mul (schwingerMass e)).continuousAt (x := (0 : ℝ))
        simpa using h.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact mul_pos hm hε
    have hinv : Tendsto (fun ε : ℝ => 1 / (schwingerMass e * ε)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      have h := tendsto_inv_nhdsGT_zero.comp hmul
      exact h.congr fun ε => by simp [one_div]
    have h1 := (Real.tendsto_log_atTop.comp hinv).const_mul_atTop (one_div_pos.mpr Real.pi_pos)
    exact Tendsto.atTop_add h1 tendsto_const_nhds
  refine tendsto_atTop_mono' _ ?_ hlog
  have hmem : Set.Ioo (0 : ℝ) (1 / schwingerMass e) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT (one_div_pos.mpr hm)
  filter_upwards [hmem] with ε hε
  linarith [(abs_le.mp (hC ε hε.1 hε.2.le)).1]

/-- Exact match between `-(1 / 2) m_f²` times the UV divergence `(1 / π) log(1 / (m_γ ε))` and the
free-fermion vacuum-energy counterterm `-(m_f² / (2π)) log(1 / (m_γ ε))` (cf. `SineGordonCritical4Pi`). -/
theorem free_fermion_uv_counterterm_match (m_f m_γ ε : ℝ) :
    -(1 / 2 : ℝ) * m_f ^ 2 * ((1 / Real.pi) * Real.log (1 / (m_γ * ε))) =
      -(m_f ^ 2 / (2 * Real.pi)) * Real.log (1 / (m_γ * ε)) := by
  ring

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveQED2Perturbation
