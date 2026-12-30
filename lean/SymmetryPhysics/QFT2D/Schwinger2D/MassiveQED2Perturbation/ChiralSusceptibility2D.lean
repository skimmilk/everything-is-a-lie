/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveQED2Perturbation.ConnectedCorrelatorUV

/-!
# UV-Finite `θ`-Dependent Chiral Susceptibility Difference & Adam (1997) Universal Constant

Proves that subtracting `θ = 0` from the infinite-volume connected scalar two-point function
`G_conn(e, θ, x)` cancels the `θ`-independent `Q = 0` logarithmic UV divergence identically,
yielding a globally `ℝ²`-integrable, strictly `e`-independent chiral susceptibility difference:

1. **Short-Distance Boundedness & Positivity (`infVolScalarConnectedTwoPt_sub_zero_bounds`):**
   `G_conn(e, θ, x) - G_conn(e, 0, x) = 4 c² sin²(θ) (1 - e^{-2 K₀(m_γ |x|)})` is nonneg
   everywhere (strictly positive for `sin θ ≠ 0`, `x ≠ 0`), bounded by `4 c² sin² θ`, and tends
   to `4 c² sin² θ` as `x → 0` (`x ≠ 0`).
2. **Global `ℝ²` Integrability (`integrable_infVolScalarConnectedTwoPt_sub_zero`):**
   `x ↦ G_conn(e, θ, x) - G_conn(e, 0, x)` is globally integrable on all of `ℝ²` with zero UV cutoff.
3. **Exact `sin² θ` Factorization & `e`-Independence (`chiralSusceptibilityDiff_eq`,
   `chiralSusceptibilityDiff_summary`):**
   `chiralSusceptibilityDiff e θ = (e^{2γ} / (4π²)) · I_{K₀} · sin² θ = adamUniversalConstant · sin² θ`,
   where `I_{K₀} = ∫_{ℝ²} (1 - e^{-2 K₀(|y|)}) d²y ≈ 8.9139` (`2 < I_{K₀} < 12`, radial integral
   `I_{K₀} / (2π) ≈ 1.4187` with `3 / 10 < ... < 2`) and `adamUniversalConstant ≈ 0.7163`
   (`1 / 10 < adamUniversalConstant < 3 / 2`) is strictly independent of `e` (Adam 1997,
   `hep-ph/9507331`).

**Terminology & Scope Note:** `chiralSusceptibilityDiff e θ` is the `θ`-dependent difference of
the **chiral susceptibility** (linear response of the scalar chiral condensate `⟨ψ̄ ψ⟩` to the
fermion mass `m_f`, equivalently the `O(m_f²)` perturbative vacuum-energy coefficient
`-(1 / 2) m_f² · chiralSusceptibilityDiff e θ`), NOT the topological susceptibility `∂²ℰ / ∂θ²`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveQED2Perturbation

open scoped Real BigOperators
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.InfiniteVolumeCondensate
open SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization

noncomputable section

/-- Universal `e`-independent Adam prefactor `(e^{2γ} / (4π²)) · I_{K₀}` (true value `≈ 0.7163`). -/
def adamUniversalConstant : ℝ :=
  (Real.exp (2 * Real.eulerMascheroniConstant) / (4 * Real.pi ^ 2)) * adamUniversalIntegral

/-- UV-finite `θ`-dependent chiral susceptibility difference (response of `⟨ψ̄ ψ⟩` to `m_f` at
angle `θ` minus angle `0`, NOT the topological susceptibility `∂²ℰ / ∂θ²`):
`χ_chiral(e, θ) - χ_chiral(e, 0) := ∫_{ℝ²} (G_conn(e, θ, x) - G_conn(e, 0, x)) d²x`. -/
def chiralSusceptibilityDiff (e θ : ℝ) : ℝ :=
  ∫ x : ℝ × ℝ, (infVolScalarConnectedTwoPt e θ x - infVolScalarConnectedTwoPt e 0 x)

/-- Renormalized `O(m_f²)` `θ`-dependent vacuum-energy curvature difference (strictly independent
of `e`): `Δℰ₂(m_f, θ) = -(1 / 2) m_f² · ((e^{2γ} / (4π²)) I_{K₀}) · sin² θ`. -/
def renormalizedEnergyCurvatureDiff (m_f θ : ℝ) : ℝ :=
  -(1 / 2) * m_f ^ 2 * adamUniversalConstant * Real.sin θ ^ 2

/-- **Pointwise Positivity & Short-Distance Boundedness of `G_conn(e, θ, x) - G_conn(e, 0, x)`:**
for every `e ≠ 0`, `θ ∈ ℝ`, and `x ≠ 0`,
`0 ≤ G_conn(e, θ, x) - G_conn(e, 0, x) ≤ 4 c² sin² θ` (strictly positive when `sin θ ≠ 0`),
and as `x → 0` (`x ≠ 0`), `G_conn(e, θ, x) - G_conn(e, 0, x) → 4 c² sin² θ`. -/
theorem infVolScalarConnectedTwoPt_sub_zero_bounds {e : ℝ} (he : e ≠ 0) (θ : ℝ) :
    (∀ x : ℝ × ℝ, x ≠ (0, 0) →
      0 ≤ infVolScalarConnectedTwoPt e θ x - infVolScalarConnectedTwoPt e 0 x ∧
      infVolScalarConnectedTwoPt e θ x - infVolScalarConnectedTwoPt e 0 x ≤
        4 * infiniteVolumeChiralCondensate e ^ 2 * Real.sin θ ^ 2) ∧
    (Real.sin θ ≠ 0 → ∀ x : ℝ × ℝ, x ≠ (0, 0) →
      0 < infVolScalarConnectedTwoPt e θ x - infVolScalarConnectedTwoPt e 0 x) ∧
    Tendsto (fun x : ℝ × ℝ => infVolScalarConnectedTwoPt e θ x - infVolScalarConnectedTwoPt e 0 x)
      (nhdsWithin (0, 0) {(0, 0)}ᶜ)
      (nhds (4 * infiniteVolumeChiralCondensate e ^ 2 * Real.sin θ ^ 2)) := by
  have hm : 0 < schwingerMass e := schwingerMass_pos he
  have hc : 0 < infiniteVolumeChiralCondensate e := infiniteVolumeChiralCondensate_pos he
  refine ⟨fun x hx => ?_, fun hsin x hx => ?_, ?_⟩
  · rw [infVolScalarConnectedTwoPt_sub_zero he θ hx]
    have hK := besselK0_pos (mul_pos hm (euclidDist2D_pos hx))
    have h1 : 0 ≤ 1 - Real.exp (-2 * besselK0 (schwingerMass e * euclidDist2D x)) := by
      linarith [Real.exp_le_one_iff.mpr (show -2 * besselK0 (schwingerMass e * euclidDist2D x) ≤ 0 by linarith)]
    have h2 : 1 - Real.exp (-2 * besselK0 (schwingerMass e * euclidDist2D x)) ≤ 1 := by
      linarith [Real.exp_pos (-2 * besselK0 (schwingerMass e * euclidDist2D x))]
    exact ⟨mul_nonneg (by positivity) h1,
      by nlinarith [show 0 ≤ 4 * infiniteVolumeChiralCondensate e ^ 2 * Real.sin θ ^ 2 by positivity]⟩
  · rw [infVolScalarConnectedTwoPt_sub_zero he θ hx]
    have hK := besselK0_pos (mul_pos hm (euclidDist2D_pos hx))
    have hlt : Real.exp (-2 * besselK0 (schwingerMass e * euclidDist2D x)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    exact mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hc)) (sq_pos_of_ne_zero hsin)) (by linarith)
  · have hdist_zero : Tendsto euclidDist2D (nhdsWithin (0, 0) {(0, 0)}ᶜ) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : Continuous euclidDist2D := by unfold euclidDist2D; fun_prop
        have h0 : euclidDist2D (0, 0) = 0 := by unfold euclidDist2D; simp
        simpa [h0] using (hcont.continuousAt (x := ((0 : ℝ), (0 : ℝ)))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact euclidDist2D_pos hx
    have hK_top : Tendsto (fun r : ℝ => besselK0 (schwingerMass e * r)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      have hmr : Tendsto (fun r : ℝ => schwingerMass e * r) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · simpa using ((continuous_const_mul (schwingerMass e)).continuousAt (x := (0 : ℝ))).tendsto.mono_left
            nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with r hr; exact mul_pos hm (Set.mem_Ioi.mp hr)
      have hK_u : Tendsto besselK0 (nhdsWithin 0 (Set.Ioi 0)) atTop := by
        have hlog : Tendsto (fun u : ℝ => -Real.log (u / 2) - Real.eulerMascheroniConstant - 2)
            (nhdsWithin 0 (Set.Ioi 0)) atTop := by
          have hhalf : Tendsto (fun u : ℝ => u / 2) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
            · simpa using ((continuous_id.div_const 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with u hu; exact half_pos (Set.mem_Ioi.mp hu)
          have h1 : Tendsto (fun u : ℝ => -Real.log (u / 2)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
            tendsto_neg_atBot_atTop.comp ((Real.tendsto_log_nhdsNE_zero.mono_left
              (nhdsWithin_mono 0 fun _ hu => ne_of_gt hu)).comp hhalf)
          exact (h1.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
        refine tendsto_atTop_mono' _ ?_ hlog
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 2)] with u hu
        have hbd := abs_besselK0_sub_neg_log_sub_eulerMascheroni hu.1 hu.2.le
        have h1 := (abs_le.mp hbd).1
        have hu2 : u ^ 2 / 4 ≤ 1 := by nlinarith [hu.1, hu.2]
        linarith [hu.2]
      exact hK_u.comp hmr
    have hexp_zero : Tendsto (fun x : ℝ × ℝ => Real.exp (-2 * besselK0 (schwingerMass e * euclidDist2D x)))
        (nhdsWithin (0, 0) {(0, 0)}ᶜ) (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) (hK_top.comp hdist_zero))
    have hlim : Tendsto (fun x : ℝ × ℝ =>
        4 * infiniteVolumeChiralCondensate e ^ 2 * Real.sin θ ^ 2 *
          (1 - Real.exp (-2 * besselK0 (schwingerMass e * euclidDist2D x))))
        (nhdsWithin (0, 0) {(0, 0)}ᶜ)
        (nhds (4 * infiniteVolumeChiralCondensate e ^ 2 * Real.sin θ ^ 2)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_zero).const_mul
        (4 * infiniteVolumeChiralCondensate e ^ 2 * Real.sin θ ^ 2)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (infVolScalarConnectedTwoPt_sub_zero he θ hx).symm

/-- **Global `ℝ²` Integrability of `G_conn(e, θ, x) - G_conn(e, 0, x)` with ZERO UV Cutoff:**
for every `e ≠ 0` and `θ ∈ ℝ`, `x ↦ G_conn(e, θ, x) - G_conn(e, 0, x)` is integrable on all of `ℝ²`. -/
theorem integrable_infVolScalarConnectedTwoPt_sub_zero {e : ℝ} (he : e ≠ 0) (θ : ℝ) :
    Integrable (fun x : ℝ × ℝ =>
      infVolScalarConnectedTwoPt e θ x - infVolScalarConnectedTwoPt e 0 x) volume := by
  have hm : 0 < schwingerMass e := schwingerMass_pos he
  have hrad_scaled : IntegrableOn (fun r : ℝ => r * (1 - Real.exp (-2 * besselK0 (schwingerMass e * r))))
      (Set.Ioi (0 : ℝ)) volume := by
    have hbase : Integrable (Set.indicator (Set.Ioi (0 : ℝ))
        (fun u : ℝ => u * (1 - Real.exp (-2 * besselK0 u)))) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr integrableOn_radial_one_sub_exp_neg_two_besselK0
    have hcomp := (hbase.comp_mul_left' hm.ne').const_mul (schwingerMass e)⁻¹
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine hcomp.congr (Eventually.of_forall fun r => ?_)
    dsimp only
    by_cases hr : r ∈ Set.Ioi (0 : ℝ)
    · have hmr : schwingerMass e * r ∈ Set.Ioi (0 : ℝ) := mul_pos hm hr
      rw [Set.indicator_of_mem hr, Set.indicator_of_mem hmr]
      field_simp [hm.ne']
    · have hmr : schwingerMass e * r ∉ Set.Ioi (0 : ℝ) := fun h => hr ((mul_pos_iff_of_pos_left hm).mp h)
      rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem hmr, mul_zero]
  have h2d : Integrable (fun x : ℝ × ℝ =>
      4 * infiniteVolumeChiralCondensate e ^ 2 * Real.sin θ ^ 2 *
        (1 - Real.exp (-2 * besselK0 (schwingerMass e * euclidDist2D x)))) volume := by
    refine (integrable_radial_of_Ioi ?_ hrad_scaled).const_mul _
    have hcont : ContinuousOn (fun x : ℝ × ℝ => 1 - Real.exp (-2 * besselK0 (schwingerMass e * euclidDist2D x)))
        ({(0, 0)}ᶜ) :=
      continuousOn_const.sub (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (continuousOn_besselK0.comp
          (continuousOn_const.mul (by unfold euclidDist2D; fun_prop))
          fun x hx => mul_pos hm (euclidDist2D_pos hx))))
    have hae : ({(0, 0)}ᶜ : Set (ℝ × ℝ)) =ᵐ[volume] Set.univ := by
      rw [MeasureTheory.ae_eq_univ, compl_compl]; simp
    have hm_res : AEStronglyMeasurable
        (fun x : ℝ × ℝ => 1 - Real.exp (-2 * besselK0 (schwingerMass e * euclidDist2D x)))
        (volume.restrict {(0, 0)}ᶜ) :=
      hcont.aestronglyMeasurable isOpen_compl_singleton.measurableSet
    rwa [Measure.restrict_congr_set hae, Measure.restrict_univ] at hm_res
  refine h2d.congr ?_
  have hne : ∀ᵐ x : ℝ × ℝ ∂volume, x ≠ (0, 0) := by rw [ae_iff]; simp
  filter_upwards [hne] with x hx
  exact (infVolScalarConnectedTwoPt_sub_zero he θ hx).symm

/-- **Exact `sin² θ` Factorization & Adam (1997) Universal `e`-Independence of the Chiral
Susceptibility Difference:**
for every `e ≠ 0` and `θ ∈ ℝ`,
`chiralSusceptibilityDiff e θ = (e^{2γ} / (4π²)) · I_{K₀} · sin² θ = adamUniversalConstant · sin² θ`,
strictly independent of the electric charge `e`. -/
theorem chiralSusceptibilityDiff_eq {e : ℝ} (he : e ≠ 0) (θ : ℝ) :
    chiralSusceptibilityDiff e θ = adamUniversalConstant * Real.sin θ ^ 2 := by
  have hm : 0 < schwingerMass e := schwingerMass_pos he
  have hne : ∀ᵐ x : ℝ × ℝ ∂volume, x ≠ (0, 0) := by rw [ae_iff]; simp
  have hcongr : chiralSusceptibilityDiff e θ =
      ∫ x : ℝ × ℝ, 4 * infiniteVolumeChiralCondensate e ^ 2 * Real.sin θ ^ 2 *
        (1 - Real.exp (-2 * besselK0 (schwingerMass e * euclidDist2D x))) :=
    integral_congr_ae (by filter_upwards [hne] with x hx; exact infVolScalarConnectedTwoPt_sub_zero he θ hx)
  rw [hcongr, integral_const_mul,
    integral_radial_eq_two_pi_mul (fun r => 1 - Real.exp (-2 * besselK0 (schwingerMass e * r)))]
  have hscale : (∫ r in Set.Ioi (0 : ℝ), r * (1 - Real.exp (-2 * besselK0 (schwingerMass e * r)))) =
      adamRadialIntegral / schwingerMass e ^ 2 := by
    let φ : ℝ → ℝ := fun r => schwingerMass e * r
    have hφ_img : φ '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext u; simp only [Set.mem_image, Set.mem_Ioi, φ]
      exact ⟨fun ⟨r, hr, h⟩ => h ▸ mul_pos hm hr,
        fun hu => ⟨u / schwingerMass e, div_pos hu hm, mul_div_cancel₀ _ hm.ne'⟩⟩
    have hφ_inj : Set.InjOn φ (Set.Ioi 0) := fun r₁ _ r₂ _ h => mul_left_cancel₀ hm.ne' h
    have hφ_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (schwingerMass e) (Set.Ioi 0) r := fun r _ => by
      simpa using ((hasDerivAt_id r).const_mul (schwingerMass e)).hasDerivWithinAt
    have hchg : adamRadialIntegral =
        ∫ r in Set.Ioi (0 : ℝ), |schwingerMass e| •
          (φ r * (1 - Real.exp (-2 * besselK0 (φ r)))) := by
      have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj
        (fun u : ℝ => u * (1 - Real.exp (-2 * besselK0 u)))
      rw [hφ_img] at h
      exact h
    have hrew : (∫ r in Set.Ioi (0 : ℝ), |schwingerMass e| •
        (φ r * (1 - Real.exp (-2 * besselK0 (φ r))))) =
        schwingerMass e ^ 2 * ∫ r in Set.Ioi (0 : ℝ), r * (1 - Real.exp (-2 * besselK0 (schwingerMass e * r))) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      rw [smul_eq_mul, abs_of_pos hm]; dsimp [φ]; ring
    rw [hchg, hrew, mul_div_cancel_left₀ _ (pow_ne_zero 2 hm.ne')]
  rw [hscale, show 2 * Real.pi * (adamRadialIntegral / schwingerMass e ^ 2) =
    (2 * Real.pi * adamRadialIntegral) / schwingerMass e ^ 2 by ring,
    ← adamUniversalIntegral_eq_two_pi_mul_radial]
  unfold adamUniversalConstant infiniteVolumeChiralCondensate
  have hexp2 : Real.exp Real.eulerMascheroniConstant ^ 2 = Real.exp (2 * Real.eulerMascheroniConstant) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [div_pow, mul_pow, hexp2]
  field_simp [hm.ne', Real.pi_ne_zero]

/-- **Strict `e`-Independence, Positivity Criterion, & Certified Rational Bounds for the Chiral
Susceptibility Difference (Adam 1997):**
1. For all `e₁ ≠ 0`, `e₂ ≠ 0`, `chiralSusceptibilityDiff e₁ θ = chiralSusceptibilityDiff e₂ θ`.
2. `1 / 10 < adamUniversalConstant < 3 / 2` (true value `≈ 0.7163`), from `2 < I_{K₀} < 12`
   (true value `≈ 8.9139`).
3. `0 < chiralSusceptibilityDiff e θ ↔ Real.sin θ ≠ 0`, and
   `renormalizedEnergyCurvatureDiff m_f θ = -(1 / 2) * m_f ^ 2 * chiralSusceptibilityDiff e θ`. -/
theorem chiralSusceptibilityDiff_summary {e₁ e₂ : ℝ} (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0)
    (m_f θ : ℝ) :
    chiralSusceptibilityDiff e₁ θ = chiralSusceptibilityDiff e₂ θ ∧
    (1 / 10 : ℝ) < adamUniversalConstant ∧
    adamUniversalConstant < 3 / 2 ∧
    (0 < chiralSusceptibilityDiff e₁ θ ↔ Real.sin θ ≠ 0) ∧
    renormalizedEnergyCurvatureDiff m_f θ = -(1 / 2) * m_f ^ 2 * chiralSusceptibilityDiff e₁ θ := by
  have hbd := adamPrefactor_mul_bounds
  have hpos : 0 < adamUniversalConstant := lt_trans (by norm_num) hbd.1
  refine ⟨by rw [chiralSusceptibilityDiff_eq he₁ θ, chiralSusceptibilityDiff_eq he₂ θ],
    hbd.1, hbd.2, ?_, ?_⟩
  · rw [chiralSusceptibilityDiff_eq he₁ θ]
    constructor
    · intro h hsin; rw [hsin] at h; norm_num at h
    · intro hsin; exact mul_pos hpos (sq_pos_of_ne_zero hsin)
  · rw [chiralSusceptibilityDiff_eq he₁ θ]; unfold renormalizedEnergyCurvatureDiff; ring

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveQED2Perturbation
