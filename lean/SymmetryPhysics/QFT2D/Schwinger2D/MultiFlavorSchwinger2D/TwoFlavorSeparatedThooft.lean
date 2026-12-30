/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MultiFlavorSchwinger2D.MultiFlavorTwoPtOpp
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveQED2Perturbation.BesselK0SmallArg

/-!
# Two-Flavor Separated-Point `Q = +1` `'t Hooft` Correlator: `s → ∞`, `r → 0⁺`, and `1 / r` Decay

Derives the exact finite-volume to infinite-volume separated-point `Q = +1` `'t Hooft` correlator
`⟨(ψ̄_{L,1} ψ_{R,1})(x) (ψ̄_{L,2} ψ_{R,2})(y)⟩_θ` in the `N_f = 2` massless 2D Schwinger model:

1. **Finite-Volume Definition & Coincidence Match (`twoFlavorSeparatedThooftPlus`,
   `twoFlavorSeparatedThooftPlus_self`):**
   combines `e^{iθ}`, Maxwell action `exp(-S_M(1))`, `(det'_ζ(D_1))²`, the flat-holonomy integral
   `∫_{[0,1]²} |ψ₀(x; α)|² |ψ₀(y; α)|² d²α`, and the two-point oscillating expectation
   `exp(4 e² (K_2 + G_2(x - y)))`, divided by `Z_{0, 2}`, and proves exact coincidence equality
   with `multiFlavorThooftCondPlus L₁ L₂ e θ 2` at `x = y`.
2. **Exact Infinite-Volume Limit (`infVolTwoFlavorSeparatedThooftPlus`,
   `tendsto_twoFlavorSeparatedThooftPlus_atTop`):**
   for every aspect ratio `L₁, L₂ > 0`, `e ≠ 0`, `θ ∈ ℝ`, and distinct points `x ≠ y`, proves
   `twoFlavorSeparatedThooftPlus (s L₁) (s L₂) e θ x y → e^{iθ} (m_γ(2) e^γ / (8π² |x - y|)) exp(-K₀(m_γ(2) |x - y|))`.
3. **Short-Distance & Large-Distance Asymptotics (`tendsto_infVolTwoFlavorSeparatedThooftPlus_asymptotics`):**
   - as `r → 0⁺`, converges to the exact single-point `N_f = 2` `'t Hooft` condensate
     `e^{iθ} (m_γ(2) e^γ / (4π))²` (`1 / r` cancels identically against `e^{-K₀(m_γ r)}`);
   - as `R → ∞`, decays like `1 / R → 0` with exact amplitude `m_γ(2) e^γ / (8π² |v|)`, agreeing
     with cluster decomposition to `⟨ψ̄_{L,1} ψ_{R,1}⟩ · ⟨ψ̄_{L,2} ψ_{R,2}⟩ = 0`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MultiFlavorSchwinger2D

open scoped Real BigOperators ComplexConjugate
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral
open SymmetryPhysics.QFT2D.Schwinger2D.InfiniteVolumeCondensate
open SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization
open SymmetryPhysics.QFT2D.Schwinger2D.MassiveQED2Perturbation

noncomputable section

/-- Derived finite-volume `N_f = 2` separated-point `Q = +1` `'t Hooft` correlator
`⟨(ψ̄_{L,1} ψ_{R,1})(x) (ψ̄_{L,2} ψ_{R,2})(y)⟩_{T², θ}` on `T²(L₁, L₂)`. -/
def twoFlavorSeparatedThooftPlus (L₁ L₂ e θ : ℝ) (x y : ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I * (θ : ℂ)) *
    ((Real.exp (-fluxMaxwellActionRect L₁ L₂ e 1) *
      (primedDetZeta (L₁ * L₂) 1) ^ 2 *
      (∫ α in unitSquare, ‖landauQ1HolModeRect L₁ L₂ α x‖ ^ 2 * ‖landauQ1HolModeRect L₁ L₂ α y‖ ^ 2) *
      Real.exp (4 * e ^ 2 * (multiFlavorOscPointVar L₁ L₂ e 2 + multiFlavorOscGreen L₁ L₂ e 2 (x - y))) /
      multiFlavorFlatPartitionRect L₁ L₂ 2 : ℝ) : ℂ)

/-- At coincidence `x = y`, `twoFlavorSeparatedThooftPlus` reduces identically to the single-point
`N_f = 2` `'t Hooft` condensate `multiFlavorThooftCondPlus L₁ L₂ e θ 2`. -/
theorem twoFlavorSeparatedThooftPlus_self {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e θ : ℝ) (x : ℝ × ℝ) :
    twoFlavorSeparatedThooftPlus L₁ L₂ e θ x x = multiFlavorThooftCondPlus L₁ L₂ e θ 2 := by
  rw [(multiFlavorThooftCond_eq_phase_mul hL₁ hL₂ e θ 2).1, thooftCondDensity_eq_at_point hL₁ hL₂ e 2 x]
  unfold twoFlavorSeparatedThooftPlus
  congr 1; congr 1
  have hG0 : multiFlavorOscGreen L₁ L₂ e 2 (x - x) = multiFlavorOscPointVar L₁ L₂ e 2 := by
    unfold multiFlavorOscGreen multiFlavorOscPointVar oscGreen oscPointVar; simp
  have hsq : ∀ α : ℝ × ℝ, ‖landauQ1HolModeRect L₁ L₂ α x‖ ^ 2 * ‖landauQ1HolModeRect L₁ L₂ α x‖ ^ 2 =
      (‖landauQ1HolModeRect L₁ L₂ α x‖ ^ 2) ^ 2 := fun α => (sq _).symm
  simp_rw [hsq]
  rw [hG0, multiFlavorOscZeroModeAvg_eq_exp hL₁ hL₂ e 2]
  congr 1; congr 1; congr 1; push_cast; ring

/-- Exact infinite-volume `N_f = 2` separated-point `Q = +1` `'t Hooft` correlator:
`e^{iθ} · (m_γ(2) e^γ / (8π² |d|)) · exp(-K₀(m_γ(2) |d|))`. -/
def infVolTwoFlavorSeparatedThooftPlus (e θ : ℝ) (d : ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I * (θ : ℂ)) *
    (((multiFlavorSchwingerMass e 2 * Real.exp Real.eulerMascheroniConstant /
        (8 * Real.pi ^ 2 * euclidDist2D d)) *
        Real.exp (-QED2ClusteringAndTorusBosonization.besselK0 (multiFlavorSchwingerMass e 2 * euclidDist2D d)) : ℝ) : ℂ)

private lemma integral_landauQ1_twoPt_eq {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (x y : ℝ × ℝ) :
    (∫ α in unitSquare, ‖landauQ1HolModeRect L₁ L₂ α x‖ ^ 2 * ‖landauQ1HolModeRect L₁ L₂ α y‖ ^ 2) /
      multiFlavorFlatPartitionRect L₁ L₂ 2 =
    ((L₁ * L₂ * flatPartitionRect L₁ L₂)⁻¹) ^ 2 *
      flatOverlapRatio L₁ L₂ 2 (-((x.2 - y.2) / L₂), (x.1 - y.1) / L₁) := by
  have hpt : ∀ α : ℝ × ℝ, ‖landauQ1HolModeRect L₁ L₂ α x‖ ^ 2 * ‖landauQ1HolModeRect L₁ L₂ α y‖ ^ 2 =
      ((L₁ * L₂ * flatPartitionRect L₁ L₂)⁻¹) ^ 2 *
        (detFlat L₁ L₂ (1 / 2 - y.2 / L₂, 1 / 2 + y.1 / L₁) (-α.2, α.1) *
          detFlat L₁ L₂ (1 / 2 - x.2 / L₂, 1 / 2 + x.1 / L₁) (-α.2, α.1)) := fun α => by
    rw [norm_sq_landauQ1HolModeRect_eq_detFlat hL₁ hL₂ α x,
      norm_sq_landauQ1HolModeRect_eq_detFlat hL₁ hL₂ α y]; ring
  simp_rw [hpt]
  rw [integral_const_mul, mul_div_assoc]
  congr 1; unfold flatOverlapRatio; congr 1
  set δ₁ : ℝ := -((x.2 - y.2) / L₂)
  set δ₂ : ℝ := (x.1 - y.1) / L₁
  set ν₁ : ℝ := 1 / 2 - y.2 / L₂
  set ν₂ : ℝ := 1 / 2 + y.1 / L₁
  let g : ℝ × ℝ → ℝ := fun β => detFlat L₁ L₂ (0, 0) β * detFlat L₁ L₂ (0, 0) (β.1 + δ₁, β.2 + δ₂)
  have hg_cont : Continuous g :=
    (continuous_detFlat hL₁ hL₂ (0, 0)).mul ((continuous_detFlat hL₁ hL₂ (0, 0)).comp
      ((continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const)))
  have hg_per1 : ∀ β₁ β₂ : ℝ, g (β₁ + 1, β₂) = g (β₁, β₂) := fun β₁ β₂ => by
    dsimp [g]
    rw [(detFlat_periodic hL₁ hL₂ (0, 0) (β₁, β₂)).1,
      show β₁ + 1 + δ₁ = (β₁ + δ₁) + 1 by ring, (detFlat_periodic hL₁ hL₂ (0, 0) (β₁ + δ₁, β₂ + δ₂)).1]
  have hg_per2 : ∀ β₁ β₂ : ℝ, g (β₁, β₂ + 1) = g (β₁, β₂) := fun β₁ β₂ => by
    dsimp [g]
    rw [(detFlat_periodic hL₁ hL₂ (0, 0) (β₁, β₂)).2,
      show β₂ + 1 + δ₂ = (β₂ + δ₂) + 1 by ring, (detFlat_periodic hL₁ hL₂ (0, 0) (β₁ + δ₁, β₂ + δ₂)).2]
  have hrew_l : (fun α : ℝ × ℝ =>
        detFlat L₁ L₂ (1 / 2 - y.2 / L₂, 1 / 2 + y.1 / L₁) (-α.2, α.1) *
          detFlat L₁ L₂ (1 / 2 - x.2 / L₂, 1 / 2 + x.1 / L₁) (-α.2, α.1)) =
      fun α => g (ν₁ - α.2, α.1 + ν₂) := funext fun α => by
    dsimp [g, ν₁, ν₂, δ₁, δ₂]; unfold detFlat
    have h1 : 1 / 2 - y.2 / L₂ + -α.2 = 0 + (1 / 2 - y.2 / L₂ - α.2) := by ring
    have h2 : 1 / 2 + y.1 / L₁ + α.1 = 0 + (α.1 + (1 / 2 + y.1 / L₁)) := by ring
    have h3 : 1 / 2 - x.2 / L₂ + -α.2 = 0 + (1 / 2 - y.2 / L₂ - α.2 + -((x.2 - y.2) / L₂)) := by
      field_simp [hL₂.ne']; ring
    have h4 : 1 / 2 + x.1 / L₁ + α.1 = 0 + (α.1 + (1 / 2 + y.1 / L₁) + (x.1 - y.1) / L₁) := by
      field_simp [hL₁.ne']; ring
    simp only [h1, h2, h3, h4]
  have hrew_r : (fun β : ℝ × ℝ => (detFlat L₁ L₂ (0, 0) β) ^ (2 - 1) *
        detFlat L₁ L₂ (0, 0) (β.1 + δ₁, β.2 + δ₂)) = g := funext fun β => by simp [g]
  rw [hrew_l, hrew_r]
  have hint_l : IntegrableOn (fun α : ℝ × ℝ => g (ν₁ - α.2, α.1 + ν₂))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (volume.prod volume) :=
    (hg_cont.comp ((continuous_const.sub continuous_snd).prodMk (continuous_fst.add continuous_const))).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hint_r : IntegrableOn g (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (volume.prod volume) :=
    hg_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [unitSquare, Measure.volume_eq_prod, setIntegral_prod _ hint_l, setIntegral_prod _ hint_r]
  simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hinner : ∀ α₁ : ℝ, ∫ α₂ in (0 : ℝ)..1, g (ν₁ - α₂, α₁ + ν₂) =
      ∫ β₁ in (0 : ℝ)..1, g (β₁, α₁ + ν₂) := fun α₁ =>
    intervalIntegral_periodic_neg_shift (g := fun t => g (t, α₁ + ν₂)) (fun t => hg_per1 t (α₁ + ν₂)) ν₁
  simp_rw [hinner]
  have houter : ∫ α₁ in (0 : ℝ)..1, ∫ β₁ in (0 : ℝ)..1, g (β₁, α₁ + ν₂) =
      ∫ α₁ in (0 : ℝ)..1, ∫ β₁ in (0 : ℝ)..1, g (β₁, α₁) :=
    intervalIntegral_periodic_shift (g := fun t => ∫ β₁ in (0 : ℝ)..1, g (β₁, t))
      (fun t => intervalIntegral.integral_congr fun β₁ _ => hg_per2 β₁ t) ν₂
  rw [houter]
  have hint_sw : Integrable (Function.uncurry fun α₁ β₁ => g (β₁, α₁))
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    have h1 : IntegrableOn (fun p : ℝ × ℝ => g (p.2, p.1))
        (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1) (volume.prod volume) :=
      ((hg_cont.comp (continuous_snd.prodMk continuous_fst)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [IntegrableOn, ← Measure.prod_restrict] at h1; exact h1
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact integral_integral_swap hint_sw

/-- **Exact Infinite-Volume Limit of the `N_f = 2` Separated-Point `Q = +1` `'t Hooft` Correlator:**
for EVERY `L₁, L₂ > 0`, `e ≠ 0`, `θ ∈ ℝ`, and distinct points `x ≠ y`,
`twoFlavorSeparatedThooftPlus (s L₁) (s L₂) e θ x y → infVolTwoFlavorSeparatedThooftPlus e θ (x - y)`. -/
theorem tendsto_twoFlavorSeparatedThooftPlus_atTop {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) (θ : ℝ) {x y : ℝ × ℝ} (hxy : x ≠ y) :
    Tendsto (fun s : ℝ => twoFlavorSeparatedThooftPlus (s * L₁) (s * L₂) e θ x y)
      atTop (nhds (infVolTwoFlavorSeparatedThooftPlus e θ (x - y))) := by
  set d : ℝ × ℝ := x - y
  have hd : d ≠ (0, 0) := sub_ne_zero.mpr hxy
  have hm : 0 < multiFlavorSchwingerMass e 2 := multiFlavorSchwingerMass_pos he (by norm_num)
  have he' : multiFlavorEffCoupling e 2 ≠ 0 := multiFlavorEffCoupling_ne_zero he (by norm_num)
  have hδ : Tendsto (fun s : ℝ => (-(d.2 / (s * L₂)), d.1 / (s * L₁))) atTop (nhds (0, 0)) := by
    have h1 : Tendsto (fun s : ℝ => -(d.2 / (s * L₂))) atTop (nhds 0) := by
      simpa [mul_zero] using (tendsto_inv_atTop_zero.const_mul (-(d.2 / L₂))).congr fun s => by ring
    have h2 : Tendsto (fun s : ℝ => d.1 / (s * L₁)) atTop (nhds 0) := by
      simpa [mul_zero] using (tendsto_inv_atTop_zero.const_mul (d.1 / L₁)).congr fun s => by ring
    exact h1.prodMk_nhds h2
  have h1 := tendsto_flatOverlapRatio_of_tendsto_zero hL₁ hL₂ (by norm_num : 1 ≤ 2) hδ
  have h2 := Real.continuous_sqrt.continuousAt.tendsto.comp
    (tendsto_eta_sq_div_L1_sq_mul_exp_green0 hL₁ hL₂ hd)
  have h3 := tendsto_chiralCondDensity_atTop hL₁ hL₂ he'
  have h4 := Real.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_torusMassiveGreen_atTop hL₁ hL₂ hm hd).const_mul (-(2 * Real.pi)))
  have hreal := ((h1.mul h2).mul h3).mul h4
  have hlim_real : 1 * Real.sqrt (1 / (4 * Real.pi ^ 2 * euclidDist2D d ^ 2)) *
      infiniteVolumeChiralCondensate (multiFlavorEffCoupling e 2) *
      Real.exp (-(2 * Real.pi) * yukawaGreen2D (multiFlavorSchwingerMass e 2) d) =
      (multiFlavorSchwingerMass e 2 * Real.exp Real.eulerMascheroniConstant / (8 * Real.pi ^ 2 * euclidDist2D d)) *
        Real.exp (-QED2ClusteringAndTorusBosonization.besselK0 (multiFlavorSchwingerMass e 2 * euclidDist2D d)) := by
    unfold infiniteVolumeChiralCondensate
    have hsqrt : Real.sqrt (1 / (4 * Real.pi ^ 2 * euclidDist2D d ^ 2)) =
        1 / (2 * Real.pi * euclidDist2D d) := by
      rw [show 1 / (4 * Real.pi ^ 2 * euclidDist2D d ^ 2) = (1 / (2 * Real.pi * euclidDist2D d)) ^ 2 by ring,
        Real.sqrt_sq (by have := euclidDist2D_pos hd; positivity)]
    have hbes : -(2 * Real.pi) * yukawaGreen2D (multiFlavorSchwingerMass e 2) d =
        -QED2ClusteringAndTorusBosonization.besselK0 (multiFlavorSchwingerMass e 2 * euclidDist2D d) := by
      linarith [four_pi_yukawaGreen2D_eq_two_besselK0 hm hd]
    rw [one_mul, hsqrt, ← multiFlavorSchwingerMass_eq_schwingerMass_eff, hbes]
    field_simp [(euclidDist2D_pos hd).ne', Real.pi_ne_zero]; ring
  rw [hlim_real] at hreal
  have hcomp := (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).const_mul
    (Complex.exp (Complex.I * (θ : ℂ)))
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (2 * (|d.1| + |d.2|) / min L₁ L₂))] with s hs
  have hs0 : 0 < s := lt_of_le_of_lt (le_max_left _ _) hs
  have hlarge : 2 * (|d.1| + |d.2|) < s * min L₁ L₂ :=
    (div_lt_iff₀ (lt_min hL₁ hL₂)).mp (lt_of_le_of_lt (le_max_right _ _) hs)
  have hnot := notInTorusLattice_of_ne_zero_large hL₁ hL₂ hd hlarge
  have hsL1 : 0 < s * L₁ := mul_pos hs0 hL₁
  have hsL2 : 0 < s * L₂ := mul_pos hs0 hL₂
  unfold twoFlavorSeparatedThooftPlus
  dsimp only [Function.comp_apply]
  congr 1; congr 1
  rw [mul_div_right_comm, mul_div_assoc (Real.exp (-fluxMaxwellActionRect (s * L₁) (s * L₂) e 1) *
      (primedDetZeta (s * L₁ * (s * L₂)) 1) ^ 2), integral_landauQ1_twoPt_eq hsL1 hsL2 x y,
    flatOverlapRatio_scale hs0 2]
  have hrat : (s * L₂) / (s * L₁) = L₂ / L₁ := by field_simp [hs0.ne', hL₁.ne']
  have hbase : primedDetZeta (s * L₁ * (s * L₂)) 1 * ((s * L₁) * (s * L₂) * flatPartitionRect (s * L₁) (s * L₂))⁻¹ =
      dedekindEtaRect (L₂ / L₁) ^ 2 / (s * L₁) := by
    rw [primedDetZeta_one]; unfold flatPartitionRect; rw [hrat]
    have hsqrt : Real.sqrt ((s * L₁) * (s * L₂) / 2) * Real.sqrt (2 * (L₂ / L₁)) = s * L₂ := by
      rw [← Real.sqrt_mul (by positivity)]
      have : (s * L₁) * (s * L₂) / 2 * (2 * (L₂ / L₁)) = (s * L₂) ^ 2 := by field_simp [hL₁.ne']
      rw [this, Real.sqrt_sq hsL2.le]
    have hη_pos : 0 < dedekindEtaRect (L₂ / L₁) := dedekindEtaRect_pos (div_pos hL₂ hL₁)
    have hden_ne : Real.sqrt (2 * (L₂ / L₁)) * dedekindEtaRect (L₂ / L₁) ^ 2 ≠ 0 := by positivity
    calc Real.sqrt (s * L₁ * (s * L₂) / 2) *
          (s * L₁ * (s * L₂) * (1 / (Real.sqrt (2 * (L₂ / L₁)) * dedekindEtaRect (L₂ / L₁) ^ 2)))⁻¹
        = (Real.sqrt (s * L₁ * (s * L₂) / 2) * Real.sqrt (2 * (L₂ / L₁))) / (s * L₁ * (s * L₂)) *
          dedekindEtaRect (L₂ / L₁) ^ 2 := by field_simp [hsL1.ne', hsL2.ne', hden_ne]
      _ = (s * L₂) / (s * L₁ * (s * L₂)) * dedekindEtaRect (L₂ / L₁) ^ 2 := by rw [hsqrt]
      _ = _ := by field_simp [hsL1.ne', hsL2.ne']
  have h4g := four_mul_sq_mul_oscGreen_decomp hsL1 hsL2 he' hnot
  rw [← multiFlavorSchwingerMass_eq_schwingerMass_eff] at h4g
  have he2 : e ^ 2 = multiFlavorEffCoupling e 2 ^ 2 / 2 := by rw [multiFlavorEffCoupling_sq]; norm_num
  have hosc_rew : 4 * e ^ 2 * (multiFlavorOscPointVar (s * L₁) (s * L₂) e 2 +
      multiFlavorOscGreen (s * L₁) (s * L₂) e 2 d) =
      2 * multiFlavorEffCoupling e 2 ^ 2 * oscPointVar (s * L₁) (s * L₂) (multiFlavorEffCoupling e 2) +
        2 * Real.pi * torusMasslessGreen (s * L₁) (s * L₂) d -
        2 * Real.pi * torusMassiveGreen (s * L₁) (s * L₂) (multiFlavorSchwingerMass e 2) d +
        2 * Real.pi ^ 2 / (multiFlavorEffCoupling e 2 ^ 2 * (s * L₁ * (s * L₂))) := by
    unfold multiFlavorOscPointVar multiFlavorOscGreen
    have h4g2 : 4 * e ^ 2 * oscGreen (s * L₁) (s * L₂) (multiFlavorEffCoupling e 2) d =
        (1 / 2) * (4 * multiFlavorEffCoupling e 2 ^ 2 *
          oscGreen (s * L₁) (s * L₂) (multiFlavorEffCoupling e 2) d) := by rw [he2]; ring
    rw [mul_add, h4g2, h4g, he2]; ring
  have hact_eq : -fluxMaxwellActionRect (s * L₁) (s * L₂) e 1 =
      -4 * Real.pi ^ 2 / (multiFlavorEffCoupling e 2 ^ 2 * (s * L₁ * (s * L₂))) := by
    unfold fluxMaxwellActionRect; rw [he2]; simp; field_simp [he', hsL1.ne', hsL2.ne']; ring
  have hsqrt_F0 : Real.sqrt ((dedekindEtaRect (L₂ / L₁) ^ 2 / (s * L₁)) ^ 2 *
        Real.exp (4 * Real.pi * torusMasslessGreen (s * L₁) (s * L₂) d)) =
      (dedekindEtaRect (L₂ / L₁) ^ 2 / (s * L₁)) *
        Real.exp (2 * Real.pi * torusMasslessGreen (s * L₁) (s * L₂) d) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by have := dedekindEtaRect_pos (div_pos hL₂ hL₁); positivity),
      show Real.exp (4 * Real.pi * torusMasslessGreen (s * L₁) (s * L₂) d) =
        (Real.exp (2 * Real.pi * torusMasslessGreen (s * L₁) (s * L₂) d)) ^ 2 by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring,
      Real.sqrt_sq (Real.exp_pos _).le]
  rw [hsqrt_F0, chiralCondDensity_eq_sachs_wipf hsL1 hsL2 (multiFlavorEffCoupling e 2), hrat,
    show (x - y) = d from rfl, hosc_rew, hact_eq]
  have hprod_sq : (primedDetZeta (s * L₁ * (s * L₂)) 1) ^ 2 *
      ((s * L₁ * (s * L₂) * flatPartitionRect (s * L₁) (s * L₂))⁻¹) ^ 2 =
      (dedekindEtaRect (L₂ / L₁) ^ 2 / (s * L₁)) ^ 2 := by rw [← mul_pow, hbase]
  have hexp_eq : Real.exp (-4 * Real.pi ^ 2 / (multiFlavorEffCoupling e 2 ^ 2 * (s * L₁ * (s * L₂)))) *
      Real.exp (2 * multiFlavorEffCoupling e 2 ^ 2 * oscPointVar (s * L₁) (s * L₂) (multiFlavorEffCoupling e 2) +
        2 * Real.pi * torusMasslessGreen (s * L₁) (s * L₂) d -
        2 * Real.pi * torusMassiveGreen (s * L₁) (s * L₂) (multiFlavorSchwingerMass e 2) d +
        2 * Real.pi ^ 2 / (multiFlavorEffCoupling e 2 ^ 2 * (s * L₁ * (s * L₂)))) =
      Real.exp (2 * Real.pi * torusMasslessGreen (s * L₁) (s * L₂) d) *
      Real.exp (-2 * Real.pi ^ 2 / (multiFlavorEffCoupling e 2 ^ 2 * (s * L₁ * (s * L₂)))) *
      Real.exp (2 * multiFlavorEffCoupling e 2 ^ 2 * oscPointVar (s * L₁) (s * L₂) (multiFlavorEffCoupling e 2)) *
      Real.exp (-(2 * Real.pi) * torusMassiveGreen (s * L₁) (s * L₂) (multiFlavorSchwingerMass e 2) d) := by
    simp_rw [← Real.exp_add]; congr 1; ring
  calc flatOverlapRatio L₁ L₂ 2 (-(d.2 / (s * L₂)), d.1 / (s * L₁)) *
        (dedekindEtaRect (L₂ / L₁) ^ 2 / (s * L₁) *
          Real.exp (2 * Real.pi * torusMasslessGreen (s * L₁) (s * L₂) d)) *
        (Real.exp (-2 * Real.pi ^ 2 / (multiFlavorEffCoupling e 2 ^ 2 * (s * L₁ * (s * L₂)))) *
          (dedekindEtaRect (L₂ / L₁) ^ 2 / (s * L₁)) *
          Real.exp (2 * multiFlavorEffCoupling e 2 ^ 2 * oscPointVar (s * L₁) (s * L₂) (multiFlavorEffCoupling e 2))) *
        Real.exp (-(2 * Real.pi) * torusMassiveGreen (s * L₁) (s * L₂) (multiFlavorSchwingerMass e 2) d)
      = flatOverlapRatio L₁ L₂ 2 (-(d.2 / (s * L₂)), d.1 / (s * L₁)) *
        (dedekindEtaRect (L₂ / L₁) ^ 2 / (s * L₁)) ^ 2 *
        (Real.exp (2 * Real.pi * torusMasslessGreen (s * L₁) (s * L₂) d) *
          Real.exp (-2 * Real.pi ^ 2 / (multiFlavorEffCoupling e 2 ^ 2 * (s * L₁ * (s * L₂)))) *
          Real.exp (2 * multiFlavorEffCoupling e 2 ^ 2 * oscPointVar (s * L₁) (s * L₂) (multiFlavorEffCoupling e 2)) *
          Real.exp (-(2 * Real.pi) * torusMassiveGreen (s * L₁) (s * L₂) (multiFlavorSchwingerMass e 2) d)) := by ring
    _ = flatOverlapRatio L₁ L₂ 2 (-(d.2 / (s * L₂)), d.1 / (s * L₁)) *
        ((primedDetZeta (s * L₁ * (s * L₂)) 1) ^ 2 *
          ((s * L₁ * (s * L₂) * flatPartitionRect (s * L₁) (s * L₂))⁻¹) ^ 2) *
        (Real.exp (-4 * Real.pi ^ 2 / (multiFlavorEffCoupling e 2 ^ 2 * (s * L₁ * (s * L₂)))) *
          Real.exp (2 * multiFlavorEffCoupling e 2 ^ 2 * oscPointVar (s * L₁) (s * L₂) (multiFlavorEffCoupling e 2) +
            2 * Real.pi * torusMasslessGreen (s * L₁) (s * L₂) d -
            2 * Real.pi * torusMassiveGreen (s * L₁) (s * L₂) (multiFlavorSchwingerMass e 2) d +
            2 * Real.pi ^ 2 / (multiFlavorEffCoupling e 2 ^ 2 * (s * L₁ * (s * L₂))))) := by
        rw [hprod_sq, hexp_eq]
    _ = _ := by dsimp only [d, Prod.fst_sub, Prod.snd_sub]; ring

/-- **Short-Distance (`r → 0⁺`) & Large-Distance (`r → ∞`) Limits of the `N_f = 2` Separated-Point
`'t Hooft` Correlator:**
1. As `r → 0⁺`, `infVolTwoFlavorSeparatedThooftPlus e θ (r v)` converges to the exact single-point
   `N_f = 2` `'t Hooft` condensate `e^{iθ} (m_γ(2) e^γ / (4π))²`.
2. As `R → ∞`, `R · ‖infVolTwoFlavorSeparatedThooftPlus e θ (R v)‖ → m_γ(2) e^γ / (8π² |v|)` and
   `infVolTwoFlavorSeparatedThooftPlus e θ (R v) → 0` (`1 / r` decay, agreeing with clustering
   to `⟨ψ̄_{L,1} ψ_{R,1}⟩ · ⟨ψ̄_{L,2} ψ_{R,2}⟩ = 0`). -/
theorem tendsto_infVolTwoFlavorSeparatedThooftPlus_asymptotics {e : ℝ} (he : e ≠ 0) (θ : ℝ)
    {v : ℝ × ℝ} (hv : v ≠ (0, 0)) :
    Tendsto (fun r : ℝ => infVolTwoFlavorSeparatedThooftPlus e θ (r * v.1, r * v.2))
      (𝓝[>] (0 : ℝ))
      (nhds (Complex.exp (Complex.I * (θ : ℂ)) * (infVolThooftCondensate e 2 : ℂ))) ∧
    Tendsto (fun R : ℝ => R * ‖infVolTwoFlavorSeparatedThooftPlus e θ (R * v.1, R * v.2)‖)
      atTop (nhds (multiFlavorSchwingerMass e 2 * Real.exp Real.eulerMascheroniConstant /
        (8 * Real.pi ^ 2 * euclidDist2D v))) ∧
    Tendsto (fun R : ℝ => infVolTwoFlavorSeparatedThooftPlus e θ (R * v.1, R * v.2))
      atTop (nhds 0) := by
  have hm : 0 < multiFlavorSchwingerMass e 2 := multiFlavorSchwingerMass_pos he (by norm_num)
  have hv_pos : 0 < euclidDist2D v := euclidDist2D_pos hv
  set m : ℝ := multiFlavorSchwingerMass e 2
  set γ : ℝ := Real.eulerMascheroniConstant
  have hshort : Tendsto (fun r : ℝ => infVolTwoFlavorSeparatedThooftPlus e θ (r * v.1, r * v.2))
      (𝓝[>] (0 : ℝ))
      (nhds (Complex.exp (Complex.I * (θ : ℂ)) * (infVolThooftCondensate e 2 : ℂ))) := by
    have hrem : Tendsto (fun r : ℝ =>
        QED2ClusteringAndTorusBosonization.besselK0 (m * (r * euclidDist2D v)) - (-Real.log (m * (r * euclidDist2D v) / 2) - γ))
        (𝓝[>] (0 : ℝ)) (nhds 0) := by
      refine squeeze_zero_norm' ?_ (show Tendsto (fun r : ℝ =>
          (m * (r * euclidDist2D v)) / 2 + (m * (r * euclidDist2D v)) ^ 2 / 4) (𝓝[>] (0 : ℝ)) (nhds 0) by
        have hc : Continuous (fun r : ℝ => (m * (r * euclidDist2D v)) / 2 + (m * (r * euclidDist2D v)) ^ 2 / 4) := by
          fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 / (m * euclidDist2D v) by positivity)] with r ⟨hr0, hrhi⟩
      have hu0 : 0 < m * (r * euclidDist2D v) := by positivity
      have hu2 : m * (r * euclidDist2D v) ≤ 2 := by
        have := (lt_div_iff₀ (mul_pos hm hv_pos)).mp hrhi; linarith
      have hbd := abs_besselK0_sub_neg_log_sub_eulerMascheroni hu0 hu2
      rw [Real.norm_eq_abs]
      exact hbd
    have hexp_rem : Tendsto (fun r : ℝ => Real.exp (-(QED2ClusteringAndTorusBosonization.besselK0 (m * (r * euclidDist2D v)) -
        (-Real.log (m * (r * euclidDist2D v) / 2) - γ)))) (𝓝[>] (0 : ℝ)) (nhds 1) := by
      simpa [Function.comp_def, neg_zero, Real.exp_zero] using
        Real.continuous_exp.continuousAt.tendsto.comp hrem.neg
    have hreal := hexp_rem.const_mul (infVolThooftCondensate e 2)
    rw [mul_one] at hreal
    have hC := (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).const_mul
      (Complex.exp (Complex.I * (θ : ℂ)))
    refine hC.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : 0 < r := hr
    have hdist : euclidDist2D (r * v.1, r * v.2) = r * euclidDist2D v := by
      unfold euclidDist2D
      rw [show (r * v.1) ^ 2 + (r * v.2) ^ 2 = r ^ 2 * (v.1 ^ 2 + v.2 ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr0.le]
    unfold infVolTwoFlavorSeparatedThooftPlus infVolThooftCondensate
    dsimp only [Function.comp_apply]
    congr 1; congr 1; rw [hdist]
    have hu0 : 0 < m * (r * euclidDist2D v) / 2 := by positivity
    have hexp_split : Real.exp (-QED2ClusteringAndTorusBosonization.besselK0 (m * (r * euclidDist2D v))) =
        (m * (r * euclidDist2D v) / 2) * Real.exp γ *
          Real.exp (-(QED2ClusteringAndTorusBosonization.besselK0 (m * (r * euclidDist2D v)) - (-Real.log (m * (r * euclidDist2D v) / 2) - γ))) := by
      calc Real.exp (-QED2ClusteringAndTorusBosonization.besselK0 (m * (r * euclidDist2D v)))
          = Real.exp (Real.log (m * (r * euclidDist2D v) / 2) + γ +
              -(QED2ClusteringAndTorusBosonization.besselK0 (m * (r * euclidDist2D v)) -
                (-Real.log (m * (r * euclidDist2D v) / 2) - γ))) := by congr 1; ring
        _ = Real.exp (Real.log (m * (r * euclidDist2D v) / 2)) * Real.exp γ *
              Real.exp (-(QED2ClusteringAndTorusBosonization.besselK0 (m * (r * euclidDist2D v)) -
                (-Real.log (m * (r * euclidDist2D v) / 2) - γ))) := by rw [Real.exp_add, Real.exp_add]
        _ = _ := by rw [Real.exp_log hu0]
    rw [hexp_split]; dsimp only [m, γ]
    field_simp [hr0.ne', hv_pos.ne', Real.pi_ne_zero]; ring
  have hK0_zero := tendsto_besselK0_largeDist hm hv
  have hexp_one : Tendsto (fun R : ℝ => Real.exp (-QED2ClusteringAndTorusBosonization.besselK0 (m * euclidDist2D (R * v.1, R * v.2))))
      atTop (nhds 1) := by
    simpa [Function.comp_def, neg_zero, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hK0_zero.neg
  have hnorm_lim : Tendsto (fun R : ℝ => R * ‖infVolTwoFlavorSeparatedThooftPlus e θ (R * v.1, R * v.2)‖)
      atTop (nhds (m * Real.exp γ / (8 * Real.pi ^ 2 * euclidDist2D v))) := by
    have h1 := hexp_one.const_mul (m * Real.exp γ / (8 * Real.pi ^ 2 * euclidDist2D v))
    rw [mul_one] at h1
    refine h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR => ?_)
    have hdist : euclidDist2D (R * v.1, R * v.2) = R * euclidDist2D v := by
      unfold euclidDist2D
      rw [show (R * v.1) ^ 2 + (R * v.2) ^ 2 = R ^ 2 * (v.1 ^ 2 + v.2 ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]
    unfold infVolTwoFlavorSeparatedThooftPlus
    dsimp only
    rw [norm_mul, show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (by
        rw [hdist]; positivity)]
    dsimp only [m, γ]; rw [hdist]; field_simp [hR.ne', hv_pos.ne', Real.pi_ne_zero]
  have hzero_lim : Tendsto (fun R : ℝ => infVolTwoFlavorSeparatedThooftPlus e θ (R * v.1, R * v.2))
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 := hnorm_lim.mul tendsto_inv_atTop_zero
    rw [mul_zero] at h0
    refine h0.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR => ?_)
    field_simp [hR.ne']
  exact ⟨hshort, hnorm_lim, hzero_lim⟩

end

end SymmetryPhysics.QFT2D.Schwinger2D.MultiFlavorSchwinger2D
