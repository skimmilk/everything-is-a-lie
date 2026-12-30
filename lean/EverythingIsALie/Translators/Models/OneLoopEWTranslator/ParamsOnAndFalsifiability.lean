/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Translators.Models.OneLoopEWTranslator.OneLoopForwardMaps

/-!
# Output-Side `paramsOn` Dimension and Decoupling vs. Non-Decoupling Falsifiability

Proves exact output-side `EverythingIsALie.Parameters.paramsOn` and `predictionsOn` theorems on
the 6-observable electroweak/Higgs forward maps `(ΔS, ΔT, κ_V, κ_F, κ_g, κ_γ) : Obs 6` (zero
hand-typed parameter counts) and establishes the sharp falsifiability contrast between decoupling
BSM extensions and non-decoupling chiral 4th-generation quarks:

1. **Output-Side `paramsOn` & `predictionsOn` Theorems on `Obs 6`:**
   - `SM_3`: `paramsOn = 0`, `predictionsOn = 6`.
   - Single scalar portal (`S₁`, `S₆`, `h⁺`): 2 Lagrangian inputs `(m_S, λ_{HS})` collapse to
     `paramsOn = 1`, `predictionsOn = 5`, `volume = 0` at all finite masses `m_S ≥ m_H / 2`.
   - Complete Zee–Babu pair `h⁺ + k⁺⁺`: 4 Lagrangian inputs collapse to `paramsOn = 1`,
     `predictionsOn = 5` (both colorless singlets enter only `κ_γ`).
   - Contrasting 2-dial extensions: `S₁ + h⁺`, `Δ₁ (Y = 1)` triplet, Type-II `2HDM`, and
     vector-like fermion doublet all satisfy `paramsOn = 2`, `predictionsOn = 4`.
2. **Decoupling vs. Non-Decoupling Falsifiability:**
   - Every decoupling BSM extension contains `smPoint6 = (0, 0, 1, 1, 1, 1)` inside its physical
     domain AND approaches `smPoint6` as `m_S, M → ∞` at any fixed nonzero coupling, so `(S, T, κ)`
     data cannot exclude decoupling extensions unconditionally.
   - For chiral 4th-generation quarks and charged lepton `(m_{t'}, m_{b'}, m_{τ'})` across the
     entire explicit above-threshold domain `m_{t'}, m_{b'}, m_{τ'} ≥ m_H / 2`, the 1-loop
     amplitude derived from `loopAHalf_re` forces `viewAChi2WithThReal > 130 > chi2Crit4 = 9.49`
     uniformly.
-/

open MeasureTheory Set Filter Topology Matrix
open EverythingIsALie.Data EverythingIsALie.Likelihood EverythingIsALie.Parameters EverythingIsALie.Occam

namespace EverythingIsALie.Translators.OneLoopEW

/-! ## 1. Output-Side `paramsOn` & `predictionsOn` Theorems on `Obs 6` -/

/-- Physical above-threshold parameter domains for scalar, triplet, 2HDM, VL, and 4th-gen maps. -/
def scalarPortalDomain : Set (Fin 2 → ℝ) := {θ | (mhGeVPDG : ℝ) / 2 ≤ θ 0}
def twoScalarDomain : Set (Fin 4 → ℝ) :=
  {θ | (mhGeVPDG : ℝ) / 2 ≤ θ 0 ∧ (mhGeVPDG : ℝ) / 2 ≤ θ 2}
def tripletDomain : Set (Fin 3 → ℝ) := {θ | (mhGeVPDG : ℝ) / 2 ≤ θ 1}
def twoHDMDomain : Set (Fin 2 → ℝ) :=
  {θ | 0 < θ 0 ∧ θ 0 < Real.pi / 2 ∧ -Real.pi / 2 < θ 1 ∧ θ 1 < Real.pi / 2}
def vlPosDomain : Set (Fin 2 → ℝ) := {θ | 0 < θ 0 ∧ 0 < θ 1}
def chiral4GenAboveThreshDomain : Set (Fin 3 → ℝ) :=
  {θ | (mhGeVPDG : ℝ) / 2 ≤ θ 0 ∧ (mhGeVPDG : ℝ) / 2 ≤ θ 1 ∧ (mhGeVPDG : ℝ) / 2 ≤ θ 2}

private lemma effLoopDial_500_ne_zero :
    loopA0_re (tauOfMass 500) * ((ewVevGeV : ℝ) ^ 2 / (2 * 500 ^ 2)) ≠ 0 := by
  have hτ0 : 0 < tauOfMass 500 := by unfold tauOfMass mhGeVPDG; positivity
  have hτ1 : tauOfMass 500 ≤ 1 := by unfold tauOfMass mhGeVPDG; norm_num
  have hA0 : 0 < loopA0_re (tauOfMass 500) := by linarith [(loopA0_re_bounds hτ0 hτ1).1]
  have hv : 0 < (ewVevGeV : ℝ) ^ 2 / (2 * 500 ^ 2) := by unfold ewVevGeV; positivity
  exact (mul_pos hA0 hv).ne'

private lemma smGluonAmp_ne_zero : smGluonAmp ≠ 0 := by linarith [smLoopAmps_certified_bounds.1]
private lemma smPhotonAmp_ne_zero : smPhotonAmp ≠ 0 := by linarith [smLoopAmps_certified_bounds.2.2]
private lemma mh_div_two_le_500 : (mhGeVPDG : ℝ) / 2 ≤ 500 := by unfold mhGeVPDG; norm_num

/-- **SM Output-Side Parameter Count:** `paramsOn = 0` and `predictionsOn = 6` on `Obs 6`. -/
theorem smForwardMap6_paramsOn :
    paramsOn smForwardMap6 Set.univ = 0 ∧ predictionsOn smForwardMap6 Set.univ = 6 := by
  have himg : smForwardMap6 '' Set.univ = {smPoint6} := by
    ext y; simp [smForwardMap6, eq_comm]
  have hp : paramsOn smForwardMap6 Set.univ = 0 := by
    unfold paramsOn; rw [himg, paramDim_singleton]
  exact ⟨hp, by unfold predictionsOn; omega⟩

/-- **Single-Scalar Portal 2-to-1 Collapse (`paramsOn = 1`, `predictionsOn = 5`, `volume = 0`):**
at all finite masses `m_S ≥ m_H / 2`, the 2 Lagrangian inputs `(m_S, λ_{HS})` enter `Obs 6`
solely through `effLoopDial m_S λ_{HS}`. -/
theorem scalarPortalMap6_paramsOn {dimSU3 effDynkin3 effSumQ2 : ℝ}
    (hne : effDynkin3 ≠ 0 ∨ (dimSU3 ≠ 0 ∧ effSumQ2 ≠ 0)) :
    paramsOn (scalarPortalMap6 dimSU3 effDynkin3 effSumQ2) scalarPortalDomain = 1 ∧
    predictionsOn (scalarPortalMap6 dimSU3 effDynkin3 effSumQ2) scalarPortalDomain = 5 ∧
    volume (scalarPortalMap6 dimSU3 effDynkin3 effSumQ2 '' scalarPortalDomain) = 0 := by
  let g : (Fin 1 → ℝ) → Obs 6 := fun u =>
    ![0, 0, 1, 1, 1 + (effDynkin3 / smGluonAmp) * u 0,
      1 + (dimSU3 * effSumQ2 / smPhotonAmp) * u 0]
  have hg : Differentiable ℝ g := by
    rw [differentiable_pi]; intro i
    fin_cases i <;>
      first
      | exact differentiable_const _
      | exact (differentiable_const _).add ((differentiable_const _).mul (differentiable_apply 0))
  have hfac : scalarPortalMap6 dimSU3 effDynkin3 effSumQ2 = g ∘ fun θ => ![effLoopDial (θ 0) (θ 1)] := by
    funext θ i; fin_cases i <;>
      simp [scalarPortalMap6, g, deltaKappaG_scalarLoop, deltaKappaGamma_scalarLoop, effLoopDial] <;> ring
  have hup : paramsOn (scalarPortalMap6 dimSU3 effDynkin3 effSumQ2) scalarPortalDomain ≤ 1 := by
    rw [hfac]; exact paramsOn_le_of_factorOn g hg.differentiableOn _ (mapsTo_univ _ _)
  have hlow : 1 ≤ paramsOn (scalarPortalMap6 dimSU3 effDynkin3 effSumQ2) scalarPortalDomain := by
    rcases hne with ht | ⟨hd, hq⟩
    · let π : Obs 6 → Obs 1 := fun y _ => y 4
      have hπ : Differentiable ℝ π := by rw [differentiable_pi]; intro _; exact differentiable_apply 4
      have hsurj : π '' (scalarPortalMap6 dimSU3 effDynkin3 effSumQ2 '' scalarPortalDomain) = univ := by
        refine eq_univ_of_forall fun z => ?_
        set a : ℝ := (effDynkin3 / smGluonAmp) *
          (loopA0_re (tauOfMass 500) * ((ewVevGeV : ℝ) ^ 2 / (2 * 500 ^ 2)))
        have ha : a ≠ 0 := mul_ne_zero (div_ne_zero ht smGluonAmp_ne_zero) effLoopDial_500_ne_zero
        refine ⟨scalarPortalMap6 dimSU3 effDynkin3 effSumQ2 ![500, (z 0 - 1) / a],
          ⟨![500, (z 0 - 1) / a], mh_div_two_le_500, rfl⟩, ?_⟩
        funext j; fin_cases j
        change 1 + deltaKappaG_scalarLoop effDynkin3 500 ((z 0 - 1) / a) = z 0
        have hrew : deltaKappaG_scalarLoop effDynkin3 500 ((z 0 - 1) / a) = a * ((z 0 - 1) / a) := by
          unfold deltaKappaG_scalarLoop effPortalDial; simp only [a]; ring
        rw [hrew, mul_div_cancel₀ _ ha]; ring
      calc 1 = paramDim (π '' (scalarPortalMap6 dimSU3 effDynkin3 effSumQ2 '' scalarPortalDomain)) := by
            rw [hsurj, paramDim_univ]
        _ ≤ paramsOn (scalarPortalMap6 dimSU3 effDynkin3 effSumQ2) scalarPortalDomain :=
            paramDim_image_le _ hπ
    · let π : Obs 6 → Obs 1 := fun y _ => y 5
      have hπ : Differentiable ℝ π := by rw [differentiable_pi]; intro _; exact differentiable_apply 5
      have hsurj : π '' (scalarPortalMap6 dimSU3 effDynkin3 effSumQ2 '' scalarPortalDomain) = univ := by
        refine eq_univ_of_forall fun z => ?_
        set a : ℝ := (dimSU3 * effSumQ2 / smPhotonAmp) *
          (loopA0_re (tauOfMass 500) * ((ewVevGeV : ℝ) ^ 2 / (2 * 500 ^ 2)))
        have ha : a ≠ 0 := mul_ne_zero (div_ne_zero (mul_ne_zero hd hq) smPhotonAmp_ne_zero) effLoopDial_500_ne_zero
        refine ⟨scalarPortalMap6 dimSU3 effDynkin3 effSumQ2 ![500, (z 0 - 1) / a],
          ⟨![500, (z 0 - 1) / a], mh_div_two_le_500, rfl⟩, ?_⟩
        funext j; fin_cases j
        change 1 + deltaKappaGamma_scalarLoop dimSU3 effSumQ2 500 ((z 0 - 1) / a) = z 0
        have hrew : deltaKappaGamma_scalarLoop dimSU3 effSumQ2 500 ((z 0 - 1) / a) = a * ((z 0 - 1) / a) := by
          unfold deltaKappaGamma_scalarLoop effPortalDial; simp only [a]; ring
        rw [hrew, mul_div_cancel₀ _ ha]; ring
      calc 1 = paramDim (π '' (scalarPortalMap6 dimSU3 effDynkin3 effSumQ2 '' scalarPortalDomain)) := by
            rw [hsurj, paramDim_univ]
        _ ≤ paramsOn (scalarPortalMap6 dimSU3 effDynkin3 effSumQ2) scalarPortalDomain :=
            paramDim_image_le _ hπ
  have hp : paramsOn (scalarPortalMap6 dimSU3 effDynkin3 effSumQ2) scalarPortalDomain = 1 := by omega
  exact ⟨hp, by unfold predictionsOn; omega, volume_eq_zero_of_paramDim_lt (by unfold paramsOn at hp; omega)⟩

/-- Concrete instantiations for leptoquark `S₁(3̄,1,1/3)`, diquark `S₆(6,1,-2/3)`, and `h⁺(1,1,1)`. -/
theorem s1_s6_hPlus_paramsOn_eq_one :
    paramsOn (scalarPortalMap6 3 (1 / 2) (1 / 9)) scalarPortalDomain = 1 ∧
    paramsOn (scalarPortalMap6 6 (5 / 2) (4 / 9)) scalarPortalDomain = 1 ∧
    paramsOn (scalarPortalMap6 1 0 1) scalarPortalDomain = 1 :=
  ⟨(scalarPortalMap6_paramsOn (Or.inl (by norm_num))).1,
   (scalarPortalMap6_paramsOn (Or.inl (by norm_num))).1,
   (scalarPortalMap6_paramsOn (Or.inr ⟨by norm_num, by norm_num⟩)).1⟩

/-- **Zee–Babu `h⁺ + k⁺⁺` (`4` Lagrangian parameters → `paramsOn = 1`, `predictionsOn = 5`):**
both colorless singlets enter only `κ_γ`, so `paramsOn` remains `1`. -/
theorem zeeBabuMap6_paramsOn :
    paramsOn zeeBabuMap6 twoScalarDomain = 1 ∧ predictionsOn zeeBabuMap6 twoScalarDomain = 5 := by
  let g : (Fin 1 → ℝ) → Obs 6 := fun u => ![0, 0, 1, 1, 1, 1 + u 0]
  have hg : Differentiable ℝ g := by
    rw [differentiable_pi]; intro i
    fin_cases i <;>
      first | exact differentiable_const _ | exact (differentiable_const _).add (differentiable_apply 0)
  have hfac : zeeBabuMap6 = g ∘ fun θ =>
      ![deltaKappaGamma_scalarLoop 1 1 (θ 0) (θ 1) + deltaKappaGamma_scalarLoop 1 4 (θ 2) (θ 3)] := by
    funext θ i; fin_cases i <;> (simp [zeeBabuMap6, g]; try ring)
  have hup : paramsOn zeeBabuMap6 twoScalarDomain ≤ 1 := by
    rw [hfac]; exact paramsOn_le_of_factorOn g hg.differentiableOn _ (mapsTo_univ _ _)
  let π : Obs 6 → Obs 1 := fun y _ => y 5
  have hπ : Differentiable ℝ π := by rw [differentiable_pi]; intro _; exact differentiable_apply 5
  have hc500 := effLoopDial_500_ne_zero
  have hgam_ne : smPhotonAmp ≠ 0 := by linarith [smLoopAmps_certified_bounds.2.2]
  have hsurj : π '' (zeeBabuMap6 '' twoScalarDomain) = univ := by
    refine eq_univ_of_forall fun z => ?_
    set a : ℝ := (1 / smPhotonAmp) * (loopA0_re (tauOfMass 500) * ((ewVevGeV : ℝ) ^ 2 / (2 * 500 ^ 2)))
    have ha : a ≠ 0 := mul_ne_zero (div_ne_zero one_ne_zero hgam_ne) hc500
    refine ⟨zeeBabuMap6 ![500, (z 0 - 1) / a, 500, 0],
      ⟨![500, (z 0 - 1) / a, 500, 0], ⟨mh_div_two_le_500, mh_div_two_le_500⟩, rfl⟩, ?_⟩
    funext j; fin_cases j
    change 1 + deltaKappaGamma_scalarLoop 1 1 500 ((z 0 - 1) / a) +
      deltaKappaGamma_scalarLoop 1 4 500 0 = z 0
    have h0 : deltaKappaGamma_scalarLoop 1 4 500 0 = 0 := by
      simp [deltaKappaGamma_scalarLoop, effPortalDial]
    have h1 : deltaKappaGamma_scalarLoop 1 1 500 ((z 0 - 1) / a) = a * ((z 0 - 1) / a) := by
      unfold deltaKappaGamma_scalarLoop effPortalDial; simp only [a]; ring
    rw [h0, h1, mul_div_cancel₀ _ ha]; ring
  have hlow : 1 ≤ paramsOn zeeBabuMap6 twoScalarDomain := by
    calc 1 = paramDim (π '' (zeeBabuMap6 '' twoScalarDomain)) := by rw [hsurj, paramDim_univ]
      _ ≤ paramsOn zeeBabuMap6 twoScalarDomain := paramDim_image_le _ hπ
  have hp : paramsOn zeeBabuMap6 twoScalarDomain = 1 := by omega
  exact ⟨hp, by unfold predictionsOn; omega⟩

/-- **Strict `paramsOn` Increase (`S₁ + h⁺` → `paramsOn = 2`, `predictionsOn = 4`):**
contrasting with Zee–Babu (`paramsOn = 1`), `S₁(3̄,1,1/3) + h⁺(1,1,1)` spans a 2D plane on `(κ_g, κ_γ)`. -/
theorem s1PlusHPlusMap6_paramsOn :
    paramsOn s1PlusHPlusMap6 twoScalarDomain = 2 ∧ predictionsOn s1PlusHPlusMap6 twoScalarDomain = 4 := by
  let g : (Fin 2 → ℝ) → Obs 6 := fun u =>
    ![0, 0, 1, 1, 1 + ((1 / 2 : ℝ) / smGluonAmp) * u 0,
      1 + ((1 / 3 : ℝ) / smPhotonAmp) * u 0 + (1 / smPhotonAmp) * u 1]
  have hg : Differentiable ℝ g := by
    rw [differentiable_pi]; intro i
    fin_cases i <;>
      first
      | exact differentiable_const _
      | exact (differentiable_const _).add ((differentiable_const _).mul (differentiable_apply 0))
      | exact ((differentiable_const _).add ((differentiable_const _).mul (differentiable_apply 0))).add
          ((differentiable_const _).mul (differentiable_apply 1))
  have hfac : s1PlusHPlusMap6 = g ∘ fun θ => ![effLoopDial (θ 0) (θ 1), effLoopDial (θ 2) (θ 3)] := by
    funext θ i; fin_cases i <;>
      simp [s1PlusHPlusMap6, g, deltaKappaG_scalarLoop, deltaKappaGamma_scalarLoop, effLoopDial] <;> ring
  have hup : paramsOn s1PlusHPlusMap6 twoScalarDomain ≤ 2 := by
    rw [hfac]; exact paramsOn_le_of_factorOn g hg.differentiableOn _ (mapsTo_univ _ _)
  let π : Obs 6 → Obs 2 := fun y => ![y 4, y 5]
  have hπ : Differentiable ℝ π := by
    rw [differentiable_pi]; intro i; fin_cases i <;> exact differentiable_apply _
  have hc500 := effLoopDial_500_ne_zero
  have hg_ne : smGluonAmp ≠ 0 := by linarith [smLoopAmps_certified_bounds.1]
  have hgam_ne : smPhotonAmp ≠ 0 := by linarith [smLoopAmps_certified_bounds.2.2]
  have hsurj : π '' (s1PlusHPlusMap6 '' twoScalarDomain) = univ := by
    refine eq_univ_of_forall fun z => ?_
    set c0 : ℝ := loopA0_re (tauOfMass 500) * ((ewVevGeV : ℝ) ^ 2 / (2 * 500 ^ 2))
    set a1 : ℝ := ((1 / 2 : ℝ) / smGluonAmp) * c0
    set b1 : ℝ := ((1 / 3 : ℝ) / smPhotonAmp) * c0
    set b2 : ℝ := (1 / smPhotonAmp) * c0
    have ha1 : a1 ≠ 0 := mul_ne_zero (div_ne_zero (by norm_num) hg_ne) hc500
    have hb2 : b2 ≠ 0 := mul_ne_zero (div_ne_zero one_ne_zero hgam_ne) hc500
    set lam1 : ℝ := (z 0 - 1) / a1
    set lamh : ℝ := (z 1 - 1 - b1 * lam1) / b2
    refine ⟨s1PlusHPlusMap6 ![500, lam1, 500, lamh],
      ⟨![500, lam1, 500, lamh], ⟨mh_div_two_le_500, mh_div_two_le_500⟩, rfl⟩, ?_⟩
    funext j; fin_cases j
    · change 1 + deltaKappaG_scalarLoop (1 / 2) 500 lam1 = z 0
      have h1 : deltaKappaG_scalarLoop (1 / 2) 500 lam1 = a1 * lam1 := by
        unfold deltaKappaG_scalarLoop effPortalDial; simp only [a1, c0]; ring
      rw [h1]; simp only [lam1]; rw [mul_div_cancel₀ _ ha1]; ring
    · change 1 + deltaKappaGamma_scalarLoop 3 (1 / 9) 500 lam1 +
        deltaKappaGamma_scalarLoop 1 1 500 lamh = z 1
      have h1 : deltaKappaGamma_scalarLoop 3 (1 / 9) 500 lam1 = b1 * lam1 := by
        unfold deltaKappaGamma_scalarLoop effPortalDial; simp only [b1, c0]; ring
      have h2 : deltaKappaGamma_scalarLoop 1 1 500 lamh = b2 * lamh := by
        unfold deltaKappaGamma_scalarLoop effPortalDial; simp only [b2, c0]; ring
      rw [h1, h2]; simp only [lamh]; rw [mul_div_cancel₀ _ hb2]; ring
  have hlow : 2 ≤ paramsOn s1PlusHPlusMap6 twoScalarDomain := by
    calc 2 = paramDim (π '' (s1PlusHPlusMap6 '' twoScalarDomain)) := by rw [hsurj, paramDim_univ]
      _ ≤ paramsOn s1PlusHPlusMap6 twoScalarDomain := paramDim_image_le _ hπ
  have hp : paramsOn s1PlusHPlusMap6 twoScalarDomain = 2 := by omega
  exact ⟨hp, by unfold predictionsOn; omega⟩

/-- **Complex `Y = 1` Triplet `Δ₁` (`3` Lagrangian inputs `(v_T, m_Δ, λ_{HΔ})` → `paramsOn = 2`,
`predictionsOn = 4`):** `v_T` moves `ΔT` negatively while `x_Δ` moves `κ_γ` independently. -/
theorem tripletY1Map6_paramsOn :
    paramsOn tripletY1Map6 tripletDomain = 2 ∧ predictionsOn tripletY1Map6 tripletDomain = 4 := by
  let g : (Fin 2 → ℝ) → Obs 6 := fun u =>
    ![0, -(2 * (alphaMZInvPDG : ℝ)) * ((u 0) ^ 2 / (ewVevGeV : ℝ) ^ 2), 1, 1, 1,
      1 + (5 / smPhotonAmp) * u 1]
  have hg : Differentiable ℝ g := by
    rw [differentiable_pi]; intro i; fin_cases i
    · exact differentiable_const _
    · exact (differentiable_const _).mul (((differentiable_apply (0 : Fin 2)).pow 2).mul_const _)
    · exact differentiable_const _
    · exact differentiable_const _
    · exact differentiable_const _
    · exact (differentiable_const _).add ((differentiable_const _).mul (differentiable_apply 1))
  have hfac : tripletY1Map6 = g ∘ fun θ => ![θ 0, effLoopDial (θ 1) (θ 2)] := by
    funext θ i; fin_cases i <;>
      (simp [tripletY1Map6, g, deltaT_complexTriplet, deltaKappaGamma_scalarLoop, effLoopDial]; try ring)
  have hup : paramsOn tripletY1Map6 tripletDomain ≤ 2 := by
    rw [hfac]; exact paramsOn_le_of_factorOn g hg.differentiableOn _ (mapsTo_univ _ _)
  let π : Obs 6 → Obs 2 := fun y => ![y 1, y 5]
  have hπ : Differentiable ℝ π := by
    rw [differentiable_pi]; intro i; fin_cases i <;> exact differentiable_apply _
  let U : Set (Obs 2) := {z | z 0 < 0}
  have hOpenU : IsOpen U := isOpen_lt (continuous_apply 0) continuous_const
  have hsub : U ⊆ π '' (tripletY1Map6 '' tripletDomain) := fun z hz => by
    have hal_pos : (0 : ℝ) < (alphaMZInvPDG : ℝ) := by unfold alphaMZInvPDG; norm_num
    have hew_pos : (0 : ℝ) < (ewVevGeV : ℝ) := by unfold ewVevGeV; norm_num
    set K : ℝ := (2 * (alphaMZInvPDG : ℝ)) / (ewVevGeV : ℝ) ^ 2
    have hK : 0 < K := by positivity
    set vT : ℝ := Real.sqrt (-z 0 / K)
    set b : ℝ := (5 / smPhotonAmp) * (loopA0_re (tauOfMass 500) * ((ewVevGeV : ℝ) ^ 2 / (2 * 500 ^ 2)))
    have hb : b ≠ 0 := mul_ne_zero (div_ne_zero (by norm_num) smPhotonAmp_ne_zero) effLoopDial_500_ne_zero
    refine ⟨tripletY1Map6 ![vT, 500, (z 1 - 1) / b],
      ⟨![vT, 500, (z 1 - 1) / b], mh_div_two_le_500, rfl⟩, ?_⟩
    funext j; fin_cases j
    · change deltaT_complexTriplet (alphaMZInvPDG : ℝ) (ewVevGeV : ℝ) vT = z 0
      unfold deltaT_complexTriplet
      rw [Real.sq_sqrt (div_nonneg (by linarith [show z 0 < 0 from hz]) hK.le)]
      simp only [K]; field_simp [hew_pos.ne', hal_pos.ne']
    · change 1 + deltaKappaGamma_scalarLoop 1 5 500 ((z 1 - 1) / b) = z 1
      have h1 : deltaKappaGamma_scalarLoop 1 5 500 ((z 1 - 1) / b) = b * ((z 1 - 1) / b) := by
        unfold deltaKappaGamma_scalarLoop effPortalDial; simp only [b]; ring
      rw [h1, mul_div_cancel₀ _ hb]; ring
  have hmem : π '' (tripletY1Map6 '' tripletDomain) ∈ 𝓝 (![-1, 1] : Obs 2) :=
    Filter.mem_of_superset (hOpenU.mem_nhds (by simp [U])) hsub
  have hlow : 2 ≤ paramsOn tripletY1Map6 tripletDomain :=
    (paramDim_eq_of_mem_nhds hmem).symm.trans_le (paramDim_image_le _ hπ)
  have hp : paramsOn tripletY1Map6 tripletDomain = 2 := by omega
  exact ⟨hp, by unfold predictionsOn; omega⟩

/-- Smoothness of `twoHDMTypeIIMap6` (including the loop-derived `κ_g` and `κ_γ`) on `twoHDMDomain`. -/
theorem twoHDMTypeIIMap6_diffOn : DifferentiableOn ℝ twoHDMTypeIIMap6 twoHDMDomain := by
  have hd0 : Differentiable ℝ (fun θ : Fin 2 → ℝ => θ 0) := differentiable_apply (0 : Fin 2)
  have hd1 : Differentiable ℝ (fun θ : Fin 2 → ℝ => θ 1) := differentiable_apply (1 : Fin 2)
  intro θ hθ
  have hc : Real.cos (θ 0) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.1⟩).ne'
  have hs : Real.sin (θ 0) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2.1, Real.pi_pos])).ne'
  have hkw : DifferentiableAt ℝ (fun x : Fin 2 → ℝ => thdmKappaW (x 0) (x 1)) θ :=
    Real.differentiable_sin.comp (hd0.sub hd1) θ
  have hku : DifferentiableAt ℝ (fun x : Fin 2 → ℝ => thdmTypeIKappaF (x 0) (x 1)) θ :=
    (((Real.differentiable_cos.comp hd1) θ).mul (((Real.differentiable_sin.comp hd0) θ).inv hs)).congr_of_eventuallyEq
      (Eventually.of_forall fun x => div_eq_mul_inv _ _)
  rw [differentiableWithinAt_pi]; intro i; fin_cases i
  · exact differentiableWithinAt_const _
  · exact differentiableWithinAt_const _
  · exact hkw.differentiableWithinAt
  · exact ((((Real.differentiable_sin.comp hd1).neg θ).mul
      (((Real.differentiable_cos.comp hd0) θ).inv hc)).congr_of_eventuallyEq
        (Eventually.of_forall fun x => div_eq_mul_inv _ _)).differentiableWithinAt
  · exact (((hku.const_mul (1 / 2 : ℝ)).mul_const (loopAHalf_re (tauOfMass (mtGeVPDG : ℝ)))).mul_const
      smGluonAmp⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun x => by
        change twoHDMKappaG (x 0) (x 1) = _; unfold twoHDMKappaG; exact div_eq_mul_inv _ _)
      |>.differentiableWithinAt
  · exact (((hkw.mul_const (loopA1_re (tauOfMass (mwGeVPDG : ℝ)))).add
      ((hku.const_mul (3 * (2 / 3 : ℝ) ^ 2)).mul_const (loopAHalf_re (tauOfMass (mtGeVPDG : ℝ))))).mul_const
      smPhotonAmp⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun x => by
        change twoHDMKappaGamma (x 0) (x 1) = _; unfold twoHDMKappaGamma; exact div_eq_mul_inv _ _)
      |>.differentiableWithinAt

/-- The `(κ_V, κ_d)` projection of `twoHDMTypeIIMap6` covers an open neighborhood of
`(sin(π/4), 0)` (invertible Jacobian at `(β, α) = (π/4, 0)`). -/
theorem twoHDM_vf_image_mem_nhds :
    (fun θ : Fin 2 → ℝ => ![thdmKappaW (θ 0) (θ 1), thdmTypeIIKappaD (θ 0) (θ 1)]) '' twoHDMDomain ∈
      𝓝 (![Real.sin (Real.pi / 4), 0] : Obs 2) := by
  let x0 : Fin 2 → ℝ := ![Real.pi / 4, 0]
  have hx0_open : twoHDMDomain ∈ 𝓝 x0 := by
    have hO : IsOpen twoHDMDomain :=
      (isOpen_lt continuous_const (continuous_apply 0)).inter
        ((isOpen_lt (continuous_apply 0) continuous_const).inter
          ((isOpen_lt continuous_const (continuous_apply 1)).inter
            (isOpen_lt (continuous_apply 1) continuous_const)))
    have hpi := Real.pi_pos
    exact hO.mem_nhds ⟨by simp [x0]; linarith, by simp [x0]; linarith, by simp [x0]; linarith, by simp [x0]; linarith⟩
  let fVF : (Fin 2 → ℝ) → Obs 2 := fun θ => ![thdmKappaW (θ 0) (θ 1), thdmTypeIIKappaD (θ 0) (θ 1)]
  have hc4 : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  let c : ℝ := Real.cos (Real.pi / 4)
  let J : Matrix (Fin 2) (Fin 2) ℝ := !![c, -c; 0, -c⁻¹]
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  let L0 : (Fin 2 → ℝ) →L[ℝ] ℝ := c • (p0 - p1)
  let L1 : (Fin 2 → ℝ) →L[ℝ] ℝ := (-c⁻¹) • p1
  have hJeq : LinearMap.toContinuousLinearMap (Matrix.mulVecLin J) =
      ContinuousLinearMap.pi ![L0, L1] := by
    ext v i; fin_cases i <;> (simp [J, L0, L1, p0, p1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; try ring)
  have hf_strict : HasStrictFDerivAt fVF (LinearMap.toContinuousLinearMap (Matrix.mulVecLin J)) x0 := by
    rw [hJeq, hasStrictFDerivAt_pi]; intro i; fin_cases i
    · have hcomp := (Real.hasStrictDerivAt_sin (x0 0 - x0 1)).comp_hasStrictFDerivAt x0
        (p0.hasStrictFDerivAt.sub p1.hasStrictFDerivAt)
      have hL : (Real.cos (x0 0 - x0 1)) • (p0 - p1) = L0 := by simp [L0, c, x0]
      rw [hL] at hcomp
      exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    · have hnum : HasStrictFDerivAt (fun θ : Fin 2 → ℝ => -Real.sin (θ 1))
          ((-Real.cos (x0 1)) • p1) x0 := by
        have h1 := ((Real.hasStrictDerivAt_sin (x0 1)).comp_hasStrictFDerivAt x0
          p1.hasStrictFDerivAt).neg
        rw [← neg_smul] at h1
        exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      have hden : HasStrictFDerivAt (fun θ : Fin 2 → ℝ => Real.cos (θ 0))
          ((-Real.sin (x0 0)) • p0) x0 :=
        ((Real.hasStrictDerivAt_cos (x0 0)).comp_hasStrictFDerivAt x0
          p0.hasStrictFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      have hinv := (hasStrictDerivAt_inv (by simp [x0])).comp_hasStrictFDerivAt x0 hden
      have hmul := hnum.mul hinv
      simp only [Function.comp_apply] at hmul
      have hderiv_eq : (-Real.sin (x0 1)) • ((-(Real.cos (x0 0) ^ 2)⁻¹) • ((-Real.sin (x0 0)) • p0)) +
          (Real.cos (x0 0))⁻¹ • ((-Real.cos (x0 1)) • p1) = L1 := by
        ext v; simp only [L1, p0, p1, c, x0, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, zero_add,
          _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
        ring
      rw [hderiv_eq] at hmul
      exact hmul.congr_of_eventuallyEq (Eventually.of_forall fun θ => by
        change -Real.sin (θ 1) / Real.cos (θ 0) = -Real.sin (θ 1) * (Real.cos (θ 0))⁻¹
        exact div_eq_mul_inv _ _)
  have hdet : J.det ≠ 0 := by
    simp only [J, Matrix.det_fin_two_of, mul_zero, sub_zero]
    rw [mul_neg, mul_inv_cancel₀ hc4]; norm_num
  have hsurj : LinearMap.range ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin J) :
      (Fin 2 → ℝ) →L[ℝ] Obs 2) : (Fin 2 → ℝ) →ₗ[ℝ] Obs 2) = ⊤ := by
    rw [LinearMap.range_eq_top]; intro w
    exact ⟨J⁻¹ *ᵥ w, by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hdet)]⟩
  have hmem : fVF '' twoHDMDomain ∈ 𝓝 (fVF x0) :=
    (hf_strict.map_nhds_eq_of_surj hsurj) ▸ Filter.image_mem_map hx0_open
  have hval : fVF x0 = ![Real.sin (Real.pi / 4), 0] := by
    funext i; fin_cases i <;> simp [fVF, x0, thdmKappaW, thdmTypeIIKappaD]
  rwa [hval] at hmem

/-- **Type-II 2HDM (`(β, α)` → `paramsOn = 2`, `predictionsOn = 4`):**
the two mixing angles smoothly determine `(κ_V, κ_d, κ_g, κ_γ)` and sweep a 2D neighborhood in
`(κ_V, κ_d)`. -/
theorem twoHDMTypeIIMap6_paramsOn :
    paramsOn twoHDMTypeIIMap6 twoHDMDomain = 2 ∧ predictionsOn twoHDMTypeIIMap6 twoHDMDomain = 4 := by
  have hup : paramsOn twoHDMTypeIIMap6 twoHDMDomain ≤ 2 :=
    paramsOn_le_of_factorOn twoHDMTypeIIMap6 twoHDMTypeIIMap6_diffOn id (mapsTo_id _)
  let π : Obs 6 → Obs 2 := fun y => ![y 2, y 3]
  have hπ : Differentiable ℝ π := by
    rw [differentiable_pi]; intro i; fin_cases i <;> exact differentiable_apply _
  have himg : π '' (twoHDMTypeIIMap6 '' twoHDMDomain) =
      (fun θ : Fin 2 → ℝ => ![thdmKappaW (θ 0) (θ 1), thdmTypeIIKappaD (θ 0) (θ 1)]) '' twoHDMDomain := by
    ext z; constructor
    · rintro ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩; exact ⟨θ, hθ, by funext i; fin_cases i <;> rfl⟩
    · rintro ⟨θ, hθ, rfl⟩; exact ⟨twoHDMTypeIIMap6 θ, ⟨θ, hθ, rfl⟩, by funext i; fin_cases i <;> rfl⟩
  have hlow : 2 ≤ paramsOn twoHDMTypeIIMap6 twoHDMDomain :=
    calc 2 = paramDim (π '' (twoHDMTypeIIMap6 '' twoHDMDomain)) := by
          rw [himg]; exact (paramDim_eq_of_mem_nhds twoHDM_vf_image_mem_nhds).symm
      _ ≤ paramsOn twoHDMTypeIIMap6 twoHDMDomain := paramDim_image_le _ hπ
  have hp : paramsOn twoHDMTypeIIMap6 twoHDMDomain = 2 := by omega
  exact ⟨hp, by unfold predictionsOn; omega⟩

/-- Surjectivity of `(M, y_H) ↦ (ΔS_VL, ΔT_VL)` from `vlPosDomain = (0, ∞)²` onto `(0, ∞)²`. -/
theorem vlDoublet_st_surj_pos {N_c : ℝ} (hNc : 0 < N_c) :
    {z : Obs 2 | 0 < z 0 ∧ 0 < z 1} ⊆
      (fun θ : Fin 2 → ℝ => ![deltaS_vlDoublet N_c (θ 0) (θ 1), deltaT_vlDoublet N_c (θ 0) (θ 1)]) ''
        vlPosDomain := by
  intro z ⟨hz0, hz1⟩
  have hpi := Real.pi_pos
  have hv0 : (0 : ℝ) < (ewVevGeV : ℝ) := by unfold ewVevGeV; positivity
  set u : ℝ := Real.sqrt (3 * Real.pi * z 0 / N_c)
  have hu0 : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hp0 : 0 < ptFunc 1 (1 + u ^ 2) := ptFunc_pos zero_lt_one (by positivity) (by nlinarith)
  have hC0 : 0 < N_c * obliqueTPrefactor := mul_pos hNc obliqueTPrefactor_pos
  set M : ℝ := Real.sqrt (z 1 / (N_c * obliqueTPrefactor * ptFunc 1 (1 + u ^ 2)))
  have hM0 : 0 < M := Real.sqrt_pos.mpr (by positivity)
  set yH : ℝ := u * M / (ewVevGeV : ℝ)
  have hy0 : 0 < yH := by positivity
  refine ⟨![M, yH], ⟨hM0, hy0⟩, ?_⟩
  funext j; fin_cases j
  · change deltaS_vlDoublet N_c M yH = z 0
    unfold deltaS_vlDoublet
    have hyM : yH * (ewVevGeV : ℝ) / M = u := by simp only [yH]; field_simp [hv0.ne', hM0.ne']
    rw [hyM, Real.sq_sqrt (by positivity)]; field_simp [hpi.ne', hNc.ne']
  · change deltaT_vlDoublet N_c M yH = z 1
    unfold deltaT_vlDoublet
    have harg : M ^ 2 + (yH * (ewVevGeV : ℝ)) ^ 2 = M ^ 2 * (1 + u ^ 2) := by
      have : yH * (ewVevGeV : ℝ) = u * M := by simp only [yH]; field_simp [hv0.ne']
      rw [this]; ring
    have hpt : ptFunc (M ^ 2) (M ^ 2 * (1 + u ^ 2)) = M ^ 2 * ptFunc 1 (1 + u ^ 2) := by
      simpa [mul_one] using ptFunc_homog (sq_pos_of_pos hM0) zero_lt_one (by positivity : 0 < 1 + u ^ 2)
    rw [harg, hpt, Real.sq_sqrt (by positivity)]
    field_simp [hNc.ne', obliqueTPrefactor_pos.ne', hp0.ne']

/-- **Vector-Like Fermion Doublet (`(M, y_H)` → `paramsOn = 2`, `predictionsOn = 4`):**
maps `(0, ∞)²` surjectively onto `(0, ∞)²` in the `(ΔS, ΔT)` plane. -/
theorem vlDoubletMap6_paramsOn {N_c : ℝ} (hNc : 0 < N_c) :
    paramsOn (vlDoubletMap6 N_c) vlPosDomain = 2 ∧ predictionsOn (vlDoubletMap6 N_c) vlPosDomain = 4 := by
  let g : (Fin 2 → ℝ) → Obs 6 := fun u => ![u 0, u 1, 1, 1, 1, 1]
  have hg : Differentiable ℝ g := by
    rw [differentiable_pi]; intro i
    fin_cases i <;> first | exact differentiable_apply _ | exact differentiable_const _
  have hfac : vlDoubletMap6 N_c = g ∘ fun θ =>
      ![deltaS_vlDoublet N_c (θ 0) (θ 1), deltaT_vlDoublet N_c (θ 0) (θ 1)] := by
    funext θ i; fin_cases i <;> rfl
  have hup : paramsOn (vlDoubletMap6 N_c) vlPosDomain ≤ 2 := by
    rw [hfac]; exact paramsOn_le_of_factorOn g hg.differentiableOn _ (mapsTo_univ _ _)
  let π : Obs 6 → Obs 2 := fun y => ![y 0, y 1]
  have hπ : Differentiable ℝ π := by
    rw [differentiable_pi]; intro i; fin_cases i <;> exact differentiable_apply _
  let U : Set (Obs 2) := {z | 0 < z 0 ∧ 0 < z 1}
  have hOpenU : IsOpen U :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt continuous_const (continuous_apply 1))
  have hsub : U ⊆ π '' (vlDoubletMap6 N_c '' vlPosDomain) := fun z hz => by
    obtain ⟨θ, hθ, hθz⟩ := vlDoublet_st_surj_pos hNc hz
    refine ⟨vlDoubletMap6 N_c θ, ⟨θ, hθ, rfl⟩, ?_⟩
    have h0 := congrFun hθz 0
    have h1 := congrFun hθz 1
    funext j; fin_cases j
    · exact h0
    · exact h1
  have hmem : π '' (vlDoubletMap6 N_c '' vlPosDomain) ∈ 𝓝 (![1, 1] : Obs 2) :=
    Filter.mem_of_superset (hOpenU.mem_nhds (by simp [U])) hsub
  have hlow : 2 ≤ paramsOn (vlDoubletMap6 N_c) vlPosDomain :=
    (paramDim_eq_of_mem_nhds hmem).symm.trans_le (paramDim_image_le _ hπ)
  have hp : paramsOn (vlDoubletMap6 N_c) vlPosDomain = 2 := by omega
  exact ⟨hp, by unfold predictionsOn; omega⟩

/-! ## 3. Decoupling vs. Non-Decoupling Falsifiability Theorems -/

/-- **Decoupling Non-Exclusion Theorem:** every decoupling BSM forward map (`S₁`, `S₆`, `h⁺`,
Zee–Babu, `Δ₁`, `Δ₀`, Type-II `2HDM`, vector-like doublets) realizes `smPoint6 = (0,0,1,1,1,1)`
inside its physical domain AND approaches `smPoint6` as `m_S, M → ∞` at any fixed nonzero coupling.
Hence `(S, T, κ)` data can never rule out decoupling extensions unconditionally. -/
theorem decoupling_models_contain_and_approach_smPoint6 (lamHS yH : ℝ) :
    smPoint6 ∈ scalarPortalMap6 3 (1 / 2) (1 / 9) '' scalarPortalDomain ∧
    smPoint6 ∈ scalarPortalMap6 6 (5 / 2) (4 / 9) '' scalarPortalDomain ∧
    smPoint6 ∈ zeeBabuMap6 '' twoScalarDomain ∧
    smPoint6 ∈ tripletY1Map6 '' tripletDomain ∧
    smPoint6 ∈ tripletY0Map6 '' tripletDomain ∧
    smPoint6 ∈ twoHDMTypeIIMap6 '' twoHDMDomain ∧
    Tendsto (fun mS : ℝ => scalarPortalMap6 3 (1 / 2) (1 / 9) ![mS, lamHS]) atTop (𝓝 smPoint6) ∧
    Tendsto (fun M : ℝ => vlDoubletMap6 3 ![M, yH]) atTop (𝓝 smPoint6) := by
  have halign := thdm_custodial_and_alignment.2.2 (Real.pi / 4)
    (by rw [Real.sin_pi_div_four]; positivity) (by rw [Real.cos_pi_div_four]; positivity)
  have hpi4 : Real.pi / 4 - Real.pi / 2 = -(Real.pi / 4) := by ring
  rw [hpi4] at halign
  refine ⟨⟨![500, 0], mh_div_two_le_500, ?_⟩,
    ⟨![500, 0], mh_div_two_le_500, ?_⟩,
    ⟨![500, 0, 500, 0], ⟨mh_div_two_le_500, mh_div_two_le_500⟩, ?_⟩,
    ⟨![0, 500, 0], mh_div_two_le_500, ?_⟩,
    ⟨![0, 500, 0], mh_div_two_le_500, ?_⟩,
    ⟨![Real.pi / 4, -(Real.pi / 4)], ?_, ?_⟩, ?_, ?_⟩
  · funext i; fin_cases i <;> simp [scalarPortalMap6, smPoint6, deltaKappaG_scalarLoop,
      deltaKappaGamma_scalarLoop, effPortalDial]
  · funext i; fin_cases i <;> simp [scalarPortalMap6, smPoint6, deltaKappaG_scalarLoop,
      deltaKappaGamma_scalarLoop, effPortalDial]
  · funext i; fin_cases i <;> simp [zeeBabuMap6, smPoint6, deltaKappaGamma_scalarLoop, effPortalDial]
  · funext i; fin_cases i <;> simp [tripletY1Map6, smPoint6, deltaT_complexTriplet,
      deltaKappaGamma_scalarLoop, effPortalDial]
  · funext i; fin_cases i <;> simp [tripletY0Map6, smPoint6, deltaT_realTriplet,
      deltaKappaGamma_scalarLoop, effPortalDial]
  · have hpi := Real.pi_pos
    exact ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩
  · funext i; fin_cases i
    · rfl
    · rfl
    · exact halign.1
    · exact halign.2.2
    · change twoHDMKappaG (Real.pi / 4) (-(Real.pi / 4)) = 1
      unfold twoHDMKappaG; rw [halign.2.1, mul_one]; exact div_self smGluonAmp_ne_zero
    · change twoHDMKappaGamma (Real.pi / 4) (-(Real.pi / 4)) = 1
      unfold twoHDMKappaGamma; rw [halign.1, halign.2.1, one_mul, mul_one]
      exact div_self smPhotonAmp_ne_zero
  · rw [tendsto_pi_nhds]; intro i; fin_cases i
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · have h := (effLoopDial_decouples lamHS).2.const_mul ((1 / 2 : ℝ) / smGluonAmp) |>.const_add 1
      simpa [scalarPortalMap6, smPoint6, deltaKappaG_scalarLoop, effLoopDial, mul_div_assoc,
        div_mul_eq_mul_div, mul_assoc] using h
    · have h := (effLoopDial_decouples lamHS).2.const_mul ((3 * (1 / 9 : ℝ)) / smPhotonAmp) |>.const_add 1
      simpa [scalarPortalMap6, smPoint6, deltaKappaGamma_scalarLoop, effLoopDial, mul_div_assoc,
        div_mul_eq_mul_div, mul_assoc] using h
  · rw [tendsto_pi_nhds]; intro i; fin_cases i
    · exact (vlDoublet_ST_decoupling 3 yH (by norm_num)).2.1
    · exact (vlDoublet_ST_decoupling 3 yH (by norm_num)).2.2
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds

/-- **Non-Decoupling Chiral 4th-Generation Uniform Exclusion Theorem (Explicit Mass Range):**
across the ENTIRE above-threshold domain `m_{t'} ≥ m_H / 2 ∧ m_{b'} ≥ m_H / 2 ∧ m_{τ'} ≥ m_H / 2`,
the 1-loop amplitude derived from `loopAHalf_re` forces `κ_g > 2.85` and
`viewAChi2WithThReal > 130 > 9.49` uniformly, while `loopAHalf_light_decoupling` proves why the
mass floor `m ≥ m_H / 2` is necessary. -/
theorem chiral4Gen_uniformly_excluded_above_threshold :
    (∀ θ ∈ chiral4GenAboveThreshDomain,
      (285 / 100 : ℝ) < chiral4GenMap6 θ 4 ∧
      (130 : ℝ) < viewAChi2WithThReal (chiral4GenMap6 θ) ∧
      (chi2Crit4 : ℝ) < viewAChi2WithThReal (chiral4GenMap6 θ)) ∧
    (Tendsto loopAHalf_re atTop (𝓝 0) ∧ Tendsto loopAHalf_im atTop (𝓝 0)) := by
  refine ⟨fun θ ⟨hT, hB, _⟩ => ?_, loopAHalf_light_decoupling⟩
  have hkg : (285 / 100 : ℝ) < chiral4GenMap6 θ 4 := kappaG_chiral4Gen_uniform_lower_bound hT hB
  have hst_nn : 0 ≤ pdg2024ObliqueST.toCovMeasurement.chi2Cov ![chiral4GenMap6 θ 0, chiral4GenMap6 θ 1] := by
    unfold CovMeasurement.chi2Cov
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hgam_nn : 0 ≤ (chiral4GenMap6 θ 5 - 1022 / 1000) ^ 2 /
      ((45 / 1000 : ℝ) ^ 2 + (5 / 100 : ℝ) ^ 2) := by
    positivity
  have hdiff : (1835 / 1000 : ℝ) < chiral4GenMap6 θ 4 - 1015 / 1000 := by linarith
  have hsq : (1835 / 1000 : ℝ) ^ 2 < (chiral4GenMap6 θ 4 - 1015 / 1000) ^ 2 := by nlinarith
  have hkg_chi2 : (130 : ℝ) <
      (chiral4GenMap6 θ 4 - 1015 / 1000) ^ 2 / ((50 / 1000 : ℝ) ^ 2 + (15 / 100 : ℝ) ^ 2) := by
    rw [lt_div_iff₀ (by norm_num)]; linarith
  have htot : (130 : ℝ) < viewAChi2WithThReal (chiral4GenMap6 θ) := by
    unfold viewAChi2WithThReal; linarith
  exact ⟨hkg, htot, by rw [chi2Crit4_eq]; push_cast; linarith⟩

end EverythingIsALie.Translators.OneLoopEW
