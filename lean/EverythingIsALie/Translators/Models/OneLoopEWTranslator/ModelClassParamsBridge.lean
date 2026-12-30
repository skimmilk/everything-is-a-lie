/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Translators.Models.OneLoopEWTranslator.ParamsOnAndFalsifiability

/-!
# Model-Class Forward Maps and Exact `paramsOn` Bridge Across All 42 Scored Models

Completes the output-side `paramsOn` dimension proofs for every electroweak/Higgs model class
occurring among the `42` Higgs-bearing models of `MultiGroupOccamMenu.sm3ExtendedModels` and
proves that the algorithmic counting budget `BSMLoopDialBudget.effectiveEWOutputDials` equals the
exact `EverythingIsALie.Parameters.paramsOn` of each model class's `Obs 6` forward map:

1. **Real `Y = 0` Triplet `Δ₀` (`paramsOn = 2`, `predictionsOn = 4`):** `tripletY0Map6_paramsOn`.
2. **Combined Vector-Like Doublet + Extended Scalar Forward Maps (`N_c ∈ {1, 3}`):**
   - `vlPlus2HDMMap6` (`VL + 2HDM`): `paramsOn = 4`, `predictionsOn = 2`;
   - `vlPlusTripletY0Map6` (`VL + Δ₀`): `paramsOn = 3`, `predictionsOn = 3` (since `VL` already
     spans `(ΔS, ΔT)` while `Δ₀` adds the independent `κ_γ` direction);
   - `vlPlusTripletY1Map6` (`VL + Δ₁`): `paramsOn = 3`, `predictionsOn = 3`;
   - `vlPlusZeeBabuMap6` (`VL + h⁺ + k⁺⁺`): `paramsOn = 3`, `predictionsOn = 3`;
   - `vlPlusScalarPortalMap6` (`VL + S₁` and `VL + S₆`): `paramsOn = 3`, `predictionsOn = 3`.
3. **Combined Decoupling Witnesses (`decoupling_combined_vl_models_approach_smPoint6`):**
   proves that every combined VL + scalar forward map approaches `smPoint6 = (0, 0, 1, 1, 1, 1)`
   in its decoupling limit (`M → ∞`, scalar portal/VEV decoupled, 2HDM alignment).
4. **Universal 42-Model Bridge (`sm48_effectiveEWOutputDials_eq_paramsOn`):**
   classifies every Higgs-bearing model in `sm3ExtendedModels` purely from its extracted
   `BSMEWContent` invariants into `OneLoopModelClass` and proves that
   `c.dialBudget.effectiveEWOutputDials = cls.exactParamsOn` for all `42` scored models.
-/

open MeasureTheory Set Filter Topology Matrix
open EverythingIsALie.Data EverythingIsALie.Likelihood EverythingIsALie.Parameters EverythingIsALie.Occam

namespace EverythingIsALie.Translators.OneLoopEW

/-! ## 1. Real `Y = 0` Triplet `Δ₀` and Combined VL + Scalar Forward Maps -/

private lemma effLoopDial_500_ne_zero' :
    loopA0_re (tauOfMass 500) * ((ewVevGeV : ℝ) ^ 2 / (2 * 500 ^ 2)) ≠ 0 := by
  have hτ0 : 0 < tauOfMass 500 := by unfold tauOfMass mhGeVPDG; positivity
  have hτ1 : tauOfMass 500 ≤ 1 := by unfold tauOfMass mhGeVPDG; norm_num
  have hA0 : 0 < loopA0_re (tauOfMass 500) := by linarith [(loopA0_re_bounds hτ0 hτ1).1]
  have hv : 0 < (ewVevGeV : ℝ) ^ 2 / (2 * 500 ^ 2) := by unfold ewVevGeV; positivity
  exact (mul_pos hA0 hv).ne'

private lemma smGluonAmp_ne_zero' : smGluonAmp ≠ 0 := by linarith [smLoopAmps_certified_bounds.1]
private lemma smPhotonAmp_ne_zero' : smPhotonAmp ≠ 0 := by linarith [smLoopAmps_certified_bounds.2.2]
private lemma mh_div_two_le_500' : (mhGeVPDG : ℝ) / 2 ≤ 500 := by unfold mhGeVPDG; norm_num

/-- **Real `Y = 0` Triplet `Δ₀` (`3` Lagrangian inputs `(v_T, m_Δ, λ_{HΔ})` → `paramsOn = 2`,
`predictionsOn = 4`):** `v_T` moves `ΔT` positively while `x_Δ` moves `κ_γ` independently. -/
theorem tripletY0Map6_paramsOn :
    paramsOn tripletY0Map6 tripletDomain = 2 ∧ predictionsOn tripletY0Map6 tripletDomain = 4 := by
  let g : (Fin 2 → ℝ) → Obs 6 := fun u =>
    ![0, (4 * (alphaMZInvPDG : ℝ)) * ((u 0) ^ 2 / (ewVevGeV : ℝ) ^ 2), 1, 1, 1,
      1 + (1 / smPhotonAmp) * u 1]
  have hg : Differentiable ℝ g := by
    rw [differentiable_pi]; intro i; fin_cases i
    · exact differentiable_const _
    · exact (differentiable_const _).mul (((differentiable_apply (0 : Fin 2)).pow 2).mul_const _)
    · exact differentiable_const _
    · exact differentiable_const _
    · exact differentiable_const _
    · exact (differentiable_const _).add ((differentiable_const _).mul (differentiable_apply 1))
  have hfac : tripletY0Map6 = g ∘ fun θ => ![θ 0, effLoopDial (θ 1) (θ 2)] := by
    funext θ i; fin_cases i <;>
      (simp [tripletY0Map6, g, deltaT_realTriplet, deltaKappaGamma_scalarLoop, effLoopDial]; try ring)
  have hup : paramsOn tripletY0Map6 tripletDomain ≤ 2 := by
    rw [hfac]; exact paramsOn_le_of_factorOn g hg.differentiableOn _ (mapsTo_univ _ _)
  let π : Obs 6 → Obs 2 := fun y => ![y 1, y 5]
  have hπ : Differentiable ℝ π := by
    rw [differentiable_pi]; intro i; fin_cases i <;> exact differentiable_apply _
  let U : Set (Obs 2) := {z | 0 < z 0}
  have hOpenU : IsOpen U := isOpen_lt continuous_const (continuous_apply 0)
  have hsub : U ⊆ π '' (tripletY0Map6 '' tripletDomain) := fun z hz => by
    have hal_pos : (0 : ℝ) < (alphaMZInvPDG : ℝ) := by unfold alphaMZInvPDG; norm_num
    have hew_pos : (0 : ℝ) < (ewVevGeV : ℝ) := by unfold ewVevGeV; norm_num
    set K : ℝ := (4 * (alphaMZInvPDG : ℝ)) / (ewVevGeV : ℝ) ^ 2
    have hK : 0 < K := by positivity
    set vT : ℝ := Real.sqrt (z 0 / K)
    set b : ℝ := (1 / smPhotonAmp) * (loopA0_re (tauOfMass 500) * ((ewVevGeV : ℝ) ^ 2 / (2 * 500 ^ 2)))
    have hb : b ≠ 0 := mul_ne_zero (div_ne_zero one_ne_zero smPhotonAmp_ne_zero') effLoopDial_500_ne_zero'
    refine ⟨tripletY0Map6 ![vT, 500, (z 1 - 1) / b],
      ⟨![vT, 500, (z 1 - 1) / b], mh_div_two_le_500', rfl⟩, ?_⟩
    funext j; fin_cases j
    · change deltaT_realTriplet (alphaMZInvPDG : ℝ) (ewVevGeV : ℝ) vT = z 0
      unfold deltaT_realTriplet
      rw [Real.sq_sqrt (div_nonneg (le_of_lt (show 0 < z 0 from hz)) hK.le)]
      simp only [K]; field_simp [hew_pos.ne', hal_pos.ne']
    · change 1 + deltaKappaGamma_scalarLoop 1 1 500 ((z 1 - 1) / b) = z 1
      have h1 : deltaKappaGamma_scalarLoop 1 1 500 ((z 1 - 1) / b) = b * ((z 1 - 1) / b) := by
        unfold deltaKappaGamma_scalarLoop effPortalDial; simp only [b]; ring
      rw [h1, mul_div_cancel₀ _ hb]; ring
  have hmem : π '' (tripletY0Map6 '' tripletDomain) ∈ 𝓝 (![1, 1] : Obs 2) :=
    Filter.mem_of_superset (hOpenU.mem_nhds (by simp [U])) hsub
  have hlow : 2 ≤ paramsOn tripletY0Map6 tripletDomain :=
    (paramDim_eq_of_mem_nhds hmem).symm.trans_le (paramDim_image_le _ hπ)
  have hp : paramsOn tripletY0Map6 tripletDomain = 2 := by omega
  exact ⟨hp, by unfold predictionsOn; omega⟩

/-- Physical parameter domains for combined vector-like fermion doublet + extended scalar models. -/
def vlPlus2HDMDomain : Set (Fin 4 → ℝ) :=
  {θ | 0 < θ 0 ∧ 0 < θ 1 ∧ 0 < θ 2 ∧ θ 2 < Real.pi / 2 ∧ -Real.pi / 2 < θ 3 ∧ θ 3 < Real.pi / 2}
def vlPlusTripletDomain : Set (Fin 5 → ℝ) :=
  {θ | 0 < θ 0 ∧ 0 < θ 1 ∧ (mhGeVPDG : ℝ) / 2 ≤ θ 3}
def vlPlusTwoScalarDomain : Set (Fin 6 → ℝ) :=
  {θ | 0 < θ 0 ∧ 0 < θ 1 ∧ (mhGeVPDG : ℝ) / 2 ≤ θ 2 ∧ (mhGeVPDG : ℝ) / 2 ≤ θ 4}
def vlPlusScalarDomain : Set (Fin 4 → ℝ) :=
  {θ | 0 < θ 0 ∧ 0 < θ 1 ∧ (mhGeVPDG : ℝ) / 2 ≤ θ 2}

/-- Combined vector-like fermion doublet (`N_c`) + heavy-degenerate Type-II 2HDM forward map
(`θ = ![M, y_H, β, α]`). -/
noncomputable def vlPlus2HDMMap6 (N_c : ℝ) (θ : Fin 4 → ℝ) : Obs 6 :=
  ![deltaS_vlDoublet N_c (θ 0) (θ 1), deltaT_vlDoublet N_c (θ 0) (θ 1),
    thdmKappaW (θ 2) (θ 3), thdmTypeIIKappaD (θ 2) (θ 3),
    twoHDMKappaG (θ 2) (θ 3), twoHDMKappaGamma (θ 2) (θ 3)]

/-- Combined vector-like fermion doublet (`N_c`) + real `Y = 0` scalar triplet `Δ₀` forward map
(`θ = ![M, y_H, v_T, m_Δ, λ_{HΔ}]`). -/
noncomputable def vlPlusTripletY0Map6 (N_c : ℝ) (θ : Fin 5 → ℝ) : Obs 6 :=
  ![deltaS_vlDoublet N_c (θ 0) (θ 1),
    deltaT_vlDoublet N_c (θ 0) (θ 1) + deltaT_realTriplet (alphaMZInvPDG : ℝ) (ewVevGeV : ℝ) (θ 2),
    1, 1, 1, 1 + deltaKappaGamma_scalarLoop 1 1 (θ 3) (θ 4)]

/-- Combined vector-like fermion doublet (`N_c`) + complex `Y = 1` scalar triplet `Δ₁` forward map
(`θ = ![M, y_H, v_T, m_Δ, λ_{HΔ}]`). -/
noncomputable def vlPlusTripletY1Map6 (N_c : ℝ) (θ : Fin 5 → ℝ) : Obs 6 :=
  ![deltaS_vlDoublet N_c (θ 0) (θ 1),
    deltaT_vlDoublet N_c (θ 0) (θ 1) + deltaT_complexTriplet (alphaMZInvPDG : ℝ) (ewVevGeV : ℝ) (θ 2),
    1, 1, 1, 1 + deltaKappaGamma_scalarLoop 1 5 (θ 3) (θ 4)]

/-- Combined vector-like fermion doublet (`N_c`) + Zee–Babu pair `h⁺ + k⁺⁺` forward map
(`θ = ![M, y_H, m_h, λ_h, m_k, λ_k]`). -/
noncomputable def vlPlusZeeBabuMap6 (N_c : ℝ) (θ : Fin 6 → ℝ) : Obs 6 :=
  ![deltaS_vlDoublet N_c (θ 0) (θ 1), deltaT_vlDoublet N_c (θ 0) (θ 1), 1, 1, 1,
    1 + deltaKappaGamma_scalarLoop 1 1 (θ 2) (θ 3) + deltaKappaGamma_scalarLoop 1 4 (θ 4) (θ 5)]

/-- Combined vector-like fermion doublet (`N_c`) + colored scalar portal (`S₁` or `S₆`) forward map
(`θ = ![M, y_H, m_S, λ_{HS}]`). -/
noncomputable def vlPlusScalarPortalMap6 (N_c dimSU3 effDynkin3 effSumQ2 : ℝ) (θ : Fin 4 → ℝ) : Obs 6 :=
  ![deltaS_vlDoublet N_c (θ 0) (θ 1), deltaT_vlDoublet N_c (θ 0) (θ 1), 1, 1,
    1 + deltaKappaG_scalarLoop effDynkin3 (θ 2) (θ 3),
    1 + deltaKappaGamma_scalarLoop dimSU3 effSumQ2 (θ 2) (θ 3)]

/-! ## 2. Output-Side `paramsOn` Proofs for All Combined VL + Scalar Model Classes -/

/-- **Combined VL Doublet + Type-II 2HDM (`paramsOn = 4`, `predictionsOn = 2`):**
`(M, y_H)` spans `(ΔS, ΔT)` while `(β, α)` independently spans `(κ_V, κ_d)` and smoothly
determines `(κ_g, κ_γ)`. -/
theorem vlPlus2HDMMap6_paramsOn {N_c : ℝ} (hNc : 0 < N_c) :
    paramsOn (vlPlus2HDMMap6 N_c) vlPlus2HDMDomain = 4 ∧
    predictionsOn (vlPlus2HDMMap6 N_c) vlPlus2HDMDomain = 2 := by
  let g : (Fin 4 → ℝ) → Obs 6 := fun u =>
    ![u 0, u 1, thdmKappaW (u 2) (u 3), thdmTypeIIKappaD (u 2) (u 3),
      twoHDMKappaG (u 2) (u 3), twoHDMKappaGamma (u 2) (u 3)]
  let Dg : Set (Fin 4 → ℝ) := {u | ![u 2, u 3] ∈ twoHDMDomain}
  have hg : DifferentiableOn ℝ g Dg := by
    let p23 : (Fin 4 → ℝ) → (Fin 2 → ℝ) := fun u => ![u 2, u 3]
    have hp23 : Differentiable ℝ p23 := by
      rw [differentiable_pi]; intro j; fin_cases j <;> exact differentiable_apply _
    intro u hu
    have hcomp : DifferentiableWithinAt ℝ (twoHDMTypeIIMap6 ∘ p23) Dg u :=
      (twoHDMTypeIIMap6_diffOn (p23 u) hu).comp u (hp23 u).differentiableWithinAt (fun _ hx => hx)
    rw [differentiableWithinAt_pi]; intro i; fin_cases i
    · exact (differentiable_apply (0 : Fin 4) u).differentiableWithinAt
    · exact (differentiable_apply (1 : Fin 4) u).differentiableWithinAt
    · exact (differentiableWithinAt_pi.mp hcomp) 2
    · exact (differentiableWithinAt_pi.mp hcomp) 3
    · exact (differentiableWithinAt_pi.mp hcomp) 4
    · exact (differentiableWithinAt_pi.mp hcomp) 5
  have hfac : vlPlus2HDMMap6 N_c = g ∘ fun θ =>
      ![deltaS_vlDoublet N_c (θ 0) (θ 1), deltaT_vlDoublet N_c (θ 0) (θ 1), θ 2, θ 3] := by
    funext θ i; fin_cases i <;> rfl
  have hmaps : Set.MapsTo (fun θ : Fin 4 → ℝ =>
      ![deltaS_vlDoublet N_c (θ 0) (θ 1), deltaT_vlDoublet N_c (θ 0) (θ 1), θ 2, θ 3])
      vlPlus2HDMDomain Dg := fun θ hθ => ⟨hθ.2.2.1, hθ.2.2.2.1, hθ.2.2.2.2.1, hθ.2.2.2.2.2⟩
  have hup : paramsOn (vlPlus2HDMMap6 N_c) vlPlus2HDMDomain ≤ 4 := by
    rw [hfac]; exact paramsOn_le_of_factorOn g hg _ hmaps
  let π : Obs 6 → Obs 4 := fun y => ![y 0, y 1, y 2, y 3]
  have hπ : Differentiable ℝ π := by
    rw [differentiable_pi]; intro i; fin_cases i <;> exact differentiable_apply _
  let q1 : Obs 4 → Obs 2 := fun w => ![w 0, w 1]
  let q2 : Obs 4 → Obs 2 := fun w => ![w 2, w 3]
  have hq1 : Continuous q1 := continuous_pi fun i => by fin_cases i <;> exact continuous_apply _
  have hq2 : Continuous q2 := continuous_pi fun i => by fin_cases i <;> exact continuous_apply _
  let S1 : Set (Obs 2) := {z | 0 < z 0 ∧ 0 < z 1}
  let S2 : Set (Obs 2) :=
    (fun θ : Fin 2 → ℝ => ![thdmKappaW (θ 0) (θ 1), thdmTypeIIKappaD (θ 0) (θ 1)]) '' twoHDMDomain
  let w0 : Obs 4 := ![1, 1, Real.sin (Real.pi / 4), 0]
  have hS1 : S1 ∈ 𝓝 (q1 w0) := by
    have hO : IsOpen S1 :=
      (isOpen_lt continuous_const (continuous_apply 0)).inter
        (isOpen_lt continuous_const (continuous_apply 1))
    exact hO.mem_nhds (by simp [S1, q1, w0])
  have hS2 : S2 ∈ 𝓝 (q2 w0) := by
    have hq2w : q2 w0 = ![Real.sin (Real.pi / 4), 0] := by funext i; fin_cases i <;> rfl
    rw [hq2w]; exact twoHDM_vf_image_mem_nhds
  have hW : q1 ⁻¹' S1 ∩ q2 ⁻¹' S2 ∈ 𝓝 w0 :=
    Filter.inter_mem (hq1.continuousAt.preimage_mem_nhds hS1) (hq2.continuousAt.preimage_mem_nhds hS2)
  have hsub : q1 ⁻¹' S1 ∩ q2 ⁻¹' S2 ⊆ π '' (vlPlus2HDMMap6 N_c '' vlPlus2HDMDomain) := by
    intro w ⟨hw1, hw2⟩
    obtain ⟨θ1, hθ1, h1⟩ := vlDoublet_st_surj_pos hNc hw1
    obtain ⟨θ2, hθ2, h2⟩ := hw2
    refine ⟨vlPlus2HDMMap6 N_c ![θ1 0, θ1 1, θ2 0, θ2 1],
      ⟨![θ1 0, θ1 1, θ2 0, θ2 1], ⟨hθ1.1, hθ1.2, hθ2.1, hθ2.2.1, hθ2.2.2.1, hθ2.2.2.2⟩, rfl⟩, ?_⟩
    have h10 := congrFun h1 0; have h11 := congrFun h1 1
    have h20 := congrFun h2 0; have h21 := congrFun h2 1
    funext i; fin_cases i
    · exact h10
    · exact h11
    · exact h20
    · exact h21
  have hlow : 4 ≤ paramsOn (vlPlus2HDMMap6 N_c) vlPlus2HDMDomain :=
    (paramDim_eq_of_mem_nhds (Filter.mem_of_superset hW hsub)).symm.trans_le (paramDim_image_le _ hπ)
  have hp : paramsOn (vlPlus2HDMMap6 N_c) vlPlus2HDMDomain = 4 := by omega
  exact ⟨hp, by unfold predictionsOn; omega⟩

/-- Helper lemma: any map `f : α → Obs 6` whose coordinates `(2, 3, 4)` are constant `1` and whose
`(ΔS, ΔT, κ_γ)` projection covers `{z : Obs 3 | 0 < z 0 ∧ 0 < z 1}` has `paramsOn = 3`. -/
private lemma paramsOn_eq_three_st_gamma {α : Type*} {f : α → Obs 6} {D : Set α}
    (hconst : ∀ x, f x 2 = 1 ∧ f x 3 = 1 ∧ f x 4 = 1)
    (hsurj : {z : Obs 3 | 0 < z 0 ∧ 0 < z 1} ⊆ (fun y : Obs 6 => ![y 0, y 1, y 5]) '' (f '' D)) :
    paramsOn f D = 3 ∧ predictionsOn f D = 3 := by
  let g : (Fin 3 → ℝ) → Obs 6 := fun u => ![u 0, u 1, 1, 1, 1, u 2]
  have hg : Differentiable ℝ g := by
    rw [differentiable_pi]; intro i
    fin_cases i <;> first | exact differentiable_apply _ | exact differentiable_const _
  have hfac : f = g ∘ fun x => ![f x 0, f x 1, f x 5] := by
    funext x i; fin_cases i
    · rfl
    · rfl
    · exact (hconst x).1
    · exact (hconst x).2.1
    · exact (hconst x).2.2
    · rfl
  have hup : paramsOn f D ≤ 3 := by
    rw [hfac]; exact paramsOn_le_of_factorOn g hg.differentiableOn _ (mapsTo_univ _ _)
  let π : Obs 6 → Obs 3 := fun y => ![y 0, y 1, y 5]
  have hπ : Differentiable ℝ π := by
    rw [differentiable_pi]; intro i; fin_cases i <;> exact differentiable_apply _
  have hOpen : IsOpen ({z : Obs 3 | 0 < z 0 ∧ 0 < z 1}) :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt continuous_const (continuous_apply 1))
  have hmem : π '' (f '' D) ∈ 𝓝 (![1, 1, 1] : Obs 3) :=
    Filter.mem_of_superset (hOpen.mem_nhds (by simp)) hsurj
  have hlow : 3 ≤ paramsOn f D :=
    (paramDim_eq_of_mem_nhds hmem).symm.trans_le (paramDim_image_le _ hπ)
  have hp : paramsOn f D = 3 := by omega
  exact ⟨hp, by unfold predictionsOn; omega⟩

/-- **Combined VL Doublet + Real Triplet `Δ₀` (`paramsOn = 3`, `predictionsOn = 3`):**
`VL` already spans `(ΔS, ΔT)` while `Δ₀` adds the independent `κ_γ` direction. -/
theorem vlPlusTripletY0Map6_paramsOn {N_c : ℝ} (hNc : 0 < N_c) :
    paramsOn (vlPlusTripletY0Map6 N_c) vlPlusTripletDomain = 3 ∧
    predictionsOn (vlPlusTripletY0Map6 N_c) vlPlusTripletDomain = 3 := by
  refine paramsOn_eq_three_st_gamma (fun _ => ⟨rfl, rfl, rfl⟩) fun z ⟨hz0, hz1⟩ => ?_
  obtain ⟨θ1, hθ1, h1⟩ := vlDoublet_st_surj_pos hNc (a := ![z 0, z 1]) ⟨hz0, hz1⟩
  set b : ℝ := (1 / smPhotonAmp) * (loopA0_re (tauOfMass 500) * ((ewVevGeV : ℝ) ^ 2 / (2 * 500 ^ 2)))
  have hb : b ≠ 0 := mul_ne_zero (div_ne_zero one_ne_zero smPhotonAmp_ne_zero') effLoopDial_500_ne_zero'
  refine ⟨vlPlusTripletY0Map6 N_c ![θ1 0, θ1 1, 0, 500, (z 2 - 1) / b],
    ⟨![θ1 0, θ1 1, 0, 500, (z 2 - 1) / b], ⟨hθ1.1, hθ1.2, mh_div_two_le_500'⟩, rfl⟩, ?_⟩
  have h10 := congrFun h1 0; have h11 := congrFun h1 1
  funext i; fin_cases i
  · exact h10
  · change deltaT_vlDoublet N_c (θ1 0) (θ1 1) + deltaT_realTriplet (alphaMZInvPDG : ℝ) (ewVevGeV : ℝ) 0 = z 1
    simp only [deltaT_realTriplet, zero_pow (by norm_num : 2 ≠ 0), zero_div, mul_zero, add_zero]
    exact h11
  · change 1 + deltaKappaGamma_scalarLoop 1 1 500 ((z 2 - 1) / b) = z 2
    have hrew : deltaKappaGamma_scalarLoop 1 1 500 ((z 2 - 1) / b) = b * ((z 2 - 1) / b) := by
      unfold deltaKappaGamma_scalarLoop effPortalDial; simp only [b]; ring
    rw [hrew, mul_div_cancel₀ _ hb]; ring

/-- **Combined VL Doublet + Complex Triplet `Δ₁` (`paramsOn = 3`, `predictionsOn = 3`):**
`VL` already spans `(ΔS, ΔT)` while `Δ₁` adds the independent `κ_γ` direction. -/
theorem vlPlusTripletY1Map6_paramsOn {N_c : ℝ} (hNc : 0 < N_c) :
    paramsOn (vlPlusTripletY1Map6 N_c) vlPlusTripletDomain = 3 ∧
    predictionsOn (vlPlusTripletY1Map6 N_c) vlPlusTripletDomain = 3 := by
  refine paramsOn_eq_three_st_gamma (fun _ => ⟨rfl, rfl, rfl⟩) fun z ⟨hz0, hz1⟩ => ?_
  obtain ⟨θ1, hθ1, h1⟩ := vlDoublet_st_surj_pos hNc (a := ![z 0, z 1]) ⟨hz0, hz1⟩
  set b : ℝ := (5 / smPhotonAmp) * (loopA0_re (tauOfMass 500) * ((ewVevGeV : ℝ) ^ 2 / (2 * 500 ^ 2)))
  have hb : b ≠ 0 := mul_ne_zero (div_ne_zero (by norm_num) smPhotonAmp_ne_zero') effLoopDial_500_ne_zero'
  refine ⟨vlPlusTripletY1Map6 N_c ![θ1 0, θ1 1, 0, 500, (z 2 - 1) / b],
    ⟨![θ1 0, θ1 1, 0, 500, (z 2 - 1) / b], ⟨hθ1.1, hθ1.2, mh_div_two_le_500'⟩, rfl⟩, ?_⟩
  have h10 := congrFun h1 0; have h11 := congrFun h1 1
  funext i; fin_cases i
  · exact h10
  · change deltaT_vlDoublet N_c (θ1 0) (θ1 1) + deltaT_complexTriplet (alphaMZInvPDG : ℝ) (ewVevGeV : ℝ) 0 = z 1
    simp only [deltaT_complexTriplet, zero_pow (by norm_num : 2 ≠ 0), zero_div, mul_zero, add_zero]
    exact h11
  · change 1 + deltaKappaGamma_scalarLoop 1 5 500 ((z 2 - 1) / b) = z 2
    have hrew : deltaKappaGamma_scalarLoop 1 5 500 ((z 2 - 1) / b) = b * ((z 2 - 1) / b) := by
      unfold deltaKappaGamma_scalarLoop effPortalDial; simp only [b]; ring
    rw [hrew, mul_div_cancel₀ _ hb]; ring

/-- **Combined VL Doublet + Zee–Babu `h⁺ + k⁺⁺` (`paramsOn = 3`, `predictionsOn = 3`).** -/
theorem vlPlusZeeBabuMap6_paramsOn {N_c : ℝ} (hNc : 0 < N_c) :
    paramsOn (vlPlusZeeBabuMap6 N_c) vlPlusTwoScalarDomain = 3 ∧
    predictionsOn (vlPlusZeeBabuMap6 N_c) vlPlusTwoScalarDomain = 3 := by
  refine paramsOn_eq_three_st_gamma (fun _ => ⟨rfl, rfl, rfl⟩) fun z ⟨hz0, hz1⟩ => ?_
  obtain ⟨θ1, hθ1, h1⟩ := vlDoublet_st_surj_pos hNc (a := ![z 0, z 1]) ⟨hz0, hz1⟩
  set b : ℝ := (1 / smPhotonAmp) * (loopA0_re (tauOfMass 500) * ((ewVevGeV : ℝ) ^ 2 / (2 * 500 ^ 2)))
  have hb : b ≠ 0 := mul_ne_zero (div_ne_zero one_ne_zero smPhotonAmp_ne_zero') effLoopDial_500_ne_zero'
  refine ⟨vlPlusZeeBabuMap6 N_c ![θ1 0, θ1 1, 500, (z 2 - 1) / b, 500, 0],
    ⟨![θ1 0, θ1 1, 500, (z 2 - 1) / b, 500, 0], ⟨hθ1.1, hθ1.2, mh_div_two_le_500', mh_div_two_le_500'⟩, rfl⟩, ?_⟩
  have h10 := congrFun h1 0; have h11 := congrFun h1 1
  funext i; fin_cases i
  · exact h10
  · exact h11
  · change 1 + deltaKappaGamma_scalarLoop 1 1 500 ((z 2 - 1) / b) +
      deltaKappaGamma_scalarLoop 1 4 500 0 = z 2
    have h0 : deltaKappaGamma_scalarLoop 1 4 500 0 = 0 := by
      simp [deltaKappaGamma_scalarLoop, effPortalDial]
    have hrew : deltaKappaGamma_scalarLoop 1 1 500 ((z 2 - 1) / b) = b * ((z 2 - 1) / b) := by
      unfold deltaKappaGamma_scalarLoop effPortalDial; simp only [b]; ring
    rw [h0, hrew, mul_div_cancel₀ _ hb]; ring

/-- **Combined VL Doublet + Colored Scalar Portal (`S₁` or `S₆`, `paramsOn = 3`, `predictionsOn = 3`).** -/
theorem vlPlusScalarPortalMap6_paramsOn {N_c dimSU3 effDynkin3 effSumQ2 : ℝ}
    (hNc : 0 < N_c) (ht : effDynkin3 ≠ 0) :
    paramsOn (vlPlusScalarPortalMap6 N_c dimSU3 effDynkin3 effSumQ2) vlPlusScalarDomain = 3 ∧
    predictionsOn (vlPlusScalarPortalMap6 N_c dimSU3 effDynkin3 effSumQ2) vlPlusScalarDomain = 3 := by
  let g : (Fin 3 → ℝ) → Obs 6 := fun u =>
    ![u 0, u 1, 1, 1, 1 + (effDynkin3 / smGluonAmp) * u 2,
      1 + (dimSU3 * effSumQ2 / smPhotonAmp) * u 2]
  have hg : Differentiable ℝ g := by
    rw [differentiable_pi]; intro i
    fin_cases i <;>
      first
      | exact differentiable_apply _
      | exact differentiable_const _
      | exact (differentiable_const _).add ((differentiable_const _).mul (differentiable_apply 2))
  have hfac : vlPlusScalarPortalMap6 N_c dimSU3 effDynkin3 effSumQ2 = g ∘ fun θ =>
      ![deltaS_vlDoublet N_c (θ 0) (θ 1), deltaT_vlDoublet N_c (θ 0) (θ 1), effLoopDial (θ 2) (θ 3)] := by
    funext θ i; fin_cases i <;>
      (simp [vlPlusScalarPortalMap6, g, deltaKappaG_scalarLoop, deltaKappaGamma_scalarLoop, effLoopDial]; try ring)
  have hup : paramsOn (vlPlusScalarPortalMap6 N_c dimSU3 effDynkin3 effSumQ2) vlPlusScalarDomain ≤ 3 := by
    rw [hfac]; exact paramsOn_le_of_factorOn g hg.differentiableOn _ (mapsTo_univ _ _)
  let π : Obs 6 → Obs 3 := fun y => ![y 0, y 1, y 4]
  have hπ : Differentiable ℝ π := by
    rw [differentiable_pi]; intro i; fin_cases i <;> exact differentiable_apply _
  have hOpen : IsOpen ({z : Obs 3 | 0 < z 0 ∧ 0 < z 1}) :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt continuous_const (continuous_apply 1))
  have hsurj : {z : Obs 3 | 0 < z 0 ∧ 0 < z 1} ⊆
      π '' (vlPlusScalarPortalMap6 N_c dimSU3 effDynkin3 effSumQ2 '' vlPlusScalarDomain) := by
    intro z ⟨hz0, hz1⟩
    obtain ⟨θ1, hθ1, h1⟩ := vlDoublet_st_surj_pos hNc (a := ![z 0, z 1]) ⟨hz0, hz1⟩
    set a : ℝ := (effDynkin3 / smGluonAmp) * (loopA0_re (tauOfMass 500) * ((ewVevGeV : ℝ) ^ 2 / (2 * 500 ^ 2)))
    have ha : a ≠ 0 := mul_ne_zero (div_ne_zero ht smGluonAmp_ne_zero') effLoopDial_500_ne_zero'
    refine ⟨vlPlusScalarPortalMap6 N_c dimSU3 effDynkin3 effSumQ2 ![θ1 0, θ1 1, 500, (z 2 - 1) / a],
      ⟨![θ1 0, θ1 1, 500, (z 2 - 1) / a], ⟨hθ1.1, hθ1.2, mh_div_two_le_500'⟩, rfl⟩, ?_⟩
    have h10 := congrFun h1 0; have h11 := congrFun h1 1
    funext i; fin_cases i
    · exact h10
    · exact h11
    · change 1 + deltaKappaG_scalarLoop effDynkin3 500 ((z 2 - 1) / a) = z 2
      have hrew : deltaKappaG_scalarLoop effDynkin3 500 ((z 2 - 1) / a) = a * ((z 2 - 1) / a) := by
        unfold deltaKappaG_scalarLoop effPortalDial; simp only [a]; ring
      rw [hrew, mul_div_cancel₀ _ ha]; ring
  have hmem : π '' (vlPlusScalarPortalMap6 N_c dimSU3 effDynkin3 effSumQ2 '' vlPlusScalarDomain) ∈
      𝓝 (![1, 1, 1] : Obs 3) := Filter.mem_of_superset (hOpen.mem_nhds (by simp)) hsurj
  have hlow : 3 ≤ paramsOn (vlPlusScalarPortalMap6 N_c dimSU3 effDynkin3 effSumQ2) vlPlusScalarDomain :=
    (paramDim_eq_of_mem_nhds hmem).symm.trans_le (paramDim_image_le _ hπ)
  have hp : paramsOn (vlPlusScalarPortalMap6 N_c dimSU3 effDynkin3 effSumQ2) vlPlusScalarDomain = 3 := by omega
  exact ⟨hp, by unfold predictionsOn; omega⟩

/-- **Combined VL + Scalar Decoupling Theorem:** every combined vector-like + extended-scalar
forward map approaches `smPoint6 = (0, 0, 1, 1, 1, 1)` as `M → ∞` at the scalar alignment /
zero-portal decoupling limit. -/
theorem decoupling_combined_vl_models_approach_smPoint6 {N_c : ℝ} (hNc : 0 < N_c) (yH : ℝ) :
    Tendsto (fun M : ℝ => vlPlus2HDMMap6 N_c ![M, yH, Real.pi / 4, -(Real.pi / 4)]) atTop (𝓝 smPoint6) ∧
    Tendsto (fun M : ℝ => vlPlusTripletY0Map6 N_c ![M, yH, 0, 500, 0]) atTop (𝓝 smPoint6) ∧
    Tendsto (fun M : ℝ => vlPlusTripletY1Map6 N_c ![M, yH, 0, 500, 0]) atTop (𝓝 smPoint6) ∧
    Tendsto (fun M : ℝ => vlPlusZeeBabuMap6 N_c ![M, yH, 500, 0, 500, 0]) atTop (𝓝 smPoint6) ∧
    Tendsto (fun M : ℝ => vlPlusScalarPortalMap6 N_c 3 (1 / 2) (1 / 9) ![M, yH, 500, 0]) atTop (𝓝 smPoint6) ∧
    Tendsto (fun M : ℝ => vlPlusScalarPortalMap6 N_c 6 (5 / 2) (4 / 9) ![M, yH, 500, 0]) atTop (𝓝 smPoint6) := by
  have halign := thdm_custodial_and_alignment.2.2 (Real.pi / 4)
    (by rw [Real.sin_pi_div_four]; positivity) (by rw [Real.cos_pi_div_four]; positivity)
  have hpi4 : Real.pi / 4 - Real.pi / 2 = -(Real.pi / 4) := by ring
  rw [hpi4] at halign
  have hS := (vlDoublet_ST_decoupling N_c yH hNc).2.1
  have hT := (vlDoublet_ST_decoupling N_c yH hNc).2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tendsto_pi_nhds]; intro i; fin_cases i
    · exact hS
    · exact hT
    · simp [vlPlus2HDMMap6, smPoint6, halign.1]
    · simp [vlPlus2HDMMap6, smPoint6, halign.2.2]
    · have hkg : twoHDMKappaG (Real.pi / 4) (-(Real.pi / 4)) = 1 := by
        unfold twoHDMKappaG; rw [halign.2.1, mul_one]; exact div_self smGluonAmp_ne_zero'
      simp [vlPlus2HDMMap6, smPoint6, hkg]
    · have hkgam : twoHDMKappaGamma (Real.pi / 4) (-(Real.pi / 4)) = 1 := by
        unfold twoHDMKappaGamma; rw [halign.1, halign.2.1, one_mul, mul_one]
        exact div_self smPhotonAmp_ne_zero'
      simp [vlPlus2HDMMap6, smPoint6, hkgam]
  · rw [tendsto_pi_nhds]; intro i; fin_cases i <;> first
      | exact hS | exact tendsto_const_nhds
      | (simpa [vlPlusTripletY0Map6, smPoint6, deltaT_realTriplet] using hT)
      | simp [vlPlusTripletY0Map6, smPoint6, deltaKappaGamma_scalarLoop, effPortalDial]
  · rw [tendsto_pi_nhds]; intro i; fin_cases i <;> first
      | exact hS | exact tendsto_const_nhds
      | (simpa [vlPlusTripletY1Map6, smPoint6, deltaT_complexTriplet] using hT)
      | simp [vlPlusTripletY1Map6, smPoint6, deltaKappaGamma_scalarLoop, effPortalDial]
  · rw [tendsto_pi_nhds]; intro i; fin_cases i <;> first
      | exact hS | exact hT | exact tendsto_const_nhds
      | simp [vlPlusZeeBabuMap6, smPoint6, deltaKappaGamma_scalarLoop, effPortalDial]
  · rw [tendsto_pi_nhds]; intro i; fin_cases i <;> first
      | exact hS | exact hT | exact tendsto_const_nhds
      | simp [vlPlusScalarPortalMap6, smPoint6, deltaKappaG_scalarLoop, deltaKappaGamma_scalarLoop, effPortalDial]
  · rw [tendsto_pi_nhds]; intro i; fin_cases i <;> first
      | exact hS | exact hT | exact tendsto_const_nhds
      | simp [vlPlusScalarPortalMap6, smPoint6, deltaKappaG_scalarLoop, deltaKappaGamma_scalarLoop, effPortalDial]

/-! ## 3. Exact Classification and 42-Model `effectiveEWOutputDials = paramsOn` Bridge -/

/-- Color representation of a vector-like fermion doublet in `sm3ExtendedModels`. -/
inductive VLColor where
  | lepton
  | quark
  deriving DecidableEq, Repr

def VLColor.nc : VLColor → ℝ
  | .lepton => 1
  | .quark => 3

lemma VLColor.nc_pos (c : VLColor) : 0 < c.nc := by cases c <;> norm_num [VLColor.nc]

/-- Canonical electroweak/Higgs model classes occurring among all `42` Higgs-bearing models of
`sm3ExtendedModels`, classified purely from `extractBSMEWContent` invariants. -/
inductive OneLoopModelClass where
  | smOnly
  | twoHDM
  | tripletY0
  | tripletY1
  | zeeBabu
  | leptoquarkS1
  | diquarkS6
  | vlOnly (c : VLColor)
  | vlTwoHDM (c : VLColor)
  | vlTripletY0 (c : VLColor)
  | vlTripletY1 (c : VLColor)
  | vlZeeBabu (c : VLColor)
  | vlLeptoquarkS1 (c : VLColor)
  | vlDiquarkS6 (c : VLColor)
  deriving DecidableEq, Repr

/-- Exact output-side `EverythingIsALie.Parameters.paramsOn` on `Obs 6` of the 1-loop forward map
associated with each electroweak/Higgs model class (never hand-typed). -/
noncomputable def OneLoopModelClass.exactParamsOn : OneLoopModelClass → ℕ
  | .smOnly            => paramsOn smForwardMap6 Set.univ
  | .twoHDM            => paramsOn twoHDMTypeIIMap6 twoHDMDomain
  | .tripletY0         => paramsOn tripletY0Map6 tripletDomain
  | .tripletY1         => paramsOn tripletY1Map6 tripletDomain
  | .zeeBabu           => paramsOn zeeBabuMap6 twoScalarDomain
  | .leptoquarkS1      => paramsOn (scalarPortalMap6 3 (1 / 2) (1 / 9)) scalarPortalDomain
  | .diquarkS6         => paramsOn (scalarPortalMap6 6 (5 / 2) (4 / 9)) scalarPortalDomain
  | .vlOnly c          => paramsOn (vlDoubletMap6 c.nc) vlPosDomain
  | .vlTwoHDM c        => paramsOn (vlPlus2HDMMap6 c.nc) vlPlus2HDMDomain
  | .vlTripletY0 c     => paramsOn (vlPlusTripletY0Map6 c.nc) vlPlusTripletDomain
  | .vlTripletY1 c     => paramsOn (vlPlusTripletY1Map6 c.nc) vlPlusTripletDomain
  | .vlZeeBabu c       => paramsOn (vlPlusZeeBabuMap6 c.nc) vlPlusTwoScalarDomain
  | .vlLeptoquarkS1 c  => paramsOn (vlPlusScalarPortalMap6 c.nc 3 (1 / 2) (1 / 9)) vlPlusScalarDomain
  | .vlDiquarkS6 c     => paramsOn (vlPlusScalarPortalMap6 c.nc 6 (5 / 2) (4 / 9)) vlPlusScalarDomain

private def OneLoopModelClass.provedDim : OneLoopModelClass → ℕ
  | .smOnly            => 0
  | .twoHDM            => 2
  | .tripletY0         => 2
  | .tripletY1         => 2
  | .zeeBabu           => 1
  | .leptoquarkS1      => 1
  | .diquarkS6         => 1
  | .vlOnly _          => 2
  | .vlTwoHDM _        => 4
  | .vlTripletY0 _     => 3
  | .vlTripletY1 _     => 3
  | .vlZeeBabu _       => 3
  | .vlLeptoquarkS1 _  => 3
  | .vlDiquarkS6 _     => 3

private theorem OneLoopModelClass.exactParamsOn_eq_provedDim (cls : OneLoopModelClass) :
    cls.exactParamsOn = cls.provedDim := by
  cases cls with
  | smOnly => exact smForwardMap6_paramsOn.1
  | twoHDM => exact twoHDMTypeIIMap6_paramsOn.1
  | tripletY0 => exact tripletY0Map6_paramsOn.1
  | tripletY1 => exact tripletY1Map6_paramsOn.1
  | zeeBabu => exact zeeBabuMap6_paramsOn.1
  | leptoquarkS1 => exact s1_s6_hPlus_paramsOn_eq_one.1
  | diquarkS6 => exact s1_s6_hPlus_paramsOn_eq_one.2.1
  | vlOnly c => exact (vlDoubletMap6_paramsOn c.nc_pos).1
  | vlTwoHDM c => exact (vlPlus2HDMMap6_paramsOn c.nc_pos).1
  | vlTripletY0 c => exact (vlPlusTripletY0Map6_paramsOn c.nc_pos).1
  | vlTripletY1 c => exact (vlPlusTripletY1Map6_paramsOn c.nc_pos).1
  | vlZeeBabu c => exact (vlPlusZeeBabuMap6_paramsOn c.nc_pos).1
  | vlLeptoquarkS1 c => exact (vlPlusScalarPortalMap6_paramsOn c.nc_pos (by norm_num)).1
  | vlDiquarkS6 c => exact (vlPlusScalarPortalMap6_paramsOn c.nc_pos (by norm_num)).1

/-- Algorithmic classifier mapping extracted `BSMEWContent` invariants (zero model-name matching)
to the corresponding `OneLoopModelClass`. -/
def classifyBSMEWModelClass (c : BSMEWContent) : Option OneLoopModelClass :=
  if !c.hasSMHiggs || c.unpairedChiralCount != 0 then none
  else
    let vlCol? : Option (Option VLColor) :=
      if c.vlFermionPairCount == 0 then some none
      else if c.vlFermionPairCount == 1 then
        match c.extraFermions.filter (·.isVectorLikePaired) with
        | f :: _ =>
            if f.dimSU3 == 1 then some (some .lepton)
            else if f.dimSU3 == 3 then some (some .quark)
            else none
        | [] => none
      else none
    let liftScalar (base : OneLoopModelClass) (vl : VLColor → OneLoopModelClass) :
        Option VLColor → OneLoopModelClass
      | none => base
      | some col => vl col
    match vlCol? with
    | none => none
    | some col? =>
        match c.extraScalars with
        | [] => some (liftScalar .smOnly .vlOnly col?)
        | [s] =>
            if s.isCustodial && s.canHaveVev && s.twoI == 1 then some (liftScalar .twoHDM .vlTwoHDM col?)
            else if !s.isCustodial && s.canHaveVev && s.isReal then some (liftScalar .tripletY0 .vlTripletY0 col?)
            else if !s.isCustodial && s.canHaveVev && !s.isReal then some (liftScalar .tripletY1 .vlTripletY1 col?)
            else if s.dimSU3 == 3 && s.effDynkinSU3 == 1 / 2 && s.effSumQ2 == 1 / 9 then
              some (liftScalar .leptoquarkS1 .vlLeptoquarkS1 col?)
            else if s.dimSU3 == 6 && s.effDynkinSU3 == 5 / 2 && s.effSumQ2 == 4 / 9 then
              some (liftScalar .diquarkS6 .vlDiquarkS6 col?)
            else none
        | [s1, s2] =>
            if s1.effDynkinSU3 == 0 && s2.effDynkinSU3 == 0 &&
               s1.effSumQ2 != 0 && s2.effSumQ2 != 0 && !s1.canHaveVev && !s2.canHaveVev then
              some (liftScalar .zeeBabu .vlZeeBabu col?)
            else none
        | _ => none

/-- **42-Model Exact `effectiveEWOutputDials = paramsOn` Bridge Theorem:**
for EVERY Higgs-bearing model `m ∈ sm3ExtendedModels` (`42/42`), `classifyBSMEWModelClass`
identifies its model class `cls` from `extractBSMEWContent m`, and the algorithmic counting budget
`c.dialBudget.effectiveEWOutputDials` equals the exact proved `cls.exactParamsOn` (`paramsOn` of
that class's `Obs 6` forward map on its physical parameter domain). -/
theorem sm48_effectiveEWOutputDials_eq_paramsOn :
    ∀ m ∈ sm3ExtendedModels, ∀ c : BSMEWContent,
      extractBSMEWContent m = some c → c.hasSMHiggs = true →
        ∃ cls : OneLoopModelClass,
          classifyBSMEWModelClass c = some cls ∧
          c.dialBudget.effectiveEWOutputDials = cls.exactParamsOn := by
  have hall : sm3ExtendedModels.all (fun m =>
      match extractBSMEWContent m with
      | none => false
      | some c =>
          if !c.hasSMHiggs then true
          else
            match classifyBSMEWModelClass c with
            | none => false
            | some cls => c.dialBudget.effectiveEWOutputDials == cls.provedDim) = true := by
    decide +kernel
  intro m hm c hc hH
  have hmem := (List.all_eq_true.mp hall) m hm
  rw [hc] at hmem; dsimp only at hmem; rw [hH] at hmem
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmem
  cases hcls : classifyBSMEWModelClass c with
  | none => rw [hcls] at hmem; cases hmem
  | some cls =>
      rw [hcls] at hmem
      refine ⟨cls, rfl, ?_⟩
      rw [cls.exactParamsOn_eq_provedDim]
      exact beq_iff_eq.mp hmem

end EverythingIsALie.Translators.OneLoopEW
