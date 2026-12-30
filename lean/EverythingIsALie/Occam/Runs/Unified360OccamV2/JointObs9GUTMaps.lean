/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Occam.Runs.Unified360OccamV2.JointObs9PhysBridge
import EverythingIsALie.Translators.Models.GUTThresholdUnification.GUT288AuditMaster

/-!
# Single Joint Physical `Obs 9` Maps for Surviving Split-Mass `SU(5)` Models

Constructs ONE single joint forward map onto the 9 physical observables
`Obs 9 = ![α_s, sin²θ_W, α_em⁻¹, ΔS, ΔT, κ_g, κ_γ, κ_V, κ_F]` for every surviving split-mass
`SU(5)` scalar sector — explicitly **sharing** the light threshold mass scale
`M_split = massOfTau τ_split` between the 1-loop gauge RG and the electroweak/Higgs sector
(never summing separate counts!) — and proves exact output-side `Parameters.paramsOn` directly:

1. **Split-Mass `SU(5)` (`[5_H, 15_H, 24_H]` and `[15_H, 24_H, 45_H]`):**
   shares `M_split = massOfTau τ_split` between 1-loop gauge thresholds and `(S32, D3)` Higgs loops,
   with independent `24_H` triplet VEV `v_{Σ3}` (`ΔT`) and portal couplings `(λ_{H S32}, λ_{H D3})`
   (`κ_g, κ_γ`) → **exact `paramsOn = 6`, `predictionsOn = 3`** (`su5SharedObs9_paramsOn_eq_six`).
2. **Split-Mass `SU(5)` (`[5_H, 15_H, 24_H, 45_H]`):**
   additionally includes the 2HDM mixing angles `(β, α)` of `H_5 ∈ 5_H` and `F12 ∈ 45_H`
   → **exact `paramsOn = 8`, `predictionsOn = 1`** (`su5Shared2HDMObs9_paramsOn_eq_eight`).
-/

open MeasureTheory Set Filter Topology Matrix
open EverythingIsALie.Data EverythingIsALie.Likelihood EverythingIsALie.Parameters
open EverythingIsALie.Translators.OneLoopEW EverythingIsALie.Translators.U1X
open EverythingIsALie.Translators.GUTThresholdUnification

namespace EverythingIsALie.Occam.Unified360V2

/-! ## 1. Reusable Shared-Mass `SU(5)` Joint `Obs 9` Maps (`paramsOn = 6` & `paramsOn = 8`) -/

/-- Inverse gauge couplings `(α₁⁻¹, α₂⁻¹, α₃⁻¹)` in terms of `(α_GUT⁻¹, τ_X, τ_split)`. -/
def gutTwoScaleInv3 (b db : Fin 3 → ℝ) (aG tX tS : ℝ) : Obs 3 :=
  fun i => aG + b i * tX + db i * (tX - tS)

/-- Physical domain for shared-mass `SU(5)` `[5,15,24]` / `[15,24,45]` (`θ = ![aG, τ_X, τ_s, v_Σ3, λ_S32, λ_D3]`). -/
def su5SharedDomain (b db : Fin 3 → ℝ) : Set (Fin 6 → ℝ) :=
  {θ | 0 < θ 0 ∧ (coloredColliderTauMin : ℝ) < θ 2 ∧ θ 2 < θ 1 ∧
       gutTwoScaleInv3 b db (θ 0) (θ 1) (θ 2) ∈ posCube3}

/-- Single joint physical `Obs 9` forward map for `SU(5)` `[5,15,24]` and `[15,24,45]`:
shares `M_split = massOfTau (θ 2)` between 1-loop gauge thresholds and `(S32, D3)` Higgs loops. -/
noncomputable def su5SharedPhysObs9Map (b db : Fin 3 → ℝ) (θ : Fin 6 → ℝ) : Obs 9 :=
  let mS := massOfTau (θ 2)
  physObs9OfInv36 (gutTwoScaleInv3 b db (θ 0) (θ 1) (θ 2))
    ![0, deltaT_realTriplet (alphaMZInvPDG : ℝ) (ewVevGeV : ℝ) (θ 3), 1, 1,
      1 + deltaKappaG_scalarLoop 1 mS (θ 4),
      1 + deltaKappaGamma_scalarLoop 3 (5 / 9) mS (θ 4) +
          deltaKappaGamma_scalarLoop 1 5 mS (θ 5)]

/-- Physical domain for shared-mass `SU(5)` `[5,15,24,45]` (`θ = ![aG, τ_X, τ_s, v_Σ3, λ_S32, λ_D3, β, α]`). -/
def su5Shared2HDMDomain (b db : Fin 3 → ℝ) : Set (Fin 8 → ℝ) :=
  {θ | 0 < θ 0 ∧ (coloredColliderTauMin : ℝ) < θ 2 ∧ θ 2 < θ 1 ∧
       gutTwoScaleInv3 b db (θ 0) (θ 1) (θ 2) ∈ posCube3 ∧
       ![θ 6, θ 7] ∈ twoHDMDomain}

/-- Single joint physical `Obs 9` forward map for `SU(5)` `[5,15,24,45]`:
shares `M_split = massOfTau (θ 2)` AND includes the 2HDM mixing angles `(β, α)` of `H_5 + F12`. -/
noncomputable def su5Shared2HDMPhysObs9Map (b db : Fin 3 → ℝ) (θ : Fin 8 → ℝ) : Obs 9 :=
  let mS := massOfTau (θ 2)
  physObs9OfInv36 (gutTwoScaleInv3 b db (θ 0) (θ 1) (θ 2))
    ![0, deltaT_realTriplet (alphaMZInvPDG : ℝ) (ewVevGeV : ℝ) (θ 3),
      thdmKappaW (θ 6) (θ 7), thdmTypeIIKappaD (θ 6) (θ 7),
      twoHDMKappaG (θ 6) (θ 7) + deltaKappaG_scalarLoop 1 mS (θ 4),
      twoHDMKappaGamma (θ 6) (θ 7) +
        deltaKappaGamma_scalarLoop 3 (5 / 9) mS (θ 4) +
        deltaKappaGamma_scalarLoop 1 5 mS (θ 5)]

private lemma effLoopDial_massOfTau_ne_zero {τ : ℝ} (hτ : (coloredColliderTauMin : ℝ) < τ) :
    loopA0_re (tauOfMass (massOfTau τ)) * ((ewVevGeV : ℝ) ^ 2 / (2 * (massOfTau τ) ^ 2)) ≠ 0 := by
  have h1TeV : (1000 : ℝ) < massOfTau τ :=
    lt_of_lt_of_le coloredColliderTauMin_gt_1TeV (massOfTau_mono hτ.le)
  have hτ0 : 0 < tauOfMass (massOfTau τ) := by unfold tauOfMass mhGeVPDG; positivity
  have hτ1 : tauOfMass (massOfTau τ) ≤ 1 := by
    unfold tauOfMass mhGeVPDG
    rw [div_le_one (by positivity)]; push_cast; nlinarith
  have hA0 : 0 < loopA0_re (tauOfMass (massOfTau τ)) := by linarith [(loopA0_re_bounds hτ0 hτ1).1]
  have hv : 0 < (ewVevGeV : ℝ) ^ 2 / (2 * (massOfTau τ) ^ 2) := by unfold ewVevGeV; positivity
  exact (mul_pos hA0 hv).ne'

lemma gutTwoScaleInv3_open_image (b db : Fin 3 → ℝ)
    (hdet : (b 0 - b 1) * (db 1 - db 2) - (b 1 - b 2) * (db 0 - db 1) ≠ 0)
    {S : Set (Fin 3 → ℝ)} {x₀ : Fin 3 → ℝ} (hS : S ∈ 𝓝 x₀) :
    (fun x : Fin 3 → ℝ => gutTwoScaleInv3 b db (x 0) (x 1) (x 2)) '' S ∈
      𝓝 (gutTwoScaleInv3 b db (x₀ 0) (x₀ 1) (x₀ 2)) := by
  let L : (Fin 3 → ℝ) →L[ℝ] Obs 3 :=
    ContinuousLinearMap.pi fun i =>
      ContinuousLinearMap.proj 0 + (b i + db i) • ContinuousLinearMap.proj 1 +
        (-db i) • ContinuousLinearMap.proj 2
  have hEq : (fun x : Fin 3 → ℝ => gutTwoScaleInv3 b db (x 0) (x 1) (x 2)) = L := by
    funext x i; simp [gutTwoScaleInv3, L]; ring
  have hsurj : LinearMap.range (L : (Fin 3 → ℝ) →ₗ[ℝ] Obs 3) = ⊤ := by
    rw [LinearMap.range_eq_top]; intro y
    set det := (b 0 - b 1) * (db 1 - db 2) - (b 1 - b 2) * (db 0 - db 1)
    set tX := ((y 0 - y 1) * (db 1 - db 2) - (y 1 - y 2) * (db 0 - db 1)) / det
    set dt := ((b 0 - b 1) * (y 1 - y 2) - (b 1 - b 2) * (y 0 - y 1)) / det
    set aG := y 0 - b 0 * tX - db 0 * dt
    refine ⟨![aG, tX, tX - dt], ?_⟩
    funext i; fin_cases i
    · simp [L, aG]; ring
    · simp [L, aG, tX, dt]; field_simp [hdet]; simp only [det]; ring
    · simp [L, aG, tX, dt]; field_simp [hdet]; simp only [det]; ring
  have hmap : Filter.map L (𝓝 x₀) = 𝓝 (L x₀) := L.hasStrictFDerivAt.map_nhds_eq_of_surj hsurj
  have hval : gutTwoScaleInv3 b db (x₀ 0) (x₀ 1) (x₀ 2) = L x₀ := congrFun hEq x₀
  rw [hEq, hval, ← hmap]
  exact image_mem_map hS

/-- **Exact Shared-Mass `SU(5)` `[5,15,24]` / `[15,24,45]` Joint `Obs 9` Theorem (`paramsOn = 6`):**
proves `paramsOn = 6` and `predictionsOn = 3` on the single joint physical `Obs 9` map for any
two-scale threshold shift `(b, db)` with `det(b, db) ≠ 0` and an interior positive witness. -/
theorem su5SharedObs9_paramsOn_eq_six (b db : Fin 3 → ℝ)
    (hdet : (b 0 - b 1) * (db 1 - db 2) - (b 1 - b 2) * (db 0 - db 1) ≠ 0)
    {aG₀ tX₀ tS₀ : ℝ} (haG₀ : 0 < aG₀) (htS₀ : (coloredColliderTauMin : ℝ) < tS₀)
    (htX₀ : tS₀ < tX₀) (hpos₀ : gutTwoScaleInv3 b db aG₀ tX₀ tS₀ ∈ posCube3) :
    paramsOn (su5SharedPhysObs9Map b db) (su5SharedDomain b db) = 6 ∧
    predictionsOn (su5SharedPhysObs9Map b db) (su5SharedDomain b db) = 3 := by
  let fEW : (Fin 6 → ℝ) → Obs 6 := fun θ =>
    let mS := massOfTau (θ 2)
    ![0, deltaT_realTriplet (alphaMZInvPDG : ℝ) (ewVevGeV : ℝ) (θ 3), 1, 1,
      1 + deltaKappaG_scalarLoop 1 mS (θ 4),
      1 + deltaKappaGamma_scalarLoop 3 (5 / 9) mS (θ 4) +
          deltaKappaGamma_scalarLoop 1 5 mS (θ 5)]
  have hconv := paramsOn_physObs9_eq_of_inv36
    (fInv := fun θ : Fin 6 → ℝ => gutTwoScaleInv3 b db (θ 0) (θ 1) (θ 2))
    (fEW := fEW) (D := su5SharedDomain b db) (fun _ hθ => hθ.2.2.2)
  change paramsOn (fun θ => physObs9OfInv36 (gutTwoScaleInv3 b db (θ 0) (θ 1) (θ 2)) (fEW θ)) _ = 6 ∧
    predictionsOn (fun θ => physObs9OfInv36 (gutTwoScaleInv3 b db (θ 0) (θ 1) (θ 2)) (fEW θ)) _ = 3
  rw [hconv.1, hconv.2]
  let f9 := fun θ : Fin 6 → ℝ => joinObs36 (gutTwoScaleInv3 b db (θ 0) (θ 1) (θ 2)) (fEW θ)
  let g : (Fin 6 → ℝ) → Obs 9 := fun u => ![u 0, u 1, u 2, 0, u 3, 1, 1, u 4, u 5]
  have hg : Differentiable ℝ g := by
    rw [differentiable_pi]; intro i
    fin_cases i <;> first | exact differentiable_apply _ | exact differentiable_const _
  have hfac : f9 = g ∘ fun θ => ![f9 θ 0, f9 θ 1, f9 θ 2, f9 θ 4, f9 θ 7, f9 θ 8] := by
    funext θ i; fin_cases i <;> rfl
  have hup : paramsOn f9 (su5SharedDomain b db) ≤ 6 := by
    rw [hfac]; exact paramsOn_le_of_factorOn g hg.differentiableOn _ (mapsTo_univ _ _)
  let π : Obs 9 → Obs 6 := fun y => ![y 0, y 1, y 2, y 4, y 7, y 8]
  have hπ : Differentiable ℝ π := by
    rw [differentiable_pi]; intro i; fin_cases i <;> exact differentiable_apply _
  let D3 : Set (Fin 3 → ℝ) := {x | 0 < x 0 ∧ (coloredColliderTauMin : ℝ) < x 2 ∧ x 2 < x 1 ∧
      gutTwoScaleInv3 b db (x 0) (x 1) (x 2) ∈ posCube3}
  have hOpenD3 : IsOpen D3 := by
    have hcont : Continuous (fun x : Fin 3 → ℝ => gutTwoScaleInv3 b db (x 0) (x 1) (x 2)) :=
      continuous_pi fun i => by unfold gutTwoScaleInv3; fun_prop
    exact (isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt continuous_const (continuous_apply 2)).inter
        ((isOpen_lt (continuous_apply 2) (continuous_apply 1)).inter
          (isOpen_posCube3.preimage hcont)))
  have hG_nhds : (fun x : Fin 3 → ℝ => gutTwoScaleInv3 b db (x 0) (x 1) (x 2)) '' D3 ∈
      𝓝 (gutTwoScaleInv3 b db aG₀ tX₀ tS₀) :=
    gutTwoScaleInv3_open_image b db hdet (x₀ := ![aG₀, tX₀, tS₀]) (hOpenD3.mem_nhds ⟨haG₀, htS₀, htX₀, hpos₀⟩)
  let W : Set (Obs 6) := {z | splitObs3r 3 z ∈
      ((fun x : Fin 3 → ℝ => gutTwoScaleInv3 b db (x 0) (x 1) (x 2)) '' D3) ×ˢ {w : Obs 3 | 0 < w 0}}
  have hW : W ∈ 𝓝 (joinObs3r 3 (gutTwoScaleInv3 b db aG₀ tX₀ tS₀) ![1, 1, 1]) :=
    prod_nhds_obs3r hG_nhds ((isOpen_lt continuous_const (continuous_apply 0)).mem_nhds (by simp))
  have hsub : W ⊆ π '' (f9 '' su5SharedDomain b db) := by
    rintro z ⟨⟨x, hx, hgx⟩, hz3⟩
    have hal : (0 : ℝ) < (alphaMZInvPDG : ℝ) := by unfold alphaMZInvPDG; norm_num
    have hew : (0 : ℝ) < (ewVevGeV : ℝ) := by unfold ewVevGeV; norm_num
    set K : ℝ := (4 * (alphaMZInvPDG : ℝ)) / (ewVevGeV : ℝ) ^ 2
    set vT : ℝ := Real.sqrt (z 3 / K)
    set mS : ℝ := massOfTau (x 2)
    have hc_ne := effLoopDial_massOfTau_ne_zero hx.2.1
    have hg_ne : smGluonAmp ≠ 0 := by linarith [smLoopAmps_certified_bounds.1]
    have hgam_ne : smPhotonAmp ≠ 0 := by linarith [smLoopAmps_certified_bounds.2.2]
    set aG1 : ℝ := (1 / smGluonAmp) * (loopA0_re (tauOfMass mS) * ((ewVevGeV : ℝ) ^ 2 / (2 * mS ^ 2)))
    set aD3 : ℝ := (5 / smPhotonAmp) * (loopA0_re (tauOfMass mS) * ((ewVevGeV : ℝ) ^ 2 / (2 * mS ^ 2)))
    have haG1 : aG1 ≠ 0 := mul_ne_zero (div_ne_zero one_ne_zero hg_ne) hc_ne
    have haD3 : aD3 ≠ 0 := mul_ne_zero (div_ne_zero (by norm_num) hgam_ne) hc_ne
    set lamS : ℝ := (z 4 - 1) / aG1
    set lamD : ℝ := (z 5 - 1 - deltaKappaGamma_scalarLoop 3 (5 / 9) mS lamS) / aD3
    refine ⟨f9 ![x 0, x 1, x 2, vT, lamS, lamD], ⟨![x 0, x 1, x 2, vT, lamS, lamD], hx, rfl⟩, ?_⟩
    funext i; fin_cases i
    · exact congrFun hgx 0
    · exact congrFun hgx 1
    · exact congrFun hgx 2
    · change deltaT_realTriplet (alphaMZInvPDG : ℝ) (ewVevGeV : ℝ) vT = z 3
      unfold deltaT_realTriplet; rw [Real.sq_sqrt (div_nonneg (le_of_lt (show 0 < z 3 from hz3)) (by positivity))]
      simp only [K]; field_simp [hew.ne', hal.ne']
    · change 1 + deltaKappaG_scalarLoop 1 mS lamS = z 4
      have h1 : deltaKappaG_scalarLoop 1 mS lamS = aG1 * lamS := by
        unfold deltaKappaG_scalarLoop effPortalDial; simp only [aG1]; ring
      rw [h1]; simp only [lamS]; rw [mul_div_cancel₀ _ haG1]; ring
    · change 1 + deltaKappaGamma_scalarLoop 3 (5 / 9) mS lamS + deltaKappaGamma_scalarLoop 1 5 mS lamD = z 5
      have h2 : deltaKappaGamma_scalarLoop 1 5 mS lamD = aD3 * lamD := by
        unfold deltaKappaGamma_scalarLoop effPortalDial; simp only [aD3]; ring
      rw [h2]; simp only [lamD]; rw [mul_div_cancel₀ _ haD3]; ring
  have hlow : 6 ≤ paramsOn f9 (su5SharedDomain b db) :=
    (paramDim_eq_of_mem_nhds (Filter.mem_of_superset hW hsub)).symm.trans_le (paramDim_image_le _ hπ)
  have hp : paramsOn f9 (su5SharedDomain b db) = 6 := by omega
  exact ⟨hp, by change 9 - paramsOn f9 (su5SharedDomain b db) = 3; omega⟩

/-- **Exact Shared-Mass `SU(5)` `[5,15,24,45]` Joint `Obs 9` Theorem (`paramsOn = 8`):**
proves `paramsOn = 8` and `predictionsOn = 1` on the single joint physical `Obs 9` map sharing
`M_split = massOfTau τ_split` with the `H_5 + F12` 2HDM mixing angles `(β, α)`. -/
theorem su5Shared2HDMObs9_paramsOn_eq_eight (b db : Fin 3 → ℝ)
    (hdet : (b 0 - b 1) * (db 1 - db 2) - (b 1 - b 2) * (db 0 - db 1) ≠ 0)
    {aG₀ tX₀ tS₀ : ℝ} (haG₀ : 0 < aG₀) (htS₀ : (coloredColliderTauMin : ℝ) < tS₀)
    (htX₀ : tS₀ < tX₀) (hpos₀ : gutTwoScaleInv3 b db aG₀ tX₀ tS₀ ∈ posCube3) :
    paramsOn (su5Shared2HDMPhysObs9Map b db) (su5Shared2HDMDomain b db) = 8 ∧
    predictionsOn (su5Shared2HDMPhysObs9Map b db) (su5Shared2HDMDomain b db) = 1 := by
  let fEW : (Fin 8 → ℝ) → Obs 6 := fun θ =>
    let mS := massOfTau (θ 2)
    ![0, deltaT_realTriplet (alphaMZInvPDG : ℝ) (ewVevGeV : ℝ) (θ 3),
      thdmKappaW (θ 6) (θ 7), thdmTypeIIKappaD (θ 6) (θ 7),
      twoHDMKappaG (θ 6) (θ 7) + deltaKappaG_scalarLoop 1 mS (θ 4),
      twoHDMKappaGamma (θ 6) (θ 7) +
        deltaKappaGamma_scalarLoop 3 (5 / 9) mS (θ 4) +
        deltaKappaGamma_scalarLoop 1 5 mS (θ 5)]
  have hconv := paramsOn_physObs9_eq_of_inv36
    (fInv := fun θ : Fin 8 → ℝ => gutTwoScaleInv3 b db (θ 0) (θ 1) (θ 2))
    (fEW := fEW) (D := su5Shared2HDMDomain b db) (fun _ hθ => hθ.2.2.2.1)
  change paramsOn (fun θ => physObs9OfInv36 (gutTwoScaleInv3 b db (θ 0) (θ 1) (θ 2)) (fEW θ)) _ = 8 ∧
    predictionsOn (fun θ => physObs9OfInv36 (gutTwoScaleInv3 b db (θ 0) (θ 1) (θ 2)) (fEW θ)) _ = 1
  rw [hconv.1, hconv.2]
  let f9 := fun θ : Fin 8 → ℝ => joinObs36 (gutTwoScaleInv3 b db (θ 0) (θ 1) (θ 2)) (fEW θ)
  let g : (Fin 8 → ℝ) → Obs 9 := fun u => ![u 0, u 1, u 2, 0, u 3, u 4, u 5, u 6, u 7]
  have hg : Differentiable ℝ g := by
    rw [differentiable_pi]; intro i
    fin_cases i <;> first | exact differentiable_apply _ | exact differentiable_const _
  have hfac : f9 = g ∘ fun θ => ![f9 θ 0, f9 θ 1, f9 θ 2, f9 θ 4, f9 θ 5, f9 θ 6, f9 θ 7, f9 θ 8] := by
    funext θ i; fin_cases i <;> rfl
  have hup : paramsOn f9 (su5Shared2HDMDomain b db) ≤ 8 := by
    rw [hfac]; exact paramsOn_le_of_factorOn g hg.differentiableOn _ (mapsTo_univ _ _)
  let π : Obs 9 → Obs 8 := fun y => ![y 0, y 1, y 2, y 4, y 5, y 6, y 7, y 8]
  have hπ : Differentiable ℝ π := by
    rw [differentiable_pi]; intro i; fin_cases i <;> exact differentiable_apply _
  let D3 : Set (Fin 3 → ℝ) := {x | 0 < x 0 ∧ (coloredColliderTauMin : ℝ) < x 2 ∧ x 2 < x 1 ∧
      gutTwoScaleInv3 b db (x 0) (x 1) (x 2) ∈ posCube3}
  have hOpenD3 : IsOpen D3 := by
    have hcont : Continuous (fun x : Fin 3 → ℝ => gutTwoScaleInv3 b db (x 0) (x 1) (x 2)) :=
      continuous_pi fun i => by unfold gutTwoScaleInv3; fun_prop
    exact (isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt continuous_const (continuous_apply 2)).inter
        ((isOpen_lt (continuous_apply 2) (continuous_apply 1)).inter (isOpen_posCube3.preimage hcont)))
  have hG_nhds := gutTwoScaleInv3_open_image b db hdet (x₀ := ![aG₀, tX₀, tS₀])
    (hOpenD3.mem_nhds ⟨haG₀, htS₀, htX₀, hpos₀⟩)
  let S2 : Set (Obs 5) := {w | 0 < w 0 ∧
      ![w 1, w 2] ∈ (fun θ : Fin 2 → ℝ => ![thdmKappaW (θ 0) (θ 1), thdmTypeIIKappaD (θ 0) (θ 1)]) '' twoHDMDomain}
  have hS2 : S2 ∈ 𝓝 (![1, Real.sin (Real.pi / 4), 0, 1, 1] : Obs 5) := by
    let q : Obs 5 → Obs 2 := fun w => ![w 1, w 2]
    have hq : Continuous q := continuous_pi fun i => by fin_cases i <;> exact continuous_apply _
    have h1 : {w : Obs 5 | 0 < w 0} ∈ 𝓝 (![1, Real.sin (Real.pi / 4), 0, 1, 1] : Obs 5) :=
      (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds (by simp)
    have h2 : q ⁻¹' ((fun θ : Fin 2 → ℝ => ![thdmKappaW (θ 0) (θ 1), thdmTypeIIKappaD (θ 0) (θ 1)]) '' twoHDMDomain) ∈
        𝓝 (![1, Real.sin (Real.pi / 4), 0, 1, 1] : Obs 5) := by
      refine hq.continuousAt.preimage_mem_nhds ?_
      have : (![Real.sin (Real.pi / 4), 0] : Obs 2) = q ![1, Real.sin (Real.pi / 4), 0, 1, 1] := by
        funext i; fin_cases i <;> rfl
      rw [← this]; exact twoHDM_vf_image_mem_nhds
    exact Filter.mem_of_superset (Filter.inter_mem h1 h2) fun _ hw => hw
  let W : Set (Obs 8) := {z | splitObs3r 5 z ∈
      ((fun x : Fin 3 → ℝ => gutTwoScaleInv3 b db (x 0) (x 1) (x 2)) '' D3) ×ˢ S2}
  have hW : W ∈ 𝓝 (joinObs3r 5 (gutTwoScaleInv3 b db aG₀ tX₀ tS₀) ![1, Real.sin (Real.pi / 4), 0, 1, 1]) :=
    prod_nhds_obs3r hG_nhds hS2
  have hsub : W ⊆ π '' (f9 '' su5Shared2HDMDomain b db) := by
    rintro z ⟨⟨x, hx, hgx⟩, hz3, θ2, hθ2, h2⟩
    have hal : (0 : ℝ) < (alphaMZInvPDG : ℝ) := by unfold alphaMZInvPDG; norm_num
    have hew : (0 : ℝ) < (ewVevGeV : ℝ) := by unfold ewVevGeV; norm_num
    set K : ℝ := (4 * (alphaMZInvPDG : ℝ)) / (ewVevGeV : ℝ) ^ 2
    set vT : ℝ := Real.sqrt (z 3 / K)
    set mS : ℝ := massOfTau (x 2)
    have hc_ne := effLoopDial_massOfTau_ne_zero hx.2.1
    have hg_ne : smGluonAmp ≠ 0 := by linarith [smLoopAmps_certified_bounds.1]
    have hgam_ne : smPhotonAmp ≠ 0 := by linarith [smLoopAmps_certified_bounds.2.2]
    set aG1 : ℝ := (1 / smGluonAmp) * (loopA0_re (tauOfMass mS) * ((ewVevGeV : ℝ) ^ 2 / (2 * mS ^ 2)))
    set aD3 : ℝ := (5 / smPhotonAmp) * (loopA0_re (tauOfMass mS) * ((ewVevGeV : ℝ) ^ 2 / (2 * mS ^ 2)))
    have haG1 : aG1 ≠ 0 := mul_ne_zero (div_ne_zero one_ne_zero hg_ne) hc_ne
    have haD3 : aD3 ≠ 0 := mul_ne_zero (div_ne_zero (by norm_num) hgam_ne) hc_ne
    set lamS : ℝ := (z 6 - twoHDMKappaG (θ2 0) (θ2 1)) / aG1
    set lamD : ℝ := (z 7 - twoHDMKappaGamma (θ2 0) (θ2 1) - deltaKappaGamma_scalarLoop 3 (5 / 9) mS lamS) / aD3
    refine ⟨f9 ![x 0, x 1, x 2, vT, lamS, lamD, θ2 0, θ2 1],
      ⟨![x 0, x 1, x 2, vT, lamS, lamD, θ2 0, θ2 1], ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, hθ2⟩, rfl⟩, ?_⟩
    funext i; fin_cases i
    · exact congrFun hgx 0
    · exact congrFun hgx 1
    · exact congrFun hgx 2
    · change deltaT_realTriplet (alphaMZInvPDG : ℝ) (ewVevGeV : ℝ) vT = z 3
      unfold deltaT_realTriplet; rw [Real.sq_sqrt (div_nonneg (le_of_lt (show 0 < z 3 from hz3)) (by positivity))]
      simp only [K]; field_simp [hew.ne', hal.ne']
    · exact congrFun h2 0
    · exact congrFun h2 1
    · change twoHDMKappaG (θ2 0) (θ2 1) + deltaKappaG_scalarLoop 1 mS lamS = z 6
      have h1 : deltaKappaG_scalarLoop 1 mS lamS = aG1 * lamS := by
        unfold deltaKappaG_scalarLoop effPortalDial; simp only [aG1]; ring
      rw [h1]; simp only [lamS]; rw [mul_div_cancel₀ _ haG1]; ring
    · change twoHDMKappaGamma (θ2 0) (θ2 1) + deltaKappaGamma_scalarLoop 3 (5 / 9) mS lamS +
        deltaKappaGamma_scalarLoop 1 5 mS lamD = z 7
      have h2' : deltaKappaGamma_scalarLoop 1 5 mS lamD = aD3 * lamD := by
        unfold deltaKappaGamma_scalarLoop effPortalDial; simp only [aD3]; ring
      rw [h2']; simp only [lamD]; rw [mul_div_cancel₀ _ haD3]; ring
  have hlow : 8 ≤ paramsOn f9 (su5Shared2HDMDomain b db) :=
    (paramDim_eq_of_mem_nhds (Filter.mem_of_superset hW hsub)).symm.trans_le (paramDim_image_le _ hπ)
  have hp : paramsOn f9 (su5Shared2HDMDomain b db) = 8 := by omega
  exact ⟨hp, by change 9 - paramsOn f9 (su5Shared2HDMDomain b db) = 1; omega⟩

end EverythingIsALie.Occam.Unified360V2
