/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Occam.Runs.Unified360OccamV2.JointObs9GUTMaps

/-!
# Single Joint Physical `Obs 9` Maps for Surviving `SO(10)` Models (`ε = 0`)

Constructs ONE single joint forward map onto the 9 physical observables
`Obs 9 = ![α_s, sin²θ_W, α_em⁻¹, ΔS, ΔT, κ_g, κ_γ, κ_V, κ_F]` for every surviving `SO(10)`
scalar sector — explicitly **sharing** the intermediate breaking mass scale `M_I = massOfTau τ_I`
and unified gauge coupling `g_{ZR}(α_GUT⁻¹)` between the two-scale gauge RG and the `Z - Z_R`
electroweak oblique sector (never summing separate counts!), with **zero free kinetic mixing
(`ε = 0`)**: every `SO(10)` intermediate group in the menu (`G_{422D}`, `G_{422}`, `G_{3221D}`,
`G_{3221}`, `G_{421}`) has at most one `U(1)` factor above `M_I` because `SU(2)_R` or `SU(4)_c`
embeds the other generator, so loop-induced kinetic mixing below `M_I` is computed rather than
free (the exact same gauge-origin reason as Pati–Salam):

1. **Bidoublet `SO(10)` (`10_H / 120_H / 126̄_H`):**
   `θ = ![α_GUT⁻¹, τ_X, τ_I, β, α]` (`ε = 0`) → **exact `paramsOn = 5`, `predictionsOn = 4`**
   (`so10BidoubObs9_paramsOn_eq_five`).
2. **`16_H`-Only `SO(10)` (no bidoublet):**
   `θ = ![α_GUT⁻¹, τ_X, τ_I, θ_H]` (`ε = 0`) → **exact `paramsOn = 4`, `predictionsOn = 5`**
   (`so10NoBidoubObs9_paramsOn_eq_four`).
-/

open MeasureTheory Set Filter Topology Matrix
open EverythingIsALie.Data EverythingIsALie.Likelihood EverythingIsALie.Parameters
open EverythingIsALie.Translators.OneLoopEW EverythingIsALie.Translators.U1X
open EverythingIsALie.Translators.GUTThresholdUnification

namespace EverythingIsALie.Occam.Unified360V2

/-! ## 1. Smoothness of `(ΔS_full, ΔT_full)` & Derived `Z - Z_R` Coupling Ratio -/

/-- Smoothness of `deltaSFullMatrix` and `deltaTFullMatrix` in `(mPhiSq, delta, eps)` whenever
`2 mZ0Sq < mPhiSq`, `0 < delta < sW`, `|eps| < 1/2`, and `sW < 1/2`. -/
lemma deltaSTFullMatrix_differentiableAt {alphaInv cW2 sW mZ0Sq : ℝ}
    (hsW0 : 0 < sW) (hsW_lt : sW < 1 / 2) (hm0 : 0 < mZ0Sq)
    {p : Fin 3 → ℝ} (h2m0 : 2 * mZ0Sq < p 0) (hd0 : 0 < p 1) (hds : p 1 < sW) (heps : |p 2| < 1 / 2) :
    DifferentiableAt ℝ (fun q : Fin 3 → ℝ => deltaSFullMatrix alphaInv cW2 sW mZ0Sq (q 0) (q 1) (q 2)) p ∧
    DifferentiableAt ℝ (fun q : Fin 3 → ℝ => deltaTFullMatrix alphaInv sW mZ0Sq (q 0) (q 1) (q 2)) p := by
  have heps2 : (p 2) ^ 2 < 1 / 4 := by
    have h := abs_lt.mp heps; nlinarith only [h.1, h.2]
  have heps2_1 : (p 2) ^ 2 < 1 := by linarith
  have h1m : 0 < 1 - (p 2) ^ 2 := by linarith
  have hheavy : mZ0Sq < p 0 := by linarith
  have ho := mZFull_ordering (delta := p 1) (sW := sW) hm0 hheavy heps2_1
  have hq : ∀ k : Fin 3, DifferentiableAt ℝ (fun q : Fin 3 → ℝ => q k) p := fun k => differentiable_apply k p
  have h1_d : DifferentiableAt ℝ (fun _ : Fin 3 → ℝ => (1 : ℝ)) p := differentiableAt_const (1 : ℝ)
  have hrt_d : DifferentiableAt ℝ (fun q : Fin 3 → ℝ => Real.sqrt (1 - (q 2) ^ 2)) p :=
    (h1_d.sub ((hq 2).pow 2)).sqrt h1m.ne'
  have hrt_pos : 0 < Real.sqrt (1 - (p 2) ^ 2) := Real.sqrt_pos.mpr h1m
  have hsc_d : DifferentiableAt ℝ (fun q : Fin 3 → ℝ => kinMixScale (q 2)) p :=
    (h1_d.mul (hrt_d.inv hrt_pos.ne')).congr_of_eventuallyEq (Eventually.of_forall fun q => div_eq_mul_inv _ _)
  have heta_d : DifferentiableAt ℝ (fun q : Fin 3 → ℝ => kinMixEta (q 2)) p :=
    ((hq 2).mul (hrt_d.inv hrt_pos.ne')).congr_of_eventuallyEq (Eventually.of_forall fun q => div_eq_mul_inv _ _)
  have hde_d : DifferentiableAt ℝ (fun q : Fin 3 → ℝ => deltaEffOf (q 1) sW (q 2)) p :=
    (((hq 1).sub ((hq 2).const_mul sW)).mul (hrt_d.inv hrt_pos.ne')).congr_of_eventuallyEq
      (Eventually.of_forall fun q => div_eq_mul_inv _ _)
  have hdisc_pos : 0 < zxDisc mZ0Sq (kinMixScale (p 2) ^ 2 * p 0) (deltaEffOf (p 1) sW (p 2)) := by
    unfold zxDisc
    have hs1 : 1 ≤ kinMixScale (p 2) ^ 2 := kinMixScale_sq_ge_one heps2_1
    have hpos1 : 0 < kinMixScale (p 2) ^ 2 * p 0 + (deltaEffOf (p 1) sW (p 2) ^ 2 - 1) * mZ0Sq := by
      nlinarith [sq_nonneg (deltaEffOf (p 1) sW (p 2))]
    positivity
  have hdisc_d : DifferentiableAt ℝ
      (fun q : Fin 3 → ℝ => zxDisc mZ0Sq (kinMixScale (q 2) ^ 2 * q 0) (deltaEffOf (q 1) sW (q 2))) p := by
    unfold zxDisc
    exact (((((hsc_d.pow 2).mul (hq 0)).add ((((hde_d.pow 2).sub h1_d).mul_const mZ0Sq))).pow 2).add
      (((hde_d.pow 2).const_mul 4).mul_const (mZ0Sq ^ 2)))
  have hsqD_d := hdisc_d.sqrt hdisc_pos.ne'
  have hmZ_d : DifferentiableAt ℝ (fun q : Fin 3 → ℝ => mZSqFull mZ0Sq (q 0) (q 1) sW (q 2)) p := by
    unfold mZSqFull mZSqEig
    exact (((((h1_d.add (hde_d.pow 2)).mul_const mZ0Sq).add ((hsc_d.pow 2).mul (hq 0))).sub hsqD_d).mul_const (2 : ℝ)⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => div_eq_mul_inv _ _)
  have hmZP_d : DifferentiableAt ℝ (fun q : Fin 3 → ℝ => mZPrimeSqFull mZ0Sq (q 0) (q 1) sW (q 2)) p := by
    unfold mZPrimeSqFull mZPrimeSqEig
    exact (((((h1_d.add (hde_d.pow 2)).mul_const mZ0Sq).add ((hsc_d.pow 2).mul (hq 0))).add hsqD_d).mul_const (2 : ℝ)⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => div_eq_mul_inv _ _)
  have hden1_pos : 0 < mZPrimeSqFull mZ0Sq (p 0) (p 1) sW (p 2) - mZ0Sq := sub_pos.mpr ho.2.2.2.2.1
  have htan_d : DifferentiableAt ℝ (fun q : Fin 3 → ℝ => Real.tan (xiExact mZ0Sq (q 0) (q 1) sW (q 2))) p := by
    have hEq : (fun q : Fin 3 → ℝ => Real.tan (xiExact mZ0Sq (q 0) (q 1) sW (q 2))) =
        fun q => deltaEffOf (q 1) sW (q 2) * mZ0Sq / (mZPrimeSqFull mZ0Sq (q 0) (q 1) sW (q 2) - mZ0Sq) :=
      funext fun q => Real.tan_arctan _
    rw [hEq]
    exact ((hde_d.mul_const mZ0Sq).mul ((hmZP_d.sub (differentiableAt_const mZ0Sq)).inv hden1_pos.ne')).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => div_eq_mul_inv _ _)
  have hxi_d : DifferentiableAt ℝ (fun q : Fin 3 → ℝ => xiExact mZ0Sq (q 0) (q 1) sW (q 2)) p :=
    (Real.differentiable_arctan _).comp p
      (((hde_d.mul_const mZ0Sq).mul ((hmZP_d.sub (differentiableAt_const mZ0Sq)).inv hden1_pos.ne')).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => div_eq_mul_inv _ _))
  have hk_d : DifferentiableAt ℝ (fun q : Fin 3 → ℝ => kappaZPole mZ0Sq (q 0) (q 1) sW (q 2)) p :=
    (heta_d.const_mul sW).mul htan_d
  have h1k_ne : 1 + kappaZPole mZ0Sq (p 0) (p 1) sW (p 2) ≠ 0 := by
    have hcf := deltaSTFullMatrix_closed_form (alphaInv := alphaInv) (cW2 := cW2)
      (delta := p 1) (sW := sW) hm0 hheavy heps2_1
    rw [hcf.1]
    have hrt_gt : (1 / 2 : ℝ) < Real.sqrt (1 - (p 2) ^ 2) := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have heta_bd : |kinMixEta (p 2)| < 1 := by
      unfold kinMixEta; rw [abs_div, abs_of_pos hrt_pos, div_lt_one hrt_pos]; linarith
    have hde_bd : |deltaEffOf (p 1) sW (p 2)| < 3 / 2 := by
      unfold deltaEffOf; rw [abs_div, abs_of_pos hrt_pos, div_lt_iff₀ hrt_pos]
      have h1 : |p 1 - sW * p 2| ≤ |p 1| + |sW * p 2| := abs_sub _ _
      rw [abs_of_pos hd0, abs_mul, abs_of_pos hsW0] at h1; nlinarith
    have hden_gt : mZ0Sq < mZPrimeSqFull mZ0Sq (p 0) (p 1) sW (p 2) - mZ0Sq := by
      have : p 0 ≤ mZPrimeSqFull mZ0Sq (p 0) (p 1) sW (p 2) := by
        have hs1 : 1 ≤ kinMixScale (p 2) ^ 2 := kinMixScale_sq_ge_one heps2_1
        have := ho.2.2.2.1; nlinarith
      linarith
    have hk_abs : |sW * kinMixEta (p 2) * deltaEffOf (p 1) sW (p 2) * mZ0Sq /
        (mZPrimeSqFull mZ0Sq (p 0) (p 1) sW (p 2) - mZ0Sq)| < 1 := by
      rw [abs_div, abs_of_pos hden1_pos, div_lt_one hden1_pos, abs_mul, abs_mul, abs_mul,
        abs_of_pos hsW0, abs_of_pos hm0]
      have hprod : sW * |kinMixEta (p 2)| * |deltaEffOf (p 1) sW (p 2)| < 3 / 4 := by
        have h1 : sW * |kinMixEta (p 2)| < 1 / 2 := by nlinarith [abs_nonneg (kinMixEta (p 2))]
        nlinarith [abs_nonneg (deltaEffOf (p 1) sW (p 2))]
      nlinarith
    linarith [(abs_lt.mp hk_abs).1]
  have hrhoM_d : DifferentiableAt ℝ (fun q : Fin 3 → ℝ => deltaRhoMassFull mZ0Sq (q 0) (q 1) sW (q 2)) p := by
    unfold deltaRhoMassFull
    exact (((differentiableAt_const mZ0Sq).mul (hmZ_d.inv ho.1.ne')).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => div_eq_mul_inv _ _)).sub h1_d
  have hrhoZ_d : DifferentiableAt ℝ (fun q : Fin 3 → ℝ => rhoZFull mZ0Sq (q 0) (q 1) sW (q 2)) p := by
    unfold rhoZFull
    exact ((((differentiableAt_const mZ0Sq).mul (hmZ_d.inv ho.1.ne')).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => div_eq_mul_inv _ _)).mul
      (((Real.differentiable_cos _).comp p hxi_d).pow 2)).mul ((h1_d.add hk_d).pow 2)
  have hkk_d : DifferentiableAt ℝ
      (fun q : Fin 3 → ℝ => kappaZPole mZ0Sq (q 0) (q 1) sW (q 2) / (1 + kappaZPole mZ0Sq (q 0) (q 1) sW (q 2))) p :=
    (hk_d.mul ((h1_d.add hk_d).inv h1k_ne)).congr_of_eventuallyEq (Eventually.of_forall fun _ => div_eq_mul_inv _ _)
  exact ⟨(((hkk_d.const_mul (cW2 - sW ^ 2)).sub (hrhoM_d.const_mul (sW ^ 2))).add
      ((hrhoZ_d.sub h1_d).const_mul (sW ^ 2))).const_mul (4 * cW2) |>.const_mul alphaInv,
    (hrhoZ_d.sub h1_d).const_mul alphaInv⟩

/-- Derived `Z - Z_R` mass-mixing ratio `δ(α⁻¹) = √(4π / α⁻¹) / g_Z` determined directly from
the gauge coupling (`α_GUT⁻¹` in `SO(10)` or `α_{2R}⁻¹` in Pati–Salam, zero extra coupling dial). -/
noncomputable def so10DeltaZR (aInv : ℝ) : ℝ :=
  Real.sqrt (4 * Real.pi / aInv) / (u1XRefGZ : ℝ)

lemma so10DeltaZR_pos {aInv : ℝ} (ha : 0 < aInv) : 0 < so10DeltaZR aInv := by
  unfold so10DeltaZR u1XRefGZ mzGeVPDG ewVevGeV
  have hpi := Real.pi_pos; positivity

lemma u1XRefSW_bounds : (48 / 100 : ℝ) < u1XRefSW ∧ u1XRefSW < 1 / 2 := by
  refine ⟨?_, ?_⟩
  · unfold u1XRefSW sin2ThetaWPDG; rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 48 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · unfold u1XRefSW sin2ThetaWPDG; rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma so10DeltaZR_bounds_ps {aR : ℝ} (hlo : 400 < aR) (hhi : aR < 600) :
    (1 / 6 : ℝ) < so10DeltaZR aR ∧ so10DeltaZR aR < 1 / 4 ∧ so10DeltaZR aR < u1XRefSW := by
  have hpi_lo : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_hi : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
  have hgZ_lo : (74 / 100 : ℝ) < (u1XRefGZ : ℝ) := by unfold u1XRefGZ mzGeVPDG ewVevGeV; push_cast; norm_num
  have hgZ_hi : (u1XRefGZ : ℝ) < 75 / 100 := by unfold u1XRefGZ mzGeVPDG ewVevGeV; push_cast; norm_num
  have hrat_lo : (14 / 100 : ℝ) ^ 2 < 4 * Real.pi / aR := by rw [lt_div_iff₀ (by linarith)]; nlinarith
  have hrat_hi : 4 * Real.pi / aR < (18 / 100 : ℝ) ^ 2 := by rw [div_lt_iff₀ (by linarith)]; nlinarith
  have hrt_lo : (14 / 100 : ℝ) < Real.sqrt (4 * Real.pi / aR) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14 / 100)]; exact Real.sqrt_lt_sqrt (by norm_num) hrat_lo
  have hrt_hi : Real.sqrt (4 * Real.pi / aR) < 18 / 100 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 18 / 100)]; exact Real.sqrt_lt_sqrt (by positivity) hrat_hi
  have h1 : (1 / 6 : ℝ) < so10DeltaZR aR := by unfold so10DeltaZR; rw [lt_div_iff₀ (by linarith)]; nlinarith
  have h2 : so10DeltaZR aR < 1 / 4 := by unfold so10DeltaZR; rw [div_lt_iff₀ (by linarith)]; nlinarith
  exact ⟨h1, h2, by linarith [u1XRefSW_bounds.1]⟩

lemma massOfTau_near_one_bounds {tI : ℝ} (hlo : 9 / 10 < tI) (hhi : tI < 11 / 10) :
    (1000 : ℝ) < massOfTau tI ∧ massOfTau tI < 100000 := by
  have h1 : (1000 : ℝ) < massOfTau tI :=
    lt_of_lt_of_le coloredColliderTauMin_gt_1TeV (massOfTau_mono (by unfold coloredColliderTauMin; push_cast; linarith))
  have hpi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
  have harg : 2 * Real.pi * tI ≤ (6 : ℝ) + 95 / 100 := by nlinarith
  have hexp := (Real.exp_le_exp.mpr harg).trans (exp_split_bounds 6 (r := 95 / 100) (by norm_num) (by norm_num)).2
  have hMZ : (0 : ℝ) < (pdg2024MZGeV : ℝ) := by unfold pdg2024MZGeV; norm_num
  have h2 : massOfTau tI < 100000 := by
    unfold massOfTau
    have := mul_le_mul_of_nonneg_left hexp hMZ.le
    have hnum : (pdg2024MZGeV : ℝ) * ((271829 / 100000 : ℝ) ^ 6 * ((1 - (95 / 100 : ℝ) / 16)⁻¹) ^ 16) < 100000 := by
      unfold pdg2024MZGeV; norm_num
    linarith
  exact ⟨h1, h2⟩

private lemma so10_param_triplet_zero_diffAt {k : ℕ} (i0 i2 : Fin k) {θ : Fin k → ℝ}
    (haG : 0 < θ i0) :
    DifferentiableAt ℝ (fun x : Fin k → ℝ => ![massOfTau (x i2) ^ 2, so10DeltaZR (x i0), (0 : ℝ)]) θ := by
  have hd : ∀ j : Fin k, DifferentiableAt ℝ (fun x : Fin k → ℝ => x j) θ := fun j => differentiable_apply j θ
  rw [differentiableAt_pi]; intro idx; fin_cases idx
  · change DifferentiableAt ℝ (fun x : Fin k → ℝ => ((pdg2024MZGeV : ℝ) * Real.exp (2 * Real.pi * x i2)) ^ 2) θ
    exact (((Real.differentiable_exp _).comp θ ((hd i2).const_mul (2 * Real.pi))).const_mul _).pow 2
  · change DifferentiableAt ℝ (fun x : Fin k → ℝ => Real.sqrt (4 * Real.pi / x i0) / (u1XRefGZ : ℝ)) θ
    have h4pi : 0 < 4 * Real.pi / θ i0 := div_pos (by linarith [Real.pi_pos]) haG
    have hdiv : DifferentiableAt ℝ (fun x : Fin k → ℝ => 4 * Real.pi / x i0) θ :=
      ((differentiableAt_const (4 * Real.pi)).mul ((hd i0).inv haG.ne')).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => div_eq_mul_inv _ _)
    exact ((hdiv.sqrt h4pi.ne').mul_const (u1XRefGZ : ℝ)⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => div_eq_mul_inv _ _)
  · exact differentiableAt_const (0 : ℝ)

/-! ## 2. Exact Shared-Scale `SO(10)` Joint `Obs 9` Theorems (`ε = 0`: `paramsOn = 5` & `4`) -/

/-- Physical domain for `SO(10)` with bidoublet (`10_H/120_H/126̄_H`, `ε = 0`):
`θ = ![aG, τ_X, τ_I, β, α]` sharing `M_I = massOfTau τ_I` and `g_{ZR}(aG)`. -/
def so10BidoubDomain (b db : Fin 3 → ℝ) : Set (Fin 5 → ℝ) :=
  {θ | 0 < θ 0 ∧ (coloredColliderTauMin : ℝ) < θ 2 ∧ θ 2 < θ 1 ∧
       2 * (u1XRefMZ0Sq : ℝ) < (massOfTau (θ 2)) ^ 2 ∧ so10DeltaZR (θ 0) < u1XRefSW ∧
       gutTwoScaleInv3 b db (θ 0) (θ 1) (θ 2) ∈ posCube3 ∧ ![θ 3, θ 4] ∈ twoHDMDomain}

/-- Single joint physical `Obs 9` map for bidoublet `SO(10)` models (`ε = 0`, `paramsOn = 5`). -/
noncomputable def so10BidoubPhysObs9Map (b db : Fin 3 → ℝ) (θ : Fin 5 → ℝ) : Obs 9 :=
  let mISq := (massOfTau (θ 2)) ^ 2
  let dZR := so10DeltaZR (θ 0)
  physObs9OfInv36 (gutTwoScaleInv3 b db (θ 0) (θ 1) (θ 2))
    ![deltaSFullMatrix (alphaMZInvPDG : ℝ) (cos2ThetaWPDG : ℝ) u1XRefSW (u1XRefMZ0Sq : ℝ) mISq dZR 0,
      deltaTFullMatrix (alphaMZInvPDG : ℝ) u1XRefSW (u1XRefMZ0Sq : ℝ) mISq dZR 0,
      thdmKappaW (θ 3) (θ 4), thdmTypeIIKappaD (θ 3) (θ 4),
      twoHDMKappaG (θ 3) (θ 4), twoHDMKappaGamma (θ 3) (θ 4)]

/-- Physical domain for `16_H`-only `SO(10)` (no bidoublet, `ε = 0`):
`θ = ![aG, τ_X, τ_I, θ_H]` sharing `M_I = massOfTau τ_I` and `g_{ZR}(aG)`. -/
def so10NoBidoubDomain (b db : Fin 3 → ℝ) : Set (Fin 4 → ℝ) :=
  {θ | 0 < θ 0 ∧ (coloredColliderTauMin : ℝ) < θ 2 ∧ θ 2 < θ 1 ∧
       2 * (u1XRefMZ0Sq : ℝ) < (massOfTau (θ 2)) ^ 2 ∧ so10DeltaZR (θ 0) < u1XRefSW ∧
       gutTwoScaleInv3 b db (θ 0) (θ 1) (θ 2) ∈ posCube3 ∧
       -Real.pi / 2 < θ 3 ∧ θ 3 < Real.pi / 2}

/-- Single joint physical `Obs 9` map for `16_H`-only `SO(10)` models (`ε = 0`, `paramsOn = 4`). -/
noncomputable def so10NoBidoubPhysObs9Map (b db : Fin 3 → ℝ) (θ : Fin 4 → ℝ) : Obs 9 :=
  let mISq := (massOfTau (θ 2)) ^ 2
  let dZR := so10DeltaZR (θ 0)
  physObs9OfInv36 (gutTwoScaleInv3 b db (θ 0) (θ 1) (θ 2))
    ![deltaSFullMatrix (alphaMZInvPDG : ℝ) (cos2ThetaWPDG : ℝ) u1XRefSW (u1XRefMZ0Sq : ℝ) mISq dZR 0,
      deltaTFullMatrix (alphaMZInvPDG : ℝ) u1XRefSW (u1XRefMZ0Sq : ℝ) mISq dZR 0,
      Real.cos (θ 3), Real.cos (θ 3), Real.cos (θ 3), Real.cos (θ 3)]

/-- **Exact Shared-Scale Bidoublet `SO(10)` Joint `Obs 9` Theorem (`ε = 0`: `paramsOn = 5`, `predictionsOn = 4`):**
holds for EVERY `SO(10)` intermediate chain `(b, db)` with `det(b, db) ≠ 0` and positive inverse
couplings at `(α_GUT⁻¹ = 500, τ_X = 5, τ_I = 1)`. -/
theorem so10BidoubObs9_paramsOn_eq_five (b db : Fin 3 → ℝ)
    (hdet : (b 0 - b 1) * (db 1 - db 2) - (b 1 - b 2) * (db 0 - db 1) ≠ 0)
    (hpos500 : gutTwoScaleInv3 b db 500 5 1 ∈ posCube3) :
    paramsOn (so10BidoubPhysObs9Map b db) (so10BidoubDomain b db) = 5 ∧
    predictionsOn (so10BidoubPhysObs9Map b db) (so10BidoubDomain b db) = 4 := by
  let fEW : (Fin 5 → ℝ) → Obs 6 := fun θ =>
    ![deltaSFullMatrix (alphaMZInvPDG : ℝ) (cos2ThetaWPDG : ℝ) u1XRefSW (u1XRefMZ0Sq : ℝ)
        (massOfTau (θ 2) ^ 2) (so10DeltaZR (θ 0)) 0,
      deltaTFullMatrix (alphaMZInvPDG : ℝ) u1XRefSW (u1XRefMZ0Sq : ℝ)
        (massOfTau (θ 2) ^ 2) (so10DeltaZR (θ 0)) 0,
      thdmKappaW (θ 3) (θ 4), thdmTypeIIKappaD (θ 3) (θ 4),
      twoHDMKappaG (θ 3) (θ 4), twoHDMKappaGamma (θ 3) (θ 4)]
  have hconv := paramsOn_physObs9_eq_of_inv36
    (fInv := fun θ : Fin 5 → ℝ => gutTwoScaleInv3 b db (θ 0) (θ 1) (θ 2))
    (fEW := fEW) (D := so10BidoubDomain b db) (fun _ hθ => hθ.2.2.2.2.2.1)
  change paramsOn (fun θ => physObs9OfInv36 (gutTwoScaleInv3 b db (θ 0) (θ 1) (θ 2)) (fEW θ)) _ = 5 ∧
    predictionsOn (fun θ => physObs9OfInv36 (gutTwoScaleInv3 b db (θ 0) (θ 1) (θ 2)) (fEW θ)) _ = 4
  rw [hconv.1, hconv.2]
  let f9 := fun θ : Fin 5 → ℝ => joinObs36 (gutTwoScaleInv3 b db (θ 0) (θ 1) (θ 2)) (fEW θ)
  have hm0 : (0 : ℝ) < (u1XRefMZ0Sq : ℝ) := by unfold u1XRefMZ0Sq mzGeVPDG; positivity
  have hdiff9 : DifferentiableOn ℝ f9 (so10BidoubDomain b db) := fun θ hθ => by
    have hq3 := so10_param_triplet_zero_diffAt (0 : Fin 5) 2 hθ.1
    have hST := deltaSTFullMatrix_differentiableAt (alphaInv := (alphaMZInvPDG : ℝ))
      (cW2 := (cos2ThetaWPDG : ℝ)) (by linarith [u1XRefSW_bounds.1]) u1XRefSW_bounds.2 hm0
      (p := ![massOfTau (θ 2) ^ 2, so10DeltaZR (θ 0), 0]) hθ.2.2.2.1 (so10DeltaZR_pos hθ.1)
      hθ.2.2.2.2.1 (by show |(0 : ℝ)| < 1 / 2; norm_num)
    have hpair : Differentiable ℝ (fun x : Fin 5 → ℝ => (![x 3, x 4] : Fin 2 → ℝ)) :=
      differentiable_pi.mpr fun j => by fin_cases j <;> exact differentiable_apply _
    have h2hdm : DifferentiableWithinAt ℝ (twoHDMTypeIIMap6 ∘ fun x : Fin 5 → ℝ => ![x 3, x 4])
        (so10BidoubDomain b db) θ :=
      (twoHDMTypeIIMap6_diffOn ![θ 3, θ 4] hθ.2.2.2.2.2.2).comp θ
        hpair.differentiableAt.differentiableWithinAt (fun _ hx => hx.2.2.2.2.2.2)
    have hd : ∀ j : Fin 5, DifferentiableAt ℝ (fun x : Fin 5 → ℝ => x j) θ := fun j => differentiable_apply j θ
    rw [differentiableWithinAt_pi]; intro i; fin_cases i
    · exact (((hd 0).add ((hd 1).const_mul (b 0))).add (((hd 1).sub (hd 2)).const_mul (db 0))).differentiableWithinAt
    · exact (((hd 0).add ((hd 1).const_mul (b 1))).add (((hd 1).sub (hd 2)).const_mul (db 1))).differentiableWithinAt
    · exact (((hd 0).add ((hd 1).const_mul (b 2))).add (((hd 1).sub (hd 2)).const_mul (db 2))).differentiableWithinAt
    · exact (hST.1.comp θ hq3).differentiableWithinAt
    · exact (hST.2.comp θ hq3).differentiableWithinAt
    · exact (differentiableWithinAt_pi.mp h2hdm) 2
    · exact (differentiableWithinAt_pi.mp h2hdm) 3
    · exact (differentiableWithinAt_pi.mp h2hdm) 4
    · exact (differentiableWithinAt_pi.mp h2hdm) 5
  have hup : paramsOn f9 (so10BidoubDomain b db) ≤ 5 :=
    paramsOn_le_of_factorOn f9 hdiff9 id (mapsTo_id _)
  let π : Obs 9 → Obs 5 := fun y => ![y 0, y 1, y 2, y 5, y 6]
  have hπ : Differentiable ℝ π := by rw [differentiable_pi]; intro i; fin_cases i <;> exact differentiable_apply _
  let D3 : Set (Fin 3 → ℝ) := {x | 490 < x 0 ∧ x 0 < 510 ∧ 49 / 10 < x 1 ∧ x 1 < 51 / 10 ∧
      9 / 10 < x 2 ∧ x 2 < 11 / 10 ∧ gutTwoScaleInv3 b db (x 0) (x 1) (x 2) ∈ posCube3}
  have hOpenD3 : IsOpen D3 := by
    have hcont : Continuous (fun x : Fin 3 → ℝ => gutTwoScaleInv3 b db (x 0) (x 1) (x 2)) :=
      continuous_pi fun i => by unfold gutTwoScaleInv3; fun_prop
    exact (isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt (continuous_apply 0) continuous_const).inter
        ((isOpen_lt continuous_const (continuous_apply 1)).inter
          ((isOpen_lt (continuous_apply 1) continuous_const).inter
            ((isOpen_lt continuous_const (continuous_apply 2)).inter
              ((isOpen_lt (continuous_apply 2) continuous_const).inter (isOpen_posCube3.preimage hcont))))))
  have hG_nhds : (fun x : Fin 3 → ℝ => gutTwoScaleInv3 b db (x 0) (x 1) (x 2)) '' D3 ∈
      𝓝 (gutTwoScaleInv3 b db 500 5 1) :=
    gutTwoScaleInv3_open_image b db hdet (x₀ := ![500, 5, 1])
      (hOpenD3.mem_nhds (by refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by show (9 / 10 : ℝ) < 1; norm_num, by show (1 : ℝ) < 11 / 10; norm_num, hpos500⟩))
  let W : Set (Obs 5) := {z | splitObs3r 2 z ∈
      ((fun x : Fin 3 → ℝ => gutTwoScaleInv3 b db (x 0) (x 1) (x 2)) '' D3) ×ˢ
      ((fun θ : Fin 2 → ℝ => ![thdmKappaW (θ 0) (θ 1), thdmTypeIIKappaD (θ 0) (θ 1)]) '' twoHDMDomain)}
  have hW : W ∈ 𝓝 (joinObs3r 2 (gutTwoScaleInv3 b db 500 5 1) ![Real.sin (Real.pi / 4), 0]) :=
    prod_nhds_obs3r hG_nhds twoHDM_vf_image_mem_nhds
  have hsub : W ⊆ π '' (f9 '' so10BidoubDomain b db) := by
    rintro z ⟨⟨x, hx, hgx⟩, θ2, hθ2, h2⟩
    have hd_bd := so10DeltaZR_bounds_ps (aR := x 0) (by linarith [hx.1]) (by linarith [hx.2.1])
    have hm_bd := massOfTau_near_one_bounds hx.2.2.2.2.1 hx.2.2.2.2.2.1
    have hm0_lt : (u1XRefMZ0Sq : ℝ) < 8320 := by unfold u1XRefMZ0Sq mzGeVPDG; push_cast; norm_num
    have h2m0 : 2 * (u1XRefMZ0Sq : ℝ) < massOfTau (x 2) ^ 2 := by nlinarith [hm_bd.1]
    have htI_lo : (coloredColliderTauMin : ℝ) < x 2 := by
      unfold coloredColliderTauMin; push_cast; linarith [hx.2.2.2.2.1]
    refine ⟨f9 ![x 0, x 1, x 2, θ2 0, θ2 1],
      ⟨![x 0, x 1, x 2, θ2 0, θ2 1],
       ⟨show 0 < x 0 by linarith [hx.1], htI_lo, show x 2 < x 1 by linarith [hx.2.2.1, hx.2.2.2.2.2.1],
        h2m0, hd_bd.2.2, hx.2.2.2.2.2.2, hθ2⟩, rfl⟩, ?_⟩
    funext i; fin_cases i
    · exact congrFun hgx 0
    · exact congrFun hgx 1
    · exact congrFun hgx 2
    · exact congrFun h2 0
    · exact congrFun h2 1
  have hlow : 5 ≤ paramsOn f9 (so10BidoubDomain b db) :=
    (paramDim_eq_of_mem_nhds (Filter.mem_of_superset hW hsub)).symm.trans_le (paramDim_image_le _ hπ)
  have hp : paramsOn f9 (so10BidoubDomain b db) = 5 := by omega
  exact ⟨hp, by change 9 - paramsOn f9 (so10BidoubDomain b db) = 4; omega⟩

/-- **Exact Shared-Scale `16_H`-Only `SO(10)` Joint `Obs 9` Theorem (`ε = 0`: `paramsOn = 4`, `predictionsOn = 5`):**
holds for EVERY `SO(10)` intermediate chain `(b, db)` with `det(b, db) ≠ 0` and positive inverse
couplings at `(α_GUT⁻¹ = 500, τ_X = 5, τ_I = 1)`. -/
theorem so10NoBidoubObs9_paramsOn_eq_four (b db : Fin 3 → ℝ)
    (hdet : (b 0 - b 1) * (db 1 - db 2) - (b 1 - b 2) * (db 0 - db 1) ≠ 0)
    (hpos500 : gutTwoScaleInv3 b db 500 5 1 ∈ posCube3) :
    paramsOn (so10NoBidoubPhysObs9Map b db) (so10NoBidoubDomain b db) = 4 ∧
    predictionsOn (so10NoBidoubPhysObs9Map b db) (so10NoBidoubDomain b db) = 5 := by
  let fEW : (Fin 4 → ℝ) → Obs 6 := fun θ =>
    ![deltaSFullMatrix (alphaMZInvPDG : ℝ) (cos2ThetaWPDG : ℝ) u1XRefSW (u1XRefMZ0Sq : ℝ)
        (massOfTau (θ 2) ^ 2) (so10DeltaZR (θ 0)) 0,
      deltaTFullMatrix (alphaMZInvPDG : ℝ) u1XRefSW (u1XRefMZ0Sq : ℝ)
        (massOfTau (θ 2) ^ 2) (so10DeltaZR (θ 0)) 0,
      Real.cos (θ 3), Real.cos (θ 3), Real.cos (θ 3), Real.cos (θ 3)]
  have hconv := paramsOn_physObs9_eq_of_inv36
    (fInv := fun θ : Fin 4 → ℝ => gutTwoScaleInv3 b db (θ 0) (θ 1) (θ 2))
    (fEW := fEW) (D := so10NoBidoubDomain b db) (fun _ hθ => hθ.2.2.2.2.2.1)
  change paramsOn (fun θ => physObs9OfInv36 (gutTwoScaleInv3 b db (θ 0) (θ 1) (θ 2)) (fEW θ)) _ = 4 ∧
    predictionsOn (fun θ => physObs9OfInv36 (gutTwoScaleInv3 b db (θ 0) (θ 1) (θ 2)) (fEW θ)) _ = 5
  rw [hconv.1, hconv.2]
  let f9 := fun θ : Fin 4 → ℝ => joinObs36 (gutTwoScaleInv3 b db (θ 0) (θ 1) (θ 2)) (fEW θ)
  have hm0 : (0 : ℝ) < (u1XRefMZ0Sq : ℝ) := by unfold u1XRefMZ0Sq mzGeVPDG; positivity
  have hdiff9 : DifferentiableOn ℝ f9 (so10NoBidoubDomain b db) := fun θ hθ => by
    have hq3 := so10_param_triplet_zero_diffAt (0 : Fin 4) 2 hθ.1
    have hST := deltaSTFullMatrix_differentiableAt (alphaInv := (alphaMZInvPDG : ℝ))
      (cW2 := (cos2ThetaWPDG : ℝ)) (by linarith [u1XRefSW_bounds.1]) u1XRefSW_bounds.2 hm0
      (p := ![massOfTau (θ 2) ^ 2, so10DeltaZR (θ 0), 0]) hθ.2.2.2.1 (so10DeltaZR_pos hθ.1)
      hθ.2.2.2.2.1 (by show |(0 : ℝ)| < 1 / 2; norm_num)
    have hd : ∀ j : Fin 4, DifferentiableAt ℝ (fun x : Fin 4 → ℝ => x j) θ := fun j => differentiable_apply j θ
    have hcos : DifferentiableWithinAt ℝ (fun x : Fin 4 → ℝ => Real.cos (x 3)) (so10NoBidoubDomain b db) θ :=
      ((Real.differentiable_cos _).comp θ (hd 3)).differentiableWithinAt
    rw [differentiableWithinAt_pi]; intro i; fin_cases i
    · exact (((hd 0).add ((hd 1).const_mul (b 0))).add (((hd 1).sub (hd 2)).const_mul (db 0))).differentiableWithinAt
    · exact (((hd 0).add ((hd 1).const_mul (b 1))).add (((hd 1).sub (hd 2)).const_mul (db 1))).differentiableWithinAt
    · exact (((hd 0).add ((hd 1).const_mul (b 2))).add (((hd 1).sub (hd 2)).const_mul (db 2))).differentiableWithinAt
    · exact (hST.1.comp θ hq3).differentiableWithinAt
    · exact (hST.2.comp θ hq3).differentiableWithinAt
    · exact hcos
    · exact hcos
    · exact hcos
    · exact hcos
  have hup : paramsOn f9 (so10NoBidoubDomain b db) ≤ 4 :=
    paramsOn_le_of_factorOn f9 hdiff9 id (mapsTo_id _)
  let π : Obs 9 → Obs 4 := fun y => ![y 0, y 1, y 2, y 5]
  have hπ : Differentiable ℝ π := by rw [differentiable_pi]; intro i; fin_cases i <;> exact differentiable_apply _
  let D3 : Set (Fin 3 → ℝ) := {x | 490 < x 0 ∧ x 0 < 510 ∧ 49 / 10 < x 1 ∧ x 1 < 51 / 10 ∧
      9 / 10 < x 2 ∧ x 2 < 11 / 10 ∧ gutTwoScaleInv3 b db (x 0) (x 1) (x 2) ∈ posCube3}
  have hOpenD3 : IsOpen D3 := by
    have hcont : Continuous (fun x : Fin 3 → ℝ => gutTwoScaleInv3 b db (x 0) (x 1) (x 2)) :=
      continuous_pi fun i => by unfold gutTwoScaleInv3; fun_prop
    exact (isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt (continuous_apply 0) continuous_const).inter
        ((isOpen_lt continuous_const (continuous_apply 1)).inter
          ((isOpen_lt (continuous_apply 1) continuous_const).inter
            ((isOpen_lt continuous_const (continuous_apply 2)).inter
              ((isOpen_lt (continuous_apply 2) continuous_const).inter (isOpen_posCube3.preimage hcont))))))
  have hG_nhds : (fun x : Fin 3 → ℝ => gutTwoScaleInv3 b db (x 0) (x 1) (x 2)) '' D3 ∈
      𝓝 (gutTwoScaleInv3 b db 500 5 1) :=
    gutTwoScaleInv3_open_image b db hdet (x₀ := ![500, 5, 1])
      (hOpenD3.mem_nhds (by refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by show (9 / 10 : ℝ) < 1; norm_num, by show (1 : ℝ) < 11 / 10; norm_num, hpos500⟩))
  let S1 : Set (Obs 1) := {w | 1 / 4 < w 0 ∧ w 0 < 3 / 4}
  have hS1 : S1 ∈ 𝓝 (![1 / 2] : Obs 1) :=
    ((isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt (continuous_apply 0) continuous_const)).mem_nhds ⟨by norm_num, by norm_num⟩
  let W : Set (Obs 4) := {z | splitObs3r 1 z ∈
      ((fun x : Fin 3 → ℝ => gutTwoScaleInv3 b db (x 0) (x 1) (x 2)) '' D3) ×ˢ S1}
  have hW : W ∈ 𝓝 (joinObs3r 1 (gutTwoScaleInv3 b db 500 5 1) ![1 / 2]) :=
    prod_nhds_obs3r hG_nhds hS1
  have hsub : W ⊆ π '' (f9 '' so10NoBidoubDomain b db) := by
    rintro z ⟨⟨x, hx, hgx⟩, hz3_lo, hz3_hi⟩
    have hd_bd := so10DeltaZR_bounds_ps (aR := x 0) (by linarith [hx.1]) (by linarith [hx.2.1])
    have hm_bd := massOfTau_near_one_bounds hx.2.2.2.2.1 hx.2.2.2.2.2.1
    have hm0_lt : (u1XRefMZ0Sq : ℝ) < 8320 := by unfold u1XRefMZ0Sq mzGeVPDG; push_cast; norm_num
    have h2m0 : 2 * (u1XRefMZ0Sq : ℝ) < massOfTau (x 2) ^ 2 := by nlinarith [hm_bd.1]
    have htI_lo : (coloredColliderTauMin : ℝ) < x 2 := by
      unfold coloredColliderTauMin; push_cast; linarith [hx.2.2.2.2.1]
    have hz3l : 1 / 4 < z 3 := hz3_lo
    have hz3h : z 3 < 3 / 4 := hz3_hi
    set th : ℝ := Real.arccos (z 3)
    have hth0 : 0 < th := Real.arccos_pos.mpr (by linarith only [hz3h])
    have hth1 : th < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr (by linarith only [hz3l])
    refine ⟨f9 ![x 0, x 1, x 2, th],
      ⟨![x 0, x 1, x 2, th],
       ⟨show 0 < x 0 by linarith [hx.1], htI_lo, show x 2 < x 1 by linarith [hx.2.2.1, hx.2.2.2.2.2.1],
        h2m0, hd_bd.2.2, hx.2.2.2.2.2.2, show -Real.pi / 2 < th by linarith [Real.pi_pos, hth0], hth1⟩, rfl⟩, ?_⟩
    funext i; fin_cases i
    · exact congrFun hgx 0
    · exact congrFun hgx 1
    · exact congrFun hgx 2
    · exact Real.cos_arccos (by linarith only [hz3l]) (by linarith only [hz3h])
  have hlow : 4 ≤ paramsOn f9 (so10NoBidoubDomain b db) :=
    (paramDim_eq_of_mem_nhds (Filter.mem_of_superset hW hsub)).symm.trans_le (paramDim_image_le _ hπ)
  have hp : paramsOn f9 (so10NoBidoubDomain b db) = 4 := by omega
  exact ⟨hp, by change 9 - paramsOn f9 (so10NoBidoubDomain b db) = 5; omega⟩

end EverythingIsALie.Occam.Unified360V2
