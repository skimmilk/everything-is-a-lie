/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Occam.Runs.Unified360OccamV2.JointObs9SO10PSMaps

/-!
# Single Joint Physical `Obs 9` Map for Viable Pati–Salam Models

Constructs ONE single joint forward map onto the 9 physical observables
`Obs 9 = ![α_s, sin²θ_W, α_em⁻¹, ΔS, ΔT, κ_g, κ_γ, κ_V, κ_F]` for viable Pati–Salam
`SU(4)_c × SU(2)_L × SU(2)_R` models (`12` viable models across `n_g = 1, 3`), explicitly sharing
`(α₄⁻¹, α_{2L}⁻¹, α_{2R}⁻¹, τ_PS)` between gauge matching (`patiSalamMatchMap`) and pure
mass-mixing `Z - Z_R` oblique shifts (`ε = 0`, zero abelian kinetic mixing above `M_PS`), together
with the `(1, 2, 2)` bidoublet 2HDM mixing angles `(β, α)` → **exact `paramsOn = 6`,
`predictionsOn = 3`** (`patiSalamObs9_paramsOn_eq_six`).
-/

open MeasureTheory Set Filter Topology Matrix
open EverythingIsALie.Data EverythingIsALie.Likelihood EverythingIsALie.Parameters
open EverythingIsALie.Translators.OneLoopEW EverythingIsALie.Translators.U1X
open EverythingIsALie.Translators.GUTThresholdUnification

namespace EverythingIsALie.Occam.Unified360V2

/-- Physical domain for viable Pati–Salam (`SU(4)_c × SU(2)_L × SU(2)_R` with `(1, 2, 2)` bidoublet):
`θ = ![α₄⁻¹, α_{2L}⁻¹, α_{2R}⁻¹, τ_PS, β, α]` sharing `M_PS = massOfTau τ_PS` and `g_R(α_{2R}⁻¹)`
between gauge matching (`patiSalamMatchMap`) and pure mass-mixing `Z - Z_R` oblique shifts (`ε = 0`). -/
def patiSalamDomain (b : Fin 3 → ℝ) : Set (Fin 6 → ℝ) :=
  {θ | 0 < θ 0 ∧ 0 < θ 1 ∧ 0 < θ 2 ∧ (coloredColliderTauMin : ℝ) < θ 3 ∧
       2 * (u1XRefMZ0Sq : ℝ) < (massOfTau (θ 3)) ^ 2 ∧ so10DeltaZR (θ 2) < u1XRefSW ∧
       patiSalamMatchMap b (θ 3) ![θ 0, θ 1, θ 2] ∈ posCube3 ∧ ![θ 4, θ 5] ∈ twoHDMDomain}

/-- Single joint physical `Obs 9` map for viable Pati–Salam models (`paramsOn = 6`, `ε = 0`). -/
noncomputable def patiSalamPhysObs9Map (b : Fin 3 → ℝ) (θ : Fin 6 → ℝ) : Obs 9 :=
  let mPSSq := (massOfTau (θ 3)) ^ 2
  let dZR := so10DeltaZR (θ 2)
  physObs9OfInv36 (patiSalamMatchMap b (θ 3) ![θ 0, θ 1, θ 2])
    ![deltaSFullMatrix (alphaMZInvPDG : ℝ) (cos2ThetaWPDG : ℝ) u1XRefSW (u1XRefMZ0Sq : ℝ) mPSSq dZR 0,
      deltaTFullMatrix (alphaMZInvPDG : ℝ) u1XRefSW (u1XRefMZ0Sq : ℝ) mPSSq dZR 0,
      thdmKappaW (θ 4) (θ 5), thdmTypeIIKappaD (θ 4) (θ 5),
      twoHDMKappaG (θ 4) (θ 5), twoHDMKappaGamma (θ 4) (θ 5)]

private lemma deltaTFullMatrix_zero_upper {alphaInv sW mZ0Sq mPhiSq delta : ℝ}
    (ha : 0 < alphaInv) (hm0 : 0 < mZ0Sq) (h2m0 : 2 * mZ0Sq < mPhiSq)
    (hd0 : 0 < delta) (hd_lt : delta < 1 / 4) :
    deltaTFullMatrix alphaInv sW mZ0Sq mPhiSq delta 0 ≤
      2 * alphaInv * delta ^ 2 * mZ0Sq / (mPhiSq - mZ0Sq) := by
  have hheavy : mZ0Sq < mPhiSq := by linarith
  have hcf := deltaSTFullMatrix_closed_form (alphaInv := alphaInv) (cW2 := 1) (delta := delta)
    (sW := sW) hm0 hheavy (by norm_num : (0 : ℝ) ^ 2 < 1)
  have ho := mZFull_ordering (delta := delta) (sW := sW) hm0 hheavy (by norm_num : (0 : ℝ) ^ 2 < 1)
  set mZ0 := mZSqFull mZ0Sq mPhiSq delta sW 0
  set mZP0 := mZPrimeSqFull mZ0Sq mPhiSq delta sW 0
  have hs0 : kinMixScale 0 ^ 2 = 1 := by simp [kinMixScale]
  have hd0_eq : deltaEffOf delta sW 0 = delta := by simp [deltaEffOf]
  have hk0 : sW * kinMixEta 0 * deltaEffOf delta sW 0 * mZ0Sq / (mZP0 - mZ0Sq) = 0 := by simp [kinMixEta]
  have hmZ_pos : 0 < mZ0 := ho.1
  have hmZ_le : mZ0 ≤ mZ0Sq := ho.2.1
  have hmZP_ge : mPhiSq ≤ mZP0 := by simpa [hs0] using ho.2.2.2.1
  have hgap : 0 < mZP0 - mZ0 := sub_pos.mpr ho.2.2.2.2.2.1
  have hden0 : 0 < mZP0 - mZ0Sq := sub_pos.mpr ho.2.2.2.2.1
  have hprod0 : (mZ0Sq - mZ0) * (mZP0 - mZ0Sq) = delta ^ 2 * mZ0Sq ^ 2 := by
    simpa [hd0_eq] using ho.2.2.2.2.2.2.2.2
  have hdiff_le : mZ0Sq - mZ0 ≤ delta ^ 2 * mZ0Sq ^ 2 / (mPhiSq - mZ0Sq) := by
    have h1 : mZ0Sq - mZ0 = delta ^ 2 * mZ0Sq ^ 2 / (mZP0 - mZ0Sq) := by field_simp [hden0.ne']; linarith
    rw [h1]; exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  have hmZ_gt : mZ0Sq / 2 < mZ0 := by
    have hd2 : delta ^ 2 < 1 / 16 := by nlinarith only [hd0, hd_lt]
    have : delta ^ 2 * mZ0Sq ^ 2 / (mPhiSq - mZ0Sq) < mZ0Sq / 2 := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith only [hd2, hm0, h2m0]
    linarith only [hdiff_le, this]
  have ht_eq : deltaTFullMatrix alphaInv sW mZ0Sq mPhiSq delta 0 =
      alphaInv * ((mZ0Sq - mZ0) * (mZP0 - mZ0Sq - mZ0) / (mZ0 * (mZP0 - mZ0))) := by
    rw [hcf.2.2.2.2.2, hk0]; simp only [add_zero, one_pow, mul_one]
    congr 1; field_simp [hmZ_pos.ne', hgap.ne']; ring
  have hfac : (mZ0Sq - mZ0) * (mZP0 - mZ0Sq - mZ0) / (mZ0 * (mZP0 - mZ0)) ≤ (mZ0Sq - mZ0) / mZ0 := by
    rw [div_le_div_iff₀ (mul_pos hmZ_pos hgap) hmZ_pos]
    have h0 : 0 ≤ (mZ0Sq - mZ0) * mZ0 := mul_nonneg (sub_nonneg.mpr hmZ_le) hmZ_pos.le
    nlinarith only [h0, hm0]
  have hrat : (mZ0Sq - mZ0) / mZ0 ≤ (delta ^ 2 * mZ0Sq ^ 2 / (mPhiSq - mZ0Sq)) / (mZ0Sq / 2) :=
    div_le_div₀ (by positivity) hdiff_le (by linarith) hmZ_gt.le
  have hsimp : alphaInv * ((delta ^ 2 * mZ0Sq ^ 2 / (mPhiSq - mZ0Sq)) / (mZ0Sq / 2)) =
      2 * alphaInv * delta ^ 2 * mZ0Sq / (mPhiSq - mZ0Sq) := by
    field_simp [hm0.ne', (show mPhiSq - mZ0Sq ≠ 0 by linarith)]
  rw [ht_eq, ← hsimp]
  exact mul_le_mul_of_nonneg_left (hfac.trans hrat) ha.le

private lemma massOfTau_one_and_two_bounds :
    (40000 : ℝ) < massOfTau 1 ∧ massOfTau 1 < 100000 ∧ (10 ^ 7 : ℝ) < massOfTau 2 := by
  have hpi_lo : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have h1_hi := (massOfTau_near_one_bounds (tI := 1) (by norm_num) (by norm_num)).2
  have hMZ : (91 : ℝ) < (pdg2024MZGeV : ℝ) := by unfold pdg2024MZGeV; norm_num
  have h1_lo : (40000 : ℝ) < massOfTau 1 := by
    have harg : (6 : ℝ) + 28 / 100 ≤ 2 * Real.pi * 1 := by linarith only [hpi_lo]
    have hexp := (exp_split_bounds 6 (r := 28 / 100) (by norm_num) (by norm_num)).1.trans (Real.exp_le_exp.mpr harg)
    have hnum : (40000 : ℝ) < 91 * ((271828 / 100000 : ℝ) ^ 6 * (1 + (28 / 100 : ℝ) / 16) ^ 16) := by norm_num
    unfold massOfTau
    have := mul_lt_mul_of_pos_right hMZ (by positivity : (0 : ℝ) < (271828 / 100000 : ℝ) ^ 6 * (1 + (28 / 100 : ℝ) / 16) ^ 16)
    have := mul_le_mul_of_nonneg_left hexp (by linarith only [hMZ])
    linarith only [hnum, ‹_ < (pdg2024MZGeV : ℝ) * _›, this]
  have h2_lo : (10 ^ 7 : ℝ) < massOfTau 2 := by
    have harg : (12 : ℝ) + 56 / 100 ≤ 2 * Real.pi * 2 := by linarith only [hpi_lo]
    have hexp := (exp_split_bounds 12 (r := 56 / 100) (by norm_num) (by norm_num)).1.trans (Real.exp_le_exp.mpr harg)
    have hnum : (10 ^ 7 : ℝ) < 91 * ((271828 / 100000 : ℝ) ^ 12 * (1 + (56 / 100 : ℝ) / 16) ^ 16) := by norm_num
    unfold massOfTau
    have := mul_lt_mul_of_pos_right hMZ (by positivity : (0 : ℝ) < (271828 / 100000 : ℝ) ^ 12 * (1 + (56 / 100 : ℝ) / 16) ^ 16)
    have := mul_le_mul_of_nonneg_left hexp (by linarith only [hMZ])
    linarith only [hnum, ‹_ < (pdg2024MZGeV : ℝ) * _›, this]
  exact ⟨h1_lo, h1_hi, h2_lo⟩

private lemma ps_endpoint_bounds {aR1 aR2 : ℝ}
    (ha1l : 400 < aR1) (ha1h : aR1 < 600) (ha2l : 400 < aR2) (ha2h : aR2 < 600) :
    (1 / 10 ^ 7 : ℝ) < deltaTFullMatrix (alphaMZInvPDG : ℝ) u1XRefSW (u1XRefMZ0Sq : ℝ)
        (massOfTau 1 ^ 2) (so10DeltaZR aR1) 0 ∧
    deltaTFullMatrix (alphaMZInvPDG : ℝ) u1XRefSW (u1XRefMZ0Sq : ℝ)
        (massOfTau 2 ^ 2) (so10DeltaZR aR2) 0 < 1 / 10 ^ 8 := by
  have hm_12 := massOfTau_one_and_two_bounds
  have hm0 : (0 : ℝ) < (u1XRefMZ0Sq : ℝ) := by unfold u1XRefMZ0Sq mzGeVPDG; positivity
  have hm0_bd : (8300 : ℝ) < (u1XRefMZ0Sq : ℝ) ∧ (u1XRefMZ0Sq : ℝ) < 8320 := by
    unfold u1XRefMZ0Sq mzGeVPDG; push_cast; norm_num
  have hd1 := so10DeltaZR_bounds_ps ha1l ha1h
  have hd2 := so10DeltaZR_bounds_ps ha2l ha2h
  have hm1_sq_lo : (40000 : ℝ) ^ 2 < massOfTau 1 ^ 2 := pow_lt_pow_left₀ hm_12.1 (by norm_num) (by norm_num)
  have hm1_sq_hi : massOfTau 1 ^ 2 < (100000 : ℝ) ^ 2 := pow_lt_pow_left₀ hm_12.2.1 (by linarith only [hm_12.1]) (by norm_num)
  have hm2_sq_lo : (10 ^ 7 : ℝ) ^ 2 < massOfTau 2 ^ 2 := pow_lt_pow_left₀ hm_12.2.2 (by norm_num) (by norm_num)
  have h2m1 : 2 * (u1XRefMZ0Sq : ℝ) < massOfTau 1 ^ 2 := by linarith only [hm1_sq_lo, hm0_bd.2]
  have h2m2 : 2 * (u1XRefMZ0Sq : ℝ) < massOfTau 2 ^ 2 := by linarith only [hm2_sq_lo, hm0_bd.2]
  constructor
  · have hsurj1 := deltaTFullMatrix_surj_Ioo_eps (alphaInv := (alphaMZInvPDG : ℝ))
      (by unfold alphaMZInvPDG; norm_num) (by linarith [u1XRefSW_bounds.1]) hm0 h2m1 (by linarith only [hd1.1]) hd1.2.2
    have hd1_sq_hi : so10DeltaZR aR1 ^ 2 < 1 := by nlinarith only [hd1.1, hd1.2.1]
    have hden1 : massOfTau 1 ^ 2 + (1 + so10DeltaZR aR1 ^ 2) * (u1XRefMZ0Sq : ℝ) < 2 * 10 ^ 10 := by
      nlinarith only [hm1_sq_hi, hd1_sq_hi, hm0_bd.2]
    have hden : (massOfTau 1 ^ 2 + (1 + so10DeltaZR aR1 ^ 2) * (u1XRefMZ0Sq : ℝ)) ^ 2 < (2 * 10 ^ 10 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hden1 (by positivity) (by norm_num)
    have hd1_sq_lo : (1 / 36 : ℝ) < so10DeltaZR aR1 ^ 2 := by nlinarith only [hd1.1]
    have hsub1 : (15 * 10 ^ 8 : ℝ) < massOfTau 1 ^ 2 - 2 * (u1XRefMZ0Sq : ℝ) := by linarith only [hm1_sq_lo, hm0_bd.2]
    have hnum : (1 / 36 : ℝ) * 8300 * (15 * 10 ^ 8) <
        so10DeltaZR aR1 ^ 2 * (u1XRefMZ0Sq : ℝ) * (massOfTau 1 ^ 2 - 2 * (u1XRefMZ0Sq : ℝ)) :=
      mul_lt_mul'' (mul_lt_mul'' hd1_sq_lo hm0_bd.1 (by norm_num) (by norm_num)) hsub1 (by norm_num) (by norm_num)
    have ha_gt : (127 : ℝ) < (alphaMZInvPDG : ℝ) := by unfold alphaMZInvPDG; norm_num
    have hdiv : (1 / 36 : ℝ) * 8300 * (15 * 10 ^ 8) / (2 * 10 ^ 10 : ℝ) ^ 2 <
        so10DeltaZR aR1 ^ 2 * (u1XRefMZ0Sq : ℝ) * (massOfTau 1 ^ 2 - 2 * (u1XRefMZ0Sq : ℝ)) /
        ((massOfTau 1 ^ 2 + (1 + so10DeltaZR aR1 ^ 2) * (u1XRefMZ0Sq : ℝ)) ^ 2) :=
      lt_trans (div_lt_div_of_pos_right hnum (by positivity))
        (div_lt_div_of_pos_left (by linarith only [hnum]) (by positivity) hden)
    have hbase : (1 / 10 ^ 7 : ℝ) < 127 * ((1 / 36 : ℝ) * 8300 * (15 * 10 ^ 8) / (2 * 10 ^ 10 : ℝ) ^ 2) := by norm_num
    have hmul := mul_lt_mul'' ha_gt hdiv (by norm_num) (by positivity)
    linarith only [hbase, hmul, hsurj1.1]
  · have hup2 := deltaTFullMatrix_zero_upper (alphaInv := (alphaMZInvPDG : ℝ)) (sW := u1XRefSW)
      (by unfold alphaMZInvPDG; norm_num) hm0 h2m2 (by linarith only [hd2.1]) hd2.2.1
    have ha_pos : (0 : ℝ) < (alphaMZInvPDG : ℝ) := by unfold alphaMZInvPDG; norm_num
    have ha_lt : (alphaMZInvPDG : ℝ) < 128 := by unfold alphaMZInvPDG; norm_num
    have hden_gt : (9 * 10 ^ 13 : ℝ) < massOfTau 2 ^ 2 - (u1XRefMZ0Sq : ℝ) := by linarith only [hm2_sq_lo, hm0_bd.2]
    have hd2_pos : (0 : ℝ) < so10DeltaZR aR2 ^ 2 := sq_pos_of_pos (by linarith only [hd2.1])
    have hd2_sq : so10DeltaZR aR2 ^ 2 < 1 / 16 := by nlinarith only [hd2.1, hd2.2.1]
    have hnum_lt : 2 * (alphaMZInvPDG : ℝ) * so10DeltaZR aR2 ^ 2 * (u1XRefMZ0Sq : ℝ) < 2 * 128 * (1 / 16) * 8320 := by
      have h1 : 2 * (alphaMZInvPDG : ℝ) < 2 * 128 := by linarith only [ha_lt]
      have h2 := mul_lt_mul'' h1 hd2_sq (by linarith only [ha_pos]) hd2_pos.le
      exact mul_lt_mul'' h2 hm0_bd.2 (mul_nonneg (by linarith only [ha_pos]) hd2_pos.le) hm0.le
    have hdiv_lt : 2 * (alphaMZInvPDG : ℝ) * so10DeltaZR aR2 ^ 2 * (u1XRefMZ0Sq : ℝ) /
        (massOfTau 2 ^ 2 - (u1XRefMZ0Sq : ℝ)) < (2 * 128 * (1 / 16) * 8320) / (9 * 10 ^ 13) :=
      lt_trans (div_lt_div_of_pos_left (mul_pos (mul_pos (by linarith only [ha_pos]) hd2_pos) hm0) (by norm_num) hden_gt)
        (div_lt_div_of_pos_right hnum_lt (by norm_num))
    have hbase : (2 * 128 * (1 / 16) * 8320 : ℝ) / (9 * 10 ^ 13) < 1 / 10 ^ 8 := by norm_num
    linarith only [hup2, hdiv_lt, hbase]

/-- **Exact Shared-Scale Pati–Salam Joint `Obs 9` Theorem (`paramsOn = 6`, `predictionsOn = 3`):**
holds for EVERY SM 1-loop beta-function vector `b` with `|b i| ≤ 10` (covering both `n_g = 1`
and `n_g = 3`), with NO artificial kinetic mixing (`ε = 0`) and genuinely varying `τ_PS`. -/
theorem patiSalamObs9_paramsOn_eq_six (b : Fin 3 → ℝ) (hb : ∀ i : Fin 3, |b i| ≤ 10) :
    paramsOn (patiSalamPhysObs9Map b) (patiSalamDomain b) = 6 ∧
    predictionsOn (patiSalamPhysObs9Map b) (patiSalamDomain b) = 3 := by
  let fEW : (Fin 6 → ℝ) → Obs 6 := fun θ =>
    ![deltaSFullMatrix (alphaMZInvPDG : ℝ) (cos2ThetaWPDG : ℝ) u1XRefSW (u1XRefMZ0Sq : ℝ)
        (massOfTau (θ 3) ^ 2) (so10DeltaZR (θ 2)) 0,
      deltaTFullMatrix (alphaMZInvPDG : ℝ) u1XRefSW (u1XRefMZ0Sq : ℝ)
        (massOfTau (θ 3) ^ 2) (so10DeltaZR (θ 2)) 0,
      thdmKappaW (θ 4) (θ 5), thdmTypeIIKappaD (θ 4) (θ 5),
      twoHDMKappaG (θ 4) (θ 5), twoHDMKappaGamma (θ 4) (θ 5)]
  have hconv := paramsOn_physObs9_eq_of_inv36
    (fInv := fun θ : Fin 6 → ℝ => patiSalamMatchMap b (θ 3) ![θ 0, θ 1, θ 2])
    (fEW := fEW) (D := patiSalamDomain b) (fun _ hθ => hθ.2.2.2.2.2.2.1)
  change paramsOn (fun θ => physObs9OfInv36 (patiSalamMatchMap b (θ 3) ![θ 0, θ 1, θ 2]) (fEW θ)) _ = 6 ∧
    predictionsOn (fun θ => physObs9OfInv36 (patiSalamMatchMap b (θ 3) ![θ 0, θ 1, θ 2]) (fEW θ)) _ = 3
  rw [hconv.1, hconv.2]
  let f9 := fun θ : Fin 6 → ℝ => joinObs36 (patiSalamMatchMap b (θ 3) ![θ 0, θ 1, θ 2]) (fEW θ)
  have hm0 : (0 : ℝ) < (u1XRefMZ0Sq : ℝ) := by unfold u1XRefMZ0Sq mzGeVPDG; positivity
  have hdiff9 : DifferentiableOn ℝ f9 (patiSalamDomain b) := fun θ hθ => by
    have hq3 : DifferentiableAt ℝ (fun x : Fin 6 → ℝ => ![massOfTau (x 3) ^ 2, so10DeltaZR (x 2), (0 : ℝ)]) θ := by
      have hd : ∀ j : Fin 6, DifferentiableAt ℝ (fun x : Fin 6 → ℝ => x j) θ := fun j => differentiable_apply j θ
      rw [differentiableAt_pi]; intro idx; fin_cases idx
      · change DifferentiableAt ℝ (fun x : Fin 6 → ℝ => ((pdg2024MZGeV : ℝ) * Real.exp (2 * Real.pi * x 3)) ^ 2) θ
        exact (((Real.differentiable_exp _).comp θ ((hd 3).const_mul (2 * Real.pi))).const_mul _).pow 2
      · change DifferentiableAt ℝ (fun x : Fin 6 → ℝ => Real.sqrt (4 * Real.pi / x 2) / (u1XRefGZ : ℝ)) θ
        have h4pi : 0 < 4 * Real.pi / θ 2 := div_pos (by linarith [Real.pi_pos]) hθ.2.2.1
        have hdiv : DifferentiableAt ℝ (fun x : Fin 6 → ℝ => 4 * Real.pi / x 2) θ :=
          ((differentiableAt_const (4 * Real.pi)).mul ((hd 2).inv hθ.2.2.1.ne')).congr_of_eventuallyEq
            (Eventually.of_forall fun _ => div_eq_mul_inv _ _)
        exact ((hdiv.sqrt h4pi.ne').mul_const (u1XRefGZ : ℝ)⁻¹).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => div_eq_mul_inv _ _)
      · exact differentiableAt_const (0 : ℝ)
    have hST := deltaSTFullMatrix_differentiableAt (alphaInv := (alphaMZInvPDG : ℝ))
      (cW2 := (cos2ThetaWPDG : ℝ)) (by linarith [u1XRefSW_bounds.1]) u1XRefSW_bounds.2 hm0
      (p := ![massOfTau (θ 3) ^ 2, so10DeltaZR (θ 2), 0]) hθ.2.2.2.2.1 (so10DeltaZR_pos hθ.2.2.1)
      hθ.2.2.2.2.2.1 (by show |(0 : ℝ)| < 1 / 2; norm_num)
    have hpair : Differentiable ℝ (fun x : Fin 6 → ℝ => (![x 4, x 5] : Fin 2 → ℝ)) :=
      differentiable_pi.mpr fun j => by fin_cases j <;> exact differentiable_apply _
    have h2hdm : DifferentiableWithinAt ℝ (twoHDMTypeIIMap6 ∘ fun x : Fin 6 → ℝ => ![x 4, x 5])
        (patiSalamDomain b) θ :=
      (twoHDMTypeIIMap6_diffOn ![θ 4, θ 5] hθ.2.2.2.2.2.2.2).comp θ
        hpair.differentiableAt.differentiableWithinAt (fun _ hx => hx.2.2.2.2.2.2.2)
    have hd : ∀ j : Fin 6, DifferentiableAt ℝ (fun x : Fin 6 → ℝ => x j) θ := fun j => differentiable_apply j θ
    rw [differentiableWithinAt_pi]; intro i; fin_cases i
    · change DifferentiableWithinAt ℝ (fun x : Fin 6 → ℝ => (2 / 5 : ℝ) * x 0 + (3 / 5 : ℝ) * x 2 + b 0 * x 3) _ θ
      exact ((((hd 0).const_mul (2 / 5)).add ((hd 2).const_mul (3 / 5))).add ((hd 3).const_mul (b 0))).differentiableWithinAt
    · change DifferentiableWithinAt ℝ (fun x : Fin 6 → ℝ => x 1 + b 1 * x 3) _ θ
      exact ((hd 1).add ((hd 3).const_mul (b 1))).differentiableWithinAt
    · change DifferentiableWithinAt ℝ (fun x : Fin 6 → ℝ => x 0 + b 2 * x 3) _ θ
      exact ((hd 0).add ((hd 3).const_mul (b 2))).differentiableWithinAt
    · exact (hST.1.comp θ hq3).differentiableWithinAt
    · exact (hST.2.comp θ hq3).differentiableWithinAt
    · exact (differentiableWithinAt_pi.mp h2hdm) 2
    · exact (differentiableWithinAt_pi.mp h2hdm) 3
    · exact (differentiableWithinAt_pi.mp h2hdm) 4
    · exact (differentiableWithinAt_pi.mp h2hdm) 5
  have hup : paramsOn f9 (patiSalamDomain b) ≤ 6 :=
    paramsOn_le_of_factorOn f9 hdiff9 id (mapsTo_id _)
  let π : Obs 9 → Obs 6 := fun y => ![y 0, y 1, y 2, y 4, y 5, y 6]
  have hπ : Differentiable ℝ π := by rw [differentiable_pi]; intro i; fin_cases i <;> exact differentiable_apply _
  let Y3 : Set (Obs 3) := {y | 490 < y 0 ∧ y 0 < 510 ∧ 490 < y 1 ∧ y 1 < 510 ∧ 490 < y 2 ∧ y 2 < 510}
  have hY3 : Y3 ∈ 𝓝 (![500, 500, 500] : Obs 3) :=
    ((isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt (continuous_apply 0) continuous_const).inter
        ((isOpen_lt continuous_const (continuous_apply 1)).inter
          ((isOpen_lt (continuous_apply 1) continuous_const).inter
            ((isOpen_lt continuous_const (continuous_apply 2)).inter
              (isOpen_lt (continuous_apply 2) continuous_const)))))).mem_nhds
      (by refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by show (490 : ℝ) < 500; norm_num, by show (500 : ℝ) < 510; norm_num⟩)
  let S2 : Set (Obs 3) := {w | (1 / 10 ^ 8 : ℝ) < w 0 ∧ w 0 < 1 / 10 ^ 7 ∧
      ![w 1, w 2] ∈ (fun θ : Fin 2 → ℝ => ![thdmKappaW (θ 0) (θ 1), thdmTypeIIKappaD (θ 0) (θ 1)]) '' twoHDMDomain}
  have hS2 : S2 ∈ 𝓝 (![5 / 10 ^ 8, Real.sin (Real.pi / 4), 0] : Obs 3) := by
    let q : Obs 3 → Obs 2 := fun w => ![w 1, w 2]
    have hq : Continuous q := continuous_pi fun i => by fin_cases i <;> exact continuous_apply _
    have h1 : {w : Obs 3 | (1 / 10 ^ 8 : ℝ) < w 0 ∧ w 0 < 1 / 10 ^ 7} ∈
        𝓝 (![5 / 10 ^ 8, Real.sin (Real.pi / 4), 0] : Obs 3) :=
      ((isOpen_lt continuous_const (continuous_apply 0)).inter
        (isOpen_lt (continuous_apply 0) continuous_const)).mem_nhds (by norm_num)
    have h2 : q ⁻¹' ((fun θ : Fin 2 → ℝ => ![thdmKappaW (θ 0) (θ 1), thdmTypeIIKappaD (θ 0) (θ 1)]) '' twoHDMDomain) ∈
        𝓝 (![5 / 10 ^ 8, Real.sin (Real.pi / 4), 0] : Obs 3) := by
      refine hq.continuousAt.preimage_mem_nhds ?_
      have : (![Real.sin (Real.pi / 4), 0] : Obs 2) = q ![5 / 10 ^ 8, Real.sin (Real.pi / 4), 0] := by
        funext i; fin_cases i <;> rfl
      rw [← this]; exact twoHDM_vf_image_mem_nhds
    exact Filter.mem_of_superset (Filter.inter_mem h1 h2) fun _ ⟨⟨ha, hb⟩, hc⟩ => ⟨ha, hb, hc⟩
  let W : Set (Obs 6) := {z | splitObs3r 3 z ∈ Y3 ×ˢ S2}
  have hW : W ∈ 𝓝 (joinObs3r 3 ![500, 500, 500] ![5 / 10 ^ 8, Real.sin (Real.pi / 4), 0]) :=
    prod_nhds_obs3r hY3 hS2
  have hsub : W ⊆ π '' (f9 '' patiSalamDomain b) := by
    rintro z ⟨⟨hy0l, hy0h, hy1l, hy1h, hy2l, hy2h⟩, hz3_l, hz3_h, θ2, hθ2, h2⟩
    have hz0l : 490 < z 0 := hy0l; have hz0h : z 0 < 510 := hy0h
    have hz1l : 490 < z 1 := hy1l; have hz1h : z 1 < 510 := hy1h
    have hz2l : 490 < z 2 := hy2l; have hz2h : z 2 < 510 := hy2h
    let a4Of : ℝ → ℝ := fun t => z 2 - b 2 * t
    let a2LOf : ℝ → ℝ := fun t => z 1 - b 1 * t
    let a2ROf : ℝ → ℝ := fun t => (5 / 3 : ℝ) * (z 0 - b 0 * t) - (2 / 3 : ℝ) * (z 2 - b 2 * t)
    have hb0 := abs_le.mp (hb 0); have hb1 := abs_le.mp (hb 1); have hb2 := abs_le.mp (hb 2)
    have ha_bounds : ∀ t ∈ Set.Icc (1 : ℝ) 2,
        0 < a4Of t ∧ 0 < a2LOf t ∧ 400 < a2ROf t ∧ a2ROf t < 600 := fun t ht => by
      have h0t : -20 ≤ b 0 * t ∧ b 0 * t ≤ 20 := ⟨by nlinarith only [hb0.1, ht.1, ht.2], by nlinarith only [hb0.2, ht.1, ht.2]⟩
      have h1t : -20 ≤ b 1 * t ∧ b 1 * t ≤ 20 := ⟨by nlinarith only [hb1.1, ht.1, ht.2], by nlinarith only [hb1.2, ht.1, ht.2]⟩
      have h2t : -20 ≤ b 2 * t ∧ b 2 * t ≤ 20 := ⟨by nlinarith only [hb2.1, ht.1, ht.2], by nlinarith only [hb2.2, ht.1, ht.2]⟩
      exact ⟨by dsimp only [a4Of]; linarith only [hz2l, h2t.2],
        by dsimp only [a2LOf]; linarith only [hz1l, h1t.2],
        by dsimp only [a2ROf]; linarith only [hz0l, hz2h, h0t.2, h2t.1],
        by dsimp only [a2ROf]; linarith only [hz0h, hz2l, h0t.1, h2t.2]⟩
    have hm_12 := massOfTau_one_and_two_bounds
    have hm0_lt : (u1XRefMZ0Sq : ℝ) < 8320 := by unfold u1XRefMZ0Sq mzGeVPDG; push_cast; norm_num
    let gT : ℝ → ℝ := fun t => deltaTFullMatrix (alphaMZInvPDG : ℝ) u1XRefSW (u1XRefMZ0Sq : ℝ)
      (massOfTau t ^ 2) (so10DeltaZR (a2ROf t)) 0
    have hcont : ContinuousOn gT (Set.Icc 1 2) := fun t ht => by
      have hab := ha_bounds t ht
      have hmt : (40000 : ℝ) < massOfTau t := lt_of_lt_of_le hm_12.1 (massOfTau_mono ht.1)
      have hmt2 : (40000 : ℝ) ^ 2 < massOfTau t ^ 2 := pow_lt_pow_left₀ hmt (by norm_num) (by norm_num)
      have h2m : 2 * (u1XRefMZ0Sq : ℝ) < massOfTau t ^ 2 := by linarith only [hmt2, hm0_lt]
      have hdbd := so10DeltaZR_bounds_ps hab.2.2.1 hab.2.2.2
      have hST := deltaSTFullMatrix_differentiableAt (alphaInv := (alphaMZInvPDG : ℝ))
        (cW2 := (cos2ThetaWPDG : ℝ)) (by linarith [u1XRefSW_bounds.1]) u1XRefSW_bounds.2 hm0
        (p := ![massOfTau t ^ 2, so10DeltaZR (a2ROf t), 0]) h2m (show 0 < so10DeltaZR (a2ROf t) by linarith only [hdbd.1]) hdbd.2.2
        (by show |(0 : ℝ)| < 1 / 2; norm_num)
      have htrip : DifferentiableAt ℝ (fun u : ℝ => ![massOfTau u ^ 2, so10DeltaZR (a2ROf u), (0 : ℝ)]) t := by
        rw [differentiableAt_pi]; intro idx; fin_cases idx
        · change DifferentiableAt ℝ (fun u : ℝ => ((pdg2024MZGeV : ℝ) * Real.exp (2 * Real.pi * u)) ^ 2) t
          exact (((Real.differentiable_exp _).comp t (differentiableAt_id.const_mul (2 * Real.pi))).const_mul _).pow 2
        · change DifferentiableAt ℝ (fun u : ℝ => Real.sqrt (4 * Real.pi / a2ROf u) / (u1XRefGZ : ℝ)) t
          have haR_d : DifferentiableAt ℝ a2ROf t :=
            (((differentiableAt_const (z 0)).sub (differentiableAt_id.const_mul (b 0))).const_mul (5 / 3)).sub
              (((differentiableAt_const (z 2)).sub (differentiableAt_id.const_mul (b 2))).const_mul (2 / 3))
          have h4pi : 0 < 4 * Real.pi / a2ROf t := div_pos (by linarith [Real.pi_pos]) (by linarith only [hab.2.2.1])
          have hdiv : DifferentiableAt ℝ (fun u : ℝ => 4 * Real.pi / a2ROf u) t :=
            ((differentiableAt_const (4 * Real.pi)).mul (haR_d.inv (by linarith only [hab.2.2.1]))).congr_of_eventuallyEq
              (Eventually.of_forall fun _ => div_eq_mul_inv _ _)
          exact ((hdiv.sqrt h4pi.ne').mul_const (u1XRefGZ : ℝ)⁻¹).congr_of_eventuallyEq
            (Eventually.of_forall fun _ => div_eq_mul_inv _ _)
        · exact differentiableAt_const (0 : ℝ)
      exact (hST.2.comp t htrip).continuousAt.continuousWithinAt
    have hab1 := ha_bounds 1 ⟨le_rfl, by norm_num⟩
    have hab2 := ha_bounds 2 ⟨by norm_num, le_rfl⟩
    have hend := ps_endpoint_bounds hab1.2.2.1 hab1.2.2.2 hab2.2.2.1 hab2.2.2.2
    obtain ⟨tPS, htPS, hTeq⟩ := intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2) hcont
      ⟨(lt_trans hend.2 hz3_l).le, (lt_trans hz3_h hend.1).le⟩
    have hab := ha_bounds tPS htPS
    have hdPS := so10DeltaZR_bounds_ps hab.2.2.1 hab.2.2.2
    have hmt : (40000 : ℝ) < massOfTau tPS := lt_of_lt_of_le hm_12.1 (massOfTau_mono htPS.1)
    have hmt2 : (40000 : ℝ) ^ 2 < massOfTau tPS ^ 2 := pow_lt_pow_left₀ hmt (by norm_num) (by norm_num)
    have h2m : 2 * (u1XRefMZ0Sq : ℝ) < massOfTau tPS ^ 2 := by linarith only [hmt2, hm0_lt]
    have hmatch : patiSalamMatchMap b tPS ![a4Of tPS, a2LOf tPS, a2ROf tPS] = ![z 0, z 1, z 2] := by
      funext i; fin_cases i
      · change (2 / 5 : ℝ) * a4Of tPS + (3 / 5 : ℝ) * a2ROf tPS + b 0 * tPS = z 0; simp only [a4Of, a2ROf]; ring
      · change a2LOf tPS + b 1 * tPS = z 1; simp only [a2LOf]; ring
      · change a4Of tPS + b 2 * tPS = z 2; simp only [a4Of]; ring
    have hpos_m : patiSalamMatchMap b tPS ![a4Of tPS, a2LOf tPS, a2ROf tPS] ∈ posCube3 := by
      rw [hmatch]; intro i; fin_cases i
      · show 0 < z 0; linarith only [hz0l]
      · show 0 < z 1; linarith only [hz1l]
      · show 0 < z 2; linarith only [hz2l]
    have ht_lo : (coloredColliderTauMin : ℝ) < tPS := by
      unfold coloredColliderTauMin; push_cast; linarith only [htPS.1]
    refine ⟨f9 ![a4Of tPS, a2LOf tPS, a2ROf tPS, tPS, θ2 0, θ2 1],
      ⟨![a4Of tPS, a2LOf tPS, a2ROf tPS, tPS, θ2 0, θ2 1],
       ⟨hab.1, hab.2.1, show 0 < a2ROf tPS by linarith only [hab.2.2.1], ht_lo, h2m, hdPS.2.2, hpos_m, hθ2⟩, rfl⟩, ?_⟩
    funext i; fin_cases i
    · exact congrFun hmatch 0
    · exact congrFun hmatch 1
    · exact congrFun hmatch 2
    · exact hTeq
    · exact congrFun h2 0
    · exact congrFun h2 1
  have hlow : 6 ≤ paramsOn f9 (patiSalamDomain b) :=
    (paramDim_eq_of_mem_nhds (Filter.mem_of_superset hW hsub)).symm.trans_le (paramDim_image_le _ hπ)
  have hp : paramsOn f9 (patiSalamDomain b) = 6 := by omega
  exact ⟨hp, by change 9 - paramsOn f9 (patiSalamDomain b) = 3; omega⟩

end EverythingIsALie.Occam.Unified360V2
