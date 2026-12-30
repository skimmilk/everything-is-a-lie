/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Translators.Models.GUTThresholdUnification.MultipletBranchings

/-!
# Certified Proton-Decay & Collider-Floor Threshold Enclosures

Links rational RG running lengths `τ_X = ln(M_X / M_Z) / (2π)` and inverse unified couplings
`α_GUT⁻¹` directly to physical mass scales `massOfTau τ_X`, the Super-K 2020 fixed-mixing
proton-decay bound (`superKProtonLimit`, `2.4 × 10^{34} yr` for `p → e⁺ π⁰`), the free-fermion-
mixing bounds `SatisfiesFreeMixingSK2004` (`4.3 × 10^{14} √α_GUT GeV`, `arXiv:hep-ph/0410198`
eq. (10)) and `SatisfiesFreeMixingSK2020` (rescaled to Super-K 2020), and the `1 TeV` LHC
collider floor `coloredColliderTauMin = 39/100`.
-/

namespace EverythingIsALie.Translators.GUTThresholdUnification
open EverythingIsALie.Data
open EverythingIsALie.Likelihood

private lemma protonLifetimeYr_mono {M₁ M₂ aInv₁ aInv₂ : ℝ}
    (hM0 : 0 ≤ M₁) (hM : M₁ ≤ M₂) (ha0 : 0 < aInv₁) (ha : aInv₁ ≤ aInv₂) :
    protonLifetimeYr M₁ (1 / aInv₁) ≤ protonLifetimeYr M₂ (1 / aInv₂) := by
  have ha2 : 0 < aInv₂ := lt_of_lt_of_le ha0 ha
  have hrew : ∀ (M aInv : ℝ), aInv ≠ 0 →
      protonLifetimeYr M (1 / aInv) =
        M ^ 4 * aInv ^ 2 * ((protonCHadYr : ℝ) / (protonMassGeV : ℝ) ^ 5) := fun M aInv haN => by
    unfold protonLifetimeYr; field_simp [haN]
  rw [hrew M₁ aInv₁ ha0.ne', hrew M₂ aInv₂ ha2.ne']
  have hc : (0 : ℝ) < (protonCHadYr : ℝ) / (protonMassGeV : ℝ) ^ 5 := by
    unfold protonCHadYr protonMassGeV; positivity
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ hM0 hM 4) (pow_le_pow_left₀ ha0.le ha 2)
      (sq_nonneg aInv₁) (pow_nonneg (hM0.trans hM) 4)) hc.le

lemma superK_satisfiedBy_iff (v : ℝ) :
    superKProtonLimit.satisfiedBy v ↔ (superKProtonLimit.bound : ℝ) ≤ v := Iff.rfl

private lemma massOfTau_le_of_exp_split {τX τCap r MCap : ℝ} (n : ℕ)
    (hτ : τX ≤ τCap) (h0 : 0 ≤ r) (h1 : r < 1)
    (harg : 2 * (31416 / 10000 : ℝ) * τCap ≤ (n : ℝ) + r)
    (hnum : (pdg2024MZGeV : ℝ) * ((271829 / 100000 : ℝ) ^ n * ((1 - r / 16)⁻¹) ^ 16) ≤ MCap) :
    massOfTau τX ≤ MCap := by
  have hpi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have h0τ : 2 * Real.pi * τX ≤ (n : ℝ) + r := by
    have ha : 2 * Real.pi * τX ≤ 2 * Real.pi * τCap :=
      mul_le_mul_of_nonneg_left hτ (by linarith [Real.pi_pos])
    by_cases hc : 0 ≤ τCap
    · nlinarith
    · linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith [Real.pi_pos] : (0 : ℝ) ≤ 2 * Real.pi)
        (le_of_not_ge hc)]
  have hMZ : (0 : ℝ) < (pdg2024MZGeV : ℝ) := by unfold pdg2024MZGeV; norm_num
  have hbd := (exp_split_bounds n h0 h1).2
  unfold massOfTau
  exact (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr h0τ).trans hbd) hMZ.le).trans hnum

private lemma massOfTau_ge_of_exp_split {τX τFloor r MFloor : ℝ} (n : ℕ)
    (hτ : τFloor ≤ τX) (h0 : 0 ≤ r) (h1 : r < 1) (hFloor0 : 0 ≤ τFloor)
    (harg : (n : ℝ) + r ≤ 2 * (31415 / 10000 : ℝ) * τFloor)
    (hnum : MFloor ≤ (pdg2024MZGeV : ℝ) * ((271828 / 100000 : ℝ) ^ n * (1 + r / 16) ^ 16)) :
    MFloor ≤ massOfTau τX := by
  have hpi : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have h0τ : (n : ℝ) + r ≤ 2 * Real.pi * τX := by
    have ha : 2 * Real.pi * τFloor ≤ 2 * Real.pi * τX :=
      mul_le_mul_of_nonneg_left hτ (by linarith [Real.pi_pos])
    nlinarith
  have hMZ : (0 : ℝ) < (pdg2024MZGeV : ℝ) := by unfold pdg2024MZGeV; norm_num
  have hbd := (exp_split_bounds n h0 h1).1
  unfold massOfTau
  exact hnum.trans (mul_le_mul_of_nonneg_left (hbd.trans (Real.exp_le_exp.mpr h0τ)) hMZ.le)

/-- Certified 1 TeV LHC collider floor (applied to colored and doubly-charged scalars):
`massOfTau (39/100) > 1000 GeV`. -/
theorem coloredColliderTauMin_gt_1TeV :
    (1000 : ℝ) < massOfTau ((coloredColliderTauMin : ℚ) : ℝ) := by
  have hM : (1050 : ℝ) ≤ massOfTau ((coloredColliderTauMin : ℚ) : ℝ) :=
    massOfTau_ge_of_exp_split 2 (τFloor := (39 / 100 : ℝ))
      (by unfold coloredColliderTauMin; push_cast; rfl) (r := 9 / 20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by unfold pdg2024MZGeV; norm_num)
  linarith

/-- Certified upper bound: `τ_X ≤ 462/100` (`4.62`) and `0 < α_GUT⁻¹ ≤ 60` implies
`M_X < 4 × 10^{14} GeV` and fails `superKProtonLimit` (`2.4 × 10^{34} yr`) under fixed mixing. -/
theorem tauX_le_462_100_fails_fixedMixing {τX αInv : ℝ} (hτ : τX ≤ 462 / 100)
    (hα0 : 0 < αInv) (hα : αInv ≤ 60) :
    massOfTau τX < 4 * 10 ^ 14 ∧
    ¬ superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau τX) (1 / αInv)) := by
  have hM : massOfTau τX ≤ 370 * 10 ^ 12 :=
    massOfTau_le_of_exp_split 29 hτ (r := 29 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by unfold pdg2024MZGeV; norm_num)
  have htau_le := protonLifetimeYr_mono (massOfTau_pos τX).le hM hα0 hα
  have hlt : protonLifetimeYr (370 * 10 ^ 12) (1 / 60) < (superKProtonLimit.bound : ℝ) := by
    unfold protonLifetimeYr protonCHadYr protonMassGeV superKProtonLimit; norm_num
  rw [superK_satisfiedBy_iff]; exact ⟨by linarith, by linarith⟩

/-- Certified lower bound: `454/100 ≤ τ_X` (`M_X ≥ 2.19 × 10^{14} GeV`) and `25 ≤ α_GUT⁻¹`
satisfies BOTH `SatisfiesFreeMixingSK2004` (`4.3 × 10^{14} √α_GUT GeV`, `arXiv:hep-ph/0410198`
eq. (10)) AND `SatisfiesFreeMixingSK2020` (rescaled to Super-K 2020 `2.4 × 10^{34} yr`). -/
theorem tauX_ge_454_100_survives_freeMixing {τX αInv : ℝ} (hτ : 454 / 100 ≤ τX)
    (hα : 25 ≤ αInv) :
    SatisfiesFreeMixingSK2004 (massOfTau τX) (1 / αInv) ∧
    SatisfiesFreeMixingSK2020 (massOfTau τX) (1 / αInv) := by
  have hM : (219 * 10 ^ 12 : ℝ) ≤ massOfTau τX :=
    massOfTau_ge_of_exp_split 28 hτ (r := 52 / 100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by unfold pdg2024MZGeV; norm_num)
  have hαinv : (1 : ℝ) / αInv ≤ 1 / 25 := one_div_le_one_div_of_le (by norm_num) hα
  have hα0 : (0 : ℝ) ≤ 1 / αInv := by positivity
  have hM2 : (219 * 10 ^ 12 : ℝ) ^ 2 ≤ (massOfTau τX) ^ 2 := pow_le_pow_left₀ (by positivity) hM 2
  have hM4 : (219 * 10 ^ 12 : ℝ) ^ 4 ≤ (massOfTau τX) ^ 4 := pow_le_pow_left₀ (by positivity) hM 4
  have hsq : (1 / αInv) ^ 2 ≤ (1 / 25 : ℝ) ^ 2 := pow_le_pow_left₀ hα0 hαinv 2
  refine ⟨?_, ?_⟩
  · unfold SatisfiesFreeMixingSK2004
    have h1 : (43 * 10 ^ 13 : ℝ) ^ 2 * (1 / αInv) ≤ (43 * 10 ^ 13 : ℝ) ^ 2 * (1 / 25) :=
      mul_le_mul_of_nonneg_left hαinv (by positivity)
    linarith [show (43 * 10 ^ 13 : ℝ) ^ 2 * (1 / 25) ≤ (219 * 10 ^ 12 : ℝ) ^ 2 by norm_num]
  · unfold SatisfiesFreeMixingSK2020
    have h1 : (43 * 10 ^ 13 : ℝ) ^ 4 * (1 / αInv) ^ 2 * (24 / 5 : ℝ) ≤
        (43 * 10 ^ 13 : ℝ) ^ 4 * (1 / 25 : ℝ) ^ 2 * (24 / 5) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) (by norm_num)
    linarith [show (43 * 10 ^ 13 : ℝ) ^ 4 * (1 / 25 : ℝ) ^ 2 * (24 / 5) ≤ (219 * 10 ^ 12 : ℝ) ^ 4 by norm_num]

/-- Certified upper bound: `τ_X ≤ 4935/1000` (`4.935`) and `0 < α_GUT⁻¹ ≤ 59` implies
`protonLifetimeYr (massOfTau τ_X) (1 / α_GUT⁻¹) < 2.4 × 10^{34} yr` (fixed-mixing Super-K
exclusion covering all `SO(10) → G_{422D}` chains and `SU(5)` `[5_H, 15_H, 24_H]` for both
`nGen = 1` and `nGen = 3`). -/
theorem tauX_le_4935_1000_fails_fixedMixing {τX αInv : ℝ} (hτ : τX ≤ 4935 / 1000)
    (hα0 : 0 < αInv) (hα : αInv ≤ 59) :
    ¬ superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau τX) (1 / αInv)) := by
  have hM : massOfTau τX ≤ 268 * 10 ^ 13 :=
    massOfTau_le_of_exp_split 31 hτ (r := 1 / 125) (by norm_num) (by norm_num) (by norm_num)
      (by unfold pdg2024MZGeV; norm_num)
  have htau_le := protonLifetimeYr_mono (massOfTau_pos τX).le hM hα0 hα
  have hlt : protonLifetimeYr (268 * 10 ^ 13) (1 / 59) < (superKProtonLimit.bound : ℝ) := by
    unfold protonLifetimeYr protonCHadYr protonMassGeV superKProtonLimit; norm_num
  rw [superK_satisfiedBy_iff]; linarith

/-- Certified lower bound: `14507/2900 ≤ τ_X` (`≈ 5.0024`) and `31 ≤ α_GUT⁻¹` satisfies
`superKProtonLimit` under fixed mixing AND BOTH `SatisfiesFreeMixingSK2004` and
`SatisfiesFreeMixingSK2020`. -/
theorem tauX_ge_14507_2900_survives_fixedMixing {τX αInv : ℝ} (hτ : 14507 / 2900 ≤ τX)
    (hα : 31 ≤ αInv) :
    superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau τX) (1 / αInv)) ∧
    SatisfiesFreeMixingSK2004 (massOfTau τX) (1 / αInv) ∧
    SatisfiesFreeMixingSK2020 (massOfTau τX) (1 / αInv) := by
  have hM : (404 * 10 ^ 13 : ℝ) ≤ massOfTau τX :=
    massOfTau_ge_of_exp_split 31 hτ (r := 43 / 100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by unfold pdg2024MZGeV; norm_num)
  have htau_ge := protonLifetimeYr_mono (by positivity) hM (by norm_num) hα
  have hgt : (superKProtonLimit.bound : ℝ) ≤ protonLifetimeYr (404 * 10 ^ 13) (1 / 31) := by
    unfold protonLifetimeYr protonCHadYr protonMassGeV superKProtonLimit; norm_num
  have hfree := tauX_ge_454_100_survives_freeMixing (τX := τX) (αInv := αInv) (by linarith) (by linarith)
  rw [superK_satisfiedBy_iff]; exact ⟨by linarith, hfree.1, hfree.2⟩

/-- Certified lower bound: `505/100 ≤ τ_X` and `30 ≤ α_GUT⁻¹` satisfies `superKProtonLimit`
under fixed mixing AND BOTH `SatisfiesFreeMixingSK2004` and `SatisfiesFreeMixingSK2020`. -/
theorem tauX_ge_505_100_survives_fixedMixing {τX αInv : ℝ} (hτ : 505 / 100 ≤ τX)
    (hα : 30 ≤ αInv) :
    superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau τX) (1 / αInv)) ∧
    SatisfiesFreeMixingSK2004 (massOfTau τX) (1 / αInv) ∧
    SatisfiesFreeMixingSK2020 (massOfTau τX) (1 / αInv) := by
  have hM : (540 * 10 ^ 13 : ℝ) ≤ massOfTau τX :=
    massOfTau_ge_of_exp_split 31 hτ (r := 729 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by unfold pdg2024MZGeV; norm_num)
  have htau_ge := protonLifetimeYr_mono (by positivity) hM (by norm_num) hα
  have hgt : (superKProtonLimit.bound : ℝ) ≤ protonLifetimeYr (540 * 10 ^ 13) (1 / 30) := by
    unfold protonLifetimeYr protonCHadYr protonMassGeV superKProtonLimit; norm_num
  have hfree := tauX_ge_454_100_survives_freeMixing (τX := τX) (αInv := αInv) (by linarith) (by linarith)
  rw [superK_satisfiedBy_iff]; exact ⟨by linarith, hfree.1, hfree.2⟩

end EverythingIsALie.Translators.GUTThresholdUnification
