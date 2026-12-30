/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Occam.Runs.Unified360Occam.U1XFullMatrixBase

/-!
# Benchmark Verification, Heavy-`Z'` Decoupling, and Heavy-`Z'` Recovery for Exact `U(1)_X`

Proves the quantitative and asymptotic properties of the exact `Z`-pole oblique parameters
`(deltaSFullMatrix, deltaTFullMatrix)` and `(M_W, s²_eff)` shifts `(deltaSMWFull, deltaTMWFull)`
defined in `U1XFullMatrixBase.lean` (noting that the separation between `M_W` and the `Z`-pole
width normalization `ρ_Z` corresponds to nonzero Peskin–Takeuchi `ΔU ≠ 0`, which is what raises
the `q_H = 0` parameter count on `Obs 6` from `2` to `3`):
1. **`qhZero_ratio_at_benchmark`:** at `q_H = 0, ε = 3/10, M_Φ² = (3/2) M_{Z_0}²` and PDG 2024 EW
   inputs, `ΔS_full / (4 c_W² ΔT_full) ∈ (55/100, 60/100)` (`≈ 0.5746 < 1`, strictly separated from
   the heavy-`Z'` limit `1`).
2. **`deltaSTFullMatrix_decoupling_and_ratio_limit`:** for every fixed `|ε| < 1` and `δ : ℝ`,
   `ΔS_full → 0` and `ΔT_full → 0` as `M_Φ → ∞`, and at `q_H = 0` (`ε ≠ 0`) the ratio
   `ΔS_full / (4 c_W² ΔT_full) → 1` as `M_Φ → ∞`.
3. **`deltaSTFullMatrix_heavyZPrime_recovery`:** as `ε → 0` (`ε ≠ 0`) at any fixed `M_Φ² > M_{Z_0}²`
   (`r = M_Φ² / M_{Z_0}² > 1`), only `(deltaSMWFull, deltaTMWFull)` (from `(M_W, s²_eff)`) recovers
   `(deltaSKinMix, deltaTKinMix)` with ratio `→ 1`, whereas `(deltaSFullMatrix, deltaTFullMatrix)`
   (from `(ρ_Z, s²_eff)`, carrying nonzero `ΔU`) approaches `1 + s_W² / (r - 1)` and `r / (r - 1)`,
   recovering `1` in the **heavy-`Z'` limit** `r = M_Φ² / M_{Z_0}² → ∞`.
-/

open Filter Topology Set
open EverythingIsALie.Data EverythingIsALie.Likelihood EverythingIsALie.Parameters
open EverythingIsALie.Translators.OneLoopEW

namespace EverythingIsALie.Translators.U1X

/-- **Explicit Benchmark Verification at `q_H = 0, ε = 3/10, M_Φ² = (3/2) M_{Z_0}²`:**
proves that the exact `Z`-pole `(ρ_Z, s²_eff)` ratio `ΔS_full / (4 c_W² ΔT_full)` lies strictly
in `(55/100, 60/100)` (matching `≈ 0.5746 < 1`, strictly separated from the heavy-`Z'` limit `1`)
at PDG 2024 EW inputs. -/
theorem qhZero_ratio_at_benchmark :
    let alphaInv : ℝ := (alphaMZInvPDG : ℝ)
    let cW2 : ℝ := (cos2ThetaWPDG : ℝ)
    let sW : ℝ := u1XRefSW
    let mZ0Sq : ℝ := (u1XRefMZ0Sq : ℝ)
    let mPhiSq : ℝ := (3 / 2 : ℝ) * mZ0Sq
    (55 / 100 : ℝ) <
      deltaSFullMatrix alphaInv cW2 sW mZ0Sq mPhiSq 0 (3 / 10) /
        (4 * cW2 * deltaTFullMatrix alphaInv sW mZ0Sq mPhiSq 0 (3 / 10)) ∧
    deltaSFullMatrix alphaInv cW2 sW mZ0Sq mPhiSq 0 (3 / 10) /
        (4 * cW2 * deltaTFullMatrix alphaInv sW mZ0Sq mPhiSq 0 (3 / 10)) < 60 / 100 := by
  dsimp only
  set alphaInv : ℝ := (alphaMZInvPDG : ℝ); set cW2 : ℝ := (cos2ThetaWPDG : ℝ)
  set sW : ℝ := u1XRefSW; set mZ0Sq : ℝ := (u1XRefMZ0Sq : ℝ); set mPhiSq : ℝ := (3 / 2 : ℝ) * mZ0Sq
  have ha : 0 < alphaInv := by simp only [alphaInv, alphaMZInvPDG]; norm_num
  have hc : 0 < cW2 := by simp only [cW2, cos2ThetaWPDG, sin2ThetaWPDG]; norm_num
  have hsW : 0 < sW := Real.sqrt_pos.mpr (by unfold sin2ThetaWPDG; norm_num)
  have hsW2 : sW ^ 2 = (sin2ThetaWPDG : ℝ) := Real.sq_sqrt (by unfold sin2ThetaWPDG; norm_num)
  have hm0 : 0 < mZ0Sq := by simp only [mZ0Sq, u1XRefMZ0Sq, mzGeVPDG]; positivity
  have hheavy : mZ0Sq < mPhiSq := by simp only [mPhiSq]; linarith
  have heps : ((3 / 10 : ℝ)) ^ 2 < 1 := by norm_num
  have hs2mP : kinMixScale (3 / 10) ^ 2 * mPhiSq = (150 / 91 : ℝ) * mZ0Sq := by
    rw [kinMixScale_sq heps]; simp only [mPhiSq]; ring
  have hq := qhZero_ratio_exact_formula ha hc hsW hm0 hheavy heps (by norm_num)
  rw [hq.2.2, hs2mP, hsW2]
  have hho := mZFull_ordering (delta := 0) (sW := sW) hm0 hheavy heps
  have hsq_t : deltaEffOf 0 sW (3 / 10) ^ 2 = (sin2ThetaWPDG : ℝ) * (9 / 91) := by
    unfold deltaEffOf; rw [zero_sub, neg_div, neg_sq, div_pow, mul_pow, hsW2,
      Real.sq_sqrt (by norm_num)]; ring
  have htr : mZSqFull mZ0Sq mPhiSq 0 sW (3 / 10) + mZPrimeSqFull mZ0Sq mPhiSq 0 sW (3 / 10) =
      ((1 + (23129 / 100000 : ℝ) * (9 / 91)) + (150 / 91 : ℝ)) * mZ0Sq := by
    have h1 := hho.2.2.2.2.2.2.1; rw [hs2mP, hsq_t] at h1
    simp only [sin2ThetaWPDG] at h1; push_cast at h1; linarith [h1]
  have hdet : mZSqFull mZ0Sq mPhiSq 0 sW (3 / 10) * mZPrimeSqFull mZ0Sq mPhiSq 0 sW (3 / 10) =
      mZ0Sq * ((150 / 91 : ℝ) * mZ0Sq) := by
    have h2 := hho.2.2.2.2.2.2.2.1; rw [hs2mP] at h2; exact h2
  have hchar' : mZSqFull mZ0Sq mPhiSq 0 sW (3 / 10) ^ 2 -
      ((1 + (23129 / 100000 : ℝ) * (9 / 91)) * mZ0Sq + (150 / 91 : ℝ) * mZ0Sq) *
      mZSqFull mZ0Sq mPhiSq 0 sW (3 / 10) + mZ0Sq * ((150 / 91 : ℝ) * mZ0Sq) = 0 := by
    linear_combination mZSqFull mZ0Sq mPhiSq 0 sW (3 / 10) * htr - hdet
  have hmZ_le : mZSqFull mZ0Sq mPhiSq 0 sW (3 / 10) ≤ (97 / 100 : ℝ) * mZ0Sq := by
    have hlt2 : mZSqFull mZ0Sq mPhiSq 0 sW (3 / 10) < (168 / 100 : ℝ) * mZ0Sq := by linarith [hho.2.1]
    have hroot : (mZSqFull mZ0Sq mPhiSq 0 sW (3 / 10) - (97 / 100 : ℝ) * mZ0Sq) *
        (mZSqFull mZ0Sq mPhiSq 0 sW (3 / 10) - (168 / 100 : ℝ) * mZ0Sq) ≥ 0 := by
      have hle1 := hho.2.1; have h0 := hho.1; nlinarith [hchar']
    nlinarith
  have hmZ_ge : (965 / 1000 : ℝ) * mZ0Sq ≤ mZSqFull mZ0Sq mPhiSq 0 sW (3 / 10) := by
    have hlt2 : mZSqFull mZ0Sq mPhiSq 0 sW (3 / 10) < (170 / 100 : ℝ) * mZ0Sq := by linarith [hho.2.1]
    have hroot : (mZSqFull mZ0Sq mPhiSq 0 sW (3 / 10) - (965 / 1000 : ℝ) * mZ0Sq) *
        (mZSqFull mZ0Sq mPhiSq 0 sW (3 / 10) - (170 / 100 : ℝ) * mZ0Sq) ≤ 0 := by
      have hle1 := hho.2.1; have h0 := hho.1; nlinarith [hchar']
    nlinarith
  have hD_pos : 0 < (150 / 91 : ℝ) * mZ0Sq := by positivity
  constructor
  · have h1 : (55 / 100 : ℝ) - (sin2ThetaWPDG : ℝ) <
        cW2 * (mZPrimeSqFull mZ0Sq mPhiSq 0 sW (3 / 10) - mZSqFull mZ0Sq mPhiSq 0 sW (3 / 10)) /
          ((150 / 91 : ℝ) * mZ0Sq) := by
      rw [lt_div_iff₀ hD_pos]; simp only [cW2, cos2ThetaWPDG, sin2ThetaWPDG]; push_cast
      nlinarith [htr, hmZ_le]
    linarith
  · have h2 : cW2 * (mZPrimeSqFull mZ0Sq mPhiSq 0 sW (3 / 10) - mZSqFull mZ0Sq mPhiSq 0 sW (3 / 10)) /
          ((150 / 91 : ℝ) * mZ0Sq) < (60 / 100 : ℝ) - (sin2ThetaWPDG : ℝ) := by
      rw [div_lt_iff₀ hD_pos]; simp only [cW2, cos2ThetaWPDG, sin2ThetaWPDG]; push_cast
      nlinarith [htr, hmZ_ge]
    linarith

/-- **Heavy-`Z'` Decoupling and Asymptotic `q_H = 0` Ratio Limit `→ 1`:**
for EVERY fixed `|ε| < 1` and `δ : ℝ` (with `c_W² + s_W² = 1`):
1. `deltaSFullMatrix → 0` and `deltaTFullMatrix → 0` as `M_Φ → ∞`;
2. At `q_H = 0` (`δ = 0, ε ≠ 0`), `ΔS_full / (4 c_W² ΔT_full) → 1` as `M_Φ → ∞`. -/
theorem deltaSTFullMatrix_decoupling_and_ratio_limit {alphaInv cW2 sW mZ0Sq eps : ℝ}
    (hcs : cW2 + sW ^ 2 = 1) (ha : 0 < alphaInv) (hc : 0 < cW2) (hsW : 0 < sW)
    (hm0 : 0 < mZ0Sq) (heps : eps ^ 2 < 1) :
    (∀ delta : ℝ,
      Tendsto (fun mPhi : ℝ => deltaSFullMatrix alphaInv cW2 sW mZ0Sq (mPhi ^ 2) delta eps) atTop (𝓝 0) ∧
      Tendsto (fun mPhi : ℝ => deltaTFullMatrix alphaInv sW mZ0Sq (mPhi ^ 2) delta eps) atTop (𝓝 0)) ∧
    (eps ≠ 0 →
      Tendsto (fun mPhi : ℝ =>
        deltaSFullMatrix alphaInv cW2 sW mZ0Sq (mPhi ^ 2) 0 eps /
          (4 * cW2 * deltaTFullMatrix alphaInv sW mZ0Sq (mPhi ^ 2) 0 eps)) atTop (𝓝 1)) := by
  have hs1 : 1 ≤ kinMixScale eps ^ 2 := kinMixScale_sq_ge_one heps
  have hsqTop : Tendsto (fun mPhi : ℝ => mPhi ^ 2) atTop atTop :=
    Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hsq2 : ∀ {mPhi : ℝ}, Real.sqrt (2 * mZ0Sq) < mPhi → 2 * mZ0Sq < mPhi ^ 2 := fun h => by
    have := Real.sqrt_nonneg (2 * mZ0Sq); nlinarith [Real.sq_sqrt (show 0 ≤ 2 * mZ0Sq by positivity)]
  constructor
  · intro delta
    set dEff := deltaEffOf delta sW eps
    have hrho_lim : Tendsto (fun mPhi : ℝ => deltaRhoMassFull mZ0Sq (mPhi ^ 2) delta sW eps) atTop (𝓝 0) := by
      have hcomp := (deltaTTree_decoupling_limits (alphaInv := 1) (gZ := 1) (qH := 0) one_pos hm0
        (show mZ0Sq < 2 * mZ0Sq by linarith)).1 dEff |>.comp
          (Tendsto.const_mul_atTop (by linarith : (0 : ℝ) < kinMixScale eps ^ 2) hsqTop)
      refine hcomp.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (Real.sqrt (2 * mZ0Sq))] with mPhi hmPhi
      have hs2mP_gt : mZ0Sq < kinMixScale eps ^ 2 * mPhi ^ 2 := by nlinarith [hsq2 hmPhi]
      simp only [Function.comp_apply]; unfold deltaTTree deltaRhoTree deltaRhoMassFull mZSqFull; rw [one_mul]
      by_cases hd : dEff = 0
      · simp only [mZPhysSq, hd, ↓reduceIte]; rw [show deltaEffOf delta sW eps = 0 from hd, (mZSqEig_zero_eq hs2mP_gt.le).1]
      · simp only [mZPhysSq, hd, ↓reduceIte]; rfl
    have hk_lim : Tendsto (fun mPhi : ℝ => kappaZPole mZ0Sq (mPhi ^ 2) delta sW eps) atTop (𝓝 0) := by
      have hbd : Tendsto (fun mPhi : ℝ => |sW * kinMixEta eps * dEff * mZ0Sq| / (mPhi ^ 2 - mZ0Sq)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (hsqTop.atTop_add tendsto_const_nhds)
      refine squeeze_zero_norm' ?_ hbd
      filter_upwards [Filter.eventually_gt_atTop (Real.sqrt (2 * mZ0Sq))] with mPhi hmPhi
      have hmPhi2 := hsq2 hmPhi; have hheavy : mZ0Sq < mPhi ^ 2 := by linarith
      have ho := mZFull_ordering (delta := delta) (sW := sW) hm0 hheavy heps
      have hcf := deltaSTFullMatrix_closed_form (alphaInv := alphaInv) (cW2 := cW2) (delta := delta) (sW := sW) hm0 hheavy heps
      rw [Real.norm_eq_abs, hcf.1, abs_div, abs_of_pos (sub_pos.mpr ho.2.2.2.2.1)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by linarith) (by nlinarith [ho.2.2.2.1])
    have hkrat_lim : Tendsto (fun mPhi : ℝ =>
        kappaZPole mZ0Sq (mPhi ^ 2) delta sW eps / (1 + kappaZPole mZ0Sq (mPhi ^ 2) delta sW eps)) atTop (𝓝 0) := by
      have h1 := hk_lim.div ((tendsto_const_nhds (x := (1 : ℝ))).add hk_lim) (by norm_num)
      rw [add_zero, zero_div] at h1; exact h1.congr fun _ => rfl
    have hcos_lim : Tendsto (fun mPhi : ℝ =>
        (mZPrimeSqFull mZ0Sq (mPhi ^ 2) delta sW eps - mZ0Sq) /
          (mZPrimeSqFull mZ0Sq (mPhi ^ 2) delta sW eps - mZSqFull mZ0Sq (mPhi ^ 2) delta sW eps)) atTop (𝓝 1) := by
      have hlo : Tendsto (fun mPhi : ℝ => 1 - mZ0Sq / (mPhi ^ 2 - mZ0Sq)) atTop (𝓝 1) := by
        have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := mZ0Sq)).div_atTop (hsqTop.atTop_add (tendsto_const_nhds (x := -mZ0Sq))))
        simpa [sub_eq_add_neg] using h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [Filter.eventually_gt_atTop (Real.sqrt (2 * mZ0Sq))] with mPhi hmPhi
        have hmPhi2 := hsq2 hmPhi; have hheavy : mZ0Sq < mPhi ^ 2 := by linarith
        have ho := mZFull_ordering (delta := delta) (sW := sW) hm0 hheavy heps
        have hgap : 0 < mZPrimeSqFull mZ0Sq (mPhi ^ 2) delta sW eps - mZSqFull mZ0Sq (mPhi ^ 2) delta sW eps :=
          sub_pos.mpr ho.2.2.2.2.2.1
        rw [sub_le_iff_le_add, ← sub_le_iff_le_add']; rw [show 1 - (mZPrimeSqFull mZ0Sq (mPhi ^ 2) delta sW eps - mZ0Sq) /
            (mZPrimeSqFull mZ0Sq (mPhi ^ 2) delta sW eps - mZSqFull mZ0Sq (mPhi ^ 2) delta sW eps) =
            (mZ0Sq - mZSqFull mZ0Sq (mPhi ^ 2) delta sW eps) /
            (mZPrimeSqFull mZ0Sq (mPhi ^ 2) delta sW eps - mZSqFull mZ0Sq (mPhi ^ 2) delta sW eps) by field_simp [hgap.ne']; ring]
        rw [div_le_div_iff₀ hgap (by linarith)]
        have hmp : mPhi ^ 2 ≤ mZPrimeSqFull mZ0Sq (mPhi ^ 2) delta sW eps := by nlinarith [ho.2.2.2.1, hs1]
        nlinarith [ho.1, ho.2.1, hmp]
      · filter_upwards [Filter.eventually_gt_atTop (Real.sqrt (2 * mZ0Sq))] with mPhi hmPhi
        have hmPhi2 := hsq2 hmPhi; have hheavy : mZ0Sq < mPhi ^ 2 := by linarith
        have ho := mZFull_ordering (delta := delta) (sW := sW) hm0 hheavy heps
        rw [div_le_one (sub_pos.mpr ho.2.2.2.2.2.1)]; linarith [ho.2.1]
    have hrhoZ_lim : Tendsto (fun mPhi : ℝ => rhoZFull mZ0Sq (mPhi ^ 2) delta sW eps - 1) atTop (𝓝 0) := by
      have hmrat : Tendsto (fun mPhi : ℝ => mZ0Sq / mZSqFull mZ0Sq (mPhi ^ 2) delta sW eps) atTop (𝓝 1) := by
        simpa [deltaRhoMassFull] using hrho_lim.add (tendsto_const_nhds (x := (1 : ℝ)))
      have hprod : Tendsto (fun mPhi : ℝ =>
          (mZ0Sq / mZSqFull mZ0Sq (mPhi ^ 2) delta sW eps) *
            ((mZPrimeSqFull mZ0Sq (mPhi ^ 2) delta sW eps - mZ0Sq) /
              (mZPrimeSqFull mZ0Sq (mPhi ^ 2) delta sW eps - mZSqFull mZ0Sq (mPhi ^ 2) delta sW eps)) *
            (1 + kappaZPole mZ0Sq (mPhi ^ 2) delta sW eps) ^ 2 - 1) atTop (𝓝 0) := by
        simpa using ((hmrat.mul hcos_lim).mul (((tendsto_const_nhds (x := (1 : ℝ))).add hk_lim).pow 2)).sub
          (tendsto_const_nhds (x := (1 : ℝ)))
      refine hprod.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (Real.sqrt (2 * mZ0Sq))] with mPhi hmPhi
      have hheavy : mZ0Sq < mPhi ^ 2 := by linarith [hsq2 hmPhi]
      have hcf := deltaSTFullMatrix_closed_form (alphaInv := alphaInv) (cW2 := cW2) (delta := delta) (sW := sW) hm0 hheavy heps
      rw [hcf.2.1, ← hcf.1]
    exact ⟨by simpa [deltaSFullMatrix] using ((((hkrat_lim.const_mul (cW2 - sW ^ 2)).sub (hrho_lim.const_mul (sW ^ 2))).add (hrhoZ_lim.const_mul (sW ^ 2))).const_mul (4 * cW2)).const_mul alphaInv,
      by simpa [deltaTFullMatrix] using hrhoZ_lim.const_mul alphaInv⟩
  · intro heps0
    set t := sW * kinMixEta eps
    have h0 : Tendsto (fun mPhi : ℝ => ((1 + t ^ 2) * mZ0Sq) / (kinMixScale eps ^ 2 * mPhi ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by linarith : (0 : ℝ) < kinMixScale eps ^ 2) hsqTop)
    have hfrac_lim : Tendsto (fun mPhi : ℝ =>
        (mZPrimeSqFull mZ0Sq (mPhi ^ 2) 0 sW eps - mZSqFull mZ0Sq (mPhi ^ 2) 0 sW eps) /
          (kinMixScale eps ^ 2 * mPhi ^ 2)) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub h0)
        (by simpa using tendsto_const_nhds.add h0) ?_ ?_
      · filter_upwards [Filter.eventually_gt_atTop (Real.sqrt (2 * mZ0Sq))] with mPhi hmPhi
        have hmPhi2 := hsq2 hmPhi; have hheavy : mZ0Sq < mPhi ^ 2 := by linarith
        have ho := mZFull_ordering (delta := 0) (sW := sW) hm0 hheavy heps
        have hs2mP_pos : 0 < kinMixScale eps ^ 2 * mPhi ^ 2 := by nlinarith
        have htr : mZSqFull mZ0Sq (mPhi ^ 2) 0 sW eps + mZPrimeSqFull mZ0Sq (mPhi ^ 2) 0 sW eps =
            (1 + t ^ 2) * mZ0Sq + kinMixScale eps ^ 2 * mPhi ^ 2 := by
          have hd : deltaEffOf 0 sW eps ^ 2 = t ^ 2 := by simp only [deltaEffOf, t, kinMixEta]; ring
          have h1 := ho.2.2.2.2.2.2.1; rw [hd] at h1; exact h1
        rw [le_div_iff₀ hs2mP_pos, show (1 - (1 + t ^ 2) * mZ0Sq / (kinMixScale eps ^ 2 * mPhi ^ 2)) *
            (kinMixScale eps ^ 2 * mPhi ^ 2) = kinMixScale eps ^ 2 * mPhi ^ 2 - (1 + t ^ 2) * mZ0Sq by
              rw [sub_mul, one_mul, div_mul_cancel₀ _ hs2mP_pos.ne']]
        nlinarith [ho.2.1, sq_nonneg t]
      · filter_upwards [Filter.eventually_gt_atTop (Real.sqrt (2 * mZ0Sq))] with mPhi hmPhi
        have hmPhi2 := hsq2 hmPhi; have hheavy : mZ0Sq < mPhi ^ 2 := by linarith
        have ho := mZFull_ordering (delta := 0) (sW := sW) hm0 hheavy heps
        have hs2mP_pos : 0 < kinMixScale eps ^ 2 * mPhi ^ 2 := by nlinarith
        have htr : mZSqFull mZ0Sq (mPhi ^ 2) 0 sW eps + mZPrimeSqFull mZ0Sq (mPhi ^ 2) 0 sW eps =
            (1 + t ^ 2) * mZ0Sq + kinMixScale eps ^ 2 * mPhi ^ 2 := by
          have hd : deltaEffOf 0 sW eps ^ 2 = t ^ 2 := by simp only [deltaEffOf, t, kinMixEta]; ring
          have h1 := ho.2.2.2.2.2.2.1; rw [hd] at h1; exact h1
        rw [div_le_iff₀ hs2mP_pos, show (1 + (1 + t ^ 2) * mZ0Sq / (kinMixScale eps ^ 2 * mPhi ^ 2)) *
            (kinMixScale eps ^ 2 * mPhi ^ 2) = kinMixScale eps ^ 2 * mPhi ^ 2 + (1 + t ^ 2) * mZ0Sq by
              rw [add_mul, one_mul, div_mul_cancel₀ _ hs2mP_pos.ne']]
        nlinarith [ho.1]
    have htot : Tendsto (fun mPhi : ℝ =>
        sW ^ 2 + cW2 * (mZPrimeSqFull mZ0Sq (mPhi ^ 2) 0 sW eps - mZSqFull mZ0Sq (mPhi ^ 2) 0 sW eps) /
          (kinMixScale eps ^ 2 * mPhi ^ 2)) atTop (𝓝 1) := by
      have h2 := (tendsto_const_nhds (x := sW ^ 2)).add (hfrac_lim.const_mul cW2)
      rw [mul_one, show sW ^ 2 + cW2 = 1 by linarith] at h2
      exact h2.congr fun _ => by ring
    refine htot.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (Real.sqrt (2 * mZ0Sq))] with mPhi hmPhi
    exact (qhZero_ratio_exact_formula ha hc hsW hm0 (by linarith [hsq2 hmPhi]) heps heps0).2.2.symm

/-- **Heavy-`Z'` Recovery Theorem (`q_H = 0`):**
for `c_W² + s_W² = 1` and any fixed `M_Φ² > M_{Z_0}²` (`r = M_Φ² / M_{Z_0}² > 1`):
1. At fixed `r > 1` as `ε → 0` (`ε ≠ 0`), ONLY the `(M_W, s²_eff)` shifts `(deltaSMWFull,
   deltaTMWFull)` recover `(deltaSKinMix, deltaTKinMix)` with ratio `→ 1`;
2. The `Z`-pole `(ρ_Z, s²_eff)` shifts `(deltaSFullMatrix, deltaTFullMatrix)` (which differ from
   `(M_W, s²_eff)` by nonzero Peskin–Takeuchi `ΔU ≠ 0`) satisfy exact fixed-`r` small-`ε` limits
   `deltaSFullMatrix / deltaSKinMix → 1 + s_W² / (r - 1)` and
   `deltaTFullMatrix / deltaTKinMix → r / (r - 1)` (from the `O(ε² / r²)` `cos² ξ` `Z`-width
   factor), and both limiting ratios converge to `1` in the **heavy-`Z'` limit `r → ∞`**. -/
theorem deltaSTFullMatrix_heavyZPrime_recovery {alphaInv cW2 sW mZ0Sq mPhiSq : ℝ}
    (hcs : cW2 + sW ^ 2 = 1) (ha : 0 < alphaInv) (hc : 0 < cW2) (hsW : 0 < sW)
    (hm0 : 0 < mZ0Sq) (hheavy : mZ0Sq < mPhiSq) :
    let r := mPhiSq / mZ0Sq
    Tendsto (fun eps : ℝ =>
      deltaSMWFull alphaInv cW2 sW mZ0Sq mPhiSq 0 eps / deltaSKinMix alphaInv cW2 sW r 0 eps) (𝓝[≠] 0) (𝓝 1) ∧
    Tendsto (fun eps : ℝ =>
      deltaTMWFull alphaInv sW mZ0Sq mPhiSq 0 eps / deltaTKinMix alphaInv sW r 0 eps) (𝓝[≠] 0) (𝓝 1) ∧
    Tendsto (fun eps : ℝ =>
      deltaSFullMatrix alphaInv cW2 sW mZ0Sq mPhiSq 0 eps / deltaSKinMix alphaInv cW2 sW r 0 eps)
      (𝓝[≠] 0) (𝓝 (1 + sW ^ 2 / (r - 1))) ∧
    Tendsto (fun eps : ℝ =>
      deltaTFullMatrix alphaInv sW mZ0Sq mPhiSq 0 eps / deltaTKinMix alphaInv sW r 0 eps)
      (𝓝[≠] 0) (𝓝 (r / (r - 1))) ∧
    Tendsto (fun r' : ℝ => 1 + sW ^ 2 / (r' - 1)) atTop (𝓝 1) ∧
    Tendsto (fun r' : ℝ => r' / (r' - 1)) atTop (𝓝 1) := by
  dsimp only
  set r := mPhiSq / mZ0Sq
  have hr_gt : 1 < r := (one_lt_div hm0).mpr hheavy
  have hcont_s : ContinuousAt kinMixScale 0 := by
    unfold kinMixScale; exact continuousAt_const.div (ContinuousAt.sqrt (by fun_prop)) (by norm_num)
  have hcont_d : ContinuousAt (fun eps => deltaEffOf 0 sW eps) 0 := by
    unfold deltaEffOf; exact (by fun_prop : ContinuousAt (fun eps : ℝ => 0 - sW * eps) 0).div
      (ContinuousAt.sqrt (by fun_prop)) (by norm_num)
  have hcont_mZ : ContinuousAt (fun eps => mZSqFull mZ0Sq mPhiSq 0 sW eps) 0 := by
    unfold mZSqFull mZSqEig zxDisc; fun_prop
  have hcont_mZP : ContinuousAt (fun eps => mZPrimeSqFull mZ0Sq mPhiSq 0 sW eps) 0 := by
    unfold mZPrimeSqFull mZPrimeSqEig zxDisc; fun_prop
  have hm0_at : mZSqFull mZ0Sq mPhiSq 0 sW 0 = mZ0Sq := by
    unfold mZSqFull kinMixScale deltaEffOf; simp [(mZSqEig_zero_eq hheavy.le).1]
  have hmP_at : mZPrimeSqFull mZ0Sq mPhiSq 0 sW 0 = mPhiSq := by
    unfold mZPrimeSqFull kinMixScale deltaEffOf; simp [(mZSqEig_zero_eq hheavy.le).2]
  have hMW_lim : Tendsto (fun eps : ℝ =>
      deltaTMWFull alphaInv sW mZ0Sq mPhiSq 0 eps / deltaTKinMix alphaInv sW r 0 eps) (𝓝[≠] 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun eps : ℝ =>
        (mPhiSq - mZ0Sq) / ((1 - eps ^ 2) * (kinMixScale eps ^ 2 * mPhiSq - mZSqFull mZ0Sq mPhiSq 0 sW eps))) 0 :=
      continuousAt_const.div ((by fun_prop : ContinuousAt (fun eps : ℝ => 1 - eps ^ 2) 0).mul
        ((hcont_s.pow 2 |>.mul continuousAt_const).sub hcont_mZ)) (by simp [kinMixScale, hm0_at]; linarith)
    have hval : (mPhiSq - mZ0Sq) / ((1 - (0 : ℝ) ^ 2) *
        (kinMixScale 0 ^ 2 * mPhiSq - mZSqFull mZ0Sq mPhiSq 0 sW 0)) = 1 := by
      rw [hm0_at]; simp [kinMixScale, div_self (sub_pos.mpr hheavy).ne']
    have hlim : Tendsto (fun eps : ℝ =>
        (mPhiSq - mZ0Sq) / ((1 - eps ^ 2) * (kinMixScale eps ^ 2 * mPhiSq - mZSqFull mZ0Sq mPhiSq 0 sW eps)))
        (𝓝[≠] 0) (𝓝 1) := by
      have h0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      rwa [hval] at h0
    refine hlim.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)),
      self_mem_nhdsWithin] with eps hepsI heps0
    have heps : eps ^ 2 < 1 := by nlinarith [hepsI.1, hepsI.2]
    have h1 : 0 < 1 - eps ^ 2 := sub_pos.mpr heps
    have hne0 : eps ≠ 0 := heps0
    have ho := mZFull_ordering (delta := 0) (sW := sW) hm0 hheavy heps
    have hdeg := qhZero_mwS2Eff_allOrders_degeneracy (alphaInv := alphaInv) (cW2 := cW2) (sW := sW) hm0 hheavy heps
    have hdNe : deltaEffOf 0 sW eps ≠ 0 := by
      unfold deltaEffOf; rw [zero_sub, neg_div, neg_ne_zero]
      exact div_ne_zero (mul_ne_zero hsW.ne' hne0) (Real.sqrt_pos.mpr h1).ne'
    have hrho := deltaRhoTree_eq_div hm0 (lt_trans hm0 ho.2.2.1) hdNe
    have hsubP : 0 < kinMixScale eps ^ 2 * mPhiSq - mZSqFull mZ0Sq mPhiSq 0 sW eps :=
      sub_pos.mpr (lt_of_le_of_lt ho.2.1 ho.2.2.1)
    have hTMW : deltaTMWFull alphaInv sW mZ0Sq mPhiSq 0 eps =
        -alphaInv * (sW ^ 2 * eps ^ 2 * mZ0Sq / ((1 - eps ^ 2) *
          (kinMixScale eps ^ 2 * mPhiSq - mZSqFull mZ0Sq mPhiSq 0 sW eps))) := by
      unfold deltaTMWFull; rw [hdeg.2.1]
      have hdm : deltaRhoMassFull mZ0Sq mPhiSq 0 sW eps =
          sW ^ 2 * eps ^ 2 * mZ0Sq / ((1 - eps ^ 2) *
            (kinMixScale eps ^ 2 * mPhiSq - mZSqFull mZ0Sq mPhiSq 0 sW eps)) := by
        simp only [deltaRhoTree, mZPhysSq, hdNe, ↓reduceIte] at hrho
        have hd2 : deltaEffOf 0 sW eps ^ 2 = sW ^ 2 * eps ^ 2 / (1 - eps ^ 2) := by
          unfold deltaEffOf; rw [zero_sub, neg_div, neg_sq, div_pow, mul_pow, Real.sq_sqrt h1.le]
        change mZ0Sq / mZSqEig mZ0Sq (kinMixScale eps ^ 2 * mPhiSq) (deltaEffOf 0 sW eps) - 1 = _
        rw [hrho, hd2]; unfold mZSqFull; field_simp [h1.ne', hsubP.ne']
      rw [hdm]; ring
    rw [hTMW, (deltaSTKinMix_identities_and_decoupling alphaInv cW2 sW 1 0 eps).2.1 r hr_gt.ne']
    have hhe : r - 1 ≠ 0 := (sub_pos.mpr hr_gt).ne'
    simp only [r] at hhe ⊢
    field_simp [ha.ne', hsW.ne', hne0, hm0.ne', h1.ne', hsubP.ne', hhe, (sub_pos.mpr hheavy).ne']; ring
  have hSMW_lim : Tendsto (fun eps : ℝ =>
      deltaSMWFull alphaInv cW2 sW mZ0Sq mPhiSq 0 eps / deltaSKinMix alphaInv cW2 sW r 0 eps) (𝓝[≠] 0) (𝓝 1) := by
    refine hMW_lim.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)),
      self_mem_nhdsWithin] with eps hepsI _
    have heps : eps ^ 2 < 1 := by nlinarith [hepsI.1, hepsI.2]
    rw [(qhZero_mwS2Eff_allOrders_degeneracy hm0 hheavy heps).2.2,
      (deltaSTKinMix_identities_and_decoupling alphaInv cW2 sW 1 0 eps).2.2.2.2.1 r hr_gt.ne']
    rw [mul_div_mul_left _ _ (by positivity)]
  have hF_lim : Tendsto (fun eps : ℝ =>
      (kinMixScale eps ^ 2 * mPhiSq) /
        (mZPrimeSqFull mZ0Sq mPhiSq 0 sW eps - mZSqFull mZ0Sq mPhiSq 0 sW eps)) (𝓝[≠] 0) (𝓝 (r / (r - 1))) := by
    have hcont : ContinuousAt (fun eps : ℝ =>
        (kinMixScale eps ^ 2 * mPhiSq) /
          (mZPrimeSqFull mZ0Sq mPhiSq 0 sW eps - mZSqFull mZ0Sq mPhiSq 0 sW eps)) 0 :=
      (hcont_s.pow 2 |>.mul continuousAt_const).div (hcont_mZP.sub hcont_mZ) (by rw [hmP_at, hm0_at]; linarith)
    have hval : (kinMixScale 0 ^ 2 * mPhiSq) /
        (mZPrimeSqFull mZ0Sq mPhiSq 0 sW 0 - mZSqFull mZ0Sq mPhiSq 0 sW 0) = r / (r - 1) := by
      rw [hm0_at, hmP_at]; simp only [kinMixScale, r]; field_simp [hm0.ne', (sub_pos.mpr hheavy).ne']; ring
    rw [← hval]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hT_lim : Tendsto (fun eps : ℝ =>
      deltaTFullMatrix alphaInv sW mZ0Sq mPhiSq 0 eps / deltaTKinMix alphaInv sW r 0 eps)
      (𝓝[≠] 0) (𝓝 (r / (r - 1))) := by
    have hprod : Tendsto (fun eps : ℝ =>
        ((kinMixScale eps ^ 2 * mPhiSq) /
          (mZPrimeSqFull mZ0Sq mPhiSq 0 sW eps - mZSqFull mZ0Sq mPhiSq 0 sW eps)) *
        (deltaTMWFull alphaInv sW mZ0Sq mPhiSq 0 eps / deltaTKinMix alphaInv sW r 0 eps))
        (𝓝[≠] 0) (𝓝 (r / (r - 1))) := by simpa using hF_lim.mul hMW_lim
    refine hprod.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)),
      self_mem_nhdsWithin] with eps hepsI _
    have heps : eps ^ 2 < 1 := by nlinarith [hepsI.1, hepsI.2]
    have ho := mZFull_ordering (delta := 0) (sW := sW) hm0 hheavy heps
    have hcf := deltaSTFullMatrix_closed_form (alphaInv := alphaInv) (cW2 := cW2) (delta := 0) (sW := sW) hm0 hheavy heps
    have hdeg := qhZero_mwS2Eff_allOrders_degeneracy (alphaInv := alphaInv) (cW2 := cW2) (sW := sW) hm0 hheavy heps
    have hrel : deltaTFullMatrix alphaInv sW mZ0Sq mPhiSq 0 eps =
        (kinMixScale eps ^ 2 * mPhiSq / (mZPrimeSqFull mZ0Sq mPhiSq 0 sW eps - mZSqFull mZ0Sq mPhiSq 0 sW eps)) *
          deltaTMWFull alphaInv sW mZ0Sq mPhiSq 0 eps := by
      unfold deltaTFullMatrix deltaTMWFull
      rw [hdeg.2.1, hcf.2.1, ← hcf.1, hdeg.1]; unfold deltaRhoMassFull
      have hdet := ho.2.2.2.2.2.2.2.1
      field_simp [ho.1.ne', hm0.ne', (sub_pos.mpr ho.2.2.2.2.2.1).ne']
      linear_combination (mZSqFull mZ0Sq mPhiSq 0 sW eps - mZ0Sq) * hdet
    rw [hrel]; ring
  have hS_lim : Tendsto (fun eps : ℝ =>
      deltaSFullMatrix alphaInv cW2 sW mZ0Sq mPhiSq 0 eps / deltaSKinMix alphaInv cW2 sW r 0 eps)
      (𝓝[≠] 0) (𝓝 (1 + sW ^ 2 / (r - 1))) := by
    have hR_lim : Tendsto (fun eps : ℝ =>
        sW ^ 2 + cW2 * (mZPrimeSqFull mZ0Sq mPhiSq 0 sW eps - mZSqFull mZ0Sq mPhiSq 0 sW eps) /
          (kinMixScale eps ^ 2 * mPhiSq)) (𝓝[≠] 0) (𝓝 (sW ^ 2 + cW2 * ((r - 1) / r))) := by
      have hinv : Tendsto (fun eps : ℝ =>
          (mZPrimeSqFull mZ0Sq mPhiSq 0 sW eps - mZSqFull mZ0Sq mPhiSq 0 sW eps) /
            (kinMixScale eps ^ 2 * mPhiSq)) (𝓝[≠] 0) (𝓝 ((r - 1) / r)) := by
        have h1 := hF_lim.inv₀ (div_ne_zero (by linarith) (sub_pos.mpr hr_gt).ne')
        rw [inv_div] at h1
        exact h1.congr fun eps => inv_div _ _
      have h2 := (tendsto_const_nhds (x := sW ^ 2)).add (hinv.const_mul cW2)
      exact h2.congr fun eps => by ring
    have hprod : Tendsto (fun eps : ℝ =>
        (sW ^ 2 + cW2 * (mZPrimeSqFull mZ0Sq mPhiSq 0 sW eps - mZSqFull mZ0Sq mPhiSq 0 sW eps) /
          (kinMixScale eps ^ 2 * mPhiSq)) *
        (deltaTFullMatrix alphaInv sW mZ0Sq mPhiSq 0 eps / deltaTKinMix alphaInv sW r 0 eps))
        (𝓝[≠] 0) (𝓝 (1 + sW ^ 2 / (r - 1))) := by
      have hval : (sW ^ 2 + cW2 * ((r - 1) / r)) * (r / (r - 1)) = 1 + sW ^ 2 / (r - 1) := by
        field_simp [(by linarith : r ≠ 0), (sub_pos.mpr hr_gt).ne']; nlinarith [hcs]
      rw [← hval]; exact hR_lim.mul hT_lim
    refine hprod.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)),
      self_mem_nhdsWithin] with eps hepsI heps0
    have heps : eps ^ 2 < 1 := by nlinarith [hepsI.1, hepsI.2]
    have hq := qhZero_ratio_exact_formula ha hc hsW hm0 hheavy heps heps0
    rw [← hq.2.2, (deltaSTKinMix_identities_and_decoupling alphaInv cW2 sW 1 0 eps).2.2.2.2.1 r hr_gt.ne']
    field_simp [hc.ne', hq.2.1.ne]
  have hr1_lim : Tendsto (fun r' : ℝ => 1 / (r' - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
  have hS_r : Tendsto (fun r' : ℝ => 1 + sW ^ 2 / (r' - 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun r' : ℝ => 1 + sW ^ 2 * (1 / (r' - 1))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hr1_lim.const_mul (sW ^ 2))
    exact h1.congr fun r' => by ring
  have hT_r : Tendsto (fun r' : ℝ => r' / (r' - 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun r' : ℝ => 1 + 1 / (r' - 1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hr1_lim
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with r' hr'
    field_simp [(sub_pos.mpr hr').ne']; ring
  exact ⟨hSMW_lim, hMW_lim, hS_lim, hT_lim, hS_r, hT_r⟩

end EverythingIsALie.Translators.U1X
