/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Occam.Runs.Unified360Occam.U1XFullMatrixLimits

/-!
# Exact Full-Matrix `U(1)_X` `Obs 6` Forward Map and `paramsOn = 3` (Including `q_H = 0`)

Constructs the exact full-matrix `Z`-pole `Obs 6` forward map `u1XBrokenFullMatrixMap6` built from
the named physical-observable oblique shifts `(deltaSFullMatrix, deltaTFullMatrix)` in
`U1XFullMatrixBase.lean` (`δs²_kin = c_W² κ / (1 + κ)` and `ρ_Z = (M_{Z_0}² / M_Z²) cos² ξ (1 + κ)²`)
and proves:
1. **`u1XBrokenFullMatrixMap6_qhZero_paramsOn` & `u1XBrokenFullMatrixMap6_qhNeZero_paramsOn`:**
   even at `q_H = 0`, the exact `Z`-pole `(ρ_Z, s²_eff)` map has **`paramsOn = 3`, `predictionsOn = 3`**
   on `Obs 6` (strictly raising the leading-order count `2` in `U1XBoundsAndParams.lean` to `3`
   because the physical `cos² ξ_exact` `Z`-width suppression separates `ρ_Z - 1` from `Δρ_mass`,
   generating nonzero Peskin–Takeuchi `ΔU ≠ 0` between `M_W` and `ρ_Z`).
2. **`u1XBrokenFullMatrixMap6_forall_paramsOn_and_decoupling`:** unifies all `q_H : ℝ`, proves
   heavy-`Z'` decoupling to `smPoint6` for every fixed `|ε| < 1` and `g_X > 0`, and records the
   non-oblique `directZXCoupling` non-vanishing witness at `q_H = 0, ε = 3/10, g_X = 1/10`.
-/

open Filter Topology Set
open EverythingIsALie.Data EverythingIsALie.Likelihood EverythingIsALie.Parameters
open EverythingIsALie.Translators.OneLoopEW

namespace EverythingIsALie.Translators.U1X

/-- Exact full-matrix `Z`-pole `Obs 6` forward map `(ΔS_full, ΔT_full, κ_V, κ_F, κ_g, κ_γ)` for
broken `U(1)_X` models (`θ = ![g_X, M_Φ, ε, θ_H]`). -/
noncomputable def u1XBrokenFullMatrixMap6 (qH : ℝ) (θ : Fin 4 → ℝ) : Obs 6 :=
  let delta : ℝ := 2 * qH * θ 0 / (u1XRefGZ : ℝ)
  ![deltaSFullMatrix (alphaMZInvPDG : ℝ) (cos2ThetaWPDG : ℝ) u1XRefSW (u1XRefMZ0Sq : ℝ) ((θ 1) ^ 2) delta (θ 2),
    deltaTFullMatrix (alphaMZInvPDG : ℝ) u1XRefSW (u1XRefMZ0Sq : ℝ) ((θ 1) ^ 2) delta (θ 2),
    Real.cos (θ 3), Real.cos (θ 3), Real.cos (θ 3), Real.cos (θ 3)]

private lemma fullMatrix_paramsOn_le_three (qH : ℝ) :
    paramsOn (u1XBrokenFullMatrixMap6 qH) u1XBrokenDomain ≤ 3 := by
  let g : (Fin 3 → ℝ) → Obs 6 := fun u => ![u 0, u 1, u 2, u 2, u 2, u 2]
  have hg : Differentiable ℝ g := by
    rw [differentiable_pi]; intro i; fin_cases i <;> exact differentiable_apply _
  have hfac : u1XBrokenFullMatrixMap6 qH = g ∘ fun θ =>
      ![u1XBrokenFullMatrixMap6 qH θ 0, u1XBrokenFullMatrixMap6 qH θ 1, Real.cos (θ 3)] := by
    funext θ i; fin_cases i <;> rfl
  rw [hfac]; exact paramsOn_le_of_factorOn g hg.differentiableOn _ (mapsTo_univ _ _)

/-- Exact `(ΔS_full, ΔT_full)` evaluation lemma parameterized by `(a, b)` where
`s² M_Φ² = (1 - a)(1 + b) M_{Z_0}²`, `Δ_eff² = a b`, and `κ = s_W η Δ_eff / b`. -/
private lemma fullMatrix_eval_of_ab {alphaInv cW2 sW mZ0Sq mPhiSq delta eps a b kVal : ℝ}
    (hm0 : 0 < mZ0Sq) (hheavy : mZ0Sq < mPhiSq) (heps : eps ^ 2 < 1)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hs2mP : kinMixScale eps ^ 2 * mPhiSq = (1 - a) * (1 + b) * mZ0Sq)
    (hd2 : deltaEffOf delta sW eps ^ 2 = a * b)
    (hk : sW * kinMixEta eps * deltaEffOf delta sW eps / b = kVal) :
    let rhoZVal := (1 / (1 - a)) * (b / (a + b)) * (1 + kVal) ^ 2
    deltaSFullMatrix alphaInv cW2 sW mZ0Sq mPhiSq delta eps =
      alphaInv * (4 * cW2 * ((cW2 - sW ^ 2) * (kVal / (1 + kVal)) -
        sW ^ 2 * (a / (1 - a)) + sW ^ 2 * (rhoZVal - 1))) ∧
    deltaTFullMatrix alphaInv sW mZ0Sq mPhiSq delta eps =
      alphaInv * (rhoZVal - 1) := by
  have hdisc : zxDisc mZ0Sq ((1 - a) * (1 + b) * mZ0Sq) (deltaEffOf delta sW eps) =
      ((a + b) * mZ0Sq) ^ 2 := by unfold zxDisc; rw [hd2]; ring
  have hsqrt : Real.sqrt (zxDisc mZ0Sq ((1 - a) * (1 + b) * mZ0Sq) (deltaEffOf delta sW eps)) =
      (a + b) * mZ0Sq := by rw [hdisc, Real.sqrt_sq (by positivity)]
  have hmZ : mZSqFull mZ0Sq mPhiSq delta sW eps = (1 - a) * mZ0Sq := by
    unfold mZSqFull mZSqEig; rw [hs2mP, hsqrt, hd2]; ring
  have hmZP : mZPrimeSqFull mZ0Sq mPhiSq delta sW eps = (1 + b) * mZ0Sq := by
    unfold mZPrimeSqFull mZPrimeSqEig; rw [hs2mP, hsqrt, hd2]; ring
  have hcf := deltaSTFullMatrix_closed_form (alphaInv := alphaInv) (cW2 := cW2)
    (delta := delta) (sW := sW) hm0 hheavy heps
  have hk_eq : sW * kinMixEta eps * deltaEffOf delta sW eps * mZ0Sq /
      (mZPrimeSqFull mZ0Sq mPhiSq delta sW eps - mZ0Sq) = kVal := by
    rw [hmZP, ← hk, show (1 + b) * mZ0Sq - mZ0Sq = b * mZ0Sq by ring]
    field_simp [hm0.ne', hb0.ne']
  have hcos_eq : (mZPrimeSqFull mZ0Sq mPhiSq delta sW eps - mZ0Sq) /
      (mZPrimeSqFull mZ0Sq mPhiSq delta sW eps - mZSqFull mZ0Sq mPhiSq delta sW eps) = b / (a + b) := by
    rw [hmZ, hmZP, show (1 + b) * mZ0Sq - mZ0Sq = b * mZ0Sq by ring,
      show (1 + b) * mZ0Sq - (1 - a) * mZ0Sq = (a + b) * mZ0Sq by ring]
    field_simp [hm0.ne', (show a + b ≠ 0 by positivity)]
  have hmrat : mZ0Sq / mZSqFull mZ0Sq mPhiSq delta sW eps = 1 / (1 - a) := by
    rw [hmZ]; field_simp [hm0.ne', (sub_pos.mpr ha1).ne']
  have hrho : mZ0Sq / mZSqFull mZ0Sq mPhiSq delta sW eps - 1 = a / (1 - a) := by
    rw [hmrat]; field_simp [(sub_pos.mpr ha1).ne']; ring
  exact ⟨by rw [hcf.2.2.2.2.1, hk_eq, hcos_eq, hrho, hmrat],
    by rw [hcf.2.2.2.2.2, hk_eq, hcos_eq, hmrat]⟩

/-- **Exact Full-Matrix `q_H = 0` Output-Side `paramsOn = 3` Theorem:**
unlike the leading-order map `u1XBrokenMap6 0` (`paramsOn = 2`, `predictionsOn = 4`), the exact
full-matrix `Z`-pole map `u1XBrokenFullMatrixMap6 0` has **`paramsOn = 3`, `predictionsOn = 3`**
on `Obs 6`: the physical `cos² ξ_exact` `Z`-width suppression separates `ρ_Z - 1` from `Δρ_mass`
(inducing nonzero Peskin–Takeuchi `ΔU ≠ 0` between `M_W` and `ρ_Z`), giving exact algebraic
inversion `w = (u - s_W² v) / c_W²`, `a = w / (1 + w)`, `b = a (1 - v) / (v - a)`. -/
theorem u1XBrokenFullMatrixMap6_qhZero_paramsOn :
    paramsOn (u1XBrokenFullMatrixMap6 0) u1XBrokenDomain = 3 ∧
    predictionsOn (u1XBrokenFullMatrixMap6 0) u1XBrokenDomain = 3 := by
  have hup := fullMatrix_paramsOn_le_three 0
  let π : Obs 6 → Obs 3 := fun y => ![y 0, y 1, y 2]
  have hπ : Differentiable ℝ π := by
    rw [differentiable_pi]; intro i; fin_cases i <;> exact differentiable_apply _
  set alphaInv : ℝ := (alphaMZInvPDG : ℝ); set cW2 : ℝ := (cos2ThetaWPDG : ℝ)
  set sW : ℝ := u1XRefSW; set mZ0Sq : ℝ := (u1XRefMZ0Sq : ℝ)
  have ha_pos : 0 < alphaInv := by simp only [alphaInv, alphaMZInvPDG]; norm_num
  have hc_pos : 0 < cW2 := by simp only [cW2, cos2ThetaWPDG, sin2ThetaWPDG]; norm_num
  have hsW2 : sW ^ 2 = (sin2ThetaWPDG : ℝ) := Real.sq_sqrt (by unfold sin2ThetaWPDG; norm_num)
  have hsW_pos : 0 < sW := Real.sqrt_pos.mpr (by unfold sin2ThetaWPDG; norm_num)
  have hm0 : 0 < mZ0Sq := by simp only [mZ0Sq, u1XRefMZ0Sq, mzGeVPDG]; positivity
  set A : ℝ := alphaInv * (4 * cW2)
  have hA_pos : 0 < A := by positivity
  let U : Set (Obs 3) := {z |
    40 / 1000 < -z 0 / A ∧ -z 0 / A < 50 / 1000 ∧
    70 / 1000 < -z 1 / alphaInv ∧ -z 1 / alphaInv < 80 / 1000 ∧
    0 < z 2 ∧ z 2 < 1}
  have hOpenU : IsOpen U :=
    (isOpen_lt continuous_const (by fun_prop : Continuous fun z : Obs 3 => -z 0 / A)).inter
      ((isOpen_lt (by fun_prop : Continuous fun z : Obs 3 => -z 0 / A) continuous_const).inter
        ((isOpen_lt continuous_const (by fun_prop : Continuous fun z : Obs 3 => -z 1 / alphaInv)).inter
          ((isOpen_lt (by fun_prop : Continuous fun z : Obs 3 => -z 1 / alphaInv) continuous_const).inter
            ((isOpen_lt continuous_const (continuous_apply 2)).inter
              (isOpen_lt (continuous_apply 2) continuous_const)))))
  have hsub : U ⊆ π '' (u1XBrokenFullMatrixMap6 0 '' u1XBrokenDomain) := fun z ⟨hu0, hu1, hv0, hv1, hz20, hz21⟩ => by
    obtain ⟨u, rfl_u⟩ : ∃ u : ℝ, u = -z 0 / A := ⟨_, rfl⟩
    obtain ⟨v, rfl_v⟩ : ∃ v : ℝ, v = -z 1 / alphaInv := ⟨_, rfl⟩
    obtain ⟨w, rfl_w⟩ : ∃ w : ℝ, w = (u - sW ^ 2 * v) / cW2 := ⟨_, rfl⟩
    have hw_lo : (25 / 1000 : ℝ) < w := by
      rw [rfl_w, lt_div_iff₀ hc_pos, hsW2]
      simp only [cW2, cos2ThetaWPDG, sin2ThetaWPDG]; push_cast
      linarith only [rfl_u, rfl_v, hu0, hv1]
    have hw_hi : w < 45 / 1000 := by
      rw [rfl_w, div_lt_iff₀ hc_pos, hsW2]
      simp only [cW2, cos2ThetaWPDG, sin2ThetaWPDG]; push_cast
      linarith only [rfl_u, rfl_v, hu1, hv0]
    obtain ⟨a, rfl_a⟩ : ∃ a : ℝ, a = w / (1 + w) := ⟨_, rfl⟩
    have ha0 : 0 < a := by rw [rfl_a]; exact div_pos (by linarith only [hw_lo]) (by linarith only [hw_lo])
    have ha1 : a < 1 := by rw [rfl_a]; exact (div_lt_one (by linarith only [hw_lo])).mpr (by linarith only [hw_lo])
    have ha_lo : (24 / 1000 : ℝ) < a := by rw [rfl_a, lt_div_iff₀ (by linarith only [hw_lo])]; linarith only [hw_lo]
    have ha_hi : a < 45 / 1000 := by
      have : a < w := by rw [rfl_a, div_lt_iff₀ (by linarith only [hw_lo])]; nlinarith only [hw_lo]
      linarith only [this, hw_hi]
    have hv_gt_a : a < v := by linarith only [rfl_v, hv0, ha_hi]
    have hv_lt_1 : v < 1 := by linarith only [rfl_v, hv1]
    obtain ⟨b, rfl_b⟩ : ∃ b : ℝ, b = a * (1 - v) / (v - a) := ⟨_, rfl⟩
    have hb0 : 0 < b := by rw [rfl_b]; exact div_pos (mul_pos ha0 (sub_pos.mpr hv_lt_1)) (sub_pos.mpr hv_gt_a)
    have hb_lo : (1 / 3 : ℝ) < b := by
      rw [rfl_b, lt_div_iff₀ (sub_pos.mpr hv_gt_a)]; nlinarith only [rfl_v, hv1, ha_lo]
    obtain ⟨y, rfl_y⟩ : ∃ y : ℝ, y = a * b := ⟨_, rfl⟩
    have hy0 : 0 < y := by rw [rfl_y]; exact mul_pos ha0 hb0
    obtain ⟨s2, rfl_s2⟩ : ∃ s2 : ℝ, s2 = 1 + y / sW ^ 2 := ⟨_, rfl⟩
    have hs2_pos : 0 < s2 := by rw [rfl_s2]; exact add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hy0.le (sq_nonneg sW))
    have hP_gt_s2 : s2 < (1 - a) * (1 + b) := by
      have hcoef : (7 / 10 : ℝ) < 1 - a - a / sW ^ 2 := by
        rw [hsW2]; simp only [sin2ThetaWPDG]; push_cast; linarith only [ha_hi]
      have h1 : a < b * (1 - a - a / sW ^ 2) := by nlinarith only [hcoef, hb_lo, ha_hi]
      have h2 : (1 - a) * (1 + b) - s2 = b * (1 - a - a / sW ^ 2) - a := by rw [rfl_s2, rfl_y]; ring
      linarith only [h1, h2]
    obtain ⟨eps, rfl_eps⟩ : ∃ eps : ℝ, eps = Real.sqrt (y / (sW ^ 2 + y)) := ⟨_, rfl⟩
    have hden_y : 0 < sW ^ 2 + y := add_pos (sq_pos_of_pos hsW_pos) hy0
    have heps_pos : 0 < eps := by rw [rfl_eps]; exact Real.sqrt_pos.mpr (div_pos hy0 hden_y)
    have heps2 : eps ^ 2 = y / (sW ^ 2 + y) := by rw [rfl_eps]; exact Real.sq_sqrt (div_nonneg hy0.le hden_y.le)
    have heps2_lt1 : eps ^ 2 < 1 := by
      rw [heps2, div_lt_one hden_y]; exact lt_add_of_pos_left y (sq_pos_of_pos hsW_pos)
    have heps_abs : |eps| < 1 := by rw [abs_of_pos heps_pos]; nlinarith only [heps2_lt1, heps_pos]
    have hs_eq : kinMixScale eps ^ 2 = s2 := by
      rw [kinMixScale_sq heps2_lt1, heps2, rfl_s2]; field_simp [hsW_pos.ne', hden_y.ne']; ring
    have heta2_eq : kinMixEta eps ^ 2 = y / sW ^ 2 := by
      have h1 := kinMixScale_sq_eq_one_add_eta_sq heps2_lt1; rw [hs_eq, rfl_s2] at h1; linarith only [h1]
    obtain ⟨mPhi, rfl_mPhi⟩ : ∃ mPhi : ℝ, mPhi = Real.sqrt (((1 - a) * (1 + b) / s2) * mZ0Sq) := ⟨_, rfl⟩
    have hr_gt1 : 1 < (1 - a) * (1 + b) / s2 := (one_lt_div hs2_pos).mpr hP_gt_s2
    have hmPhi2 : mPhi ^ 2 = ((1 - a) * (1 + b) / s2) * mZ0Sq := by
      rw [rfl_mPhi]; exact Real.sq_sqrt (mul_nonneg (lt_trans zero_lt_one hr_gt1).le hm0.le)
    have hheavy : mZ0Sq < mPhi ^ 2 := by rw [hmPhi2]; exact lt_mul_of_one_lt_left hm0 hr_gt1
    have hmPhi_gt : (mzGeVPDG : ℝ) < mPhi := by
      have hmZ0_nn : (0 : ℝ) ≤ (mzGeVPDG : ℝ) := by unfold mzGeVPDG; norm_num
      have hsq : (mzGeVPDG : ℝ) ^ 2 = mZ0Sq := by simp only [mZ0Sq, u1XRefMZ0Sq]; push_cast; rfl
      rw [← Real.sqrt_sq hmZ0_nn, rfl_mPhi]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [← hmPhi2, hsq]; exact hheavy)
    have hs2mP_eq : kinMixScale eps ^ 2 * mPhi ^ 2 = (1 - a) * (1 + b) * mZ0Sq := by
      rw [hs_eq, hmPhi2]; field_simp [hs2_pos.ne']
    have hdEff_eq : deltaEffOf 0 sW eps = -(sW * kinMixEta eps) := by simp only [deltaEffOf, kinMixEta]; ring
    have ht2_eq : (sW * kinMixEta eps) ^ 2 = a * b := by
      rw [mul_pow, heta2_eq, rfl_y]; field_simp [hsW_pos.ne']
    have hd2_eq : deltaEffOf 0 sW eps ^ 2 = a * b := by rw [hdEff_eq, neg_sq, ht2_eq]
    have hk_eq : sW * kinMixEta eps * deltaEffOf 0 sW eps / b = -a := by
      rw [hdEff_eq, show sW * kinMixEta eps * -(sW * kinMixEta eps) = -(sW * kinMixEta eps) ^ 2 by ring, ht2_eq]
      field_simp [hb0.ne']
    have heval := fullMatrix_eval_of_ab (alphaInv := alphaInv) (cW2 := cW2)
      hm0 hheavy heps2_lt1 ha0 ha1 hb0 hs2mP_eq hd2_eq hk_eq
    have hrhoZ_eq : (1 / (1 - a)) * (b / (a + b)) * (1 + -a) ^ 2 - 1 = -v := by
      have h1 : (1 / (1 - a)) * (b / (a + b)) * (1 + -a) ^ 2 - 1 = -(a * (1 + b) / (a + b)) := by
        field_simp [(sub_pos.mpr ha1).ne', (show a + b ≠ 0 by positivity)]; ring
      rw [h1, rfl_b]
      field_simp [(sub_pos.mpr hv_gt_a).ne', ha0.ne', (sub_pos.mpr ha1).ne']; ring
    have haw : a / (1 - a) = w := by rw [rfl_a]; field_simp [(show 1 + w ≠ 0 by linarith only [hw_lo])]; ring
    have hS_val : deltaSFullMatrix alphaInv cW2 sW mZ0Sq (mPhi ^ 2) 0 eps = z 0 := by
      rw [heval.1, hrhoZ_eq, show -a / (1 + -a) = -(a / (1 - a)) by rw [← sub_eq_add_neg, neg_div], haw]
      have hwu : cW2 * w + sW ^ 2 * v = u := by rw [rfl_w]; field_simp [hc_pos.ne']; ring
      have hcomb : (cW2 - sW ^ 2) * -w - sW ^ 2 * w + sW ^ 2 * -v = -u := by linarith only [hwu]
      rw [hcomb, rfl_u]; simp only [A]; field_simp [ha_pos.ne', hc_pos.ne']
    have hT_val : deltaTFullMatrix alphaInv sW mZ0Sq (mPhi ^ 2) 0 eps = z 1 := by
      rw [heval.2, hrhoZ_eq, rfl_v]; field_simp [ha_pos.ne']
    obtain ⟨th, rfl_th⟩ : ∃ th : ℝ, th = Real.arccos (z 2) := ⟨_, rfl⟩
    have hth0 : 0 < th := by rw [rfl_th]; exact Real.arccos_pos.mpr hz21
    have hth1 : th < Real.pi / 2 := by rw [rfl_th]; exact Real.arccos_lt_pi_div_two.mpr hz20
    have hth_lo : -Real.pi / 2 < th := by linarith only [hth0, Real.pi_pos]
    refine ⟨u1XBrokenFullMatrixMap6 0 ![1, mPhi, eps, th],
      ⟨![1, mPhi, eps, th], ⟨by norm_num, hmPhi_gt, heps_abs, hth_lo, hth1⟩, rfl⟩, ?_⟩
    funext j; fin_cases j
    · change deltaSFullMatrix alphaInv cW2 sW mZ0Sq (mPhi ^ 2) (2 * 0 * 1 / (u1XRefGZ : ℝ)) eps = z 0
      rw [show (2 * (0 : ℝ) * 1 / (u1XRefGZ : ℝ)) = 0 by ring]; exact hS_val
    · change deltaTFullMatrix alphaInv sW mZ0Sq (mPhi ^ 2) (2 * 0 * 1 / (u1XRefGZ : ℝ)) eps = z 1
      rw [show (2 * (0 : ℝ) * 1 / (u1XRefGZ : ℝ)) = 0 by ring]; exact hT_val
    · change Real.cos th = z 2; rw [rfl_th]; exact Real.cos_arccos (by linarith only [hz20]) (by linarith only [hz21])
  have hmem : π '' (u1XBrokenFullMatrixMap6 0 '' u1XBrokenDomain) ∈
      𝓝 (![-(45 / 1000 : ℝ) * A, -(75 / 1000 : ℝ) * alphaInv, 1 / 2] : Obs 3) := by
    refine Filter.mem_of_superset (hOpenU.mem_nhds ?_) hsub
    simp only [U, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [neg_mul, neg_neg, mul_div_cancel_right₀ _ hA_pos.ne',
      neg_mul, neg_neg, mul_div_cancel_right₀ _ ha_pos.ne']
    norm_num
  have hlow : 3 ≤ paramsOn (u1XBrokenFullMatrixMap6 0) u1XBrokenDomain :=
    (paramDim_eq_of_mem_nhds hmem).symm.trans_le (paramDim_image_le _ hπ)
  have hp : paramsOn (u1XBrokenFullMatrixMap6 0) u1XBrokenDomain = 3 := by omega
  exact ⟨hp, by unfold predictionsOn; omega⟩

/-- **Exact Full-Matrix `q_H ≠ 0` Output-Side `paramsOn = 3` Theorem:**
proves `paramsOn (u1XBrokenFullMatrixMap6 qH) u1XBrokenDomain = 3` and `predictionsOn = 3`
for every `q_H ≠ 0` via exact algebraic inversion at fixed `a = 1 / 10`. -/
theorem u1XBrokenFullMatrixMap6_qhNeZero_paramsOn {qH : ℝ} (hqH : qH ≠ 0) :
    paramsOn (u1XBrokenFullMatrixMap6 qH) u1XBrokenDomain = 3 ∧
    predictionsOn (u1XBrokenFullMatrixMap6 qH) u1XBrokenDomain = 3 := by
  have hup := fullMatrix_paramsOn_le_three qH
  let π : Obs 6 → Obs 3 := fun y => ![y 0, y 1, y 2]
  have hπ : Differentiable ℝ π := by
    rw [differentiable_pi]; intro i; fin_cases i <;> exact differentiable_apply _
  set alphaInv : ℝ := (alphaMZInvPDG : ℝ); set cW2 : ℝ := (cos2ThetaWPDG : ℝ)
  set sW : ℝ := u1XRefSW; set mZ0Sq : ℝ := (u1XRefMZ0Sq : ℝ); set gZ : ℝ := (u1XRefGZ : ℝ)
  have ha_pos : 0 < alphaInv := by simp only [alphaInv, alphaMZInvPDG]; norm_num
  have hc_pos : 0 < cW2 := by simp only [cW2, cos2ThetaWPDG, sin2ThetaWPDG]; norm_num
  have hgZ_pos : 0 < gZ := by simp only [gZ, u1XRefGZ, mzGeVPDG, ewVevGeV]; norm_num
  have hsW2 : sW ^ 2 = (sin2ThetaWPDG : ℝ) := Real.sq_sqrt (by unfold sin2ThetaWPDG; norm_num)
  have hsW_pos : 0 < sW := Real.sqrt_pos.mpr (by unfold sin2ThetaWPDG; norm_num)
  have hcs_sub : 0 < cW2 - sW ^ 2 := by rw [hsW2]; simp only [cW2, cos2ThetaWPDG, sin2ThetaWPDG]; norm_num
  have hm0 : 0 < mZ0Sq := by simp only [mZ0Sq, u1XRefMZ0Sq, mzGeVPDG]; positivity
  set A : ℝ := alphaInv * (4 * cW2)
  have hA_pos : 0 < A := by positivity
  let U : Set (Obs 3) := {z |
    |z 0 / A| < 5 / 1000 ∧ 5 / 100 < z 1 / alphaInv ∧ z 1 / alphaInv < 7 / 100 ∧
    0 < z 2 ∧ z 2 < 1}
  have hOpenU : IsOpen U :=
    (isOpen_lt (by fun_prop : Continuous fun z : Obs 3 => |z 0 / A|) continuous_const).inter
      ((isOpen_lt continuous_const (by fun_prop : Continuous fun z : Obs 3 => z 1 / alphaInv)).inter
        ((isOpen_lt (by fun_prop : Continuous fun z : Obs 3 => z 1 / alphaInv) continuous_const).inter
          ((isOpen_lt continuous_const (continuous_apply 2)).inter
            (isOpen_lt (continuous_apply 2) continuous_const))))
  have hsub : U ⊆ π '' (u1XBrokenFullMatrixMap6 qH '' u1XBrokenDomain) := fun z ⟨hu, hv0, hv1, hz20, hz21⟩ => by
    obtain ⟨u, rfl_u⟩ : ∃ u : ℝ, u = z 0 / A := ⟨_, rfl⟩
    obtain ⟨v, rfl_v⟩ : ∃ v : ℝ, v = z 1 / alphaInv := ⟨_, rfl⟩
    have hu_lo : -(5 / 1000 : ℝ) < u := by rw [rfl_u]; exact (abs_lt.mp hu).1
    have hu_hi : u < 5 / 1000 := by rw [rfl_u]; exact (abs_lt.mp hu).2
    have hv_lo : (5 / 100 : ℝ) < v := by linarith only [rfl_v, hv0]
    have hv_hi : v < 7 / 100 := by linarith only [rfl_v, hv1]
    obtain ⟨k, rfl_k⟩ : ∃ k : ℝ, k = (u + sW ^ 2 * (1 / 9 - v)) / (cW2 - sW ^ 2) := ⟨_, rfl⟩
    have hk_pos : 0 < k := by
      rw [rfl_k, div_pos_iff_of_pos_right hcs_sub, hsW2]
      simp only [sin2ThetaWPDG]; push_cast; linarith only [hu_lo, hv_hi]
    have hk_lt : k < 1 / 25 := by
      rw [rfl_k, div_lt_iff₀ hcs_sub, hsW2]
      simp only [cW2, cos2ThetaWPDG, sin2ThetaWPDG]; push_cast; linarith only [hu_hi, hv_lo]
    obtain ⟨kap, rfl_kap⟩ : ∃ kap : ℝ, kap = k / (1 - k) := ⟨_, rfl⟩
    have hkap_pos : 0 < kap := by rw [rfl_kap]; exact div_pos hk_pos (by linarith only [hk_lt])
    have hkap_lt : kap < 1 / 24 := by rw [rfl_kap, div_lt_iff₀ (by linarith only [hk_lt])]; linarith only [hk_lt]
    obtain ⟨R, rfl_R⟩ : ∃ R : ℝ, R = (9 / 10) * (1 + v) * (1 - k) ^ 2 := ⟨_, rfl⟩
    have hR_lo : (85 / 100 : ℝ) < R := by rw [rfl_R]; nlinarith only [hv_lo, hk_lt]
    have hR_hi : R < 97 / 100 := by
      have h1k2 : (1 - k) ^ 2 < 1 := by nlinarith only [hk_pos, hk_lt]
      rw [rfl_R]; nlinarith only [hv_hi, h1k2]
    obtain ⟨b, rfl_b⟩ : ∃ b : ℝ, b = (1 / 10) * R / (1 - R) := ⟨_, rfl⟩
    have hb_lo : (1 / 2 : ℝ) < b := by rw [rfl_b, lt_div_iff₀ (by linarith only [hR_hi])]; linarith only [hR_lo]
    have hb0 : 0 < b := by linarith only [hb_lo]
    obtain ⟨sgn, rfl_sgn⟩ : ∃ sgn : ℝ, sgn = if 0 < qH then 1 else -1 := ⟨_, rfl⟩
    have hsgn2 : sgn ^ 2 = 1 := by rw [rfl_sgn]; split_ifs <;> norm_num
    obtain ⟨d, rfl_d⟩ : ∃ d : ℝ, d = sgn * Real.sqrt ((1 / 10) * b) := ⟨_, rfl⟩
    have hrtab_pos : 0 < Real.sqrt ((1 / 10) * b) := Real.sqrt_pos.mpr (by linarith only [hb0])
    have hd2 : d ^ 2 = (1 / 10) * b := by
      rw [rfl_d, mul_pow, hsgn2, one_mul, Real.sq_sqrt (by linarith only [hb0])]
    have hd_ne : d ≠ 0 := by
      rw [rfl_d]; exact mul_ne_zero (by rw [rfl_sgn]; split_ifs <;> norm_num) hrtab_pos.ne'
    obtain ⟨t, rfl_t⟩ : ∃ t : ℝ, t = kap * b / d := ⟨_, rfl⟩
    have ht_eq : t = (10 * kap) * d := by
      rw [rfl_t]; field_simp [hd_ne]; linarith only [hd2]
    have ht2_lt : t ^ 2 < (1 / 50) * b := by
      have hkap2 : kap ^ 2 < 1 / 500 := by nlinarith only [hkap_pos, hkap_lt]
      rw [ht_eq, mul_pow, hd2]; nlinarith only [hkap2, hb0]
    obtain ⟨eps, rfl_eps⟩ : ∃ eps : ℝ, eps = t / Real.sqrt (sW ^ 2 + t ^ 2) := ⟨_, rfl⟩
    have hden_t : 0 < sW ^ 2 + t ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hsW_pos) (sq_nonneg t)
    have hrt_den : 0 < Real.sqrt (sW ^ 2 + t ^ 2) := Real.sqrt_pos.mpr hden_t
    have heps2 : eps ^ 2 = t ^ 2 / (sW ^ 2 + t ^ 2) := by rw [rfl_eps, div_pow, Real.sq_sqrt hden_t.le]
    have heps2_lt1 : eps ^ 2 < 1 := by
      rw [heps2, div_lt_one hden_t]; exact lt_add_of_pos_left (t ^ 2) (sq_pos_of_pos hsW_pos)
    have heps_abs : |eps| < 1 := by rw [abs_lt]; constructor <;> nlinarith only [heps2_lt1]
    have hs2_eq : kinMixScale eps ^ 2 = 1 + t ^ 2 / sW ^ 2 := by
      rw [kinMixScale_sq heps2_lt1, heps2]; field_simp [hsW_pos.ne', hden_t.ne']; ring
    have heta_eq : kinMixEta eps = t / sW := by
      have h1m : 1 - eps ^ 2 = sW ^ 2 / (sW ^ 2 + t ^ 2) := by
        rw [heps2]; field_simp [hden_t.ne']; ring
      unfold kinMixEta; rw [h1m, Real.sqrt_div (sq_nonneg sW), Real.sqrt_sq hsW_pos.le, rfl_eps]
      field_simp [hsW_pos.ne', hrt_den.ne']
    have hs_pos : 0 < kinMixScale eps := div_pos one_pos (Real.sqrt_pos.mpr (sub_pos.mpr heps2_lt1))
    obtain ⟨gX, rfl_gX⟩ : ∃ gX : ℝ, gX = gZ * (d + t) / (2 * qH * kinMixScale eps) := ⟨_, rfl⟩
    have hgX_pos : 0 < gX := by
      rw [rfl_gX, ht_eq, show d + 10 * kap * d = (1 + 10 * kap) * d by ring]
      have h1k : 0 < 1 + 10 * kap := by linarith only [hkap_pos]
      rcases lt_or_gt_of_ne hqH with hneg | hpos
      · have hd_neg : d < 0 := by rw [rfl_d, rfl_sgn, if_neg (not_lt.mpr hneg.le)]; linarith only [hrtab_pos]
        exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hgZ_pos (mul_neg_of_pos_of_neg h1k hd_neg))
          (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos hneg) hs_pos)
      · have hd_pos : 0 < d := by rw [rfl_d, rfl_sgn, if_pos hpos, one_mul]; exact hrtab_pos
        exact div_pos (mul_pos hgZ_pos (mul_pos h1k hd_pos)) (mul_pos (mul_pos two_pos hpos) hs_pos)
    have hP_gt_s2 : kinMixScale eps ^ 2 < (1 - 1 / 10) * (1 + b) := by
      rw [hs2_eq, hsW2]; simp only [sin2ThetaWPDG]; push_cast; linarith only [ht2_lt, hb_lo]
    obtain ⟨mPhi, rfl_mPhi⟩ : ∃ mPhi : ℝ, mPhi = Real.sqrt (((1 - 1 / 10) * (1 + b) / kinMixScale eps ^ 2) * mZ0Sq) := ⟨_, rfl⟩
    have hr1 : 1 < (1 - 1 / 10) * (1 + b) / kinMixScale eps ^ 2 := (one_lt_div (sq_pos_of_pos hs_pos)).mpr hP_gt_s2
    have hmPhi2 : mPhi ^ 2 = ((1 - 1 / 10) * (1 + b) / kinMixScale eps ^ 2) * mZ0Sq := by
      rw [rfl_mPhi]; exact Real.sq_sqrt (mul_nonneg (lt_trans zero_lt_one hr1).le hm0.le)
    have hheavy : mZ0Sq < mPhi ^ 2 := by rw [hmPhi2]; exact lt_mul_of_one_lt_left hm0 hr1
    have hmPhi_gt : (mzGeVPDG : ℝ) < mPhi := by
      have hmZ0_nn : (0 : ℝ) ≤ (mzGeVPDG : ℝ) := by unfold mzGeVPDG; norm_num
      have hsq : (mzGeVPDG : ℝ) ^ 2 = mZ0Sq := by simp only [mZ0Sq, u1XRefMZ0Sq]; push_cast; rfl
      rw [← Real.sqrt_sq hmZ0_nn, rfl_mPhi]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [← hmPhi2, hsq]; exact hheavy)
    have hs2mP_eq : kinMixScale eps ^ 2 * mPhi ^ 2 = (1 - 1 / 10) * (1 + b) * mZ0Sq := by
      rw [hmPhi2]; field_simp [(sq_pos_of_pos hs_pos).ne']
    have hdEff_eq : deltaEffOf (2 * qH * gX / gZ) sW eps = d := by
      have hdelta : 2 * qH * gX / gZ = (d + t) / kinMixScale eps := by
        rw [rfl_gX]; field_simp [hgZ_pos.ne', hqH, hs_pos.ne']
      unfold deltaEffOf; rw [hdelta]
      have hrt_pos : 0 < Real.sqrt (1 - eps ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr heps2_lt1)
      have hsW_eps : sW * eps / Real.sqrt (1 - eps ^ 2) = t := by
        rw [show sW * eps / Real.sqrt (1 - eps ^ 2) = sW * kinMixEta eps by unfold kinMixEta; ring,
          heta_eq]; exact mul_div_cancel₀ _ hsW_pos.ne'
      have hdiv : (d + t) / kinMixScale eps / Real.sqrt (1 - eps ^ 2) = d + t := by
        unfold kinMixScale; field_simp [hrt_pos.ne']
      rw [sub_div, hdiv, hsW_eps]; ring
    have hd2_eq : deltaEffOf (2 * qH * gX / gZ) sW eps ^ 2 = (1 / 10) * b := by rw [hdEff_eq, hd2]
    have hk_eq : sW * kinMixEta eps * deltaEffOf (2 * qH * gX / gZ) sW eps / b = kap := by
      rw [hdEff_eq, heta_eq, mul_div_cancel₀ _ hsW_pos.ne', rfl_t]
      field_simp [hd_ne, hb0.ne']
    have heval := fullMatrix_eval_of_ab (alphaInv := alphaInv) (cW2 := cW2)
      hm0 hheavy heps2_lt1 (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) < 1) hb0
      hs2mP_eq hd2_eq hk_eq
    have h1kap : 1 + kap = 1 / (1 - k) := by rw [rfl_kap]; field_simp [(show 1 - k ≠ 0 by linarith only [hk_lt])]; ring
    have hkap_rat : kap / (1 + kap) = k := by
      rw [h1kap, rfl_kap]; field_simp [(show 1 - k ≠ 0 by linarith only [hk_lt])]
    have hb_rat : b / (1 / 10 + b) = R := by
      rw [rfl_b]; field_simp [(show 1 - R ≠ 0 by linarith only [hR_hi])]; ring
    have hrhoZ_eq : (1 / (1 - 1 / 10)) * (b / (1 / 10 + b)) * (1 + kap) ^ 2 - 1 = v := by
      rw [hb_rat, h1kap, rfl_R]; field_simp [(show 1 - k ≠ 0 by linarith only [hk_lt])]; ring
    have hS_val : deltaSFullMatrix alphaInv cW2 sW mZ0Sq (mPhi ^ 2) (2 * qH * gX / gZ) eps = z 0 := by
      rw [heval.1, hkap_rat, hrhoZ_eq, show (1 / 10 : ℝ) / (1 - 1 / 10) = 1 / 9 by norm_num]
      have hku : (cW2 - sW ^ 2) * k - sW ^ 2 * (1 / 9) + sW ^ 2 * v = u := by
        rw [rfl_k]; field_simp [hcs_sub.ne']; ring
      rw [hku, rfl_u]; simp only [A]; field_simp [ha_pos.ne', hc_pos.ne']
    have hT_val : deltaTFullMatrix alphaInv sW mZ0Sq (mPhi ^ 2) (2 * qH * gX / gZ) eps = z 1 := by
      rw [heval.2, hrhoZ_eq, rfl_v]; field_simp [ha_pos.ne']
    obtain ⟨th, rfl_th⟩ : ∃ th : ℝ, th = Real.arccos (z 2) := ⟨_, rfl⟩
    have hth0 : 0 < th := by rw [rfl_th]; exact Real.arccos_pos.mpr hz21
    have hth1 : th < Real.pi / 2 := by rw [rfl_th]; exact Real.arccos_lt_pi_div_two.mpr hz20
    have hth_lo : -Real.pi / 2 < th := by linarith only [hth0, Real.pi_pos]
    refine ⟨u1XBrokenFullMatrixMap6 qH ![gX, mPhi, eps, th],
      ⟨![gX, mPhi, eps, th], ⟨hgX_pos, hmPhi_gt, heps_abs, hth_lo, hth1⟩, rfl⟩, ?_⟩
    funext j; fin_cases j
    · exact hS_val
    · exact hT_val
    · change Real.cos th = z 2; rw [rfl_th]; exact Real.cos_arccos (by linarith only [hz20]) (by linarith only [hz21])
  have hmem : π '' (u1XBrokenFullMatrixMap6 qH '' u1XBrokenDomain) ∈
      𝓝 (![0, (6 / 100 : ℝ) * alphaInv, 1 / 2] : Obs 3) := by
    refine Filter.mem_of_superset (hOpenU.mem_nhds ?_) hsub
    simp only [U, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_div, abs_zero, mul_div_cancel_right₀ _ ha_pos.ne']
    norm_num
  have hlow : 3 ≤ paramsOn (u1XBrokenFullMatrixMap6 qH) u1XBrokenDomain :=
    (paramDim_eq_of_mem_nhds hmem).symm.trans_le (paramDim_image_le _ hπ)
  have hp : paramsOn (u1XBrokenFullMatrixMap6 qH) u1XBrokenDomain = 3 := by omega
  exact ⟨hp, by unfold predictionsOn; omega⟩

/-- **Universal Exact Full-Matrix `paramsOn = 3`, Decoupling, & Non-Vacuity Theorem:**
for EVERY `q_H : ℝ` (including `q_H = 0`), the exact full-matrix `Z`-pole broken `U(1)_X` map has
`paramsOn = 3`, `predictionsOn = 3` (strictly exceeding `SM_3`'s `paramsOn = 0`, and strictly
raising `q_H = 0` from leading-order `2` to exact `3`), decouples to `smPoint6` as `M_Φ → ∞`
for every fixed `|ε| < 1` and `g_X > 0`, and induces a nonzero non-oblique direct `Z - J_X^μ`
coupling even at `q_H = 0, ε = 3/10, g_X = 1/10`. -/
theorem u1XBrokenFullMatrixMap6_forall_paramsOn_and_decoupling (qH : ℝ) :
    paramsOn (u1XBrokenFullMatrixMap6 qH) u1XBrokenDomain = 3 ∧
    predictionsOn (u1XBrokenFullMatrixMap6 qH) u1XBrokenDomain = 3 ∧
    paramsOn smForwardMap6 Set.univ < paramsOn (u1XBrokenFullMatrixMap6 qH) u1XBrokenDomain ∧
    paramsOn (u1XBrokenMap6 0) u1XBrokenDomain < paramsOn (u1XBrokenFullMatrixMap6 0) u1XBrokenDomain ∧
    directZXCoupling (1 / 10) (u1XRefMZ0Sq : ℝ) ((3 / 2 : ℝ) * (u1XRefMZ0Sq : ℝ)) 0 u1XRefSW (3 / 10) ≠ 0 ∧
    (∀ gX eps : ℝ, 0 < gX → eps ^ 2 < 1 →
      Tendsto (fun mPhi : ℝ => u1XBrokenFullMatrixMap6 qH ![gX, mPhi, eps, 0]) atTop (𝓝 smPoint6)) := by
  have hp : paramsOn (u1XBrokenFullMatrixMap6 qH) u1XBrokenDomain = 3 ∧
      predictionsOn (u1XBrokenFullMatrixMap6 qH) u1XBrokenDomain = 3 := by
    by_cases h0 : qH = 0
    · subst h0; exact u1XBrokenFullMatrixMap6_qhZero_paramsOn
    · exact u1XBrokenFullMatrixMap6_qhNeZero_paramsOn h0
  have ha : (0 : ℝ) < (alphaMZInvPDG : ℝ) := by unfold alphaMZInvPDG; norm_num
  have hc : (0 : ℝ) < (cos2ThetaWPDG : ℝ) := by unfold cos2ThetaWPDG sin2ThetaWPDG; norm_num
  have hsW : 0 < u1XRefSW := Real.sqrt_pos.mpr (by unfold sin2ThetaWPDG; norm_num)
  have hcs : (cos2ThetaWPDG : ℝ) + u1XRefSW ^ 2 = 1 := by
    unfold u1XRefSW; rw [Real.sq_sqrt (by unfold sin2ThetaWPDG; norm_num)]; unfold cos2ThetaWPDG; push_cast; ring
  have hm0 : (0 : ℝ) < (u1XRefMZ0Sq : ℝ) := by unfold u1XRefMZ0Sq mzGeVPDG; positivity
  have hdirect :
      directZXCoupling (1 / 10) (u1XRefMZ0Sq : ℝ) ((3 / 2 : ℝ) * (u1XRefMZ0Sq : ℝ)) 0 u1XRefSW (3 / 10) ≠ 0 := by
    rw [directZXCoupling_ne_zero_iff hm0 (by linarith) (by norm_num)]
    exact ⟨by norm_num, fun h => by linarith [mul_pos hsW (show (0 : ℝ) < 3 / 10 by norm_num)]⟩
  refine ⟨hp.1, hp.2, by rw [smForwardMap6_paramsOn.1, hp.1]; norm_num,
    by rw [u1XBrokenMap6_qhZero_paramsOn.1, u1XBrokenFullMatrixMap6_qhZero_paramsOn.1]; norm_num,
    hdirect, fun gX eps _ heps => ?_⟩
  have hdec := (deltaSTFullMatrix_decoupling_and_ratio_limit hcs ha hc hsW hm0 heps).1
    (2 * qH * gX / (u1XRefGZ : ℝ))
  rw [tendsto_pi_nhds]; intro i; fin_cases i
  · exact hdec.1
  · exact hdec.2
  all_goals simp [u1XBrokenFullMatrixMap6, smPoint6]

end EverythingIsALie.Translators.U1X
