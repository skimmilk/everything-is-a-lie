/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Bridge.CompleteEllipticIntegrals
import EverythingIsALie.Bridge.YangMills2DDouglasKazakov
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Exact Douglas–Kazakov Strong-Coupling Elliptic Branch and Third-Order Phase Transition

This module formalizes the Douglas–Kazakov (1993) strong-coupling elliptic branch (`A > π²`)
for continuum large-`N` 2D Yang–Mills theory on `S²` using the complete elliptic integrals
from `CompleteEllipticIntegrals`, establishing the exact area bijection `[0, 1) → [π², ∞)`,
the exact large-area box limit `F'(A) → -1/24`, and the exact third-order phase transition at
critical area `A_c = π²` with third-derivative jump `F'''(π²⁺) - F'''(π²⁻) = -2 / π⁶ ≠ 0`.

## Main results

- `dkDenom`, `dkArea`, `hasDerivAt_dkDenom`, `hasDerivAt_dkArea`, `strictMonoOn_dkArea`,
  `tendsto_dkArea_one_atTop`: `D'(m) = (1 - m) K'(m)`, `A'(m) = 8 E(m) K'(m) > 0`, `A(0) = π²`, `A(m) → +∞`.
- `dkModulus`, `dkModulus_bijOn`, `hasDerivAt_dkModulus`, `contDiffOn_dkModulus`,
  `tendsto_dkModulus_atTop`: smooth bijection `[π², ∞) → [0, 1)` with `dkModulus A → 1⁻`.
- `dkSecondMomentStrong`, `dkFreeEnergyDerivStrong`, `dkFreeEnergyStrong`, `dkFreeEnergy`,
  `tendsto_dkSecondMomentStrong_one`, `tendsto_dkFreeEnergyDerivStrong_atTop`: exact strong-coupling
  branch, global free energy on `(0, ∞)`, and large-`A` box limit `F_strong'(A) → -1/24`.
- `douglas_kazakov_third_order_phase_transition` & `douglas_kazakov_elliptic_master`:
  global `C²` regularity on `(0, ∞)`, exact 3rd-derivative jump `-2 / π⁶ ≠ 0`, and non-differentiability of `F''` at `π²`.
-/

namespace EverythingIsALie.Bridge.YangMills2D

open MeasureTheory Set Filter Topology Real
open scoped Real

/-! ### Section 1: Strong-Coupling Area Parameterization `dkArea` and Smooth Inverse `dkModulus` -/

/-- Strong-coupling elliptic denominator `D(m) = 2 E(m) - (1 - m) K(m)`. -/
noncomputable def dkDenom (m : ℝ) : ℝ :=
  2 * ellipE m - (1 - m) * ellipK m

/-- Strong-coupling Douglas–Kazakov area parameterization `A(m) = 4 K(m) D(m)`. -/
noncomputable def dkArea (m : ℝ) : ℝ :=
  4 * ellipK m * dkDenom m

lemma dkDenom_zero : dkDenom 0 = Real.pi / 2 := by
  unfold dkDenom; rw [ellipE_zero, ellipK_zero]; ring

theorem dkArea_zero : dkArea 0 = Real.pi ^ 2 := by
  unfold dkArea; rw [ellipK_zero, dkDenom_zero]; ring

/-- Exact derivative identity `D'(m) = (1 - m) K'(m)` for all `m < 1`. -/
theorem hasDerivAt_dkDenom {m : ℝ} (hm : m < 1) :
    HasDerivAt dkDenom ((1 - m) * deriv ellipK m) m := by
  have hK := (hasDerivAt_ellipK_moment hm).congr_deriv (hasDerivAt_ellipK_moment hm).deriv.symm
  have hE := (hasDerivAt_ellipE_moment hm).congr_deriv (hasDerivAt_ellipE_moment hm).deriv.symm
  have h1m : HasDerivAt (fun x : ℝ => 1 - x) (-1) m :=
    ((hasDerivAt_const m (1 : ℝ)).fun_sub (hasDerivAt_id m)).congr_deriv (by ring)
  refine ((hE.const_mul 2).fun_sub (h1m.fun_mul hK)).congr_deriv ?_
  by_cases hm0 : m = 0
  · subst hm0
    rw [ellipK_zero, ellipE_taylor_jet_zero.2.1, ellipK_taylor_jet_zero.2.1]; ring
  · have h1 := two_mul_m_mul_deriv_ellipE hm
    have h2 := two_mul_m_mul_one_sub_mul_deriv_ellipK hm
    have hmul : 2 * m * (2 * deriv ellipE m - (-1 * ellipK m + (1 - m) * deriv ellipK m)) =
        2 * m * ((1 - m) * deriv ellipK m) := by linarith
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hm0) hmul

/-- Exact derivative identity `A'(m) = 8 E(m) K'(m) > 0` for all `m < 1`. -/
theorem hasDerivAt_dkArea {m : ℝ} (hm : m < 1) :
    HasDerivAt dkArea (8 * ellipE m * deriv ellipK m) m := by
  have hK := (hasDerivAt_ellipK_moment hm).congr_deriv (hasDerivAt_ellipK_moment hm).deriv.symm
  refine ((hK.const_mul 4).fun_mul (hasDerivAt_dkDenom hm)).congr_deriv ?_
  unfold dkDenom; ring

lemma dkArea_deriv_pos {m : ℝ} (hm : m < 1) : 0 < 8 * ellipE m * deriv ellipK m :=
  mul_pos (mul_pos (by norm_num) (ellipE_pos hm)) (deriv_ellipK_pos hm)

theorem deriv_dkArea_zero : deriv dkArea 0 = Real.pi ^ 2 / 2 := by
  rw [(hasDerivAt_dkArea zero_lt_one).deriv, ellipE_zero, ellipK_taylor_jet_zero.2.1]; ring

theorem strictMonoOn_dkArea : StrictMonoOn dkArea (Iio 1) :=
  strictMonoOn_of_deriv_pos (convex_Iio 1)
    (fun _ hm => (hasDerivAt_dkArea hm).continuousAt.continuousWithinAt)
    (fun _ hm => by rw [interior_Iio] at hm; rw [(hasDerivAt_dkArea hm).deriv]; exact dkArea_deriv_pos hm)

theorem continuousOn_dkArea : ContinuousOn dkArea (Iio 1) :=
  fun _ hm => (hasDerivAt_dkArea hm).continuousAt.continuousWithinAt

lemma dkDenom_pos {m : ℝ} (hm0 : -1 < m) (hm1 : m < 1) : 0 < dkDenom m := by
  by_cases h0 : 0 ≤ m
  · have hmono : StrictMonoOn dkDenom (Iio 1) :=
      strictMonoOn_of_deriv_pos (convex_Iio 1)
        (fun _ hx => (hasDerivAt_dkDenom hx).continuousAt.continuousWithinAt)
        (fun _ hx => by rw [interior_Iio] at hx; rw [(hasDerivAt_dkDenom hx).deriv]; exact mul_pos (sub_pos.mpr hx) (deriv_ellipK_pos hx))
    rcases eq_or_lt_of_le h0 with rfl | hpos
    · rw [dkDenom_zero]; positivity
    · exact lt_trans (by rw [dkDenom_zero]; positivity) (hmono (mem_Iio.mpr zero_lt_one) hm1 hpos)
  · have hneg : m < 0 := lt_of_not_ge h0
    have hE_ge : Real.pi / 2 ≤ ellipE m := by
      simpa [ellipE] using intervalIntegral.integral_mono_on (μ := volume) (by positivity : (0 : ℝ) ≤ Real.pi / 2)
        intervalIntegrable_const ((by fun_prop : Continuous fun t => Real.sqrt (1 - m * Real.sin t ^ 2)).intervalIntegrable _ _)
        fun t _ => Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (Real.sin t)])
    have hK_le : ellipK m ≤ Real.pi / 2 := by
      simpa [ellipK] using intervalIntegral.integral_mono_on (μ := volume) (by positivity : (0 : ℝ) ≤ Real.pi / 2)
        ((continuous_ellipK_integrand hm1).intervalIntegrable _ _) intervalIntegrable_const fun t _ =>
        (div_le_one (Real.sqrt_pos.mpr (one_sub_mul_sin_sq_pos hm1 t))).mpr
          (Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (Real.sin t)]))
    unfold dkDenom; nlinarith [Real.pi_pos]

/-- Exact `m → 1⁻` limit `dkDenom m → 2`. -/
theorem tendsto_dkDenom_one : Tendsto dkDenom (nhdsWithin 1 (Iio 1)) (nhds 2) := by
  unfold dkDenom
  simpa using (tendsto_ellipE_one.const_mul 2).sub tendsto_one_sub_mul_ellipK_one

/-- Exact `m → 1⁻` divergence `dkArea m → +∞`. -/
theorem tendsto_dkArea_one_atTop : Tendsto dkArea (nhdsWithin 1 (Iio 1)) atTop := by
  unfold dkArea
  exact (tendsto_ellipK_one_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).atTop_mul_pos
    (by norm_num : (0 : ℝ) < 2) tendsto_dkDenom_one

private lemma dkArea_neg_half_lt_pi_sq : dkArea (-(1 / 2 : ℝ)) < Real.pi ^ 2 := by
  rw [← dkArea_zero]
  exact strictMonoOn_dkArea (mem_Iio.mpr (by norm_num)) (mem_Iio.mpr zero_lt_one) (by norm_num)

private lemma dkArea_surj {A : ℝ} (hA : dkArea (-(1 / 2 : ℝ)) < A) :
    ∃ m ∈ Ioo (-(1 / 2 : ℝ)) 1, dkArea m = A := by
  have h1 : ∀ᶠ m in nhdsWithin (1 : ℝ) (Iio 1), m < 1 := self_mem_nhdsWithin
  have hev : ∀ᶠ m in nhdsWithin (1 : ℝ) (Iio 1), A < dkArea m :=
    tendsto_dkArea_one_atTop.eventually (eventually_gt_atTop A)
  have hev2 : ∀ᶠ m in nhdsWithin (1 : ℝ) (Iio 1), -(1 / 2 : ℝ) < m :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 1))
  obtain ⟨b, hb1, hb_gt, hb_lo⟩ := (h1.and (hev.and hev2)).exists
  have hcont : ContinuousOn dkArea (Icc (-(1 / 2 : ℝ)) b) :=
    continuousOn_dkArea.mono fun _ hx => lt_of_le_of_lt hx.2 hb1
  obtain ⟨m, hm, hmeq⟩ := intermediate_value_Ioo hb_lo.le hcont ⟨hA, hb_gt⟩
  exact ⟨m, ⟨hm.1, lt_trans hm.2 hb1⟩, hmeq⟩

/-- Smooth inverse `dkModulus : (dkArea (-1/2), ∞) → (-1/2, 1)` of `dkArea`,
    restricting to a bijection `[π², ∞) → [0, 1)`. -/
noncomputable def dkModulus (A : ℝ) : ℝ :=
  if h : dkArea (-(1 / 2 : ℝ)) < A then (dkArea_surj h).choose else 0

lemma dkModulus_mem {A : ℝ} (hA : dkArea (-(1 / 2 : ℝ)) < A) :
    dkModulus A ∈ Ioo (-(1 / 2 : ℝ)) 1 := by
  simp only [dkModulus, dif_pos hA]; exact (dkArea_surj hA).choose_spec.1

theorem dkArea_dkModulus {A : ℝ} (hA : dkArea (-(1 / 2 : ℝ)) < A) :
    dkArea (dkModulus A) = A := by
  simp only [dkModulus, dif_pos hA]; exact (dkArea_surj hA).choose_spec.2

theorem dkModulus_dkArea {m : ℝ} (hm : m ∈ Ioo (-(1 / 2 : ℝ)) 1) :
    dkModulus (dkArea m) = m := by
  have hA : dkArea (-(1 / 2 : ℝ)) < dkArea m :=
    strictMonoOn_dkArea (mem_Iio.mpr (by norm_num)) hm.2 hm.1
  exact strictMonoOn_dkArea.injOn (dkModulus_mem hA).2 hm.2 (dkArea_dkModulus hA)

theorem dkModulus_pi_sq : dkModulus (Real.pi ^ 2) = 0 := by
  rw [← dkArea_zero]; exact dkModulus_dkArea ⟨by norm_num, zero_lt_one⟩

lemma dkModulus_nonneg_of_ge_pi_sq {A : ℝ} (hA : Real.pi ^ 2 ≤ A) :
    0 ≤ dkModulus A := by
  have hA' : dkArea (-(1 / 2 : ℝ)) < A := lt_of_lt_of_le dkArea_neg_half_lt_pi_sq hA
  by_contra hlt; push Not at hlt
  have hltA := strictMonoOn_dkArea (dkModulus_mem hA').2 (mem_Iio.mpr zero_lt_one) hlt
  rw [dkArea_dkModulus hA', dkArea_zero] at hltA; linarith

/-- Exact bijection `dkModulus : [π², ∞) → [0, 1)`. -/
theorem dkModulus_bijOn : BijOn dkModulus (Ici (Real.pi ^ 2)) (Ico 0 1) := by
  refine ⟨fun A hA => ⟨dkModulus_nonneg_of_ge_pi_sq hA,
      (dkModulus_mem (lt_of_lt_of_le dkArea_neg_half_lt_pi_sq hA)).2⟩,
    fun A₁ hA₁ A₂ hA₂ heq => ?_, fun m hm => ?_⟩
  · have h1 := dkArea_dkModulus (lt_of_lt_of_le dkArea_neg_half_lt_pi_sq hA₁)
    have h2 := dkArea_dkModulus (lt_of_lt_of_le dkArea_neg_half_lt_pi_sq hA₂)
    rw [← h1, ← h2, heq]
  · refine ⟨dkArea m, ?_, dkModulus_dkArea ⟨by linarith [hm.1], hm.2⟩⟩
    rw [mem_Ici, ← dkArea_zero]
    rcases eq_or_lt_of_le hm.1 with rfl | hpos
    · exact le_rfl
    · exact (strictMonoOn_dkArea (mem_Iio.mpr zero_lt_one) hm.2 hpos).le

lemma continuousAt_dkModulus {A : ℝ} (hA : dkArea (-(1 / 2 : ℝ)) < A) :
    ContinuousAt dkModulus A := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  let m := dkModulus A; have hm := dkModulus_mem hA
  let η : ℝ := min (ε / 2) (min ((m - -(1 / 2 : ℝ)) / 2) ((1 - m) / 2))
  have hη : 0 < η := lt_min (by linarith) (lt_min (by linarith [hm.1]) (by linarith [hm.2]))
  have hηr : η ≤ min ((m - -(1 / 2 : ℝ)) / 2) ((1 - m) / 2) := min_le_right _ _
  have hml : -(1 / 2 : ℝ) < m - η := by linarith [hηr, min_le_left ((m - -(1 / 2 : ℝ)) / 2) ((1 - m) / 2)]
  have hmr : m + η < 1 := by linarith [hηr, min_le_right ((m - -(1 / 2 : ℝ)) / 2) ((1 - m) / 2)]
  have hml1 : m - η < 1 := by linarith [hm.2]
  have hAl : dkArea (m - η) < A := by rw [← dkArea_dkModulus hA]; exact strictMonoOn_dkArea (mem_Iio.mpr hml1) hm.2 (by linarith)
  have hAr : A < dkArea (m + η) := by rw [← dkArea_dkModulus hA]; exact strictMonoOn_dkArea hm.2 (mem_Iio.mpr hmr) (by linarith)
  refine ⟨min (A - dkArea (m - η)) (dkArea (m + η) - A), lt_min (by linarith) (by linarith), fun x hx => ?_⟩
  rw [Real.dist_eq] at hx ⊢
  have hxl : dkArea (m - η) < x := by linarith [(abs_lt.mp hx).1, min_le_left (A - dkArea (m - η)) (dkArea (m + η) - A)]
  have hxr : x < dkArea (m + η) := by linarith [(abs_lt.mp hx).2, min_le_right (A - dkArea (m - η)) (dkArea (m + η) - A)]
  have hx' : dkArea (-(1 / 2 : ℝ)) < x := lt_trans (strictMonoOn_dkArea (mem_Iio.mpr (by norm_num)) (mem_Iio.mpr hml1) hml) hxl
  have hmx_l : m - η < dkModulus x := lt_of_not_ge fun hle => by
    have := strictMonoOn_dkArea.monotoneOn (dkModulus_mem hx').2 (mem_Iio.mpr hml1) hle; rw [dkArea_dkModulus hx'] at this; linarith
  have hmx_r : dkModulus x < m + η := lt_of_not_ge fun hle => by
    have := strictMonoOn_dkArea.monotoneOn (mem_Iio.mpr hmr) (dkModulus_mem hx').2 hle; rw [dkArea_dkModulus hx'] at this; linarith
  have hηl : η ≤ ε / 2 := min_le_left _ _
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Exact derivative of the inverse modulus `dkModulus` for all `A > dkArea (-1/2)`. -/
theorem hasDerivAt_dkModulus {A : ℝ} (hA : dkArea (-(1 / 2 : ℝ)) < A) :
    HasDerivAt dkModulus (1 / (8 * ellipE (dkModulus A) * deriv ellipK (dkModulus A))) A := by
  have hm := dkModulus_mem hA
  have hinv := (hasDerivAt_dkArea hm.2).of_local_left_inverse (continuousAt_dkModulus hA)
    (dkArea_deriv_pos hm.2).ne' (by
      filter_upwards [Ioi_mem_nhds hA] with x hx; exact dkArea_dkModulus hx)
  exact hinv.congr_deriv (one_div _).symm

/-- `dkModulus` is `C^n` on `(dkArea (-1/2), ∞)` (hence `C³` on `(π², ∞)`) for every `n : ℕ`. -/
theorem contDiffOn_dkModulus (n : ℕ) :
    ContDiffOn ℝ n dkModulus (Ioi (dkArea (-(1 / 2 : ℝ)))) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun _ hA => (continuousAt_dkModulus hA).continuousWithinAt
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : ℕ) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun _ hA => (hasDerivAt_dkModulus hA).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hmaps : MapsTo dkModulus (Ioi (dkArea (-(1 / 2 : ℝ)))) (Iio 1) :=
      fun _ hA => (dkModulus_mem hA).2
    have hden : ContDiffOn ℝ n
        (fun A => 8 * ellipE (dkModulus A) * deriv ellipK (dkModulus A))
        (Ioi (dkArea (-(1 / 2 : ℝ)))) :=
      (contDiffOn_const.mul ((contDiffOn_ellipE n).comp ih hmaps)).mul
        ((contDiffOn_deriv_ellipK n).comp ih hmaps)
    exact (contDiffOn_const.div hden fun _ hA => (dkArea_deriv_pos (dkModulus_mem hA).2).ne').congr
      fun _ hA => (hasDerivAt_dkModulus hA).deriv

/-- Exact large-area modulus limit `dkModulus A → 1⁻` as `A → +∞`. -/
theorem tendsto_dkModulus_atTop : Tendsto dkModulus atTop (nhdsWithin 1 (Iio 1)) := by
  rw [tendsto_nhdsWithin_iff, Metric.tendsto_nhds]
  refine ⟨fun ε hε => ?_, eventually_gt_atTop (dkArea (-(1 / 2 : ℝ))) |>.mono fun _ hA => (dkModulus_mem hA).2⟩
  let c : ℝ := max 0 (1 - ε / 2)
  have hc : c ∈ Ioo (-(1 / 2 : ℝ)) 1 := ⟨by linarith [le_max_left (0 : ℝ) (1 - ε / 2)], max_lt zero_lt_one (by linarith)⟩
  filter_upwards [eventually_gt_atTop (dkArea c)] with A hA
  have hA' : dkArea (-(1 / 2 : ℝ)) < A := lt_trans (strictMonoOn_dkArea (mem_Iio.mpr (by norm_num)) hc.2 hc.1) hA
  have hlt1 : dkModulus A < 1 := (dkModulus_mem hA').2
  have hgtc : c < dkModulus A := lt_of_not_ge fun hle => by
    have := strictMonoOn_dkArea.monotoneOn (dkModulus_mem hA').2 hc.2 hle; rw [dkArea_dkModulus hA'] at this; linarith
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [le_max_right (0 : ℝ) (1 - ε / 2)], by linarith⟩

/-! ### Section 2: Strong-Coupling Free Energy and Large-`A` Box Limit -/

/-- Exact strong-coupling second moment `∫ h² ρ(h) dh` parameterized by modulus `m ∈ (-1/2, 1)`. -/
noncomputable def dkSecondMomentStrong (m : ℝ) : ℝ :=
  ((1 + m) / 3 * ellipE m - (1 - m) * (1 + 3 * m) / 12 * ellipK m) / (dkDenom m) ^ 3

/-- Parametric strong-coupling free-energy derivative `-M₂(m) / 2`. -/
noncomputable def dkFreeEnergyDerivParam (m : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * dkSecondMomentStrong m

/-- Strong-coupling free-energy derivative `F_strong'(A)` as a function of area `A`. -/
noncomputable def dkFreeEnergyDerivStrong (A : ℝ) : ℝ :=
  dkFreeEnergyDerivParam (dkModulus A)

/-- Strong-coupling Douglas–Kazakov free energy `F_strong(A)`. -/
noncomputable def dkFreeEnergyStrong (A : ℝ) : ℝ :=
  dkFreeEnergyWeak (Real.pi ^ 2) + ∫ u in (Real.pi ^ 2)..A, dkFreeEnergyDerivStrong u

/-- Full two-phase Douglas–Kazakov free energy `F(A)` on `(0, ∞)`. -/
noncomputable def dkFreeEnergy (A : ℝ) : ℝ :=
  if A ≤ Real.pi ^ 2 then dkFreeEnergyWeak A else dkFreeEnergyStrong A

/-- Parametric strong-coupling second derivative `F_strong''(A(m)) = (1 - m)² / (32 D(m)⁴)`. -/
private noncomputable def dkFreeEnergyDeriv2Param (m : ℝ) : ℝ :=
  (1 - m) ^ 2 / (32 * (dkDenom m) ^ 4)

lemma hasDerivAt_dkSecondMomentStrong {m : ℝ} (hm0 : -1 < m) (hm1 : m < 1) :
    HasDerivAt dkSecondMomentStrong
      (-((1 - m) ^ 2 * ellipE m * deriv ellipK m) / (2 * (dkDenom m) ^ 4)) m := by
  let N : ℝ → ℝ := fun x => (1 + x) / 3 * ellipE x - (1 - x) * (1 + 3 * x) / 12 * ellipK x
  have hK := (hasDerivAt_ellipK_moment hm1).congr_deriv (hasDerivAt_ellipK_moment hm1).deriv.symm
  have hE := (hasDerivAt_ellipE_moment hm1).congr_deriv (hasDerivAt_ellipE_moment hm1).deriv.symm
  have hN : HasDerivAt N ((1 - m) * (1 + 3 * m) / 4 * deriv ellipK m) m := by
    have h1 : HasDerivAt (fun x : ℝ => (1 + x) / 3) (1 / 3) m :=
      (((hasDerivAt_const m (1 : ℝ)).fun_add (hasDerivAt_id m)).div_const 3).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => (1 - x) * (1 + 3 * x) / 12) ((1 - 3 * m) / 6) m :=
      ((((hasDerivAt_const m (1 : ℝ)).fun_sub (hasDerivAt_id m)).fun_mul
        ((hasDerivAt_const m (1 : ℝ)).fun_add ((hasDerivAt_id m).const_mul 3))).div_const 12).congr_deriv
        (by dsimp only [id]; ring)
    refine ((h1.fun_mul hE).fun_sub (h2.fun_mul hK)).congr_deriv ?_
    by_cases hmz : m = 0
    · subst hmz; rw [ellipE_zero, ellipK_zero, ellipE_taylor_jet_zero.2.1, ellipK_taylor_jet_zero.2.1]; ring
    · have hrel : 24 * m * (1 / 3 * ellipE m + (1 + m) / 3 * deriv ellipE m -
          ((1 - 3 * m) / 6 * ellipK m + (1 - m) * (1 + 3 * m) / 12 * deriv ellipK m)) -
          24 * m * ((1 - m) * (1 + 3 * m) / 4 * deriv ellipK m) =
          4 * (1 + m) * (2 * m * deriv ellipE m - (ellipE m - ellipK m)) -
          4 * (1 + 3 * m) * (2 * m * (1 - m) * deriv ellipK m - (ellipE m - (1 - m) * ellipK m)) := by ring
      rw [two_mul_m_mul_deriv_ellipE hm1, two_mul_m_mul_one_sub_mul_deriv_ellipK hm1,
        sub_self, mul_zero, sub_self, mul_zero, sub_self] at hrel
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hmz) (by linarith)
  have hDpos := dkDenom_pos hm0 hm1
  have hD3 : HasDerivAt (fun x => dkDenom x ^ 3) (3 * dkDenom m ^ 2 * ((1 - m) * deriv ellipK m)) m :=
    ((hasDerivAt_dkDenom hm1).fun_pow 3).congr_deriv (by ring)
  refine (hN.fun_div hD3 (pow_ne_zero 3 hDpos.ne')).congr_deriv ?_
  dsimp only [N]; field_simp [hDpos.ne']; unfold dkDenom; ring

lemma hasDerivAt_dkFreeEnergyDerivStrong {A : ℝ} (hA : dkArea (-(1 / 2 : ℝ)) < A) :
    HasDerivAt dkFreeEnergyDerivStrong (dkFreeEnergyDeriv2Param (dkModulus A)) A := by
  have hm := dkModulus_mem hA
  have hparam : HasDerivAt dkFreeEnergyDerivParam
      (((1 - dkModulus A) ^ 2 * ellipE (dkModulus A) * deriv ellipK (dkModulus A)) /
        (4 * dkDenom (dkModulus A) ^ 4)) (dkModulus A) :=
    ((hasDerivAt_dkSecondMomentStrong (by linarith [hm.1]) hm.2).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
  exact (hparam.comp A (hasDerivAt_dkModulus hA)).congr_deriv
    (by unfold dkFreeEnergyDeriv2Param; field_simp [(ellipE_pos hm.2).ne', (deriv_ellipK_pos hm.2).ne',
      (dkDenom_pos (by linarith [hm.1]) hm.2).ne']; ring)

lemma hasDerivAt_dkFreeEnergyStrong {A : ℝ} (hA : dkArea (-(1 / 2 : ℝ)) < A) :
    HasDerivAt dkFreeEnergyStrong (dkFreeEnergyDerivStrong A) A := by
  have hcont : ContinuousOn dkFreeEnergyDerivStrong (Ioi (dkArea (-(1 / 2 : ℝ)))) :=
    fun _ hx => (hasDerivAt_dkFreeEnergyDerivStrong hx).continuousAt.continuousWithinAt
  have hmeas : StronglyMeasurableAtFilter dkFreeEnergyDerivStrong (𝓝 A) volume := by
    have h : StronglyMeasurableAtFilter dkFreeEnergyDerivStrong
        (nhdsWithin A (Ioi (dkArea (-(1 / 2 : ℝ))))) volume :=
      hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi A
    rwa [nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds hA)] at h
  exact (intervalIntegral.integral_hasDerivAt_right
    (hcont.mono ((convex_Ioi _).ordConnected.uIcc_subset dkArea_neg_half_lt_pi_sq hA)).intervalIntegrable
    hmeas (hcont.continuousAt (Ioi_mem_nhds hA))).const_add (dkFreeEnergyWeak (Real.pi ^ 2))

private lemma hasDerivAt_dkFreeEnergyDeriv2Strong {A : ℝ} (hA : dkArea (-(1 / 2 : ℝ)) < A) :
    HasDerivAt (fun x => dkFreeEnergyDeriv2Param (dkModulus x))
      (-((1 - dkModulus A) * (dkDenom (dkModulus A) +
          2 * (1 - dkModulus A) ^ 2 * deriv ellipK (dkModulus A))) /
        (128 * dkDenom (dkModulus A) ^ 5 * ellipE (dkModulus A) * deriv ellipK (dkModulus A))) A := by
  have hm := dkModulus_mem hA
  have hDpos := dkDenom_pos (by linarith [hm.1]) hm.2
  have hnum : HasDerivAt (fun x : ℝ => (1 - x) ^ 2) (-2 * (1 - dkModulus A)) (dkModulus A) :=
    (((hasDerivAt_const (dkModulus A) (1 : ℝ)).fun_sub (hasDerivAt_id (dkModulus A))).fun_pow 2).congr_deriv
      (by dsimp only [id]; ring)
  have hden : HasDerivAt (fun x : ℝ => 32 * dkDenom x ^ 4)
      (128 * dkDenom (dkModulus A) ^ 3 * ((1 - dkModulus A) * deriv ellipK (dkModulus A))) (dkModulus A) :=
    (((hasDerivAt_dkDenom hm.2).fun_pow 4).const_mul 32).congr_deriv (by ring)
  have hparam : HasDerivAt dkFreeEnergyDeriv2Param
      (-((1 - dkModulus A) * (dkDenom (dkModulus A) + 2 * (1 - dkModulus A) ^ 2 * deriv ellipK (dkModulus A))) /
        (16 * dkDenom (dkModulus A) ^ 5)) (dkModulus A) :=
    (hnum.fun_div hden (mul_ne_zero (by norm_num) (pow_ne_zero 4 hDpos.ne'))).congr_deriv (by field_simp [hDpos.ne']; ring)
  exact (hparam.comp A (hasDerivAt_dkModulus hA)).congr_deriv
    (by field_simp [hDpos.ne', (ellipE_pos hm.2).ne', (deriv_ellipK_pos hm.2).ne']; ring)

/-- Exact `m → 1⁻` limit of the strong-coupling second moment: `dkSecondMomentStrong m → 1 / 12`. -/
theorem tendsto_dkSecondMomentStrong_one :
    Tendsto dkSecondMomentStrong (nhdsWithin 1 (Iio 1)) (nhds (1 / 12 : ℝ)) := by
  have h1 : Tendsto (fun m : ℝ => (1 + m) / 3) (nhdsWithin 1 (Iio 1)) (nhds (2 / 3 : ℝ)) := by
    have ht : Tendsto (fun m : ℝ => (1 + m) / 3) (nhdsWithin 1 (Iio 1)) (nhds ((1 + (1 : ℝ)) / 3)) :=
      ((by fun_prop : Continuous fun m : ℝ => (1 + m) / 3).continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
    rwa [show (1 + (1 : ℝ)) / 3 = 2 / 3 by norm_num] at ht
  have h2 : Tendsto (fun m : ℝ => (1 + 3 * m) / 12) (nhdsWithin 1 (Iio 1)) (nhds (1 / 3 : ℝ)) := by
    have ht : Tendsto (fun m : ℝ => (1 + 3 * m) / 12) (nhdsWithin 1 (Iio 1)) (nhds ((1 + 3 * (1 : ℝ)) / 12)) :=
      ((by fun_prop : Continuous fun m : ℝ => (1 + 3 * m) / 12).continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
    rwa [show (1 + 3 * (1 : ℝ)) / 12 = 1 / 3 by norm_num] at ht
  have hnum : Tendsto (fun m : ℝ => (1 + m) / 3 * ellipE m - (1 + 3 * m) / 12 * ((1 - m) * ellipK m))
      (nhdsWithin 1 (Iio 1)) (nhds (2 / 3 : ℝ)) := by
    simpa using (h1.mul tendsto_ellipE_one).sub (h2.mul tendsto_one_sub_mul_ellipK_one)
  rw [show dkSecondMomentStrong = fun m =>
      ((1 + m) / 3 * ellipE m - (1 + 3 * m) / 12 * ((1 - m) * ellipK m)) / dkDenom m ^ 3 from
    funext fun m => by unfold dkSecondMomentStrong; ring]
  have hdiv : Tendsto (fun m => ((1 + m) / 3 * ellipE m - (1 + 3 * m) / 12 * ((1 - m) * ellipK m)) / dkDenom m ^ 3)
      (nhdsWithin 1 (Iio 1)) (nhds ((2 / 3 : ℝ) / 2 ^ 3)) := hnum.div (tendsto_dkDenom_one.pow 3) (by norm_num)
  rwa [show (2 / 3 : ℝ) / 2 ^ 3 = 1 / 12 by norm_num] at hdiv

/-- Exact large-`A` box limit `dkFreeEnergyDerivStrong A → -1 / 24`, matching the box-density slope. -/
theorem tendsto_dkFreeEnergyDerivStrong_atTop :
    Tendsto dkFreeEnergyDerivStrong atTop (nhds (-(1 / 24 : ℝ))) := by
  have hparam : Tendsto dkFreeEnergyDerivParam (nhdsWithin 1 (Iio 1)) (nhds (-(1 / 24 : ℝ))) := by
    have h := tendsto_dkSecondMomentStrong_one.const_mul (-(1 / 2 : ℝ))
    rwa [show -(1 / 2 : ℝ) * (1 / 12 : ℝ) = -(1 / 24 : ℝ) by norm_num] at h
  exact hparam.comp tendsto_dkModulus_atTop

/-! ### Section 3: Exact Third-Order Phase Transition at `A_c = π²` and Master Theorem -/

private lemma hasDerivAt_piecewise_le_of_eq {f g : ℝ → ℝ} {c d : ℝ}
    (heq : f c = g c) (hf : HasDerivAt f d c) (hg : HasDerivAt g d c) :
    HasDerivAt (fun x => if x ≤ c then f x else g x) d c := by
  have hleft : HasDerivWithinAt (fun x => if x ≤ c then f x else g x) d (Iic c) c :=
    hf.hasDerivWithinAt.congr (fun x hx => by simp [mem_Iic.mp hx]) (by simp)
  have hright : HasDerivWithinAt (fun x => if x ≤ c then f x else g x) d (Ici c) c :=
    hg.hasDerivWithinAt.congr (fun x hx => by
      rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hlt
      · simp [heq]
      · simp [not_le.mpr hlt]) (by simp [heq])
  rw [hasDerivAt_iff_tendsto_slope]; rw [hasDerivWithinAt_iff_tendsto_slope] at hleft hright
  have hunion : (Iic c \ {c}) ∪ (Ici c \ {c}) = {c}ᶜ := by
    ext x; simp only [mem_union, Set.mem_sdiff, mem_Iic, mem_Ici, mem_singleton_iff, mem_compl_iff]
    exact ⟨by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h,
      fun h => by rcases le_total x c with hle | hge; exact Or.inl ⟨hle, h⟩; exact Or.inr ⟨hge, h⟩⟩
  rw [← hunion, nhdsWithin_union]
  exact hleft.sup hright

private lemma hasDerivAt_piecewise_le_Ioi {f g f' g' : ℝ → ℝ} {c : ℝ}
    (heq : f c = g c) (heq' : f' c = g' c)
    (hf : ∀ x > 0, HasDerivAt f (f' x) x) (hg : ∀ x ≥ c, HasDerivAt g (g' x) x)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => if t ≤ c then f t else g t) (if x ≤ c then f' x else g' x) x := by
  rcases lt_trichotomy x c with hlt | rfl | hgt
  · rw [if_pos hlt.le]
    exact (hf x hx).congr_of_eventuallyEq (by filter_upwards [Iio_mem_nhds hlt] with t ht; simp [(mem_Iio.mp ht).le])
  · rw [if_pos le_rfl]
    exact hasDerivAt_piecewise_le_of_eq heq (hf x hx) (heq' ▸ hg x le_rfl)
  · rw [if_neg (not_le.mpr hgt)]
    exact (hg x hgt.le).congr_of_eventuallyEq (by filter_upwards [Ioi_mem_nhds hgt] with t ht; simp [not_le.mpr (mem_Ioi.mp ht)])

private lemma not_differentiableAt_piecewise_le {f g : ℝ → ℝ} {c df dg : ℝ}
    (heq : f c = g c) (hf : HasDerivAt f df c) (hg : HasDerivAt g dg c) (hne : df ≠ dg) :
    ¬ DifferentiableAt ℝ (fun x => if x ≤ c then f x else g x) c := by
  intro hdiff
  have hd := hdiff.hasDerivAt
  have hleft : HasDerivWithinAt (fun x => if x ≤ c then f x else g x) df (Iic c) c :=
    hf.hasDerivWithinAt.congr (fun x hx => by simp [mem_Iic.mp hx]) (by simp)
  have hright : HasDerivWithinAt (fun x => if x ≤ c then f x else g x) dg (Ici c) c :=
    hg.hasDerivWithinAt.congr (fun x hx => by
      rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hlt
      · simp [heq]
      · simp [not_le.mpr hlt]) (by simp [heq])
  exact hne (((uniqueDiffWithinAt_Iic c).eq_deriv _ hd.hasDerivWithinAt hleft).symm.trans
    ((uniqueDiffWithinAt_Ici c).eq_deriv _ hd.hasDerivWithinAt hright))

private lemma continuousOn_piecewise_le_Ioi {f g : ℝ → ℝ} {c : ℝ}
    (heq : f c = g c) (hf : ∀ x > 0, ContinuousAt f x) (hg : ∀ x ≥ c, ContinuousAt g x) :
    ContinuousOn (fun x => if x ≤ c then f x else g x) (Ioi 0) := by
  intro x hx
  rcases lt_trichotomy x c with hlt | rfl | hgt
  · exact (hf x hx).continuousWithinAt.congr_of_eventuallyEq
      (by filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with t ht; simp [(mem_Iio.mp ht).le]) (by simp [hlt.le])
  · have hcl : ContinuousWithinAt (fun t => if t ≤ x then f t else g t) (Iic x) x :=
      (hf x hx).continuousWithinAt.congr (fun t ht => by simp [mem_Iic.mp ht]) (by simp)
    have hcr : ContinuousWithinAt (fun t => if t ≤ x then f t else g t) (Ici x) x :=
      (hg x le_rfl).continuousWithinAt.congr (fun t ht => by
        rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hlt
        · simp only [le_rfl, ↓reduceIte, heq]
        · simp only [not_le.mpr hlt, ↓reduceIte]) (by simp only [le_rfl, ↓reduceIte, heq])
    have hca : ContinuousAt (fun t => if t ≤ x then f t else g t) x := by
      rw [← continuousWithinAt_univ, show (univ : Set ℝ) = Iic x ∪ Ici x from (by ext t; simp),
        ContinuousWithinAt, nhdsWithin_union]
      exact Tendsto.sup hcl hcr
    exact hca.continuousWithinAt
  · exact (hg x hgt.le).continuousWithinAt.congr_of_eventuallyEq
      (by filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with t ht; simp [not_le.mpr (mem_Ioi.mp ht)])
      (by simp [not_le.mpr hgt])

private lemma hasDerivAt_dkFreeEnergyWeak {A : ℝ} (hA : 0 < A) :
    HasDerivAt dkFreeEnergyWeak (-(1 / (2 * A))) A :=
  ((hasDerivAt_const A (-(3 / 4 : ℝ))).fun_sub
    ((Real.hasDerivAt_log hA.ne').const_mul (1 / 2 : ℝ))).congr_deriv (by field_simp [hA.ne']; ring)

private lemma hasDerivAt_dkFreeEnergyWeak' {A : ℝ} (hA : 0 < A) :
    HasDerivAt (fun x : ℝ => -(1 / (2 * x))) (1 / (2 * A ^ 2)) A :=
  (((hasDerivAt_const A (1 : ℝ)).fun_div ((hasDerivAt_id A).const_mul 2)
    (mul_ne_zero two_ne_zero hA.ne')).neg).congr_deriv (by dsimp only [id]; field_simp [hA.ne']; ring)

private lemma hasDerivAt_dkFreeEnergyWeak'' {A : ℝ} (hA : 0 < A) :
    HasDerivAt (fun x : ℝ => 1 / (2 * x ^ 2)) (-(1 / A ^ 3)) A :=
  ((hasDerivAt_const A (1 : ℝ)).fun_div ((hasDerivAt_pow 2 A).const_mul 2)
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 hA.ne'))).congr_deriv (by field_simp [hA.ne']; ring)

/-- Exact Douglas–Kazakov (1993) third-order phase transition at critical area `A_c = π²`:
    `dkFreeEnergy` is globally `C²` on `(0, ∞)` with matching value, first derivative, and
    second derivative at `π²`, and an exact third-derivative jump
    `F_strong'''(π²) - F_weak'''(π²) = -3 / π⁶ - (-1 / π⁶) = -2 / π⁶ ≠ 0`. -/
theorem douglas_kazakov_third_order_phase_transition :
    ContDiffOn ℝ 2 dkFreeEnergy (Ioi 0) ∧
    dkFreeEnergy (Real.pi ^ 2) = -(3 / 4 : ℝ) - Real.log Real.pi ∧
    dkFreeEnergyStrong (Real.pi ^ 2) = dkFreeEnergyWeak (Real.pi ^ 2) ∧
    deriv dkFreeEnergy (Real.pi ^ 2) = -(1 / (2 * Real.pi ^ 2)) ∧
    dkFreeEnergyDerivStrong (Real.pi ^ 2) = deriv dkFreeEnergyWeak (Real.pi ^ 2) ∧
    deriv (deriv dkFreeEnergy) (Real.pi ^ 2) = 1 / (2 * Real.pi ^ 4) ∧
    derivWithin dkFreeEnergyDerivStrong (Ici (Real.pi ^ 2)) (Real.pi ^ 2) =
      deriv (deriv dkFreeEnergyWeak) (Real.pi ^ 2) ∧
    deriv^[3] dkFreeEnergyWeak (Real.pi ^ 2) = -(1 / Real.pi ^ 6) ∧
    deriv^[3] dkFreeEnergyStrong (Real.pi ^ 2) = -(3 / Real.pi ^ 6) ∧
    deriv^[3] dkFreeEnergyStrong (Real.pi ^ 2) - deriv^[3] dkFreeEnergyWeak (Real.pi ^ 2) =
      -(2 / Real.pi ^ 6) ∧
    ¬ DifferentiableAt ℝ (deriv (deriv dkFreeEnergy)) (Real.pi ^ 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos hpi
  have hApi : dkArea (-(1 / 2 : ℝ)) < Real.pi ^ 2 := dkArea_neg_half_lt_pi_sq
  have hval_weak : dkFreeEnergyWeak (Real.pi ^ 2) = -(3 / 4 : ℝ) - Real.log Real.pi := by
    unfold dkFreeEnergyWeak; rw [Real.log_pow]; norm_num; ring
  have hval_match : dkFreeEnergyWeak (Real.pi ^ 2) = dkFreeEnergyStrong (Real.pi ^ 2) := by
    simp [dkFreeEnergyStrong]
  have hd1_s_pi : dkFreeEnergyDerivStrong (Real.pi ^ 2) = -(1 / (2 * Real.pi ^ 2)) := by
    unfold dkFreeEnergyDerivStrong dkFreeEnergyDerivParam dkSecondMomentStrong
    rw [dkModulus_pi_sq, ellipE_zero, ellipK_zero, dkDenom_zero]
    field_simp [hpi.ne']; ring
  have hd2_s_pi : dkFreeEnergyDeriv2Param (dkModulus (Real.pi ^ 2)) = 1 / (2 * Real.pi ^ 4) := by
    unfold dkFreeEnergyDeriv2Param
    rw [dkModulus_pi_sq, dkDenom_zero]
    field_simp [hpi.ne']; ring
  let F1 : ℝ → ℝ := fun A => if A ≤ Real.pi ^ 2 then -(1 / (2 * A)) else dkFreeEnergyDerivStrong A
  let F2 : ℝ → ℝ := fun A =>
    if A ≤ Real.pi ^ 2 then 1 / (2 * A ^ 2) else dkFreeEnergyDeriv2Param (dkModulus A)
  have hF_d1 : ∀ A > 0, HasDerivAt dkFreeEnergy (F1 A) A := fun A hA =>
    hasDerivAt_piecewise_le_Ioi hval_match hd1_s_pi.symm (fun _ hx => hasDerivAt_dkFreeEnergyWeak hx)
      (fun _ hx => hasDerivAt_dkFreeEnergyStrong (lt_of_lt_of_le hApi hx)) hA
  have hF_d2 : ∀ A > 0, HasDerivAt F1 (F2 A) A := fun A hA =>
    hasDerivAt_piecewise_le_Ioi hd1_s_pi.symm (by rw [hd2_s_pi]; ring)
      (fun _ hx => hasDerivAt_dkFreeEnergyWeak' hx)
      (fun _ hx => hasDerivAt_dkFreeEnergyDerivStrong (lt_of_lt_of_le hApi hx)) hA
  have hF_deriv_eq : ∀ A > 0, deriv dkFreeEnergy A = F1 A := fun A hA => (hF_d1 A hA).deriv
  have hF_deriv2_eq : ∀ A > 0, deriv (deriv dkFreeEnergy) A = F2 A := fun A hA => by
    have hev : deriv dkFreeEnergy =ᶠ[𝓝 A] F1 := by
      filter_upwards [Ioi_mem_nhds hA] with x hx; exact hF_deriv_eq x hx
    rw [hev.deriv_eq, (hF_d2 A hA).deriv]
  have hF2_cont : ContinuousOn F2 (Ioi 0) :=
    continuousOn_piecewise_le_Ioi (by rw [hd2_s_pi]; ring)
      (fun _ hx => (hasDerivAt_dkFreeEnergyWeak'' hx).continuousAt)
      (fun _ hx => (hasDerivAt_dkFreeEnergyDeriv2Strong (lt_of_lt_of_le hApi hx)).continuousAt)
  have hF_c2 : ContDiffOn ℝ 2 dkFreeEnergy (Ioi 0) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx => (hF_d1 x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine ContDiffOn.congr ?_ fun x hx => hF_deriv_eq x hx
    rw [show ((1 : ℕ) : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨fun x hx => (hF_d2 x hx).differentiableAt.differentiableWithinAt, by simp,
      by rw [contDiffOn_zero]; exact hF2_cont.congr fun x hx => (hF_d2 x hx).deriv⟩
  have hd3_w_pi : HasDerivAt (fun x : ℝ => 1 / (2 * x ^ 2)) (-(1 / Real.pi ^ 6)) (Real.pi ^ 2) :=
    (hasDerivAt_dkFreeEnergyWeak'' hpi2).congr_deriv (by ring)
  have hd3_s_pi : HasDerivAt (fun x => dkFreeEnergyDeriv2Param (dkModulus x))
      (-(3 / Real.pi ^ 6)) (Real.pi ^ 2) :=
    (hasDerivAt_dkFreeEnergyDeriv2Strong hApi).congr_deriv
      (by rw [dkModulus_pi_sq, dkDenom_zero, ellipE_zero, ellipK_taylor_jet_zero.2.1]; field_simp [hpi.ne']; ring)
  have hFw3 : deriv^[3] dkFreeEnergyWeak (Real.pi ^ 2) = -(1 / Real.pi ^ 6) := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    have h2 : deriv (deriv dkFreeEnergyWeak) =ᶠ[𝓝 (Real.pi ^ 2)] fun x => 1 / (2 * x ^ 2) := by
      filter_upwards [Ioi_mem_nhds hpi2] with x hx
      have h1 : deriv dkFreeEnergyWeak =ᶠ[𝓝 x] fun y => -(1 / (2 * y)) := by
        filter_upwards [Ioi_mem_nhds hx] with y hy; exact (hasDerivAt_dkFreeEnergyWeak hy).deriv
      rw [h1.deriv_eq, (hasDerivAt_dkFreeEnergyWeak' hx).deriv]
    rw [h2.deriv_eq, hd3_w_pi.deriv]
  have hFs3 : deriv^[3] dkFreeEnergyStrong (Real.pi ^ 2) = -(3 / Real.pi ^ 6) := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    have h2 : deriv (deriv dkFreeEnergyStrong) =ᶠ[𝓝 (Real.pi ^ 2)] fun x => dkFreeEnergyDeriv2Param (dkModulus x) := by
      filter_upwards [Ioi_mem_nhds hApi] with x hx
      have h1 : deriv dkFreeEnergyStrong =ᶠ[𝓝 x] dkFreeEnergyDerivStrong := by
        filter_upwards [Ioi_mem_nhds hx] with y hy; exact (hasDerivAt_dkFreeEnergyStrong hy).deriv
      rw [h1.deriv_eq, (hasDerivAt_dkFreeEnergyDerivStrong hx).deriv]
    rw [h2.deriv_eq, hd3_s_pi.deriv]
  have hF_not_d3 : ¬ DifferentiableAt ℝ (deriv (deriv dkFreeEnergy)) (Real.pi ^ 2) := by
    have hev : deriv (deriv dkFreeEnergy) =ᶠ[𝓝 (Real.pi ^ 2)] F2 := by
      filter_upwards [Ioi_mem_nhds hpi2] with x hx; exact hF_deriv2_eq x hx
    rw [hev.differentiableAt_iff]
    refine not_differentiableAt_piecewise_le (by rw [hd2_s_pi]; ring) hd3_w_pi hd3_s_pi fun heq => ?_
    have hdiff : (2 : ℝ) / Real.pi ^ 6 = -(1 / Real.pi ^ 6) - -(3 / Real.pi ^ 6) := by ring
    exact (div_ne_zero two_ne_zero (pow_ne_zero 6 hpi.ne')) (by rw [hdiff, heq, sub_self])
  refine ⟨hF_c2, by simp [dkFreeEnergy, hval_weak], hval_match.symm,
    by rw [hF_deriv_eq (Real.pi ^ 2) hpi2]; simp [F1],
    by rw [hd1_s_pi, (hasDerivAt_dkFreeEnergyWeak hpi2).deriv],
    by rw [hF_deriv2_eq (Real.pi ^ 2) hpi2]; simp [F2]; ring, ?_, hFw3, hFs3, by rw [hFs3, hFw3]; ring, hF_not_d3⟩
  have h1 : deriv dkFreeEnergyWeak =ᶠ[𝓝 (Real.pi ^ 2)] fun x => -(1 / (2 * x)) := by
    filter_upwards [Ioi_mem_nhds hpi2] with x hx; exact (hasDerivAt_dkFreeEnergyWeak hx).deriv
  rw [((hasDerivAt_dkFreeEnergyDerivStrong hApi).congr_deriv hd2_s_pi).hasDerivWithinAt.derivWithin
    (uniqueDiffWithinAt_Ici _), h1.deriv_eq, (hasDerivAt_dkFreeEnergyWeak' hpi2).deriv]; ring

/-- Master theorem for the Douglas–Kazakov strong-coupling elliptic branch and exact
    third-order phase transition of continuum large-`N` 2D Yang–Mills on `S²`. -/
theorem douglas_kazakov_elliptic_master :
    -- (1) Complete elliptic integrals: Taylor jets at m = 0 and m → 1⁻ limits
    (ellipK 0 = Real.pi / 2 ∧ deriv ellipK 0 = Real.pi / 8 ∧
      deriv^[2] ellipK 0 = 9 * Real.pi / 64 ∧ deriv^[3] ellipK 0 = 75 * Real.pi / 256) ∧
    (ellipE 0 = Real.pi / 2 ∧ deriv ellipE 0 = -(Real.pi / 8) ∧
      deriv^[2] ellipE 0 = -(3 * Real.pi / 64) ∧ deriv^[3] ellipE 0 = -(15 * Real.pi / 256)) ∧
    (Tendsto ellipE (nhdsWithin 1 (Iio 1)) (nhds 1) ∧
      Tendsto (fun m => (1 - m) * ellipK m) (nhdsWithin 1 (Iio 1)) (nhds 0) ∧
      Tendsto ellipK (nhdsWithin 1 (Iio 1)) atTop) ∧
    -- (2) Exact strong-coupling area bijection [0, 1) → [π², ∞) and smooth inverse dkModulus
    (dkArea 0 = Real.pi ^ 2 ∧ StrictMonoOn dkArea (Iio 1) ∧
      Tendsto dkArea (nhdsWithin 1 (Iio 1)) atTop ∧
      BijOn dkModulus (Ici (Real.pi ^ 2)) (Ico 0 1) ∧
      ContDiffOn ℝ 3 dkModulus (Ioi (Real.pi ^ 2))) ∧
    -- (3) Exact third-order phase transition at A_c = π² with jump -2 / π⁶ ≠ 0
    (ContDiffOn ℝ 2 dkFreeEnergy (Ioi 0) ∧
      dkFreeEnergy (Real.pi ^ 2) = -(3 / 4 : ℝ) - Real.log Real.pi ∧
      deriv dkFreeEnergy (Real.pi ^ 2) = -(1 / (2 * Real.pi ^ 2)) ∧
      deriv (deriv dkFreeEnergy) (Real.pi ^ 2) = 1 / (2 * Real.pi ^ 4) ∧
      deriv^[3] dkFreeEnergyWeak (Real.pi ^ 2) = -(1 / Real.pi ^ 6) ∧
      deriv^[3] dkFreeEnergyStrong (Real.pi ^ 2) = -(3 / Real.pi ^ 6) ∧
      deriv^[3] dkFreeEnergyStrong (Real.pi ^ 2) - deriv^[3] dkFreeEnergyWeak (Real.pi ^ 2) =
        -(2 / Real.pi ^ 6) ∧
      ¬ DifferentiableAt ℝ (deriv (deriv dkFreeEnergy)) (Real.pi ^ 2)) ∧
    -- (4) Exact large-area box limit F'(A) → -1 / 24
    Tendsto dkFreeEnergyDerivStrong atTop (nhds (-(1 / 24 : ℝ))) := by
  have htr := douglas_kazakov_third_order_phase_transition
  exact ⟨ellipK_taylor_jet_zero, ellipE_taylor_jet_zero,
    ⟨tendsto_ellipE_one, tendsto_one_sub_mul_ellipK_one, tendsto_ellipK_one_atTop⟩,
    ⟨dkArea_zero, strictMonoOn_dkArea, tendsto_dkArea_one_atTop, dkModulus_bijOn,
      (contDiffOn_dkModulus 3).mono fun _ hx => lt_trans dkArea_neg_half_lt_pi_sq hx⟩,
    ⟨htr.1, htr.2.1, htr.2.2.2.1, htr.2.2.2.2.2.1, htr.2.2.2.2.2.2.2.1,
      htr.2.2.2.2.2.2.2.2.1, htr.2.2.2.2.2.2.2.2.2.1, htr.2.2.2.2.2.2.2.2.2.2⟩,
    tendsto_dkFreeEnergyDerivStrong_atTop⟩

end EverythingIsALie.Bridge.YangMills2D
