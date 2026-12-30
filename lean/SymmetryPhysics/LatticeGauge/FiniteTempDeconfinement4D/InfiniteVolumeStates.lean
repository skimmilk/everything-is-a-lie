/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.BoxVolumeMonotonicity

/-!
# Unconditional Infinite-Volume Polyakov States (`∀ β ≥ 0`) for 4D Finite-Temp `ℤ_N` LGT

Using the Ginibre volume monotonicity theorems (`BoxVolumeMonotonicity.lean`), constructs for
EVERY `N_τ ≥ 1`, `N ≥ 2`, and EVERY coupling `β ≥ 0`:
1. The `N` center-sector infinite-volume cold-BC Polyakov expectations `coldPolyakovInf Nτ N β k x`
   (`k : ZMod N`), proving `tendsto_coldExpect_polyakovLoop` (convergence along `B_L`), exact
   `ℤ³`-translation invariance, exact center covariance `ω^k m_∞(β)`, and `β`-monotonicity
   (`coldMagInf_mono_beta`).
2. The infinite-volume free-BC two-point Polyakov correlator `freePolyakovTwoPtInf Nτ N β x y`,
   proving `tendsto_freeExpect_polyakovTwoPt`, exact `ℤ³`-translation invariance
   (`freePolyakovTwoPtInf_trans_inv`), and `β`-monotonicity (`freePolyakovTwoPtInfRe_mono_beta`).
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D

open scoped BigOperators Real
open Filter

noncomputable section

/-- Universal bounds `[-1, 1]` on `Re ⟨P(x)⟩_{B_L, ω_0}`. -/
lemma coldExpect_polyakovLoop_zero_re_bounds {Nτ L N : ℕ} [NeZero Nτ] [NeZero N]
    (β : ℝ) (x : SpatialSite) :
    -1 ≤ (coldExpect Nτ L N β 0 (fun A => polyakovLoop A x)).re ∧
    (coldExpect Nτ L N β 0 (fun A => polyakovLoop A x)).re ≤ 1 := by
  rw [show coldExpect Nτ L N β 0 (fun A => polyakovLoop A x) =
      coldAnisoExpect Nτ L N β β (fun A => polyakovLoop A x) from rfl,
    coldAnisoExpect_re_polyakovLoop]
  have hZpos : 0 < coldAnisoZ Nτ L N β β := coldZ_pos Nτ L N β 0
  rw [le_div_iff₀ hZpos, div_le_iff₀ hZpos]
  constructor
  · calc (-1) * coldAnisoZ Nτ L N β β =
          ∑ A : ColdConfig Nτ L N, (-1) * anisoWeight (boxPlaqs Nτ L) β β (extendCold 0 A) := by
          unfold coldAnisoZ; rw [Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_right
          (abs_le.mp (Real.abs_cos_le_one _)).1 (anisoWeight_pos _ _ _ _).le
  · calc _ ≤ ∑ A : ColdConfig Nτ L N, 1 * anisoWeight (boxPlaqs Nτ L) β β (extendCold 0 A) :=
          Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_right
            (abs_le.mp (Real.abs_cos_le_one _)).2 (anisoWeight_pos _ _ _ _).le
      _ = 1 * coldAnisoZ Nτ L N β β := by unfold coldAnisoZ; simp

/-- Universal bounds `[-1, 1]` on `Re ⟨P(x) P(y)†⟩_{B_L, free}`. -/
lemma freeExpect_polyakovTwoPt_re_bounds {Nτ L N : ℕ} [NeZero Nτ] [NeZero N]
    (β : ℝ) (x y : SpatialSite) :
    -1 ≤ (freeExpect Nτ L N β (fun A => polyakovLoop A x * starRingEnd ℂ (polyakovLoop A y))).re ∧
    (freeExpect Nτ L N β (fun A => polyakovLoop A x * starRingEnd ℂ (polyakovLoop A y))).re ≤ 1 := by
  rw [show freeExpect Nτ L N β (fun A => polyakovLoop A x * starRingEnd ℂ (polyakovLoop A y)) =
      freeAnisoExpect Nτ L N β β (fun A => polyakovLoop A x * starRingEnd ℂ (polyakovLoop A y)) from rfl,
    freeAnisoExpect_re_polyakovTwoPt]
  have hZpos : 0 < freeAnisoZ Nτ L N β β := freeZ_pos Nτ L N β
  rw [le_div_iff₀ hZpos, div_le_iff₀ hZpos]
  constructor
  · calc (-1) * freeAnisoZ Nτ L N β β =
          ∑ A : FreeConfig Nτ L N, (-1) * anisoWeight (boxPlaqs Nτ L) β β (extendFree A) := by
          unfold freeAnisoZ; rw [Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_right
          (abs_le.mp (Real.abs_cos_le_one _)).1 (anisoWeight_pos _ _ _ _).le
  · calc _ ≤ ∑ A : FreeConfig Nτ L N, 1 * anisoWeight (boxPlaqs Nτ L) β β (extendFree A) :=
          Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_right
            (abs_le.mp (Real.abs_cos_le_one _)).2 (anisoWeight_pos _ _ _ _).le
      _ = 1 * freeAnisoZ Nτ L N β β := by unfold freeAnisoZ; simp

/-- Unconditional infinite-volume cold-BC Polyakov magnetization `m_∞(β) = inf_L Re ⟨P(0)⟩_{B_L, ω_0}`. -/
def coldMagInf (Nτ N : ℕ) [NeZero Nτ] [NeZero N] (β : ℝ) : ℝ :=
  ⨅ L : ℕ, (coldExpect Nτ L N β 0 (fun A => polyakovLoop A 0)).re

/-- Unconditional infinite-volume cold-BC Polyakov expectation in center sector `k ∈ ZMod N`. -/
def coldPolyakovInf (Nτ N : ℕ) [NeZero Nτ] [NeZero N] (β : ℝ) (k : ZMod N) (_x : SpatialSite) : ℂ :=
  znChar N k * (coldMagInf Nτ N β : ℂ)

lemma coldMagInf_bounds {Nτ N : ℕ} [NeZero Nτ] [NeZero N] (β : ℝ) :
    -1 ≤ coldMagInf Nτ N β ∧ coldMagInf Nτ N β ≤ 1 := by
  have hBdd : BddBelow (Set.range fun L : ℕ =>
      (coldExpect Nτ L N β 0 (fun A => polyakovLoop A 0)).re) :=
    ⟨-1, fun _ ⟨L, hL⟩ => hL ▸ (coldExpect_polyakovLoop_zero_re_bounds β 0).1⟩
  exact ⟨le_ciInf fun L => (coldExpect_polyakovLoop_zero_re_bounds β 0).1,
    (ciInf_le hBdd 0).trans (coldExpect_polyakovLoop_zero_re_bounds β 0).2⟩

/-- **Unconditional Existence, Translation Invariance & Center Covariance of the `N` Infinite-Volume
Cold-BC Polyakov Expectations (`∀ β ≥ 0`, `N_τ ≥ 1`, `N ≥ 2`):**
for EVERY sector `k ∈ ZMod N` and EVERY spatial site `x ∈ ℤ³`,
`⟨P(x)⟩_{B_L, ω_k} → ω^k · m_∞(β)` as `L → ∞`. -/
theorem tendsto_coldExpect_polyakovLoop {Nτ N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ : 0 ≤ β) (k : ZMod N) (x : SpatialSite) :
    Tendsto (fun L : ℕ => coldExpect Nτ L N β k (fun A => polyakovLoop A x))
      atTop (nhds (coldPolyakovInf Nτ N β k x)) := by
  have hAnti0 : Antitone (fun L : ℕ => (coldExpect Nτ L N β 0 (fun A => polyakovLoop A 0)).re) :=
    fun _ _ h => coldExpect_polyakovLoop_zero_re_anti_L hN hβ h 0
  have hBdd0 : BddBelow (Set.range fun L : ℕ =>
      (coldExpect Nτ L N β 0 (fun A => polyakovLoop A 0)).re) :=
    ⟨-1, fun _ ⟨L, hL⟩ => hL ▸ (coldExpect_polyakovLoop_zero_re_bounds β 0).1⟩
  have hLim0 : Tendsto (fun L : ℕ => (coldExpect Nτ L N β 0 (fun A => polyakovLoop A 0)).re)
      atTop (nhds (coldMagInf Nτ N β)) :=
    tendsto_atTop_ciInf hAnti0 hBdd0
  set r : ℕ := linfDist3 x 0
  have hLimX_re : Tendsto (fun L : ℕ => (coldExpect Nτ L N β 0 (fun A => polyakovLoop A x)).re)
      atTop (nhds (coldMagInf Nτ N β)) := by
    have hHi := hLim0.comp (tendsto_sub_atTop_nat r)
    have hLo := hLim0.comp (tendsto_add_atTop_nat r)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo hHi ?_ ?_
    · refine eventually_atTop.mpr ⟨r, fun L _ => ?_⟩
      have h1 := coldExpect_polyakovLoop_zero_re_anti_shift (Nτ := Nτ) (N := N) hN hβ
        (L₁ := L) (L₂ := L + r) (a := -x) (by rw [linfDist3_neg_zero]) x
      simpa using h1
    · refine eventually_atTop.mpr ⟨r, fun L hLr => ?_⟩
      have h1 := coldExpect_polyakovLoop_zero_re_anti_shift (Nτ := Nτ) (N := N) hN hβ
        (L₁ := L - r) (L₂ := L) (a := x) (by omega) 0
      simpa using h1
  have hLimX_C : Tendsto (fun L : ℕ => coldExpect Nτ L N β 0 (fun A => polyakovLoop A x))
      atTop (nhds (coldMagInf Nτ N β : ℂ)) := by
    have hEq : (fun L : ℕ => coldExpect Nτ L N β 0 (fun A => polyakovLoop A x)) =
        fun L => ((coldExpect Nτ L N β 0 (fun A => polyakovLoop A x)).re : ℂ) :=
      funext fun L => Complex.ext rfl (by simp [coldExpect_polyakovLoop_zero_im_eq_zero])
    rw [hEq]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hLimX_re
  have hSec : (fun L : ℕ => coldExpect Nτ L N β k (fun A => polyakovLoop A x)) =
      fun L => znChar N k * coldExpect Nτ L N β 0 (fun A => polyakovLoop A x) :=
    funext fun L => coldExpect_polyakovLoop_sector β k x
  rw [hSec]; exact hLimX_C.const_mul (znChar N k)

/-- Unconditional infinite-volume free-BC two-point Polyakov correlator real value (`∀ β ≥ 0`). -/
def freePolyakovTwoPtInfRe (Nτ N : ℕ) [NeZero Nτ] [NeZero N] (β : ℝ) (x y : SpatialSite) : ℝ :=
  ⨆ L : ℕ, (freeExpect Nτ (L + max (linfDist3 x 0) (linfDist3 y 0)) N β
      (fun A => polyakovLoop A x * starRingEnd ℂ (polyakovLoop A y))).re

/-- Unconditional infinite-volume free-BC two-point Polyakov correlator (`∀ β ≥ 0`). -/
def freePolyakovTwoPtInf (Nτ N : ℕ) [NeZero Nτ] [NeZero N] (β : ℝ) (x y : SpatialSite) : ℂ :=
  (freePolyakovTwoPtInfRe Nτ N β x y : ℂ)

/-- Real-part convergence of the free-BC two-point Polyakov correlator (`∀ β ≥ 0`). -/
theorem tendsto_freeExpect_polyakovTwoPt_re {Nτ N : ℕ} [NeZero Nτ] [NeZero N]
    {β : ℝ} (hβ : 0 ≤ β) (x y : SpatialSite) :
    Tendsto (fun L : ℕ => (freeExpect Nτ L N β
        (fun A => polyakovLoop A x * starRingEnd ℂ (polyakovLoop A y))).re)
      atTop (nhds (freePolyakovTwoPtInfRe Nτ N β x y)) := by
  set M := max (linfDist3 x 0) (linfDist3 y 0)
  have hIn : ∀ L : ℕ, x ∈ spatialBox (L + M) ∧ y ∈ spatialBox (L + M) := fun L =>
    ⟨mem_spatialBox_of_linfDist3_le (le_trans (le_max_left _ _) (Nat.le_add_left M L)),
     mem_spatialBox_of_linfDist3_le (le_trans (le_max_right _ _) (Nat.le_add_left M L))⟩
  have hMono : Monotone (fun L : ℕ =>
      (freeExpect Nτ (L + M) N β (fun A => polyakovLoop A x * starRingEnd ℂ (polyakovLoop A y))).re) :=
    fun L₁ L₂ h => freeExpect_polyakovTwoPt_re_mono_L hβ (Nat.add_le_add_right h M) (hIn L₁).1 (hIn L₁).2
  have hBdd : BddAbove (Set.range fun L : ℕ =>
      (freeExpect Nτ (L + M) N β (fun A => polyakovLoop A x * starRingEnd ℂ (polyakovLoop A y))).re) :=
    ⟨1, fun _ ⟨L, hL⟩ => hL ▸ (freeExpect_polyakovTwoPt_re_bounds β x y).2⟩
  exact (tendsto_add_atTop_iff_nat M).mp (tendsto_atTop_ciSup hMono hBdd)

/-- **Unconditional Existence of the Infinite-Volume Free-BC Two-Point Polyakov Correlator (`∀ β ≥ 0`):**
`⟨P(x) P(y)†⟩_{B_L, free} → freePolyakovTwoPtInf Nτ N β x y` as `L → ∞`. -/
theorem tendsto_freeExpect_polyakovTwoPt {Nτ N : ℕ} [NeZero Nτ] [NeZero N]
    {β : ℝ} (hβ : 0 ≤ β) (x y : SpatialSite) :
    Tendsto (fun L : ℕ => freeExpect Nτ L N β
        (fun A => polyakovLoop A x * starRingEnd ℂ (polyakovLoop A y)))
      atTop (nhds (freePolyakovTwoPtInf Nτ N β x y)) := by
  have hEq : (fun L : ℕ => freeExpect Nτ L N β
        (fun A => polyakovLoop A x * starRingEnd ℂ (polyakovLoop A y))) =
      fun L => ((freeExpect Nτ L N β
        (fun A => polyakovLoop A x * starRingEnd ℂ (polyakovLoop A y))).re : ℂ) :=
    funext fun L => Complex.ext rfl (by simp [freeExpect_polyakovTwoPt_im_eq_zero])
  rw [hEq, freePolyakovTwoPtInf]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_freeExpect_polyakovTwoPt_re hβ x y)

private lemma freePolyakovTwoPtInfRe_shift_le {Nτ N : ℕ} [NeZero Nτ] [NeZero N]
    {β : ℝ} (hβ : 0 ≤ β) (u v b : SpatialSite) :
    freePolyakovTwoPtInfRe Nτ N β u v ≤ freePolyakovTwoPtInfRe Nτ N β (u + b) (v + b) := by
  have hL1 := tendsto_freeExpect_polyakovTwoPt_re (Nτ := Nτ) (N := N) hβ u v
  have hL2 := (tendsto_freeExpect_polyakovTwoPt_re (Nτ := Nτ) (N := N) hβ (u + b) (v + b)).comp
    (tendsto_add_atTop_nat (linfDist3 b 0))
  refine le_of_tendsto_of_tendsto hL1 hL2
    (eventually_atTop.mpr ⟨max (linfDist3 u 0) (linfDist3 v 0), fun L hLM => ?_⟩)
  exact freeExpect_polyakovTwoPt_re_mono_shift (Nτ := Nτ) (N := N) hβ
    (L₁ := L) (L₂ := L + linfDist3 b 0) (a := b) (le_refl _)
    (mem_spatialBox_of_linfDist3_le (le_trans (le_max_left _ _) hLM))
    (mem_spatialBox_of_linfDist3_le (le_trans (le_max_right _ _) hLM))

/-- Exact `ℤ³`-translation invariance of `freePolyakovTwoPtInf`. -/
theorem freePolyakovTwoPtInf_trans_inv {Nτ N : ℕ} [NeZero Nτ] [NeZero N]
    {β : ℝ} (hβ : 0 ≤ β) (x y a : SpatialSite) :
    freePolyakovTwoPtInf Nτ N β (x + a) (y + a) = freePolyakovTwoPtInf Nτ N β x y := by
  have h1 := freePolyakovTwoPtInfRe_shift_le (Nτ := Nτ) (N := N) hβ x y a
  have h2 := freePolyakovTwoPtInfRe_shift_le (Nτ := Nτ) (N := N) hβ (x + a) (y + a) (-a)
  rw [add_neg_cancel_right, add_neg_cancel_right] at h2
  exact congrArg Complex.ofReal (le_antisymm h2 h1)

/-- Coupling `β`-monotonicity of `coldMagInf` on `[0, ∞)`. -/
theorem coldMagInf_mono_beta {Nτ N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    {β₁ β₂ : ℝ} (h1 : 0 ≤ β₁) (hle : β₁ ≤ β₂) :
    coldMagInf Nτ N β₁ ≤ coldMagInf Nτ N β₂ := by
  have hL1 := (Complex.continuous_re.continuousAt.tendsto).comp
    (tendsto_coldExpect_polyakovLoop (Nτ := Nτ) (N := N) hN h1 0 0)
  have hL2 := (Complex.continuous_re.continuousAt.tendsto).comp
    (tendsto_coldExpect_polyakovLoop (Nτ := Nτ) (N := N) hN (h1.trans hle) 0 0)
  simp only [coldPolyakovInf, znChar_zero, one_mul, Complex.ofReal_re] at hL1 hL2
  exact le_of_tendsto_of_tendsto hL1 hL2
    (Eventually.of_forall fun _ => coldExpect_polyakovLoop_zero_re_mono_beta h1 hle 0)

/-- Coupling `β`-monotonicity of `freePolyakovTwoPtInfRe` on `[0, ∞)`. -/
theorem freePolyakovTwoPtInfRe_mono_beta {Nτ N : ℕ} [NeZero Nτ] [NeZero N]
    {β₁ β₂ : ℝ} (h1 : 0 ≤ β₁) (hle : β₁ ≤ β₂) (x y : SpatialSite) :
    freePolyakovTwoPtInfRe Nτ N β₁ x y ≤ freePolyakovTwoPtInfRe Nτ N β₂ x y :=
  le_of_tendsto_of_tendsto (tendsto_freeExpect_polyakovTwoPt_re h1 x y)
    (tendsto_freeExpect_polyakovTwoPt_re (h1.trans hle) x y)
    (Eventually.of_forall fun _ => freeExpect_polyakovTwoPt_re_mono_beta h1 hle x y)

end

end SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
