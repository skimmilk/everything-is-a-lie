/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.LargeBetaPeierls3D
import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.TemporalGaugeBridge
import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.InfiniteVolumeStates

/-!
# Large-`β` Deconfinement & Spontaneous `ℤ_N` Center-Symmetry Breaking in 4D Finite-Temp `ℤ_N` LGT

Combines the 4D-to-3D temporal-gauge bridge (`TemporalGaugeBridge.lean`) with the uniform 3D
Peierls ordering theorems (`LargeBetaPeierls3D.lean`) to prove BOTH signatures of the deconfined
phase for 4D finite-temperature `ℤ_N` (`N ≥ 2`) lattice gauge theory on `S¹_{N_τ} × Λ_3` at fixed
`N_τ ≥ 1` and `β ≥ betaDeconf Nτ N`:

1. **Spontaneous `ℤ_N` Center-Symmetry Breaking (`coldExpect_polyakovLoop_re_ge_half`,
   `coldMagInf_ge_half`, `coldPolyakovInf_pairwise_distinct`):**
   under symmetry-breaking cold BC `ω_k`, `Re(ω_k⁻¹ ⟨P(x)⟩_{B_L, ω_k}) ≥ 1/2` uniformly in `L`,
   yielding `N` pairwise distinct `ℤ³`-translation-invariant infinite-volume states with
   Polyakov-loop expectations `ω^k m_∞(β)`, `m_∞(β) ≥ 1/2`.
2. **Uniform Long-Range Order in Symmetric Boxes (`freeExpect_polyakovTwoPt_re_ge_half`,
   `perExpect_polyakovTwoPt_re_ge_half`, `freePolyakovTwoPtInfRe_ge_half`):**
   `Re ⟨P(x) P(y)†⟩ ≥ 1/2` uniformly in box size `L` and spatial separation under BOTH free
   and periodic spatial BCs, and in the infinite-volume limit.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D

open scoped BigOperators Real
open Filter

noncomputable section

/-- **Headline Theorem (Spontaneous `ℤ_N` Center-Symmetry Breaking in Finite Boxes):**
for every `N_τ ≥ 1`, `N ≥ 2`, `β ≥ betaDeconf Nτ N`, box radius `L`, center sector `k : ZMod N`,
and site `x ∈ B_L`, `Re(ω_k⁻¹ ⟨P(x)⟩_{B_L, ω_k}) ≥ 1/2` uniformly in `L`. -/
theorem coldExpect_polyakovLoop_re_ge_half {Nτ L N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ : betaDeconf Nτ N ≤ β) (k : ZMod N) {x : SpatialSite} (hx : x ∈ spatialBox L) :
    1 / 2 ≤ (starRingEnd ℂ (znChar N k) * coldExpect Nτ L N β k (fun A => polyakovLoop A x)).re := by
  rw [coldExpect_polyakovLoop_sector, ← mul_assoc, ← znChar_neg, ← znChar_add, neg_add_cancel,
    znChar_zero, one_mul]
  exact (spinColdExpect3D_cos_ge_half (M := 2 * L + 1) hN hβ (spatialBoxEquivBox3 L ⟨x, hx⟩)).trans
    (coldExpect_polyakovLoop_re_ge_spinCold3D ((betaDeconf_pos hN).le.trans hβ) hx)

/-- **Headline Theorem (Infinite-Volume Magnetization `m_∞(β) ≥ 1/2` at Large `β`):** -/
theorem coldMagInf_ge_half {Nτ N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ : betaDeconf Nτ N ≤ β) :
    1 / 2 ≤ coldMagInf Nτ N β := by
  have hLim := (Complex.continuous_re.continuousAt.tendsto).comp
    (tendsto_coldExpect_polyakovLoop (Nτ := Nτ) (N := N) hN ((betaDeconf_pos hN).le.trans hβ) 0 0)
  simp only [coldPolyakovInf, znChar_zero, one_mul, Complex.ofReal_re] at hLim
  refine ge_of_tendsto hLim (Eventually.of_forall fun L => ?_)
  have h0 : (0 : SpatialSite) ∈ spatialBox L := mem_spatialBox_iff.mpr fun i => by simp
  simpa [znChar_zero] using coldExpect_polyakovLoop_re_ge_half (L := L) hN hβ 0 h0

/-- **Headline Theorem (`N` Pairwise Distinct Translation-Invariant Infinite-Volume States):**
for every `N_τ ≥ 1`, `N ≥ 2`, `β ≥ betaDeconf Nτ N`, and every `x ∈ ℤ³`, the `N` center-sector
infinite-volume Polyakov expectations `coldPolyakovInf Nτ N β k x` (`k : ZMod N`) are pairwise
distinct. -/
theorem coldPolyakovInf_pairwise_distinct {Nτ N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ : betaDeconf Nτ N ≤ β) {k₁ k₂ : ZMod N} (hne : k₁ ≠ k₂) (x : SpatialSite) :
    coldPolyakovInf Nτ N β k₁ x ≠ coldPolyakovInf Nτ N β k₂ x := by
  intro hEq
  unfold coldPolyakovInf at hEq
  have hmPos : (coldMagInf Nτ N β : ℂ) ≠ 0 := by
    have : (0 : ℝ) < coldMagInf Nτ N β := lt_of_lt_of_le (by norm_num) (coldMagInf_ge_half hN hβ)
    exact Complex.ofReal_ne_zero.mpr this.ne'
  have hCharEq : znChar N k₁ = znChar N k₂ := mul_right_cancel₀ hmPos hEq
  have hRatio : znChar N (k₁ - k₂) = 1 := by
    rw [sub_eq_add_neg, znChar_add, hCharEq, ← znChar_add, add_neg_cancel, znChar_zero]
  have hCos1 : znCos N (k₁ - k₂) = 1 := by
    have := congrArg Complex.re hRatio; simpa [znChar_re] using this
  have hLe := znCos_le_cos_two_pi_div hN (sub_ne_zero.mpr hne)
  have hGap := one_sub_cos_two_pi_div_pos hN
  linarith

/-- **Headline Theorem (Uniform Free-BC Two-Point Long-Range Order `≥ 1/2` at Large `β`):**
for every `N_τ ≥ 1`, `N ≥ 2`, `β ≥ betaDeconf Nτ N`, box radius `L`, and sites `x, y ∈ B_L`,
`Re ⟨P(x) P(y)†⟩_{B_L, free} ≥ 1/2` uniformly in `L` and `‖x - y‖`. -/
theorem freeExpect_polyakovTwoPt_re_ge_half {Nτ L N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ : betaDeconf Nτ N ≤ β)
    {x y : SpatialSite} (hx : x ∈ spatialBox L) (hy : y ∈ spatialBox L) :
    1 / 2 ≤ (freeExpect Nτ L N β
      (fun A => polyakovLoop A x * starRingEnd ℂ (polyakovLoop A y))).re :=
  (spinFreeExpect3D_cos_diff_ge_half (M := 2 * L + 1) hN hβ
    (spatialBoxEquivBox3 L ⟨x, hx⟩) (spatialBoxEquivBox3 L ⟨y, hy⟩)).trans
    (freeExpect_polyakovTwoPt_re_ge_spinFree3D ((betaDeconf_pos hN).le.trans hβ) hx hy)

/-- **Headline Theorem (Infinite-Volume Polyakov Long-Range Order / Zero Heavy-Quark String
Tension at Large `β`):** for every `x, y ∈ ℤ³`, `freePolyakovTwoPtInfRe Nτ N β x y ≥ 1/2`. -/
theorem freePolyakovTwoPtInfRe_ge_half {Nτ N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ : betaDeconf Nτ N ≤ β) (x y : SpatialSite) :
    1 / 2 ≤ freePolyakovTwoPtInfRe Nτ N β x y := by
  have hLim := tendsto_freeExpect_polyakovTwoPt_re (Nτ := Nτ) (N := N)
    ((betaDeconf_pos hN).le.trans hβ) x y
  refine ge_of_tendsto hLim (eventually_atTop.mpr ⟨max (linfDist3 x 0) (linfDist3 y 0), fun L hL => ?_⟩)
  exact freeExpect_polyakovTwoPt_re_ge_half hN hβ
    (mem_spatialBox_of_linfDist3_le (le_trans (le_max_left _ _) hL))
    (mem_spatialBox_of_linfDist3_le (le_trans (le_max_right _ _) hL))

/-- **Headline Theorem (Uniform Periodic-BC Two-Point Long-Range Order `≥ 1/2` at Large `β`):**
for every `N_τ ≥ 1`, `L ≥ 1`, `N ≥ 2`, `β ≥ betaDeconf Nτ N`, and sites `x, y ∈ (ZMod L)^3`,
`Re ⟨P(x) P(y)†⟩_{per, L} ≥ 1/2` uniformly in `L` and separation. -/
theorem perExpect_polyakovTwoPt_re_ge_half {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] [NeZero N]
    (hN : 2 ≤ N) {β : ℝ} (hβ : betaDeconf Nτ N ≤ β) (x y : TorusSite L) :
    1 / 2 ≤ (perExpect Nτ L N β
      (fun A => torusPolyakovLoop A x * starRingEnd ℂ (torusPolyakovLoop A y))).re :=
  (spinFreeExpect3D_cos_diff_ge_half (M := L) hN hβ
    (torusSiteEquivBox3 L x) (torusSiteEquivBox3 L y)).trans
    (perExpect_polyakovTwoPt_re_ge_spinFree3D ((betaDeconf_pos hN).le.trans hβ) x y)

end

end SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
