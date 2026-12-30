/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb.U1SharpMonopoleDecay
import SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb.U1BoxSpinWaveExactLimit
import SymmetryPhysics.LatticeGauge.GeneralLoopBounds.GeneralLoopBoundsMaster

/-!
# Asymptotically Sharp Large-`β` Two-Sided Coulomb Bound & Free-Photon Limit for 4D Compact `U(1)` Villain

Combines the exponentially vanishing monopole correction (`U1SharpMonopoleDecay.lean`), the exact
infinite-volume spin-wave energy limit (`U1BoxSpinWaveExactLimit.lean`), and the universal
free-photon upper bound (`U1GeneralCoulombBound.u1BulkWilson_le_exp_neg_coulombEnergy`) to prove:

1. **Asymptotically Sharp Two-Sided Large-`β` Coulomb Bound (`u1BulkWilson_sharp_two_sided_coulomb_bound`):**
   For EVERY coupling `β ≥ 170` and EVERY finitely supported closed integer 1-current
   `J : ClosedCurrentZ4`,
   `exp (-(1 / (2β) + sharpMonopoleCoeff β) * coulombEnergy4D J) ≤ u1BulkWilson β J ≤ exp (-(1 / (2β)) * coulombEnergy4D J)`
   where `sharpMonopoleCoeff β = (4 / 3) * exp (60 - π² β / 24)` depends on NEITHER `J` NOR any
   box size, and obeys `Tendsto (fun β => β * sharpMonopoleCoeff β) atTop (𝓝 0)`.
2. **Exact Large-`β` Free-Photon Asymptotic Limit (`u1BulkWilson_asymptotic_coulomb_law`):**
   For EVERY fixed `J : ClosedCurrentZ4`,
   `Tendsto (fun β => -2 * β * Real.log (u1BulkWilson β J)) atTop (𝓝 (coulombEnergy4D J))`.
3. **Concrete Non-Vacuous Witnesses:** Single plaquette, general `R × T` rectangular loop, and
   non-planar 6-link bent cube-corner loop `bentCornerCurrentZ4 1`.

## Scope and Distinctions

The limit `lim_{β → ∞} (-2β log ⟨W_J⟩_∞) = E_Coul(J)` is taken for a **FIXED** finite closed
current `J` after the infinite-volume limit. It is NOT a large-loop limit at fixed finite `β`
(where the two-sided bounds allow any effective coupling between `1 / (2β)` and
`1 / (2β) + sharpMonopoleCoeff β`), and it does NOT establish a massless photon or an exact
Coulomb law at finite `β`.
-/

open scoped Real BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb

open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
open SymmetryPhysics.LatticeGauge.GeneralLoopBounds

noncomputable section

/-- **Asymptotically Sharp Two-Sided Large-`β` Coulomb-Energy Bound for 4D Compact `U(1)` Villain:**
For EVERY coupling `β ≥ 170` and EVERY finitely supported closed integer 1-current
`J : ClosedCurrentZ4`,
`Real.exp (-(1 / (2 * β) + sharpMonopoleCoeff β) * coulombEnergy4D J) ≤ u1BulkWilson β J` and
`u1BulkWilson β J ≤ Real.exp (-(1 / (2 * β)) * coulombEnergy4D J)`,
where `sharpMonopoleCoeff β` is independent of both `J` and the finite-box size and satisfies
`β * sharpMonopoleCoeff β → 0` as `β → ∞`. -/
theorem u1BulkWilson_sharp_two_sided_coulomb_bound {β : ℝ} (hβ : 170 ≤ β) (J : ClosedCurrentZ4) :
    Real.exp (-(1 / (2 * β) + sharpMonopoleCoeff β) * coulombEnergy4D J) ≤ u1BulkWilson β J ∧
    u1BulkWilson β J ≤ Real.exp (-(1 / (2 * β)) * coulombEnergy4D J) := by
  have hβPos : 0 < β := by linarith
  refine ⟨?_, u1BulkWilson_le_exp_neg_coulombEnergy hβPos J⟩
  obtain ⟨lo₀, L₀, hIn₀⟩ := exists_box_containing_current J.1
  have hLimLhs : Tendsto (fun n : ℕ =>
      Real.exp (-(1 / (2 * β) + sharpMonopoleCoeff β) * boxSpinWaveEnergy (centeredBoxLo n) (2 * n + 1) J.1))
      atTop (𝓝 (Real.exp (-(1 / (2 * β) + sharpMonopoleCoeff β) * coulombEnergy4D J))) :=
    (Real.continuous_exp.tendsto _).comp ((tendsto_boxSpinWaveEnergy_centeredBox J).const_mul _)
  refine le_of_tendsto_of_tendsto hLimLhs (tendsto_u1CurrentBoxExpect_centeredBox J hβPos) ?_
  filter_upwards [isExhaustionU1_centeredBox lo₀ L₀, eventually_ge_atTop 1] with n hLe hn1
  have hIn : CurrentInBoxU1 (centeredBoxLo n) (isoL (2 * n + 1)) J.1 := currentInBoxU1_mono hLe hIn₀
  obtain ⟨S, hS⟩ := exists_box_surface_of_currentInBox hIn
  have : NeZero (2 * n + 1) := ⟨by omega⟩
  have hLo := boxVillain_coulomb_lower_bound_sharp (N := 2 * n + 1) (by omega) hβ 1 S
  have hEqSW := boxSpinWaveEnergy_eq_bDot_spinWaveField2 (centeredBoxLo n) (2 * n + 1) J.1 hS
  rw [Int.cast_one, one_pow, mul_one, ← hEqSW] at hLo
  change Real.exp (-(1 / (2 * β) + sharpMonopoleCoeff β) * boxSpinWaveEnergy (centeredBoxLo n) (2 * n + 1) J.1) ≤
    u1CurrentBoxExpect (centeredBoxLo n) (isoL (2 * n + 1)) J.1 β
  unfold u1CurrentBoxExpect; rw [if_pos hIn, ← hS, neg_mul]
  exact hLo

/-- **Exact Large-`β` Free-Photon Asymptotic Limit Theorem for Fixed `J`:**
For EVERY fixed finitely supported closed integer 1-current `J : ClosedCurrentZ4`,
`lim_{β → ∞} (-2 * β * log (u1BulkWilson β J)) = coulombEnergy4D J`. -/
theorem u1BulkWilson_asymptotic_coulomb_law (J : ClosedCurrentZ4) :
    Tendsto (fun β : ℝ => -2 * β * Real.log (u1BulkWilson β J))
      atTop (𝓝 (coulombEnergy4D J)) := by
  have hUpperLim : Tendsto (fun β : ℝ => (1 + 2 * (β * sharpMonopoleCoeff β)) * coulombEnergy4D J)
      atTop (𝓝 (coulombEnergy4D J)) := by
    have h1 : Tendsto (fun β : ℝ => 1 + 2 * (β * sharpMonopoleCoeff β)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_mul_sharpMonopoleCoeff_zero.const_mul 2)
    simpa using h1.mul_const (coulombEnergy4D J)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpperLim ?_ ?_
  · filter_upwards [eventually_ge_atTop (170 : ℝ)] with β hβ
    have hβPos : 0 < β := by linarith
    obtain ⟨hLo, hHi⟩ := u1BulkWilson_sharp_two_sided_coulomb_bound hβ J
    have hPos : 0 < u1BulkWilson β J := lt_of_lt_of_le (Real.exp_pos _) hLo
    have hLogHi := Real.log_le_log hPos hHi
    rw [Real.log_exp] at hLogHi
    have hEq : -2 * β * (-(1 / (2 * β)) * coulombEnergy4D J) = coulombEnergy4D J := by
      field_simp [hβPos.ne']
    nlinarith
  · filter_upwards [eventually_ge_atTop (170 : ℝ)] with β hβ
    have hβPos : 0 < β := by linarith
    obtain ⟨hLo, _⟩ := u1BulkWilson_sharp_two_sided_coulomb_bound hβ J
    have hLogLo := Real.log_le_log (Real.exp_pos _) hLo
    rw [Real.log_exp] at hLogLo
    have hEq : -2 * β * (-(1 / (2 * β) + sharpMonopoleCoeff β) * coulombEnergy4D J) =
        (1 + 2 * (β * sharpMonopoleCoeff β)) * coulombEnergy4D J := by
      field_simp [hβPos.ne']
    nlinarith

/-! ### Non-Vacuous Witnesses (Single Plaquette, `R × T` Loop, Non-Planar Bent Corner) -/

/-- Witness 1: Single unit plaquette `rectCurrentZ4 0 1 1 1` obeys the sharp two-sided Coulomb
bound and exact large-`β` asymptotic limit (with strictly positive Coulomb energy bounded by `27`). -/
theorem u1_sharp_coulomb_witness_single_plaq :
    (∀ {β : ℝ}, 170 ≤ β →
      Real.exp (-(1 / (2 * β) + sharpMonopoleCoeff β) * coulombEnergy4D (rectCurrentZ4 0 1 1 1)) ≤
        u1BulkWilson β (rectCurrentZ4 0 1 1 1) ∧
      u1BulkWilson β (rectCurrentZ4 0 1 1 1) ≤
        Real.exp (-(1 / (2 * β)) * coulombEnergy4D (rectCurrentZ4 0 1 1 1))) ∧
    Tendsto (fun β : ℝ => -2 * β * Real.log (u1BulkWilson β (rectCurrentZ4 0 1 1 1)))
      atTop (𝓝 (coulombEnergy4D (rectCurrentZ4 0 1 1 1))) ∧
    coulombEnergy4D (rectCurrentZ4 0 1 1 1) ≤ 27 := by
  refine ⟨fun hβ => u1BulkWilson_sharp_two_sided_coulomb_bound hβ (rectCurrentZ4 0 1 1 1),
    u1BulkWilson_asymptotic_coulomb_law (rectCurrentZ4 0 1 1 1), ?_⟩
  have h := coulombEnergy4D_rectCurrentZ4_le 0 1 le_rfl le_rfl
  norm_num at h; exact h

/-- Witness 2: General `R × T` rectangular loop `rectCurrentZ4 0 1 R T` (`1 ≤ R, T`) obeys the
sharp two-sided Coulomb bound, perimeter upper bound `(27 / 4) (2R + 2T)`, and exact large-`β` limit. -/
theorem u1_sharp_coulomb_witness_rect {R T : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T) :
    (∀ {β : ℝ}, 170 ≤ β →
      Real.exp (-(1 / (2 * β) + sharpMonopoleCoeff β) * coulombEnergy4D (rectCurrentZ4 0 1 R T)) ≤
        u1BulkWilson β (rectCurrentZ4 0 1 R T) ∧
      u1BulkWilson β (rectCurrentZ4 0 1 R T) ≤
        Real.exp (-(1 / (2 * β)) * coulombEnergy4D (rectCurrentZ4 0 1 R T))) ∧
    Tendsto (fun β : ℝ => -2 * β * Real.log (u1BulkWilson β (rectCurrentZ4 0 1 R T)))
      atTop (𝓝 (coulombEnergy4D (rectCurrentZ4 0 1 R T))) ∧
    coulombEnergy4D (rectCurrentZ4 0 1 R T) ≤ (27 / 4 : ℝ) * (2 * (R : ℝ) + 2 * (T : ℝ)) := by
  refine ⟨fun hβ => u1BulkWilson_sharp_two_sided_coulomb_bound hβ (rectCurrentZ4 0 1 R T),
    u1BulkWilson_asymptotic_coulomb_law (rectCurrentZ4 0 1 R T), ?_⟩
  have h := coulombEnergy4D_rectCurrentZ4_le 0 1 hR hT
  simpa using h

/-- Witness 3: Non-planar 6-link bent cube-corner loop `bentCornerCurrentZ4 1` obeys the sharp
two-sided Coulomb bound and exact large-`β` asymptotic limit. -/
theorem u1_sharp_coulomb_witness_bent_corner :
    (∀ {β : ℝ}, 170 ≤ β →
      Real.exp (-(1 / (2 * β) + sharpMonopoleCoeff β) * coulombEnergy4D (bentCornerCurrentZ4 1)) ≤
        u1BulkWilson β (bentCornerCurrentZ4 1) ∧
      u1BulkWilson β (bentCornerCurrentZ4 1) ≤
        Real.exp (-(1 / (2 * β)) * coulombEnergy4D (bentCornerCurrentZ4 1))) ∧
    Tendsto (fun β : ℝ => -2 * β * Real.log (u1BulkWilson β (bentCornerCurrentZ4 1)))
      atTop (𝓝 (coulombEnergy4D (bentCornerCurrentZ4 1))) :=
  ⟨fun hβ => u1BulkWilson_sharp_two_sided_coulomb_bound hβ (bentCornerCurrentZ4 1),
   u1BulkWilson_asymptotic_coulomb_law (bentCornerCurrentZ4 1)⟩

end
end SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb
