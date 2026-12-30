/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeTimeEvolution.Z2TimeEvolution
import SymmetryPhysics.LatticeGauge.LatticeTimeEvolution.U1TimeEvolution

/-!
# Master Theorem: Infinite-Volume Time Evolution (`T₁ ≥ 0`), Link-Midpoint OS & Surviving States in 4D LGT

Consolidates the unconditional infinite-volume Euclidean time-evolution theorems for BOTH
**4D pure `ℤ₂` Wilson LGT (`∀ β ≥ 0`)** and **4D compact `U(1)` Villain LGT (`∀ β > 0`)**:

1. **Link-Midpoint OS Reflection Positivity Across `t = 1/2`:**
   - `z2BulkState_linkMid_reflection_positive` (`∀ β ≥ 0`, `∀ F : Z2StrictPosTimeObs`)
   - `u1BulkState_linkMid_reflection_positive` (`∀ β > 0`, `∀ F : U1StrictPosTimeObs`)
   - Exact geometric intertwining `Θ_{1/2}(τ_1 F) = Θ_0(F)` (`z2ObsLinkMidReflect_posTimeShift_one`,
     `u1ObsLinkMidReflect_posTimeShift_one`).
2. **Positive-Semidefinite Single-Step & All-Time Transfer `T_t ≥ 0` on Existing Site-Plane Spaces:**
   - `z2BulkOSTransfer_one_pos`, `z2BulkOSTransfer_all_pos` on `Z2BulkOSHilbert β hβ` (`∀ β ≥ 0`, `∀ t : ℕ`)
   - `u1BulkOSTransfer_one_pos`, `u1BulkOSTransfer_all_pos` on `U1BulkOSHilbert β hβ` (`∀ β > 0`, `∀ t : ℕ`)
   - Canonical contractions `ι : ℋ_{t=0} →L[ℂ] ℋ_{1/2}` with `‖ι v‖^2 = (⟪v, T_1 v⟫_{t=0}).re`
     and `ker ι = ker T_1`.
   - Euclidean energy functional `E(v) = -Real.log ((⟪v, T_1 v⟫_ℂ).re / ‖v‖^2) ≥ 0` defined ONLY on
     non-kernel states `v ∈ osHamiltonianDomain` (`T_1 v ≠ 0`, containing all nonzero vectors of
     `(ker T_1)ᗮ`); `H = -log T_1` is undefined on `ker T_1` and may be unbounded.
3. **Exact `β = 0` `ℤ₂` Kernel Collapse (`z2_beta_zero_kernel_collapse`):**
   At `β = 0` in 4D pure `ℤ₂`, `T_1` is the exact rank-1 orthogonal projection onto `ℂ · Ω`,
   annihilates the `t = 0` spatial plaquette fluctuation, and `Module.rank ℂ (Z2LinkMidOSHilbert 0 le_rfl) = 1`.
4. **Volume-Uniform Surviving States (`∀ β > 0` in BOTH `ℤ₂` and `U(1)`):**
   For every `β > 0`, the centered `t = 0` spatial plaquette fluctuation `v ⊥ Ω` satisfies a
   box-size-independent strictly positive lower bound `0 < c(β) ≤ (⟪v, T_1 v⟫_ℂ).re`, giving
   `T_1 v ≠ 0`, `2 ≤ dim(ran T_1)`, `2 ≤ dim((ker T_1)ᗮ)`, and `2 ≤ dim(ℋ_{1/2})`.
-/

namespace SymmetryPhysics.LatticeGauge.LatticeTimeEvolution

open scoped Real BigOperators InnerProductSpace
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

noncomputable section

/-- **Master Theorem for 4D Pure `ℤ₂` Wilson LGT Time Evolution (`∀ β ≥ 0`):**
Combines link-midpoint OS reflection positivity, `T_t ≥ 0` on the site-plane space
`Z2BulkOSHilbert β hβ`, the canonical contraction `ι : Z2BulkOSHilbert →L[ℂ] Z2LinkMidOSHilbert`,
exact `β = 0` rank-1 kernel collapse (`dim ℋ_{1/2} = 1`), and volume-uniform surviving-state
non-triviality (`dim(ran T_1) ≥ 2`, `dim ℋ_{1/2} ≥ 2`) for every `β > 0`. -/
theorem z2_d4_time_evolution_master :
    (∀ (β : ℝ), 0 ≤ β → ∀ (F : Z2StrictPosTimeObs),
      0 ≤ (z2BulkState β (z2ObsLinkMidReflect (z2StrictPosToLocal F) * z2StrictPosToLocal F)).re ∧
      (z2BulkState β (z2ObsLinkMidReflect (z2StrictPosToLocal F) * z2StrictPosToLocal F)).im = 0) ∧
    (∀ (β : ℝ) (hβ : 0 ≤ β) (t : ℕ) (v : Z2BulkOSHilbert β hβ),
      0 ≤ (⟪v, z2BulkOSTransfer β hβ t v⟫_ℂ).re ∧
      (⟪v, z2BulkOSTransfer β hβ t v⟫_ℂ).im = 0) ∧
    (∀ (β : ℝ) (hβ : 0 ≤ β),
      (∀ v : Z2BulkOSHilbert β hβ,
        ‖z2LinkMidContraction β hβ v‖ ^ 2 = (⟪v, z2BulkOSTransfer β hβ 1 v⟫_ℂ).re) ∧
      LinearMap.ker (z2LinkMidContraction β hβ).toLinearMap =
        LinearMap.ker (z2BulkOSTransfer β hβ 1).toLinearMap) ∧
    ((∀ v : Z2BulkOSHilbert 0 le_rfl,
        z2BulkOSTransfer 0 le_rfl 1 v =
          ⟪z2BulkOSVacuum 0 le_rfl, v⟫_ℂ • z2BulkOSVacuum 0 le_rfl) ∧
      z2BulkOSTransfer 0 le_rfl 1
        (osFluctuation (z2OSKernelData 0 le_rfl) refSpatialPlaqChainZ2) = 0 ∧
      Module.rank ℂ (Z2LinkMidOSHilbert 0 le_rfl) = 1) ∧
    (∀ (β : ℝ) (hβ : 0 < β),
      let D₀ := z2OSKernelData β hβ.le
      let Ω₀ := z2BulkOSVacuum β hβ.le
      let T₁ := z2BulkOSTransfer β hβ.le 1
      let v := osFluctuation D₀ refSpatialPlaqChainZ2
      let c := z2BulkWilson β refSpatialPlaqChainZ2.1
      ⟪Ω₀, v⟫_ℂ = 0 ∧
        0 < (1 / 4 : ℝ) * (Real.tanh β) ^ 4 * (1 - c ^ 2) ^ 2 ∧
        (1 / 4 : ℝ) * (Real.tanh β) ^ 4 * (1 - c ^ 2) ^ 2 ≤ (⟪v, T₁ v⟫_ℂ).re ∧
        T₁ v ≠ 0 ∧
        (2 : Cardinal) ≤ Module.rank ℂ (LinearMap.range T₁.toLinearMap) ∧
        (2 : Cardinal) ≤ Module.rank ℂ (LinearMap.ker T₁.toLinearMap)ᗮ ∧
        (2 : Cardinal) ≤ Module.rank ℂ (Z2LinkMidOSHilbert β hβ.le) ∧
        v ∈ osHamiltonianDomain (D₀ := D₀) ∧
        0 ≤ osStepEnergy (D₀ := D₀) v) := by
  refine ⟨fun _ hβ F => z2BulkState_linkMid_reflection_positive hβ F,
    fun _ hβ t v => z2BulkOSTransfer_all_pos hβ t v,
    fun _ hβ => ⟨z2LinkMidContraction_norm_sq hβ, z2LinkMidContraction_ker_eq hβ⟩,
    ?_, fun _ hβ => ?_⟩
  · have h0 := z2_beta_zero_kernel_collapse
    exact ⟨h0.1, h0.2.2.1, h0.2.2.2.2⟩
  · have hPos := z2_beta_pos_surviving_state hβ
    exact ⟨hPos.1, hPos.2.1, hPos.2.2.1, hPos.2.2.2.1, hPos.2.2.2.2.2.2.2.1,
      hPos.2.2.2.2.2.2.2.2.1, hPos.2.2.2.2.2.2.2.2.2.1, hPos.2.2.2.2.2.2.2.2.2.2.1,
      hPos.2.2.2.2.2.2.2.2.2.2.2⟩

/-- **Master Theorem for 4D Compact `U(1)` Villain LGT Time Evolution (`∀ β > 0`):**
Combines link-midpoint OS reflection positivity, `T_t ≥ 0` on the site-plane space
`U1BulkOSHilbert β hβ`, the canonical contraction `ι : U1BulkOSHilbert →L[ℂ] U1LinkMidOSHilbert`,
and volume-uniform surviving-state non-triviality (`dim(ran T_1) ≥ 2`, `dim ℋ_{1/2} ≥ 2`) for
every `β > 0`. -/
theorem u1_d4_time_evolution_master :
    (∀ (β : ℝ), 0 < β → ∀ (F : U1StrictPosTimeObs),
      0 ≤ (u1BulkState β (u1ObsLinkMidReflect (u1StrictPosToLocal F) * u1StrictPosToLocal F)).re ∧
      (u1BulkState β (u1ObsLinkMidReflect (u1StrictPosToLocal F) * u1StrictPosToLocal F)).im = 0) ∧
    (∀ (β : ℝ) (hβ : 0 < β) (t : ℕ) (v : U1BulkOSHilbert β hβ),
      0 ≤ (⟪v, u1BulkOSTransfer β hβ t v⟫_ℂ).re ∧
      (⟪v, u1BulkOSTransfer β hβ t v⟫_ℂ).im = 0) ∧
    (∀ (β : ℝ) (hβ : 0 < β),
      (∀ v : U1BulkOSHilbert β hβ,
        ‖u1LinkMidContraction β hβ v‖ ^ 2 = (⟪v, u1BulkOSTransfer β hβ 1 v⟫_ℂ).re) ∧
      LinearMap.ker (u1LinkMidContraction β hβ).toLinearMap =
        LinearMap.ker (u1BulkOSTransfer β hβ 1).toLinearMap) ∧
    (∀ (β : ℝ) (hβ : 0 < β),
      let D₀ := u1OSKernelData β hβ
      let Ω₀ := u1BulkOSVacuum β hβ
      let T₁ := u1BulkOSTransfer β hβ 1
      let v := osFluctuation D₀ refSpatialPlaqCurrentZ4
      let c := u1BulkWilson β refSpatialPlaqCurrentZ4.1
      ⟪Ω₀, v⟫_ℂ = 0 ∧
        0 < (1 / 8 : ℝ) * Real.exp (-2 / β) * (1 - c ^ 2) ^ 2 ∧
        (1 / 8 : ℝ) * Real.exp (-2 / β) * (1 - c ^ 2) ^ 2 ≤ (⟪v, T₁ v⟫_ℂ).re ∧
        T₁ v ≠ 0 ∧
        (2 : Cardinal) ≤ Module.rank ℂ (LinearMap.range T₁.toLinearMap) ∧
        (2 : Cardinal) ≤ Module.rank ℂ (LinearMap.ker T₁.toLinearMap)ᗮ ∧
        (2 : Cardinal) ≤ Module.rank ℂ (U1LinkMidOSHilbert β hβ) ∧
        v ∈ osHamiltonianDomain (D₀ := D₀) ∧
        0 ≤ osStepEnergy (D₀ := D₀) v) := by
  refine ⟨fun _ hβ F => u1BulkState_linkMid_reflection_positive hβ F,
    fun _ hβ t v => u1BulkOSTransfer_all_pos hβ t v,
    fun _ hβ => ⟨u1LinkMidContraction_norm_sq hβ, u1LinkMidContraction_ker_eq hβ⟩,
    fun _ hβ => ?_⟩
  have hPos := u1_beta_pos_surviving_state hβ
  exact ⟨hPos.1, hPos.2.1, hPos.2.2.1, hPos.2.2.2.1, hPos.2.2.2.2.2.2.2.1,
    hPos.2.2.2.2.2.2.2.2.1, hPos.2.2.2.2.2.2.2.2.2.1, hPos.2.2.2.2.2.2.2.2.2.2.1,
    hPos.2.2.2.2.2.2.2.2.2.2.2⟩

/-- **Combined Master Theorem for 4D Pure `ℤ₂` Wilson & 4D Compact `U(1)` Villain Time Evolution.** -/
theorem lattice_time_evolution_u1_and_z2_master :
    (∀ (β : ℝ) (hβ : 0 ≤ β) (t : ℕ) (v : Z2BulkOSHilbert β hβ),
      0 ≤ (⟪v, z2BulkOSTransfer β hβ t v⟫_ℂ).re ∧
      (⟪v, z2BulkOSTransfer β hβ t v⟫_ℂ).im = 0) ∧
    (Module.rank ℂ (Z2LinkMidOSHilbert 0 le_rfl) = 1) ∧
    (∀ (β : ℝ) (hβ : 0 < β),
      (2 : Cardinal) ≤ Module.rank ℂ (LinearMap.range (z2BulkOSTransfer β hβ.le 1).toLinearMap) ∧
      (2 : Cardinal) ≤ Module.rank ℂ (Z2LinkMidOSHilbert β hβ.le)) ∧
    (∀ (β : ℝ) (hβ : 0 < β) (t : ℕ) (v : U1BulkOSHilbert β hβ),
      0 ≤ (⟪v, u1BulkOSTransfer β hβ t v⟫_ℂ).re ∧
      (⟪v, u1BulkOSTransfer β hβ t v⟫_ℂ).im = 0) ∧
    (∀ (β : ℝ) (hβ : 0 < β),
      (2 : Cardinal) ≤ Module.rank ℂ (LinearMap.range (u1BulkOSTransfer β hβ 1).toLinearMap) ∧
      (2 : Cardinal) ≤ Module.rank ℂ (U1LinkMidOSHilbert β hβ)) := by
  have hz2 := z2_d4_time_evolution_master
  have hu1 := u1_d4_time_evolution_master
  exact ⟨hz2.2.1, hz2.2.2.2.1.2.2,
    fun β hβ => ⟨(hz2.2.2.2.2 β hβ).2.2.2.2.1, (hz2.2.2.2.2 β hβ).2.2.2.2.2.2.1⟩,
    hu1.2.1,
    fun β hβ => ⟨(hu1.2.2.2 β hβ).2.2.2.2.1, (hu1.2.2.2 β hβ).2.2.2.2.2.2.1⟩⟩

/-! ### Non-Vacuous Sanity Witnesses (`β = 0` for `ℤ₂`; `β = 1` for `ℤ₂` and `U(1)`) -/

/-- Sanity check at `β = 0` (`ℤ₂`): `Z2BulkOSHilbert` has `dim ≥ 2` while `Z2LinkMidOSHilbert`
collapses to dimension `1` and `T_1` annihilates the `t = 0` spatial plaquette fluctuation. -/
theorem sanity_z2_beta_zero :
    (2 : Cardinal) ≤ Module.rank ℂ (Z2BulkOSHilbert 0 le_rfl) ∧
    Module.rank ℂ (Z2LinkMidOSHilbert 0 le_rfl) = 1 ∧
    z2BulkOSTransfer 0 le_rfl 1
      (osFluctuation (z2OSKernelData 0 le_rfl) refSpatialPlaqChainZ2) = 0 :=
  ⟨(z2BulkOSHilbert_nontrivial le_rfl).2.2.2.2,
    z2_beta_zero_kernel_collapse.2.2.2.2,
    z2_beta_zero_kernel_collapse.2.2.1⟩

/-- Sanity check at `β = 1` (both `ℤ₂` and `U(1)`): non-vacuum surviving states with
`T_1 ≥ 0`, `dim(ran T_1) ≥ 2`, `dim ℋ_{1/2} ≥ 2`, and finite nonnegative step energy. -/
theorem sanity_z2_and_u1_beta_one :
    (2 : Cardinal) ≤ Module.rank ℂ (LinearMap.range (z2BulkOSTransfer 1 (by norm_num) 1).toLinearMap) ∧
    (2 : Cardinal) ≤ Module.rank ℂ (Z2LinkMidOSHilbert 1 (by norm_num)) ∧
    0 ≤ osStepEnergy (D₀ := z2OSKernelData 1 (by norm_num))
      (osFluctuation (z2OSKernelData 1 (by norm_num)) refSpatialPlaqChainZ2) ∧
    (2 : Cardinal) ≤ Module.rank ℂ (LinearMap.range (u1BulkOSTransfer 1 (by norm_num) 1).toLinearMap) ∧
    (2 : Cardinal) ≤ Module.rank ℂ (U1LinkMidOSHilbert 1 (by norm_num)) ∧
    0 ≤ osStepEnergy (D₀ := u1OSKernelData 1 (by norm_num))
      (osFluctuation (u1OSKernelData 1 (by norm_num)) refSpatialPlaqCurrentZ4) := by
  have hz2 := z2_beta_pos_surviving_state (β := 1) (by norm_num)
  have hu1 := u1_beta_pos_surviving_state (β := 1) (by norm_num)
  exact ⟨hz2.2.2.2.2.2.2.2.1, hz2.2.2.2.2.2.2.2.2.2.1, hz2.2.2.2.2.2.2.2.2.2.2.2,
    hu1.2.2.2.2.2.2.2.1, hu1.2.2.2.2.2.2.2.2.2.1, hu1.2.2.2.2.2.2.2.2.2.2.2⟩

end
end SymmetryPhysics.LatticeGauge.LatticeTimeEvolution
