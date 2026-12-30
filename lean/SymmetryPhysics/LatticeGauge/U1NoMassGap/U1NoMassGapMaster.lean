/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1NoMassGap.NoMassGapTheorem

/-!
# Master Theorem: Absence of Mass Gap & Non-Summable Field-Strength Correlations in 4D Compact `U(1)` Villain LGT (`β ≥ 170`)

Collects the complete Fröhlich–Spencer (1982) proof of **absence of a mass gap and non-summable
gauge-invariant field-strength correlations** in 4D compact `U(1)` Villain lattice gauge theory at
every finite large coupling `β ≥ 170`, with the **infinite-volume limit taken FIRST** and
long-wavelength limit `R → ∞` (`k → 0`) taken **SECOND**:

1. **Gauge-Invariant Villain Field-Strength Observable (`VillainFieldStrength`, `VillainFieldFourier`):**
   Smooth, `2π`-periodic, odd, bounded (`|E_β(θ)| ≤ π`), strictly `U(1)`-gauge-invariant local
   field-strength observable `E_p`, with absolutely convergent Fourier series and exact conditional
   variance bound `β · ⟨Var_p⟩ ≤ 1 / 4` (`β ≥ 170`).
2. **Exact Finite-Box Ward–Hodge–Monopole Identity & Sharp Large-`β` Bounds (`BoxWardIdentity`,
   `BoxHodgeFactorization`, `BoxFieldVarianceIdentity`, `RealMonopoleVarianceBound`):**
   `⟨(E, f)²⟩_{Λ_L, β} = (1 / β) ‖f_∥‖₂² - ∑_p f_p² ⟨Var_p⟩ + 4π² 𝔼_mon[⟨ρ, G₃ d₂ f⟩²]`,
   with real-argument Fröhlich–Spencer monopole bound `2 * sharpMonopoleCoeff β < 1 / (4 * β)`
   for all `β ≥ 170`.
3. **Infinite-Volume Limit & Exact `S₄` Hypercubic Symmetry (`InfiniteVolumeFieldCorr`,
   `InfiniteVolumeBounds`):**
   Infinite-volume two-point function `u1BulkFieldCorr β p q`, exact convergence along centered
   cubes `[-n, n]⁴`, exact `S₄` axis-permutation invariance exchanging Euclidean time and space,
   and infinite-volume longitudinal (`≥ 3 / (4 β)`) vs transverse (`≤ 2 C_mon(β) < 1 / (4 β)`)
   quadratic bounds.
4. **Non-Summability & Absence of Mass Gap (`FolnerProfiles`, `FolnerSusceptibility`,
   `NoMassGapTheorem`):**
   Direction-dependent susceptibility separation, non-summability of `|G_β(0, z)|` on `ℤ⁴`,
   absence of 4D exponential decay, and absence of any spectral/Hamiltonian mass gap in
   `U1BulkOSHilbert β hβ` (`inf spec(H|_{Ω^⊥}) = 0`).

**Scope note:** This proves the absence of a mass gap (`inf spec(H|_{Ω^⊥}) = 0`) and
non-summability of gauge-invariant field-strength correlations. Constructing a mass-zero
one-particle photon state in the spectrum of the transfer operator / Hamiltonian is strictly
stronger and remains open.
-/

open scoped Real BigOperators Topology InnerProductSpace

namespace SymmetryPhysics.LatticeGauge.U1NoMassGap

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
open SymmetryPhysics.LatticeGauge.LatticeTimeEvolution
open SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb

noncomputable section

/-- **Master Theorem — Absence of Mass Gap & Non-Summable Field-Strength Correlations in 4D Compact
`U(1)` Villain LGT (`∀ β ≥ 170`):**
For every finite coupling `β ≥ 170` (infinite volume taken FIRST, then `R → ∞`):
1. Strict positivity of the diagonal field-strength variance `0 < G_β((01, 0), (01, 0))` and
   non-vanishing orthogonal OS field state `ψ_{(01, 0)} ≠ 0`, `ψ_{(01, 0)} ⊥ Ω_β`.
2. Exact `S₄` hypercubic axis-permutation invariance of `u1BulkWilson β` and `u1BulkFieldCorr β`.
3. Strict numerical separation `2 * sharpMonopoleCoeff β < 1 / (4 * β) < 3 / (4 * β)` with
   explicit infinite-volume longitudinal lower and transverse upper susceptibility bounds.
4. Non-summability `¬ Summable (fun z : SiteZ4 => |G_β((01, 0), (01, z))|)` on `ℤ⁴`.
5. Absence of 4D exponential decay at any rate `m > 0`.
6. Absence of any transfer-operator spectral gap `m > 0` on `Ω_β^⊥` in `U1BulkOSHilbert β hβPos`.
7. Absence of Hamiltonian mass gap: for every `ε > 0`, there exists a nonzero state
   `v ⊥ Ω_β` in `osHamiltonianDomain` with `0 ≤ osStepEnergy v < ε` (`inf spec(H|_{Ω^⊥}) = 0`).

Note: constructing a mass-zero one-particle photon state in the spectrum remains open. -/
theorem u1_d4_villain_no_mass_gap_master {β : ℝ} (hβ : 170 ≤ β) :
    let hβPos : 0 < β := by linarith
    let ψ₀ := u1BulkOSFieldVec β hβPos (dirPair01, 0) (le_refl 0)
    -- (1) Non-vanishing diagonal field-strength variance & orthogonal OS state
    (0 < u1BulkFieldCorr β (dirPair01, 0) (dirPair01, 0) ∧
      ψ₀ ≠ 0 ∧ ⟪u1BulkOSVacuum β hβPos, ψ₀⟫_ℂ = 0) ∧
    -- (2) Exact `S₄` hypercubic axis-permutation invariance
    ((∀ (σ : Equiv.Perm (Fin 4)) (J : ClosedCurrentZ4),
        u1BulkWilson β (permuteCurrent σ J) = u1BulkWilson β J) ∧
      (∀ (σ : Equiv.Perm (Fin 4)) (d : DirPair4) (x y : SiteZ4),
        u1BulkFieldCorr β (permutePlaqZ4 σ (d, x)) (permutePlaqZ4 σ (d, y)) =
          u1BulkFieldCorr β (d, x) (d, y))) ∧
    -- (3) Sharp numerical separation & direction-dependent susceptibility bounds (`V → ∞` first)
    (2 * sharpMonopoleCoeff β < 1 / (4 * β) ∧
      (∀ R : ℕ, 1 ≤ R →
        Real.sqrt (3 / (4 * β)) - Real.sqrt (96 / (β * (R : ℝ))) ≤
          Real.sqrt (u1BulkFieldQuad β (plaqEmbedDir dirPair01 (longTestSite R)) / l2SqSite (longTestSite R))) ∧
      (∀ R : ℕ, 1 ≤ R →
        Real.sqrt (u1BulkFieldQuad β (plaqEmbedDir dirPair01 (transTestSite R)) / l2SqSite (transTestSite R)) ≤
          Real.sqrt (2 * sharpMonopoleCoeff β * (1 + 96 / (R : ℝ))) + Real.sqrt (96 / (β * (R : ℝ))))) ∧
    -- (4) Non-summability of gauge-invariant field-strength correlations on `ℤ⁴`
    (¬ Summable (fun z : SiteZ4 => |u1BulkFieldCorr β (dirPair01, 0) (dirPair01, z)|)) ∧
    -- (5) Absence of 4D exponential decay
    (¬ ∃ (C m : ℝ), 0 < m ∧ ∀ z : SiteZ4,
        |u1BulkFieldCorr β (dirPair01, 0) (dirPair01, z)| ≤
          C * Real.exp (-m * ∑ μ : Fin 4, |(z μ : ℝ)|)) ∧
    -- (6) Absence of transfer-operator spectral gap on `Ω_β^⊥`
    (¬ ∃ m : ℝ, 0 < m ∧ ∀ v : U1BulkOSHilbert β hβPos,
        ⟪u1BulkOSVacuum β hβPos, v⟫_ℂ = 0 →
          ‖u1BulkOSTransfer β hβPos 1 v‖ ≤ Real.exp (-m) * ‖v‖) ∧
    -- (7) Absence of Hamiltonian mass gap (`inf spec(H|_{Ω^⊥}) = 0`)
    (∀ ε : ℝ, 0 < ε → ∃ v : U1BulkOSHilbert β hβPos,
        v ≠ 0 ∧ ⟪u1BulkOSVacuum β hβPos, v⟫_ℂ = 0 ∧
        v ∈ osHamiltonianDomain (D₀ := u1OSKernelData β hβPos) ∧
        0 ≤ osStepEnergy (D₀ := u1OSKernelData β hβPos) v ∧
        osStepEnergy (D₀ := u1OSKernelData β hβPos) v < ε) := by
  intro hβPos ψ₀
  have hDiagPos : 0 < u1BulkFieldCorr β (dirPair01, 0) (dirPair01, 0) :=
    u1BulkFieldCorr_diag_pos hβ (dirPair01, 0)
  have hPsiNe : ψ₀ ≠ 0 := by
    intro h0
    have hNormSq : ‖ψ₀‖ ^ 2 = u1BulkFieldCorr β (dirPair01, 0) (dirPair01, 0) := by
      have h1 : ‖ψ₀‖ ^ 2 = (⟪ψ₀, u1BulkOSTransfer β hβPos 0 ψ₀⟫_ℂ).re := by
        rw [u1BulkOSTransfer_zero, one_apply_eq_self, inner_self_eq_norm_sq_to_K]; simp [sq]
      rw [h1, u1BulkOSFieldVec_plaq01_inner_transfer hβPos 0 rfl 0]
      have hZ : transSiteZ4 (timeShiftVecZ4 (0 : ℤ)) 0 = 0 := funext fun ρ => by simp [transSiteZ4, timeShiftVecZ4]
      simp only [Nat.cast_zero, hZ]
    rw [h0, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hNormSq
    linarith
  exact ⟨⟨hDiagPos, hPsiNe, u1BulkOSFieldVec_orth_vacuum hβPos (dirPair01, 0) (le_refl 0)⟩,
    ⟨fun σ J => u1BulkWilson_permuteAxes hβPos σ J,
      fun σ d x y => u1BulkFieldCorr_permuteAxes_sameDir hβPos σ d x y⟩,
    ⟨two_mul_sharpMonopoleCoeff_lt_quarter_inv_beta hβ,
      fun _ hR => sqrt_longTest_susceptibility_ge hβ hR,
      fun _ hR => sqrt_transTest_susceptibility_le hβ hR⟩,
    u1BulkFieldCorr_not_summable hβ,
    u1BulkFieldCorr_no_exponential_decay hβ,
    u1_d4_villain_no_transfer_gap hβ,
    u1_d4_villain_no_hamiltonian_gap hβ⟩

/-- Non-vacuous concrete witness at the threshold coupling `β = 170`. -/
theorem u1_d4_villain_no_mass_gap_witness_170 :
    let hβPos : (0 : ℝ) < 170 := by norm_num
    0 < u1BulkFieldCorr 170 (dirPair01, 0) (dirPair01, 0) ∧
    u1BulkOSFieldVec 170 hβPos (dirPair01, 0) (le_refl 0) ≠ 0 ∧
    (¬ Summable (fun z : SiteZ4 => |u1BulkFieldCorr 170 (dirPair01, 0) (dirPair01, z)|)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ v : U1BulkOSHilbert 170 hβPos,
      v ≠ 0 ∧ ⟪u1BulkOSVacuum 170 hβPos, v⟫_ℂ = 0 ∧
      v ∈ osHamiltonianDomain (D₀ := u1OSKernelData 170 hβPos) ∧
      0 ≤ osStepEnergy (D₀ := u1OSKernelData 170 hβPos) v ∧
      osStepEnergy (D₀ := u1OSKernelData 170 hβPos) v < ε) := by
  have hM := u1_d4_villain_no_mass_gap_master (β := 170) le_rfl
  exact ⟨hM.1.1, hM.1.2.1, hM.2.2.2.1, hM.2.2.2.2.2.2⟩

/-- Non-vacuous concrete witness at coupling `β = 250`. -/
theorem u1_d4_villain_no_mass_gap_witness_250 :
    let hβPos : (0 : ℝ) < 250 := by norm_num
    0 < u1BulkFieldCorr 250 (dirPair01, 0) (dirPair01, 0) ∧
    u1BulkOSFieldVec 250 hβPos (dirPair01, 0) (le_refl 0) ≠ 0 ∧
    (¬ Summable (fun z : SiteZ4 => |u1BulkFieldCorr 250 (dirPair01, 0) (dirPair01, z)|)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ v : U1BulkOSHilbert 250 hβPos,
      v ≠ 0 ∧ ⟪u1BulkOSVacuum 250 hβPos, v⟫_ℂ = 0 ∧
      v ∈ osHamiltonianDomain (D₀ := u1OSKernelData 250 hβPos) ∧
      0 ≤ osStepEnergy (D₀ := u1OSKernelData 250 hβPos) v ∧
      osStepEnergy (D₀ := u1OSKernelData 250 hβPos) v < ε) := by
  have hM := u1_d4_villain_no_mass_gap_master (β := 250) (by norm_num)
  exact ⟨hM.1.1, hM.1.2.1, hM.2.2.2.1, hM.2.2.2.2.2.2⟩

end
end SymmetryPhysics.LatticeGauge.U1NoMassGap
