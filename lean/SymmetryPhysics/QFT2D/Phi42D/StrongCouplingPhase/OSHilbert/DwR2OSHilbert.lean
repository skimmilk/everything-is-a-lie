/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.OSHilbert.DwR2OSPositivity

/-!
# Infinite-Volume `ℝ²` Double-Well `φ⁴₂` OS Hilbert Space, Symmetries, and `ℤ₂` Parity Unitary

Constructs the Osterwalder–Schrader physical Hilbert space `DwR2OSHilbert m hm lam hlam σ hσ`
for the `ℤ₂`-symmetric periodic continuum double-well `φ⁴₂` limit `dwR2SchwingerSym`:

1. **Physical Hilbert Space & Vacuum (`DwR2OSHilbert`, `dwR2OSMk`, `dwR2OSVacuum`):**
   complete real Hilbert space with dense polynomial range and unit vacuum `‖Ω₀‖ = 1`.
2. **Spatial Translation Unitary Group (`dwR2SpaceUnitary`):** 1-parameter group of linear
   isometry equivalences `U_a : DwR2OSHilbert ≃ₗᵢ[ℝ] DwR2OSHilbert` fixing `Ω₀`.
3. **Self-Adjoint Contraction Transfer Semigroup (`dwR2TransferCLM`):** `T_t` (`t ≥ 0`) with
   `‖T_t‖ ≤ 1`, symmetry, positive semidefiniteness `0 ≤ ⟪u, T_t u⟫_ℝ`, semigroup law
   `T_0 = 1`, `T_{s+t} = T_s ∘ T_t`, `T_t Ω₀ = Ω₀`, and `[T_t, U_a] = 0`.
4. **Unitary `ℤ₂` Field-Flip Parity Involution (`dwR2ParityUnitary`):** self-adjoint linear
   isometry equivalence `Π : DwR2OSHilbert ≃ₗᵢ[ℝ] DwR2OSHilbert` with `Π² = 1`, `Π Ω₀ = Ω₀`,
   `[Π, U_a] = 0`, `[Π, T_t] = 0`, and `Π (Φ(f) Ω₀) = -Φ(f) Ω₀`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D
open SymmetryPhysics.LatticeGauge

open scoped Real ENNReal NNReal BigOperators InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. OS Pre-Hilbert Space, Complete Hilbert Space, and Vacuum -/

/-- Pre-Hilbert OS quotient space for the symmetric infinite-volume `ℝ²` double-well `φ⁴₂` state. -/
abbrev DwR2OSPreHilbert (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) :=
  OSPreHilbert (dwR2OSBilinForm m hm lam hlam σ hσ).toMathlibBilinForm
    (dwR2OSBilinForm m hm lam hlam σ hσ).toMathlibBilinForm_isSymm
    (dwR2OSBilinForm m hm lam hlam σ hσ).toMathlibBilinForm_pos

/-- Complete physical OS Hilbert space for the symmetric infinite-volume `ℝ²` double-well `φ⁴₂` state. -/
abbrev DwR2OSHilbert (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) :=
  UniformSpace.Completion (DwR2OSPreHilbert m hm lam hlam σ hσ)

/-- Canonical pre-Hilbert quotient map `PosPolyR2 →ₗ[ℝ] DwR2OSPreHilbert`. -/
def dwR2OSPreMk (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) :
    PosPolyR2 →ₗ[ℝ] DwR2OSPreHilbert m hm lam hlam σ hσ :=
  osPreHilbertMk (dwR2OSBilinForm m hm lam hlam σ hσ).toMathlibBilinForm
    (dwR2OSBilinForm m hm lam hlam σ hσ).toMathlibBilinForm_isSymm
    (dwR2OSBilinForm m hm lam hlam σ hσ).toMathlibBilinForm_pos

/-- Canonical embedding `PosPolyR2 →ₗ[ℝ] DwR2OSHilbert` with dense range. -/
def dwR2OSMk (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) :
    PosPolyR2 →ₗ[ℝ] DwR2OSHilbert m hm lam hlam σ hσ :=
  (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ)
    (E := DwR2OSPreHilbert m hm lam hlam σ hσ)).toLinearMap.comp
    (dwR2OSPreMk m hm lam hlam σ hσ)

theorem dwR2OSMk_coe (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (P : PosPolyR2) :
    dwR2OSMk m hm lam hlam σ hσ P =
      (dwR2OSPreMk m hm lam hlam σ hσ P : DwR2OSHilbert m hm lam hlam σ hσ) := rfl

theorem dwR2OSMk_inner (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (P Q : PosPolyR2) :
    ⟪dwR2OSMk m hm lam hlam σ hσ P, dwR2OSMk m hm lam hlam σ hσ Q⟫_ℝ =
      dwR2OSBilinFun m hm lam hlam σ hσ P Q := by
  rw [dwR2OSMk_coe, dwR2OSMk_coe, UniformSpace.Completion.inner_coe]; rfl

theorem dwR2OSMk_norm_sq (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (P : PosPolyR2) :
    ‖dwR2OSMk m hm lam hlam σ hσ P‖ ^ 2 = dwR2OSBilinFun m hm lam hlam σ hσ P P := by
  rw [← real_inner_self_eq_norm_sq, dwR2OSMk_inner]

theorem dwR2OSMk_denseRange (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) :
    DenseRange (dwR2OSMk m hm lam hlam σ hσ) :=
  UniformSpace.Completion.denseRange_coe.comp
    (osPreHilbertMk_surjective _ _ _).denseRange (UniformSpace.Completion.continuous_coe _)

/-- Symmetric physical vacuum vector `Ω₀ ∈ DwR2OSHilbert` (image of `1 = posPolyOne`). -/
def dwR2OSVacuum (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) :
    DwR2OSHilbert m hm lam hlam σ hσ :=
  dwR2OSMk m hm lam hlam σ hσ posPolyOne

theorem dwR2OSVacuum_norm (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) :
    ‖dwR2OSVacuum m hm lam hlam σ hσ‖ = 1 := by
  have hsq : ‖dwR2OSVacuum m hm lam hlam σ hσ‖ ^ 2 = 1 := by
    rw [dwR2OSVacuum, dwR2OSMk_norm_sq, dwR2OSBilinFun_one]
  nlinarith [norm_nonneg (dwR2OSVacuum m hm lam hlam σ hσ)]

theorem dwR2OSVacuum_ne_zero (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) :
    dwR2OSVacuum m hm lam hlam σ hσ ≠ 0 := by
  intro h0; have h1 := dwR2OSVacuum_norm m hm lam hlam σ hσ; rw [h0, norm_zero] at h1; norm_num at h1

/-- Vacuum expectation `⟨P⟩ = B(1, P)` of a positive-time polynomial `P : PosPolyR2`. -/
def dwR2VacuumExp (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (P : PosPolyR2) : ℝ :=
  dwR2OSBilinFun m hm lam hlam σ hσ posPolyOne P

theorem dwR2VacuumExp_eq_inner (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (P : PosPolyR2) :
    dwR2VacuumExp m hm lam hlam σ hσ P =
      ⟪dwR2OSVacuum m hm lam hlam σ hσ, dwR2OSMk m hm lam hlam σ hσ P⟫_ℝ := by
  rw [dwR2OSVacuum, dwR2OSMk_inner]; rfl

/-! ### 2. Spatial Translation Unitary Group `U_a` -/

private def dwR2SpacePreCLM (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (a : ℝ) :
    DwR2OSPreHilbert m hm lam hlam σ hσ →L[ℝ] DwR2OSPreHilbert m hm lam hlam σ hσ :=
  osTransferCLM (dwR2OSBilinForm m hm lam hlam σ hσ).toMathlibBilinForm
    (dwR2OSBilinForm m hm lam hlam σ hσ).toMathlibBilinForm_isSymm
    (dwR2OSBilinForm m hm lam hlam σ hσ).toMathlibBilinForm_pos
    (posPolySpaceShift a) 1 zero_le_one
    (fun P => by
      rw [one_pow, one_mul]
      exact (dwR2OSBilinFun_spaceShift m hm lam hlam σ hσ a P P).le)

/-- Spatial translation continuous linear map `U_a` on `DwR2OSHilbert`. -/
def dwR2SpaceCLM (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (a : ℝ) :
    DwR2OSHilbert m hm lam hlam σ hσ →L[ℝ] DwR2OSHilbert m hm lam hlam σ hσ :=
  ((UniformSpace.Completion.toComplL (𝕜 := ℝ)).comp
    (dwR2SpacePreCLM m hm lam hlam σ hσ a)).extend
    (UniformSpace.Completion.toComplL (𝕜 := ℝ))

theorem dwR2SpaceCLM_coe (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (a : ℝ)
    (u : DwR2OSPreHilbert m hm lam hlam σ hσ) :
    dwR2SpaceCLM m hm lam hlam σ hσ a (u : DwR2OSHilbert m hm lam hlam σ hσ) =
      (dwR2SpacePreCLM m hm lam hlam σ hσ a u : DwR2OSHilbert m hm lam hlam σ hσ) :=
  ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) u

theorem dwR2SpaceCLM_mk (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (a : ℝ) (P : PosPolyR2) :
    dwR2SpaceCLM m hm lam hlam σ hσ a (dwR2OSMk m hm lam hlam σ hσ P) =
      dwR2OSMk m hm lam hlam σ hσ (posPolySpaceShift a P) :=
  dwR2SpaceCLM_coe m hm lam hlam σ hσ a (dwR2OSPreMk m hm lam hlam σ hσ P)

theorem dwR2SpaceCLM_norm (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (a : ℝ)
    (u : DwR2OSHilbert m hm lam hlam σ hσ) :
    ‖dwR2SpaceCLM m hm lam hlam σ hσ a u‖ = ‖u‖ := by
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq (dwR2SpaceCLM m hm lam hlam σ hσ a).continuous.norm continuous_norm) fun x => ?_
  rcases osPreHilbertMk_surjective _ _ _ x with ⟨P, rfl⟩
  change ‖dwR2SpaceCLM m hm lam hlam σ hσ a (dwR2OSMk m hm lam hlam σ hσ P)‖ =
    ‖dwR2OSMk m hm lam hlam σ hσ P‖
  rw [dwR2SpaceCLM_mk]
  have hsq : ‖dwR2OSMk m hm lam hlam σ hσ (posPolySpaceShift a P)‖ ^ 2 =
      ‖dwR2OSMk m hm lam hlam σ hσ P‖ ^ 2 := by
    rw [dwR2OSMk_norm_sq, dwR2OSMk_norm_sq]
    exact dwR2OSBilinFun_spaceShift m hm lam hlam σ hσ a P P
  nlinarith [norm_nonneg (dwR2OSMk m hm lam hlam σ hσ (posPolySpaceShift a P)),
    norm_nonneg (dwR2OSMk m hm lam hlam σ hσ P)]

theorem dwR2SpaceCLM_zero (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) :
    dwR2SpaceCLM m hm lam hlam σ hσ 0 =
      ContinuousLinearMap.id ℝ (DwR2OSHilbert m hm lam hlam σ hσ) := by
  ext u
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq (dwR2SpaceCLM m hm lam hlam σ hσ 0).continuous continuous_id) fun x => ?_
  rcases osPreHilbertMk_surjective _ _ _ x with ⟨P, rfl⟩
  change dwR2SpaceCLM m hm lam hlam σ hσ 0 (dwR2OSMk m hm lam hlam σ hσ P) =
    dwR2OSMk m hm lam hlam σ hσ P
  rw [dwR2SpaceCLM_mk, posPolySpaceShift_zero, LinearMap.id_apply]

theorem dwR2SpaceCLM_add (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (a b : ℝ) :
    dwR2SpaceCLM m hm lam hlam σ hσ (a + b) =
      (dwR2SpaceCLM m hm lam hlam σ hσ a).comp (dwR2SpaceCLM m hm lam hlam σ hσ b) := by
  ext u
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq (dwR2SpaceCLM m hm lam hlam σ hσ (a + b)).continuous
      ((dwR2SpaceCLM m hm lam hlam σ hσ a).comp (dwR2SpaceCLM m hm lam hlam σ hσ b)).continuous) fun x => ?_
  rcases osPreHilbertMk_surjective _ _ _ x with ⟨P, rfl⟩
  change dwR2SpaceCLM m hm lam hlam σ hσ (a + b) (dwR2OSMk m hm lam hlam σ hσ P) =
    dwR2SpaceCLM m hm lam hlam σ hσ a (dwR2SpaceCLM m hm lam hlam σ hσ b (dwR2OSMk m hm lam hlam σ hσ P))
  rw [dwR2SpaceCLM_mk, dwR2SpaceCLM_mk, dwR2SpaceCLM_mk, posPolySpaceShift_add, LinearMap.comp_apply]

/-- Spatial translation unitary group `U_a : DwR2OSHilbert ≃ₗᵢ[ℝ] DwR2OSHilbert`. -/
def dwR2SpaceUnitary (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (a : ℝ) :
    DwR2OSHilbert m hm lam hlam σ hσ ≃ₗᵢ[ℝ] DwR2OSHilbert m hm lam hlam σ hσ where
  toLinearEquiv :=
    { toLinearMap := (dwR2SpaceCLM m hm lam hlam σ hσ a).toLinearMap
      invFun := dwR2SpaceCLM m hm lam hlam σ hσ (-a)
      left_inv := fun u => by
        change dwR2SpaceCLM m hm lam hlam σ hσ (-a) (dwR2SpaceCLM m hm lam hlam σ hσ a u) = u
        rw [← ContinuousLinearMap.comp_apply, ← dwR2SpaceCLM_add, neg_add_cancel, dwR2SpaceCLM_zero]; rfl
      right_inv := fun u => by
        change dwR2SpaceCLM m hm lam hlam σ hσ a (dwR2SpaceCLM m hm lam hlam σ hσ (-a) u) = u
        rw [← ContinuousLinearMap.comp_apply, ← dwR2SpaceCLM_add, add_neg_cancel, dwR2SpaceCLM_zero]; rfl }
  norm_map' := dwR2SpaceCLM_norm m hm lam hlam σ hσ a

theorem dwR2SpaceUnitary_apply (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (a : ℝ) (u : DwR2OSHilbert m hm lam hlam σ hσ) :
    dwR2SpaceUnitary m hm lam hlam σ hσ a u = dwR2SpaceCLM m hm lam hlam σ hσ a u := rfl

theorem dwR2SpaceUnitary_zero (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (u : DwR2OSHilbert m hm lam hlam σ hσ) :
    dwR2SpaceUnitary m hm lam hlam σ hσ 0 u = u := by
  rw [dwR2SpaceUnitary_apply, dwR2SpaceCLM_zero]; rfl

theorem dwR2SpaceUnitary_add (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (a b : ℝ) (u : DwR2OSHilbert m hm lam hlam σ hσ) :
    dwR2SpaceUnitary m hm lam hlam σ hσ (a + b) u =
      dwR2SpaceUnitary m hm lam hlam σ hσ a (dwR2SpaceUnitary m hm lam hlam σ hσ b u) := by
  simp only [dwR2SpaceUnitary_apply, dwR2SpaceCLM_add, ContinuousLinearMap.comp_apply]

theorem dwR2SpaceUnitary_vacuum (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (a : ℝ) :
    dwR2SpaceUnitary m hm lam hlam σ hσ a (dwR2OSVacuum m hm lam hlam σ hσ) =
      dwR2OSVacuum m hm lam hlam σ hσ := by
  rw [dwR2SpaceUnitary_apply, dwR2OSVacuum, dwR2SpaceCLM_mk, posPolySpaceShift_one]

/-! ### 3. Self-Adjoint Contraction Transfer Semigroup `T_t` (`t ≥ 0`) -/

private def dwR2TransferPreCLM (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (t : ℝ) (ht : 0 ≤ t) :
    DwR2OSPreHilbert m hm lam hlam σ hσ →L[ℝ] DwR2OSPreHilbert m hm lam hlam σ hσ :=
  osTransferCLM (dwR2OSBilinForm m hm lam hlam σ hσ).toMathlibBilinForm
    (dwR2OSBilinForm m hm lam hlam σ hσ).toMathlibBilinForm_isSymm
    (dwR2OSBilinForm m hm lam hlam σ hσ).toMathlibBilinForm_pos
    (posPolyTimeShift t ht) 1 zero_le_one
    (fun P => by rw [one_pow, one_mul]; exact dwR2OSBilinForm_timeShift_contraction m hm lam hlam σ hσ ht P)

/-- Self-adjoint contraction transfer semigroup `T_t` (`t ≥ 0`) on `DwR2OSHilbert`. -/
def dwR2TransferCLM (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (t : ℝ) (ht : 0 ≤ t) :
    DwR2OSHilbert m hm lam hlam σ hσ →L[ℝ] DwR2OSHilbert m hm lam hlam σ hσ :=
  ((UniformSpace.Completion.toComplL (𝕜 := ℝ)).comp
    (dwR2TransferPreCLM m hm lam hlam σ hσ t ht)).extend
    (UniformSpace.Completion.toComplL (𝕜 := ℝ))

theorem dwR2TransferCLM_coe (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) {t : ℝ} (ht : 0 ≤ t)
    (u : DwR2OSPreHilbert m hm lam hlam σ hσ) :
    dwR2TransferCLM m hm lam hlam σ hσ t ht (u : DwR2OSHilbert m hm lam hlam σ hσ) =
      (dwR2TransferPreCLM m hm lam hlam σ hσ t ht u : DwR2OSHilbert m hm lam hlam σ hσ) :=
  ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) u

theorem dwR2TransferCLM_mk (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) {t : ℝ} (ht : 0 ≤ t) (P : PosPolyR2) :
    dwR2TransferCLM m hm lam hlam σ hσ t ht (dwR2OSMk m hm lam hlam σ hσ P) =
      dwR2OSMk m hm lam hlam σ hσ (posPolyTimeShift t ht P) :=
  dwR2TransferCLM_coe m hm lam hlam σ hσ ht (dwR2OSPreMk m hm lam hlam σ hσ P)

theorem dwR2TransferCLM_norm_le (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) {t : ℝ} (ht : 0 ≤ t)
    (u : DwR2OSHilbert m hm lam hlam σ hσ) :
    ‖dwR2TransferCLM m hm lam hlam σ hσ t ht u‖ ≤ ‖u‖ := by
  refine UniformSpace.Completion.induction_on u
    (isClosed_le (dwR2TransferCLM m hm lam hlam σ hσ t ht).continuous.norm continuous_norm) fun x => ?_
  rw [dwR2TransferCLM_coe, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
  have hle := osTransferLin_norm_le (dwR2OSBilinForm m hm lam hlam σ hσ).toMathlibBilinForm
    (dwR2OSBilinForm m hm lam hlam σ hσ).toMathlibBilinForm_isSymm
    (dwR2OSBilinForm m hm lam hlam σ hσ).toMathlibBilinForm_pos
    (posPolyTimeShift t ht) 1 zero_le_one
    (fun P => by rw [one_pow, one_mul]; exact dwR2OSBilinForm_timeShift_contraction m hm lam hlam σ hσ ht P) x
  simpa only [dwR2TransferPreCLM, osTransferCLM, LinearMap.mkContinuous_apply, one_mul] using hle

theorem dwR2TransferCLM_opNorm_le (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) {t : ℝ} (ht : 0 ≤ t) :
    ‖dwR2TransferCLM m hm lam hlam σ hσ t ht‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [one_mul]; exact dwR2TransferCLM_norm_le m hm lam hlam σ hσ ht u

theorem dwR2TransferCLM_symm (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) {t : ℝ} (ht : 0 ≤ t)
    (u v : DwR2OSHilbert m hm lam hlam σ hσ) :
    ⟪dwR2TransferCLM m hm lam hlam σ hσ t ht u, v⟫_ℝ =
      ⟪u, dwR2TransferCLM m hm lam hlam σ hσ t ht v⟫_ℝ := by
  refine UniformSpace.Completion.induction_on₂ u v
    (isClosed_eq (((dwR2TransferCLM m hm lam hlam σ hσ t ht).continuous.comp continuous_fst).inner continuous_snd)
      (continuous_fst.inner ((dwR2TransferCLM m hm lam hlam σ hσ t ht).continuous.comp continuous_snd)))
    fun x y => ?_
  rw [dwR2TransferCLM_coe, dwR2TransferCLM_coe, UniformSpace.Completion.inner_coe,
    UniformSpace.Completion.inner_coe]
  exact osTransferCLM_symm (dwR2OSBilinForm m hm lam hlam σ hσ).toMathlibBilinForm
    (dwR2OSBilinForm m hm lam hlam σ hσ).toMathlibBilinForm_isSymm
    (dwR2OSBilinForm m hm lam hlam σ hσ).toMathlibBilinForm_pos
    (posPolyTimeShift t ht) (dwR2OSBilinFun_timeShift_symm m hm lam hlam σ hσ ht) 1 zero_le_one _ x y

theorem dwR2TransferCLM_zero (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) :
    dwR2TransferCLM m hm lam hlam σ hσ 0 le_rfl =
      ContinuousLinearMap.id ℝ (DwR2OSHilbert m hm lam hlam σ hσ) := by
  ext u
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq (dwR2TransferCLM m hm lam hlam σ hσ 0 le_rfl).continuous continuous_id) fun x => ?_
  rcases osPreHilbertMk_surjective _ _ _ x with ⟨P, rfl⟩
  change dwR2TransferCLM m hm lam hlam σ hσ 0 le_rfl (dwR2OSMk m hm lam hlam σ hσ P) =
    dwR2OSMk m hm lam hlam σ hσ P
  rw [dwR2TransferCLM_mk, posPolyTimeShift_zero, LinearMap.id_apply]

theorem dwR2TransferCLM_add (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dwR2TransferCLM m hm lam hlam σ hσ (s + t) (add_nonneg hs ht) =
      (dwR2TransferCLM m hm lam hlam σ hσ s hs).comp (dwR2TransferCLM m hm lam hlam σ hσ t ht) := by
  ext u
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq (dwR2TransferCLM m hm lam hlam σ hσ (s + t) (add_nonneg hs ht)).continuous
      ((dwR2TransferCLM m hm lam hlam σ hσ s hs).comp
        (dwR2TransferCLM m hm lam hlam σ hσ t ht)).continuous) fun x => ?_
  rcases osPreHilbertMk_surjective _ _ _ x with ⟨P, rfl⟩
  change dwR2TransferCLM m hm lam hlam σ hσ (s + t) (add_nonneg hs ht) (dwR2OSMk m hm lam hlam σ hσ P) =
    dwR2TransferCLM m hm lam hlam σ hσ s hs (dwR2TransferCLM m hm lam hlam σ hσ t ht (dwR2OSMk m hm lam hlam σ hσ P))
  rw [dwR2TransferCLM_mk, dwR2TransferCLM_mk, dwR2TransferCLM_mk, posPolyTimeShift_add hs ht,
    LinearMap.comp_apply]

theorem dwR2TransferCLM_nonneg (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) {t : ℝ} (ht : 0 ≤ t)
    (u : DwR2OSHilbert m hm lam hlam σ hσ) :
    0 ≤ ⟪u, dwR2TransferCLM m hm lam hlam σ hσ t ht u⟫_ℝ := by
  have ht2 : 0 ≤ t / 2 := by linarith
  have hT : dwR2TransferCLM m hm lam hlam σ hσ t ht =
      (dwR2TransferCLM m hm lam hlam σ hσ (t / 2) ht2).comp
        (dwR2TransferCLM m hm lam hlam σ hσ (t / 2) ht2) := by
    have hadd := dwR2TransferCLM_add m hm lam hlam σ hσ ht2 ht2
    have hsum : t / 2 + t / 2 = t := add_halves t
    simpa only [hsum] using hadd
  rw [hT, ContinuousLinearMap.comp_apply, ← dwR2TransferCLM_symm m hm lam hlam σ hσ ht2,
    real_inner_self_eq_norm_sq]
  exact sq_nonneg _

theorem dwR2TransferCLM_vacuum (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) {t : ℝ} (ht : 0 ≤ t) :
    dwR2TransferCLM m hm lam hlam σ hσ t ht (dwR2OSVacuum m hm lam hlam σ hσ) =
      dwR2OSVacuum m hm lam hlam σ hσ := by
  rw [dwR2OSVacuum, dwR2TransferCLM_mk, posPolyTimeShift_one]

theorem dwR2TransferCLM_comm_spaceUnitary (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (a : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (u : DwR2OSHilbert m hm lam hlam σ hσ) :
    dwR2TransferCLM m hm lam hlam σ hσ t ht (dwR2SpaceUnitary m hm lam hlam σ hσ a u) =
      dwR2SpaceUnitary m hm lam hlam σ hσ a (dwR2TransferCLM m hm lam hlam σ hσ t ht u) := by
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq ((dwR2TransferCLM m hm lam hlam σ hσ t ht).continuous.comp
        (dwR2SpaceUnitary m hm lam hlam σ hσ a).continuous)
      ((dwR2SpaceUnitary m hm lam hlam σ hσ a).continuous.comp
        (dwR2TransferCLM m hm lam hlam σ hσ t ht).continuous)) fun x => ?_
  rcases osPreHilbertMk_surjective _ _ _ x with ⟨P, rfl⟩
  change dwR2TransferCLM m hm lam hlam σ hσ t ht (dwR2SpaceCLM m hm lam hlam σ hσ a (dwR2OSMk m hm lam hlam σ hσ P)) =
    dwR2SpaceCLM m hm lam hlam σ hσ a (dwR2TransferCLM m hm lam hlam σ hσ t ht (dwR2OSMk m hm lam hlam σ hσ P))
  rw [dwR2SpaceCLM_mk, dwR2TransferCLM_mk, dwR2TransferCLM_mk, dwR2SpaceCLM_mk,
    posPolyTimeShift_comm_spaceShift]

/-! ### 4. Unitary `ℤ₂` Field-Flip Parity Involution `Π` -/

private def dwR2ParityPreCLM (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) :
    DwR2OSPreHilbert m hm lam hlam σ hσ →L[ℝ] DwR2OSPreHilbert m hm lam hlam σ hσ :=
  osTransferCLM (dwR2OSBilinForm m hm lam hlam σ hσ).toMathlibBilinForm
    (dwR2OSBilinForm m hm lam hlam σ hσ).toMathlibBilinForm_isSymm
    (dwR2OSBilinForm m hm lam hlam σ hσ).toMathlibBilinForm_pos
    posPolyParity 1 zero_le_one
    (fun P => by
      rw [one_pow, one_mul]
      exact (dwR2OSBilinFun_parity_both m hm lam hlam σ hσ P P).le)

/-- `ℤ₂` field-flip parity continuous linear map on `DwR2OSHilbert`. -/
def dwR2ParityCLM (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) :
    DwR2OSHilbert m hm lam hlam σ hσ →L[ℝ] DwR2OSHilbert m hm lam hlam σ hσ :=
  ((UniformSpace.Completion.toComplL (𝕜 := ℝ)).comp
    (dwR2ParityPreCLM m hm lam hlam σ hσ)).extend
    (UniformSpace.Completion.toComplL (𝕜 := ℝ))

theorem dwR2ParityCLM_coe (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (u : DwR2OSPreHilbert m hm lam hlam σ hσ) :
    dwR2ParityCLM m hm lam hlam σ hσ (u : DwR2OSHilbert m hm lam hlam σ hσ) =
      (dwR2ParityPreCLM m hm lam hlam σ hσ u : DwR2OSHilbert m hm lam hlam σ hσ) :=
  ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) u

theorem dwR2ParityCLM_mk (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (P : PosPolyR2) :
    dwR2ParityCLM m hm lam hlam σ hσ (dwR2OSMk m hm lam hlam σ hσ P) =
      dwR2OSMk m hm lam hlam σ hσ (posPolyParity P) :=
  dwR2ParityCLM_coe m hm lam hlam σ hσ (dwR2OSPreMk m hm lam hlam σ hσ P)

theorem dwR2ParityCLM_norm (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (u : DwR2OSHilbert m hm lam hlam σ hσ) :
    ‖dwR2ParityCLM m hm lam hlam σ hσ u‖ = ‖u‖ := by
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq (dwR2ParityCLM m hm lam hlam σ hσ).continuous.norm continuous_norm) fun x => ?_
  rcases osPreHilbertMk_surjective _ _ _ x with ⟨P, rfl⟩
  change ‖dwR2ParityCLM m hm lam hlam σ hσ (dwR2OSMk m hm lam hlam σ hσ P)‖ =
    ‖dwR2OSMk m hm lam hlam σ hσ P‖
  rw [dwR2ParityCLM_mk]
  have hsq : ‖dwR2OSMk m hm lam hlam σ hσ (posPolyParity P)‖ ^ 2 =
      ‖dwR2OSMk m hm lam hlam σ hσ P‖ ^ 2 := by
    rw [dwR2OSMk_norm_sq, dwR2OSMk_norm_sq]
    exact dwR2OSBilinFun_parity_both m hm lam hlam σ hσ P P
  nlinarith [norm_nonneg (dwR2OSMk m hm lam hlam σ hσ (posPolyParity P)),
    norm_nonneg (dwR2OSMk m hm lam hlam σ hσ P)]

theorem dwR2ParityCLM_invol (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (u : DwR2OSHilbert m hm lam hlam σ hσ) :
    dwR2ParityCLM m hm lam hlam σ hσ (dwR2ParityCLM m hm lam hlam σ hσ u) = u := by
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq ((dwR2ParityCLM m hm lam hlam σ hσ).continuous.comp
      (dwR2ParityCLM m hm lam hlam σ hσ).continuous) continuous_id) fun x => ?_
  rcases osPreHilbertMk_surjective _ _ _ x with ⟨P, rfl⟩
  change dwR2ParityCLM m hm lam hlam σ hσ (dwR2ParityCLM m hm lam hlam σ hσ (dwR2OSMk m hm lam hlam σ hσ P)) =
    dwR2OSMk m hm lam hlam σ hσ P
  rw [dwR2ParityCLM_mk, dwR2ParityCLM_mk, posPolyParity_invol]

theorem dwR2ParityCLM_symm (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (u v : DwR2OSHilbert m hm lam hlam σ hσ) :
    ⟪dwR2ParityCLM m hm lam hlam σ hσ u, v⟫_ℝ =
      ⟪u, dwR2ParityCLM m hm lam hlam σ hσ v⟫_ℝ := by
  refine UniformSpace.Completion.induction_on₂ u v
    (isClosed_eq (((dwR2ParityCLM m hm lam hlam σ hσ).continuous.comp continuous_fst).inner continuous_snd)
      (continuous_fst.inner ((dwR2ParityCLM m hm lam hlam σ hσ).continuous.comp continuous_snd)))
    fun x y => ?_
  rw [dwR2ParityCLM_coe, dwR2ParityCLM_coe, UniformSpace.Completion.inner_coe,
    UniformSpace.Completion.inner_coe]
  exact osTransferCLM_symm (dwR2OSBilinForm m hm lam hlam σ hσ).toMathlibBilinForm
    (dwR2OSBilinForm m hm lam hlam σ hσ).toMathlibBilinForm_isSymm
    (dwR2OSBilinForm m hm lam hlam σ hσ).toMathlibBilinForm_pos
    posPolyParity (dwR2OSBilinFun_parity_symm m hm lam hlam σ hσ) 1 zero_le_one _ x y

/-- Unitary `ℤ₂` field-flip involution `Π : DwR2OSHilbert ≃ₗᵢ[ℝ] DwR2OSHilbert`. -/
def dwR2ParityUnitary (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) :
    DwR2OSHilbert m hm lam hlam σ hσ ≃ₗᵢ[ℝ] DwR2OSHilbert m hm lam hlam σ hσ where
  toLinearEquiv :=
    { toLinearMap := (dwR2ParityCLM m hm lam hlam σ hσ).toLinearMap
      invFun := dwR2ParityCLM m hm lam hlam σ hσ
      left_inv := dwR2ParityCLM_invol m hm lam hlam σ hσ
      right_inv := dwR2ParityCLM_invol m hm lam hlam σ hσ }
  norm_map' := dwR2ParityCLM_norm m hm lam hlam σ hσ

theorem dwR2ParityUnitary_apply (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (u : DwR2OSHilbert m hm lam hlam σ hσ) :
    dwR2ParityUnitary m hm lam hlam σ hσ u = dwR2ParityCLM m hm lam hlam σ hσ u := rfl

theorem dwR2ParityUnitary_invol (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (u : DwR2OSHilbert m hm lam hlam σ hσ) :
    dwR2ParityUnitary m hm lam hlam σ hσ (dwR2ParityUnitary m hm lam hlam σ hσ u) = u :=
  dwR2ParityCLM_invol m hm lam hlam σ hσ u

theorem dwR2ParityUnitary_vacuum (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) :
    dwR2ParityUnitary m hm lam hlam σ hσ (dwR2OSVacuum m hm lam hlam σ hσ) =
      dwR2OSVacuum m hm lam hlam σ hσ := by
  rw [dwR2ParityUnitary_apply, dwR2OSVacuum, dwR2ParityCLM_mk, posPolyParity_one]

theorem dwR2ParityUnitary_single_one (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (f : PosTestFnR2) :
    dwR2ParityUnitary m hm lam hlam σ hσ (dwR2OSMk m hm lam hlam σ hσ (Finsupp.single [f] 1)) =
      -dwR2OSMk m hm lam hlam σ hσ (Finsupp.single [f] 1) := by
  rw [dwR2ParityUnitary_apply, dwR2ParityCLM_mk, posPolyParity_single_one, map_neg]

theorem dwR2ParityUnitary_comm_spaceUnitary (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (a : ℝ) (u : DwR2OSHilbert m hm lam hlam σ hσ) :
    dwR2ParityUnitary m hm lam hlam σ hσ (dwR2SpaceUnitary m hm lam hlam σ hσ a u) =
      dwR2SpaceUnitary m hm lam hlam σ hσ a (dwR2ParityUnitary m hm lam hlam σ hσ u) := by
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq ((dwR2ParityUnitary m hm lam hlam σ hσ).continuous.comp
        (dwR2SpaceUnitary m hm lam hlam σ hσ a).continuous)
      ((dwR2SpaceUnitary m hm lam hlam σ hσ a).continuous.comp
        (dwR2ParityUnitary m hm lam hlam σ hσ).continuous)) fun x => ?_
  rcases osPreHilbertMk_surjective _ _ _ x with ⟨P, rfl⟩
  change dwR2ParityCLM m hm lam hlam σ hσ (dwR2SpaceCLM m hm lam hlam σ hσ a (dwR2OSMk m hm lam hlam σ hσ P)) =
    dwR2SpaceCLM m hm lam hlam σ hσ a (dwR2ParityCLM m hm lam hlam σ hσ (dwR2OSMk m hm lam hlam σ hσ P))
  rw [dwR2SpaceCLM_mk, dwR2ParityCLM_mk, dwR2ParityCLM_mk, dwR2SpaceCLM_mk,
    posPolyParity_comm_spaceShift]

theorem dwR2ParityUnitary_comm_transferCLM (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) {t : ℝ} (ht : 0 ≤ t)
    (u : DwR2OSHilbert m hm lam hlam σ hσ) :
    dwR2ParityUnitary m hm lam hlam σ hσ (dwR2TransferCLM m hm lam hlam σ hσ t ht u) =
      dwR2TransferCLM m hm lam hlam σ hσ t ht (dwR2ParityUnitary m hm lam hlam σ hσ u) := by
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq ((dwR2ParityUnitary m hm lam hlam σ hσ).continuous.comp
        (dwR2TransferCLM m hm lam hlam σ hσ t ht).continuous)
      ((dwR2TransferCLM m hm lam hlam σ hσ t ht).continuous.comp
        (dwR2ParityUnitary m hm lam hlam σ hσ).continuous)) fun x => ?_
  rcases osPreHilbertMk_surjective _ _ _ x with ⟨P, rfl⟩
  change dwR2ParityCLM m hm lam hlam σ hσ (dwR2TransferCLM m hm lam hlam σ hσ t ht (dwR2OSMk m hm lam hlam σ hσ P)) =
    dwR2TransferCLM m hm lam hlam σ hσ t ht (dwR2ParityCLM m hm lam hlam σ hσ (dwR2OSMk m hm lam hlam σ hσ P))
  rw [dwR2TransferCLM_mk, dwR2ParityCLM_mk, dwR2ParityCLM_mk, dwR2TransferCLM_mk,
    posPolyParity_comm_timeShift]

/-- Every `ℤ₂`-odd vector (`Π u = -u`) is automatically orthogonal to the `ℤ₂`-even vacuum `Ω₀`. -/
theorem dwR2OSVacuum_inner_odd_eq_zero (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) {u : DwR2OSHilbert m hm lam hlam σ hσ}
    (hodd : dwR2ParityUnitary m hm lam hlam σ hσ u = -u) :
    ⟪dwR2OSVacuum m hm lam hlam σ hσ, u⟫_ℝ = 0 := by
  have h1 : ⟪dwR2OSVacuum m hm lam hlam σ hσ, u⟫_ℝ =
      ⟪dwR2ParityCLM m hm lam hlam σ hσ (dwR2OSVacuum m hm lam hlam σ hσ), u⟫_ℝ := by
    rw [← dwR2ParityUnitary_apply, dwR2ParityUnitary_vacuum]
  rw [dwR2ParityCLM_symm, ← dwR2ParityUnitary_apply, hodd, inner_neg_right] at h1
  linarith

end

end SymmetryPhysics.QFT2D.Phi42D
