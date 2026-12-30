/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDOSHilbert
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDOSPositivity
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.HilbertComplexification
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.SemigroupAnalyticCont
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.MassGapSpectralBridge

/-!
# Continuum Half-Dirichlet `φ⁴₂` Real-Time Evolution & Mass-Gap Spectral Bridge

Establishes complex-time analytic continuation, Minkowski time-evolution unitaries, and the
mass-gap / unique-vacuum spectral bridge for the infinite-volume continuum Half-Dirichlet `φ⁴₂`
Schwinger functions `dirHDInfSchwinger` (parameterized explicitly throughout by
`hMB : DirichletHDMonotoneAndBounded m hm lam hlam`):

1. **Complexified OS Hilbert Space, Holomorphic Semigroup `T_z`, and `e^{-i t H}`
   (`DirHDOSHilbertC`, `dirHDTransferHolC`, `dirHDTimeUnitaryC`, `dirHDSpacetimeUnitaryC`):**
   complexifies `DirHDOSHilbert`, plugs into `SelfAdjointContractionSemigroup`
   (`SemigroupAnalyticCont`) to obtain norm-holomorphic `T_z` on `{z : ℂ | 0 < z.re}`, strongly
   continuous Minkowski boundary unitary group `e^{-i t H}` (`t ∈ ℝ`) fixing `Ω_ℂ` and commuting
   with `U_a^ℂ`, and 2D Minkowski spacetime translations `W(t, a) = e^{-i t H} U_a^ℂ`.
2. **Complex-Time Correlations at Fixed Real Spatial Shift (`dirHDTimeCorr`,
   `dirHDComplexTimeCorr`):**
   proves holomorphy on `{Re z > 0}` / `{Im ζ < 0}`, uniform bound `‖u_P‖ · ‖u_Q‖`, exact
   agreement with `dirHDInfOSBilinFun` on positive Euclidean time `t > 0`, Wick rotation, and
   Minkowski boundary-value convergence to `⟪u_P, e^{-i t H} u_Q⟫_ℂ` on `z = i t`.
3. **Mass-Gap Spectral Bridge & Unique Vacuum (`dirHDTransferCLM_gap_of_connected_decay`,
   `dirHDTransferCLM_fixed_iff_vacuum_of_gap`):**
   applies `semigroup_norm_le_of_inner_exp_decay` (`MassGapSpectralBridge`) so any exponential
   clustering `|B(P, τ_t P) - ⟨P⟩²| ≤ C_P e^{-μ t}` (`μ > 0`) yields the prefactor-free spectral
   mass gap `‖T_t u‖ ≤ e^{-μ t} ‖u‖` on `(ℝ ∙ Ω)ᗮ` and unique vacuum `T_t u = u ↔ u ∈ ℝ ∙ Ω`.
4. **Non-Trivial Two-Time Witness, OS-Hilbert `U₄` Bridge, and Master Theorem
   (`dirHD_os_hilbert_nontrivial_two_time_witness`, `dirHD_os_hilbert_u4_bridge`,
   `dirHD_os_realtime_master`):**
   explicit positive-time shifted bump witness with `mkC P₂ ≠ 0`, `0 < (⟪Ω_ℂ, mkC P₂⟫_ℂ).re`,
   and `0 < (⟪mkC P₂, e^{-i t H} mkC P₂⟫_ℂ).re` near `t = 0`. Note that unconditional strict
   non-Gaussianity `U₄ < 0` on `dirHDInfSchwinger` for `lam > 0` requires Dirichlet Schwinger–Dyson
   and Half-Dirichlet uniform moment bounds and is not proved in this file; `dirHD_os_hilbert_u4_bridge`
   provides the OS-Hilbert exclusion bridge conditional on a `U₄ < 0` witness, complementing the
   exact `lam = 0` Gaussian baseline `dirHDInfSchwinger_free_u4_eq_zero`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

/-! ### 1. Complexified OS Hilbert Space, Holomorphic `T_z`, and Minkowski `e^{-i t H}` -/

/-- Complexified physical OS Hilbert space `DirHDOSHilbert ⊗_ℝ ℂ` (under `hMB`). -/
abbrev DirHDOSHilbertC (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) :=
  HilbertComplexification (DirHDOSHilbert m hm lam hlam hMB)

/-- Canonical embedding `PosPolyR2 → DirHDOSHilbertC`. -/
def dirHDOSMkC (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (P : PosPolyR2) :
    DirHDOSHilbertC m hm lam hlam hMB :=
  HilbertComplexification.ofReal (dirHDOSMk m hm lam hlam hMB P)

/-- Complexified physical vacuum `Ω_ℂ ∈ DirHDOSHilbertC`. -/
def dirHDOSVacuumC (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) : DirHDOSHilbertC m hm lam hlam hMB :=
  dirHDOSMkC m hm lam hlam hMB posPolyOne

theorem dirHDOSMkC_inner {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (P Q : PosPolyR2) :
    ⟪dirHDOSMkC m hm lam hlam hMB P, dirHDOSMkC m hm lam hlam hMB Q⟫_ℂ =
      (dirHDInfOSBilinFun m hm lam hlam P Q : ℂ) := by
  rw [dirHDOSMkC, dirHDOSMkC, HilbertComplexification.inner_ofReal_ofReal, dirHDOSMk_inner]

theorem dirHDOSVacuumC_norm {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) :
    ‖dirHDOSVacuumC m hm lam hlam hMB‖ = 1 := by
  rw [dirHDOSVacuumC, dirHDOSMkC, LinearIsometry.norm_map, ← dirHDOSVacuum, dirHDOSVacuum_norm]

/-- Complexified spatial translation CLM `U_a^ℂ` on `DirHDOSHilbertC`. -/
def dirHDSpaceCLMC (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (a : ℝ) :
    DirHDOSHilbertC m hm lam hlam hMB →L[ℂ] DirHDOSHilbertC m hm lam hlam hMB :=
  HilbertComplexification.complexifyCLM (dirHDSpaceCLM m hm lam hlam hMB a)

/-- Complexified spatial translation unitary group `U_a^ℂ : DirHDOSHilbertC ≃ₗᵢ[ℂ] DirHDOSHilbertC`. -/
def dirHDSpaceUnitaryC (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (a : ℝ) :
    DirHDOSHilbertC m hm lam hlam hMB ≃ₗᵢ[ℂ] DirHDOSHilbertC m hm lam hlam hMB where
  toLinearEquiv :=
    { toLinearMap := (dirHDSpaceCLMC m hm lam hlam hMB a).toLinearMap
      invFun := dirHDSpaceCLMC m hm lam hlam hMB (-a)
      left_inv := fun u => by
        change dirHDSpaceCLMC m hm lam hlam hMB (-a) (dirHDSpaceCLMC m hm lam hlam hMB a u) = u
        rw [← ContinuousLinearMap.comp_apply, dirHDSpaceCLMC, dirHDSpaceCLMC,
          ← HilbertComplexification.complexifyCLM_comp, ← dirHDSpaceCLM_add, neg_add_cancel,
          dirHDSpaceCLM_zero, HilbertComplexification.complexifyCLM_id]; rfl
      right_inv := fun u => by
        change dirHDSpaceCLMC m hm lam hlam hMB a (dirHDSpaceCLMC m hm lam hlam hMB (-a) u) = u
        rw [← ContinuousLinearMap.comp_apply, dirHDSpaceCLMC, dirHDSpaceCLMC,
          ← HilbertComplexification.complexifyCLM_comp, ← dirHDSpaceCLM_add, add_neg_cancel,
          dirHDSpaceCLM_zero, HilbertComplexification.complexifyCLM_id]; rfl }
  norm_map' := HilbertComplexification.complexifyCLM_norm_of_isometry _ (dirHDSpaceCLM_norm hMB a)

theorem dirHDSpaceUnitaryC_strong_continuous {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (u : DirHDOSHilbertC m hm lam hlam hMB) :
    Continuous (fun a : ℝ => dirHDSpaceUnitaryC m hm lam hlam hMB a u) :=
  HilbertComplexification.complexifyCLM_continuous_apply (dirHDSpaceCLM m hm lam hlam hMB)
    (dirHDSpaceCLM_strong_continuous hMB) u

/-- Strongly continuous self-adjoint contraction transfer semigroup on `DirHDOSHilbertC` (under `hMB`). -/
def dirHDTransferSemigroupC (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) :
    SelfAdjointContractionSemigroup (DirHDOSHilbertC m hm lam hlam hMB) where
  op t ht := HilbertComplexification.complexifyCLM (dirHDTransferCLM m hm lam hlam hMB t ht)
  op_zero := by rw [dirHDTransferCLM_zero, HilbertComplexification.complexifyCLM_id]; rfl
  op_add hs ht := by rw [dirHDTransferCLM_add, HilbertComplexification.complexifyCLM_comp]
  op_selfAdjoint ht := HilbertComplexification.complexifyCLM_isSelfAdjoint _ (dirHDTransferCLM_symm hMB ht)
  op_norm_le ht := (HilbertComplexification.complexifyCLM_opNorm_le _).trans (dirHDTransferCLM_opNorm_le hMB ht)
  op_strongContinuous u := HilbertComplexification.complexifyCLM_continuous_apply
    (fun t : {t : ℝ // 0 ≤ t} => dirHDTransferCLM m hm lam hlam hMB t.1 t.2)
    (dirHDTransferCLM_strong_continuous hMB) u

/-- Holomorphic contraction semigroup `T_z` on `{z : ℂ | 0 < z.re}` (under `hMB`). -/
def dirHDTransferHolC (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (z : ℂ) :
    DirHDOSHilbertC m hm lam hlam hMB →L[ℂ] DirHDOSHilbertC m hm lam hlam hMB :=
  (dirHDTransferSemigroupC m hm lam hlam hMB).holOp z

/-- Minkowski time-evolution unitary group `e^{-i t H}` (`t ∈ ℝ`) on `DirHDOSHilbertC` (under `hMB`). -/
def dirHDTimeUnitaryC (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (t : ℝ) :
    DirHDOSHilbertC m hm lam hlam hMB ≃ₗᵢ[ℂ] DirHDOSHilbertC m hm lam hlam hMB :=
  (dirHDTransferSemigroupC m hm lam hlam hMB).unitaryOp t

/-- Closed right half-plane contraction semigroup `T_z = T_{Re z} ∘ e^{-i Im(z) H}` on `{Re z ≥ 0}`. -/
def dirHDTransferClosedC (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (z : ℂ) (hz : 0 ≤ z.re) :
    DirHDOSHilbertC m hm lam hlam hMB →L[ℂ] DirHDOSHilbertC m hm lam hlam hMB :=
  (dirHDTransferSemigroupC m hm lam hlam hMB).closedOp z hz

private lemma dirHDTransferSemigroupC_vacuum {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (t : ℝ) (ht : 0 ≤ t) :
    (dirHDTransferSemigroupC m hm lam hlam hMB).op t ht (dirHDOSVacuumC m hm lam hlam hMB) =
      dirHDOSVacuumC m hm lam hlam hMB := by
  change HilbertComplexification.complexifyCLM (dirHDTransferCLM m hm lam hlam hMB t ht)
    (HilbertComplexification.ofReal (dirHDOSVacuum m hm lam hlam hMB)) = _
  rw [HilbertComplexification.complexifyCLM_ofReal, dirHDTransferCLM_vacuum]; rfl

private lemma dirHDTransferSemigroupC_comm_space {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (a t : ℝ) (ht : 0 ≤ t)
    (u : DirHDOSHilbertC m hm lam hlam hMB) :
    (dirHDTransferSemigroupC m hm lam hlam hMB).op t ht (dirHDSpaceCLMC m hm lam hlam hMB a u) =
      dirHDSpaceCLMC m hm lam hlam hMB a ((dirHDTransferSemigroupC m hm lam hlam hMB).op t ht u) := by
  ext <;> exact dirHDTransferCLM_comm_spaceUnitary hMB a ht _

theorem dirHDTransferHolC_differentiableOn {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) :
    DifferentiableOn ℂ (dirHDTransferHolC m hm lam hlam hMB) {z : ℂ | 0 < z.re} :=
  (dirHDTransferSemigroupC m hm lam hlam hMB).holOp_differentiableOn

theorem dirHDTransferHolC_norm_le {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) {z : ℂ} (hz : 0 < z.re) :
    ‖dirHDTransferHolC m hm lam hlam hMB z‖ ≤ 1 :=
  (dirHDTransferSemigroupC m hm lam hlam hMB).holOp_norm_le hz

theorem dirHDTransferHolC_vacuum {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) {z : ℂ} (hz : 0 < z.re) :
    dirHDTransferHolC m hm lam hlam hMB z (dirHDOSVacuumC m hm lam hlam hMB) =
      dirHDOSVacuumC m hm lam hlam hMB :=
  (dirHDTransferSemigroupC m hm lam hlam hMB).holOp_fixed (dirHDTransferSemigroupC_vacuum hMB) hz

theorem dirHDTimeUnitaryC_vacuum {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (t : ℝ) :
    dirHDTimeUnitaryC m hm lam hlam hMB t (dirHDOSVacuumC m hm lam hlam hMB) =
      dirHDOSVacuumC m hm lam hlam hMB :=
  (dirHDTransferSemigroupC m hm lam hlam hMB).unitaryOp_fixed (dirHDTransferSemigroupC_vacuum hMB) t

theorem dirHDTimeUnitaryC_comm_space {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (t a : ℝ) (u : DirHDOSHilbertC m hm lam hlam hMB) :
    dirHDTimeUnitaryC m hm lam hlam hMB t (dirHDSpaceUnitaryC m hm lam hlam hMB a u) =
      dirHDSpaceUnitaryC m hm lam hlam hMB a (dirHDTimeUnitaryC m hm lam hlam hMB t u) :=
  (dirHDTransferSemigroupC m hm lam hlam hMB).unitaryOp_comm (dirHDTransferSemigroupC_comm_space hMB a) t u

theorem dirHDTimeUnitaryC_strong_continuous {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (u : DirHDOSHilbertC m hm lam hlam hMB) :
    Continuous (fun t : ℝ => dirHDTimeUnitaryC m hm lam hlam hMB t u) :=
  (dirHDTransferSemigroupC m hm lam hlam hMB).unitaryOp_strongContinuous u

/-- 2D Minkowski spacetime translation unitary group `W(t, a) = e^{-i t H} U_a^ℂ` (under `hMB`). -/
def dirHDSpacetimeUnitaryC (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (t a : ℝ) :
    DirHDOSHilbertC m hm lam hlam hMB ≃ₗᵢ[ℂ] DirHDOSHilbertC m hm lam hlam hMB :=
  (dirHDSpaceUnitaryC m hm lam hlam hMB a).trans (dirHDTimeUnitaryC m hm lam hlam hMB t)

theorem dirHDSpacetimeUnitaryC_add {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (t₁ a₁ t₂ a₂ : ℝ)
    (u : DirHDOSHilbertC m hm lam hlam hMB) :
    dirHDSpacetimeUnitaryC m hm lam hlam hMB (t₁ + t₂) (a₁ + a₂) u =
      dirHDSpacetimeUnitaryC m hm lam hlam hMB t₁ a₁
        (dirHDSpacetimeUnitaryC m hm lam hlam hMB t₂ a₂ u) := by
  simp only [dirHDSpacetimeUnitaryC, LinearIsometryEquiv.trans_apply]
  have hsp : dirHDSpaceUnitaryC m hm lam hlam hMB (a₁ + a₂) u =
      dirHDSpaceUnitaryC m hm lam hlam hMB a₁ (dirHDSpaceUnitaryC m hm lam hlam hMB a₂ u) := by
    change dirHDSpaceCLMC m hm lam hlam hMB (a₁ + a₂) u =
      dirHDSpaceCLMC m hm lam hlam hMB a₁ (dirHDSpaceCLMC m hm lam hlam hMB a₂ u)
    rw [← ContinuousLinearMap.comp_apply, dirHDSpaceCLMC, dirHDSpaceCLMC, dirHDSpaceCLMC,
      ← HilbertComplexification.complexifyCLM_comp, dirHDSpaceCLM_add]
  rw [hsp]
  change (dirHDTransferSemigroupC m hm lam hlam hMB).unitaryOp (t₁ + t₂) _ = _
  rw [(dirHDTransferSemigroupC m hm lam hlam hMB).unitaryOp_add]
  change dirHDTimeUnitaryC m hm lam hlam hMB t₁ (dirHDTimeUnitaryC m hm lam hlam hMB t₂
      (dirHDSpaceUnitaryC m hm lam hlam hMB a₁ (dirHDSpaceUnitaryC m hm lam hlam hMB a₂ u))) = _
  rw [dirHDTimeUnitaryC_comm_space hMB t₂ a₁]

/-! ### 2. Complex-Time Correlations at Fixed Real Spatial Shift -/

/-- Analytic Euclidean-to-Minkowski time correlation `z ↦ ⟪u_P, T_z u_Q⟫_ℂ` on `{Re z > 0}`. -/
def dirHDTimeCorr (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (P Q : PosPolyR2) (z : ℂ) : ℂ :=
  ⟪dirHDOSMkC m hm lam hlam hMB P, dirHDTransferHolC m hm lam hlam hMB z (dirHDOSMkC m hm lam hlam hMB Q)⟫_ℂ

/-- Complex-time correlation `W(ζ, a) = ⟪u_P, T_{i ζ} U_a u_Q⟫_ℂ` on `{ζ : ℂ | ζ.im < 0}`. -/
def dirHDComplexTimeCorr (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (P Q : PosPolyR2) (ζ : ℂ) (a : ℝ) : ℂ :=
  ⟪dirHDOSMkC m hm lam hlam hMB P,
    dirHDTransferHolC m hm lam hlam hMB (Complex.I * ζ)
      (dirHDSpaceUnitaryC m hm lam hlam hMB a (dirHDOSMkC m hm lam hlam hMB Q))⟫_ℂ

theorem dirHDTimeCorr_holomorphic {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (P Q : PosPolyR2) :
    DifferentiableOn ℂ (dirHDTimeCorr m hm lam hlam hMB P Q) {z : ℂ | 0 < z.re} := fun z hz => by
  have h1 : DifferentiableAt ℂ (fun w => dirHDTransferHolC m hm lam hlam hMB w (dirHDOSMkC m hm lam hlam hMB Q)) z :=
    ((dirHDTransferSemigroupC m hm lam hlam hMB).holOp_hasDerivAt hz).differentiableAt.clm_apply (differentiableAt_const _)
  exact ((innerSL ℂ (dirHDOSMkC m hm lam hlam hMB P)).differentiableAt.comp z h1).differentiableWithinAt

theorem dirHDTimeCorr_norm_le {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (P Q : PosPolyR2) {z : ℂ} (hz : 0 < z.re) :
    ‖dirHDTimeCorr m hm lam hlam hMB P Q z‖ ≤
      ‖dirHDOSMkC m hm lam hlam hMB P‖ * ‖dirHDOSMkC m hm lam hlam hMB Q‖ := by
  calc ‖dirHDTimeCorr m hm lam hlam hMB P Q z‖
      ≤ ‖dirHDOSMkC m hm lam hlam hMB P‖ * ‖dirHDTransferHolC m hm lam hlam hMB z (dirHDOSMkC m hm lam hlam hMB Q)‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖dirHDOSMkC m hm lam hlam hMB P‖ * (‖dirHDTransferHolC m hm lam hlam hMB z‖ * ‖dirHDOSMkC m hm lam hlam hMB Q‖) :=
        mul_le_mul_of_nonneg_left ((dirHDTransferHolC m hm lam hlam hMB z).le_opNorm _) (norm_nonneg _)
    _ ≤ ‖dirHDOSMkC m hm lam hlam hMB P‖ * (1 * ‖dirHDOSMkC m hm lam hlam hMB Q‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (dirHDTransferHolC_norm_le hMB hz) (norm_nonneg _)) (norm_nonneg _)
    _ = ‖dirHDOSMkC m hm lam hlam hMB P‖ * ‖dirHDOSMkC m hm lam hlam hMB Q‖ := by rw [one_mul]

theorem dirHDTimeCorr_eq_euclidean {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (P Q : PosPolyR2) {t : ℝ} (ht : 0 < t) :
    dirHDTimeCorr m hm lam hlam hMB P Q (t : ℂ) =
      (dirHDInfOSBilinFun m hm lam hlam P (posPolyTimeShift t ht.le Q) : ℂ) := by
  unfold dirHDTimeCorr dirHDTransferHolC
  rw [(dirHDTransferSemigroupC m hm lam hlam hMB).holOp_ofReal ht]
  change ⟪dirHDOSMkC m hm lam hlam hMB P,
    HilbertComplexification.complexifyCLM (dirHDTransferCLM m hm lam hlam hMB t ht.le)
      (HilbertComplexification.ofReal (dirHDOSMk m hm lam hlam hMB Q))⟫_ℂ = _
  rw [HilbertComplexification.complexifyCLM_ofReal, dirHDTransferCLM_mk, ← dirHDOSMkC, dirHDOSMkC_inner]

theorem dirHDTimeCorr_tendsto_minkowski {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (P Q : PosPolyR2) (t : ℝ) :
    Tendsto (dirHDTimeCorr m hm lam hlam hMB P Q) (𝓝[{z : ℂ | 0 < z.re}] (Complex.I * (t : ℂ)))
      (𝓝 ⟪dirHDOSMkC m hm lam hlam hMB P, dirHDTimeUnitaryC m hm lam hlam hMB t (dirHDOSMkC m hm lam hlam hMB Q)⟫_ℂ) :=
  ((innerSL ℂ (dirHDOSMkC m hm lam hlam hMB P)).continuous.tendsto _).comp
    ((dirHDTransferSemigroupC m hm lam hlam hMB).holOp_tendsto_unitaryOp t (dirHDOSMkC m hm lam hlam hMB Q))

theorem dirHDTimeCorr_tendsto_minkowski_radial {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (P Q : PosPolyR2) (t : ℝ) :
    Tendsto (fun σ : ℝ => dirHDTimeCorr m hm lam hlam hMB P Q ((σ : ℂ) + Complex.I * (t : ℂ)))
      (𝓝[>] (0 : ℝ))
      (𝓝 ⟪dirHDOSMkC m hm lam hlam hMB P, dirHDTimeUnitaryC m hm lam hlam hMB t (dirHDOSMkC m hm lam hlam hMB Q)⟫_ℂ) :=
  ((innerSL ℂ (dirHDOSMkC m hm lam hlam hMB P)).continuous.tendsto _).comp
    ((dirHDTransferSemigroupC m hm lam hlam hMB).holOp_tendsto_unitaryOp_radial t (dirHDOSMkC m hm lam hlam hMB Q))

theorem dirHDComplexTimeCorr_holomorphic {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (P Q : PosPolyR2) (a : ℝ) :
    DifferentiableOn ℂ (fun ζ => dirHDComplexTimeCorr m hm lam hlam hMB P Q ζ a) {ζ : ℂ | ζ.im < 0} := fun ζ hζ => by
  have hre : 0 < (Complex.I * ζ).re := by simp; exact hζ
  have h1 : DifferentiableAt ℂ (fun w => dirHDTransferHolC m hm lam hlam hMB w
      (dirHDSpaceUnitaryC m hm lam hlam hMB a (dirHDOSMkC m hm lam hlam hMB Q))) (Complex.I * ζ) :=
    ((dirHDTransferSemigroupC m hm lam hlam hMB).holOp_hasDerivAt hre).differentiableAt.clm_apply (differentiableAt_const _)
  exact ((innerSL ℂ (dirHDOSMkC m hm lam hlam hMB P)).differentiableAt.comp ζ
    (h1.comp ζ ((differentiableAt_const _).mul differentiableAt_id))).differentiableWithinAt

theorem dirHDComplexTimeCorr_wick_rotation {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (P Q : PosPolyR2) {τ : ℝ} (hτ : 0 < τ) (a : ℝ) :
    dirHDComplexTimeCorr m hm lam hlam hMB P Q (-Complex.I * (τ : ℂ)) a =
      (dirHDInfOSBilinFun m hm lam hlam P (posPolyTimeShift τ hτ.le (posPolySpaceShift a Q)) : ℂ) := by
  unfold dirHDComplexTimeCorr dirHDTransferHolC
  have hmul : Complex.I * (-Complex.I * (τ : ℂ)) = (τ : ℂ) := by
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  rw [hmul, (dirHDTransferSemigroupC m hm lam hlam hMB).holOp_ofReal hτ]
  change ⟪dirHDOSMkC m hm lam hlam hMB P,
    HilbertComplexification.complexifyCLM (dirHDTransferCLM m hm lam hlam hMB τ hτ.le)
      (HilbertComplexification.complexifyCLM (dirHDSpaceCLM m hm lam hlam hMB a)
        (HilbertComplexification.ofReal (dirHDOSMk m hm lam hlam hMB Q)))⟫_ℂ = _
  rw [HilbertComplexification.complexifyCLM_ofReal, dirHDSpaceCLM_mk,
    HilbertComplexification.complexifyCLM_ofReal, dirHDTransferCLM_mk, ← dirHDOSMkC, dirHDOSMkC_inner]

/-! ### 3. Mass-Gap Spectral Bridge & Unique Vacuum on `DirHDOSHilbert` -/

/-- Vacuum expectation `⟨P⟩ = B(1, P)` of a positive-time polynomial `P : PosPolyR2` on `dirHDInfSchwinger`. -/
def dirHDVacuumExp (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam) (P : PosPolyR2) : ℝ :=
  dirHDInfOSBilinFun m hm lam hlam posPolyOne P

/-- Centered positive-time polynomial `P - ⟨P⟩ · 1`, whose OS image lies in `(ℝ ∙ Ω)ᗮ`. -/
def dirHDPosPolyCenter (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam) (P : PosPolyR2) : PosPolyR2 :=
  P - dirHDVacuumExp m hm lam hlam P • posPolyOne

theorem dirHDOSMk_center {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (P : PosPolyR2) :
    dirHDOSMk m hm lam hlam hMB (dirHDPosPolyCenter m hm lam hlam P) =
      dirHDOSMk m hm lam hlam hMB P -
        ⟪dirHDOSVacuum m hm lam hlam hMB, dirHDOSMk m hm lam hlam hMB P⟫_ℝ • dirHDOSVacuum m hm lam hlam hMB := by
  rw [dirHDPosPolyCenter, map_sub, map_smul, dirHDOSVacuum, dirHDOSMk_inner]; rfl

theorem dirHDTransferCLM_nonneg {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) {t : ℝ} (ht : 0 ≤ t)
    (u : DirHDOSHilbert m hm lam hlam hMB) :
    0 ≤ ⟪u, dirHDTransferCLM m hm lam hlam hMB t ht u⟫_ℝ := by
  have heq := semigroup_norm_sq_eq_inner_double (dirHDTransferCLM m hm lam hlam hMB)
    (fun _ hs => dirHDTransferCLM_symm hMB hs) (fun _ _ hs₁ hs₂ => dirHDTransferCLM_add hMB hs₁ hs₂)
    (s := t / 2) (by linarith) u
  have hT : dirHDTransferCLM m hm lam hlam hMB (2 * (t / 2)) (by positivity) =
      dirHDTransferCLM m hm lam hlam hMB t ht := by congr 1; ring
  rw [hT] at heq; rw [← heq]; exact sq_nonneg _

theorem dirHDTransferCLM_inner_center {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) {t : ℝ} (ht : 0 ≤ t) (P : PosPolyR2) :
    ⟪dirHDOSMk m hm lam hlam hMB (dirHDPosPolyCenter m hm lam hlam P),
      dirHDTransferCLM m hm lam hlam hMB t ht
        (dirHDOSMk m hm lam hlam hMB (dirHDPosPolyCenter m hm lam hlam P))⟫_ℝ =
      dirHDInfOSBilinFun m hm lam hlam P (posPolyTimeShift t ht P) -
        (dirHDVacuumExp m hm lam hlam P) ^ 2 := by
  set Ω := dirHDOSVacuum m hm lam hlam hMB
  set v := dirHDOSMk m hm lam hlam hMB P
  set T := dirHDTransferCLM m hm lam hlam hMB t ht
  have hΩnorm : ⟪Ω, Ω⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, dirHDOSVacuum_norm]; norm_num
  have hTΩ : T Ω = Ω := dirHDTransferCLM_vacuum hMB ht
  have hΩTv : ⟪Ω, T v⟫_ℝ = ⟪Ω, v⟫_ℝ := by rw [← dirHDTransferCLM_symm hMB ht, hTΩ]
  have hvΩ : ⟪v, Ω⟫_ℝ = ⟪Ω, v⟫_ℝ := real_inner_comm _ _
  have hB : ⟪v, T v⟫_ℝ = dirHDInfOSBilinFun m hm lam hlam P (posPolyTimeShift t ht P) := by
    dsimp only [v, T]; rw [dirHDTransferCLM_mk, dirHDOSMk_inner]
  have hvac : dirHDVacuumExp m hm lam hlam P = ⟪Ω, v⟫_ℝ := by rw [dirHDVacuumExp, ← dirHDOSMk_inner hMB]; rfl
  rw [dirHDOSMk_center, map_sub, map_smul, hTΩ, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hΩnorm, hΩTv, hvΩ, hB, hvac]; ring

/-- **Prefactor-Free Mass-Gap Spectral Bridge on `DirHDOSHilbert` (under `hMB`):**
exponential clustering `|B(P, τ_t P) - ⟨P⟩²| ≤ C_P e^{-μ t}` (`μ > 0`) on positive-time
polynomials implies `‖T_t u‖ ≤ e^{-μ t} ‖u‖` for EVERY `u ∈ (ℝ ∙ Ω)ᗮ` and `t ≥ 0`. -/
theorem dirHDTransferCLM_gap_of_connected_decay {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) {μ : ℝ} (_hμ : 0 < μ)
    (hdecay : ∀ P : PosPolyR2, ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 ≤ t),
      |dirHDInfOSBilinFun m hm lam hlam P (posPolyTimeShift t ht P) -
        (dirHDVacuumExp m hm lam hlam P) ^ 2| ≤ C * Real.exp (-μ * t)) :
    ∀ (t : ℝ) (ht : 0 ≤ t) (u : DirHDOSHilbert m hm lam hlam hMB),
      u ∈ (ℝ ∙ dirHDOSVacuum m hm lam hlam hMB)ᗮ →
      ‖dirHDTransferCLM m hm lam hlam hMB t ht u‖ ≤ Real.exp (-μ * t) * ‖u‖ := by
  intro t ht u hu
  let Ω := dirHDOSVacuum m hm lam hlam hMB
  let projPerp : DirHDOSHilbert m hm lam hlam hMB → DirHDOSHilbert m hm lam hlam hMB :=
    fun w => w - ⟪Ω, w⟫_ℝ • Ω
  have hproj_cont : Continuous projPerp := by
    have hinner : Continuous (fun w : DirHDOSHilbert m hm lam hlam hMB => ⟪Ω, w⟫_ℝ) :=
      continuous_const.inner continuous_id
    exact continuous_id.sub (hinner.smul continuous_const)
  have hclosed : IsClosed {w : DirHDOSHilbert m hm lam hlam hMB |
      ‖dirHDTransferCLM m hm lam hlam hMB t ht (projPerp w)‖ ≤ Real.exp (-μ * t) * ‖projPerp w‖} :=
    isClosed_le ((dirHDTransferCLM m hm lam hlam hMB t ht).continuous.comp hproj_cont).norm
      (continuous_const.mul hproj_cont.norm)
  have hdense : ∀ w : DirHDOSHilbert m hm lam hlam hMB,
      ‖dirHDTransferCLM m hm lam hlam hMB t ht (projPerp w)‖ ≤ Real.exp (-μ * t) * ‖projPerp w‖ := fun w => by
    refine (dirHDOSMk_denseRange hMB).induction_on w hclosed fun P => ?_
    rw [show projPerp (dirHDOSMk m hm lam hlam hMB P) =
      dirHDOSMk m hm lam hlam hMB (dirHDPosPolyCenter m hm lam hlam P) from (dirHDOSMk_center hMB P).symm]
    obtain ⟨C, hC, hdecP⟩ := hdecay P
    exact semigroup_norm_le_of_inner_exp_decay (dirHDTransferCLM m hm lam hlam hMB)
      (fun _ hs => dirHDTransferCLM_symm hMB hs) (fun _ _ hs₁ hs₂ => dirHDTransferCLM_add hMB hs₁ hs₂)
      hC (fun s hs => by simpa only [dirHDTransferCLM_inner_center hMB hs P] using hdecP s hs) ht
  have h0 : ⟪Ω, u⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hu
  have hproju : projPerp u = u := by simp [projPerp, h0]
  simpa [hproju] using hdense u

/-- **Unique Vacuum Corollary on `DirHDOSHilbert` (under `hMB`):**
under a mass gap `μ > 0` on `(ℝ ∙ Ω)ᗮ`, `T_t u = u` (`t > 0`) iff `u ∈ ℝ ∙ Ω`. -/
theorem dirHDTransferCLM_fixed_iff_vacuum_of_gap {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) {μ : ℝ} (hμ : 0 < μ)
    (hgap : ∀ (t : ℝ) (ht : 0 ≤ t) (v : DirHDOSHilbert m hm lam hlam hMB),
      v ∈ (ℝ ∙ dirHDOSVacuum m hm lam hlam hMB)ᗮ →
      ‖dirHDTransferCLM m hm lam hlam hMB t ht v‖ ≤ Real.exp (-μ * t) * ‖v‖)
    {t : ℝ} (ht : 0 < t) (u : DirHDOSHilbert m hm lam hlam hMB) :
    dirHDTransferCLM m hm lam hlam hMB t ht.le u = u ↔ u ∈ ℝ ∙ dirHDOSVacuum m hm lam hlam hMB := by
  constructor
  · intro hfix
    let c : ℝ := ⟪dirHDOSVacuum m hm lam hlam hMB, u⟫_ℝ
    let v : DirHDOSHilbert m hm lam hlam hMB := u - c • dirHDOSVacuum m hm lam hlam hMB
    have hv_perp : v ∈ (ℝ ∙ dirHDOSVacuum m hm lam hlam hMB)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]; dsimp only [v, c]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, dirHDOSVacuum_norm]; ring
    have hv_fix : dirHDTransferCLM m hm lam hlam hMB t ht.le v = v := by
      dsimp only [v]; rw [map_sub, map_smul, hfix, dirHDTransferCLM_vacuum hMB ht.le]
    have hbd : ‖v‖ ≤ Real.exp (-μ * t) * ‖v‖ := by simpa [hv_fix] using hgap t ht.le v hv_perp
    have hexp_lt : Real.exp (-μ * t) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by nlinarith)
    have hu_eq : u = c • dirHDOSVacuum m hm lam hlam hMB :=
      sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg v]))
    rw [hu_eq]; exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
  · intro hmem; rcases Submodule.mem_span_singleton.mp hmem with ⟨c, rfl⟩
    rw [map_smul, dirHDTransferCLM_vacuum hMB ht.le]

/-! ### 4. Concrete Witnesses, OS-Hilbert `U₄` Bridge, and Master Theorem -/

/-- **Non-Trivial Excited-State & Separated Two-Time Positivity Witness on `DirHDOSHilbertC`:**
under `hMB : DirichletHDMonotoneAndBounded m hm lam hlam`, constructs an explicit positive-time
shifted bump polynomial `P₂` with `mkC P₂ ≠ 0`, `0 < (⟪Ω_ℂ, mkC P₂⟫_ℂ).re`, and strictly positive
two-time Minkowski correlation `0 < (⟪mkC P₂, e^{-i t H} mkC P₂⟫_ℂ).re` for `|t| < δ`. -/
theorem dirHD_os_hilbert_nontrivial_two_time_witness {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) :
    ∃ P₂ : PosPolyR2,
      dirHDOSMkC m hm lam hlam hMB P₂ ≠ 0 ∧
      0 < ‖dirHDOSMkC m hm lam hlam hMB P₂‖ ∧
      0 < (⟪dirHDOSVacuumC m hm lam hlam hMB, dirHDOSMkC m hm lam hlam hMB P₂⟫_ℂ).re ∧
      ∃ δ > 0, ∀ t : ℝ, |t| < δ →
        0 < (⟪dirHDOSMkC m hm lam hlam hMB P₂,
          dirHDTimeUnitaryC m hm lam hlam hMB t (dirHDOSMkC m hm lam hlam hMB P₂)⟫_ℂ).re := by
  let f₀ : TestFnR2 := (TestFnR2.smoothBumpR2 1).translate (3, 0)
  have hf₀_posSupp : ∀ x : ℝ × ℝ, x.1 ≤ 0 → f₀.toFun x = 0 := fun x hx => by
    simp only [f₀, TestFnR2.translate_toFun]
    exact TestFnR2.smoothBumpR2_supportedIn 1 (x.1 - 3, x.2 - 0) (Or.inl (by norm_num; linarith))
  have hf₀_nn : ∀ x : ℝ × ℝ, 0 ≤ f₀.toFun x := fun x => TestFnR2.smoothBumpR2_nonneg 1 _
  have hf₀_ne : ∃ x : ℝ × ℝ, f₀.toFun x ≠ 0 := ⟨(3, 0), by
    simp only [f₀, TestFnR2.translate_toFun, sub_self]
    rw [TestFnR2.smoothBumpR2_eq_one 1 (by simp) (by simp)]; exact one_ne_zero⟩
  let fp : PosTestFnR2 := ⟨f₀, hf₀_posSupp⟩
  let P₂ : PosPolyR2 := Finsupp.single [fp, fp] 1
  have hS2_eq : dirHDInfOSBilinFun m hm lam hlam posPolyOne P₂ =
      dirHDInfSchwinger m hm lam hlam 2 ![f₀, f₀] := by
    simp only [dirHDInfOSBilinFun, posPolyOne, P₂, Finsupp.sum_single_index, zero_mul, one_mul, dirHDInfListSchwinger]
    congr 1; funext i; fin_cases i <;> rfl
  have hS2_pos : 0 < dirHDInfSchwinger m hm lam hlam 2 ![f₀, f₀] :=
    dirHDInfSchwinger2_pos_of_nonneg hMB hf₀_nn hf₀_ne
  have hnorm_pos : 0 < ‖dirHDOSMkC m hm lam hlam hMB P₂‖ := by
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (dirHDOSVacuumC m hm lam hlam hMB) (dirHDOSMkC m hm lam hlam hMB P₂)
    rw [dirHDOSVacuumC_norm, one_mul, dirHDOSVacuumC, dirHDOSMkC_inner, hS2_eq,
      Complex.norm_real, Real.norm_of_nonneg hS2_pos.le] at hcs
    linarith
  have hcont : Continuous (fun t : ℝ => (⟪dirHDOSMkC m hm lam hlam hMB P₂,
      dirHDTimeUnitaryC m hm lam hlam hMB t (dirHDOSMkC m hm lam hlam hMB P₂)⟫_ℂ).re) :=
    Complex.continuous_re.comp ((innerSL ℂ (dirHDOSMkC m hm lam hlam hMB P₂)).continuous.comp
      (dirHDTimeUnitaryC_strong_continuous hMB (dirHDOSMkC m hm lam hlam hMB P₂)))
  have h0_pos : 0 < (⟪dirHDOSMkC m hm lam hlam hMB P₂,
      dirHDTimeUnitaryC m hm lam hlam hMB 0 (dirHDOSMkC m hm lam hlam hMB P₂)⟫_ℂ).re := by
    have hU0 : dirHDTimeUnitaryC m hm lam hlam hMB 0 (dirHDOSMkC m hm lam hlam hMB P₂) =
        dirHDOSMkC m hm lam hlam hMB P₂ :=
      (dirHDTransferSemigroupC m hm lam hlam hMB).unitaryOp_zero _
    rw [hU0, inner_self_eq_norm_sq_to_K]
    change 0 < (((‖dirHDOSMkC m hm lam hlam hMB P₂‖ : ℝ) : ℂ) ^ 2).re
    rw [← Complex.ofReal_pow, Complex.ofReal_re]; exact sq_pos_of_pos hnorm_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hcont.continuousAt.eventually (Ioi_mem_nhds h0_pos))
  refine ⟨P₂, norm_pos_iff.mp hnorm_pos, hnorm_pos, ?_, δ, hδ_pos, fun t ht => hδ (by simpa [Real.dist_eq] using ht)⟩
  rw [dirHDOSVacuumC, dirHDOSMkC_inner, hS2_eq]; simpa using hS2_pos

/-- **OS-Hilbert Connected 4-Point Non-Gaussianity Bridge (conditional on `hu4`):**
under `hMB`, any positive-time test function `h : PosTestFnR2` with `U₄(h, h, h, h) < 0` on
`dirHDInfSchwinger` yields explicit `P₂, P₄ : PosPolyR2` witnessing connected 4-point negativity
on `DirHDOSHilbertC` and excluding every Gaussian covariance `G`. -/
theorem dirHD_os_hilbert_u4_bridge {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) {h : PosTestFnR2}
    (hu4 : dirHDInfSchwinger m hm lam hlam 4 ![h.fn, h.fn, h.fn, h.fn] -
      3 * (dirHDInfSchwinger m hm lam hlam 2 ![h.fn, h.fn]) ^ 2 < 0) :
    (∃ P₂ P₄ : PosPolyR2,
      (⟪dirHDOSVacuumC m hm lam hlam hMB, dirHDOSMkC m hm lam hlam hMB P₄⟫_ℂ -
        3 * (⟪dirHDOSVacuumC m hm lam hlam hMB, dirHDOSMkC m hm lam hlam hMB P₂⟫_ℂ) ^ 2).re < 0) ∧
    (∀ G : TestFnR2 → TestFnR2 → ℝ,
      ¬ ((∀ f g : TestFnR2, dirHDInfSchwinger m hm lam hlam 2 ![f, g] = G f g) ∧
         (∀ f : TestFnR2, dirHDInfSchwinger m hm lam hlam 4 ![f, f, f, f] = 3 * (G f f) ^ 2))) := by
  let P₂ : PosPolyR2 := Finsupp.single [h, h] 1
  let P₄ : PosPolyR2 := Finsupp.single [h, h, h, h] 1
  have h2 : dirHDInfOSBilinFun m hm lam hlam posPolyOne P₂ = dirHDInfSchwinger m hm lam hlam 2 ![h.fn, h.fn] := by
    simp only [dirHDInfOSBilinFun, posPolyOne, P₂, Finsupp.sum_single_index, zero_mul, one_mul, dirHDInfListSchwinger]
    congr 1; funext i; fin_cases i <;> rfl
  have h4 : dirHDInfOSBilinFun m hm lam hlam posPolyOne P₄ = dirHDInfSchwinger m hm lam hlam 4 ![h.fn, h.fn, h.fn, h.fn] := by
    simp only [dirHDInfOSBilinFun, posPolyOne, P₄, Finsupp.sum_single_index, zero_mul, one_mul, dirHDInfListSchwinger]
    congr 1; funext i; fin_cases i <;> rfl
  refine ⟨⟨P₂, P₄, ?_⟩, dirHDInf_not_gaussian_of_u4_neg hu4⟩
  rw [dirHDOSVacuumC, dirHDOSMkC_inner, dirHDOSMkC_inner, h4, h2,
    show ((dirHDInfSchwinger m hm lam hlam 4 ![h.fn, h.fn, h.fn, h.fn] : ℂ) -
        3 * (dirHDInfSchwinger m hm lam hlam 2 ![h.fn, h.fn] : ℂ) ^ 2) =
      ((dirHDInfSchwinger m hm lam hlam 4 ![h.fn, h.fn, h.fn, h.fn] -
        3 * (dirHDInfSchwinger m hm lam hlam 2 ![h.fn, h.fn]) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re]
  exact hu4

/-- **Master Theorem (`dirHD_os_realtime_master`):**
under `hMB : DirichletHDMonotoneAndBounded m hm lam hlam`, packages for `dirHDInfSchwinger`:
1. Exact `ISO(2) = ℝ² ⋊ SO(2)` invariance and OS Hilbert space with strongly continuous `T_t`, `U_a`;
2. Complex-time holomorphic contraction semigroup `T_z` (`Re z > 0`) and real-time unitary group
   `e^{-i t H}` fixing `Ω_ℂ` and commuting with `U_a^ℂ`;
3. Holomorphic complex-time correlations matching Euclidean `dirHDInfOSBilinFun` on `t > 0` and
   converging to `⟪u_P, e^{-i t H} u_Q⟫_ℂ` on `z = i t`;
4. Mass-gap spectral bridge and unique vacuum from exponential connected clustering;
5. Strict 2-point positivity for every nonzero nonnegative `f : TestFnR2` and a non-trivial
   separated two-time witness on `DirHDOSHilbertC`. -/
theorem dirHD_os_realtime_master {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) :
    -- (1) Exact ISO(2) invariance & strong continuity of T_t and U_a on DirHDOSHilbert
    (∀ (θ : ℝ) (a : ℝ × ℝ) (n : ℕ) (f : Fin n → TestFnR2),
      dirHDInfSchwinger m hm lam hlam n (fun i => (f i).euclidAct θ a) =
        dirHDInfSchwinger m hm lam hlam n f) ∧
    (∀ u : DirHDOSHilbert m hm lam hlam hMB,
      Continuous (fun t : {t : ℝ // 0 ≤ t} => dirHDTransferCLM m hm lam hlam hMB t.1 t.2 u) ∧
      Continuous (fun a : ℝ => dirHDSpaceCLM m hm lam hlam hMB a u)) ∧
    -- (2) Holomorphic T_z on {Re z > 0} and boundary Minkowski unitary group e^{-i t H}
    (DifferentiableOn ℂ (dirHDTransferHolC m hm lam hlam hMB) {z : ℂ | 0 < z.re} ∧
     (∀ {z : ℂ}, 0 < z.re → ‖dirHDTransferHolC m hm lam hlam hMB z‖ ≤ 1) ∧
     (∀ u : DirHDOSHilbertC m hm lam hlam hMB, Continuous (fun t : ℝ => dirHDTimeUnitaryC m hm lam hlam hMB t u)) ∧
     (∀ t : ℝ, dirHDTimeUnitaryC m hm lam hlam hMB t (dirHDOSVacuumC m hm lam hlam hMB) =
       dirHDOSVacuumC m hm lam hlam hMB) ∧
     (∀ t a u, dirHDTimeUnitaryC m hm lam hlam hMB t (dirHDSpaceUnitaryC m hm lam hlam hMB a u) =
       dirHDSpaceUnitaryC m hm lam hlam hMB a (dirHDTimeUnitaryC m hm lam hlam hMB t u))) ∧
    -- (3) Complex-time correlations on {Re z > 0} with Euclidean match and Minkowski boundary values
    (∀ P Q : PosPolyR2,
      DifferentiableOn ℂ (dirHDTimeCorr m hm lam hlam hMB P Q) {z : ℂ | 0 < z.re} ∧
      (∀ {z : ℂ}, 0 < z.re → ‖dirHDTimeCorr m hm lam hlam hMB P Q z‖ ≤
        ‖dirHDOSMkC m hm lam hlam hMB P‖ * ‖dirHDOSMkC m hm lam hlam hMB Q‖) ∧
      (∀ {t : ℝ} (ht : 0 < t), dirHDTimeCorr m hm lam hlam hMB P Q (t : ℂ) =
        (dirHDInfOSBilinFun m hm lam hlam P (posPolyTimeShift t ht.le Q) : ℂ)) ∧
      (∀ t : ℝ, Tendsto (dirHDTimeCorr m hm lam hlam hMB P Q)
        (𝓝[{z : ℂ | 0 < z.re}] (Complex.I * (t : ℂ)))
        (𝓝 ⟪dirHDOSMkC m hm lam hlam hMB P,
          dirHDTimeUnitaryC m hm lam hlam hMB t (dirHDOSMkC m hm lam hlam hMB Q)⟫_ℂ))) ∧
    -- (4) Mass-gap spectral bridge and unique vacuum from exponential clustering
    (∀ {μ : ℝ}, 0 < μ →
      (∀ P : PosPolyR2, ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 ≤ t),
        |dirHDInfOSBilinFun m hm lam hlam P (posPolyTimeShift t ht P) -
          (dirHDVacuumExp m hm lam hlam P) ^ 2| ≤ C * Real.exp (-μ * t)) →
      (∀ (t : ℝ) (ht : 0 ≤ t) (u : DirHDOSHilbert m hm lam hlam hMB),
        u ∈ (ℝ ∙ dirHDOSVacuum m hm lam hlam hMB)ᗮ →
        ‖dirHDTransferCLM m hm lam hlam hMB t ht u‖ ≤ Real.exp (-μ * t) * ‖u‖) ∧
      (∀ (t : ℝ) (ht : 0 < t) (u : DirHDOSHilbert m hm lam hlam hMB),
        dirHDTransferCLM m hm lam hlam hMB t ht.le u = u ↔ u ∈ ℝ ∙ dirHDOSVacuum m hm lam hlam hMB)) ∧
    -- (5) Strict 2-point positivity and non-trivial two-time witness on DirHDOSHilbertC
    (∀ f : TestFnR2, (∀ x, 0 ≤ f.toFun x) → (∃ x, f.toFun x ≠ 0) →
      0 < dirHDInfSchwinger m hm lam hlam 2 ![f, f]) ∧
    (∃ P₂ : PosPolyR2, dirHDOSMkC m hm lam hlam hMB P₂ ≠ 0 ∧
      0 < (⟪dirHDOSVacuumC m hm lam hlam hMB, dirHDOSMkC m hm lam hlam hMB P₂⟫_ℂ).re ∧
      ∃ δ > 0, ∀ t : ℝ, |t| < δ →
        0 < (⟪dirHDOSMkC m hm lam hlam hMB P₂,
          dirHDTimeUnitaryC m hm lam hlam hMB t (dirHDOSMkC m hm lam hlam hMB P₂)⟫_ℂ).re) := by
  refine ⟨fun θ a n f => dirHDInfSchwinger_euclidAct hMB θ a n f,
    fun u => ⟨dirHDTransferCLM_strong_continuous hMB u, dirHDSpaceCLM_strong_continuous hMB u⟩,
    ⟨dirHDTransferHolC_differentiableOn hMB, fun hz => dirHDTransferHolC_norm_le hMB hz,
     dirHDTimeUnitaryC_strong_continuous hMB, dirHDTimeUnitaryC_vacuum hMB, dirHDTimeUnitaryC_comm_space hMB⟩,
    fun P Q => ⟨dirHDTimeCorr_holomorphic hMB P Q, fun hz => dirHDTimeCorr_norm_le hMB P Q hz,
     fun ht => dirHDTimeCorr_eq_euclidean hMB P Q ht, dirHDTimeCorr_tendsto_minkowski hMB P Q⟩,
    fun hμ hdec =>
      let hgap := dirHDTransferCLM_gap_of_connected_decay hMB hμ hdec
      ⟨hgap, fun _ ht u => dirHDTransferCLM_fixed_iff_vacuum_of_gap hMB hμ hgap ht u⟩,
    fun _ hnn hne => dirHDInfSchwinger2_pos_of_nonneg hMB hnn hne, ?_⟩
  obtain ⟨P₂, hne, _, hpos, htwo⟩ := dirHD_os_hilbert_nontrivial_two_time_witness hMB
  exact ⟨P₂, hne, hpos, htwo⟩

end

end SymmetryPhysics.QFT2D.Phi42D
