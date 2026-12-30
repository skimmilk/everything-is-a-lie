/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDOSContraction
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.R2OSStrongContinuity

/-!
# Continuum Half-Dirichlet `φ⁴₂` OS Hilbert Space, Contraction Semigroup, and Strong Continuity

Constructs the Osterwalder–Schrader physical Hilbert space `DirHDOSHilbert`, spatial translation
unitary group `dirHDSpaceUnitary`, and strongly continuous self-adjoint contraction transfer
semigroup `dirHDTransferCLM` for `dirHDInfSchwinger` (parameterized explicitly by
`hMB : DirichletHDMonotoneAndBounded m hm lam hlam`):

1. **Complete OS Hilbert Space, Vacuum, `U_a`, and `T_t` (`DirHDOSHilbert`, `dirHDOSMk`,
   `dirHDOSVacuum`, `dirHDSpaceCLM`, `dirHDSpaceUnitary`, `dirHDTransferCLM`):**
   completes the OS quotient with unit vacuum `‖Ω‖ = 1`, spatial isometry group `U_a` fixing `Ω`,
   and commuting self-adjoint contraction transfer semigroup `T_t` (`t ≥ 0`) fixing `Ω`.
2. **Strong Continuity (`dirHDSpaceCLM_strong_continuous`, `dirHDTransferCLM_strong_continuous`):**
   combines `dirHDInfSchwinger_sub_abs_le` (`ContinuumHDOSBase`) with `tendsto_translate_supNorm`
   (`R2OSStrongContinuity`) to prove strong continuity of both `a ↦ U_a u` on `ℝ` and
   `t ↦ T_t u` on `{t : ℝ // 0 ≤ t}` unconditionally under `hMB`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D
open SymmetryPhysics.LatticeGauge

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter Set

noncomputable section

/-! ### 1. Complete OS Hilbert Space `DirHDOSHilbert`, Vacuum, `U_a`, and `T_t` -/

/-- Pre-Hilbert OS quotient space for infinite-volume continuum Half-Dirichlet `φ⁴₂`
(under `hMB : DirichletHDMonotoneAndBounded m hm lam hlam`). -/
abbrev DirHDOSPreHilbert (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) :=
  OSPreHilbert (dirHDInfOSBilinForm m hm lam hlam hMB).toMathlibBilinForm
    (dirHDInfOSBilinForm m hm lam hlam hMB).toMathlibBilinForm_isSymm
    (dirHDInfOSBilinForm m hm lam hlam hMB).toMathlibBilinForm_pos

/-- Complete physical OS Hilbert space for infinite-volume continuum Half-Dirichlet `φ⁴₂`
(under `hMB : DirichletHDMonotoneAndBounded m hm lam hlam`). -/
abbrev DirHDOSHilbert (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) :=
  UniformSpace.Completion (DirHDOSPreHilbert m hm lam hlam hMB)

def dirHDOSPreMk (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) :
    PosPolyR2 →ₗ[ℝ] DirHDOSPreHilbert m hm lam hlam hMB :=
  osPreHilbertMk (dirHDInfOSBilinForm m hm lam hlam hMB).toMathlibBilinForm
    (dirHDInfOSBilinForm m hm lam hlam hMB).toMathlibBilinForm_isSymm
    (dirHDInfOSBilinForm m hm lam hlam hMB).toMathlibBilinForm_pos

/-- Canonical dense embedding `PosPolyR2 →ₗ[ℝ] DirHDOSHilbert`. -/
def dirHDOSMk (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) :
    PosPolyR2 →ₗ[ℝ] DirHDOSHilbert m hm lam hlam hMB :=
  (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (E := DirHDOSPreHilbert m hm lam hlam hMB)).toLinearMap.comp
    (dirHDOSPreMk m hm lam hlam hMB)

theorem dirHDOSMk_inner {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (P Q : PosPolyR2) :
    ⟪dirHDOSMk m hm lam hlam hMB P, dirHDOSMk m hm lam hlam hMB Q⟫_ℝ =
      dirHDInfOSBilinFun m hm lam hlam P Q := by
  change ⟪(dirHDOSPreMk m hm lam hlam hMB P : DirHDOSHilbert m hm lam hlam hMB),
    (dirHDOSPreMk m hm lam hlam hMB Q : DirHDOSHilbert m hm lam hlam hMB)⟫_ℝ = _
  rw [UniformSpace.Completion.inner_coe]; rfl

theorem dirHDOSMk_norm_sq {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (P : PosPolyR2) :
    ‖dirHDOSMk m hm lam hlam hMB P‖ ^ 2 = dirHDInfOSBilinFun m hm lam hlam P P := by
  rw [← real_inner_self_eq_norm_sq, dirHDOSMk_inner]

theorem dirHDOSMk_denseRange {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) :
    DenseRange (dirHDOSMk m hm lam hlam hMB) :=
  UniformSpace.Completion.denseRange_coe.comp
    (osPreHilbertMk_surjective _ _ _).denseRange (UniformSpace.Completion.continuous_coe _)

/-- Physical vacuum vector `Ω ∈ DirHDOSHilbert`. -/
def dirHDOSVacuum (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) : DirHDOSHilbert m hm lam hlam hMB :=
  dirHDOSMk m hm lam hlam hMB posPolyOne

theorem dirHDOSVacuum_norm {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) :
    ‖dirHDOSVacuum m hm lam hlam hMB‖ = 1 := by
  have hsq : ‖dirHDOSVacuum m hm lam hlam hMB‖ ^ 2 = 1 := by
    rw [dirHDOSVacuum, dirHDOSMk_norm_sq, dirHDInfOSBilinFun_one hMB]
  nlinarith [norm_nonneg (dirHDOSVacuum m hm lam hlam hMB)]

theorem dirHDOSVacuum_ne_zero {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) :
    dirHDOSVacuum m hm lam hlam hMB ≠ 0 := by
  intro h0; have h1 := dirHDOSVacuum_norm hMB; rw [h0, norm_zero] at h1; norm_num at h1

private def dirHDSpacePreCLM (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (a : ℝ) :
    DirHDOSPreHilbert m hm lam hlam hMB →L[ℝ] DirHDOSPreHilbert m hm lam hlam hMB :=
  osTransferCLM (dirHDInfOSBilinForm m hm lam hlam hMB).toMathlibBilinForm
    (dirHDInfOSBilinForm m hm lam hlam hMB).toMathlibBilinForm_isSymm
    (dirHDInfOSBilinForm m hm lam hlam hMB).toMathlibBilinForm_pos
    (posPolySpaceShift a) 1 zero_le_one
    (fun P => by rw [one_pow, one_mul, dirHDInfOSBilinForm_spaceShift hMB])

/-- Spatial translation continuous linear map `U_a` on `DirHDOSHilbert`. -/
def dirHDSpaceCLM (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (a : ℝ) :
    DirHDOSHilbert m hm lam hlam hMB →L[ℝ] DirHDOSHilbert m hm lam hlam hMB :=
  ((UniformSpace.Completion.toComplL (𝕜 := ℝ)).comp (dirHDSpacePreCLM m hm lam hlam hMB a)).extend
    (UniformSpace.Completion.toComplL (𝕜 := ℝ))

theorem dirHDSpaceCLM_mk {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (a : ℝ) (P : PosPolyR2) :
    dirHDSpaceCLM m hm lam hlam hMB a (dirHDOSMk m hm lam hlam hMB P) =
      dirHDOSMk m hm lam hlam hMB (posPolySpaceShift a P) :=
  ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) (dirHDOSPreMk m hm lam hlam hMB P)

theorem dirHDSpaceCLM_norm {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (a : ℝ) (u : DirHDOSHilbert m hm lam hlam hMB) :
    ‖dirHDSpaceCLM m hm lam hlam hMB a u‖ = ‖u‖ := by
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq (dirHDSpaceCLM m hm lam hlam hMB a).continuous.norm continuous_norm) fun x => ?_
  rcases osPreHilbertMk_surjective _ _ _ x with ⟨P, rfl⟩
  change ‖dirHDSpaceCLM m hm lam hlam hMB a (dirHDOSMk m hm lam hlam hMB P)‖ = ‖dirHDOSMk m hm lam hlam hMB P‖
  rw [dirHDSpaceCLM_mk]
  have hsq : ‖dirHDOSMk m hm lam hlam hMB (posPolySpaceShift a P)‖ ^ 2 = ‖dirHDOSMk m hm lam hlam hMB P‖ ^ 2 := by
    rw [dirHDOSMk_norm_sq, dirHDOSMk_norm_sq]; exact dirHDInfOSBilinForm_spaceShift hMB a P P
  nlinarith [norm_nonneg (dirHDOSMk m hm lam hlam hMB (posPolySpaceShift a P)),
    norm_nonneg (dirHDOSMk m hm lam hlam hMB P)]

theorem dirHDSpaceCLM_zero {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) :
    dirHDSpaceCLM m hm lam hlam hMB 0 = ContinuousLinearMap.id ℝ (DirHDOSHilbert m hm lam hlam hMB) := by
  ext u; refine UniformSpace.Completion.induction_on u
    (isClosed_eq (dirHDSpaceCLM m hm lam hlam hMB 0).continuous continuous_id) fun x => ?_
  rcases osPreHilbertMk_surjective _ _ _ x with ⟨P, rfl⟩
  change dirHDSpaceCLM m hm lam hlam hMB 0 (dirHDOSMk m hm lam hlam hMB P) = dirHDOSMk m hm lam hlam hMB P
  rw [dirHDSpaceCLM_mk, posPolySpaceShift_zero, LinearMap.id_apply]

theorem dirHDSpaceCLM_add {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (a b : ℝ) :
    dirHDSpaceCLM m hm lam hlam hMB (a + b) =
      (dirHDSpaceCLM m hm lam hlam hMB a).comp (dirHDSpaceCLM m hm lam hlam hMB b) := by
  ext u; refine UniformSpace.Completion.induction_on u
    (isClosed_eq (dirHDSpaceCLM m hm lam hlam hMB (a + b)).continuous
      ((dirHDSpaceCLM m hm lam hlam hMB a).comp (dirHDSpaceCLM m hm lam hlam hMB b)).continuous) fun x => ?_
  rcases osPreHilbertMk_surjective _ _ _ x with ⟨P, rfl⟩
  change dirHDSpaceCLM m hm lam hlam hMB (a + b) (dirHDOSMk m hm lam hlam hMB P) =
    dirHDSpaceCLM m hm lam hlam hMB a (dirHDSpaceCLM m hm lam hlam hMB b (dirHDOSMk m hm lam hlam hMB P))
  rw [dirHDSpaceCLM_mk, dirHDSpaceCLM_mk, dirHDSpaceCLM_mk, posPolySpaceShift_add, LinearMap.comp_apply]

/-- Spatial translation unitary group `U_a : DirHDOSHilbert ≃ₗᵢ[ℝ] DirHDOSHilbert`. -/
def dirHDSpaceUnitary (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (a : ℝ) :
    DirHDOSHilbert m hm lam hlam hMB ≃ₗᵢ[ℝ] DirHDOSHilbert m hm lam hlam hMB where
  toLinearEquiv :=
    { toLinearMap := (dirHDSpaceCLM m hm lam hlam hMB a).toLinearMap
      invFun := dirHDSpaceCLM m hm lam hlam hMB (-a)
      left_inv := fun u => by
        change dirHDSpaceCLM m hm lam hlam hMB (-a) (dirHDSpaceCLM m hm lam hlam hMB a u) = u
        rw [← ContinuousLinearMap.comp_apply, ← dirHDSpaceCLM_add, neg_add_cancel, dirHDSpaceCLM_zero]; rfl
      right_inv := fun u => by
        change dirHDSpaceCLM m hm lam hlam hMB a (dirHDSpaceCLM m hm lam hlam hMB (-a) u) = u
        rw [← ContinuousLinearMap.comp_apply, ← dirHDSpaceCLM_add, add_neg_cancel, dirHDSpaceCLM_zero]; rfl }
  norm_map' := dirHDSpaceCLM_norm hMB a

theorem dirHDSpaceUnitary_vacuum {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (a : ℝ) :
    dirHDSpaceUnitary m hm lam hlam hMB a (dirHDOSVacuum m hm lam hlam hMB) =
      dirHDOSVacuum m hm lam hlam hMB := by
  change dirHDSpaceCLM m hm lam hlam hMB a (dirHDOSMk m hm lam hlam hMB posPolyOne) = _
  rw [dirHDSpaceCLM_mk, posPolySpaceShift_one]; rfl

private def dirHDTransferPreCLM (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (t : ℝ) (ht : 0 ≤ t) :
    DirHDOSPreHilbert m hm lam hlam hMB →L[ℝ] DirHDOSPreHilbert m hm lam hlam hMB :=
  osTransferCLM (dirHDInfOSBilinForm m hm lam hlam hMB).toMathlibBilinForm
    (dirHDInfOSBilinForm m hm lam hlam hMB).toMathlibBilinForm_isSymm
    (dirHDInfOSBilinForm m hm lam hlam hMB).toMathlibBilinForm_pos
    (posPolyTimeShift t ht) 1 zero_le_one
    (fun P => by rw [one_pow, one_mul]; exact dirHDInfOSBilinForm_timeShift_contraction hMB ht P)

/-- Self-adjoint contraction transfer semigroup `T_t` (`t ≥ 0`) on `DirHDOSHilbert`. -/
def dirHDTransferCLM (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (t : ℝ) (ht : 0 ≤ t) :
    DirHDOSHilbert m hm lam hlam hMB →L[ℝ] DirHDOSHilbert m hm lam hlam hMB :=
  ((UniformSpace.Completion.toComplL (𝕜 := ℝ)).comp (dirHDTransferPreCLM m hm lam hlam hMB t ht)).extend
    (UniformSpace.Completion.toComplL (𝕜 := ℝ))

theorem dirHDTransferCLM_coe {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) {t : ℝ} (ht : 0 ≤ t)
    (u : DirHDOSPreHilbert m hm lam hlam hMB) :
    dirHDTransferCLM m hm lam hlam hMB t ht (u : DirHDOSHilbert m hm lam hlam hMB) =
      (dirHDTransferPreCLM m hm lam hlam hMB t ht u : DirHDOSHilbert m hm lam hlam hMB) :=
  ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) u

theorem dirHDTransferCLM_mk {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) {t : ℝ} (ht : 0 ≤ t) (P : PosPolyR2) :
    dirHDTransferCLM m hm lam hlam hMB t ht (dirHDOSMk m hm lam hlam hMB P) =
      dirHDOSMk m hm lam hlam hMB (posPolyTimeShift t ht P) :=
  dirHDTransferCLM_coe hMB ht (dirHDOSPreMk m hm lam hlam hMB P)

theorem dirHDTransferCLM_norm_le {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) {t : ℝ} (ht : 0 ≤ t)
    (u : DirHDOSHilbert m hm lam hlam hMB) :
    ‖dirHDTransferCLM m hm lam hlam hMB t ht u‖ ≤ ‖u‖ := by
  refine UniformSpace.Completion.induction_on u
    (isClosed_le (dirHDTransferCLM m hm lam hlam hMB t ht).continuous.norm continuous_norm) fun x => ?_
  rw [dirHDTransferCLM_coe, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
  have hle := osTransferLin_norm_le (dirHDInfOSBilinForm m hm lam hlam hMB).toMathlibBilinForm
    (dirHDInfOSBilinForm m hm lam hlam hMB).toMathlibBilinForm_isSymm
    (dirHDInfOSBilinForm m hm lam hlam hMB).toMathlibBilinForm_pos
    (posPolyTimeShift t ht) 1 zero_le_one
    (fun P => by rw [one_pow, one_mul]; exact dirHDInfOSBilinForm_timeShift_contraction hMB ht P) x
  simpa only [dirHDTransferPreCLM, osTransferCLM, LinearMap.mkContinuous_apply, one_mul] using hle

theorem dirHDTransferCLM_opNorm_le {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) {t : ℝ} (ht : 0 ≤ t) :
    ‖dirHDTransferCLM m hm lam hlam hMB t ht‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by rw [one_mul]; exact dirHDTransferCLM_norm_le hMB ht u

theorem dirHDTransferCLM_symm {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) {t : ℝ} (ht : 0 ≤ t)
    (u v : DirHDOSHilbert m hm lam hlam hMB) :
    ⟪dirHDTransferCLM m hm lam hlam hMB t ht u, v⟫_ℝ =
      ⟪u, dirHDTransferCLM m hm lam hlam hMB t ht v⟫_ℝ := by
  refine UniformSpace.Completion.induction_on₂ u v
    (isClosed_eq (((dirHDTransferCLM m hm lam hlam hMB t ht).continuous.comp continuous_fst).inner continuous_snd)
      (continuous_fst.inner ((dirHDTransferCLM m hm lam hlam hMB t ht).continuous.comp continuous_snd)))
    fun x y => ?_
  rw [dirHDTransferCLM_coe, dirHDTransferCLM_coe, UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe]
  exact osTransferCLM_symm (dirHDInfOSBilinForm m hm lam hlam hMB).toMathlibBilinForm
    (dirHDInfOSBilinForm m hm lam hlam hMB).toMathlibBilinForm_isSymm
    (dirHDInfOSBilinForm m hm lam hlam hMB).toMathlibBilinForm_pos
    (posPolyTimeShift t ht) (dirHDInfOSBilinForm_timeShift_symm hMB ht) 1 zero_le_one _ x y

theorem dirHDTransferCLM_zero {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) :
    dirHDTransferCLM m hm lam hlam hMB 0 le_rfl =
      ContinuousLinearMap.id ℝ (DirHDOSHilbert m hm lam hlam hMB) := by
  ext u; refine UniformSpace.Completion.induction_on u
    (isClosed_eq (dirHDTransferCLM m hm lam hlam hMB 0 le_rfl).continuous continuous_id) fun x => ?_
  rcases osPreHilbertMk_surjective _ _ _ x with ⟨P, rfl⟩
  change dirHDTransferCLM m hm lam hlam hMB 0 le_rfl (dirHDOSMk m hm lam hlam hMB P) = dirHDOSMk m hm lam hlam hMB P
  rw [dirHDTransferCLM_mk, posPolyTimeShift_zero, LinearMap.id_apply]

theorem dirHDTransferCLM_add {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dirHDTransferCLM m hm lam hlam hMB (s + t) (add_nonneg hs ht) =
      (dirHDTransferCLM m hm lam hlam hMB s hs).comp (dirHDTransferCLM m hm lam hlam hMB t ht) := by
  ext u; refine UniformSpace.Completion.induction_on u
    (isClosed_eq (dirHDTransferCLM m hm lam hlam hMB (s + t) (add_nonneg hs ht)).continuous
      ((dirHDTransferCLM m hm lam hlam hMB s hs).comp (dirHDTransferCLM m hm lam hlam hMB t ht)).continuous) fun x => ?_
  rcases osPreHilbertMk_surjective _ _ _ x with ⟨P, rfl⟩
  change dirHDTransferCLM m hm lam hlam hMB (s + t) (add_nonneg hs ht) (dirHDOSMk m hm lam hlam hMB P) =
    dirHDTransferCLM m hm lam hlam hMB s hs (dirHDTransferCLM m hm lam hlam hMB t ht (dirHDOSMk m hm lam hlam hMB P))
  rw [dirHDTransferCLM_mk, dirHDTransferCLM_mk, dirHDTransferCLM_mk, posPolyTimeShift_add hs ht, LinearMap.comp_apply]

theorem dirHDTransferCLM_vacuum {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) {t : ℝ} (ht : 0 ≤ t) :
    dirHDTransferCLM m hm lam hlam hMB t ht (dirHDOSVacuum m hm lam hlam hMB) =
      dirHDOSVacuum m hm lam hlam hMB := by
  rw [dirHDOSVacuum, dirHDTransferCLM_mk, posPolyTimeShift_one]

theorem dirHDTransferCLM_comm_spaceUnitary {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (a : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (u : DirHDOSHilbert m hm lam hlam hMB) :
    dirHDTransferCLM m hm lam hlam hMB t ht (dirHDSpaceUnitary m hm lam hlam hMB a u) =
      dirHDSpaceUnitary m hm lam hlam hMB a (dirHDTransferCLM m hm lam hlam hMB t ht u) := by
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq ((dirHDTransferCLM m hm lam hlam hMB t ht).continuous.comp
        (dirHDSpaceUnitary m hm lam hlam hMB a).continuous)
      ((dirHDSpaceUnitary m hm lam hlam hMB a).continuous.comp
        (dirHDTransferCLM m hm lam hlam hMB t ht).continuous)) fun x => ?_
  rcases osPreHilbertMk_surjective _ _ _ x with ⟨P, rfl⟩
  change dirHDTransferCLM m hm lam hlam hMB t ht (dirHDSpaceCLM m hm lam hlam hMB a (dirHDOSMk m hm lam hlam hMB P)) =
    dirHDSpaceCLM m hm lam hlam hMB a (dirHDTransferCLM m hm lam hlam hMB t ht (dirHDOSMk m hm lam hlam hMB P))
  rw [dirHDSpaceCLM_mk, dirHDTransferCLM_mk, dirHDTransferCLM_mk, dirHDSpaceCLM_mk, posPolyTimeShift_comm_spaceShift]

/-! ### 2. Strong Continuity of `U_a` and `T_t` on `DirHDOSHilbert` -/

private lemma supportedIn_translate_le_one {f : TestFnR2} {R : ℕ} (hf : f.SupportedIn R)
    {a : ℝ × ℝ} (ha1 : |a.1| ≤ 1) (ha2 : |a.2| ≤ 1) : (f.translate a).SupportedIn (R + 1) := fun x hx => by
  simp only [TestFnR2.translate_toFun]; have h1 := abs_le.mp ha1; have h2 := abs_le.mp ha2
  have hcast : ((R + 1 : ℕ) : ℝ) = (R : ℝ) + 1 := by push_cast; rfl
  rw [hcast] at hx; refine hf (x.1 - a.1, x.2 - a.2) ?_
  rcases hx with h | h | h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · exact Or.inr (Or.inr (Or.inr (by linarith)))

private lemma tendsto_dirHDInfListSchwinger_translate {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (L : List TestFnR2)
    (a : Fin L.length → ℝ → ℝ × ℝ) (ha : ∀ i, Tendsto (a i) (𝓝 0) (𝓝 (0, 0))) :
    Tendsto (fun s : ℝ => dirHDInfSchwinger m hm lam hlam L.length (fun i => (L.get i).translate (a i s)))
      (𝓝 0) (𝓝 (dirHDInfListSchwinger m hm lam hlam L)) := by
  let R₀ : ℕ := max 1 (Finset.univ.sup fun i : Fin L.length => (L.get i).suppRadius)
  let R : ℕ := R₀ + 1
  let M : ℝ := ∑ i : Fin L.length, (L.get i).supNorm
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => (L.get i).supNorm_nonneg
  have hf_supp : ∀ i : Fin L.length, (L.get i).SupportedIn R := fun i =>
    (L.get i).supportedIn_of_le (le_trans (Finset.le_sup (f := fun j : Fin L.length => (L.get j).suppRadius)
      (Finset.mem_univ i)) (le_trans (le_max_right _ _) (Nat.le_succ R₀)))
  have hf_M : ∀ i : Fin L.length, (L.get i).supNorm ≤ M := fun i =>
    Finset.single_le_sum (f := fun j : Fin L.length => (L.get j).supNorm)
      (fun j _ => (L.get j).supNorm_nonneg) (Finset.mem_univ i)
  have hev_small : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i : Fin L.length, |(a i s).1| ≤ 1 ∧ |(a i s).2| ≤ 1 := by
    rw [Filter.eventually_all]; intro i
    exact ((ha i).eventually (Metric.ball_mem_nhds (0, 0) zero_lt_one)).mono fun s hs => by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at hs; exact ⟨hs.1.le, hs.2.le⟩
  let C : ℝ := dirHDInfSchwinger m hm lam hlam L.length (fun _ => TestFnR2.smoothBumpR2 R) * M ^ (L.length - 1)
  have hbd : ∀ᶠ s in 𝓝 (0 : ℝ),
      |dirHDInfSchwinger m hm lam hlam L.length (fun i => (L.get i).translate (a i s)) -
        dirHDInfListSchwinger m hm lam hlam L| ≤ C * ∑ i : Fin L.length, ((L.get i).translate (a i s) - L.get i).supNorm :=
    hev_small.mono fun s hs =>
      dirHDInfSchwinger_sub_abs_le hMB (fun i => (L.get i).translate (a i s)) (fun i => L.get i)
        (fun i => supportedIn_translate_le_one
          ((L.get i).supportedIn_of_le (le_trans (Finset.le_sup (f := fun j : Fin L.length => (L.get j).suppRadius)
            (Finset.mem_univ i)) (le_max_right _ _))) (hs i).1 (hs i).2)
        hf_supp hM (fun i => by rw [TestFnR2.supNorm_translate]; exact hf_M i) hf_M
  have hsum_zero : Tendsto (fun s : ℝ => C * ∑ i : Fin L.length, ((L.get i).translate (a i s) - L.get i).supNorm)
      (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ fun i _ => (tendsto_translate_supNorm (L.get i)).comp (ha i)).const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (hbd.mono fun s hs => by simpa [Real.norm_eq_abs] using hs) hsum_zero

private lemma dirHDInfOSBilinFun_spaceShift_tendsto {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (P : PosPolyR2) :
    Tendsto (fun a : ℝ => dirHDInfOSBilinFun m hm lam hlam (posPolySpaceShift a P) P)
      (𝓝 0) (𝓝 (dirHDInfOSBilinFun m hm lam hlam P P)) := by
  have hexp : ∀ a : ℝ, dirHDInfOSBilinFun m hm lam hlam (posPolySpaceShift a P) P =
      P.sum fun l₁ c₁ => P.sum fun l₂ c₂ =>
        c₁ * c₂ * dirHDInfListSchwinger m hm lam hlam
          (((l₁.map (PosTestFnR2.translateSpace a)).map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn) := fun a => by
    unfold dirHDInfOSBilinFun posPolySpaceShift; simp only [Finsupp.lmapDomain_apply]
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul, Finsupp.sum_add])]
  simp_rw [hexp]; unfold dirHDInfOSBilinFun Finsupp.sum
  refine tendsto_finsetSum P.support fun l₁ _ => tendsto_finsetSum P.support fun l₂ _ => Tendsto.const_mul _ ?_
  let L : List TestFnR2 := (l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn
  let shift : Fin L.length → ℝ → ℝ × ℝ := fun i a => if i.1 < l₁.length then (0, a) else (0, 0)
  have hshift_t : ∀ i : Fin L.length, Tendsto (shift i) (𝓝 0) (𝓝 (0, 0)) := fun i => by
    dsimp only [shift]; split_ifs
    · exact (tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds tendsto_id
    · exact tendsto_const_nhds
  have hcongr : ∀ a : ℝ, dirHDInfListSchwinger m hm lam hlam
      (((l₁.map (PosTestFnR2.translateSpace a)).map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn) =
      dirHDInfSchwinger m hm lam hlam L.length (fun i => (L.get i).translate (shift i a)) := fun a => by
    unfold dirHDInfListSchwinger
    refine dirHDInfSchwinger_cast (by simp [L]) m hm lam hlam _ _ fun i => ?_
    simp only [List.get_eq_getElem, finCongr_apply, Fin.val_cast]
    by_cases hi : i.1 < l₁.length
    · dsimp only [L, shift]; simp only [Fin.val_cast]
      rw [if_pos hi, List.getElem_append_left (by simp [hi]), List.getElem_append_left (by simp [hi])]
      simp only [List.getElem_map]; ext x; simp [PosTestFnR2.translateSpace]
    · dsimp only [L, shift]; simp only [Fin.val_cast]
      rw [if_neg hi, List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.getElem_map, TestFnR2.translate_zero]
  simp_rw [hcongr]; exact tendsto_dirHDInfListSchwinger_translate hMB L shift hshift_t

private lemma dirHDInfOSBilinFun_timeShift_tendsto {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (P : PosPolyR2) :
    Tendsto (fun t : {t : ℝ // 0 ≤ t} => dirHDInfOSBilinFun m hm lam hlam (posPolyTimeShift t.1 t.2 P) P)
      (𝓝 ⟨0, le_rfl⟩) (𝓝 (dirHDInfOSBilinFun m hm lam hlam P P)) := by
  have hexp : ∀ t : {t : ℝ // 0 ≤ t}, dirHDInfOSBilinFun m hm lam hlam (posPolyTimeShift t.1 t.2 P) P =
      P.sum fun l₁ c₁ => P.sum fun l₂ c₂ =>
        c₁ * c₂ * dirHDInfListSchwinger m hm lam hlam
          (((l₁.map (PosTestFnR2.translateTime t.1 t.2)).map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn) := fun t => by
    unfold dirHDInfOSBilinFun posPolyTimeShift; simp only [Finsupp.lmapDomain_apply]
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul, Finsupp.sum_add])]
  simp_rw [hexp]; unfold dirHDInfOSBilinFun Finsupp.sum
  refine tendsto_finsetSum P.support fun l₁ _ => tendsto_finsetSum P.support fun l₂ _ => Tendsto.const_mul _ ?_
  let L : List TestFnR2 := (l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn
  let shift : Fin L.length → ℝ → ℝ × ℝ := fun i s => if i.1 < l₁.length then (-s, 0) else (0, 0)
  have hshift_t : ∀ i : Fin L.length, Tendsto (shift i) (𝓝 0) (𝓝 (0, 0)) := fun i => by
    dsimp only [shift]; split_ifs
    · simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).neg.prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ)))
    · exact tendsto_const_nhds
  have hcongr : ∀ t : {t : ℝ // 0 ≤ t}, dirHDInfListSchwinger m hm lam hlam
      (((l₁.map (PosTestFnR2.translateTime t.1 t.2)).map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn) =
      dirHDInfSchwinger m hm lam hlam L.length (fun i => (L.get i).translate (shift i t.1)) := fun t => by
    unfold dirHDInfListSchwinger
    refine dirHDInfSchwinger_cast (by simp [L]) m hm lam hlam _ _ fun i => ?_
    simp only [List.get_eq_getElem, finCongr_apply, Fin.val_cast]
    by_cases hi : i.1 < l₁.length
    · dsimp only [L, shift]; simp only [Fin.val_cast]
      rw [if_pos hi, List.getElem_append_left (by simp [hi]), List.getElem_append_left (by simp [hi])]
      simp only [List.getElem_map]; ext x
      simp only [TestFnR2.reflect1_toFun, TestFnR2.translate_toFun, PosTestFnR2.translateTime]
      congr 1; exact Prod.ext (by dsimp; ring) rfl
    · dsimp only [L, shift]; simp only [Fin.val_cast]
      rw [if_neg hi, List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.getElem_map, TestFnR2.translate_zero]
  simp_rw [hcongr]
  exact (tendsto_dirHDInfListSchwinger_translate hMB L shift hshift_t).comp (continuous_subtype_val.tendsto ⟨0, le_rfl⟩)

/-- **Strong Continuity of `U_a` on `DirHDOSHilbert`** (unconditional under `hMB`). -/
theorem dirHDSpaceCLM_strong_continuous {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (u : DirHDOSHilbert m hm lam hlam hMB) :
    Continuous (fun a : ℝ => dirHDSpaceCLM m hm lam hlam hMB a u) := by
  have h0_mk : ∀ P : PosPolyR2,
      Tendsto (fun a : ℝ => dirHDSpaceCLM m hm lam hlam hMB a (dirHDOSMk m hm lam hlam hMB P))
        (𝓝 0) (𝓝 (dirHDOSMk m hm lam hlam hMB P)) := fun P => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : ∀ a : ℝ, ‖dirHDSpaceCLM m hm lam hlam hMB a (dirHDOSMk m hm lam hlam hMB P) -
        dirHDOSMk m hm lam hlam hMB P‖ ^ 2 =
        2 * (dirHDInfOSBilinFun m hm lam hlam P P - dirHDInfOSBilinFun m hm lam hlam (posPolySpaceShift a P) P) := fun a => by
      rw [norm_sub_sq_real, dirHDSpaceCLM_norm, dirHDSpaceCLM_mk, dirHDOSMk_norm_sq, dirHDOSMk_inner]; ring
    have hsq_t : Tendsto (fun a : ℝ => ‖dirHDSpaceCLM m hm lam hlam hMB a (dirHDOSMk m hm lam hlam hMB P) -
        dirHDOSMk m hm lam hlam hMB P‖ ^ 2) (𝓝 0) (𝓝 0) := by
      simp_rw [hsq]
      simpa using (((tendsto_const_nhds (x := dirHDInfOSBilinFun m hm lam hlam P P)).sub
        (dirHDInfOSBilinFun_spaceShift_tendsto hMB P)).const_mul 2)
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsq_t
  have h0 : Tendsto (fun a : ℝ => dirHDSpaceCLM m hm lam hlam hMB a u) (𝓝 0) (𝓝 u) := by
    rw [Metric.tendsto_nhds_nhds]; intro ε hε
    obtain ⟨P, hP⟩ := Metric.mem_closure_range_iff.mp (dirHDOSMk_denseRange hMB u) (ε / 3) (by positivity)
    obtain ⟨δ, hδ, hδP⟩ := Metric.tendsto_nhds_nhds.mp (h0_mk P) (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun a ha => ?_⟩
    have h1 : dist (dirHDSpaceCLM m hm lam hlam hMB a u) (dirHDSpaceCLM m hm lam hlam hMB a (dirHDOSMk m hm lam hlam hMB P)) < ε / 3 := by
      rw [dist_eq_norm, ← map_sub, dirHDSpaceCLM_norm, ← dist_eq_norm]; exact hP
    have h3 : dist (dirHDOSMk m hm lam hlam hMB P) u < ε / 3 := by rw [dist_comm]; exact hP
    linarith [dist_triangle (dirHDSpaceCLM m hm lam hlam hMB a u) (dirHDSpaceCLM m hm lam hlam hMB a (dirHDOSMk m hm lam hlam hMB P)) u,
      dist_triangle (dirHDSpaceCLM m hm lam hlam hMB a (dirHDOSMk m hm lam hlam hMB P)) (dirHDOSMk m hm lam hlam hMB P) u, hδP ha]
  rw [continuous_iff_continuousAt]; intro a₀; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hδ0⟩ := Metric.tendsto_nhds_nhds.mp h0 ε hε
  refine ⟨δ, hδ, fun a ha => ?_⟩
  rw [dist_eq_norm, show a = a₀ + (a - a₀) by ring, dirHDSpaceCLM_add, ContinuousLinearMap.comp_apply,
    show dirHDSpaceCLM m hm lam hlam hMB a₀ (dirHDSpaceCLM m hm lam hlam hMB (a - a₀) u) -
        dirHDSpaceCLM m hm lam hlam hMB a₀ u =
      dirHDSpaceCLM m hm lam hlam hMB a₀ (dirHDSpaceCLM m hm lam hlam hMB (a - a₀) u - u) by rw [map_sub],
    dirHDSpaceCLM_norm, ← dist_eq_norm]
  exact hδ0 (by simpa [Real.dist_eq] using ha)

/-- **Strong Continuity of `T_t` on `DirHDOSHilbert`** (unconditional under `hMB`). -/
theorem dirHDTransferCLM_strong_continuous {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (u : DirHDOSHilbert m hm lam hlam hMB) :
    Continuous (fun t : {t : ℝ // 0 ≤ t} => dirHDTransferCLM m hm lam hlam hMB t.1 t.2 u) := by
  have h0_mk : ∀ P : PosPolyR2,
      Tendsto (fun t : {t : ℝ // 0 ≤ t} => dirHDTransferCLM m hm lam hlam hMB t.1 t.2 (dirHDOSMk m hm lam hlam hMB P))
        (𝓝 ⟨0, le_rfl⟩) (𝓝 (dirHDOSMk m hm lam hlam hMB P)) := fun P => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hle : ∀ t : {t : ℝ // 0 ≤ t},
        ‖dirHDTransferCLM m hm lam hlam hMB t.1 t.2 (dirHDOSMk m hm lam hlam hMB P) -
          dirHDOSMk m hm lam hlam hMB P‖ ^ 2 ≤
        2 * (dirHDInfOSBilinFun m hm lam hlam P P - dirHDInfOSBilinFun m hm lam hlam (posPolyTimeShift t.1 t.2 P) P) := fun t => by
      rw [norm_sub_sq_real, dirHDTransferCLM_mk, dirHDOSMk_inner]
      have hcontr : ‖dirHDOSMk m hm lam hlam hMB (posPolyTimeShift t.1 t.2 P)‖ ^ 2 ≤
          ‖dirHDOSMk m hm lam hlam hMB P‖ ^ 2 := by
        rw [← dirHDTransferCLM_mk hMB t.2 P]
        exact pow_le_pow_left₀ (norm_nonneg _) (dirHDTransferCLM_norm_le hMB t.2 _) 2
      linarith [dirHDOSMk_norm_sq hMB P]
    have hsq_t := squeeze_zero (fun _ => sq_nonneg _) hle
      (by simpa using (((tendsto_const_nhds (x := dirHDInfOSBilinFun m hm lam hlam P P)).sub
        (dirHDInfOSBilinFun_timeShift_tendsto hMB P)).const_mul 2))
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsq_t
  have h0 : Tendsto (fun t : {t : ℝ // 0 ≤ t} => dirHDTransferCLM m hm lam hlam hMB t.1 t.2 u)
      (𝓝 ⟨0, le_rfl⟩) (𝓝 u) := by
    rw [Metric.tendsto_nhds_nhds]; intro ε hε
    obtain ⟨P, hP⟩ := Metric.mem_closure_range_iff.mp (dirHDOSMk_denseRange hMB u) (ε / 3) (by positivity)
    obtain ⟨δ, hδ, hδP⟩ := Metric.tendsto_nhds_nhds.mp (h0_mk P) (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have h1 : dist (dirHDTransferCLM m hm lam hlam hMB t.1 t.2 u)
        (dirHDTransferCLM m hm lam hlam hMB t.1 t.2 (dirHDOSMk m hm lam hlam hMB P)) < ε / 3 := by
      rw [dist_eq_norm, ← map_sub]
      exact (dirHDTransferCLM_norm_le hMB t.2 _).trans_lt (by simpa [dist_eq_norm] using hP)
    have h3 : dist (dirHDOSMk m hm lam hlam hMB P) u < ε / 3 := by rw [dist_comm]; exact hP
    linarith [dist_triangle (dirHDTransferCLM m hm lam hlam hMB t.1 t.2 u)
      (dirHDTransferCLM m hm lam hlam hMB t.1 t.2 (dirHDOSMk m hm lam hlam hMB P)) u,
      dist_triangle (dirHDTransferCLM m hm lam hlam hMB t.1 t.2 (dirHDOSMk m hm lam hlam hMB P))
      (dirHDOSMk m hm lam hlam hMB P) u, hδP ht]
  rw [continuous_iff_continuousAt]; intro t₀; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hδ0⟩ := Metric.tendsto_nhds_nhds.mp h0 ε hε
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have hdt : |t.1 - t₀.1| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using ht
  have hcongr_T : ∀ {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂), s₁ = s₂ →
      dirHDTransferCLM m hm lam hlam hMB s₁ hs₁ = dirHDTransferCLM m hm lam hlam hMB s₂ hs₂ := by
    intro s₁ s₂ hs₁ hs₂ h; subst h; rfl
  rcases le_total t₀.1 t.1 with hle | hle
  · have hsub_nn : 0 ≤ t.1 - t₀.1 := sub_nonneg.mpr hle
    have hT : dirHDTransferCLM m hm lam hlam hMB t.1 t.2 u =
        dirHDTransferCLM m hm lam hlam hMB t₀.1 t₀.2 (dirHDTransferCLM m hm lam hlam hMB (t.1 - t₀.1) hsub_nn u) := by
      rw [← ContinuousLinearMap.comp_apply, ← dirHDTransferCLM_add]
      exact congrArg (fun L => L u) (hcongr_T t.2 (add_nonneg t₀.2 hsub_nn) (by ring))
    have hdist0 : dist (⟨t.1 - t₀.1, hsub_nn⟩ : {r : ℝ // 0 ≤ r}) ⟨0, le_rfl⟩ < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hsub_nn]; exact (abs_of_nonneg hsub_nn).symm ▸ hdt
    rw [dist_eq_norm, hT, ← map_sub]
    exact (dirHDTransferCLM_norm_le hMB t₀.2 _).trans_lt (by simpa [dist_eq_norm] using hδ0 hdist0)
  · have hsub_nn : 0 ≤ t₀.1 - t.1 := sub_nonneg.mpr hle
    have hT : dirHDTransferCLM m hm lam hlam hMB t₀.1 t₀.2 u =
        dirHDTransferCLM m hm lam hlam hMB t.1 t.2 (dirHDTransferCLM m hm lam hlam hMB (t₀.1 - t.1) hsub_nn u) := by
      rw [← ContinuousLinearMap.comp_apply, ← dirHDTransferCLM_add]
      exact congrArg (fun L => L u) (hcongr_T t₀.2 (add_nonneg t.2 hsub_nn) (by ring))
    have hdist0 : dist (⟨t₀.1 - t.1, hsub_nn⟩ : {r : ℝ // 0 ≤ r}) ⟨0, le_rfl⟩ < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hsub_nn]
      rw [abs_sub_comm, abs_of_nonneg hsub_nn] at hdt; exact hdt
    rw [dist_comm, dist_eq_norm, hT, ← map_sub]
    exact (dirHDTransferCLM_norm_le hMB t.2 _).trans_lt (by simpa [dist_eq_norm] using hδ0 hdist0)

end

end SymmetryPhysics.QFT2D.Phi42D
