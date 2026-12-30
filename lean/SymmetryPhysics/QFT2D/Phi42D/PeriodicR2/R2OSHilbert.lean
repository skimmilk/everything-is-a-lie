/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.R2OSPositivity

/-!
# Infinite-Volume `ℝ²` Interacting `φ⁴₂` OS Hilbert Space, Symmetries, and Master Theorem

Constructs the Osterwalder–Schrader physical Hilbert space `Phi4R2OSHilbert m hm lam hlam` for the
infinite-volume `ℝ²` interacting `φ⁴₂` theory for EVERY mass `m > 0` and EVERY coupling `lam > 0`:

1. **Physical Hilbert Space & Vacuum (`Phi4R2OSHilbert`, `phi4R2OSMk`, `phi4R2OSVacuum`):**
   completes the quotient `OSPreHilbert` of `PosPolyR2` modulo null vectors, with dense range and
   unit vacuum `‖phi4R2OSVacuum‖ = 1`.
2. **Spatial Translation Unitary Group (`phi4R2SpaceUnitary`):** constructs a 1-parameter group of
   real linear isometry equivalences `Phi4R2OSHilbert ≃ₗᵢ[ℝ] Phi4R2OSHilbert` satisfying
   `U_0 = 1`, `U_{a+b} = U_a ∘ U_b`, and `U_a Ω = Ω`.
3. **Self-Adjoint Contraction Transfer Semigroup (`phi4R2TransferCLM`):** lifts `posPolyTimeShift`
   for every `t ≥ 0` to a symmetric contraction `T_t : Phi4R2OSHilbert →L[ℝ] Phi4R2OSHilbert`
   satisfying `‖T_t‖ ≤ 1`, `⟪T_t u, v⟫_ℝ = ⟪u, T_t v⟫_ℝ`, `T_0 = 1`, `T_{s+t} = T_s ∘ T_t`,
   `T_t Ω = Ω`, and `T_t (U_a u) = U_a (T_t u)`.
4. **Master Theorem (`phi4_2d_infinite_volume_r2_master`):** packages the complete infinite-volume
   `ℝ²` interacting `φ⁴₂` construction (uniform chessboard bounds, exact `ℝ²` symmetries, OS
   reflection positivity, OS Hilbert space with vacuum, spatial unitaries, and transfer semigroup,
   2-point and 4-point Schwinger–Dyson identities, strict non-triviality, and strict interacting
   non-Gaussianity witness) for every `m > 0` and `lam > 0`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D
open SymmetryPhysics.LatticeGauge

open scoped Real ENNReal NNReal BigOperators InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Infinite-Volume `ℝ²` OS Pre-Hilbert Space, Hilbert Space, and Vacuum -/

/-- Pre-Hilbert OS quotient space for infinite-volume `ℝ²` interacting `φ⁴₂`. -/
abbrev Phi4R2OSPreHilbert (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) :=
  OSPreHilbert (phi4R2OSBilinForm m hm lam hlam).toMathlibBilinForm
    (phi4R2OSBilinForm m hm lam hlam).toMathlibBilinForm_isSymm
    (phi4R2OSBilinForm m hm lam hlam).toMathlibBilinForm_pos

/-- Complete physical OS Hilbert space for infinite-volume `ℝ²` interacting `φ⁴₂`. -/
abbrev Phi4R2OSHilbert (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) :=
  UniformSpace.Completion (Phi4R2OSPreHilbert m hm lam hlam)

/-- Canonical pre-Hilbert quotient map `PosPolyR2 →ₗ[ℝ] Phi4R2OSPreHilbert`. -/
def phi4R2OSPreMk (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) :
    PosPolyR2 →ₗ[ℝ] Phi4R2OSPreHilbert m hm lam hlam :=
  osPreHilbertMk (phi4R2OSBilinForm m hm lam hlam).toMathlibBilinForm
    (phi4R2OSBilinForm m hm lam hlam).toMathlibBilinForm_isSymm
    (phi4R2OSBilinForm m hm lam hlam).toMathlibBilinForm_pos

/-- Canonical embedding `PosPolyR2 →ₗ[ℝ] Phi4R2OSHilbert` with dense range. -/
def phi4R2OSMk (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) :
    PosPolyR2 →ₗ[ℝ] Phi4R2OSHilbert m hm lam hlam :=
  (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (E := Phi4R2OSPreHilbert m hm lam hlam)).toLinearMap.comp
    (phi4R2OSPreMk m hm lam hlam)

theorem phi4R2OSMk_coe (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (P : PosPolyR2) :
    phi4R2OSMk m hm lam hlam P = (phi4R2OSPreMk m hm lam hlam P : Phi4R2OSHilbert m hm lam hlam) := rfl

theorem phi4R2OSMk_inner (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (P Q : PosPolyR2) :
    ⟪phi4R2OSMk m hm lam hlam P, phi4R2OSMk m hm lam hlam Q⟫_ℝ =
      phi4R2OSBilinFun m hm lam hlam P Q := by
  rw [phi4R2OSMk_coe, phi4R2OSMk_coe, UniformSpace.Completion.inner_coe]; rfl

theorem phi4R2OSMk_norm_sq (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (P : PosPolyR2) :
    ‖phi4R2OSMk m hm lam hlam P‖ ^ 2 = phi4R2OSBilinFun m hm lam hlam P P := by
  rw [← real_inner_self_eq_norm_sq, phi4R2OSMk_inner]

theorem phi4R2OSMk_denseRange (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) :
    DenseRange (phi4R2OSMk m hm lam hlam) :=
  UniformSpace.Completion.denseRange_coe.comp
    (osPreHilbertMk_surjective _ _ _).denseRange (UniformSpace.Completion.continuous_coe _)

/-- Physical vacuum vector `Ω ∈ Phi4R2OSHilbert m hm lam hlam` (image of `1 = posPolyOne`). -/
def phi4R2OSVacuum (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) :
    Phi4R2OSHilbert m hm lam hlam :=
  phi4R2OSMk m hm lam hlam posPolyOne

theorem phi4R2OSVacuum_norm (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) :
    ‖phi4R2OSVacuum m hm lam hlam‖ = 1 := by
  have hsq : ‖phi4R2OSVacuum m hm lam hlam‖ ^ 2 = 1 := by
    rw [phi4R2OSVacuum, phi4R2OSMk_norm_sq, phi4R2OSBilinFun_one]
  nlinarith [norm_nonneg (phi4R2OSVacuum m hm lam hlam)]

theorem phi4R2OSVacuum_ne_zero (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) :
    phi4R2OSVacuum m hm lam hlam ≠ 0 := by
  intro h0; have h1 := phi4R2OSVacuum_norm m hm lam hlam; rw [h0, norm_zero] at h1; norm_num at h1

/-! ### 2. Spatial Translation Unitary Group `U_a` -/

private def phi4R2SpacePreCLM (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (a : ℝ) :
    Phi4R2OSPreHilbert m hm lam hlam →L[ℝ] Phi4R2OSPreHilbert m hm lam hlam :=
  osTransferCLM (phi4R2OSBilinForm m hm lam hlam).toMathlibBilinForm
    (phi4R2OSBilinForm m hm lam hlam).toMathlibBilinForm_isSymm
    (phi4R2OSBilinForm m hm lam hlam).toMathlibBilinForm_pos
    (posPolySpaceShift a) 1 zero_le_one
    (fun P => by rw [one_pow, one_mul, phi4R2OSBilinForm_spaceShift])

/-- Spatial translation continuous linear map `U_a` on `Phi4R2OSHilbert`. -/
def phi4R2SpaceCLM (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (a : ℝ) :
    Phi4R2OSHilbert m hm lam hlam →L[ℝ] Phi4R2OSHilbert m hm lam hlam :=
  ((UniformSpace.Completion.toComplL (𝕜 := ℝ)).comp (phi4R2SpacePreCLM m hm lam hlam a)).extend
    (UniformSpace.Completion.toComplL (𝕜 := ℝ))

theorem phi4R2SpaceCLM_coe (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (a : ℝ)
    (u : Phi4R2OSPreHilbert m hm lam hlam) :
    phi4R2SpaceCLM m hm lam hlam a (u : Phi4R2OSHilbert m hm lam hlam) =
      (phi4R2SpacePreCLM m hm lam hlam a u : Phi4R2OSHilbert m hm lam hlam) :=
  ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) u

theorem phi4R2SpaceCLM_mk (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (a : ℝ) (P : PosPolyR2) :
    phi4R2SpaceCLM m hm lam hlam a (phi4R2OSMk m hm lam hlam P) =
      phi4R2OSMk m hm lam hlam (posPolySpaceShift a P) :=
  phi4R2SpaceCLM_coe m hm lam hlam a (phi4R2OSPreMk m hm lam hlam P)

theorem phi4R2SpaceCLM_norm (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (a : ℝ)
    (u : Phi4R2OSHilbert m hm lam hlam) :
    ‖phi4R2SpaceCLM m hm lam hlam a u‖ = ‖u‖ := by
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq (phi4R2SpaceCLM m hm lam hlam a).continuous.norm continuous_norm) fun x => ?_
  rcases osPreHilbertMk_surjective _ _ _ x with ⟨P, rfl⟩
  change ‖phi4R2SpaceCLM m hm lam hlam a (phi4R2OSMk m hm lam hlam P)‖ = ‖phi4R2OSMk m hm lam hlam P‖
  rw [phi4R2SpaceCLM_mk]
  have hsq : ‖phi4R2OSMk m hm lam hlam (posPolySpaceShift a P)‖ ^ 2 = ‖phi4R2OSMk m hm lam hlam P‖ ^ 2 := by
    rw [phi4R2OSMk_norm_sq, phi4R2OSMk_norm_sq]
    exact phi4R2OSBilinForm_spaceShift m hm lam hlam a P P
  nlinarith [norm_nonneg (phi4R2OSMk m hm lam hlam (posPolySpaceShift a P)),
    norm_nonneg (phi4R2OSMk m hm lam hlam P)]

theorem phi4R2SpaceCLM_zero (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) :
    phi4R2SpaceCLM m hm lam hlam 0 = ContinuousLinearMap.id ℝ (Phi4R2OSHilbert m hm lam hlam) := by
  ext u
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq (phi4R2SpaceCLM m hm lam hlam 0).continuous continuous_id) fun x => ?_
  rcases osPreHilbertMk_surjective _ _ _ x with ⟨P, rfl⟩
  change phi4R2SpaceCLM m hm lam hlam 0 (phi4R2OSMk m hm lam hlam P) = phi4R2OSMk m hm lam hlam P
  rw [phi4R2SpaceCLM_mk, posPolySpaceShift_zero, LinearMap.id_apply]

theorem phi4R2SpaceCLM_add (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (a b : ℝ) :
    phi4R2SpaceCLM m hm lam hlam (a + b) =
      (phi4R2SpaceCLM m hm lam hlam a).comp (phi4R2SpaceCLM m hm lam hlam b) := by
  ext u
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq (phi4R2SpaceCLM m hm lam hlam (a + b)).continuous
      ((phi4R2SpaceCLM m hm lam hlam a).comp (phi4R2SpaceCLM m hm lam hlam b)).continuous) fun x => ?_
  rcases osPreHilbertMk_surjective _ _ _ x with ⟨P, rfl⟩
  change phi4R2SpaceCLM m hm lam hlam (a + b) (phi4R2OSMk m hm lam hlam P) =
    phi4R2SpaceCLM m hm lam hlam a (phi4R2SpaceCLM m hm lam hlam b (phi4R2OSMk m hm lam hlam P))
  rw [phi4R2SpaceCLM_mk, phi4R2SpaceCLM_mk, phi4R2SpaceCLM_mk, posPolySpaceShift_add, LinearMap.comp_apply]

/-- Spatial translation unitary group `U_a : Phi4R2OSHilbert ≃ₗᵢ[ℝ] Phi4R2OSHilbert`. -/
def phi4R2SpaceUnitary (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (a : ℝ) :
    Phi4R2OSHilbert m hm lam hlam ≃ₗᵢ[ℝ] Phi4R2OSHilbert m hm lam hlam where
  toLinearEquiv :=
    { toLinearMap := (phi4R2SpaceCLM m hm lam hlam a).toLinearMap
      invFun := phi4R2SpaceCLM m hm lam hlam (-a)
      left_inv := fun u => by
        change phi4R2SpaceCLM m hm lam hlam (-a) (phi4R2SpaceCLM m hm lam hlam a u) = u
        rw [← ContinuousLinearMap.comp_apply, ← phi4R2SpaceCLM_add, neg_add_cancel, phi4R2SpaceCLM_zero]; rfl
      right_inv := fun u => by
        change phi4R2SpaceCLM m hm lam hlam a (phi4R2SpaceCLM m hm lam hlam (-a) u) = u
        rw [← ContinuousLinearMap.comp_apply, ← phi4R2SpaceCLM_add, add_neg_cancel, phi4R2SpaceCLM_zero]; rfl }
  norm_map' := phi4R2SpaceCLM_norm m hm lam hlam a

theorem phi4R2SpaceUnitary_apply (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (a : ℝ)
    (u : Phi4R2OSHilbert m hm lam hlam) :
    phi4R2SpaceUnitary m hm lam hlam a u = phi4R2SpaceCLM m hm lam hlam a u := rfl

theorem phi4R2SpaceUnitary_zero (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (u : Phi4R2OSHilbert m hm lam hlam) :
    phi4R2SpaceUnitary m hm lam hlam 0 u = u := by
  rw [phi4R2SpaceUnitary_apply, phi4R2SpaceCLM_zero]; rfl

theorem phi4R2SpaceUnitary_add (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (a b : ℝ)
    (u : Phi4R2OSHilbert m hm lam hlam) :
    phi4R2SpaceUnitary m hm lam hlam (a + b) u =
      phi4R2SpaceUnitary m hm lam hlam a (phi4R2SpaceUnitary m hm lam hlam b u) := by
  simp only [phi4R2SpaceUnitary_apply, phi4R2SpaceCLM_add, ContinuousLinearMap.comp_apply]

theorem phi4R2SpaceUnitary_vacuum (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (a : ℝ) :
    phi4R2SpaceUnitary m hm lam hlam a (phi4R2OSVacuum m hm lam hlam) =
      phi4R2OSVacuum m hm lam hlam := by
  rw [phi4R2SpaceUnitary_apply, phi4R2OSVacuum, phi4R2SpaceCLM_mk, posPolySpaceShift_one]

/-! ### 3. Self-Adjoint Contraction Transfer Semigroup `T_t` (`t ≥ 0`) -/

private def phi4R2TransferPreCLM (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (t : ℝ) (ht : 0 ≤ t) :
    Phi4R2OSPreHilbert m hm lam hlam →L[ℝ] Phi4R2OSPreHilbert m hm lam hlam :=
  osTransferCLM (phi4R2OSBilinForm m hm lam hlam).toMathlibBilinForm
    (phi4R2OSBilinForm m hm lam hlam).toMathlibBilinForm_isSymm
    (phi4R2OSBilinForm m hm lam hlam).toMathlibBilinForm_pos
    (posPolyTimeShift t ht) 1 zero_le_one
    (fun P => by rw [one_pow, one_mul]; exact phi4R2OSBilinForm_timeShift_contraction m hm lam hlam ht P)

/-- Self-adjoint contraction transfer semigroup `T_t` (`t ≥ 0`) on `Phi4R2OSHilbert`. -/
def phi4R2TransferCLM (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) :
    Phi4R2OSHilbert m hm lam hlam →L[ℝ] Phi4R2OSHilbert m hm lam hlam :=
  ((UniformSpace.Completion.toComplL (𝕜 := ℝ)).comp (phi4R2TransferPreCLM m hm lam hlam t ht)).extend
    (UniformSpace.Completion.toComplL (𝕜 := ℝ))

theorem phi4R2TransferCLM_coe (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    {t : ℝ} (ht : 0 ≤ t) (u : Phi4R2OSPreHilbert m hm lam hlam) :
    phi4R2TransferCLM m hm lam hlam t ht (u : Phi4R2OSHilbert m hm lam hlam) =
      (phi4R2TransferPreCLM m hm lam hlam t ht u : Phi4R2OSHilbert m hm lam hlam) :=
  ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) u

theorem phi4R2TransferCLM_mk (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    {t : ℝ} (ht : 0 ≤ t) (P : PosPolyR2) :
    phi4R2TransferCLM m hm lam hlam t ht (phi4R2OSMk m hm lam hlam P) =
      phi4R2OSMk m hm lam hlam (posPolyTimeShift t ht P) :=
  phi4R2TransferCLM_coe m hm lam hlam ht (phi4R2OSPreMk m hm lam hlam P)

theorem phi4R2TransferCLM_norm_le (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    {t : ℝ} (ht : 0 ≤ t) (u : Phi4R2OSHilbert m hm lam hlam) :
    ‖phi4R2TransferCLM m hm lam hlam t ht u‖ ≤ ‖u‖ := by
  refine UniformSpace.Completion.induction_on u
    (isClosed_le (phi4R2TransferCLM m hm lam hlam t ht).continuous.norm continuous_norm) fun x => ?_
  rw [phi4R2TransferCLM_coe, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
  have hle := osTransferLin_norm_le (phi4R2OSBilinForm m hm lam hlam).toMathlibBilinForm
    (phi4R2OSBilinForm m hm lam hlam).toMathlibBilinForm_isSymm
    (phi4R2OSBilinForm m hm lam hlam).toMathlibBilinForm_pos
    (posPolyTimeShift t ht) 1 zero_le_one
    (fun P => by rw [one_pow, one_mul]; exact phi4R2OSBilinForm_timeShift_contraction m hm lam hlam ht P) x
  simpa only [phi4R2TransferPreCLM, osTransferCLM, LinearMap.mkContinuous_apply, one_mul] using hle

theorem phi4R2TransferCLM_opNorm_le (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖phi4R2TransferCLM m hm lam hlam t ht‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [one_mul]; exact phi4R2TransferCLM_norm_le m hm lam hlam ht u

theorem phi4R2TransferCLM_symm (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    {t : ℝ} (ht : 0 ≤ t) (u v : Phi4R2OSHilbert m hm lam hlam) :
    ⟪phi4R2TransferCLM m hm lam hlam t ht u, v⟫_ℝ =
      ⟪u, phi4R2TransferCLM m hm lam hlam t ht v⟫_ℝ := by
  refine UniformSpace.Completion.induction_on₂ u v
    (isClosed_eq (((phi4R2TransferCLM m hm lam hlam t ht).continuous.comp continuous_fst).inner continuous_snd)
      (continuous_fst.inner ((phi4R2TransferCLM m hm lam hlam t ht).continuous.comp continuous_snd)))
    fun x y => ?_
  rw [phi4R2TransferCLM_coe, phi4R2TransferCLM_coe, UniformSpace.Completion.inner_coe,
    UniformSpace.Completion.inner_coe]
  exact osTransferCLM_symm (phi4R2OSBilinForm m hm lam hlam).toMathlibBilinForm
    (phi4R2OSBilinForm m hm lam hlam).toMathlibBilinForm_isSymm
    (phi4R2OSBilinForm m hm lam hlam).toMathlibBilinForm_pos
    (posPolyTimeShift t ht) (phi4R2OSBilinForm_timeShift_symm m hm lam hlam ht) 1 zero_le_one _ x y

theorem phi4R2TransferCLM_zero (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) :
    phi4R2TransferCLM m hm lam hlam 0 le_rfl =
      ContinuousLinearMap.id ℝ (Phi4R2OSHilbert m hm lam hlam) := by
  ext u
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq (phi4R2TransferCLM m hm lam hlam 0 le_rfl).continuous continuous_id) fun x => ?_
  rcases osPreHilbertMk_surjective _ _ _ x with ⟨P, rfl⟩
  change phi4R2TransferCLM m hm lam hlam 0 le_rfl (phi4R2OSMk m hm lam hlam P) = phi4R2OSMk m hm lam hlam P
  rw [phi4R2TransferCLM_mk, posPolyTimeShift_zero, LinearMap.id_apply]

theorem phi4R2TransferCLM_add (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    phi4R2TransferCLM m hm lam hlam (s + t) (add_nonneg hs ht) =
      (phi4R2TransferCLM m hm lam hlam s hs).comp (phi4R2TransferCLM m hm lam hlam t ht) := by
  ext u
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq (phi4R2TransferCLM m hm lam hlam (s + t) (add_nonneg hs ht)).continuous
      ((phi4R2TransferCLM m hm lam hlam s hs).comp (phi4R2TransferCLM m hm lam hlam t ht)).continuous) fun x => ?_
  rcases osPreHilbertMk_surjective _ _ _ x with ⟨P, rfl⟩
  change phi4R2TransferCLM m hm lam hlam (s + t) (add_nonneg hs ht) (phi4R2OSMk m hm lam hlam P) =
    phi4R2TransferCLM m hm lam hlam s hs (phi4R2TransferCLM m hm lam hlam t ht (phi4R2OSMk m hm lam hlam P))
  rw [phi4R2TransferCLM_mk, phi4R2TransferCLM_mk, phi4R2TransferCLM_mk, posPolyTimeShift_add hs ht,
    LinearMap.comp_apply]

theorem phi4R2TransferCLM_vacuum (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    {t : ℝ} (ht : 0 ≤ t) :
    phi4R2TransferCLM m hm lam hlam t ht (phi4R2OSVacuum m hm lam hlam) =
      phi4R2OSVacuum m hm lam hlam := by
  rw [phi4R2OSVacuum, phi4R2TransferCLM_mk, posPolyTimeShift_one]

theorem phi4R2TransferCLM_comm_spaceUnitary (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (a : ℝ) {t : ℝ} (ht : 0 ≤ t) (u : Phi4R2OSHilbert m hm lam hlam) :
    phi4R2TransferCLM m hm lam hlam t ht (phi4R2SpaceUnitary m hm lam hlam a u) =
      phi4R2SpaceUnitary m hm lam hlam a (phi4R2TransferCLM m hm lam hlam t ht u) := by
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq ((phi4R2TransferCLM m hm lam hlam t ht).continuous.comp
        (phi4R2SpaceUnitary m hm lam hlam a).continuous)
      ((phi4R2SpaceUnitary m hm lam hlam a).continuous.comp
        (phi4R2TransferCLM m hm lam hlam t ht).continuous)) fun x => ?_
  rcases osPreHilbertMk_surjective _ _ _ x with ⟨P, rfl⟩
  change phi4R2TransferCLM m hm lam hlam t ht (phi4R2SpaceCLM m hm lam hlam a (phi4R2OSMk m hm lam hlam P)) =
    phi4R2SpaceCLM m hm lam hlam a (phi4R2TransferCLM m hm lam hlam t ht (phi4R2OSMk m hm lam hlam P))
  rw [phi4R2SpaceCLM_mk, phi4R2TransferCLM_mk, phi4R2TransferCLM_mk, phi4R2SpaceCLM_mk,
    posPolyTimeShift_comm_spaceShift]

/-! ### 4. Master Theorem: Infinite-Volume `ℝ²` Interacting `φ⁴₂` QFT -/

/-- **Master Theorem (`phi4_2d_infinite_volume_r2_master`):**
For EVERY mass `m > 0` and EVERY coupling `lam > 0`, the infinite-volume `ℝ²` interacting `φ⁴₂`
Schwinger functions `phi4R2Schwinger m hm lam hlam` and reconstructed OS Hilbert space
`Phi4R2OSHilbert m hm lam hlam` satisfy:
1. Volume-uniform exponential `φ`-bounds on dyadic tori `T²_{2^k}` and uniform `n`-point
   Schwinger bounds on `ℝ²`;
2. Vacuum normalization, permutation symmetry, exact `ℝ²` translation invariance, and time/space
   reflection and coordinate-swap symmetries;
3. Exact infinite-volume `ℝ²` Osterwalder–Schrader reflection positivity;
4. Complete OS Hilbert space `Phi4R2OSHilbert` with unit vacuum `‖Ω‖ = 1`, 1-parameter spatial
   translation unitary group `U_a` preserving `Ω`, and self-adjoint contraction transfer semigroup
   `T_t` (`t ≥ 0`, `‖T_t‖ ≤ 1`, `T_0 = 1`, `T_{s+t} = T_s ∘ T_t`, `T_t Ω = Ω`, `T_t U_a = U_a T_t`);
5. Exact infinite-volume `ℝ²` 2-point and 4-point Schwinger–Dyson identities, strict
   non-triviality `0 < S^{(2)}_{ℝ²}(f, f)` for every nonzero `f : TestFnR2`, and a strict
   interacting non-Gaussianity witness separating the `lam > 0` theory from the free mass-`m` GFF. -/
theorem phi4_2d_infinite_volume_r2_master (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) :
    -- (1) Volume-uniform exponential φ-bound & ℝ² n-point Schwinger bounds
    (∀ {R k : ℕ}, 1 ≤ R → 2 * R + 2 ≤ 2 ^ k → ∀ {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
      {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ x, |f x| ≤ M),
      (∀ x, (x.1 < -(R : ℝ) ∨ (R : ℝ) ≤ x.1 ∨ x.2 < -(R : ℝ) ∨ (R : ℝ) ≤ x.2) → f x = 0) →
      ∫ ω, Real.exp (phiTorus k hm hf_meas hM hbd ω)
        ∂torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le ≤
        Real.sqrt (neuExpBound m (2 * lam) 0) * Real.exp ((((2 * R) ^ 2 : ℝ) * M / m) ^ 2)) ∧
    (∀ {R : ℕ}, 1 ≤ R → ∀ {n : ℕ} (f : Fin n → TestFnR2), (∀ i, (f i).SupportedIn R) →
      |phi4R2Schwinger m hm lam hlam n f| ≤
        if n = 0 then 1 else phiMomentConst m lam R n * ∑ i : Fin n, (f i).supNorm ^ n) ∧
    -- (2) Exact ℝ² Euclidean symmetries
    (∀ f : Fin 0 → TestFnR2, phi4R2Schwinger m hm lam hlam 0 f = 1) ∧
    (∀ {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → TestFnR2),
      phi4R2Schwinger m hm lam hlam n (f ∘ σ) = phi4R2Schwinger m hm lam hlam n f) ∧
    (∀ (a : ℝ × ℝ) {n : ℕ} (f : Fin n → TestFnR2),
      phi4R2Schwinger m hm lam hlam n (fun i => (f i).translate a) = phi4R2Schwinger m hm lam hlam n f) ∧
    (∀ {n : ℕ} (f : Fin n → TestFnR2),
      phi4R2Schwinger m hm lam hlam n (fun i => (f i).reflect1) = phi4R2Schwinger m hm lam hlam n f ∧
      phi4R2Schwinger m hm lam hlam n (fun i => (f i).reflect2) = phi4R2Schwinger m hm lam hlam n f ∧
      phi4R2Schwinger m hm lam hlam n (fun i => (f i).swap) = phi4R2Schwinger m hm lam hlam n f) ∧
    -- (3) Exact infinite-volume ℝ² OS reflection positivity
    (∀ P : PosPolyR2, 0 ≤ phi4R2OSBilinFun m hm lam hlam P P) ∧
    -- (4) Infinite-volume ℝ² OS Hilbert space: vacuum, spatial unitaries, transfer semigroup
    (‖phi4R2OSVacuum m hm lam hlam‖ = 1 ∧ phi4R2OSVacuum m hm lam hlam ≠ 0) ∧
    ((∀ u, phi4R2SpaceUnitary m hm lam hlam 0 u = u) ∧
     (∀ a b u, phi4R2SpaceUnitary m hm lam hlam (a + b) u =
       phi4R2SpaceUnitary m hm lam hlam a (phi4R2SpaceUnitary m hm lam hlam b u)) ∧
     (∀ a, phi4R2SpaceUnitary m hm lam hlam a (phi4R2OSVacuum m hm lam hlam) =
       phi4R2OSVacuum m hm lam hlam)) ∧
    ((∀ (t : ℝ) (ht : 0 ≤ t), ‖phi4R2TransferCLM m hm lam hlam t ht‖ ≤ 1) ∧
     (∀ (t : ℝ) (ht : 0 ≤ t) (u v : Phi4R2OSHilbert m hm lam hlam),
       ⟪phi4R2TransferCLM m hm lam hlam t ht u, v⟫_ℝ =
         ⟪u, phi4R2TransferCLM m hm lam hlam t ht v⟫_ℝ) ∧
     (phi4R2TransferCLM m hm lam hlam 0 le_rfl =
       ContinuousLinearMap.id ℝ (Phi4R2OSHilbert m hm lam hlam)) ∧
     (∀ (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t),
       phi4R2TransferCLM m hm lam hlam (s + t) (add_nonneg hs ht) =
         (phi4R2TransferCLM m hm lam hlam s hs).comp (phi4R2TransferCLM m hm lam hlam t ht)) ∧
     (∀ (t : ℝ) (ht : 0 ≤ t),
       phi4R2TransferCLM m hm lam hlam t ht (phi4R2OSVacuum m hm lam hlam) =
         phi4R2OSVacuum m hm lam hlam) ∧
     (∀ (a t : ℝ) (ht : 0 ≤ t) (u : Phi4R2OSHilbert m hm lam hlam),
       phi4R2TransferCLM m hm lam hlam t ht (phi4R2SpaceUnitary m hm lam hlam a u) =
         phi4R2SpaceUnitary m hm lam hlam a (phi4R2TransferCLM m hm lam hlam t ht u))) ∧
    -- (5) Infinite-volume ℝ² Schwinger–Dyson, strict non-triviality, and non-Gaussianity
    (∀ f g : TestFnR2,
      phi4R2Schwinger m hm lam hlam 2 ![f.massiveLap m, g] +
        4 * lam * phi4R2Cubic1 m hm lam hlam f g = TestFnR2.l2Inner f g) ∧
    (∀ f g : TestFnR2,
      phi4R2Schwinger m hm lam hlam 4 ![f.massiveLap m, g, g, g] +
        4 * lam * phi4R2Cubic3 m hm lam hlam f g =
        3 * TestFnR2.l2Inner f g * phi4R2Schwinger m hm lam hlam 2 ![g, g]) ∧
    (∀ f : TestFnR2, (∃ x, f.toFun x ≠ 0) → 0 < phi4R2Schwinger m hm lam hlam 2 ![f, f]) ∧
    (∃ g₀ : TestFnR2,
      let h₀ := g₀.massiveLap m
      (phi4R2Schwinger m hm lam hlam 4 ![h₀, h₀, h₀, h₀] + 4 * lam * phi4R2Cubic3 m hm lam hlam g₀ h₀ =
        3 * TestFnR2.l2Inner g₀ h₀ * phi4R2Schwinger m hm lam hlam 2 ![h₀, h₀]) ∧
      (∀ k : ℕ, 3 ≤ k →
        let μ₀ := torusGFFMeasure (2 ^ k) (pow2_ge_one k) m hm
        let S₂_free := ∫ ω, (phiTorusFn k hm h₀ ω) ^ 2 ∂μ₀
        let S₄_free := ∫ ω, (phiTorusFn k hm h₀ ω) ^ 4 ∂μ₀
        let C₃_free := ∫ ω, cubicTorusFn k hm g₀ ω * (phiTorusFn k hm h₀ ω) ^ 3 ∂μ₀
        S₄_free = 3 * TestFnR2.l2Inner g₀ h₀ * S₂_free ∧ 0 < C₃_free ∧
        (phi4R2Schwinger m hm lam hlam 2 ![h₀, h₀],
         phi4R2Schwinger m hm lam hlam 4 ![h₀, h₀, h₀, h₀],
         phi4R2Cubic3 m hm lam hlam g₀ h₀) ≠ (S₂_free, S₄_free, C₃_free))) :=
  ⟨fun {_ _} hR hk {_} hf_meas {_} hM hbd hsupp => (torus_exp_phi_uniform_le hR hk hm hlam hf_meas hM hbd hsupp).2,
   fun {_} hR {_} f hf => phi4R2Schwinger_abs_le hR m hm lam hlam f hf,
   phi4R2Schwinger_zero m hm lam hlam,
   fun {_} σ f => phi4R2Schwinger_perm m hm lam hlam σ f,
   fun a {_} f => phi4R2Schwinger_translate m hm lam hlam a f,
   fun {_} f => ⟨phi4R2Schwinger_reflect1 m hm lam hlam f,
     phi4R2Schwinger_reflect2 m hm lam hlam f,
     phi4R2Schwinger_swap m hm lam hlam f⟩,
   phi4_r2_os_reflection_positivity m hm lam hlam,
   ⟨phi4R2OSVacuum_norm m hm lam hlam, phi4R2OSVacuum_ne_zero m hm lam hlam⟩,
   ⟨phi4R2SpaceUnitary_zero m hm lam hlam,
    phi4R2SpaceUnitary_add m hm lam hlam,
    phi4R2SpaceUnitary_vacuum m hm lam hlam⟩,
   ⟨fun _ ht => phi4R2TransferCLM_opNorm_le m hm lam hlam ht,
    fun _ ht u v => phi4R2TransferCLM_symm m hm lam hlam ht u v,
    phi4R2TransferCLM_zero m hm lam hlam,
    fun _ _ hs ht => phi4R2TransferCLM_add m hm lam hlam hs ht,
    fun _ ht => phi4R2TransferCLM_vacuum m hm lam hlam ht,
    fun a _ ht u => phi4R2TransferCLM_comm_spaceUnitary m hm lam hlam a ht u⟩,
   phi4R2_schwinger_dyson_2pt m hm lam hlam,
   phi4R2_schwinger_dyson_4pt m hm lam hlam,
   fun _ hne => phi4R2Schwinger2_pos m hm lam hlam hne,
   phi4R2_nonGaussian_witness m hm lam hlam⟩

end

end SymmetryPhysics.QFT2D.Phi42D
