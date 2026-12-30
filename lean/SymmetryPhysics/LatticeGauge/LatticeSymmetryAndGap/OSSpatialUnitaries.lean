/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeTimeEvolution.TransferPositivityAndHamiltonian
import Mathlib.Topology.Filter

/-!
# Abstract 3D Spatial Translation Unitary Group on OS Hilbert Spaces

Constructs the commuting 3D spatial translation unitary representation `U_a` (`a : Fin 3 → ℤ`) on
an arbitrary Osterwalder–Schrader Hilbert space `OSHilbertC D` (`OSReconstruction.lean`):

1. **3D Spatial `ℓ∞` Norm & Cocompact Exhaustion (`spatialNorm3`,
   `eventually_spatialNorm3_ge_cocompact`):** Standard discrete exhaustion of `Fin 3 → ℤ` for
   spatial cluster decomposition.
2. **Commuting 3D Spatial Translation Unitaries (`OSSpatialSymmetry`, `osSpatialShift`):**
   Lifts an isometric 3D translation action on the basis `ι` of `OSKernelData ι` to unitary
   operators `osSpatialShift S a : OSHilbertC D ≃ₗᵢ[ℂ] OSHilbertC D` obeying exact group laws
   (`U_0 = 1`, `U_{a + b} = U_a ∘ U_b`, `U_a⁻¹ = U_{-a}`), vacuum invariance (`U_a Ω = Ω`),
   exact commutation with the Euclidean time-transfer semigroup (`U_a ∘ T_t = T_t ∘ U_a`), and
   exact intertwining with any equivariant link-midpoint contraction `ι`
   (`U_a^{1/2} ∘ ι = ι ∘ U_a`).
-/

namespace SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap

open scoped Real BigOperators InnerProductSpace
open Filter _root_.Topology
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
open SymmetryPhysics.LatticeGauge.LatticeTimeEvolution

noncomputable section

/-! ### 1. 3D Spatial `ℓ∞` Norm & Cocompact Filter -/

/-- 3D spatial `ℓ∞` norm `‖a‖_∞ = max (|a 0|) (max (|a 1|) (|a 2|))`. -/
def spatialNorm3 (a : Fin 3 → ℤ) : ℕ :=
  max (a 0).natAbs (max (a 1).natAbs (a 2).natAbs)

lemma natAbs_le_spatialNorm3 (a : Fin 3 → ℤ) (i : Fin 3) : (a i).natAbs ≤ spatialNorm3 a := by
  unfold spatialNorm3; fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

lemma spatialNorm3_const (r : ℕ) : spatialNorm3 (fun _ => (r : ℤ)) = r := by
  simp [spatialNorm3]

lemma eventually_spatialNorm3_ge_cocompact (rad : ℕ) :
    ∀ᶠ a : Fin 3 → ℤ in cocompact (Fin 3 → ℤ), rad ≤ spatialNorm3 a := by
  let K : Set (Fin 3 → ℤ) := { a | spatialNorm3 a < rad }
  have hFin : K.Finite := by
    let B : Set ℤ := Set.Icc (-(rad : ℤ)) (rad : ℤ)
    have hB : B.Finite := Set.finite_Icc _ _
    have hSub : K ⊆ Set.pi Set.univ (fun _ : Fin 3 => B) := fun a ha i _ => by
      have hlt : (a i).natAbs < rad := lt_of_le_of_lt (natAbs_le_spatialNorm3 a i) ha
      exact ⟨by omega, by omega⟩
    exact (Set.Finite.pi fun _ => hB).subset hSub
  have hMem : Kᶜ ∈ cocompact (Fin 3 → ℤ) := mem_cocompact.mpr ⟨K, hFin.isCompact, Set.Subset.rfl⟩
  exact Filter.mem_of_superset hMem fun a ha => Nat.le_of_not_lt ha

/-! ### 2. Commuting 3D Spatial Translation Unitary Group on `OSHilbertC D` -/

/-- Isometric 3D spatial translation action on the basis `ι` of an OS kernel `D : OSKernelData ι`. -/
structure OSSpatialSymmetry {ι : Type*} (D : OSKernelData ι) where
  spatialShift : (Fin 3 → ℤ) → ι → ι
  spatial_zero : ∀ x, spatialShift 0 x = x
  spatial_add : ∀ a b x, spatialShift (a + b) x = spatialShift a (spatialShift b x)
  spatial_zero_elem : ∀ a, spatialShift a D.zero = D.zero
  spatial_comm_time : ∀ a k x, spatialShift a (D.shift k x) = D.shift k (spatialShift a x)
  spatial_isom : ∀ a x y, D.K (spatialShift a x) (spatialShift a y) = D.K x y

section SpatialUnitaries

variable {ι : Type*} {D : OSKernelData ι} (S : OSSpatialSymmetry D)

/-- Linear lift of `S.spatialShift a` to `ι →₀ ℂ`. -/
def osSpatialShiftLin (a : Fin 3 → ℤ) : (ι →₀ ℂ) →ₗ[ℂ] (ι →₀ ℂ) :=
  Finsupp.lmapDomain ℂ ℂ (S.spatialShift a)

@[simp] lemma osSpatialShiftLin_single (a : Fin 3 → ℤ) (x : ι) (c : ℂ) :
    osSpatialShiftLin S a (Finsupp.single x c) = Finsupp.single (S.spatialShift a x) c :=
  Finsupp.mapDomain_single

lemma osSpatialShiftLin_zero (f : ι →₀ ℂ) : osSpatialShiftLin S 0 f = f := by
  have h : osSpatialShiftLin S 0 = LinearMap.id := by
    ext x; simp [osSpatialShiftLin, S.spatial_zero]
  rw [h, LinearMap.id_apply]

lemma osSpatialShiftLin_add (a b : Fin 3 → ℤ) (f : ι →₀ ℂ) :
    osSpatialShiftLin S (a + b) f = osSpatialShiftLin S a (osSpatialShiftLin S b f) := by
  have h : osSpatialShiftLin S (a + b) = (osSpatialShiftLin S a).comp (osSpatialShiftLin S b) := by
    ext x; simp [osSpatialShiftLin, S.spatial_add]
  rw [h, LinearMap.comp_apply]

lemma osSpatialShiftLin_comm_time (a : Fin 3 → ℤ) (k : ℕ) (f : ι →₀ ℂ) :
    osSpatialShiftLin S a (osTimeShiftLin D k f) = osTimeShiftLin D k (osSpatialShiftLin S a f) := by
  have h : (osSpatialShiftLin S a).comp (osTimeShiftLin D k) =
      (osTimeShiftLin D k).comp (osSpatialShiftLin S a) := by
    ext x; simp [osSpatialShiftLin, osTimeShiftLin, S.spatial_comm_time]
  exact congrFun (congrArg DFunLike.coe h) f

theorem osInner_spatialShift_isometry (a : Fin 3 → ℤ) (f g : ι →₀ ℂ) :
    osInner D (osSpatialShiftLin S a f) (osSpatialShiftLin S a g) = osInner D f g := by
  unfold osInner
  change (Finsupp.mapDomain (S.spatialShift a) f).sum (fun x c =>
      (Finsupp.mapDomain (S.spatialShift a) g).sum _) = _
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp)
    (fun _ _ _ => by simp [add_mul, Finsupp.sum_add])]
  refine Finsupp.sum_congr fun x _ => ?_
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [mul_add, add_mul])]
  exact Finsupp.sum_congr fun y _ => by rw [S.spatial_isom a x y]

private def preOSSpatialLin (a : Fin 3 → ℤ) : OSPreHilbertC D →ₗ[ℂ] OSPreHilbertC D :=
  (osNull D).liftQ ((osPreEmbed D).comp (osSpatialShiftLin S a)) fun f hf =>
    LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero (osNull D)).mpr (by
      change osInner D (osSpatialShiftLin S a f) (osSpatialShiftLin S a f) = 0
      rw [osInner_spatialShift_isometry S a f f]; exact hf))

private lemma preOSSpatialLin_norm (a : Fin 3 → ℤ) (u : OSPreHilbertC D) :
    ‖preOSSpatialLin S a u‖ = ‖u‖ := by
  rcases Submodule.Quotient.mk_surjective _ u with ⟨f, rfl⟩
  have hEq : ∀ g : ι →₀ ℂ, ‖osPreEmbed D g‖ ^ 2 = (osInner D g g).re := fun g => by
    rw [← osEmbed_norm_sq D g]
    exact congrArg (· ^ 2) ((UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := OSPreHilbertC D)).norm_map _).symm
  have hSq : ‖preOSSpatialLin S a (osPreEmbed D f)‖ ^ 2 = ‖osPreEmbed D f‖ ^ 2 := by
    change ‖osPreEmbed D (osSpatialShiftLin S a f)‖ ^ 2 = ‖osPreEmbed D f‖ ^ 2
    rw [hEq, hEq, osInner_spatialShift_isometry S a f f]
  change ‖preOSSpatialLin S a (osPreEmbed D f)‖ = ‖osPreEmbed D f‖
  nlinarith [norm_nonneg (preOSSpatialLin S a (osPreEmbed D f)), norm_nonneg (osPreEmbed D f)]

private def osSpatialShiftCLM (a : Fin 3 → ℤ) : OSHilbertC D →L[ℂ] OSHilbertC D :=
  ((UniformSpace.Completion.toComplL (𝕜 := ℂ)).comp
    ((preOSSpatialLin S a).mkContinuous 1 (fun u => by rw [one_mul, preOSSpatialLin_norm]))).extend
      (UniformSpace.Completion.toComplL (𝕜 := ℂ))

private lemma osSpatialShiftCLM_osEmbed (a : Fin 3 → ℤ) (f : ι →₀ ℂ) :
    osSpatialShiftCLM S a (osEmbed D f) = osEmbed D (osSpatialShiftLin S a f) :=
  ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) (osPreEmbed D f)

private lemma osSpatialShiftCLM_norm (a : Fin 3 → ℤ) (u : OSHilbertC D) :
    ‖osSpatialShiftCLM S a u‖ = ‖u‖ := by
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq (osSpatialShiftCLM S a).continuous.norm continuous_norm) fun x => ?_
  change ‖osSpatialShiftCLM S a ((UniformSpace.Completion.toComplL (𝕜 := ℂ)) x)‖ = ‖(x : OSHilbertC D)‖
  unfold osSpatialShiftCLM
  rw [ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) x]
  simp only [ContinuousLinearMap.comp_apply, UniformSpace.Completion.coe_toComplL,
    UniformSpace.Completion.norm_coe, LinearMap.mkContinuous_apply]
  exact preOSSpatialLin_norm S a x

private lemma osSpatialShiftCLM_zero (u : OSHilbertC D) : osSpatialShiftCLM S 0 u = u := by
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq (osSpatialShiftCLM S 0).continuous continuous_id) fun x => ?_
  rcases Submodule.Quotient.mk_surjective _ x with ⟨f, rfl⟩
  change osSpatialShiftCLM S 0 (osEmbed D f) = osEmbed D f
  rw [osSpatialShiftCLM_osEmbed, osSpatialShiftLin_zero]

private lemma osSpatialShiftCLM_add (a b : Fin 3 → ℤ) (u : OSHilbertC D) :
    osSpatialShiftCLM S (a + b) u = osSpatialShiftCLM S a (osSpatialShiftCLM S b u) := by
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq (osSpatialShiftCLM S (a + b)).continuous
      ((osSpatialShiftCLM S a).continuous.comp (osSpatialShiftCLM S b).continuous)) fun x => ?_
  rcases Submodule.Quotient.mk_surjective _ x with ⟨f, rfl⟩
  change osSpatialShiftCLM S (a + b) (osEmbed D f) =
    osSpatialShiftCLM S a (osSpatialShiftCLM S b (osEmbed D f))
  rw [osSpatialShiftCLM_osEmbed, osSpatialShiftCLM_osEmbed, osSpatialShiftCLM_osEmbed,
    osSpatialShiftLin_add]

/-- **3D Spatial Translation Unitary Operator** `U_a : OSHilbertC D ≃ₗᵢ[ℂ] OSHilbertC D`. -/
def osSpatialShift (a : Fin 3 → ℤ) : OSHilbertC D ≃ₗᵢ[ℂ] OSHilbertC D where
  toLinearEquiv :=
    { toFun := osSpatialShiftCLM S a
      invFun := osSpatialShiftCLM S (-a)
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun u => by rw [← osSpatialShiftCLM_add, neg_add_cancel, osSpatialShiftCLM_zero]
      right_inv := fun u => by rw [← osSpatialShiftCLM_add, add_neg_cancel, osSpatialShiftCLM_zero] }
  norm_map' := osSpatialShiftCLM_norm S a

/-- Linear isometry view `U_a : OSHilbertC D →ₗᵢ[ℂ] OSHilbertC D` of `osSpatialShift S a`. -/
def osSpatialShiftIsometry (a : Fin 3 → ℤ) : OSHilbertC D →ₗᵢ[ℂ] OSHilbertC D :=
  (osSpatialShift S a).toLinearIsometry

@[simp] theorem osSpatialShift_osEmbed (a : Fin 3 → ℤ) (f : ι →₀ ℂ) :
    osSpatialShift S a (osEmbed D f) = osEmbed D (osSpatialShiftLin S a f) :=
  osSpatialShiftCLM_osEmbed S a f

theorem osSpatialShift_zero : osSpatialShift S 0 = LinearIsometryEquiv.refl ℂ (OSHilbertC D) :=
  LinearIsometryEquiv.ext (osSpatialShiftCLM_zero S)

theorem osSpatialShift_add (a b : Fin 3 → ℤ) (u : OSHilbertC D) :
    osSpatialShift S (a + b) u = osSpatialShift S a (osSpatialShift S b u) :=
  osSpatialShiftCLM_add S a b u

theorem osSpatialShift_symm (a : Fin 3 → ℤ) :
    (osSpatialShift S a).symm = osSpatialShift S (-a) :=
  LinearIsometryEquiv.ext fun _ => rfl

theorem osSpatialShift_surjective (a : Fin 3 → ℤ) : Function.Surjective (osSpatialShift S a) :=
  (osSpatialShift S a).surjective

@[simp] theorem osSpatialShift_vacuum (a : Fin 3 → ℤ) :
    osSpatialShift S a (osVacuum D) = osVacuum D := by
  rw [osVacuum, osSpatialShift_osEmbed, osSpatialShiftLin_single, S.spatial_zero_elem]

theorem osSpatialShift_comm_transferOp (a : Fin 3 → ℤ) (t : ℕ) (u : OSHilbertC D) :
    osSpatialShift S a (osTransferOp D t u) = osTransferOp D t (osSpatialShift S a u) := by
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq ((osSpatialShift S a).continuous.comp (osTransferOp D t).continuous)
      ((osTransferOp D t).continuous.comp (osSpatialShift S a).continuous)) fun x => ?_
  rcases Submodule.Quotient.mk_surjective _ x with ⟨f, rfl⟩
  change osSpatialShift S a (osTransferOp D t (osEmbed D f)) =
    osTransferOp D t (osSpatialShift S a (osEmbed D f))
  rw [osTransferOp_osEmbed, osSpatialShift_osEmbed, osSpatialShift_osEmbed,
    osTransferOp_osEmbed, osSpatialShiftLin_comm_time]

/-- Exact intertwining between 3D spatial unitaries and the canonical link-midpoint contraction `ι`. -/
theorem osLinkMidContraction_comm_spatialShift {ι₁ : Type*} {D₁ : OSKernelData ι₁}
    (B : OSLinkMidBridge D D₁) (S₁ : OSSpatialSymmetry D₁)
    (hStep : ∀ (a : Fin 3 → ℤ) (x : ι), B.step (S.spatialShift a x) = S₁.spatialShift a (B.step x))
    (a : Fin 3 → ℤ) (v : OSHilbertC D) :
    osSpatialShift S₁ a (osLinkMidContraction B v) =
      osLinkMidContraction B (osSpatialShift S a v) := by
  refine UniformSpace.Completion.induction_on v
    (isClosed_eq ((osSpatialShift S₁ a).continuous.comp (osLinkMidContraction B).continuous)
      ((osLinkMidContraction B).continuous.comp (osSpatialShift S a).continuous)) fun x => ?_
  rcases Submodule.Quotient.mk_surjective _ x with ⟨f, rfl⟩
  change osSpatialShift S₁ a (osLinkMidContraction B (osEmbed D f)) =
    osLinkMidContraction B (osSpatialShift S a (osEmbed D f))
  rw [osLinkMidContraction_osEmbed, osSpatialShift_osEmbed, osSpatialShift_osEmbed,
    osLinkMidContraction_osEmbed]
  congr 1
  have hLin : (osSpatialShiftLin S₁ a).comp (osStepLin B) =
      (osStepLin B).comp (osSpatialShiftLin S a) := by
    ext y; simp [osSpatialShiftLin, osStepLin, hStep]
  exact congrFun (congrArg DFunLike.coe hLin) f

end SpatialUnitaries

end
end SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
