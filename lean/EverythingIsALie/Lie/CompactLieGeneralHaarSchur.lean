/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Lie.CompactLieBurnsideBrauerIrreps
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# General Compact Lie Group Schur's Lemma and Mathlib Haar–Schur Character Orthogonality

Provides the polymorphic Schur and Haar–Schur layer for compact connected matrix Lie groups:
1. **Restricted Unitary Subrepresentations** (`tensorPowSubRep`, `tensorPowSubRep_unitary`,
   `continuous_tensorPowSubRep_clm`, `continuous_rep_char`, `rep_char_conj`, `unitary_rep_char_inv`).
2. **Group-to-Lie Differentiation** (`tensorPow_equivariant_lie_of_group`) and **Complex Eigenvalue
   Schur's Lemma** (`lie_schur_self`, `lie_schur_ne`).
3. **General Mathlib Haar–Schur Character Orthogonality** (`compact_lie_haar_schur_self`,
   `compact_lie_haar_schur_ne`) for any compact topological group `(G, μ)` with left-invariant
   Borel probability measure `μ`.
-/

namespace EverythingIsALie.Lie.CompactLieGeneralHaar

open scoped Matrix BigOperators
open LieAlgebra LieModule Module MeasureTheory EverythingIsALie.Lie
noncomputable section

/-! ### 1. Restricted Unitary Subrepresentations, Differentiation, and Complex Schur's Lemma -/

/-- Convenience abbreviation for `LieSubmodule ℂ L (TensorPowSpace ι k)` under `tensorPowLieRingModule`. -/
abbrev TensorPowLieSubmodule {L ι : Type*} [LieRing L] [LieAlgebra ℂ L] [Fintype ι] [DecidableEq ι]
    (ρL : L →ₗ[ℂ] Matrix ι ι ℂ) (hρL_lie : ∀ X Y, ρL ⁅X, Y⁆ = ρL X * ρL Y - ρL Y * ρL X) (k : ℕ) : Type _ :=
  letI := tensorPowLieRingModule ρL hρL_lie k
  letI := tensorPowLieModule ρL hρL_lie k
  LieSubmodule ℂ L (TensorPowSpace ι k)

/-- Restricted unitary group representation on a `G`-invariant subspace `W ⊆ TensorPowSpace ι k`. -/
def tensorPowSubRep {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (ρG : G →* Matrix.unitaryGroup ι ℂ) (k : ℕ) (W : Submodule ℂ (TensorPowSpace ι k))
    (hW : ∀ g : G, ∀ v ∈ W, Matrix.toEuclideanLin (tensorPowMat k (ρG g).1) v ∈ W) :
    G →* Module.End ℂ W where
  toFun g := (Matrix.toEuclideanLin (tensorPowMat k (ρG g).1)).restrict (hW g)
  map_one' := LinearMap.ext fun v => Subtype.ext <| WithLp.ofLp_injective _ <| by
    change tensorPowMat k (ρG 1).1 *ᵥ v.1.ofLp = v.1.ofLp
    rw [map_one]; change tensorPowMat k (1 : Matrix ι ι ℂ) *ᵥ v.1.ofLp = v.1.ofLp
    rw [tensorPowMat_one, Matrix.one_mulVec]
  map_mul' g h := LinearMap.ext fun v => Subtype.ext <| WithLp.ofLp_injective _ <| by
    change tensorPowMat k (ρG (g * h)).1 *ᵥ v.1.ofLp =
      tensorPowMat k (ρG g).1 *ᵥ (tensorPowMat k (ρG h).1 *ᵥ v.1.ofLp)
    rw [map_mul]; change tensorPowMat k ((ρG g).1 * (ρG h).1) *ᵥ v.1.ofLp = _
    rw [tensorPowMat_mul, Matrix.mulVec_mulVec]

lemma tensorPowSubRep_unitary {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (ρG : G →* Matrix.unitaryGroup ι ℂ) (k : ℕ) (W : Submodule ℂ (TensorPowSpace ι k))
    (hW : ∀ g : G, ∀ v ∈ W, Matrix.toEuclideanLin (tensorPowMat k (ρG g).1) v ∈ W)
    (g : G) (u v : W) :
    inner ℂ (tensorPowSubRep ρG k W hW g u) (tensorPowSubRep ρG k W hW g v) = inner ℂ u v := by
  change inner ℂ (Matrix.toEuclideanLin (tensorPowMat k (ρG g).1) u.1)
      (Matrix.toEuclideanLin (tensorPowMat k (ρG g).1) v.1) = inner ℂ u.1 v.1
  rw [inner_toEuclideanLin_conjTranspose]
  have h1 : Matrix.toEuclideanLin (tensorPowMat k (ρG g).1)ᴴ
      (Matrix.toEuclideanLin (tensorPowMat k (ρG g).1) v.1) = v.1 := WithLp.ofLp_injective _ <| by
    change (tensorPowMat k (ρG g).1)ᴴ *ᵥ (tensorPowMat k (ρG g).1 *ᵥ v.1.ofLp) = v.1.ofLp
    rw [Matrix.mulVec_mulVec, tensorPowMat_conjTranspose, ← tensorPowMat_mul]
    have hu : (ρG g).1ᴴ * (ρG g).1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (ρG g).2
    rw [hu, tensorPowMat_one, Matrix.one_mulVec]
  rw [h1]

theorem continuous_tensorPowSubRep_clm {G ι : Type*} [Group G] [TopologicalSpace G]
    [Fintype ι] [DecidableEq ι]
    (ρG : G →* Matrix.unitaryGroup ι ℂ) (hρG_cont : ∀ a b, Continuous fun g : G => (ρG g).1 a b)
    (k : ℕ) (W : Submodule ℂ (TensorPowSpace ι k))
    (hW : ∀ g : G, ∀ v ∈ W, Matrix.toEuclideanLin (tensorPowMat k (ρG g).1) v ∈ W) :
    Continuous (fun g : G => LinearMap.toContinuousLinearMap (tensorPowSubRep ρG k W hW g)) := by
  let toEndW : (TensorPowIdx ι k → TensorPowIdx ι k → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] W) :=
    { toFun := fun M => W.orthogonalProjectionOnto.toLinearMap.comp ((Matrix.toEuclideanLin (Matrix.of M)).comp W.subtype)
      map_add' := fun M₁ M₂ => LinearMap.ext fun v => by
        change W.orthogonalProjectionOnto (Matrix.toEuclideanLin (Matrix.of M₁ + Matrix.of M₂) v.1) = _
        rw [map_add, LinearMap.add_apply, map_add]; rfl
      map_smul' := fun c M => LinearMap.ext fun v => by
        change W.orthogonalProjectionOnto (Matrix.toEuclideanLin (c • Matrix.of M) v.1) = _
        rw [map_smul, LinearMap.smul_apply, map_smul]; rfl }
  let L : (TensorPowIdx ι k → TensorPowIdx ι k → ℂ) →L[ℂ] (W →L[ℂ] W) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => LinearMap.toContinuousLinearMap (toEndW M)
        map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => by simp [map_add]
        map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => by simp [map_smul] }
  have heq : (fun g : G => LinearMap.toContinuousLinearMap (tensorPowSubRep ρG k W hW g)) =
      fun g => L (fun α β => tensorPowMat k (ρG g).1 α β) := funext fun g => ContinuousLinearMap.ext fun v => by
    change tensorPowSubRep ρG k W hW g v = W.orthogonalProjectionOnto (Matrix.toEuclideanLin (tensorPowMat k (ρG g).1) v.1)
    exact (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (tensorPowSubRep ρG k W hW g v)).symm
  rw [heq]
  exact L.continuous.comp (continuous_pi fun α => continuous_pi fun β => by
    change Continuous fun g : G => ∏ i : Fin k, (ρG g).1 (α i) (β i)
    exact continuous_finsetProd _ fun i _ => hρG_cont (α i) (β i))

lemma continuous_rep_char {G W : Type*} [TopologicalSpace G]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (ρ : G → Module.End ℂ W) (hcont : Continuous fun g => LinearMap.toContinuousLinearMap (ρ g)) :
    Continuous (fun g : G => LinearMap.trace ℂ W (ρ g)) := by
  let trL : (W →L[ℂ] W) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ W).comp (ContinuousLinearMap.coeLM ℂ))
  exact trL.continuous.comp hcont

lemma rep_char_conj {G W : Type*} [Group G] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : G →* Module.End ℂ W) (g h : G) :
    LinearMap.trace ℂ W (ρ (h * g * h⁻¹)) = LinearMap.trace ℂ W (ρ g) := by
  rw [map_mul ρ, map_mul ρ, LinearMap.trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul]

lemma unitary_rep_char_inv {G W : Type*} [Group G]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (ρ : G →* Module.End ℂ W) (hunit : ∀ g (u v : W), inner ℂ (ρ g u) (ρ g v) = inner ℂ u v) (g : G) :
    LinearMap.trace ℂ W (ρ g⁻¹) = star (LinearMap.trace ℂ W (ρ g)) := by
  let b := stdOrthonormalBasis ℂ W
  have htr (x : G) : LinearMap.trace ℂ W (ρ x) = ∑ i, inner ℂ (b i) (ρ x (b i)) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply, b.coe_toBasis]
  rw [htr g⁻¹, htr g, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hu := hunit g (b i) (ρ g⁻¹ (b i))
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at hu
  rw [← hu, Complex.star_def, inner_conj_symm]

/-- Conjugation of `tensorPowSubRep` onto the coordinate space `Fin (finrank ℂ W) → ℂ`. -/
def conjSubRepToFin {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (ρG : G →* Matrix.unitaryGroup ι ℂ) (k : ℕ) (W : Submodule ℂ (TensorPowSpace ι k))
    (hW : ∀ g : G, ∀ v ∈ W, Matrix.toEuclideanLin (tensorPowMat k (ρG g).1) v ∈ W) :
    G →* Module.End ℂ (Fin (Module.finrank ℂ W) → ℂ) :=
  let e := (Module.finBasis ℂ W).equivFun
  { toFun := fun g => e.conj (tensorPowSubRep ρG k W hW g)
    map_one' := LinearMap.ext fun x => by
      change e (tensorPowSubRep ρG k W hW 1 (e.symm x)) = x
      rw [map_one, Module.End.one_apply, e.apply_symm_apply]
    map_mul' := fun g h => LinearMap.ext fun x => by
      change e (tensorPowSubRep ρG k W hW (g * h) (e.symm x)) =
        e (tensorPowSubRep ρG k W hW g (e.symm (e (tensorPowSubRep ρG k W hW h (e.symm x)))))
      rw [e.symm_apply_apply, map_mul, Module.End.mul_apply] }

lemma continuous_conjSubRepToFin {G ι : Type*} [Group G] [TopologicalSpace G]
    [Fintype ι] [DecidableEq ι]
    (ρG : G →* Matrix.unitaryGroup ι ℂ) (hρG_cont : ∀ a b, Continuous fun g : G => (ρG g).1 a b)
    (k : ℕ) (W : Submodule ℂ (TensorPowSpace ι k))
    (hW : ∀ g : G, ∀ v ∈ W, Matrix.toEuclideanLin (tensorPowMat k (ρG g).1) v ∈ W) :
    Continuous (fun g : G => LinearMap.toContinuousLinearMap (conjSubRepToFin ρG k W hW g)) := by
  let e := (Module.finBasis ℂ W).equivFun
  let toEndF : (TensorPowIdx ι k → TensorPowIdx ι k → ℂ) →ₗ[ℂ]
      ((Fin (Module.finrank ℂ W) → ℂ) →ₗ[ℂ] (Fin (Module.finrank ℂ W) → ℂ)) :=
    { toFun := fun M => e.toLinearMap.comp (W.orthogonalProjectionOnto.toLinearMap.comp
        ((Matrix.toEuclideanLin (Matrix.of M)).comp (W.subtype.comp e.symm.toLinearMap)))
      map_add' := fun M₁ M₂ => LinearMap.ext fun x => by
        change e (W.orthogonalProjectionOnto (Matrix.toEuclideanLin (Matrix.of M₁ + Matrix.of M₂) (e.symm x).1)) = _
        rw [map_add, LinearMap.add_apply, map_add, map_add]; rfl
      map_smul' := fun c M => LinearMap.ext fun x => by
        change e (W.orthogonalProjectionOnto (Matrix.toEuclideanLin (c • Matrix.of M) (e.symm x).1)) = _
        rw [map_smul, LinearMap.smul_apply, map_smul, map_smul]; rfl }
  let L : (TensorPowIdx ι k → TensorPowIdx ι k → ℂ) →L[ℂ]
      ((Fin (Module.finrank ℂ W) → ℂ) →L[ℂ] (Fin (Module.finrank ℂ W) → ℂ)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => LinearMap.toContinuousLinearMap (toEndF M)
        map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => by simp [map_add]
        map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => by simp [map_smul] }
  have heq : (fun g : G => LinearMap.toContinuousLinearMap (conjSubRepToFin ρG k W hW g)) =
      fun g => L (fun α β => tensorPowMat k (ρG g).1 α β) := funext fun g => ContinuousLinearMap.ext fun x => by
    change e (tensorPowSubRep ρG k W hW g (e.symm x)) =
      e (W.orthogonalProjectionOnto (Matrix.toEuclideanLin (tensorPowMat k (ρG g).1) (e.symm x).1))
    exact congrArg e (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (tensorPowSubRep ρG k W hW g (e.symm x))).symm
  rw [heq]
  exact L.continuous.comp (continuous_pi fun α => continuous_pi fun β => by
    change Continuous fun g : G => ∏ i : Fin k, (ρG g).1 (α i) (β i)
    exact continuous_finsetProd _ fun i _ => hρG_cont (α i) (β i))

lemma tensorPowSubRep_char_inv {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (ρG : G →* Matrix.unitaryGroup ι ℂ) (k : ℕ) (W : Submodule ℂ (TensorPowSpace ι k))
    (hW : ∀ g : G, ∀ v ∈ W, Matrix.toEuclideanLin (tensorPowMat k (ρG g).1) v ∈ W) (g : G) :
    LinearMap.trace ℂ W (tensorPowSubRep ρG k W hW g⁻¹) =
      star (LinearMap.trace ℂ W (tensorPowSubRep ρG k W hW g)) := by
  let b := stdOrthonormalBasis ℂ W
  have htr (x : G) : LinearMap.trace ℂ W (tensorPowSubRep ρG k W hW x) =
      ∑ i, inner ℂ (b i) (tensorPowSubRep ρG k W hW x (b i)) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply, b.coe_toBasis]
  rw [htr g⁻¹, htr g, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hu := tensorPowSubRep_unitary ρG k W hW g (b i) (tensorPowSubRep ρG k W hW g⁻¹ (b i))
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at hu
  rw [← hu, Complex.star_def, inner_conj_symm]

lemma trace_conjSubRepToFin {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (ρG : G →* Matrix.unitaryGroup ι ℂ) (k : ℕ) (W : Submodule ℂ (TensorPowSpace ι k))
    (hW : ∀ g : G, ∀ v ∈ W, Matrix.toEuclideanLin (tensorPowMat k (ρG g).1) v ∈ W) (g : G) :
    LinearMap.trace ℂ (Fin (Module.finrank ℂ W) → ℂ) (conjSubRepToFin ρG k W hW g) =
      LinearMap.trace ℂ W (tensorPowSubRep ρG k W hW g) :=
  LinearMap.trace_conj' (tensorPowSubRep ρG k W hW g) (Module.finBasis ℂ W).equivFun

/-- Any `G`-equivariant linear map between `G`-invariant `L`-submodules of tensor powers is
`L`-equivariant whenever tangent vectors of 1-parameter subgroups span `L` over `ℂ`. -/
theorem tensorPow_equivariant_lie_of_group {G L ι : Type*} [Group G] [LieRing L] [LieAlgebra ℂ L]
    [Fintype ι] [DecidableEq ι]
    (ρG : G →* Matrix.unitaryGroup ι ℂ)
    (ρL : L →ₗ[ℂ] Matrix ι ι ℂ) (hρL_lie : ∀ X Y, ρL ⁅X, Y⁆ = ρL X * ρL Y - ρL Y * ρL X)
    (hspan : Submodule.span ℂ {X : L | ∃ γ : ℝ → G, γ 0 = 1 ∧ (∀ s t, γ (s + t) = γ s * γ t) ∧
      ∀ a b, HasDerivAt (fun t : ℝ => (ρG (γ t)).1 a b) (ρL X a b) 0} = ⊤)
    (k₁ k₂ : ℕ) :
    letI := tensorPowLieRingModule ρL hρL_lie k₁
    letI := tensorPowLieModule ρL hρL_lie k₁
    letI := tensorPowLieRingModule ρL hρL_lie k₂
    letI := tensorPowLieModule ρL hρL_lie k₂
    ∀ (W₁ : LieSubmodule ℂ L (TensorPowSpace ι k₁)) (W₂ : LieSubmodule ℂ L (TensorPowSpace ι k₂))
      (hW₁ : ∀ g : G, ∀ v ∈ W₁.toSubmodule, Matrix.toEuclideanLin (tensorPowMat k₁ (ρG g).1) v ∈ W₁.toSubmodule)
      (hW₂ : ∀ g : G, ∀ v ∈ W₂.toSubmodule, Matrix.toEuclideanLin (tensorPowMat k₂ (ρG g).1) v ∈ W₂.toSubmodule)
      (T : W₁.toSubmodule →ₗ[ℂ] W₂.toSubmodule),
      (∀ g : G, T.comp (tensorPowSubRep ρG k₁ W₁.toSubmodule hW₁ g) =
        (tensorPowSubRep ρG k₂ W₂.toSubmodule hW₂ g).comp T) →
      ∀ (Z : L) (v : W₁.toSubmodule),
        (T ⟨Matrix.toEuclideanLin (tensorPowLieMat k₁ (ρL Z)) v.1, W₁.lie_mem (x := Z) v.2⟩).1 =
          Matrix.toEuclideanLin (tensorPowLieMat k₂ (ρL Z)) (T v).1 := by
  let _ := tensorPowLieRingModule ρL hρL_lie k₁; let _ := tensorPowLieModule ρL hρL_lie k₁
  let _ := tensorPowLieRingModule ρL hρL_lie k₂; let _ := tensorPowLieModule ρL hρL_lie k₂
  intro W₁ W₂ hW₁ hW₂ T hcomm
  have hpath (X : L) (γ : ℝ → G) (hγ0 : γ 0 = 1) (hγadd : ∀ s t, γ (s + t) = γ s * γ t)
      (hγd : ∀ a b, HasDerivAt (fun t : ℝ => (ρG (γ t)).1 a b) (ρL X a b) 0) (v : W₁.toSubmodule) :
      (T ⟨Matrix.toEuclideanLin (tensorPowLieMat k₁ (ρL X)) v.1, W₁.lie_mem (x := X) v.2⟩).1 =
        Matrix.toEuclideanLin (tensorPowLieMat k₂ (ρL X)) (T v).1 := by
    have hP (k : ℕ) (w : TensorPowSpace ι k) :
        HasDerivAt (fun t : ℝ => Matrix.toEuclideanLin (tensorPowMat k (ρG (γ t)).1) w)
          (Matrix.toEuclideanLin (tensorPowLieMat k (ρL X)) w) 0 := by
      let A : TensorPowSpace ι k →L[ℂ] TensorPowSpace ι k :=
        LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (tensorPowLieMat k (ρL X)))
      have hfun : (fun t : ℝ => Matrix.toEuclideanLin (tensorPowMat k (ρG (γ t)).1) w) =
          fun t => NormedSpace.exp (t • A) w := funext fun t => by
        change (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (tensorPowMat k (ρG (γ t)).1))) w = _
        rw [tensorPowAct_eq_exp k (γ := fun u => (ρG (γ u)).1) (X := ρL X)
          (by rw [hγ0, map_one]; rfl) (fun s u => by rw [hγadd s u, map_mul]; rfl) hγd t]
      rw [hfun]
      refine (((ContinuousLinearMap.apply ℂ (TensorPowSpace ι k) w).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_exp_smul_const' A 0)).congr_deriv ?_
      change (A * NormedSpace.exp ((0 : ℝ) • A)) w = A w; rw [zero_smul ℝ A, NormedSpace.exp_zero, mul_one]
    let T_ext : TensorPowSpace ι k₁ →L[ℂ] TensorPowSpace ι k₂ :=
      (W₂.toSubmodule.subtypeL.comp (LinearMap.toContinuousLinearMap T)).comp W₁.toSubmodule.orthogonalProjectionOnto
    have hT_ext (u : W₁.toSubmodule) : T_ext u.1 = (T u).1 := by
      change (T (W₁.toSubmodule.orthogonalProjectionOnto u.1)).1 = (T u).1
      rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u]
    have hL : HasDerivAt (fun t : ℝ => T_ext (Matrix.toEuclideanLin (tensorPowMat k₁ (ρG (γ t)).1) v.1))
        (T_ext (Matrix.toEuclideanLin (tensorPowLieMat k₁ (ρL X)) v.1)) 0 :=
      (T_ext.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hP k₁ v.1)
    have hR : HasDerivAt (fun t : ℝ => Matrix.toEuclideanLin (tensorPowMat k₂ (ρG (γ t)).1) (T v).1)
        (Matrix.toEuclideanLin (tensorPowLieMat k₂ (ρL X)) (T v).1) 0 := hP k₂ (T v).1
    have hfun : (fun t : ℝ => T_ext (Matrix.toEuclideanLin (tensorPowMat k₁ (ρG (γ t)).1) v.1)) =
        fun t => Matrix.toEuclideanLin (tensorPowMat k₂ (ρG (γ t)).1) (T v).1 := funext fun t => by
      have h1 := congrArg Subtype.val (LinearMap.congr_fun (hcomm (γ t)) v)
      change (T (tensorPowSubRep ρG k₁ W₁.toSubmodule hW₁ (γ t) v)).1 =
        Matrix.toEuclideanLin (tensorPowMat k₂ (ρG (γ t)).1) (T v).1 at h1
      rw [← h1, ← hT_ext]; rfl
    rw [hfun] at hL
    exact (hT_ext ⟨Matrix.toEuclideanLin (tensorPowLieMat k₁ (ρL X)) v.1, W₁.lie_mem (x := X) v.2⟩).symm.trans (hL.unique hR)
  intro Z v
  have hmem : Z ∈ Submodule.span ℂ {X : L | ∃ γ : ℝ → G, γ 0 = 1 ∧ (∀ s t, γ (s + t) = γ s * γ t) ∧
      ∀ a b, HasDerivAt (fun t : ℝ => (ρG (γ t)).1 a b) (ρL X a b) 0} := hspan.symm ▸ Submodule.mem_top
  exact Submodule.span_induction
    (p := fun Y _ => ∀ w : W₁.toSubmodule,
      (T ⟨Matrix.toEuclideanLin (tensorPowLieMat k₁ (ρL Y)) w.1, W₁.lie_mem (x := Y) w.2⟩).1 =
        Matrix.toEuclideanLin (tensorPowLieMat k₂ (ρL Y)) (T w).1)
    (by rintro X ⟨γ, hγ0, hγadd, hγd⟩; exact hpath X γ hγ0 hγadd hγd)
    (fun w => by
      have h0 : (⟨Matrix.toEuclideanLin (tensorPowLieMat k₁ (ρL 0)) w.1, W₁.lie_mem (x := 0) w.2⟩ : W₁.toSubmodule) = 0 :=
        Subtype.ext (by change ⁅(0 : L), w.1⁆ = 0; rw [zero_lie])
      rw [h0, map_zero]; change 0 = ⁅(0 : L), (T w).1⁆; rw [zero_lie])
    (fun X Y _ _ h1 h2 w => by
      have hadd : (⟨Matrix.toEuclideanLin (tensorPowLieMat k₁ (ρL (X + Y))) w.1, W₁.lie_mem (x := X + Y) w.2⟩ : W₁.toSubmodule) =
          ⟨Matrix.toEuclideanLin (tensorPowLieMat k₁ (ρL X)) w.1, W₁.lie_mem (x := X) w.2⟩ +
          ⟨Matrix.toEuclideanLin (tensorPowLieMat k₁ (ρL Y)) w.1, W₁.lie_mem (x := Y) w.2⟩ :=
        Subtype.ext (by change ⁅X + Y, w.1⁆ = ⁅X, w.1⁆ + ⁅Y, w.1⁆; rw [add_lie])
      rw [hadd, map_add]; change (T _).1 + (T _).1 = ⁅X + Y, (T w).1⁆; rw [add_lie, h1 w, h2 w]; rfl)
    (fun c X _ h1 w => by
      have hsm : (⟨Matrix.toEuclideanLin (tensorPowLieMat k₁ (ρL (c • X))) w.1, W₁.lie_mem (x := c • X) w.2⟩ : W₁.toSubmodule) =
          c • ⟨Matrix.toEuclideanLin (tensorPowLieMat k₁ (ρL X)) w.1, W₁.lie_mem (x := X) w.2⟩ :=
        Subtype.ext (by change ⁅c • X, w.1⁆ = c • ⁅X, w.1⁆; rw [smul_lie])
      rw [hsm, map_smul]; change c • (T _).1 = ⁅c • X, (T w).1⁆; rw [smul_lie, h1 w]; rfl) hmem v

/-- **Complex Eigenvalue Schur's Lemma (self):** any `L`-equivariant endomorphism of a
finite-dimensional irreducible complex `L`-module is a complex scalar multiple of `id`. -/
theorem lie_schur_self {L W : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [LieRingModule L W] [LieModule ℂ L W] [LieModule.IsIrreducible ℂ L W]
    (P : Module.End ℂ W) (hL : ∀ (Z : L) (v : W), P ⁅Z, v⁆ = ⁅Z, P v⁆) :
    ∃ c : ℂ, P = c • LinearMap.id := by
  have _ : Nontrivial W := by
    by_contra hnt; rw [not_nontrivial_iff_subsingleton] at hnt
    exact (IsSimpleOrder.bot_ne_top (α := LieSubmodule ℂ L W)) (Subsingleton.elim _ _)
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue P
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  refine ⟨c, ?_⟩
  let Q : Module.End ℂ W := P - c • LinearMap.id
  let K : LieSubmodule ℂ L W :=
    { toSubmodule := LinearMap.ker Q
      lie_mem := fun {Z w} hw => by
        change Q w = 0 at hw; change Q ⁅Z, w⁆ = 0
        have hQ : Q ⁅Z, w⁆ = ⁅Z, Q w⁆ := by
          simp only [Q, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hL, lie_sub, lie_smul]
        rw [hQ, hw, lie_zero] }
  have hvK : v ∈ K := by
    change P v - c • v = 0; rw [hv.apply_eq_smul, sub_self]
  have hK_ne_bot : K ≠ ⊥ := fun hbot => hv.right (by rwa [hbot, LieSubmodule.mem_bot] at hvK)
  have hK_top : K = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top K).resolve_left hK_ne_bot
  exact LinearMap.ext fun w => sub_eq_zero.mp (by rw [hK_top]; trivial : w ∈ K)

/-- **Schur's Lemma (distinct characters):** if `W₁, W₂` are `L`-irreducible and `T : W₁ →ₗ[ℂ] W₂`
is both `L`-equivariant and `G`-equivariant, and `ρ₁, ρ₂` have different traces at some `g₀ : G`,
then `T = 0`. -/
theorem lie_schur_ne {G L W₁ W₂ : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup W₁] [Module ℂ W₁] [FiniteDimensional ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₂]
    [LieRingModule L W₁] [LieModule ℂ L W₁] [LieModule.IsIrreducible ℂ L W₁]
    [LieRingModule L W₂] [LieModule ℂ L W₂] [LieModule.IsIrreducible ℂ L W₂]
    (ρ₁ : G → Module.End ℂ W₁) (ρ₂ : G → Module.End ℂ W₂)
    (T : W₁ →ₗ[ℂ] W₂) (hL : ∀ (Z : L) (v : W₁), T ⁅Z, v⁆ = ⁅Z, T v⁆)
    (hG : ∀ g : G, T.comp (ρ₁ g) = (ρ₂ g).comp T)
    (hdiff : ∃ g₀ : G, LinearMap.trace ℂ W₁ (ρ₁ g₀) ≠ LinearMap.trace ℂ W₂ (ρ₂ g₀)) :
    T = 0 := by
  by_contra hT0
  let K : LieSubmodule ℂ L W₁ :=
    { toSubmodule := LinearMap.ker T
      lie_mem := fun {Z v} hv => by change T v = 0 at hv; change T ⁅Z, v⁆ = 0; rw [hL Z v, hv, lie_zero] }
  let R : LieSubmodule ℂ L W₂ :=
    { toSubmodule := LinearMap.range T
      lie_mem := fun {Z _} ⟨v, hv⟩ => ⟨⁅Z, v⁆, by rw [hL Z v, hv]⟩ }
  have hKbot : K = ⊥ := (IsSimpleOrder.eq_bot_or_eq_top K).resolve_right fun htop =>
    hT0 (LinearMap.ext fun v => by have hv : v ∈ K := htop.symm ▸ trivial; exact hv)
  have hRtop : R = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top R).resolve_left fun hbot =>
    hT0 (LinearMap.ext fun v => by have hv : T v ∈ R := ⟨v, rfl⟩; rw [hbot, LieSubmodule.mem_bot] at hv; exact hv)
  let e : W₁ ≃ₗ[ℂ] W₂ := LinearEquiv.ofBijective T
    ⟨LinearMap.ker_eq_bot.mp (congrArg LieSubmodule.toSubmodule hKbot),
     LinearMap.range_eq_top.mp (congrArg LieSubmodule.toSubmodule hRtop)⟩
  obtain ⟨g₀, hne⟩ := hdiff
  have hconj : e.conj (ρ₁ g₀) = ρ₂ g₀ := LinearMap.ext fun w => by
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply]
    have hc := LinearMap.congr_fun (hG g₀) (e.symm w)
    change e (ρ₁ g₀ (e.symm w)) = ρ₂ g₀ (e (e.symm w)) at hc; rwa [e.apply_symm_apply] at hc
  exact hne ((LinearMap.trace_conj' (ρ₁ g₀) e).symm.trans (congrArg _ hconj))

/-! ### 2. General Mathlib Haar–Schur Character Orthogonality -/

private lemma haar_average_equivariant {G W₁ W₂ : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup W₁] [NormedSpace ℂ W₁] [FiniteDimensional ℂ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℂ W₂] [FiniteDimensional ℂ W₂]
    (μ : Measure G) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ]
    (ρ₁ : G →* Module.End ℂ W₁) (hρ₁ : Continuous fun g => LinearMap.toContinuousLinearMap (ρ₁ g))
    (ρ₂ : G →* Module.End ℂ W₂) (hρ₂ : Continuous fun g => LinearMap.toContinuousLinearMap (ρ₂ g))
    (A : W₁ →L[ℂ] W₂) :
    let F : G → (W₁ →L[ℂ] W₂) := fun g =>
      (LinearMap.toContinuousLinearMap (ρ₂ g)).comp (A.comp (LinearMap.toContinuousLinearMap (ρ₁ g⁻¹)))
    Integrable F μ ∧
    ∀ h : G, (∫ g : G, F g ∂μ).toLinearMap.comp (ρ₁ h) = (ρ₂ h).comp (∫ g : G, F g ∂μ).toLinearMap := by
  intro F
  have hcontF : Continuous F := by
    have h1 : Continuous (fun g : G => A.comp (LinearMap.toContinuousLinearMap (ρ₁ g⁻¹))) :=
      ((ContinuousLinearMap.compL ℂ W₁ W₁ W₂) A).continuous.comp (hρ₁.comp continuous_inv)
    exact (ContinuousLinearMap.compL ℂ W₁ W₂ W₂).continuous₂.comp (hρ₂.prodMk h1)
  have hInt : Integrable F μ := hcontF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hInt, fun h => ?_⟩
  let Φ : (W₁ →L[ℂ] W₂) →L[ℂ] (W₁ →L[ℂ] W₂) :=
    ((ContinuousLinearMap.compL ℂ W₁ W₂ W₂) (LinearMap.toContinuousLinearMap (ρ₂ h))).comp
      (((ContinuousLinearMap.compL ℂ W₁ W₁ W₂).flip) (LinearMap.toContinuousLinearMap (ρ₁ h⁻¹)))
  have hΦ_eq (g : G) : Φ (F g) = F (h * g) := ContinuousLinearMap.ext fun v => by
    change ρ₂ h (ρ₂ g (A (ρ₁ g⁻¹ (ρ₁ h⁻¹ v)))) = ρ₂ (h * g) (A (ρ₁ (h * g)⁻¹ v))
    rw [mul_inv_rev, map_mul ρ₂, map_mul ρ₁]; rfl
  have hinv : Φ (∫ g : G, F g ∂μ) = ∫ g : G, F g ∂μ := by
    rw [← Φ.integral_comp_comm hInt, show (fun g => Φ (F g)) = fun g => F (h * g) from funext hΦ_eq,
      integral_mul_left_eq_self F h]
  refine LinearMap.ext fun v => ?_
  have hv := congrArg (fun X : W₁ →L[ℂ] W₂ => X (ρ₁ h v)) hinv
  change ρ₂ h ((∫ g : G, F g ∂μ) (ρ₁ h⁻¹ (ρ₁ h v))) = (∫ g : G, F g ∂μ) (ρ₁ h v) at hv
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at hv
  exact hv.symm

private lemma haar_char_inner_eq_sum_P {G W₁ W₂ : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup W₁] [NormedSpace ℂ W₁] [FiniteDimensional ℂ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℂ W₂] [FiniteDimensional ℂ W₂]
    (μ : Measure G) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ]
    (ρ₁ : G →* Module.End ℂ W₁) (hρ₁ : Continuous fun g => LinearMap.toContinuousLinearMap (ρ₁ g))
    (hinv₁ : ∀ g : G, LinearMap.trace ℂ W₁ (ρ₁ g⁻¹) = star (LinearMap.trace ℂ W₁ (ρ₁ g)))
    (ρ₂ : G →* Module.End ℂ W₂) (hρ₂ : Continuous fun g => LinearMap.toContinuousLinearMap (ρ₂ g)) :
    let B₁ := Module.finBasis ℂ W₁
    let B₂ := Module.finBasis ℂ W₂
    let E (a : Fin (Module.finrank ℂ W₂)) (b : Fin (Module.finrank ℂ W₁)) : W₁ →L[ℂ] W₂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v => (B₁.repr v b) • B₂ a, map_add' := fun _ _ => by simp [add_smul], map_smul' := fun _ _ => by simp [smul_smul] }
    let P (a : Fin (Module.finrank ℂ W₂)) (b : Fin (Module.finrank ℂ W₁)) : W₁ →L[ℂ] W₂ :=
      ∫ g : G, (LinearMap.toContinuousLinearMap (ρ₂ g)).comp ((E a b).comp (LinearMap.toContinuousLinearMap (ρ₁ g⁻¹))) ∂μ
    ∑ a : Fin (Module.finrank ℂ W₂), ∑ b : Fin (Module.finrank ℂ W₁), B₂.repr (P a b (B₁ b)) a =
      ∫ g : G, star (LinearMap.trace ℂ W₁ (ρ₁ g)) * LinearMap.trace ℂ W₂ (ρ₂ g) ∂μ := by
  intro B₁ B₂ E P
  have hP_entry (a b) : B₂.repr (P a b (B₁ b)) a =
      ∫ g : G, B₁.repr (ρ₁ g⁻¹ (B₁ b)) b * B₂.repr (ρ₂ g (B₂ a)) a ∂μ := by
    let ev : (W₁ →L[ℂ] W₂) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun X => B₂.repr (X (B₁ b)) a, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp }
    have hcomm := ev.integral_comp_comm (haar_average_equivariant μ ρ₁ hρ₁ ρ₂ hρ₂ (E a b)).1
    refine hcomm.symm.trans (congrArg (fun f => ∫ g : G, f g ∂μ) (funext fun g => ?_))
    change B₂.repr (ρ₂ g ((B₁.repr (ρ₁ g⁻¹ (B₁ b)) b) • B₂ a)) a = _
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hcont_prod (a b) : Continuous (fun g : G => B₁.repr (ρ₁ g⁻¹ (B₁ b)) b * B₂.repr (ρ₂ g (B₂ a)) a) := by
    let ev₁ : (W₁ →L[ℂ] W₁) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun X => B₁.repr (X (B₁ b)) b, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp }
    let ev₂ : (W₂ →L[ℂ] W₂) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun X => B₂.repr (X (B₂ a)) a, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp }
    exact (ev₁.continuous.comp (hρ₁.comp continuous_inv)).mul (ev₂.continuous.comp hρ₂)
  simp_rw [hP_entry]
  have hinner (a) : (∑ b, ∫ g : G, B₁.repr (ρ₁ g⁻¹ (B₁ b)) b * B₂.repr (ρ₂ g (B₂ a)) a ∂μ) =
      ∫ g : G, ∑ b, B₁.repr (ρ₁ g⁻¹ (B₁ b)) b * B₂.repr (ρ₂ g (B₂ a)) a ∂μ :=
    (integral_finsetSum _ fun b _ => (hcont_prod a b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).symm
  simp_rw [hinner]
  rw [(integral_finsetSum _ fun a _ =>
    (continuous_finsetSum _ fun b _ => hcont_prod a b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).symm]
  congr 1; funext g
  rw [← hinv₁ g, LinearMap.trace_eq_matrix_trace ℂ B₁, LinearMap.trace_eq_matrix_trace ℂ B₂,
    Matrix.trace, Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by simp [Matrix.diag_apply, LinearMap.toMatrix_apply]

/-- **General Haar–Schur Norm-One Theorem:** for ANY compact group `(G, μ)` and ANY finite-dimensional
nontrivial continuous representation `ρ` with `Tr(ρ g⁻¹) = star (Tr(ρ g))` satisfying Group Schur's Lemma,
`∫ |χ_ρ|² ∂μ = 1`. -/
theorem compact_lie_haar_schur_self {G W : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] [Nontrivial W]
    (μ : Measure G) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ]
    (ρ : G →* Module.End ℂ W) (hρ : Continuous fun g => LinearMap.toContinuousLinearMap (ρ g))
    (hinv : ∀ g : G, LinearMap.trace ℂ W (ρ g⁻¹) = star (LinearMap.trace ℂ W (ρ g)))
    (hschur : ∀ P : Module.End ℂ W, (∀ g : G, P.comp (ρ g) = (ρ g).comp P) → ∃ c : ℂ, P = c • LinearMap.id) :
    ∫ g : G, star (LinearMap.trace ℂ W (ρ g)) * LinearMap.trace ℂ W (ρ g) ∂μ = 1 := by
  rw [← haar_char_inner_eq_sum_P μ ρ hρ hinv ρ hρ]
  let B := Module.finBasis ℂ W
  have hd_ne : (Module.finrank ℂ W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Module.finrank_pos_iff.mpr inferInstance).ne'
  let E (a b : Fin (Module.finrank ℂ W)) : W →L[ℂ] W := LinearMap.toContinuousLinearMap
    { toFun := fun v => (B.repr v b) • B a, map_add' := fun _ _ => by simp [add_smul], map_smul' := fun _ _ => by simp [smul_smul] }
  let P (a b : Fin (Module.finrank ℂ W)) : W →L[ℂ] W :=
    ∫ g : G, (LinearMap.toContinuousLinearMap (ρ g)).comp ((E a b).comp (LinearMap.toContinuousLinearMap (ρ g⁻¹))) ∂μ
  have hP_val (a b : Fin (Module.finrank ℂ W)) :
      B.repr (P a b (B b)) a = if a = b then (Module.finrank ℂ W : ℂ)⁻¹ else 0 := by
    obtain ⟨hInt, hcomm⟩ := haar_average_equivariant μ ρ hρ ρ hρ (E a b)
    obtain ⟨c, hc⟩ := hschur (P a b).toLinearMap hcomm
    let trL : (W →L[ℂ] W) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ W).comp (ContinuousLinearMap.coeLM ℂ))
    have htr_P : LinearMap.trace ℂ W (P a b).toLinearMap = LinearMap.trace ℂ W (E a b).toLinearMap := by
      have h1 := trL.integral_comp_comm hInt
      have hconst : (fun g : G => trL ((LinearMap.toContinuousLinearMap (ρ g)).comp ((E a b).comp (LinearMap.toContinuousLinearMap (ρ g⁻¹))))) =
          fun _ => LinearMap.trace ℂ W (E a b).toLinearMap := funext fun g => by
        change LinearMap.trace ℂ W (ρ g * ((E a b).toLinearMap * ρ g⁻¹)) = _
        rw [← mul_assoc, LinearMap.trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul]
      rw [hconst, integral_const, probReal_univ, one_smul] at h1; exact h1.symm
    have htr_E : LinearMap.trace ℂ W (E a b).toLinearMap = if a = b then 1 else 0 := by
      rw [LinearMap.trace_eq_matrix_trace ℂ B, Matrix.trace]
      have hdiag (k) : LinearMap.toMatrix B B (E a b).toLinearMap k k = if k = b ∧ k = a then 1 else 0 := by
        rw [LinearMap.toMatrix_apply]
        have hEk : (E a b).toLinearMap (B k) = (if k = b then (1 : ℂ) else 0) • B a := by
          change (B.repr (B k) b) • B a = _; rw [B.repr_self, Finsupp.single_apply, eq_comm]
        rw [hEk, map_smul, B.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
        by_cases hkb : k = b <;> by_cases hka : k = a <;> simp [hkb, hka, eq_comm]
      simp_rw [Matrix.diag_apply, hdiag]
      by_cases hab : a = b
      · subst hab; simp
      · rw [if_neg hab]; exact Finset.sum_eq_zero fun k _ => if_neg fun ⟨h1, h2⟩ => hab (h2.symm.trans h1)
    rw [hc, map_smul, LinearMap.trace_id, smul_eq_mul] at htr_P
    have hc_eq : c = (if a = b then (1 : ℂ) else 0) * (Module.finrank ℂ W : ℂ)⁻¹ := by
      rw [← htr_E, ← htr_P, mul_inv_cancel_right₀ hd_ne]
    have hPa : P a b (B b) = c • B b := LinearMap.congr_fun hc (B b)
    rw [hPa, map_smul, B.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, hc_eq]
    by_cases hab : a = b; · subst hab; simp
    · simp [hab, Ne.symm hab]
  change ∑ a, ∑ b, B.repr (P a b (B b)) a = 1
  simp_rw [hP_val]; simp [Finset.sum_ite_eq, mul_inv_cancel₀ hd_ne]

/-- **General Haar–Schur Orthogonality (distinct irreps):** if every `G`-equivariant linear map
`W₁ →ₗ[ℂ] W₂` is zero, then `∫ star(χ₁) * χ₂ ∂μ = 0`. -/
theorem compact_lie_haar_schur_ne {G W₁ W₂ : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup W₁] [NormedSpace ℂ W₁] [FiniteDimensional ℂ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℂ W₂] [FiniteDimensional ℂ W₂]
    (μ : Measure G) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ]
    (ρ₁ : G →* Module.End ℂ W₁) (hρ₁ : Continuous fun g => LinearMap.toContinuousLinearMap (ρ₁ g))
    (hinv₁ : ∀ g : G, LinearMap.trace ℂ W₁ (ρ₁ g⁻¹) = star (LinearMap.trace ℂ W₁ (ρ₁ g)))
    (ρ₂ : G →* Module.End ℂ W₂) (hρ₂ : Continuous fun g => LinearMap.toContinuousLinearMap (ρ₂ g))
    (hschur : ∀ T : W₁ →ₗ[ℂ] W₂, (∀ g : G, T.comp (ρ₁ g) = (ρ₂ g).comp T) → T = 0) :
    ∫ g : G, star (LinearMap.trace ℂ W₁ (ρ₁ g)) * LinearMap.trace ℂ W₂ (ρ₂ g) ∂μ = 0 := by
  rw [← haar_char_inner_eq_sum_P μ ρ₁ hρ₁ hinv₁ ρ₂ hρ₂]
  let B₁ := Module.finBasis ℂ W₁; let B₂ := Module.finBasis ℂ W₂
  let E (a : Fin (Module.finrank ℂ W₂)) (b : Fin (Module.finrank ℂ W₁)) : W₁ →L[ℂ] W₂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => (B₁.repr v b) • B₂ a, map_add' := fun _ _ => by simp [add_smul], map_smul' := fun _ _ => by simp [smul_smul] }
  let P (a : Fin (Module.finrank ℂ W₂)) (b : Fin (Module.finrank ℂ W₁)) : W₁ →L[ℂ] W₂ :=
    ∫ g : G, (LinearMap.toContinuousLinearMap (ρ₂ g)).comp ((E a b).comp (LinearMap.toContinuousLinearMap (ρ₁ g⁻¹))) ∂μ
  change ∑ a, ∑ b, B₂.repr (P a b (B₁ b)) a = 0
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  have hP0 : (P a b).toLinearMap = 0 := hschur (P a b).toLinearMap (haar_average_equivariant μ ρ₁ hρ₁ ρ₂ hρ₂ (E a b)).2
  have hPa : P a b (B₁ b) = 0 := LinearMap.congr_fun hP0 (B₁ b)
  rw [hPa, map_zero, Finsupp.zero_apply]

end
end EverythingIsALie.Lie.CompactLieGeneralHaar
