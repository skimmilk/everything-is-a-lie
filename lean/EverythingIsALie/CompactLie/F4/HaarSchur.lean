/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.F4.MaximalTorusConjugacy
import EverythingIsALie.CompactLie.F4.GroupIrreps
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Group.Integral

/-!
# All-Weight Compact `F₄` Unitary Group Representations and Haar–Schur Character Orthogonality

For EVERY dominant weight label `lam : Fin 4 → ℕ` of compact exceptional `F₄ = CompactF4`:
1. Combines `f4Exp_surjective` and `f4Exp_preserves_lieSubmodule` to prove full `CompactF4`-invariance
   of `f4IrrepSubmodule lam` and construct the continuous unitary group representation
   `f4GroupIrrep lam : CompactF4 →* Module.End ℂ (f4IrrepSpace lam)`.
2. Defines the continuous conjugation-invariant real-valued character
   `f4GroupIrrepChar lam g := LinearMap.trace ℂ _ (f4GroupIrrep lam g)`, matching `f4WeylChar lam`
   identically on both `f4TorusSO8` and `f4Torus`.
3. Differentiates along `t ↦ f4Exp D t` at `t = 0` to prove `F₄`-equivariant intertwiners are
   `𝔣₄(ℂ)`-equivariant, yielding full Group Schur's Lemma (`lam ≠ mu → T = 0`; `lam = mu → T = c • id`).
4. Uses Mathlib Haar-measure averaging to prove all-weight Haar–Schur character orthogonality
   `∫ g : CompactF4, star (f4GroupIrrepChar lam g) * f4GroupIrrepChar mu g ∂μ = if lam = mu then 1 else 0`
   for every bi-invariant Borel probability measure `μ` on `CompactF4` (in particular `f4HaarMeasure`).
-/

namespace EverythingIsALie.CompactLie.F4Haar
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open LieAlgebra LieModule Module MeasureTheory EverythingIsALie.Lie EverythingIsALie.CompactLie.F4Group
open EverythingIsALie.CompactLie.F4Weyl EverythingIsALie.CompactLie.F4Chars
open EverythingIsALie.Lie.HighestWeight
noncomputable section

/-! ### 1. Full `CompactF4`-Invariance, Unitary Group Representation `f4GroupIrrep`, and Continuity -/

/-- Every `g : CompactF4` preserves every `F4C`-submodule of `F4TensorSpace lam`. -/
theorem compactF4_preserves_lieSubmodule {lam : Fin 4 → ℕ}
    (V : LieSubmodule ℂ F4C (F4TensorSpace lam)) (g : CompactF4)
    {v : F4TensorSpace lam} (hv : v ∈ V) :
    f4TensorGroupAct lam g v ∈ V := by
  obtain ⟨X, rfl⟩ := f4Exp_surjective g
  exact f4Exp_preserves_lieSubmodule V X 1 hv

/-- All-weight compact group representation `CompactF4 →* End_ℂ(f4IrrepSpace lam)`. -/
def f4GroupIrrep (lam : Fin 4 → ℕ) : CompactF4 →* Module.End ℂ (f4IrrepSpace lam) where
  toFun g := (f4TensorGroupAct lam g).restrict fun _ hv =>
    compactF4_preserves_lieSubmodule (f4IrrepSubmodule lam) g hv
  map_one' := LinearMap.ext fun v => Subtype.ext (by
    change f4TensorGroupAct lam 1 v.1 = v.1; rw [map_one]; rfl)
  map_mul' g h := LinearMap.ext fun v => Subtype.ext (by
    change f4TensorGroupAct lam (g * h) v.1 = f4TensorGroupAct lam g (f4TensorGroupAct lam h v.1)
    rw [map_mul]; rfl)

private lemma inner_toEuclideanLin_adj' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    inner ℂ (Matrix.toEuclideanLin A u) v = inner ℂ u (Matrix.toEuclideanLin Aᴴ v) := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    RCLike.inner_apply, map_sum, map_mul, starRingEnd_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Unitarity of `f4GroupIrrep lam g` on the Hermitian inner product space `f4IrrepSpace lam`. -/
theorem f4GroupIrrep_unitary (lam : Fin 4 → ℕ) (g : CompactF4) (u v : f4IrrepSpace lam) :
    inner ℂ (f4GroupIrrep lam g u) (f4GroupIrrep lam g v) = inner ℂ u v := by
  change inner ℂ (Matrix.toEuclideanLin (f4TensorGroupMat lam g) u.1)
      (Matrix.toEuclideanLin (f4TensorGroupMat lam g) v.1) = inner ℂ u.1 v.1
  rw [inner_toEuclideanLin_adj']
  have h1 : Matrix.toEuclideanLin (f4TensorGroupMat lam g)ᴴ
      (Matrix.toEuclideanLin (f4TensorGroupMat lam g) v.1) = v.1 := by
    apply WithLp.ofLp_injective
    change (f4TensorGroupMat lam g)ᴴ *ᵥ (f4TensorGroupMat lam g *ᵥ v.1.ofLp) = v.1.ofLp
    rw [Matrix.mulVec_mulVec, f4TensorGroupMat_conjTranspose_mul, Matrix.one_mulVec]
  rw [h1]

private lemma continuous_f4_mat27 : Continuous (fun g : CompactF4 => g.1.1) :=
  (continuous_subtype_val : Continuous fun x : Matrix.orthogonalGroup (Fin 27) ℝ => x.1).comp continuous_subtype_val

private lemma continuous_f4AdO52_entry (i j : Fin 52) :
    Continuous (fun g : CompactF4 => (f4AdO52 g).1 i j) := by
  have hlin : Continuous (fun D : Mat27R => -(1 / 6 : ℝ) * (D * (f4ToVec52.symm (Pi.single i 1)).1).trace) := by
    change Continuous fun D : Mat27R =>
      -(1 / 6 : ℝ) * ∑ a : Fin 27, ∑ b : Fin 27, D a b * (f4ToVec52.symm (Pi.single i 1)).1 b a
    exact continuous_const.mul (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      Continuous.mul (f := fun D : Mat27R => D a b) ((continuous_apply b).comp (continuous_apply a)) continuous_const)
  have heq : (fun g : CompactF4 => (f4AdO52 g).1 i j) =
      fun g => -(1 / 6 : ℝ) * ((g.1.1 * (f4ToVec52.symm (Pi.single j 1)).1 * g.1.1ᵀ) *
        (f4ToVec52.symm (Pi.single i 1)).1).trace := funext fun g => by
    change f4AdO52Mat g i j = _
    have h := dotProduct_f4ToVec52 (f4AdAct g (f4ToVec52.symm (Pi.single j 1))) (f4ToVec52.symm (Pi.single i 1))
    rw [LinearEquiv.apply_symm_apply, dotProduct_single, mul_one] at h; exact h
  rw [heq]
  have hgt : Continuous (fun g : CompactF4 => g.1.1ᵀ) :=
    continuous_pi fun a => continuous_pi fun b => (continuous_apply a).comp ((continuous_apply b).comp continuous_f4_mat27)
  exact hlin.comp ((continuous_f4_mat27.matrix_mul continuous_const).matrix_mul hgt)

/-- Continuity of `g ↦ LinearMap.toContinuousLinearMap (f4GroupIrrep lam g)`. -/
theorem continuous_f4GroupIrrep_clm (lam : Fin 4 → ℕ) :
    Continuous (fun g : CompactF4 => LinearMap.toContinuousLinearMap (f4GroupIrrep lam g)) := by
  let V := f4IrrepSubmodule lam
  let toEndV : (F4TensorIdx lam → F4TensorIdx lam → ℂ) →ₗ[ℂ] (f4IrrepSpace lam →ₗ[ℂ] f4IrrepSpace lam) :=
    { toFun := fun M => V.toSubmodule.orthogonalProjectionOnto.toLinearMap.comp
        ((Matrix.toEuclideanLin (Matrix.of M)).comp V.toSubmodule.subtype)
      map_add' := fun M₁ M₂ => LinearMap.ext fun v => by
        change V.toSubmodule.orthogonalProjectionOnto (Matrix.toEuclideanLin (Matrix.of M₁ + Matrix.of M₂) v.1) = _
        rw [map_add, LinearMap.add_apply, map_add]; rfl
      map_smul' := fun c M => LinearMap.ext fun v => by
        change V.toSubmodule.orthogonalProjectionOnto (Matrix.toEuclideanLin (c • Matrix.of M) v.1) = _
        rw [map_smul, LinearMap.smul_apply, map_smul]; rfl }
  let L : (F4TensorIdx lam → F4TensorIdx lam → ℂ) →L[ℂ] (f4IrrepSpace lam →L[ℂ] f4IrrepSpace lam) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => LinearMap.toContinuousLinearMap (toEndV M)
        map_add' := fun _ _ => ContinuousLinearMap.ext fun v => by simp [map_add]
        map_smul' := fun _ _ => ContinuousLinearMap.ext fun v => by simp [map_smul] }
  have hcont27 (i j : Fin 27) : Continuous (fun g : CompactF4 => f4StdMat27 g i j) := by
    have hval (g : CompactF4) : f4StdMat27 g i j =
        ∑ l : Fin 27, ∑ k : Fin 27, f4WittU27ᴴ i k * (g.1.1 k l : ℂ) * f4WittU27 l j := by
      simp only [f4StdMat27, Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul]
    simp_rw [hval]
    exact continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun k _ =>
      (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_apply l).comp ((continuous_apply k).comp continuous_f4_mat27)))).mul continuous_const
  have hcont52 (i j : Fin 52) : Continuous (fun g : CompactF4 => f4StdMat52 g i j) := by
    have hval (g : CompactF4) : f4StdMat52 g i j =
        ∑ l : Fin 52, ∑ k : Fin 52, f4WittU52ᴴ i k * ((f4AdO52 g).1 k l : ℂ) * f4WittU52 l j := by
      simp only [f4StdMat52, Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul]
    simp_rw [hval]
    exact continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun k _ =>
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_f4AdO52_entry k l))).mul continuous_const
  have hcont_mat (α β : F4TensorIdx lam) : Continuous (fun g : CompactF4 => f4TensorGroupMat lam g α β) :=
    continuous_finsetProd _ fun r _ => by
      cases r with
      | inl _ => exact hcont52 _ _
      | inr _ => exact hcont27 _ _
  have heq : (fun g : CompactF4 => LinearMap.toContinuousLinearMap (f4GroupIrrep lam g)) =
      fun g => L (fun α β => f4TensorGroupMat lam g α β) := funext fun g => ContinuousLinearMap.ext fun v => by
    change f4GroupIrrep lam g v = V.toSubmodule.orthogonalProjectionOnto (f4TensorGroupAct lam g v.1)
    exact (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (f4GroupIrrep lam g v)).symm
  rw [heq]; exact L.continuous.comp (continuous_pi fun α => continuous_pi fun β => hcont_mat α β)

/-! ### 2. Group Character `f4GroupIrrepChar` and Torus Weyl Character Match -/

/-- Inverse linear coordinate map from Hurwitz torus angles `θ` to `SO(8)` Cartan angles `ψ`. -/
def f4TorusToSO8 (θ : Fin 4 → ℝ) : Fin 4 → ℝ := ![2 * θ 0 - θ 1 - θ 2 - θ 3, θ 1, θ 2, θ 3]

lemma f4SO8ToTorus_f4TorusToSO8 (θ : Fin 4 → ℝ) : f4SO8ToTorus (f4TorusToSO8 θ) = θ :=
  funext fun i => by fin_cases i <;> (simp [f4SO8ToTorus, f4TorusToSO8]; try ring)

lemma f4Torus_eq_f4TorusSO8 (θ : Fin 4 → ℝ) : f4Torus θ = f4TorusSO8 (f4TorusToSO8 θ) := by
  rw [f4TorusSO8, f4SO8ToTorus_f4TorusToSO8]

/-- Complex character `g ↦ Tr(f4GroupIrrep lam g)` on `CompactF4`. -/
def f4GroupIrrepChar (lam : Fin 4 → ℕ) (g : CompactF4) : ℂ :=
  LinearMap.trace ℂ (f4IrrepSpace lam) (f4GroupIrrep lam g)

theorem continuous_f4GroupIrrepChar (lam : Fin 4 → ℕ) : Continuous (f4GroupIrrepChar lam) := by
  let trL : (f4IrrepSpace lam →L[ℂ] f4IrrepSpace lam) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ (f4IrrepSpace lam)).comp (ContinuousLinearMap.coeLM ℂ))
  exact trL.continuous.comp (continuous_f4GroupIrrep_clm lam)

theorem f4GroupIrrepChar_conj (lam : Fin 4 → ℕ) (h g : CompactF4) :
    f4GroupIrrepChar lam (h * g * h⁻¹) = f4GroupIrrepChar lam g := by
  unfold f4GroupIrrepChar
  rw [map_mul (f4GroupIrrep lam), map_mul (f4GroupIrrep lam), LinearMap.trace_mul_cycle,
    ← map_mul, inv_mul_cancel, map_one, one_mul]

theorem f4GroupIrrepChar_one (lam : Fin 4 → ℕ) :
    f4GroupIrrepChar lam 1 = (Module.finrank ℂ (f4IrrepSpace lam) : ℂ) := by
  unfold f4GroupIrrepChar; rw [map_one]
  change LinearMap.trace ℂ (f4IrrepSpace lam) LinearMap.id = _; rw [LinearMap.trace_id]

theorem f4GroupIrrep_torusSO8_eq (lam : Fin 4 → ℕ) (ψ : Fin 4 → ℝ) :
    f4GroupIrrep lam (f4TorusSO8 ψ) = f4IrrepTorusAct lam ψ :=
  LinearMap.ext fun v => Subtype.ext (f4IrrepTorusAct_coe lam ψ v).symm

/-- Exact torus character match on `f4TorusSO8 ψ`. -/
theorem f4GroupIrrepChar_torus (lam : Fin 4 → ℕ) (ψ : Fin 4 → ℝ) :
    f4GroupIrrepChar lam (f4TorusSO8 ψ) = f4WeylChar lam (f4SO8ToTorus ψ) := by
  rw [f4GroupIrrepChar, f4GroupIrrep_torusSO8_eq, f4IrrepSpace_torus_char]

/-- Exact torus character match on `f4Torus θ`. -/
theorem f4GroupIrrepChar_f4Torus (lam : Fin 4 → ℕ) (θ : Fin 4 → ℝ) :
    f4GroupIrrepChar lam (f4Torus θ) = f4WeylChar lam θ := by
  rw [f4Torus_eq_f4TorusSO8, f4GroupIrrepChar_torus, f4SO8ToTorus_f4TorusToSO8]

/-- Unitarity implies `χ_lam(g⁻¹) = star (χ_lam(g))` for every `g : CompactF4`. -/
theorem f4GroupIrrepChar_inv (lam : Fin 4 → ℕ) (g : CompactF4) :
    f4GroupIrrepChar lam g⁻¹ = star (f4GroupIrrepChar lam g) := by
  let b := stdOrthonormalBasis ℂ (f4IrrepSpace lam)
  have htr (h : CompactF4) : f4GroupIrrepChar lam h =
      ∑ i, inner ℂ (b i) (f4GroupIrrep lam h (b i)) := by
    rw [f4GroupIrrepChar, LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply, b.coe_toBasis]
  rw [htr g⁻¹, htr g, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hu := f4GroupIrrep_unitary lam g (b i) (f4GroupIrrep lam g⁻¹ (b i))
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at hu
  rw [← hu, Complex.star_def, inner_conj_symm]

/-- Every irreducible `CompactF4` character is real-valued (`star = id`, `.im = 0`). -/
theorem f4GroupIrrepChar_star (lam : Fin 4 → ℕ) (g : CompactF4) :
    star (f4GroupIrrepChar lam g) = f4GroupIrrepChar lam g := by
  obtain ⟨h, ψ, hconj⟩ := compactF4_maximal_torus_conjugacy g
  rw [← f4GroupIrrepChar_conj lam h g, hconj, f4GroupIrrepChar_torus]
  exact (f4WeylChar_props lam).2.2.1 _

theorem f4GroupIrrepChar_real (lam : Fin 4 → ℕ) (g : CompactF4) :
    (f4GroupIrrepChar lam g).im = 0 := by
  have h := congrArg Complex.im (f4GroupIrrepChar_star lam g)
  simp only [Complex.star_def, Complex.conj_im] at h; linarith

/-- The trivial representation `lam = 0` has constant character `1` on `CompactF4`. -/
theorem f4GroupIrrepChar_zero (g : CompactF4) : f4GroupIrrepChar 0 g = 1 := by
  obtain ⟨h, ψ, hconj⟩ := compactF4_maximal_torus_conjugacy g
  rw [← f4GroupIrrepChar_conj 0 h g, hconj, f4GroupIrrepChar_torus]
  have h0 : (0 : Fin 4 → ℕ) = ![0, 0, 0, 0] := funext fun i => by fin_cases i <;> rfl
  rw [h0]; exact (f4_fundamental_chars_and_tensor_ring _).1.1

/-! ### 3. Differentiation Along `f4Exp D t` and Group Schur's Lemma on `CompactF4` -/

private lemma f4GroupIrrep_equivariant_ofReal {lam mu : Fin 4 → ℕ}
    (T : f4IrrepSpace lam →ₗ[ℂ] f4IrrepSpace mu)
    (hcomm : ∀ g : CompactF4, T.comp (f4GroupIrrep lam g) = (f4GroupIrrep mu g).comp T)
    (D : F4LieAlg) (v : f4IrrepSpace lam) :
    T ⁅f4OfReal D, v⁆ = ⁅f4OfReal D, T v⁆ := by
  let V₁ := f4IrrepSubmodule lam; let V₂ := f4IrrepSubmodule mu
  have hP (nu : Fin 4 → ℕ) (w : F4TensorSpace nu) :
      HasDerivAt (fun t : ℝ => f4TensorGroupAct nu (f4Exp D t) w) (⁅f4OfReal D, w⁆) 0 := by
    let A : F4TensorSpace nu →L[ℂ] F4TensorSpace nu :=
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (f4TensorLieMat nu (f4OfReal D)))
    have hfun : (fun t : ℝ => f4TensorGroupAct nu (f4Exp D t) w) = fun t => NormedSpace.exp (t • A) w :=
      funext fun t => by
        change (LinearMap.toContinuousLinearMap (f4TensorGroupAct nu (f4Exp D t))) w = _
        rw [f4TensorGroupAct_f4Exp_eq_exp]
    rw [hfun]
    have hd := ((ContinuousLinearMap.apply ℂ (F4TensorSpace nu) w).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_exp_smul_const' A 0)
    refine hd.congr_deriv ?_
    change (A * NormedSpace.exp ((0 : ℝ) • A)) w = A w
    rw [zero_smul ℝ A, NormedSpace.exp_zero, mul_one]
  let T_ext : F4TensorSpace lam →L[ℂ] F4TensorSpace mu :=
    (V₂.toSubmodule.subtypeL.comp (LinearMap.toContinuousLinearMap T)).comp V₁.toSubmodule.orthogonalProjectionOnto
  have hT_ext (u : f4IrrepSpace lam) : T_ext u.1 = (T u).1 := by
    change (T (V₁.toSubmodule.orthogonalProjectionOnto u.1)).1 = (T u).1
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u]
  have hL : HasDerivAt (fun t : ℝ => T_ext (f4TensorGroupAct lam (f4Exp D t) v.1)) (T_ext ⁅f4OfReal D, v.1⁆) 0 :=
    (T_ext.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hP lam v.1)
  have hR : HasDerivAt (fun t : ℝ => f4TensorGroupAct mu (f4Exp D t) (T v).1) (⁅f4OfReal D, (T v).1⁆) 0 :=
    hP mu (T v).1
  have hfun : (fun t : ℝ => T_ext (f4TensorGroupAct lam (f4Exp D t) v.1)) =
      fun t => f4TensorGroupAct mu (f4Exp D t) (T v).1 := funext fun t => by
    have h1 := congrArg Subtype.val (LinearMap.congr_fun (hcomm (f4Exp D t)) v)
    change (T (f4GroupIrrep lam (f4Exp D t) v)).1 = f4TensorGroupAct mu (f4Exp D t) (T v).1 at h1
    rw [← h1, ← hT_ext]; rfl
  rw [hfun] at hL; exact Subtype.ext ((hT_ext ⁅f4OfReal D, v⁆).symm.trans (hL.unique hR))

/-- Every `CompactF4`-equivariant linear map `f4IrrepSpace lam →ₗ[ℂ] f4IrrepSpace mu` is `F4C`-equivariant. -/
theorem f4GroupIrrep_equivariant_F4C {lam mu : Fin 4 → ℕ}
    (T : f4IrrepSpace lam →ₗ[ℂ] f4IrrepSpace mu)
    (hcomm : ∀ g : CompactF4, T.comp (f4GroupIrrep lam g) = (f4GroupIrrep mu g).comp T)
    (Z : F4C) (v : f4IrrepSpace lam) :
    T ⁅Z, v⁆ = ⁅Z, T v⁆ := by
  rw [f4C_eq_re_add_im Z, add_lie, add_lie, map_add, smul_lie, smul_lie, map_smul,
    f4GroupIrrep_equivariant_ofReal T hcomm (f4Re Z) v,
    f4GroupIrrep_equivariant_ofReal T hcomm (f4Im Z) v]

/-- **Group Schur's Lemma for Compact `F₄` (distinct weights):** any `CompactF4`-equivariant
linear map between `f4IrrepSpace lam` and `f4IrrepSpace mu` with `lam ≠ mu` is identically zero. -/
theorem f4GroupIrrep_schur_ne {lam mu : Fin 4 → ℕ} (hne : lam ≠ mu)
    (T : f4IrrepSpace lam →ₗ[ℂ] f4IrrepSpace mu)
    (hcomm : ∀ g : CompactF4, T.comp (f4GroupIrrep lam g) = (f4GroupIrrep mu g).comp T) :
    T = 0 := by
  by_contra hT0
  have _ : LieModule.IsIrreducible ℂ F4C (f4IrrepSpace lam) := f4IrrepSpace_isIrreducible lam
  have _ : LieModule.IsIrreducible ℂ F4C (f4IrrepSpace mu) := f4IrrepSpace_isIrreducible mu
  have hF4C := f4GroupIrrep_equivariant_F4C T hcomm
  let K : LieSubmodule ℂ F4C (f4IrrepSpace lam) :=
    { toSubmodule := LinearMap.ker T
      lie_mem := fun {Z v} hv => by
        change T v = 0 at hv; change T ⁅Z, v⁆ = 0; rw [hF4C Z v, hv, lie_zero] }
  let R : LieSubmodule ℂ F4C (f4IrrepSpace mu) :=
    { toSubmodule := LinearMap.range T
      lie_mem := fun {Z w} ⟨v, hv⟩ => ⟨⁅Z, v⁆, by rw [hF4C Z v, hv]⟩ }
  have hKbot : K = ⊥ := (IsSimpleOrder.eq_bot_or_eq_top K).resolve_right fun htop =>
    hT0 (LinearMap.ext fun v => by have hv : v ∈ K := htop.symm ▸ trivial; exact hv)
  have hRtop : R = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top R).resolve_left fun hbot =>
    hT0 (LinearMap.ext fun v => by
      have hv : T v ∈ R := ⟨v, rfl⟩; rw [hbot, LieSubmodule.mem_bot] at hv; exact hv)
  have hinj : Function.Injective T := LinearMap.ker_eq_bot.mp (congrArg LieSubmodule.toSubmodule hKbot)
  have hsurj : Function.Surjective T := LinearMap.range_eq_top.mp (congrArg LieSubmodule.toSubmodule hRtop)
  let e : f4IrrepSpace lam ≃ₗ[ℂ] f4IrrepSpace mu := LinearEquiv.ofBijective T ⟨hinj, hsurj⟩
  have hchar_eq (θ : Fin 4 → ℝ) : f4WeylChar lam θ = f4WeylChar mu θ := by
    rw [← f4GroupIrrepChar_f4Torus lam θ, ← f4GroupIrrepChar_f4Torus mu θ,
      f4GroupIrrepChar, f4GroupIrrepChar]
    have hconj : e.conj (f4GroupIrrep lam (f4Torus θ)) = f4GroupIrrep mu (f4Torus θ) :=
      LinearMap.ext fun w => by
        simp only [LinearEquiv.conj_apply, LinearMap.comp_apply]
        have hc := LinearMap.congr_fun (hcomm (f4Torus θ)) (e.symm w)
        change e (f4GroupIrrep lam (f4Torus θ) (e.symm w)) = f4GroupIrrep mu (f4Torus θ) (e (e.symm w)) at hc
        rwa [e.apply_symm_apply] at hc
    rw [← hconj, LinearMap.trace_conj']
  have h1 := f4_all_dominant_torus_orthogonality lam lam
  have h2 := f4_all_dominant_torus_orthogonality lam mu
  simp_rw [hchar_eq] at h1 h2; rw [h1] at h2
  simp [hne] at h2

/-- **Group Schur's Lemma for Compact `F₄` (equal weights):** every `CompactF4`-equivariant
endomorphism of `f4IrrepSpace lam` is a complex scalar multiple of the identity. -/
theorem f4GroupIrrep_schur_self (lam : Fin 4 → ℕ)
    (P : Module.End ℂ (f4IrrepSpace lam))
    (hcomm : ∀ g : CompactF4, P.comp (f4GroupIrrep lam g) = (f4GroupIrrep lam g).comp P) :
    ∃ c : ℂ, P = c • LinearMap.id := by
  have _ : LieModule.IsIrreducible ℂ F4C (f4IrrepSpace lam) := f4IrrepSpace_isIrreducible lam
  have hF4C := f4GroupIrrep_equivariant_F4C P hcomm
  have hv := f4IrrepHWVec_isHighestWeightVector lam
  have hPwt : P (f4IrrepHWVec lam) ∈ genWeightSpace (f4IrrepSpace lam) (⇑(f4LatWt (f4DomWeight lam))) :=
    (mem_genWeightSpace _ _ _).mpr fun H => ⟨1, by
      rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]
      change ⁅(H : F4C), P (f4IrrepHWVec lam)⁆ - f4LatWt (f4DomWeight lam) H • P (f4IrrepHWVec lam) = 0
      rw [← hF4C (H : F4C)]; change P ⁅H, f4IrrepHWVec lam⁆ - _ = 0; rw [hv.lie_cartan H, map_smul, sub_self]⟩
  have htop : LieSubmodule.lieSpan ℂ F4C {f4IrrepHWVec lam} = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left fun hbot =>
      hv.ne_zero (by
        have hm : f4IrrepHWVec lam ∈ LieSubmodule.lieSpan ℂ F4C {f4IrrepHWVec lam} := LieSubmodule.subset_lieSpan rfl
        rwa [hbot, LieSubmodule.mem_bot] at hm)
  have hmem : P (f4IrrepHWVec lam) ∈ Submodule.span ℂ ({f4IrrepHWVec lam} : Set (f4IrrepSpace lam)) := by
    rw [← cyclic_inf_genWeightSpace_eq_span_singleton f4PosBase hv]; exact ⟨by rw [htop]; trivial, hPwt⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem; refine ⟨c, ?_⟩
  let Q : Module.End ℂ (f4IrrepSpace lam) := P - c • LinearMap.id
  let K : LieSubmodule ℂ F4C (f4IrrepSpace lam) :=
    { toSubmodule := LinearMap.ker Q
      lie_mem := fun {Z w} hw => by
        change Q w = 0 at hw; change Q ⁅Z, w⁆ = 0
        have hQ : Q ⁅Z, w⁆ = ⁅Z, Q w⁆ := by
          simp only [Q, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hF4C, lie_sub, lie_smul]
        rw [hQ, hw, lie_zero] }
  have hhwK : f4IrrepHWVec lam ∈ K := by change Q (f4IrrepHWVec lam) = 0; simp [Q, hc]
  have hKtop : K = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top K).resolve_left fun hbot =>
    hv.ne_zero (by rwa [hbot, LieSubmodule.mem_bot] at hhwK)
  exact LinearMap.ext fun w => sub_eq_zero.mp (by rw [hKtop]; trivial : w ∈ K)

/-- Combined Group Schur's Lemma for `CompactF4`: equivariant maps are `0` for `lam ≠ mu`
and scalar multiples of `id` for `lam = mu`. -/
theorem f4GroupIrrep_schur_equivariant {lam mu : Fin 4 → ℕ}
    (T : f4IrrepSpace lam →ₗ[ℂ] f4IrrepSpace mu)
    (hcomm : ∀ g : CompactF4, T.comp (f4GroupIrrep lam g) = (f4GroupIrrep mu g).comp T) :
    (lam ≠ mu → T = 0) ∧
    (∀ h : lam = mu, ∃ c : ℂ, h ▸ T = c • LinearMap.id) :=
  ⟨fun hne => f4GroupIrrep_schur_ne hne T hcomm, fun h => by
    subst h; exact f4GroupIrrep_schur_self lam T hcomm⟩

/-! ### 4. Haar Averaging & All-Weight Mathlib Haar–Schur Character Orthogonality on `CompactF4` -/

private def f4ConjIntegrand {lam mu : Fin 4 → ℕ} (A : f4IrrepSpace lam →L[ℂ] f4IrrepSpace mu)
    (g : CompactF4) : f4IrrepSpace lam →L[ℂ] f4IrrepSpace mu :=
  (LinearMap.toContinuousLinearMap (f4GroupIrrep mu g)).comp
    (A.comp (LinearMap.toContinuousLinearMap (f4GroupIrrep lam g⁻¹)))

private lemma f4_haar_average_equivariant {lam mu : Fin 4 → ℕ}
    (μ : Measure CompactF4) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ]
    (A : f4IrrepSpace lam →L[ℂ] f4IrrepSpace mu) :
    Integrable (f4ConjIntegrand A) μ ∧
    ∀ h : CompactF4, (∫ g : CompactF4, f4ConjIntegrand A g ∂μ).toLinearMap.comp (f4GroupIrrep lam h) =
      (f4GroupIrrep mu h).comp (∫ g : CompactF4, f4ConjIntegrand A g ∂μ).toLinearMap := by
  let ρ₁ : CompactF4 → (f4IrrepSpace lam →L[ℂ] f4IrrepSpace lam) :=
    fun g => LinearMap.toContinuousLinearMap (f4GroupIrrep lam g)
  let ρ₂ : CompactF4 → (f4IrrepSpace mu →L[ℂ] f4IrrepSpace mu) :=
    fun g => LinearMap.toContinuousLinearMap (f4GroupIrrep mu g)
  have hcontF : Continuous (f4ConjIntegrand A) := by
    have hcomp1 : Continuous (fun g : CompactF4 => A.comp (ρ₁ g⁻¹)) :=
      ((ContinuousLinearMap.compL ℂ (f4IrrepSpace lam) (f4IrrepSpace lam) (f4IrrepSpace mu)) A).continuous.comp
        ((continuous_f4GroupIrrep_clm lam).comp continuous_inv)
    have hcomp2 : Continuous (fun p : (f4IrrepSpace mu →L[ℂ] f4IrrepSpace mu) × (f4IrrepSpace lam →L[ℂ] f4IrrepSpace mu) => p.1.comp p.2) :=
      (ContinuousLinearMap.compL ℂ (f4IrrepSpace lam) (f4IrrepSpace mu) (f4IrrepSpace mu)).continuous₂
    exact hcomp2.comp ((continuous_f4GroupIrrep_clm mu).prodMk hcomp1)
  have hInt : Integrable (f4ConjIntegrand A) μ :=
    hcontF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hInt, fun h => ?_⟩
  let Φ : (f4IrrepSpace lam →L[ℂ] f4IrrepSpace mu) →L[ℂ] (f4IrrepSpace lam →L[ℂ] f4IrrepSpace mu) :=
    ((ContinuousLinearMap.compL ℂ (f4IrrepSpace lam) (f4IrrepSpace mu) (f4IrrepSpace mu)) (ρ₂ h)).comp
      (((ContinuousLinearMap.compL ℂ (f4IrrepSpace lam) (f4IrrepSpace lam) (f4IrrepSpace mu)).flip) (ρ₁ h⁻¹))
  have hΦ_eq (g : CompactF4) : Φ (f4ConjIntegrand A g) = f4ConjIntegrand A (h * g) := ContinuousLinearMap.ext fun v => by
    change f4GroupIrrep mu h (f4GroupIrrep mu g (A (f4GroupIrrep lam g⁻¹ (f4GroupIrrep lam h⁻¹ v)))) =
      f4GroupIrrep mu (h * g) (A (f4GroupIrrep lam (h * g)⁻¹ v))
    rw [mul_inv_rev, map_mul (f4GroupIrrep mu), map_mul (f4GroupIrrep lam)]; rfl
  have hinv : Φ (∫ g : CompactF4, f4ConjIntegrand A g ∂μ) = ∫ g : CompactF4, f4ConjIntegrand A g ∂μ := by
    rw [← Φ.integral_comp_comm hInt,
      show (fun g => Φ (f4ConjIntegrand A g)) = fun g => f4ConjIntegrand A (h * g) from funext hΦ_eq,
      integral_mul_left_eq_self (f4ConjIntegrand A) h]
  refine LinearMap.ext fun v => ?_
  have hv := congrArg (fun X : f4IrrepSpace lam →L[ℂ] f4IrrepSpace mu => X (f4GroupIrrep lam h v)) hinv
  change f4GroupIrrep mu h ((∫ g : CompactF4, f4ConjIntegrand A g ∂μ) (f4GroupIrrep lam h⁻¹ (f4GroupIrrep lam h v))) =
    (∫ g : CompactF4, f4ConjIntegrand A g ∂μ) (f4GroupIrrep lam h v) at hv
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at hv
  exact hv.symm

private def f4RankOneCLM {lam mu : Fin 4 → ℕ}
    (a : Fin (Module.finrank ℂ (f4IrrepSpace mu))) (b : Fin (Module.finrank ℂ (f4IrrepSpace lam))) :
    f4IrrepSpace lam →L[ℂ] f4IrrepSpace mu :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ((Module.finBasis ℂ (f4IrrepSpace lam)).repr v b) • (Module.finBasis ℂ (f4IrrepSpace mu) a)
      map_add' := fun x y => by simp [add_smul]
      map_smul' := fun c x => by simp [smul_smul] }

private lemma f4_haar_sum_rankOne_entries (lam mu : Fin 4 → ℕ)
    (μ : Measure CompactF4) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ] :
    ∑ a : Fin (Module.finrank ℂ (f4IrrepSpace mu)), ∑ b : Fin (Module.finrank ℂ (f4IrrepSpace lam)),
      (Module.finBasis ℂ (f4IrrepSpace mu)).repr
        ((∫ g : CompactF4, f4ConjIntegrand (f4RankOneCLM (lam := lam) (mu := mu) a b) g ∂μ)
          (Module.finBasis ℂ (f4IrrepSpace lam) b)) a =
    ∫ g : CompactF4, star (f4GroupIrrepChar lam g) * f4GroupIrrepChar mu g ∂μ := by
  let B₁ := Module.finBasis ℂ (f4IrrepSpace lam)
  let B₂ := Module.finBasis ℂ (f4IrrepSpace mu)
  have hP_entry (a : Fin (Module.finrank ℂ (f4IrrepSpace mu))) (b : Fin (Module.finrank ℂ (f4IrrepSpace lam))) :
      B₂.repr ((∫ g : CompactF4, f4ConjIntegrand (f4RankOneCLM (lam := lam) (mu := mu) a b) g ∂μ) (B₁ b)) a =
        ∫ g : CompactF4, B₁.repr (f4GroupIrrep lam g⁻¹ (B₁ b)) b * B₂.repr (f4GroupIrrep mu g (B₂ a)) a ∂μ := by
    let ev : (f4IrrepSpace lam →L[ℂ] f4IrrepSpace mu) →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun X => B₂.repr (X (B₁ b)) a, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp }
    have hcomm := ev.integral_comp_comm (f4_haar_average_equivariant μ (f4RankOneCLM (lam := lam) (mu := mu) a b)).1
    refine hcomm.symm.trans (congrArg (fun f => ∫ g : CompactF4, f g ∂μ) (funext fun g => ?_))
    change B₂.repr (f4GroupIrrep mu g ((B₁.repr (f4GroupIrrep lam g⁻¹ (B₁ b)) b) • B₂ a)) a = _
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hcont_prod (a : Fin (Module.finrank ℂ (f4IrrepSpace mu))) (b : Fin (Module.finrank ℂ (f4IrrepSpace lam))) :
      Continuous (fun g : CompactF4 => B₁.repr (f4GroupIrrep lam g⁻¹ (B₁ b)) b * B₂.repr (f4GroupIrrep mu g (B₂ a)) a) := by
    let ev₁ : (f4IrrepSpace lam →L[ℂ] f4IrrepSpace lam) →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun X => B₁.repr (X (B₁ b)) b, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp }
    let ev₂ : (f4IrrepSpace mu →L[ℂ] f4IrrepSpace mu) →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun X => B₂.repr (X (B₂ a)) a, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp }
    exact (ev₁.continuous.comp ((continuous_f4GroupIrrep_clm lam).comp continuous_inv)).mul
      (ev₂.continuous.comp (continuous_f4GroupIrrep_clm mu))
  change ∑ a, ∑ b, B₂.repr ((∫ g : CompactF4, f4ConjIntegrand (f4RankOneCLM (lam := lam) (mu := mu) a b) g ∂μ) (B₁ b)) a = _
  simp_rw [hP_entry]
  have hinner (a : Fin (Module.finrank ℂ (f4IrrepSpace mu))) :
      (∑ b, ∫ g : CompactF4, B₁.repr (f4GroupIrrep lam g⁻¹ (B₁ b)) b * B₂.repr (f4GroupIrrep mu g (B₂ a)) a ∂μ) =
      ∫ g : CompactF4, ∑ b, B₁.repr (f4GroupIrrep lam g⁻¹ (B₁ b)) b * B₂.repr (f4GroupIrrep mu g (B₂ a)) a ∂μ :=
    (integral_finsetSum _ fun b _ =>
      (hcont_prod a b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).symm
  have hsum2 :
      (∑ a, ∑ b, ∫ g : CompactF4, B₁.repr (f4GroupIrrep lam g⁻¹ (B₁ b)) b * B₂.repr (f4GroupIrrep mu g (B₂ a)) a ∂μ) =
      ∫ g : CompactF4, ∑ a, ∑ b, B₁.repr (f4GroupIrrep lam g⁻¹ (B₁ b)) b * B₂.repr (f4GroupIrrep mu g (B₂ a)) a ∂μ := by
    simp_rw [hinner]
    exact (integral_finsetSum _ fun a _ =>
      (continuous_finsetSum _ fun b _ => hcont_prod a b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).symm
  rw [hsum2]; congr 1; funext g
  rw [← f4GroupIrrepChar_inv lam g, f4GroupIrrepChar, f4GroupIrrepChar,
    LinearMap.trace_eq_matrix_trace ℂ B₁, LinearMap.trace_eq_matrix_trace ℂ B₂, Matrix.trace, Matrix.trace,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
  simp [Matrix.diag_apply, LinearMap.toMatrix_apply]

private lemma compactF4_haar_schur_self (lam : Fin 4 → ℕ)
    (μ : Measure CompactF4) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ] :
    ∫ g : CompactF4, star (f4GroupIrrepChar lam g) * f4GroupIrrepChar lam g ∂μ = 1 := by
  rw [← f4_haar_sum_rankOne_entries lam lam μ]
  let B := Module.finBasis ℂ (f4IrrepSpace lam)
  let d := Module.finrank ℂ (f4IrrepSpace lam)
  have hd_pos : 0 < d :=
    Module.finrank_pos_iff.mpr ⟨⟨f4IrrepHWVec lam, 0, (f4IrrepHWVec_isHighestWeightVector lam).ne_zero⟩⟩
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  let trL : (f4IrrepSpace lam →L[ℂ] f4IrrepSpace lam) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ (f4IrrepSpace lam)).comp (ContinuousLinearMap.coeLM ℂ))
  have hP_val (a b : Fin d) :
      B.repr ((∫ g : CompactF4, f4ConjIntegrand (f4RankOneCLM (lam := lam) (mu := lam) a b) g ∂μ) (B b)) a =
        if a = b then (d : ℂ)⁻¹ else 0 := by
    let E := f4RankOneCLM (lam := lam) (mu := lam) a b
    let P := ∫ g : CompactF4, f4ConjIntegrand E g ∂μ
    obtain ⟨hInt, hcomm⟩ := f4_haar_average_equivariant μ E
    obtain ⟨c, hc⟩ := f4GroupIrrep_schur_self lam P.toLinearMap hcomm
    have htr_P : LinearMap.trace ℂ (f4IrrepSpace lam) P.toLinearMap =
        LinearMap.trace ℂ (f4IrrepSpace lam) E.toLinearMap := by
      have h1 := trL.integral_comp_comm hInt
      have hconst (g : CompactF4) : trL (f4ConjIntegrand E g) =
          LinearMap.trace ℂ (f4IrrepSpace lam) E.toLinearMap := by
        change LinearMap.trace ℂ (f4IrrepSpace lam) (f4GroupIrrep lam g * (E.toLinearMap * f4GroupIrrep lam g⁻¹)) = _
        rw [← mul_assoc, LinearMap.trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul]
      have h2 : ∫ g : CompactF4, trL (f4ConjIntegrand E g) ∂μ =
          LinearMap.trace ℂ (f4IrrepSpace lam) E.toLinearMap := by
        simp_rw [hconst]; rw [integral_const, probReal_univ, one_smul]
      exact h1.symm.trans h2
    have htr_E : LinearMap.trace ℂ (f4IrrepSpace lam) E.toLinearMap = if a = b then 1 else 0 := by
      rw [LinearMap.trace_eq_matrix_trace ℂ B, Matrix.trace]
      have hdiag (k : Fin d) : LinearMap.toMatrix B B E.toLinearMap k k = if k = b ∧ k = a then 1 else 0 := by
        rw [LinearMap.toMatrix_apply]
        have hEk : E.toLinearMap (B k) = (if k = b then (1 : ℂ) else 0) • B a := by
          change (B.repr (B k) b) • B a = _; rw [B.repr_self, Finsupp.single_apply, eq_comm]
        rw [hEk, map_smul, B.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
        by_cases hkb : k = b <;> by_cases hka : k = a <;> simp [hkb, hka, eq_comm]
      simp_rw [Matrix.diag_apply, hdiag]
      by_cases hab : a = b
      · subst hab; simp
      · rw [if_neg hab]; exact Finset.sum_eq_zero fun k _ => if_neg fun ⟨h1, h2⟩ => hab (h2.symm.trans h1)
    rw [hc, map_smul, LinearMap.trace_id, smul_eq_mul] at htr_P
    have hc_eq : c = (if a = b then (1 : ℂ) else 0) * (d : ℂ)⁻¹ := by
      rw [← htr_E, ← htr_P, mul_inv_cancel_right₀ hd_ne]
    have hPa : P (B b) = c • B b := LinearMap.congr_fun hc (B b)
    change B.repr (P (B b)) a = _
    rw [hPa, map_smul, B.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, hc_eq]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  change ∑ a : Fin d, ∑ b : Fin d, B.repr ((∫ g : CompactF4, f4ConjIntegrand (f4RankOneCLM (lam := lam) (mu := lam) a b) g ∂μ) (B b)) a = 1
  simp_rw [hP_val]
  simp [Finset.sum_ite_eq, mul_inv_cancel₀ hd_ne]

private lemma compactF4_haar_schur_ne {lam mu : Fin 4 → ℕ} (hne : lam ≠ mu)
    (μ : Measure CompactF4) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ] :
    ∫ g : CompactF4, star (f4GroupIrrepChar lam g) * f4GroupIrrepChar mu g ∂μ = 0 := by
  rw [← f4_haar_sum_rankOne_entries lam mu μ]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  let E := f4RankOneCLM (lam := lam) (mu := mu) a b
  have hP0 : (∫ g : CompactF4, f4ConjIntegrand E g ∂μ).toLinearMap = 0 :=
    f4GroupIrrep_schur_ne hne _ (f4_haar_average_equivariant μ E).2
  have hPa : (∫ g : CompactF4, f4ConjIntegrand E g ∂μ) (Module.finBasis ℂ (f4IrrepSpace lam) b) = 0 :=
    LinearMap.congr_fun hP0 _
  rw [hPa, map_zero, Finsupp.zero_apply]

/-- **All-Weight Mathlib Haar–Schur Character Orthogonality for `CompactF4`** (for ANY
left-invariant Borel probability measure `μ` on `CompactF4`, in particular `f4HaarMeasure`). -/
theorem compactF4_haar_schur_orthogonality_measure (lam mu : Fin 4 → ℕ)
    (μ : Measure CompactF4) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ] :
    ∫ g : CompactF4, star (f4GroupIrrepChar lam g) * f4GroupIrrepChar mu g ∂μ =
      if lam = mu then (1 : ℂ) else 0 := by
  by_cases hlm : lam = mu
  · subst hlm; rw [if_pos rfl]; exact compactF4_haar_schur_self lam μ
  · rw [if_neg hlm]; exact compactF4_haar_schur_ne hlm μ

/-- **All-Weight Mathlib Haar–Schur Character Orthogonality on `(CompactF4, f4HaarMeasure)`.** -/
theorem compactF4_haar_schur_orthogonality (lam mu : Fin 4 → ℕ) :
    ∫ g : CompactF4, star (f4GroupIrrepChar lam g) * f4GroupIrrepChar mu g ∂f4HaarMeasure =
      if lam = mu then (1 : ℂ) else 0 :=
  compactF4_haar_schur_orthogonality_measure lam mu f4HaarMeasure

/-- **All-Weight Haar-Measure Schur Vanishing for `CompactF4`:** for every left-invariant Borel
probability measure `μ` and every dominant weight `lam`, `∫ g, χ_lam(g) ∂μ = 1` if `lam = 0` and `0` otherwise. -/
theorem compactF4_haar_integral_irrepChar_measure (lam : Fin 4 → ℕ)
    (μ : Measure CompactF4) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ] :
    ∫ g : CompactF4, f4GroupIrrepChar lam g ∂μ = if lam = 0 then (1 : ℂ) else 0 := by
  have h := compactF4_haar_schur_orthogonality_measure 0 lam μ
  simp_rw [f4GroupIrrepChar_zero, star_one, one_mul] at h
  rw [h]; by_cases h0 : lam = 0
  · subst h0; simp
  · simp [h0, Ne.symm h0]

theorem compactF4_haar_integral_irrepChar (lam : Fin 4 → ℕ) :
    ∫ g : CompactF4, f4GroupIrrepChar lam g ∂f4HaarMeasure = if lam = 0 then (1 : ℂ) else 0 :=
  compactF4_haar_integral_irrepChar_measure lam f4HaarMeasure

end
end EverythingIsALie.CompactLie.F4Haar
