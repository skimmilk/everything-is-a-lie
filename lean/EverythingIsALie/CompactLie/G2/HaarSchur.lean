/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.G2.ConjugacyAndDensity
import EverythingIsALie.CompactLie.G2.GroupIrreps
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Group.Integral

/-!
# Compact `G₂` Torus Weyl Character Match and Haar-Measure Schur Vanishing

For every dominant weight `(a, b) : ℕ × ℕ` of compact exceptional `G₂ = CompactG2`:
1. Proves continuity of `g2GroupIrrep a b` and its character `g ↦ Tr(g2GroupIrrep a b g)`.
2. Proves the exact torus Weyl character match
   `Tr(g2GroupIrrep a b (g2Torus θ₁ θ₂)) = g2Char a b θ₁ θ₂` and exact dimension
   `Module.finrank ℂ (g2GroupIrrepSpace a b) = g2WeylDim a b`.
3. Differentiates the five generating one-parameter subgroups of `CompactG2` and closes
   all 14 `𝔤₂(ℂ)` Chevalley generators by Lie brackets to prove Group Schur's Lemma on
   `g2GroupIrrepSpace a b`.
4. Proves exact Haar-measure Schur vanishing for any bi-invariant Borel probability measure `μ`:
   `∫ g : CompactG2, Tr(g2GroupIrrep a b g) ∂μ = if a = 0 ∧ b = 0 then 1 else 0`.
-/

namespace EverythingIsALie.CompactLie.G2Haar
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open LieAlgebra LieModule Module RootPairing MeasureTheory EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group
open EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.WeylDimension
  EverythingIsALie.Lie.WeylGroupWeightInvariance EverythingIsALie.Lie.ComplexWeylCharacterTheorem
noncomputable section

/-! ### 1. Continuity of `g2GroupIrrep` and Exact Torus Weyl Character Match -/

/-- Continuity of `g ↦ LinearMap.toContinuousLinearMap (g2GroupIrrep a b g)`. -/
theorem continuous_g2GroupIrrep_clm (a b : ℕ) :
    Continuous (fun g : CompactG2 => LinearMap.toContinuousLinearMap (g2GroupIrrep a b g)) := by
  let V := g2IrrepSubmodule a b
  let toEndV : (G2TensorIdx a b → G2TensorIdx a b → ℂ) →ₗ[ℂ] (g2GroupIrrepSpace a b →ₗ[ℂ] g2GroupIrrepSpace a b) :=
    { toFun := fun M => V.toSubmodule.orthogonalProjectionOnto.toLinearMap.comp ((Matrix.toEuclideanLin (Matrix.of M)).comp V.toSubmodule.subtype)
      map_add' := fun M₁ M₂ => LinearMap.ext fun v => by
        change V.toSubmodule.orthogonalProjectionOnto (Matrix.toEuclideanLin (Matrix.of M₁ + Matrix.of M₂) v.1) = _; rw [map_add, LinearMap.add_apply, map_add]; rfl
      map_smul' := fun c M => LinearMap.ext fun v => by
        change V.toSubmodule.orthogonalProjectionOnto (Matrix.toEuclideanLin (c • Matrix.of M) v.1) = _; rw [map_smul, LinearMap.smul_apply, map_smul]; rfl }
  let L : (G2TensorIdx a b → G2TensorIdx a b → ℂ) →L[ℂ] (g2GroupIrrepSpace a b →L[ℂ] g2GroupIrrepSpace a b) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => LinearMap.toContinuousLinearMap (toEndV M)
        map_add' := fun _ _ => ContinuousLinearMap.ext fun v => by simp [map_add]
        map_smul' := fun _ _ => ContinuousLinearMap.ext fun v => by simp [map_smul] }
  have hcont_entry (i j : Fin 7) : Continuous (fun g : CompactG2 => g2StdMat g i j) := by
    have hval (g : CompactG2) : g2StdMat g i j = ∑ l : Fin 7, ∑ k : Fin 7, g2WittUᴴ i k * (g.1.1 k l : ℂ) * g2WittU l j := by
      simp only [g2StdMat, Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul]
    simp_rw [hval]
    exact continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun k _ =>
      (continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_apply l).comp ((continuous_apply k).comp continuous_compactG2_val)))).mul continuous_const
  have hcont_mat (α β : G2TensorIdx a b) : Continuous (fun g : CompactG2 => g2TensorGroupMat a b (g2StdMat g) α β) :=
    continuous_finsetProd _ fun r _ => by cases r with
      | inl _ => exact hcont_entry _ _
      | inr _ => exact ((hcont_entry _ _).mul (hcont_entry _ _)).sub ((hcont_entry _ _).mul (hcont_entry _ _))
  have heq : (fun g : CompactG2 => LinearMap.toContinuousLinearMap (g2GroupIrrep a b g)) =
      fun g => L (fun α β => g2TensorGroupMat a b (g2StdMat g) α β) := funext fun g => ContinuousLinearMap.ext fun v => by
    change g2GroupIrrep a b g v = V.toSubmodule.orthogonalProjectionOnto (g2TensorGroupAct a b g v.1)
    exact (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (g2GroupIrrep a b g v)).symm
  rw [heq]; exact L.continuous.comp (continuous_pi fun α => continuous_pi fun β => hcont_mat α β)

/-- Continuity of the complex character `g ↦ LinearMap.trace ℂ _ (g2GroupIrrep a b g)`. -/
theorem continuous_g2GroupIrrep_char (a b : ℕ) :
    Continuous (fun g : CompactG2 => LinearMap.trace ℂ (g2GroupIrrepSpace a b) (g2GroupIrrep a b g)) := by
  let trL : (g2GroupIrrepSpace a b →L[ℂ] g2GroupIrrepSpace a b) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ (g2GroupIrrepSpace a b)).comp (ContinuousLinearMap.coeLM ℂ))
  exact trL.continuous.comp (continuous_g2GroupIrrep_clm a b)

private def g2TorusLie (θ₁ θ₂ : ℝ) : g2CartanLie :=
  ((θ₁ : ℂ) * Complex.I) • g2CartanH 0 + ((θ₂ : ℂ) * Complex.I) • g2CartanH 1
private def evalG2Torus (θ₁ θ₂ : ℝ) : AddMonoidAlgebra ℤ (Module.Dual ℂ g2CartanLie) →ₐ[ℤ] ℂ :=
  AddMonoidAlgebra.lift ℤ ℂ (Module.Dual ℂ g2CartanLie)
    { toFun := fun μ => Complex.exp ((Multiplicative.toAdd μ) (g2TorusLie θ₁ θ₂))
      map_one' := by simp
      map_mul' := fun μ ν => by simp [Complex.exp_add] }
private lemma evalG2Torus_single (θ₁ θ₂ : ℝ) (μ : Module.Dual ℂ g2CartanLie) (c : ℤ) :
    evalG2Torus θ₁ θ₂ (AddMonoidAlgebra.single μ c) = (c : ℂ) * Complex.exp (μ (g2TorusLie θ₁ θ₂)) := by simp [evalG2Torus]
private lemma evalG2Torus_weylAlt [Fintype (IsKilling.rootSystem g2CartanLie).weylGroup] (m₁ m₂ : ℤ) (θ₁ θ₂ : ℝ) :
    evalG2Torus θ₁ θ₂ (WeylDimension.weylAlt (IsKilling.rootSystem g2CartanLie) (g2WtFun (m₁ : ℂ) (m₂ : ℂ))) = g2Alt m₁ m₂ θ₁ θ₂ := by
  have halt : WeylDimension.weylAlt (IsKilling.rootSystem g2CartanLie) (g2WtFun (m₁ : ℂ) (m₂ : ℂ)) =
      ∑ w : WeylG2, (weylG2Sign w) • AddMonoidAlgebra.single (g2WtFun (weylG2Act1 w m₁ m₂ : ℂ) (weylG2Act2 w m₁ m₂ : ℂ)) (1 : ℤ) := by
    obtain ⟨e, heAct, heSign⟩ := g2WeylGroup_equiv_exists
    unfold WeylDimension.weylAlt; symm
    refine Fintype.sum_equiv e _ _ fun w => ?_
    congr 1
    · exact (heSign w).symm
    · exact congrArg (fun μ => AddMonoidAlgebra.single μ (1 : ℤ)) (heAct w m₁ m₂).symm
  rw [halt, map_sum]; unfold g2Alt
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_zsmul, evalG2Torus_single, zsmul_eq_mul, Int.cast_one, one_mul]
  have hexp : g2WtFun (weylG2Act1 w m₁ m₂ : ℂ) (weylG2Act2 w m₁ m₂ : ℂ) (g2TorusLie θ₁ θ₂) =
      (weylG2Act1 w m₁ m₂ : ℂ) * (θ₁ : ℂ) * Complex.I + (weylG2Act2 w m₁ m₂ : ℂ) * (θ₂ : ℂ) * Complex.I := by
    simp only [g2TorusLie, map_add, map_smul, g2WtFun_H0, g2WtFun_H1, smul_eq_mul]; ring
  rw [hexp, Complex.exp_add, ← mul_assoc]

private lemma g2GroupIrrep_torus_on_weightSpace (a b : ℕ) (θ₁ θ₂ : ℝ) (μ : g2CartanLie → ℂ)
    (v : g2GroupIrrepSpace a b) (hv : v ∈ genWeightSpace (g2GroupIrrepSpace a b) μ) :
    g2GroupIrrep a b (g2Torus θ₁ θ₂) v = Complex.exp (μ (g2TorusLie θ₁ θ₂)) • v := by
  let d : Fin 7 → ℂ := ![((θ₁ : ℂ) + (θ₂ : ℂ)) * Complex.I, (θ₁ : ℂ) * Complex.I, (θ₂ : ℂ) * Complex.I, 0,
    -((θ₂ : ℂ) * Complex.I), -((θ₁ : ℂ) * Complex.I), -(((θ₁ : ℂ) + (θ₂ : ℂ)) * Complex.I)]
  have hdiagL : (g2TorusLie θ₁ θ₂).1.1 = Matrix.diagonal d := by
    rw [g2Cartan_val_eq_diagonal (g2TorusLie θ₁ θ₂)]
    have h1 : (g2TorusLie θ₁ θ₂).1.1 1 1 = (θ₁ : ℂ) * Complex.I := by simp [g2TorusLie]
    have h2 : (g2TorusLie θ₁ θ₂).1.1 2 2 = (θ₂ : ℂ) * Complex.I := by simp [g2TorusLie]
    congr 1; funext i; fin_cases i <;> simp [d, h1, h2] <;> ring
  have hdiagG : g2StdMat (g2Torus θ₁ θ₂) = Matrix.diagonal (fun i => Complex.exp (d i)) := by
    rw [g2StdMat_torus]; congr 1; funext i; fin_cases i <;> simp [g2TorusDiag7, d]
  let w (α : G2TensorIdx a b) : ℂ := (∑ i : Fin a, d (α (Sum.inl i))) + ∑ j : Fin b, (d (α (Sum.inr j)).1.1 + d (α (Sum.inr j)).1.2)
  have hL_coord (u : g2GroupIrrepSpace a b) (α : G2TensorIdx a b) :
      ((LieModule.toEnd ℂ g2CartanLie (g2GroupIrrepSpace a b) (g2TorusLie θ₁ θ₂) u).1).ofLp α = w α * u.1.ofLp α := by
    change (g2TensorLieMat a b (g2TorusLie θ₁ θ₂).1.1 *ᵥ u.1.ofLp) α = _
    rw [hdiagL, g2TensorLieMat_diagonal, Matrix.mulVec_diagonal]
  have hG_coord (α : G2TensorIdx a b) :
      ((g2GroupIrrep a b (g2Torus θ₁ θ₂) v).1).ofLp α = Complex.exp (w α) * v.1.ofLp α := by
    change (g2TensorGroupMat a b (g2StdMat (g2Torus θ₁ θ₂)) *ᵥ v.1.ofLp) α = _
    rw [hdiagG, g2TensorGroupMat_diagonal, Matrix.mulVec_diagonal]; congr 1
    simp only [w, Complex.exp_add, Complex.exp_sum]
  obtain ⟨k, hk⟩ := (mem_genWeightSpace _ _ _).mp hv (g2TorusLie θ₁ θ₂)
  have hpow (n : ℕ) (α : G2TensorIdx a b) :
      ((((LieModule.toEnd ℂ g2CartanLie (g2GroupIrrepSpace a b) (g2TorusLie θ₁ θ₂) -
        μ (g2TorusLie θ₁ θ₂) • (1 : Module.End ℂ (g2GroupIrrepSpace a b))) ^ n) v).1).ofLp α =
        (w α - μ (g2TorusLie θ₁ θ₂)) ^ n * v.1.ofLp α := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
      let u : g2GroupIrrepSpace a b := ((LieModule.toEnd ℂ g2CartanLie (g2GroupIrrepSpace a b) (g2TorusLie θ₁ θ₂) -
        μ (g2TorusLie θ₁ θ₂) • (1 : Module.End ℂ (g2GroupIrrepSpace a b))) ^ n) v
      change ((LieModule.toEnd ℂ g2CartanLie (g2GroupIrrepSpace a b) (g2TorusLie θ₁ θ₂) u).1).ofLp α -
        μ (g2TorusLie θ₁ θ₂) * u.1.ofLp α = _
      rw [hL_coord u α, ih]; ring
  apply Subtype.ext; apply WithLp.ofLp_injective; ext α
  rw [hG_coord]; change Complex.exp (w α) * v.1.ofLp α = Complex.exp (μ (g2TorusLie θ₁ θ₂)) * v.1.ofLp α
  have h0 : (w α - μ (g2TorusLie θ₁ θ₂)) ^ k * v.1.ofLp α = 0 := by rw [← hpow k α, hk]; rfl
  rcases mul_eq_zero.mp h0 with hw | hv0
  · rw [sub_eq_zero.mp (eq_zero_of_pow_eq_zero hw)]
  · simp [hv0]

private lemma trace_of_directSum_scalar {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (S : ι → Submodule ℂ M) (hds : DirectSum.IsInternal S) (T : Module.End ℂ M) (c : ι → ℂ)
    (hT : ∀ i (v : M), v ∈ S i → T v = c i • v) :
    LinearMap.trace ℂ M T = ∑ i : ι, (Module.finrank ℂ (S i) : ℂ) * c i := by
  let e : (∀ i : ι, S i) ≃ₗ[ℂ] M :=
    (DirectSum.linearEquivFunOnFintype ℂ ι fun i => S i).symm.trans (LinearEquiv.ofBijective (DirectSum.coeLinearMap S) hds)
  let B := (Pi.basis fun i : ι => Module.finBasis ℂ (S i)).map e
  have hB (i : ι) (j : Fin (Module.finrank ℂ (S i))) : B ⟨i, j⟩ ∈ S i := by
    have he : B ⟨i, j⟩ = (Module.finBasis ℂ (S i) j : M) := by
      simp only [B, e, Basis.map_apply, LinearEquiv.trans_apply, Pi.basis_apply, DirectSum.linearEquivFunOnFintype_symm_single]
      exact DirectSum.coeLinearMap_of S i (Module.finBasis ℂ (S i) j)
    rw [he]; exact (Module.finBasis ℂ (S i) j).2
  rw [LinearMap.trace_eq_matrix_trace ℂ B, Matrix.trace, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd (j : Fin (Module.finrank ℂ (S i))) : LinearMap.toMatrix B B T ⟨i, j⟩ ⟨i, j⟩ = c i := by
    rw [LinearMap.toMatrix_apply, hT i (B ⟨i, j⟩) (hB i j), map_smul, B.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  simp [Matrix.diag_apply, hd]

private lemma evalG2Torus_formalChar_eq_groupChar (a b : ℕ) (θ₁ θ₂ : ℝ) :
    evalG2Torus θ₁ θ₂ (formalChar g2CartanLie (g2GroupIrrepSpace a b)) =
      LinearMap.trace ℂ (g2GroupIrrepSpace a b) (g2GroupIrrep a b (g2Torus θ₁ θ₂)) := by
  classical
  let M := g2GroupIrrepSpace a b
  have hds : DirectSum.IsInternal (fun χ : Weight ℂ g2CartanLie M => (genWeightSpace M χ).toSubmodule) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (LieSubmodule.iSupIndep_toSubmodule.mpr <| iSupIndep_genWeightSpace' ℂ g2CartanLie M)
      (LieSubmodule.iSup_toSubmodule_eq_top.mpr <| iSup_genWeightSpace_eq_top' ℂ g2CartanLie M)
  have htr : LinearMap.trace ℂ M (g2GroupIrrep a b (g2Torus θ₁ θ₂)) =
      ∑ χ : Weight ℂ g2CartanLie M, (Module.finrank ℂ (genWeightSpace M χ) : ℂ) * Complex.exp ((χ : g2CartanLie → ℂ) (g2TorusLie θ₁ θ₂)) :=
    trace_of_directSum_scalar (fun χ : Weight ℂ g2CartanLie M => (genWeightSpace M χ).toSubmodule) hds
      (g2GroupIrrep a b (g2Torus θ₁ θ₂)) (fun χ => Complex.exp ((χ : g2CartanLie → ℂ) (g2TorusLie θ₁ θ₂)))
      (fun χ v hv => g2GroupIrrep_torus_on_weightSpace a b θ₁ θ₂ (⇑χ) v hv)
  rw [htr, evalG2Torus, AddMonoidAlgebra.lift_apply, Finsupp.sum]; symm
  refine Finset.sum_bij (fun χ _ => Weight.toLinear ℂ g2CartanLie M χ) (fun χ _ => ?_)
    (fun χ₁ _ χ₂ _ h => by ext H; exact LinearMap.congr_fun h H) (fun μ hμ => ?_) (fun χ _ => by simp [formalChar_apply]; rfl)
  · rw [formalChar_support_iff]; exact χ.2
  · have hne : genWeightSpace M (⇑μ) ≠ ⊥ := (formalChar_support_iff (H := g2CartanLie) M μ).mp hμ
    exact ⟨⟨⇑μ, hne⟩, Finset.mem_univ _, LinearMap.ext fun _ => rfl⟩

private lemma g2GroupIrrep_torus_weyl_alt (a b : ℕ) (θ₁ θ₂ : ℝ) :
    g2WeylDenom θ₁ θ₂ * LinearMap.trace ℂ (g2GroupIrrepSpace a b) (g2GroupIrrep a b (g2Torus θ₁ θ₂)) =
      g2WeylAlt a b θ₁ θ₂ := by
  have : Finite (IsKilling.rootSystem g2CartanLie).weylGroup := finite_weylGroup_charZero (H := g2CartanLie)
  let _ : Fintype (IsKilling.rootSystem g2CartanLie).weylGroup := Fintype.ofFinite _
  have : LieModule.IsIrreducible ℂ G2C (g2GroupIrrepSpace a b) := g2GroupIrrepSpace_isIrreducible a b
  have hW := (complex_weyl_character_and_dimension_formula g2PosBase (g2IrrepHWVec_isHighestWeightVector a b)).1
  have hev := congrArg (evalG2Torus θ₁ θ₂) hW
  rw [map_mul, weylRho_g2_eq, evalG2Torus_formalChar_eq_groupChar] at hev
  have hsum : g2WtFun (a + 2 * b : ℂ) (a + b : ℂ) + g2WtFun 3 2 = g2WtFun (g2Shifted1 a b : ℂ) (g2Shifted2 a b : ℂ) :=
    LinearMap.ext fun H => by simp [g2WtFun, g2Shifted1, g2Shifted2]; ring
  rw [hsum, show g2WtFun (3 : ℂ) 2 = g2WtFun ((g2Shifted1 0 0 : ℤ) : ℂ) ((g2Shifted2 0 0 : ℤ) : ℂ) by
    simp [g2Shifted1, g2Shifted2], evalG2Torus_weylAlt, evalG2Torus_weylAlt] at hev
  exact hev

/-- **Exact Torus Weyl Character Match for Compact `G₂`:** for every dominant weight `(a, b) ∈ ℕ²`,
the character of `g2GroupIrrep a b` restricted to `g2Torus θ₁ θ₂` equals `g2Char a b θ₁ θ₂`. -/
theorem g2GroupIrrep_torus_char (a b : ℕ) (θ₁ θ₂ : ℝ) :
    LinearMap.trace ℂ (g2GroupIrrepSpace a b) (g2GroupIrrep a b (g2Torus θ₁ θ₂)) = g2Char a b θ₁ θ₂ :=
  eq_of_g2WeylDenom_mul_eq_torus ((continuous_g2GroupIrrep_char a b).comp continuous_g2Torus)
    (g2Char_continuous a b) (fun φ₁ φ₂ => (g2GroupIrrep_torus_weyl_alt a b φ₁ φ₂).trans (g2_weyl_character_formula a b φ₁ φ₂).symm) θ₁ θ₂

/-- Exact dimension of `g2GroupIrrepSpace a b` equals the `G₂` Weyl dimension `g2WeylDim a b`. -/
theorem g2GroupIrrep_finrank (a b : ℕ) : Module.finrank ℂ (g2GroupIrrepSpace a b) = g2WeylDim a b := by
  have h0 := g2GroupIrrep_torus_char a b 0 0
  rw [g2Torus_zero, map_one, show (1 : Module.End ℂ (g2GroupIrrepSpace a b)) = LinearMap.id from rfl, LinearMap.trace_id, g2Char_zero] at h0
  exact Nat.cast_injective h0

/-! ### 2. Five-Path Lie-Bracket Differentiation and Group Schur's Lemma on `CompactG2` -/

private lemma commute_g2C_of_path {a b : ℕ} (T : Module.End ℂ (g2GroupIrrepSpace a b))
    (γ : ℝ → CompactG2) (X : G2C) (h0 : γ 0 = 1)
    (hderiv : ∀ i j, HasDerivAt (fun t : ℝ => g2StdMat (γ t) i j) (X.1 i j) 0)
    (hcomm : ∀ t : ℝ, T.comp (g2GroupIrrep a b (γ t)) = (g2GroupIrrep a b (γ t)).comp T) :
    ∀ v : g2GroupIrrepSpace a b, T ⁅X, v⁆ = ⁅X, T v⁆ := fun v => by
  let V := g2IrrepSubmodule a b
  let toCLM : (G2TensorIdx a b → G2TensorIdx a b → ℂ) →ₗ[ℂ] (G2TensorSpace a b →L[ℂ] G2TensorSpace a b) :=
    { toFun := fun M => LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Matrix.of M))
      map_add' := fun M₁ M₂ => ContinuousLinearMap.ext fun w => by change Matrix.toEuclideanLin (Matrix.of M₁ + Matrix.of M₂) w = _; rw [map_add]; rfl
      map_smul' := fun c M => ContinuousLinearMap.ext fun w => by change Matrix.toEuclideanLin (c • Matrix.of M) w = _; rw [map_smul]; rfl }
  have hP (w : G2TensorSpace a b) : HasDerivAt (fun t : ℝ => g2TensorGroupAct a b (γ t) w) (⁅X, w⁆) 0 :=
    (((ContinuousLinearMap.apply ℂ (G2TensorSpace a b) w).comp (LinearMap.toContinuousLinearMap toCLM)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_pi.mpr fun α => hasDerivAt_pi.mpr fun β => hasDerivAt_g2TensorGroupMat a b (by rw [h0, g2StdMat_one]) hderiv α β)
  let T_ext : G2TensorSpace a b →L[ℂ] G2TensorSpace a b :=
    (V.toSubmodule.subtypeL.comp (LinearMap.toContinuousLinearMap T)).comp V.toSubmodule.orthogonalProjectionOnto
  have hT_ext (u : g2GroupIrrepSpace a b) : T_ext u.1 = (T u).1 := by
    change (T (V.toSubmodule.orthogonalProjectionOnto u.1)).1 = (T u).1
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u]
  have hL : HasDerivAt (fun t : ℝ => T_ext (g2TensorGroupAct a b (γ t) v.1)) (T_ext ⁅X, v.1⁆) 0 :=
    (T_ext.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hP v.1)
  have hR : HasDerivAt (fun t : ℝ => g2TensorGroupAct a b (γ t) (T v).1) (⁅X, (T v).1⁆) 0 := hP (T v).1
  have hfun : (fun t : ℝ => T_ext (g2TensorGroupAct a b (γ t) v.1)) = fun t => g2TensorGroupAct a b (γ t) (T v).1 := funext fun t => by
    have h1 := congrArg Subtype.val (LinearMap.congr_fun (hcomm t) v)
    change (T (g2GroupIrrep a b (γ t) v)).1 = g2TensorGroupAct a b (γ t) (T v).1 at h1
    rw [← h1, ← hT_ext]; rfl
  rw [hfun] at hL; exact Subtype.ext ((hT_ext ⁅X, v⁆).symm.trans (hL.unique hR))

/-- Any `CompactG2`-equivariant endomorphism of `g2GroupIrrepSpace a b` is `𝔤₂(ℂ)`-equivariant. -/
theorem commute_g2C_of_commute_g2 (a b : ℕ) (T : Module.End ℂ (g2GroupIrrepSpace a b))
    (hcomm : ∀ g : CompactG2, T.comp (g2GroupIrrep a b g) = (g2GroupIrrep a b g).comp T)
    (X : G2C) (v : g2GroupIrrepSpace a b) : T ⁅X, v⁆ = ⁅X, T v⁆ := by
  let P (Y : G2C) : Prop := ∀ w : g2GroupIrrepSpace a b, T ⁅Y, w⁆ = ⁅Y, T w⁆
  have hadd {Y Z : G2C} (hY : P Y) (hZ : P Z) : P (Y + Z) := fun w => by rw [add_lie, add_lie, map_add, hY, hZ]
  have hsm {Y : G2C} (c : ℂ) (hY : P Y) : P (c • Y) := fun w => by rw [smul_lie, smul_lie, map_smul, hY]
  have hlie {Y Z : G2C} (hY : P Y) (hZ : P Z) : P ⁅Y, Z⁆ := fun w => by rw [lie_lie, lie_lie, map_sub, hY, hZ, hZ, hY]
  have hsplit {A B : G2C} (hsub : P (A - B)) (hplus : P (A + B)) : P A ∧ P B :=
    ⟨by rw [show A = (1 / 2 : ℂ) • (A - B) + (1 / 2 : ℂ) • (A + B) by module]; exact hadd (hsm _ hsub) (hsm _ hplus),
     by rw [show B = (-(1 / 2 : ℂ)) • (A - B) + (1 / 2 : ℂ) • (A + B) by module]; exact hadd (hsm _ hsub) (hsm _ hplus)⟩
  have hH0 : P (g2H 0) := fun w => by
    have h := commute_g2C_of_path T (fun t => g2Torus (t * 1) (t * 0)) _ (by simp [g2Torus_zero]) (hasDerivAt_g2Torus_stdMat 1 0) (fun _ => hcomm _) w
    simpa using h
  have hH1 : P (g2H 1) := fun w => by
    have h := commute_g2C_of_path T (fun t => g2Torus (t * 0) (t * 1)) _ (by simp [g2Torus_zero]) (hasDerivAt_g2Torus_stdMat 0 1) (fun _ => hcomm _) w
    simpa using h
  have hbr0 := g2_cartan_brackets (g2CartanH 0)
  have hEa2Fa2_sub : P (g2Ea2 - g2Fa2) := commute_g2C_of_path T g2SU3Rot01 _ g2_oneParam_laws.1.1 hasDerivAt_g2SU3Rot01_stdMat (fun _ => hcomm _)
  have hEa2Fa2_add : P (g2Ea2 + g2Fa2) := by
    have h := hlie hH0 hEa2Fa2_sub
    rwa [lie_sub, show ⁅g2H 0, g2Ea2⁆ = g2Ea2 by simpa using hbr0.2.1.1, show ⁅g2H 0, g2Fa2⁆ = -g2Fa2 by simpa using hbr0.2.1.2, sub_neg_eq_add] at h
  obtain ⟨hEa2, hFa2⟩ := hsplit hEa2Fa2_sub hEa2Fa2_add
  have hEl12Fl12_sub : P (g2El12 - g2Fl12) := commute_g2C_of_path T g2SU3Rot12 _ g2_oneParam_laws.2.1.1 hasDerivAt_g2SU3Rot12_stdMat (fun _ => hcomm _)
  have hEl12Fl12_add : P (g2El12 + g2Fl12) := by
    have h := hlie hH0 hEl12Fl12_sub
    rwa [lie_sub, show ⁅g2H 0, g2El12⁆ = g2El12 by simpa using hbr0.2.2.2.2.1.1, show ⁅g2H 0, g2Fl12⁆ = -g2Fl12 by simpa using hbr0.2.2.2.2.1.2, sub_neg_eq_add] at h
  obtain ⟨hEl12, hFl12⟩ := hsplit hEl12Fl12_sub hEl12Fl12_add
  have hR : P ((1 / 2 : ℂ) • (g2Es10 - g2Fs10) - (Complex.I / 2 : ℂ) • (g2El12 + g2Fl12)) :=
    commute_g2C_of_path T g2Rot01 _ g2_oneParam_laws.2.2.1 hasDerivAt_g2Rot01_stdMat (fun _ => hcomm _)
  have hEs10Fs10_sub : P (g2Es10 - g2Fs10) := by
    have h := hsm (2 : ℂ) (hadd hR (hsm (Complex.I / 2 : ℂ) hEl12Fl12_add))
    rwa [sub_add_cancel, smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul] at h
  have hEs10Fs10_add : P (g2Es10 + g2Fs10) := by
    have h := hlie hH0 hEs10Fs10_sub
    rwa [lie_sub, show ⁅g2H 0, g2Es10⁆ = g2Es10 by simpa using hbr0.2.2.1.1, show ⁅g2H 0, g2Fs10⁆ = -g2Fs10 by simpa using hbr0.2.2.1.2, sub_neg_eq_add] at h
  obtain ⟨hEs10, hFs10⟩ := hsplit hEs10Fs10_sub hEs10Fs10_add
  have hEl21 : P g2El21 := g2_lie_Ea2_El12 ▸ hlie hEa2 hEl12
  have hFl21 : P g2Fl21 := by
    rw [show g2Fl21 = ⁅g2Fl12, g2Fa2⁆ from (g2ConjTranspose_lie g2Ea2 g2El12).symm.trans (congrArg g2ConjTranspose g2_lie_Ea2_El12) |>.symm]
    exact hlie hFl12 hFa2
  have hEa1 : P g2Ea1 := g2_lie_Fa2_Es10 ▸ hlie hFa2 hEs10
  have hFa1 : P g2Fa1 := by
    have hct : g2Fa1 = ⁅g2Fs10, g2Ea2⁆ := by
      have hfa2 : g2Ea2 = g2ConjTranspose g2Fa2 := Subtype.ext (Matrix.conjTranspose_conjTranspose _).symm
      rw [hfa2]; change g2ConjTranspose g2Ea1 = ⁅g2ConjTranspose g2Es10, g2ConjTranspose g2Fa2⁆
      rw [← g2ConjTranspose_lie, g2_lie_Fa2_Es10]
    rw [hct]; exact hlie hFs10 hEa2
  have hEs11 : P g2Es11 := g2_lie_Ea1_Es10 ▸ hsm _ (hlie hEa1 hEs10)
  have hFs11 : P g2Fs11 := by
    have hct : g2Fs11 = ((1 / 2 : ℂ) * Complex.I) • ⁅g2Fs10, g2Fa1⁆ := by
      have h1 := congrArg g2ConjTranspose g2_lie_Ea1_Es10
      have hsm_ct (c : ℂ) (Z : G2C) : g2ConjTranspose (c • Z) = (star c) • g2ConjTranspose Z := Subtype.ext (Matrix.conjTranspose_smul c Z.1)
      rw [hsm_ct, g2ConjTranspose_lie] at h1
      have hsc : star (-(1 / 2 : ℂ) * Complex.I) = (1 / 2 : ℂ) * Complex.I := by simp
      rw [hsc] at h1; exact h1.symm
    rw [hct]; exact hsm _ (hlie hFs10 hFa1)
  have hgen (k : Fin 14) : P (g2Basis14 k) := by
    fin_cases k
    exacts [hH0, hH1, hEa1, hFa1, hEa2, hFa2, hEs10, hFs10, hEs11, hFs11, hEl12, hFl12, hEl21, hFl21]
  have hmem : X ∈ Submodule.span ℂ (Set.range g2Basis14) := g2Basis14_span_eq_top.symm ▸ Submodule.mem_top
  exact Submodule.span_induction (p := fun Y _ => P Y) (by rintro _ ⟨k, rfl⟩; exact hgen k)
    (fun w => by simp) (fun _ _ _ _ h1 h2 => hadd h1 h2) (fun c _ _ h1 => hsm c h1) hmem v

/-- **Group Schur's Lemma for Compact `G₂`:** every `CompactG2`-equivariant endomorphism of
`g2GroupIrrepSpace a b` is a complex scalar multiple of the identity. -/
theorem g2GroupIrrep_schur (a b : ℕ) (P : Module.End ℂ (g2GroupIrrepSpace a b))
    (hcomm : ∀ g : CompactG2, P.comp (g2GroupIrrep a b g) = (g2GroupIrrep a b g).comp P) :
    ∃ c : ℂ, P = c • LinearMap.id := by
  have : LieModule.IsIrreducible ℂ G2C (g2GroupIrrepSpace a b) := g2GroupIrrepSpace_isIrreducible a b
  have hg2 := commute_g2C_of_commute_g2 a b P hcomm
  have hv := g2IrrepHWVec_isHighestWeightVector a b
  have hPwt : P (g2IrrepHWVec a b) ∈ genWeightSpace (g2GroupIrrepSpace a b) (⇑(g2WtFun (a + 2 * b : ℂ) (a + b : ℂ))) :=
    (mem_genWeightSpace _ _ _).mpr fun H => ⟨1, by
      rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]
      change ⁅(H : G2C), P (g2IrrepHWVec a b)⁆ - g2WtFun (a + 2 * b : ℂ) (a + b : ℂ) H • P (g2IrrepHWVec a b) = 0
      rw [← hg2 (H : G2C)]; change P ⁅H, g2IrrepHWVec a b⁆ - _ = 0; rw [hv.lie_cartan H, map_smul, sub_self]⟩
  have htop : LieSubmodule.lieSpan ℂ G2C {g2IrrepHWVec a b} = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left fun hbot =>
      hv.ne_zero (by have hm : g2IrrepHWVec a b ∈ LieSubmodule.lieSpan ℂ G2C {g2IrrepHWVec a b} := LieSubmodule.subset_lieSpan rfl; rwa [hbot, LieSubmodule.mem_bot] at hm)
  have hmem : P (g2IrrepHWVec a b) ∈ Submodule.span ℂ ({g2IrrepHWVec a b} : Set (g2GroupIrrepSpace a b)) := by
    rw [← cyclic_inf_genWeightSpace_eq_span_singleton g2PosBase hv]; exact ⟨by rw [htop]; trivial, hPwt⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem; refine ⟨c, ?_⟩
  let Q : Module.End ℂ (g2GroupIrrepSpace a b) := P - c • LinearMap.id
  let K : LieSubmodule ℂ G2C (g2GroupIrrepSpace a b) :=
    { toSubmodule := LinearMap.ker Q
      lie_mem := fun {X w} hw => by
        change Q w = 0 at hw; change Q ⁅X, w⁆ = 0
        have hQ : Q ⁅X, w⁆ = ⁅X, Q w⁆ := by simp only [Q, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hg2, lie_sub, lie_smul]
        rw [hQ, hw, lie_zero] }
  have hhwK : g2IrrepHWVec a b ∈ K := by change Q (g2IrrepHWVec a b) = 0; simp [Q, hc]
  have hKtop : K = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top K).resolve_left fun hbot =>
    hv.ne_zero (by rwa [hbot, LieSubmodule.mem_bot] at hhwK)
  exact LinearMap.ext fun w => sub_eq_zero.mp (by rw [hKtop]; trivial : w ∈ K)

/-! ### 3. Exact Haar-Measure Schur Vanishing on `CompactG2` -/

private lemma g2GroupIrrep_hwVec_neg_one {a b : ℕ} (hne : ¬(a = 0 ∧ b = 0)) :
    g2GroupIrrep a b (g2Torus (Real.pi / ((a + 2 * b : ℕ) : ℝ)) 0) (g2IrrepHWVec a b) = (-1 : ℂ) • g2IrrepHWVec a b := by
  have hab : (a : ℂ) + 2 * (b : ℂ) ≠ 0 := by exact_mod_cast (show a + 2 * b ≠ 0 by omega)
  have h := g2GroupIrrep_torus_on_weightSpace a b (Real.pi / ((a + 2 * b : ℕ) : ℝ)) 0
    (⇑(g2WtFun (a + 2 * b : ℂ) (a + b : ℂ))) (g2IrrepHWVec a b) ((g2IrrepHWVec_isHighestWeightVector a b).mem_genWeightSpace g2PosBase)
  rw [h]; congr 1
  rw [show g2WtFun (a + 2 * b : ℂ) (a + b : ℂ) (g2TorusLie (Real.pi / ((a + 2 * b : ℕ) : ℝ)) 0) = (Real.pi : ℂ) * Complex.I by
    simp only [g2TorusLie, map_add, map_smul, g2WtFun_H0, g2WtFun_H1, smul_eq_mul]; push_cast; field_simp [hab]; ring,
    Complex.exp_pi_mul_I]

private lemma g2GroupIrrep_trivial (g : CompactG2) : g2GroupIrrep 0 0 g = LinearMap.id := by
  apply LinearMap.ext; intro v; apply Subtype.ext; apply WithLp.ofLp_injective; ext α
  change (g2TensorGroupMat 0 0 (g2StdMat g) *ᵥ v.1.ofLp) α = v.1.ofLp α
  have huniq : Unique (G2TensorIdx 0 0) := ⟨⟨fun r => r.elim Fin.elim0 Fin.elim0⟩, fun f => funext fun r => r.elim Fin.elim0 Fin.elim0⟩
  simp [Matrix.mulVec, dotProduct, g2TensorGroupMat]; rw [huniq.uniq α]

/-- **Exact Haar-Measure Schur Vanishing for Compact `G₂`:** for ANY bi-invariant Borel
probability measure `μ` on `CompactG2` and every dominant weight `(a, b) ∈ ℕ²`,
`∫ g, Tr(g2GroupIrrep a b g) ∂μ = 1` if `(a, b) = (0, 0)` and `0` otherwise. -/
theorem g2_haar_integral_irrep_char (a b : ℕ) (μ : Measure CompactG2)
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ] [IsProbabilityMeasure μ] :
    ∫ g : CompactG2, LinearMap.trace ℂ (g2GroupIrrepSpace a b) (g2GroupIrrep a b g) ∂μ =
      if a = 0 ∧ b = 0 then (1 : ℂ) else 0 := by
  by_cases h00 : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h00; rw [if_pos ⟨rfl, rfl⟩]
    have hconst : (fun g : CompactG2 => LinearMap.trace ℂ (g2GroupIrrepSpace 0 0) (g2GroupIrrep 0 0 g)) = fun _ => 1 :=
      funext fun g => by rw [g2GroupIrrep_trivial g, LinearMap.trace_id, g2GroupIrrep_finrank 0 0]; norm_num [g2WeylDim]
    rw [hconst, integral_const, probReal_univ, one_smul]
  · rw [if_neg h00]
    let ρ : CompactG2 → (g2GroupIrrepSpace a b →L[ℂ] g2GroupIrrepSpace a b) :=
      fun g => LinearMap.toContinuousLinearMap (g2GroupIrrep a b g)
    have hρ_int : Integrable ρ μ := (continuous_g2GroupIrrep_clm a b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    let Pclm : g2GroupIrrepSpace a b →L[ℂ] g2GroupIrrepSpace a b := ∫ g : CompactG2, ρ g ∂μ
    have hleft : ∀ h : CompactG2, (g2GroupIrrep a b h).comp Pclm.toLinearMap = Pclm.toLinearMap := fun h => by
      let L := ContinuousLinearMap.compL ℂ (g2GroupIrrepSpace a b) (g2GroupIrrepSpace a b) (g2GroupIrrepSpace a b) (ρ h)
      have hL_eq : (fun g : CompactG2 => L (ρ g)) = fun g => ρ (h * g) := funext fun g => by ext v; simp [L, ρ, map_mul]
      exact congrArg ContinuousLinearMap.toLinearMap
        (by rw [← L.integral_comp_comm hρ_int, hL_eq, integral_mul_left_eq_self ρ h] : L Pclm = Pclm)
    have hright : ∀ h : CompactG2, Pclm.toLinearMap.comp (g2GroupIrrep a b h) = Pclm.toLinearMap := fun h => by
      let R := (ContinuousLinearMap.compL ℂ (g2GroupIrrepSpace a b) (g2GroupIrrepSpace a b) (g2GroupIrrepSpace a b)).flip (ρ h)
      have hR_eq : (fun g : CompactG2 => R (ρ g)) = fun g => ρ (g * h) := funext fun g => by ext v; simp [R, ρ, map_mul]
      exact congrArg ContinuousLinearMap.toLinearMap
        (by rw [← R.integral_comp_comm hρ_int, hR_eq, integral_mul_right_eq_self ρ h] : R Pclm = Pclm)
    obtain ⟨c, hc⟩ := g2GroupIrrep_schur a b Pclm.toLinearMap fun h => by rw [hright h, hleft h]
    have hc0 : c = 0 := by
      let h₀ : CompactG2 := g2Torus (Real.pi / ((a + 2 * b : ℕ) : ℝ)) 0
      have heq := LinearMap.congr_fun (hleft h₀) (g2IrrepHWVec a b); rw [hc] at heq
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul, h₀,
        g2GroupIrrep_hwVec_neg_one h00, smul_smul] at heq
      have h2 : (2 * c) • g2IrrepHWVec a b = 0 := by
        have hsub := sub_eq_zero.mpr heq
        rw [← sub_smul, show c * -1 - c = -(2 * c) by ring, neg_smul, neg_eq_zero] at hsub; exact hsub
      exact (mul_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right (g2IrrepHWVec_isHighestWeightVector a b).ne_zero)).resolve_left (by norm_num)
    let trL : (g2GroupIrrepSpace a b →L[ℂ] g2GroupIrrepSpace a b) →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ (g2GroupIrrepSpace a b)).comp (ContinuousLinearMap.coeLM ℂ))
    have htr_int : ∫ g : CompactG2, LinearMap.trace ℂ (g2GroupIrrepSpace a b) (g2GroupIrrep a b g) ∂μ = trL Pclm := by
      simpa [trL, ρ] using trL.integral_comp_comm hρ_int
    rw [htr_int]; change LinearMap.trace ℂ (g2GroupIrrepSpace a b) Pclm.toLinearMap = 0; rw [hc, hc0, zero_smul, map_zero]

end
end EverythingIsALie.CompactLie.G2Haar
