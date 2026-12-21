/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.Sp2GroupIrreps
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Group.Integral

/-!
# Compact `Sp(2) = Spin(5)` Torus Weyl Character Match and Haar-Measure Schur Orthogonality

For every dominant weight `(a, b) : ℕ × ℕ` of `CompactSp 2`:
- proves continuity of `sp2GroupIrrep a b` and its character `U ↦ Tr(sp2GroupIrrep a b U)`,
- proves exact torus Weyl character match `Tr(sp2GroupIrrep a b (sp2Torus θ₁ θ₂)) = sp2Char a b θ₁ θ₂`
  and `Module.finrank ℂ (sp2GroupIrrepSpace a b) = sp2WeylDim a b`,
- equips `CompactSp k` with its compact topological-group and Borel measurable structures,
- differentiates ten explicit 1-parameter subgroups of `CompactSp 2` at the identity to prove
  group Schur's lemma on `sp2GroupIrrepSpace a b`,
- proves exact Haar-measure character vanishing for any bi-invariant Borel probability measure `μ`:
  `∫ U : CompactSp 2, Tr(sp2GroupIrrep a b U) ∂μ = if a = 0 ∧ b = 0 then 1 else 0`.
-/

namespace EverythingIsALie.CompactLie
open EverythingIsALie.Lie
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open scoped Matrix BigOperators
open LieAlgebra LieModule Module RootPairing MeasureTheory
open EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.WeylDimension
  EverythingIsALie.Lie.WeylGroupWeightInvariance EverythingIsALie.Lie.ComplexWeylCharacterTheorem

noncomputable section

private abbrev Mat2S := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ
private abbrev Mat2C := Matrix (Fin 2) (Fin 2) ℂ

private lemma continuous_compactSp_val (k : ℕ) : Continuous (fun U : CompactSp k => U.1.1) :=
  (continuous_subtype_val : Continuous (fun U : Matrix.unitaryGroup (Fin k ⊕ Fin k) ℂ => U.1)).comp
    (continuous_subtype_val : Continuous (fun U : CompactSp k => U.1))

/-! ### 1. Continuity of `sp2GroupIrrep` and Exact Torus Weyl Character Match -/

/-- Continuity of `U ↦ LinearMap.toContinuousLinearMap (sp2GroupIrrep a b U)`. -/
theorem continuous_sp2GroupIrrep_clm (a b : ℕ) :
    Continuous (fun U : CompactSp 2 => LinearMap.toContinuousLinearMap (sp2GroupIrrep a b U)) := by
  let V := sp2IrrepSubmodule a b
  let toEndV : (Sp2TensorIdx a b → Sp2TensorIdx a b → ℂ) →ₗ[ℂ] (sp2GroupIrrepSpace a b →ₗ[ℂ] sp2GroupIrrepSpace a b) :=
    { toFun := fun M => V.toSubmodule.orthogonalProjectionOnto.toLinearMap.comp ((Matrix.toEuclideanLin (Matrix.of M)).comp V.toSubmodule.subtype)
      map_add' := fun M₁ M₂ => LinearMap.ext fun v => by
        change V.toSubmodule.orthogonalProjectionOnto (Matrix.toEuclideanLin (Matrix.of M₁ + Matrix.of M₂) v.1) = _; rw [map_add, LinearMap.add_apply, map_add]; rfl
      map_smul' := fun c M => LinearMap.ext fun v => by
        change V.toSubmodule.orthogonalProjectionOnto (Matrix.toEuclideanLin (c • Matrix.of M) v.1) = _; rw [map_smul, LinearMap.smul_apply, map_smul]; rfl }
  let L : (Sp2TensorIdx a b → Sp2TensorIdx a b → ℂ) →L[ℂ] (sp2GroupIrrepSpace a b →L[ℂ] sp2GroupIrrepSpace a b) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => LinearMap.toContinuousLinearMap (toEndV M)
        map_add' := fun _ _ => ContinuousLinearMap.ext fun v => by simp [map_add]
        map_smul' := fun _ _ => ContinuousLinearMap.ext fun v => by simp [map_smul] }
  have hcont_entry (i j : Fin 4) : Continuous (fun U : CompactSp 2 => sp2StdMat U i j) :=
    (continuous_apply (fin2SumToFin4.symm j)).comp ((continuous_apply (fin2SumToFin4.symm i)).comp (continuous_compactSp_val 2))
  have hcont_mat (α β : Sp2TensorIdx a b) : Continuous (fun U : CompactSp 2 => sp2TensorGroupMat a b (sp2StdMat U) α β) :=
    continuous_finsetProd _ fun r _ => by cases r with
      | inl _ => exact hcont_entry _ _
      | inr _ => exact ((hcont_entry _ _).mul (hcont_entry _ _)).sub ((hcont_entry _ _).mul (hcont_entry _ _))
  have heq : (fun U : CompactSp 2 => LinearMap.toContinuousLinearMap (sp2GroupIrrep a b U)) =
      fun U => L (fun α β => sp2TensorGroupMat a b (sp2StdMat U) α β) := funext fun U => ContinuousLinearMap.ext fun v => by
    change sp2GroupIrrep a b U v = V.toSubmodule.orthogonalProjectionOnto (sp2TensorGroupAct a b U v.1)
    exact (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (sp2GroupIrrep a b U v)).symm
  rw [heq]; exact L.continuous.comp (continuous_pi fun α => continuous_pi fun β => hcont_mat α β)

/-- Continuity of the complex character `U ↦ LinearMap.trace ℂ _ (sp2GroupIrrep a b U)`. -/
theorem continuous_sp2GroupIrrep_char (a b : ℕ) :
    Continuous (fun U : CompactSp 2 => LinearMap.trace ℂ (sp2GroupIrrepSpace a b) (sp2GroupIrrep a b U)) := by
  let trL : (sp2GroupIrrepSpace a b →L[ℂ] sp2GroupIrrepSpace a b) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ (sp2GroupIrrepSpace a b)).comp (ContinuousLinearMap.coeLM ℂ))
  exact trL.continuous.comp (continuous_sp2GroupIrrep_clm a b)

private def sp2TorusLie (θ₁ θ₂ : ℝ) : sp4CartanLie :=
  ((θ₁ : ℂ) * Complex.I) • sp4CartanH 0 + ((θ₂ : ℂ) * Complex.I) • sp4CartanH 1
private def evalSp2Torus (θ₁ θ₂ : ℝ) : AddMonoidAlgebra ℤ (Module.Dual ℂ sp4CartanLie) →ₐ[ℤ] ℂ :=
  AddMonoidAlgebra.lift ℤ ℂ (Module.Dual ℂ sp4CartanLie)
    { toFun := fun μ => Complex.exp ((Multiplicative.toAdd μ) (sp2TorusLie θ₁ θ₂))
      map_one' := by simp
      map_mul' := fun μ ν => by simp [Complex.exp_add] }
private lemma evalSp2Torus_single (θ₁ θ₂ : ℝ) (μ : Module.Dual ℂ sp4CartanLie) (c : ℤ) :
    evalSp2Torus θ₁ θ₂ (AddMonoidAlgebra.single μ c) = (c : ℂ) * Complex.exp (μ (sp2TorusLie θ₁ θ₂)) := by simp [evalSp2Torus]
private lemma evalSp2Torus_weylAlt [Fintype (IsKilling.rootSystem sp4CartanLie).weylGroup] (m₁ m₂ : ℤ) (θ₁ θ₂ : ℝ) :
    evalSp2Torus θ₁ θ₂ (WeylDimension.weylAlt (IsKilling.rootSystem sp4CartanLie) (sp4WtFun (m₁ : ℂ) (m₂ : ℂ))) = sp2Alt m₁ m₂ θ₁ θ₂ := by
  have halt : WeylDimension.weylAlt (IsKilling.rootSystem sp4CartanLie) (sp4WtFun (m₁ : ℂ) (m₂ : ℂ)) =
      ∑ w : WeylC2, (weylC2Sign w) • AddMonoidAlgebra.single (sp4WtFun (weylC2Act1 w m₁ m₂ : ℂ) (weylC2Act2 w m₁ m₂ : ℂ)) (1 : ℤ) := by
    obtain ⟨e, heAct, heSign⟩ := sp4WeylGroup_equiv_exists
    unfold WeylDimension.weylAlt; symm
    refine Fintype.sum_equiv e _ _ fun w => ?_
    congr 1
    · exact (heSign w).symm
    · exact congrArg (fun μ => AddMonoidAlgebra.single μ (1 : ℤ)) (heAct w m₁ m₂).symm
  rw [halt, map_sum]; unfold sp2Alt
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_zsmul, evalSp2Torus_single, zsmul_eq_mul, Int.cast_one, one_mul]
  have hexp : sp4WtFun (weylC2Act1 w m₁ m₂ : ℂ) (weylC2Act2 w m₁ m₂ : ℂ) (sp2TorusLie θ₁ θ₂) =
      (weylC2Act1 w m₁ m₂ : ℂ) * (θ₁ : ℂ) * Complex.I + (weylC2Act2 w m₁ m₂ : ℂ) * (θ₂ : ℂ) * Complex.I := by
    simp only [sp2TorusLie, map_add, map_smul, sp4WtFun_H0, sp4WtFun_H1, smul_eq_mul]; ring
  rw [hexp, Complex.exp_add, ← mul_assoc]

private lemma sp2GroupIrrep_torus_on_weightSpace (a b : ℕ) (θ₁ θ₂ : ℝ) (μ : sp4CartanLie → ℂ)
    (v : sp2GroupIrrepSpace a b) (hv : v ∈ genWeightSpace (sp2GroupIrrepSpace a b) μ) :
    sp2GroupIrrep a b (sp2Torus θ₁ θ₂) v = Complex.exp (μ (sp2TorusLie θ₁ θ₂)) • v := by
  let d : Fin 4 → ℂ := ![(θ₁ : ℂ) * Complex.I, (θ₂ : ℂ) * Complex.I, -((θ₁ : ℂ) * Complex.I), -((θ₂ : ℂ) * Complex.I)]
  have hdiagL : sp4StdMat (sp2TorusLie θ₁ θ₂).1 = Matrix.diagonal d := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sp4StdMat, sp2TorusLie, sp4CartanH, sp4H, sp4Mk, fin2SumToFin4, Matrix.single, d]
  have hdiagG : sp2StdMat (sp2Torus θ₁ θ₂) = Matrix.diagonal (fun i => Complex.exp (d i)) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sp2StdMat, sp2Torus, sp2TorusDiag_vals, fin2SumToFin4, d]
  let w (α : Sp2TensorIdx a b) : ℂ := (∑ i : Fin a, d (α (Sum.inl i))) + ∑ j : Fin b, (d (α (Sum.inr j)).1.1 + d (α (Sum.inr j)).1.2)
  have hL_coord (u : sp2GroupIrrepSpace a b) (α : Sp2TensorIdx a b) :
      ((LieModule.toEnd ℂ sp4CartanLie (sp2GroupIrrepSpace a b) (sp2TorusLie θ₁ θ₂) u).1).ofLp α = w α * u.1.ofLp α := by
    change (sp2TensorLieMat a b (sp4StdMat (sp2TorusLie θ₁ θ₂).1) *ᵥ u.1.ofLp) α = _
    rw [hdiagL, sp2TensorLieMat_diagonal, Matrix.mulVec_diagonal]
  have hG_coord (α : Sp2TensorIdx a b) :
      ((sp2GroupIrrep a b (sp2Torus θ₁ θ₂) v).1).ofLp α = Complex.exp (w α) * v.1.ofLp α := by
    change (sp2TensorGroupMat a b (sp2StdMat (sp2Torus θ₁ θ₂)) *ᵥ v.1.ofLp) α = _
    rw [hdiagG, sp2TensorGroupMat_diagonal, Matrix.mulVec_diagonal]; congr 1
    simp only [w, Complex.exp_add, Complex.exp_sum]
  obtain ⟨k, hk⟩ := (mem_genWeightSpace _ _ _).mp hv (sp2TorusLie θ₁ θ₂)
  have hpow (n : ℕ) (α : Sp2TensorIdx a b) :
      ((((LieModule.toEnd ℂ sp4CartanLie (sp2GroupIrrepSpace a b) (sp2TorusLie θ₁ θ₂) -
        μ (sp2TorusLie θ₁ θ₂) • (1 : Module.End ℂ (sp2GroupIrrepSpace a b))) ^ n) v).1).ofLp α =
        (w α - μ (sp2TorusLie θ₁ θ₂)) ^ n * v.1.ofLp α := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
      let u : sp2GroupIrrepSpace a b := ((LieModule.toEnd ℂ sp4CartanLie (sp2GroupIrrepSpace a b) (sp2TorusLie θ₁ θ₂) -
        μ (sp2TorusLie θ₁ θ₂) • (1 : Module.End ℂ (sp2GroupIrrepSpace a b))) ^ n) v
      change ((LieModule.toEnd ℂ sp4CartanLie (sp2GroupIrrepSpace a b) (sp2TorusLie θ₁ θ₂) u).1).ofLp α -
        μ (sp2TorusLie θ₁ θ₂) * u.1.ofLp α = _
      rw [hL_coord u α, ih]; ring
  apply Subtype.ext; apply WithLp.ofLp_injective; ext α
  rw [hG_coord]; change Complex.exp (w α) * v.1.ofLp α = Complex.exp (μ (sp2TorusLie θ₁ θ₂)) * v.1.ofLp α
  have h0 : (w α - μ (sp2TorusLie θ₁ θ₂)) ^ k * v.1.ofLp α = 0 := by rw [← hpow k α, hk]; rfl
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

private lemma evalSp2Torus_formalChar_eq_groupChar (a b : ℕ) (θ₁ θ₂ : ℝ) :
    evalSp2Torus θ₁ θ₂ (formalChar sp4CartanLie (sp2GroupIrrepSpace a b)) =
      LinearMap.trace ℂ (sp2GroupIrrepSpace a b) (sp2GroupIrrep a b (sp2Torus θ₁ θ₂)) := by
  classical
  let M := sp2GroupIrrepSpace a b
  have hds : DirectSum.IsInternal (fun χ : Weight ℂ sp4CartanLie M => (genWeightSpace M χ).toSubmodule) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (LieSubmodule.iSupIndep_toSubmodule.mpr <| iSupIndep_genWeightSpace' ℂ sp4CartanLie M)
      (LieSubmodule.iSup_toSubmodule_eq_top.mpr <| iSup_genWeightSpace_eq_top' ℂ sp4CartanLie M)
  have htr : LinearMap.trace ℂ M (sp2GroupIrrep a b (sp2Torus θ₁ θ₂)) =
      ∑ χ : Weight ℂ sp4CartanLie M, (Module.finrank ℂ (genWeightSpace M χ) : ℂ) * Complex.exp ((χ : sp4CartanLie → ℂ) (sp2TorusLie θ₁ θ₂)) :=
    trace_of_directSum_scalar (fun χ : Weight ℂ sp4CartanLie M => (genWeightSpace M χ).toSubmodule) hds
      (sp2GroupIrrep a b (sp2Torus θ₁ θ₂)) (fun χ => Complex.exp ((χ : sp4CartanLie → ℂ) (sp2TorusLie θ₁ θ₂)))
      (fun χ v hv => sp2GroupIrrep_torus_on_weightSpace a b θ₁ θ₂ (⇑χ) v hv)
  rw [htr, evalSp2Torus, AddMonoidAlgebra.lift_apply, Finsupp.sum]; symm
  refine Finset.sum_bij (fun χ _ => Weight.toLinear ℂ sp4CartanLie M χ) (fun χ _ => ?_)
    (fun χ₁ _ χ₂ _ h => by ext H; exact LinearMap.congr_fun h H) (fun μ hμ => ?_) (fun χ _ => by simp [formalChar_apply]; rfl)
  · rw [formalChar_support_iff]; exact χ.2
  · have hne : genWeightSpace M (⇑μ) ≠ ⊥ := (formalChar_support_iff (H := sp4CartanLie) M μ).mp hμ
    exact ⟨⟨⇑μ, hne⟩, Finset.mem_univ _, LinearMap.ext fun _ => rfl⟩

private lemma sp2GroupIrrep_torus_weyl_alt (a b : ℕ) (θ₁ θ₂ : ℝ) :
    sp2WeylDenom θ₁ θ₂ * LinearMap.trace ℂ (sp2GroupIrrepSpace a b) (sp2GroupIrrep a b (sp2Torus θ₁ θ₂)) =
      sp2WeylAlt a b θ₁ θ₂ := by
  have : Finite (IsKilling.rootSystem sp4CartanLie).weylGroup := finite_weylGroup_charZero (H := sp4CartanLie)
  let _ : Fintype (IsKilling.rootSystem sp4CartanLie).weylGroup := Fintype.ofFinite _
  have : LieModule.IsIrreducible ℂ Sp4C (sp2GroupIrrepSpace a b) := sp2GroupIrrepSpace_isIrreducible a b
  have hW := (complex_weyl_character_and_dimension_formula sp4PosBase (sp2IrrepHWVec_isHighestWeightVector a b)).1
  have hev := congrArg (evalSp2Torus θ₁ θ₂) hW
  rw [map_mul, weylRho_sp4_eq, evalSp2Torus_formalChar_eq_groupChar] at hev
  have hsum : sp4WtFun (a + b : ℂ) (b : ℂ) + sp4WtFun 2 1 = sp4WtFun (sp2Shifted1 a b : ℂ) (sp2Shifted2 b : ℂ) :=
    LinearMap.ext fun H => by simp [sp4WtFun, sp2Shifted1, sp2Shifted2]; ring
  rw [hsum, show sp4WtFun (2 : ℂ) 1 = sp4WtFun ((sp2Shifted1 0 0 : ℤ) : ℂ) ((sp2Shifted2 0 : ℤ) : ℂ) by
    simp [sp2Shifted1, sp2Shifted2], evalSp2Torus_weylAlt, evalSp2Torus_weylAlt] at hev
  exact hev

private lemma dense_sp2WeylDenom_ne_zero : Dense {p : ℝ × ℝ | sp2WeylDenom p.1 p.2 ≠ 0} := by
  rw [Metric.dense_iff]; rintro ⟨θ₁, θ₂⟩ r hr
  have hsin_pair (u v : ℝ) (huv : 0 < v - u) (hpi : v - u < Real.pi) (hu : Real.sin u = 0) (hv : Real.sin v = 0) : False := by
    have h0 : Real.sin (v - u) = 0 := by rw [Real.sin_sub, hu, hv]; ring
    linarith [Real.sin_pos_of_pos_of_lt_pi huv hpi]
  have hcos_triple (u v w : ℝ) (h1 : 0 < v - u) (h2 : 0 < w - v) (hpi : w - u < Real.pi)
      (huv : Real.cos u = Real.cos v) (huw : Real.cos u = Real.cos w) : False := by
    have hsin_mid (x y : ℝ) (hxy : 0 < y - x) (hxy_pi : y - x < Real.pi) (hc : Real.cos x = Real.cos y) :
        Real.sin ((x + y) / 2) = 0 := by
      have h0 : -2 * Real.sin ((x + y) / 2) * Real.sin ((x - y) / 2) = 0 := by rw [← Real.cos_sub_cos, hc, sub_self]
      have hne : Real.sin ((x - y) / 2) ≠ 0 := by
        rw [show (x - y) / 2 = -((y - x) / 2) by ring, Real.sin_neg]
        exact neg_ne_zero.mpr (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)))
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hne)).resolve_left (by norm_num)
    exact hsin_pair ((u + v) / 2) ((u + w) / 2) (by linarith) (by linarith)
      (hsin_mid u v h1 (by linarith) huv) (hsin_mid u w (by linarith) hpi huw)
  let δ : ℝ := min (r / 4) (Real.pi / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  have hδr : δ ≤ r / 4 := min_le_left _ _
  have hδp : δ ≤ Real.pi / 4 := min_le_right _ _
  obtain ⟨φ₁, hφ₁_dist, hφ₁_sin⟩ : ∃ φ₁ : ℝ, |φ₁ - θ₁| < r / 2 ∧ Real.sin φ₁ ≠ 0 := by
    by_cases h0 : Real.sin θ₁ ≠ 0
    · exact ⟨θ₁, by simp [hr], h0⟩
    · push Not at h0; exact ⟨θ₁ + δ, by rw [add_sub_cancel_left, abs_of_pos hδ]; linarith,
        fun h1 => hsin_pair θ₁ (θ₁ + δ) (by linarith) (by linarith [Real.pi_pos]) h0 h1⟩
  let η : ℝ := min (r / 8) (Real.pi / 8)
  have hη : 0 < η := lt_min (by linarith) (by positivity)
  have hηr : η ≤ r / 8 := min_le_left _ _
  have hηp : η ≤ Real.pi / 8 := min_le_right _ _
  obtain ⟨φ₂, hφ₂_dist, hφ₂_sin, hφ₂_cos⟩ : ∃ φ₂ : ℝ, |φ₂ - θ₂| < r / 2 ∧ Real.sin φ₂ ≠ 0 ∧ Real.cos φ₁ ≠ Real.cos φ₂ := by
    by_contra hnone; push Not at hnone
    have hbad (k : ℕ) (hk : k ≤ 3) : Real.sin (θ₂ + k * η) = 0 ∨ Real.cos φ₁ = Real.cos (θ₂ + k * η) := by
      have hd : |θ₂ + k * η - θ₂| < r / 2 := by
        rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
        have hkR : (k : ℝ) ≤ 3 := by exact_mod_cast hk
        nlinarith
      by_cases hs : Real.sin (θ₂ + k * η) = 0
      · exact Or.inl hs
      · exact Or.inr (hnone (θ₂ + k * η) hd hs)
    rcases hbad 0 (by omega) with s0 | c0 <;> rcases hbad 1 (by omega) with s1 | c1 <;>
      rcases hbad 2 (by omega) with s2 | c2 <;> rcases hbad 3 (by omega) with s3 | c3
    all_goals first
      | exact hsin_pair _ _ (by push_cast; linarith) (by push_cast; linarith [Real.pi_pos]) s0 s1
      | exact hsin_pair _ _ (by push_cast; linarith) (by push_cast; linarith [Real.pi_pos]) s0 s2
      | exact hsin_pair _ _ (by push_cast; linarith) (by push_cast; linarith [Real.pi_pos]) s0 s3
      | exact hsin_pair _ _ (by push_cast; linarith) (by push_cast; linarith [Real.pi_pos]) s1 s2
      | exact hsin_pair _ _ (by push_cast; linarith) (by push_cast; linarith [Real.pi_pos]) s1 s3
      | exact hsin_pair _ _ (by push_cast; linarith) (by push_cast; linarith [Real.pi_pos]) s2 s3
      | exact hcos_triple _ _ _ (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith [Real.pi_pos]) (c0.symm.trans c1) (c0.symm.trans c2)
      | exact hcos_triple _ _ _ (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith [Real.pi_pos]) (c0.symm.trans c1) (c0.symm.trans c3)
      | exact hcos_triple _ _ _ (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith [Real.pi_pos]) (c0.symm.trans c2) (c0.symm.trans c3)
      | exact hcos_triple _ _ _ (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith [Real.pi_pos]) (c1.symm.trans c2) (c1.symm.trans c3)
  refine ⟨(φ₁, φ₂), ?_, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt (by linarith) (by linarith)
  · change sp2WeylDenom φ₁ φ₂ ≠ 0; rw [(sp2WeylDenom_eq_trig φ₁ φ₂).1, Complex.ofReal_ne_zero]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hφ₁_sin) hφ₂_sin) (sub_ne_zero.mpr hφ₂_cos)

private lemma continuous_toCompactSp {X : Type*} [TopologicalSpace X] {k : ℕ}
    {f : X → CompactSp k} (hf : Continuous fun x => (f x).1.1) : Continuous f :=
  continuous_induced_rng.mpr (continuous_induced_rng.mpr hf)

/-- **Exact Torus Weyl Character Match for Compact `Sp(2)`:** for every dominant weight `(a, b) ∈ ℕ²`,
the character of `sp2GroupIrrep a b` restricted to `sp2Torus θ₁ θ₂` equals `sp2Char a b θ₁ θ₂`. -/
theorem sp2GroupIrrep_torus_char (a b : ℕ) (θ₁ θ₂ : ℝ) :
    LinearMap.trace ℂ (sp2GroupIrrepSpace a b) (sp2GroupIrrep a b (sp2Torus θ₁ θ₂)) =
      sp2Char a b θ₁ θ₂ := by
  have hT_cont : Continuous (fun p : ℝ × ℝ => sp2Torus p.1 p.2) :=
    continuous_toCompactSp (continuous_pi fun i => continuous_pi fun j => by
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [sp2Torus, sp2TorusDiag_vals] <;> fun_prop)
  have h1 : Continuous (fun p : ℝ × ℝ => LinearMap.trace ℂ (sp2GroupIrrepSpace a b) (sp2GroupIrrep a b (sp2Torus p.1 p.2))) :=
    (continuous_sp2GroupIrrep_char a b).comp hT_cont
  have h2 : Continuous (fun p : ℝ × ℝ => sp2Char a b p.1 p.2) := sp2Char_continuous a b
  exact congrFun (h1.ext_on dense_sp2WeylDenom_ne_zero h2 fun p hp =>
    mul_left_cancel₀ hp ((sp2GroupIrrep_torus_weyl_alt a b p.1 p.2).trans (sp2_weyl_character_formula a b p.1 p.2).symm)) (θ₁, θ₂)

/-- Exact dimension of `sp2GroupIrrepSpace a b` equals the `Sp(2)` Weyl dimension `sp2WeylDim a b`. -/
theorem sp2GroupIrrep_finrank (a b : ℕ) : Module.finrank ℂ (sp2GroupIrrepSpace a b) = sp2WeylDim a b := by
  have h0 := sp2GroupIrrep_torus_char a b 0 0
  rw [sp2Torus_zero, map_one, show (1 : Module.End ℂ (sp2GroupIrrepSpace a b)) = LinearMap.id from rfl, LinearMap.trace_id, sp2Char_zero] at h0
  exact Nat.cast_injective h0

/-! ### 2. Topological/Borel Group Instances on `CompactSp k`, Ten 1-Parameter Paths, and Group Schur -/

instance instContinuousMulCompactSp (k : ℕ) : ContinuousMul (CompactSp k) :=
  ⟨continuous_toCompactSp (((continuous_compactSp_val k).comp continuous_fst).matrix_mul ((continuous_compactSp_val k).comp continuous_snd))⟩
instance instContinuousInvCompactSp (k : ℕ) : ContinuousInv (CompactSp k) :=
  ⟨continuous_toCompactSp (continuous_pi fun i => continuous_pi fun j =>
    continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp (continuous_compactSp_val k))))⟩
instance instIsTopologicalGroupCompactSp (k : ℕ) : IsTopologicalGroup (CompactSp k) := ⟨⟩
instance instMeasurableSpaceCompactSp (k : ℕ) : MeasurableSpace (CompactSp k) := borel (CompactSp k)
instance instBorelSpaceCompactSp (k : ℕ) : BorelSpace (CompactSp k) := ⟨rfl⟩

private lemma sp2_conj_cos (t : ℝ) : (starRingEnd ℂ) (Complex.cos t) = Complex.cos t := by rw [← Complex.ofReal_cos, Complex.conj_ofReal]
private lemma sp2_conj_sin (t : ℝ) : (starRingEnd ℂ) (Complex.sin t) = Complex.sin t := by rw [← Complex.ofReal_sin, Complex.conj_ofReal]
private lemma sp2_imag_norm (t : ℝ) : (Real.cos t : ℂ) * star (Real.cos t : ℂ) + (Complex.I * Real.sin t) * star (Complex.I * Real.sin t) = 1 := by
  have h := sp2_real_norm t; simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I] at h ⊢
  linear_combination h - (Real.sin t : ℂ) ^ 2 * Complex.I_sq
private def sp2IRotLong0 (t : ℝ) : CompactSp 2 := sp2Long0 (Real.cos t) (Complex.I * Real.sin t) (sp2_imag_norm t)
private def sp2IRotLong1 (t : ℝ) : CompactSp 2 := sp2Long1 (Real.cos t) (Complex.I * Real.sin t) (sp2_imag_norm t)
private def sp2IMix (t : ℝ) : CompactSp 2 :=
  let A : Mat2C := Matrix.of ![![(Real.cos t : ℂ), Complex.I * Real.sin t], ![Complex.I * Real.sin t, (Real.cos t : ℂ)]]
  let A' : Mat2C := Matrix.of ![![(Real.cos t : ℂ), -(Complex.I * Real.sin t)], ![-(Complex.I * Real.sin t), (Real.cos t : ℂ)]]
  sp2MkGroup (Matrix.fromBlocks A 0 0 A')
    (by have hcs := Complex.cos_sq_add_sin_sq (t : ℂ); ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
          simp [A, A', Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, sp2_conj_cos, sp2_conj_sin] <;> try (first | linear_combination hcs - Complex.sin (t : ℂ) ^ 2 * Complex.I_sq | ring))
    (by have hcs := Complex.cos_sq_add_sin_sq (t : ℂ); ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
          simp [A, A', Matrix.mul_apply, Matrix.J, Fintype.sum_sum_type, Fin.sum_univ_two] <;> try (first | linear_combination hcs - Complex.sin (t : ℂ) ^ 2 * Complex.I_sq | linear_combination -(hcs - Complex.sin (t : ℂ) ^ 2 * Complex.I_sq) | ring))
private def sp2RotShort (t : ℝ) : CompactSp 2 :=
  let C : Mat2C := Matrix.of ![![(Real.cos t : ℂ), 0], ![0, (Real.cos t : ℂ)]]
  let S : Mat2C := Matrix.of ![![0, (Real.sin t : ℂ)], ![(Real.sin t : ℂ), 0]]
  sp2MkGroup (Matrix.fromBlocks C S (-S) C)
    (by have hcs := Complex.cos_sq_add_sin_sq (t : ℂ); ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
          simp [C, S, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, sp2_conj_cos, sp2_conj_sin] <;> try (first | linear_combination hcs | ring))
    (by have hcs := Complex.cos_sq_add_sin_sq (t : ℂ); ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
          simp [C, S, Matrix.mul_apply, Matrix.J, Fintype.sum_sum_type, Fin.sum_univ_two] <;> try (first | linear_combination hcs | linear_combination -hcs | ring))
private def sp2IRotShort (t : ℝ) : CompactSp 2 :=
  let C : Mat2C := Matrix.of ![![(Real.cos t : ℂ), 0], ![0, (Real.cos t : ℂ)]]
  let S : Mat2C := Matrix.of ![![0, Complex.I * Real.sin t], ![Complex.I * Real.sin t, 0]]
  sp2MkGroup (Matrix.fromBlocks C S S C)
    (by have hcs := Complex.cos_sq_add_sin_sq (t : ℂ); ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
          simp [C, S, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, sp2_conj_cos, sp2_conj_sin] <;> try (first | linear_combination hcs - Complex.sin (t : ℂ) ^ 2 * Complex.I_sq | ring))
    (by have hcs := Complex.cos_sq_add_sin_sq (t : ℂ); ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
          simp [C, S, Matrix.mul_apply, Matrix.J, Fintype.sum_sum_type, Fin.sum_univ_two] <;> try (first | linear_combination hcs - Complex.sin (t : ℂ) ^ 2 * Complex.I_sq | linear_combination -(hcs - Complex.sin (t : ℂ) ^ 2 * Complex.I_sq) | ring))

private lemma commute_sp4_of_path {a b : ℕ} (T : Module.End ℂ (sp2GroupIrrepSpace a b))
    (γ : ℝ → CompactSp 2) (X : Sp4C) (h0 : γ 0 = 1)
    (hderiv : ∀ i j, HasDerivAt (fun t : ℝ => (γ t).1.1 i j) (X.val i j) 0)
    (hcomm : ∀ t : ℝ, T.comp (sp2GroupIrrep a b (γ t)) = (sp2GroupIrrep a b (γ t)).comp T) :
    ∀ v : sp2GroupIrrepSpace a b, T ⁅X, v⁆ = ⁅X, T v⁆ := fun v => by
  let V := sp2IrrepSubmodule a b
  let toCLM : (Sp2TensorIdx a b → Sp2TensorIdx a b → ℂ) →ₗ[ℂ] (Sp2TensorSpace a b →L[ℂ] Sp2TensorSpace a b) :=
    { toFun := fun M => LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Matrix.of M))
      map_add' := fun M₁ M₂ => ContinuousLinearMap.ext fun w => by change Matrix.toEuclideanLin (Matrix.of M₁ + Matrix.of M₂) w = _; rw [map_add]; rfl
      map_smul' := fun c M => ContinuousLinearMap.ext fun w => by change Matrix.toEuclideanLin (c • Matrix.of M) w = _; rw [map_smul]; rfl }
  have hP (w : Sp2TensorSpace a b) :
      HasDerivAt (fun t : ℝ => sp2TensorGroupAct a b (γ t) w) (⁅X, w⁆) 0 := by
    have hM := hasDerivAt_pi.mpr fun α => hasDerivAt_pi.mpr fun β =>
      hasDerivAt_sp2TensorGroupMat a b (by rw [h0]; exact map_one (Matrix.reindexAlgEquiv ℂ ℂ fin2SumToFin4))
        (fun i j => hderiv (fin2SumToFin4.symm i) (fin2SumToFin4.symm j)) α β
    exact (((ContinuousLinearMap.apply ℂ (Sp2TensorSpace a b) w).comp (LinearMap.toContinuousLinearMap toCLM)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hM
  let T_ext : Sp2TensorSpace a b →L[ℂ] Sp2TensorSpace a b :=
    (V.toSubmodule.subtypeL.comp (LinearMap.toContinuousLinearMap T)).comp V.toSubmodule.orthogonalProjectionOnto
  have hT_ext (u : sp2GroupIrrepSpace a b) : T_ext u.1 = (T u).1 := by
    change (T (V.toSubmodule.orthogonalProjectionOnto u.1)).1 = (T u).1
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u]
  have hL : HasDerivAt (fun t : ℝ => T_ext (sp2TensorGroupAct a b (γ t) v.1)) (T_ext ⁅X, v.1⁆) 0 :=
    (T_ext.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hP v.1)
  have hR : HasDerivAt (fun t : ℝ => sp2TensorGroupAct a b (γ t) (T v).1) (⁅X, (T v).1⁆) 0 := hP (T v).1
  have hfun : (fun t : ℝ => T_ext (sp2TensorGroupAct a b (γ t) v.1)) = fun t => sp2TensorGroupAct a b (γ t) (T v).1 := funext fun t => by
    have h1 := congrArg Subtype.val (LinearMap.congr_fun (hcomm t) v)
    change (T (sp2GroupIrrep a b (γ t) v)).1 = sp2TensorGroupAct a b (γ t) (T v).1 at h1
    rw [← h1, ← hT_ext]; rfl
  rw [hfun] at hL
  exact Subtype.ext ((hT_ext ⁅X, v⁆).symm.trans (hL.unique hR))

private lemma hd_cos0 : HasDerivAt (fun t : ℝ => Complex.cos (t : ℂ)) 0 0 := by simpa [Complex.ofReal_cos] using (Real.hasDerivAt_cos 0).ofReal_comp
private lemma hd_sin0 : HasDerivAt (fun t : ℝ => Complex.sin (t : ℂ)) 1 0 := by simpa [Complex.ofReal_sin] using (Real.hasDerivAt_sin 0).ofReal_comp
private lemma hd_sc0 : HasDerivAt (fun t : ℝ => (starRingEnd ℂ) (Complex.cos (t : ℂ))) 0 0 := by simpa [Function.comp_def] using Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hd_cos0
private lemma hd_nss0 : HasDerivAt (fun t : ℝ => -(starRingEnd ℂ) (Complex.sin (t : ℂ))) (-1) 0 := by simpa [Function.comp_def] using (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hd_sin0).fun_neg
private lemma hd_ns0 : HasDerivAt (fun t : ℝ => -Complex.sin (t : ℂ)) (-1) 0 := by simpa using hd_sin0.fun_neg
private lemma hd_Isin0 : HasDerivAt (fun t : ℝ => Complex.I * Complex.sin (t : ℂ)) Complex.I 0 := by simpa using hd_sin0.const_mul Complex.I
private lemma hd_nIsin0 : HasDerivAt (fun t : ℝ => -(Complex.I * Complex.sin (t : ℂ))) (-Complex.I) 0 := by simpa using hd_Isin0.fun_neg
private lemma hd_Iscsin0 : HasDerivAt (fun t : ℝ => Complex.I * (starRingEnd ℂ) (Complex.sin (t : ℂ))) Complex.I 0 := by
  simpa [Function.comp_def, Complex.conj_I] using (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hd_Isin0).fun_neg
private lemma hd_eI0 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) Complex.I 0 := by simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp
private lemma hd_enI0 : HasDerivAt (fun t : ℝ => Complex.exp (-((t : ℂ) * Complex.I))) (-Complex.I) 0 := by simpa using (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).fun_neg).cexp

private lemma commute_sp4_cartan_long {a b : ℕ} (T : Module.End ℂ (sp2GroupIrrepSpace a b))
    (hcomm : ∀ U : CompactSp 2, T.comp (sp2GroupIrrep a b U) = (sp2GroupIrrep a b U).comp T) :
    (∀ v, T ⁅Complex.I • sp4H 0, v⁆ = ⁅Complex.I • sp4H 0, T v⁆) ∧
    (∀ v, T ⁅Complex.I • sp4H 1, v⁆ = ⁅Complex.I • sp4H 1, T v⁆) ∧
    (∀ v, T ⁅sp4B00 - sp4C00, v⁆ = ⁅sp4B00 - sp4C00, T v⁆) ∧
    (∀ v, T ⁅Complex.I • (sp4B00 + sp4C00), v⁆ = ⁅Complex.I • (sp4B00 + sp4C00), T v⁆) ∧
    (∀ v, T ⁅sp4B11 - sp4C11, v⁆ = ⁅sp4B11 - sp4C11, T v⁆) ∧
    (∀ v, T ⁅Complex.I • (sp4B11 + sp4C11), v⁆ = ⁅Complex.I • (sp4B11 + sp4C11), T v⁆) := by
  refine ⟨commute_sp4_of_path T (fun t => sp2Torus t 0) _ sp2Torus_zero (fun i j => by
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [sp2Torus, sp2TorusDiag_vals, sp4H, sp4Mk, Matrix.single] <;> first | exact hd_eI0 | exact hd_enI0 | exact hasDerivAt_const (0 : ℝ) _) (fun _ => hcomm _),
    commute_sp4_of_path T (fun t => sp2Torus 0 t) _ sp2Torus_zero (fun i j => by
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [sp2Torus, sp2TorusDiag_vals, sp4H, sp4Mk, Matrix.single] <;> first | exact hd_eI0 | exact hd_enI0 | exact hasDerivAt_const (0 : ℝ) _) (fun _ => hcomm _),
    commute_sp4_of_path T sp2RotLong0 _ sp2_oneParam_laws.1.1 (fun i j => by
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [sp2RotLong0, sp2Long0, sp2MkGroup, sp4B00, sp4C00, sp4Mk, Matrix.single] <;> first | exact hd_cos0 | exact hd_sin0 | exact hd_sc0 | exact hd_nss0 | exact hasDerivAt_const (0 : ℝ) _) (fun _ => hcomm _),
    commute_sp4_of_path T sp2IRotLong0 _
      (Subtype.ext <| Subtype.ext <| by change _ = (1 : Mat2S); ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [sp2IRotLong0, sp2Long0, sp2MkGroup])
      (fun i j => by rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [sp2IRotLong0, sp2Long0, sp2MkGroup, sp4B00, sp4C00, sp4Mk, Matrix.single] <;> first | exact hd_cos0 | exact hd_Isin0 | exact hd_sc0 | exact hd_Iscsin0 | exact hasDerivAt_const (0 : ℝ) _) (fun _ => hcomm _),
    commute_sp4_of_path T sp2RotLong1 _ sp2_oneParam_laws.2.1.1 (fun i j => by
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [sp2RotLong1, sp2Long1, sp2MkGroup, sp4B11, sp4C11, sp4Mk, Matrix.single] <;> first | exact hd_cos0 | exact hd_sin0 | exact hd_sc0 | exact hd_nss0 | exact hasDerivAt_const (0 : ℝ) _) (fun _ => hcomm _),
    commute_sp4_of_path T sp2IRotLong1 _
      (Subtype.ext <| Subtype.ext <| by change _ = (1 : Mat2S); ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [sp2IRotLong1, sp2Long1, sp2MkGroup])
      (fun i j => by rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [sp2IRotLong1, sp2Long1, sp2MkGroup, sp4B11, sp4C11, sp4Mk, Matrix.single] <;> first | exact hd_cos0 | exact hd_Isin0 | exact hd_sc0 | exact hd_Iscsin0 | exact hasDerivAt_const (0 : ℝ) _) (fun _ => hcomm _)⟩

private lemma commute_sp4_mix_short {a b : ℕ} (T : Module.End ℂ (sp2GroupIrrepSpace a b))
    (hcomm : ∀ U : CompactSp 2, T.comp (sp2GroupIrrep a b U) = (sp2GroupIrrep a b U).comp T) :
    (∀ v, T ⁅sp4E01 - sp4E10, v⁆ = ⁅sp4E01 - sp4E10, T v⁆) ∧
    (∀ v, T ⁅Complex.I • (sp4E01 + sp4E10), v⁆ = ⁅Complex.I • (sp4E01 + sp4E10), T v⁆) ∧
    (∀ v, T ⁅sp4B01 - sp4C01, v⁆ = ⁅sp4B01 - sp4C01, T v⁆) ∧
    (∀ v, T ⁅Complex.I • (sp4B01 + sp4C01), v⁆ = ⁅Complex.I • (sp4B01 + sp4C01), T v⁆) := by
  have hB01 : sp4B01.val = Matrix.fromBlocks (0 : Mat2C) (Matrix.of ![![0, 1], ![1, 0]]) 0 (-(0 : Mat2C)ᵀ) := rfl
  have hC01 : sp4C01.val = Matrix.fromBlocks (0 : Mat2C) 0 (Matrix.of ![![0, 1], ![1, 0]]) (-(0 : Mat2C)ᵀ) := rfl
  refine ⟨commute_sp4_of_path T sp2Mix _ sp2_oneParam_laws.2.2.1 (fun i j => by
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [sp2Mix, sp2MkGroup, sp4E01, sp4E10, sp4Mk, Matrix.single] <;> first | exact hd_cos0 | exact hd_sin0 | exact hd_ns0 | exact hasDerivAt_const (0 : ℝ) _) (fun _ => hcomm _),
    commute_sp4_of_path T sp2IMix _
      (Subtype.ext <| Subtype.ext <| by change _ = (1 : Mat2S); ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [sp2IMix, sp2MkGroup])
      (fun i j => by rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [sp2IMix, sp2MkGroup, sp4E01, sp4E10, sp4Mk, Matrix.single] <;> first | exact hd_cos0 | exact hd_Isin0 | exact hd_nIsin0 | exact hasDerivAt_const (0 : ℝ) _) (fun _ => hcomm _),
    commute_sp4_of_path T sp2RotShort _
      (Subtype.ext <| Subtype.ext <| by change _ = (1 : Mat2S); ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [sp2RotShort, sp2MkGroup])
      (fun i j => by rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [sp2RotShort, sp2MkGroup, hB01, hC01] <;> first | exact hd_cos0 | exact hd_sin0 | exact hd_ns0 | exact hasDerivAt_const (0 : ℝ) _) (fun _ => hcomm _),
    commute_sp4_of_path T sp2IRotShort _
      (Subtype.ext <| Subtype.ext <| by change _ = (1 : Mat2S); ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [sp2IRotShort, sp2MkGroup])
      (fun i j => by rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [sp2IRotShort, sp2MkGroup, hB01, hC01] <;> first | exact hd_cos0 | exact hd_Isin0 | exact hasDerivAt_const (0 : ℝ) _) (fun _ => hcomm _)⟩

/-- Any `CompactSp 2`-equivariant endomorphism of `sp2GroupIrrepSpace a b` is `sp(4, ℂ)`-equivariant. -/
theorem commute_sp4C_of_commute_sp2 (a b : ℕ) (T : Module.End ℂ (sp2GroupIrrepSpace a b))
    (hcomm : ∀ U : CompactSp 2, T.comp (sp2GroupIrrep a b U) = (sp2GroupIrrep a b U).comp T)
    (X : Sp4C) (v : sp2GroupIrrepSpace a b) : T ⁅X, v⁆ = ⁅X, T v⁆ := by
  obtain ⟨hH0, hH1, hL0, hIL0, hL1, hIL1⟩ := commute_sp4_cartan_long T hcomm
  obtain ⟨hMix, hIMix, hSh, hISh⟩ := commute_sp4_mix_short T hcomm
  have hadd {Y Z : Sp4C} (hY : ∀ w, T ⁅Y, w⁆ = ⁅Y, T w⁆) (hZ : ∀ w, T ⁅Z, w⁆ = ⁅Z, T w⁆) (w : sp2GroupIrrepSpace a b) :
      T ⁅Y + Z, w⁆ = ⁅Y + Z, T w⁆ := by rw [add_lie, add_lie, map_add, hY, hZ]
  have hsm {Y : Sp4C} (c : ℂ) (hY : ∀ w, T ⁅Y, w⁆ = ⁅Y, T w⁆) (w : sp2GroupIrrepSpace a b) :
      T ⁅c • Y, w⁆ = ⁅c • Y, T w⁆ := by rw [smul_lie, smul_lie, map_smul, hY]
  have hpair {A B : Sp4C} (hsub : ∀ w, T ⁅A - B, w⁆ = ⁅A - B, T w⁆) (hpl : ∀ w, T ⁅Complex.I • (A + B), w⁆ = ⁅Complex.I • (A + B), T w⁆) :
      (∀ w, T ⁅A, w⁆ = ⁅A, T w⁆) ∧ (∀ w, T ⁅B, w⁆ = ⁅B, T w⁆) := by
    have hA : A = ((1 : ℂ) / 2) • (A - B) + ((-Complex.I) / 2) • (Complex.I • (A + B)) := by
      rw [smul_smul, show ((-Complex.I) / 2) * Complex.I = (1 : ℂ) / 2 by linear_combination -(1 / 2 : ℂ) * Complex.I_sq]; module
    have hB : B = (-(1 : ℂ) / 2) • (A - B) + ((-Complex.I) / 2) • (Complex.I • (A + B)) := by
      rw [smul_smul, show ((-Complex.I) / 2) * Complex.I = (1 : ℂ) / 2 by linear_combination -(1 / 2 : ℂ) * Complex.I_sq]; module
    exact ⟨fun w => by rw [hA]; exact hadd (hsm _ hsub) (hsm _ hpl) w, fun w => by rw [hB]; exact hadd (hsm _ hsub) (hsm _ hpl) w⟩
  have hsc {A : Sp4C} (hI : ∀ w, T ⁅Complex.I • A, w⁆ = ⁅Complex.I • A, T w⁆) (w : sp2GroupIrrepSpace a b) : T ⁅A, w⁆ = ⁅A, T w⁆ := by
    rw [show A = (-Complex.I) • (Complex.I • A) by rw [smul_smul, show (-Complex.I) * Complex.I = 1 by linear_combination -Complex.I_sq, one_smul]]
    exact hsm _ hI w
  have ⟨hE01, hE10⟩ := hpair hMix hIMix; have ⟨hB00, hC00⟩ := hpair hL0 hIL0
  have ⟨hB11, hC11⟩ := hpair hL1 hIL1; have ⟨hB01, hC01⟩ := hpair hSh hISh
  rw [sp4_decomp X]
  exact hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hsm _ (hsc hH0)) (hsm _ (hsc hH1)))
    (hsm _ hE01)) (hsm _ hE10)) (hsm _ hB00)) (hsm _ hC00)) (hsm _ hB11)) (hsm _ hC11)) (hsm _ hB01)) (hsm _ hC01) v

/-- **Group Schur's Lemma for Compact `Sp(2)`:** every `CompactSp 2`-equivariant endomorphism of
`sp2GroupIrrepSpace a b` is a complex scalar multiple of the identity. -/
theorem sp2GroupIrrep_schur (a b : ℕ) (P : Module.End ℂ (sp2GroupIrrepSpace a b))
    (hcomm : ∀ U : CompactSp 2, P.comp (sp2GroupIrrep a b U) = (sp2GroupIrrep a b U).comp P) :
    ∃ c : ℂ, P = c • LinearMap.id := by
  have : LieModule.IsIrreducible ℂ Sp4C (sp2GroupIrrepSpace a b) := sp2GroupIrrepSpace_isIrreducible a b
  have hsp4 := commute_sp4C_of_commute_sp2 a b P hcomm
  have hv := sp2IrrepHWVec_isHighestWeightVector a b
  have hPwt : P (sp2IrrepHWVec a b) ∈ genWeightSpace (sp2GroupIrrepSpace a b) (⇑(sp4WtFun (a + b : ℂ) (b : ℂ))) :=
    (mem_genWeightSpace _ _ _).mpr fun H => ⟨1, by
      rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]
      change ⁅(H : Sp4C), P (sp2IrrepHWVec a b)⁆ - sp4WtFun (a + b : ℂ) (b : ℂ) H • P (sp2IrrepHWVec a b) = 0
      rw [← hsp4 (H : Sp4C)]; change P ⁅H, sp2IrrepHWVec a b⁆ - _ = 0; rw [hv.lie_cartan H, map_smul, sub_self]⟩
  have htop : LieSubmodule.lieSpan ℂ Sp4C {sp2IrrepHWVec a b} = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left fun hbot =>
      hv.ne_zero (by have hm : sp2IrrepHWVec a b ∈ LieSubmodule.lieSpan ℂ Sp4C {sp2IrrepHWVec a b} := LieSubmodule.subset_lieSpan rfl; rwa [hbot, LieSubmodule.mem_bot] at hm)
  have hspan := cyclic_inf_genWeightSpace_eq_span_singleton sp4PosBase hv
  have hmem : P (sp2IrrepHWVec a b) ∈ Submodule.span ℂ ({sp2IrrepHWVec a b} : Set (sp2GroupIrrepSpace a b)) := by
    rw [← hspan]; exact ⟨by rw [htop]; trivial, hPwt⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem; refine ⟨c, ?_⟩
  let Q : Module.End ℂ (sp2GroupIrrepSpace a b) := P - c • LinearMap.id
  let K : LieSubmodule ℂ Sp4C (sp2GroupIrrepSpace a b) :=
    { toSubmodule := LinearMap.ker Q
      lie_mem := fun {X w} hw => by
        change Q w = 0 at hw; change Q ⁅X, w⁆ = 0
        have hQ : Q ⁅X, w⁆ = ⁅X, Q w⁆ := by simp only [Q, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hsp4, lie_sub, lie_smul]
        rw [hQ, hw, lie_zero] }
  have hhwK : sp2IrrepHWVec a b ∈ K := by change Q (sp2IrrepHWVec a b) = 0; simp [Q, hc]
  have hKtop : K = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top K).resolve_left fun hbot =>
    hv.ne_zero (by rwa [hbot, LieSubmodule.mem_bot] at hhwK)
  exact LinearMap.ext fun w => sub_eq_zero.mp (by rw [hKtop]; trivial : w ∈ K)

/-! ### 3. Exact Haar-Measure Schur Vanishing on `CompactSp 2` -/

private lemma sp2GroupIrrep_hwVec_neg_one {a b : ℕ} (hne : ¬(a = 0 ∧ b = 0)) :
    sp2GroupIrrep a b (sp2Torus (Real.pi / ((a + b : ℕ) : ℝ)) 0) (sp2IrrepHWVec a b) = (-1 : ℂ) • sp2IrrepHWVec a b := by
  have hab : (a : ℂ) + (b : ℂ) ≠ 0 := by exact_mod_cast (show a + b ≠ 0 by omega)
  have h := sp2GroupIrrep_torus_on_weightSpace a b (Real.pi / ((a + b : ℕ) : ℝ)) 0
    (⇑(sp4WtFun (a + b : ℂ) (b : ℂ))) (sp2IrrepHWVec a b) ((sp2IrrepHWVec_isHighestWeightVector a b).mem_genWeightSpace sp4PosBase)
  rw [h]; congr 1
  rw [show sp4WtFun (a + b : ℂ) (b : ℂ) (sp2TorusLie (Real.pi / ((a + b : ℕ) : ℝ)) 0) = (Real.pi : ℂ) * Complex.I by
    simp only [sp2TorusLie, map_add, map_smul, sp4WtFun_H0, sp4WtFun_H1, smul_eq_mul]; push_cast; field_simp [hab]; ring,
    Complex.exp_pi_mul_I]

private lemma sp2GroupIrrep_trivial (U : CompactSp 2) : sp2GroupIrrep 0 0 U = LinearMap.id := by
  apply LinearMap.ext; intro v; apply Subtype.ext; apply WithLp.ofLp_injective; ext α
  change (sp2TensorGroupMat 0 0 (sp2StdMat U) *ᵥ v.1.ofLp) α = v.1.ofLp α
  have huniq : Unique (Sp2TensorIdx 0 0) := ⟨⟨fun r => r.elim Fin.elim0 Fin.elim0⟩, fun f => funext fun r => r.elim Fin.elim0 Fin.elim0⟩
  simp [Matrix.mulVec, dotProduct, sp2TensorGroupMat]; rw [huniq.uniq α]

/-- **Exact Haar-Measure Schur Vanishing for Compact `Sp(2)`:** for ANY bi-invariant Borel
probability measure `μ` on `CompactSp 2` and every dominant weight `(a, b) ∈ ℕ²`,
`∫ U, Tr(sp2GroupIrrep a b U) ∂μ = 1` if `(a, b) = (0, 0)` and `0` otherwise. -/
theorem sp2_haar_integral_irrep_char (a b : ℕ) (μ : Measure (CompactSp 2))
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ] [IsProbabilityMeasure μ] :
    ∫ U : CompactSp 2, LinearMap.trace ℂ (sp2GroupIrrepSpace a b) (sp2GroupIrrep a b U) ∂μ =
      if a = 0 ∧ b = 0 then (1 : ℂ) else 0 := by
  by_cases h00 : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h00; rw [if_pos ⟨rfl, rfl⟩]
    have hconst : (fun U : CompactSp 2 => LinearMap.trace ℂ (sp2GroupIrrepSpace 0 0) (sp2GroupIrrep 0 0 U)) = fun _ => 1 :=
      funext fun U => by rw [sp2GroupIrrep_trivial U, LinearMap.trace_id, sp2GroupIrrep_finrank 0 0]; norm_num [sp2WeylDim]
    rw [hconst, integral_const, probReal_univ, one_smul]
  · rw [if_neg h00]
    let ρ : CompactSp 2 → (sp2GroupIrrepSpace a b →L[ℂ] sp2GroupIrrepSpace a b) :=
      fun U => LinearMap.toContinuousLinearMap (sp2GroupIrrep a b U)
    have hρ_int : Integrable ρ μ :=
      (continuous_sp2GroupIrrep_clm a b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    let Pclm : sp2GroupIrrepSpace a b →L[ℂ] sp2GroupIrrepSpace a b := ∫ U : CompactSp 2, ρ U ∂μ
    have hleft : ∀ h : CompactSp 2, (sp2GroupIrrep a b h).comp Pclm.toLinearMap = Pclm.toLinearMap := fun h => by
      let L := ContinuousLinearMap.compL ℂ (sp2GroupIrrepSpace a b) (sp2GroupIrrepSpace a b) (sp2GroupIrrepSpace a b) (ρ h)
      have hL_eq : (fun U : CompactSp 2 => L (ρ U)) = fun U => ρ (h * U) := funext fun U => by ext v; simp [L, ρ, map_mul]
      exact congrArg ContinuousLinearMap.toLinearMap
        (by rw [← L.integral_comp_comm hρ_int, hL_eq, integral_mul_left_eq_self ρ h] : L Pclm = Pclm)
    have hright : ∀ h : CompactSp 2, Pclm.toLinearMap.comp (sp2GroupIrrep a b h) = Pclm.toLinearMap := fun h => by
      let R := (ContinuousLinearMap.compL ℂ (sp2GroupIrrepSpace a b) (sp2GroupIrrepSpace a b) (sp2GroupIrrepSpace a b)).flip (ρ h)
      have hR_eq : (fun U : CompactSp 2 => R (ρ U)) = fun U => ρ (U * h) := funext fun U => by ext v; simp [R, ρ, map_mul]
      exact congrArg ContinuousLinearMap.toLinearMap
        (by rw [← R.integral_comp_comm hρ_int, hR_eq, integral_mul_right_eq_self ρ h] : R Pclm = Pclm)
    obtain ⟨c, hc⟩ := sp2GroupIrrep_schur a b Pclm.toLinearMap fun h => by rw [hright h, hleft h]
    have hc0 : c = 0 := by
      let h₀ : CompactSp 2 := sp2Torus (Real.pi / ((a + b : ℕ) : ℝ)) 0
      have heq := LinearMap.congr_fun (hleft h₀) (sp2IrrepHWVec a b); rw [hc] at heq
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul, h₀,
        sp2GroupIrrep_hwVec_neg_one h00, smul_smul] at heq
      have h2 : (2 * c) • sp2IrrepHWVec a b = 0 := by
        have hsub := sub_eq_zero.mpr heq
        rw [← sub_smul, show c * -1 - c = -(2 * c) by ring, neg_smul, neg_eq_zero] at hsub; exact hsub
      exact (mul_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right (sp2IrrepHWVec_isHighestWeightVector a b).ne_zero)).resolve_left (by norm_num)
    let trL : (sp2GroupIrrepSpace a b →L[ℂ] sp2GroupIrrepSpace a b) →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ (sp2GroupIrrepSpace a b)).comp (ContinuousLinearMap.coeLM ℂ))
    have htr_int : ∫ U : CompactSp 2, LinearMap.trace ℂ (sp2GroupIrrepSpace a b) (sp2GroupIrrep a b U) ∂μ = trL Pclm := by
      simpa [trL, ρ] using trL.integral_comp_comm hρ_int
    rw [htr_int]; change LinearMap.trace ℂ (sp2GroupIrrepSpace a b) Pclm.toLinearMap = 0; rw [hc, hc0, zero_smul, map_zero]

/-! ### 4. Concrete Sanity Checks (`1, 4, 5, 10, 14`) and Master Theorem -/

/-- Sanity checks on trivial `1 = V(0,0)`, fundamental `4 = V(1,0)`, vector `5 = V(0,1)`,
adjoint `10 = V(2,0)`, and traceless symmetric `14 = V(0,2)` representations of `CompactSp 2`. -/
theorem sp2_haar_schur_sanity (μ : Measure (CompactSp 2))
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ] [IsProbabilityMeasure μ] :
    (Module.finrank ℂ (sp2GroupIrrepSpace 0 0) = 1 ∧
      ∫ U : CompactSp 2, LinearMap.trace ℂ _ (sp2GroupIrrep 0 0 U) ∂μ = 1) ∧
    (Module.finrank ℂ (sp2GroupIrrepSpace 1 0) = 4 ∧
      ∫ U : CompactSp 2, LinearMap.trace ℂ _ (sp2GroupIrrep 1 0 U) ∂μ = 0) ∧
    (Module.finrank ℂ (sp2GroupIrrepSpace 0 1) = 5 ∧
      ∫ U : CompactSp 2, LinearMap.trace ℂ _ (sp2GroupIrrep 0 1 U) ∂μ = 0) ∧
    (Module.finrank ℂ (sp2GroupIrrepSpace 2 0) = 10 ∧
      ∫ U : CompactSp 2, LinearMap.trace ℂ _ (sp2GroupIrrep 2 0 U) ∂μ = 0) ∧
    (Module.finrank ℂ (sp2GroupIrrepSpace 0 2) = 14 ∧
      ∫ U : CompactSp 2, LinearMap.trace ℂ _ (sp2GroupIrrep 0 2 U) ∂μ = 0) := by
  refine ⟨⟨by rw [sp2GroupIrrep_finrank]; norm_num [sp2WeylDim], by rw [sp2_haar_integral_irrep_char]; simp⟩,
    ⟨by rw [sp2GroupIrrep_finrank]; norm_num [sp2WeylDim], by rw [sp2_haar_integral_irrep_char]; simp⟩,
    ⟨by rw [sp2GroupIrrep_finrank]; norm_num [sp2WeylDim], by rw [sp2_haar_integral_irrep_char]; simp⟩,
    ⟨by rw [sp2GroupIrrep_finrank]; norm_num [sp2WeylDim], by rw [sp2_haar_integral_irrep_char]; simp⟩,
    ⟨by rw [sp2GroupIrrep_finrank]; norm_num [sp2WeylDim], by rw [sp2_haar_integral_irrep_char]; simp⟩⟩

/-- **Master Theorem for Compact `Sp(2) = Spin(5)` Continuous Irreducible Representations, Torus
Weyl Character Match, and Haar-Measure Schur Vanishing.** -/
theorem compact_sp2_haar_schur_master :
    (∀ a b : ℕ, Continuous (fun U : CompactSp 2 => LinearMap.toContinuousLinearMap (sp2GroupIrrep a b U))) ∧
    (∀ a b : ℕ, Continuous (fun U : CompactSp 2 => LinearMap.trace ℂ (sp2GroupIrrepSpace a b) (sp2GroupIrrep a b U))) ∧
    (∀ a b : ℕ, Module.finrank ℂ (sp2GroupIrrepSpace a b) = sp2WeylDim a b) ∧
    (∀ (a b : ℕ) (θ₁ θ₂ : ℝ),
      LinearMap.trace ℂ (sp2GroupIrrepSpace a b) (sp2GroupIrrep a b (sp2Torus θ₁ θ₂)) = sp2Char a b θ₁ θ₂) ∧
    (∀ (a b : ℕ) (μ : Measure (CompactSp 2)) [Measure.IsMulLeftInvariant μ]
      [Measure.IsMulRightInvariant μ] [IsProbabilityMeasure μ],
      ∫ U : CompactSp 2, LinearMap.trace ℂ (sp2GroupIrrepSpace a b) (sp2GroupIrrep a b U) ∂μ =
        if a = 0 ∧ b = 0 then (1 : ℂ) else 0) :=
  ⟨continuous_sp2GroupIrrep_clm, continuous_sp2GroupIrrep_char, sp2GroupIrrep_finrank,
    sp2GroupIrrep_torus_char, fun a b μ _ _ _ => sp2_haar_integral_irrep_char a b μ⟩

end
end EverythingIsALie.CompactLie