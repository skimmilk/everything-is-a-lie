/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.SOEvenGroupIrreps
import EverythingIsALie.Lie.Representations.ComplexWeylCharacterTheorem
import Mathlib.MeasureTheory.Group.Integral

/-!
# All-Rank `CompactSO (2 * k)` Torus Weyl Character Formula, Schur's Lemma, and Haar Vanishing

Establishes uniformly for every rank `k ≥ 2` and every dominant `SO(2k)` weight `lam : Fin k → ℤ`:
1. Exact maximal-torus Weyl character formula `soEvenGroupIrrep_torus_weyl_character`:
   `soEvenWeylDenom k θ * Tr(soEvenGroupIrrep k lam (soEvenTorus k θ)) = soEvenAlt k (lam + ρ_k) θ`.
2. Smooth curve differentiation of real plane rotations `soEvenRot` and group Schur's lemma
   `soEvenGroupIrrep_schur`.
3. Bi-invariant Haar-measure character vanishing `soEven_haar_integral_irrep_char` for every
   bi-invariant Borel probability measure `μ` on `CompactSO (2 * k)`, plus concrete `k = 2`
   (`SO(4)`) and `k = 3` (`SO(6)`) sanity checks.
-/

namespace EverythingIsALie.CompactLie
open EverythingIsALie.Lie
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open scoped Matrix BigOperators
open LieAlgebra LieModule Module RootPairing MeasureTheory
open EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.WeylCharacterRing
open EverythingIsALie.Lie.WeylDimension EverythingIsALie.Lie.WeylGroupWeightInvariance
open EverythingIsALie.Lie.ComplexWeylCharacterTheorem EverythingIsALie.Lie.SUNRepBridge
open EverythingIsALie.Lie.UniversalSUNCubicAnomalyBridge

noncomputable section

local instance soEvenRoot_decEq_haar (k : ℕ) : DecidableEq (soEvenCartanLie k).root := Classical.decEq _

/-! ### 1. Exact All-Rank Maximal-Torus Weyl Character Match -/

private def soEvenTorusLie (k : ℕ) (θ : Fin k → ℝ) : soEvenCartanLie k :=
  ∑ i : Fin k, ((θ i : ℂ) * Complex.I) • soEvenCartanH i

private def evalSoEvenTorus (k : ℕ) (θ : Fin k → ℝ) :
    AddMonoidAlgebra ℤ (Module.Dual ℂ (soEvenCartanLie k)) →ₐ[ℤ] ℂ :=
  AddMonoidAlgebra.lift ℤ ℂ (Module.Dual ℂ (soEvenCartanLie k))
    { toFun := fun μ => Complex.exp ((Multiplicative.toAdd μ) (soEvenTorusLie k θ))
      map_one' := by simp
      map_mul' := fun μ ν => by simp [Complex.exp_add] }

private lemma evalSoEvenTorus_single (k : ℕ) (θ : Fin k → ℝ)
    (μ : Module.Dual ℂ (soEvenCartanLie k)) (c : ℤ) :
    evalSoEvenTorus k θ (AddMonoidAlgebra.single μ c) = (c : ℂ) * Complex.exp (μ (soEvenTorusLie k θ)) := by
  simp [evalSoEvenTorus]

private lemma soEvenTorusLie_val_wtFun {k : ℕ} (v : Fin k → ℤ) (θ : Fin k → ℝ) :
    soEvenWtFun (fun i => (v i : ℂ)) (soEvenTorusLie k θ) =
      ∑ i : Fin k, (v i : ℂ) * (θ i : ℂ) * Complex.I := by
  simp only [soEvenTorusLie, map_sum, map_smul, soEvenWtFun_H, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma evalSoEvenTorus_weylAlt {k : ℕ} [LieAlgebra.IsKilling ℂ (SOEvenC k)]
    [Fintype (IsKilling.rootSystem (soEvenCartanLie k)).weylGroup]
    (v : Fin k → ℤ) (θ : Fin k → ℝ) :
    evalSoEvenTorus k θ (WeylDimension.weylAlt (IsKilling.rootSystem (soEvenCartanLie k))
      (soEvenWtFun fun i => (v i : ℂ))) = soEvenAlt k v θ := by
  have halt : WeylDimension.weylAlt (IsKilling.rootSystem (soEvenCartanLie k)) (soEvenWtFun fun i => (v i : ℂ)) =
      ∑ w : soEvenWeylD k, (signedPermSign (soEvenWeylDEquiv k w).1) •
        AddMonoidAlgebra.single (soEvenWtFun fun i => (signedFreq k (soEvenWeylDEquiv k w).1 v i : ℂ)) (1 : ℤ) := by
    unfold WeylDimension.weylAlt; symm
    refine Fintype.sum_equiv (soEvenWeylEquiv k).toEquiv _ _ fun w => ?_
    congr 1
    · exact (soEvenWeylEquiv_sign w).symm
    · exact congrArg (fun μ => AddMonoidAlgebra.single μ (1 : ℤ)) (soEvenWeylEquiv_smul w v).symm
  rw [halt, map_sum]; unfold soEvenAlt
  exact Fintype.sum_equiv (soEvenWeylDEquiv k)
    (fun w => evalSoEvenTorus k θ ((signedPermSign (soEvenWeylDEquiv k w).1) •
      AddMonoidAlgebra.single (soEvenWtFun fun i => (signedFreq k (soEvenWeylDEquiv k w).1 v i : ℂ)) (1 : ℤ)))
    (fun p => (signedPermSign p.1 : ℂ) * ∏ i : Fin k, Complex.exp ((signedFreq k p.1 v i : ℂ) * (θ i : ℂ) * Complex.I))
    (fun w => by rw [map_zsmul, evalSoEvenTorus_single, zsmul_eq_mul, Int.cast_one, one_mul, soEvenTorusLie_val_wtFun, Complex.exp_sum])

/-- On each Cartan generalized weight space of `soEvenGroupIrrepSpace k lam`, the maximal torus
`soEvenTorus k θ` acts as multiplication by `exp(μ(soEvenTorusLie k θ))`. -/
theorem soEvenGroupIrrep_torus_on_weightSpace {k : ℕ} (lam : Fin k → ℤ) (θ : Fin k → ℝ)
    (μ : soEvenCartanLie k → ℂ) (v : soEvenGroupIrrepSpace k lam)
    (hv : v ∈ genWeightSpace (soEvenGroupIrrepSpace k lam) μ) :
    soEvenGroupIrrep k lam (soEvenTorus k θ) v = Complex.exp (μ (soEvenTorusLie k θ)) • v := by
  let ks := soEvenFundFactors k lam
  let d : Fin (2 * k) → ℂ := fun c =>
    if h : c.1 < k then (θ ⟨c.1, h⟩ : ℂ) * Complex.I else -((θ ⟨c.1 - k, by omega⟩ : ℂ) * Complex.I)
  let Hsl : slNCartanLie (2 * k) := ⟨soEvenToSL k (soEvenTorusLie k θ).1, fun a b hab => by
    change (soEvenTorusLie k θ).1.val ((soEvenIdxEquiv k).symm a) ((soEvenIdxEquiv k).symm b) = 0
    exact (soEvenTorusLie k θ).2 _ _ ((soEvenIdxEquiv k).symm.injective.ne hab)⟩
  have hdiagL : Hsl.1.val = Matrix.diagonal d := by
    ext a b
    change (soEvenTorusLie k θ).1.val ((soEvenIdxEquiv k).symm a) ((soEvenIdxEquiv k).symm b) = Matrix.diagonal d a b
    have hval : (soEvenTorusLie k θ).1.val = ∑ i : Fin k, ((θ i : ℂ) * Complex.I) • (soEvenH i).val := by
      simp only [soEvenTorusLie, AddSubmonoidClass.coe_finsetSum]; rfl
    rw [hval, Matrix.sum_apply]; simp only [Matrix.smul_apply, smul_eq_mul]
    by_cases ha : a.1 < k <;> by_cases hb : b.1 < k
    · simp only [soEvenIdxEquiv, Equiv.coe_fn_symm_mk, ha, hb, ↓reduceDIte, soEvenH, soEvenMk_ll, Matrix.single, Matrix.of_apply]
      by_cases hab : a = b
      · subst hab; rw [Matrix.diagonal_apply_eq]; simp only [d, ha, ↓reduceDIte]
        rw [Finset.sum_eq_single (⟨a.1, ha⟩ : Fin k) (fun i _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ _) h)]; simp
      · rw [Matrix.diagonal_apply_ne _ hab]; exact Finset.sum_eq_zero fun i _ => by
          have : ¬(i = ⟨a.1, ha⟩ ∧ i = ⟨b.1, hb⟩) := fun ⟨h1, h2⟩ => hab (Fin.ext (by have := congrArg Fin.val (h1.symm.trans h2); exact this))
          simp [this]
    · simp only [soEvenIdxEquiv, Equiv.coe_fn_symm_mk, ha, hb, ↓reduceDIte, soEvenH, soEvenMk_lr, Matrix.zero_apply]
      rw [Matrix.diagonal_apply_ne _ (fun (h : a = b) => hb (h ▸ ha))]; simp
    · simp only [soEvenIdxEquiv, Equiv.coe_fn_symm_mk, ha, hb, ↓reduceDIte, soEvenH, soEvenMk_rl, Matrix.zero_apply]
      rw [Matrix.diagonal_apply_ne _ (fun (h : a = b) => ha (h ▸ hb))]; simp
    · simp only [soEvenIdxEquiv, Equiv.coe_fn_symm_mk, ha, hb, ↓reduceDIte, soEvenH, soEvenMk_rr, Matrix.single, Matrix.of_apply]
      by_cases hab : a = b
      · subst hab; rw [Matrix.diagonal_apply_eq]; simp only [d, ha, ↓reduceDIte]
        rw [Finset.sum_eq_single (⟨a.1 - k, by omega⟩ : Fin k) (fun i _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ _) h)]; simp
      · rw [Matrix.diagonal_apply_ne _ hab]; exact Finset.sum_eq_zero fun i _ => by
          have : ¬(i = ⟨b.1 - k, by omega⟩ ∧ i = ⟨a.1 - k, by omega⟩) := fun ⟨h1, h2⟩ => hab (Fin.ext (by have := congrArg Fin.val (h1.symm.trans h2); dsimp at this; omega))
          simp [this]
  have hdiagG : (soEvenToSU k (soEvenTorus k θ)).1 = Matrix.diagonal (fun c => Complex.exp (d c)) := by
    change (soEvenToUnitary k (soEvenTorus k θ)).1 = _
    rw [soEvenToUnitary_torus]; congr 1; funext c; by_cases hc : c.1 < k <;> simp [d, hc]
  let w (α : TensorIdx (2 * k) ks) : ℂ := ∑ r : Fin ks.length, ∑ c ∈ (α r).1, d c
  have hL_coord (u : soEvenGroupIrrepSpace k lam) (α : TensorIdx (2 * k) ks) :
      ((LieModule.toEnd ℂ (soEvenCartanLie k) (soEvenGroupIrrepSpace k lam) (soEvenTorusLie k θ) u).1).ofLp α = w α * u.1.ofLp α := by
    change (tensorLieMat ks Hsl.1.val *ᵥ u.1.ofLp) α = _
    rw [tensorLieMat_cartan ks Hsl, Matrix.mulVec_diagonal]; congr 1
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by rw [hdiagL, Matrix.diagonal_apply_eq]
  have hG_coord (α : TensorIdx (2 * k) ks) :
      ((soEvenGroupIrrep k lam (soEvenTorus k θ) v).1).ofLp α = Complex.exp (w α) * v.1.ofLp α := by
    change (tensorGroupMat ks (soEvenToSU k (soEvenTorus k θ)).1 *ᵥ v.1.ofLp) α = _
    rw [hdiagG, tensorGroupMat_diagonal, Matrix.mulVec_diagonal]; congr 1
    simp only [w, Complex.exp_sum]
  obtain ⟨m, hm⟩ := (mem_genWeightSpace _ _ _).mp hv (soEvenTorusLie k θ)
  have hpow (n : ℕ) (α : TensorIdx (2 * k) ks) :
      ((((LieModule.toEnd ℂ (soEvenCartanLie k) (soEvenGroupIrrepSpace k lam) (soEvenTorusLie k θ) -
        μ (soEvenTorusLie k θ) • (1 : Module.End ℂ (soEvenGroupIrrepSpace k lam))) ^ n) v).1).ofLp α =
        (w α - μ (soEvenTorusLie k θ)) ^ n * v.1.ofLp α := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
      let u := ((LieModule.toEnd ℂ (soEvenCartanLie k) (soEvenGroupIrrepSpace k lam) (soEvenTorusLie k θ) -
        μ (soEvenTorusLie k θ) • (1 : Module.End ℂ (soEvenGroupIrrepSpace k lam))) ^ n) v
      change ((LieModule.toEnd ℂ (soEvenCartanLie k) (soEvenGroupIrrepSpace k lam) (soEvenTorusLie k θ) u).1).ofLp α -
        μ (soEvenTorusLie k θ) * u.1.ofLp α = _
      rw [hL_coord u α, ih]; ring
  apply Subtype.ext; apply WithLp.ofLp_injective; ext α
  rw [hG_coord]; change Complex.exp (w α) * v.1.ofLp α = Complex.exp (μ (soEvenTorusLie k θ)) * v.1.ofLp α
  have h0 : (w α - μ (soEvenTorusLie k θ)) ^ m * v.1.ofLp α = 0 := by rw [← hpow m α, hm]; rfl
  rcases mul_eq_zero.mp h0 with hw | hv0
  · rw [sub_eq_zero.mp (eq_zero_of_pow_eq_zero hw)]
  · simp [hv0]

private lemma soEven_trace_of_directSum_scalar {ι M : Type*} [Fintype ι] [DecidableEq ι]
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

private lemma evalSoEvenTorus_formalChar_eq_groupChar {k : ℕ} (lam : Fin k → ℤ) (θ : Fin k → ℝ) :
    evalSoEvenTorus k θ (formalChar (soEvenCartanLie k) (soEvenGroupIrrepSpace k lam)) =
      LinearMap.trace ℂ (soEvenGroupIrrepSpace k lam) (soEvenGroupIrrep k lam (soEvenTorus k θ)) := by
  classical
  let M := soEvenGroupIrrepSpace k lam
  have hds : DirectSum.IsInternal (fun χ : Weight ℂ (soEvenCartanLie k) M => (genWeightSpace M χ).toSubmodule) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (LieSubmodule.iSupIndep_toSubmodule.mpr <| iSupIndep_genWeightSpace' ℂ (soEvenCartanLie k) M)
      (LieSubmodule.iSup_toSubmodule_eq_top.mpr <| iSup_genWeightSpace_eq_top' ℂ (soEvenCartanLie k) M)
  have htr : LinearMap.trace ℂ M (soEvenGroupIrrep k lam (soEvenTorus k θ)) =
      ∑ χ : Weight ℂ (soEvenCartanLie k) M, (Module.finrank ℂ (genWeightSpace M χ) : ℂ) * Complex.exp ((χ : soEvenCartanLie k → ℂ) (soEvenTorusLie k θ)) :=
    soEven_trace_of_directSum_scalar (fun χ : Weight ℂ (soEvenCartanLie k) M => (genWeightSpace M χ).toSubmodule) hds
      (soEvenGroupIrrep k lam (soEvenTorus k θ)) (fun χ => Complex.exp ((χ : soEvenCartanLie k → ℂ) (soEvenTorusLie k θ)))
      (fun χ v hv => soEvenGroupIrrep_torus_on_weightSpace lam θ (⇑χ) v hv)
  rw [htr, evalSoEvenTorus, AddMonoidAlgebra.lift_apply, Finsupp.sum]; symm
  refine Finset.sum_bij (fun χ _ => Weight.toLinear ℂ (soEvenCartanLie k) M χ) (fun χ _ => ?_)
    (fun χ₁ _ χ₂ _ h => by ext H; exact LinearMap.congr_fun h H) (fun μ hμ => ?_) (fun χ _ => by simp [formalChar_apply]; rfl)
  · rw [formalChar_support_iff]; exact χ.2
  · have hne : genWeightSpace M (⇑μ) ≠ ⊥ := (formalChar_support_iff (H := soEvenCartanLie k) M μ).mp hμ
    exact ⟨⟨⇑μ, hne⟩, Finset.mem_univ _, LinearMap.ext fun _ => rfl⟩

/-- **All-Rank `CompactSO (2 * k)` (`D_k`, `k ≥ 2`) Exact Torus Weyl Character Formula:**
for every dominant `SO(2k)` weight `lam : Fin k → ℤ` (`lam 0 ≥ ⋯ ≥ lam (k - 2) ≥ |lam (k - 1)|`),
`soEvenWeylDenom k θ * Tr(soEvenGroupIrrep k lam (soEvenTorus k θ)) = soEvenAlt k (lam + ρ_k) θ`. -/
theorem soEvenGroupIrrep_torus_weyl_character {k : ℕ} (hk : 2 ≤ k)
    (lam : Fin k → ℤ) (hlam : IsSOEvenDom k lam) (θ : Fin k → ℝ) :
    soEvenWeylDenom k θ * LinearMap.trace ℂ (soEvenGroupIrrepSpace k lam) (soEvenGroupIrrep k lam (soEvenTorus k θ)) =
      soEvenAlt k (fun i => lam i + soEvenRhoWeight k i) θ := by
  have : LieAlgebra.IsKilling ℂ (SOEvenC k) := soEvenC_isKilling k hk
  have : Finite (IsKilling.rootSystem (soEvenCartanLie k)).weylGroup := finite_weylGroup_charZero (H := soEvenCartanLie k)
  let _ : Fintype (IsKilling.rootSystem (soEvenCartanLie k)).weylGroup := Fintype.ofFinite _
  have : LieModule.IsIrreducible ℂ (SOEvenC k) (soEvenGroupIrrepSpace k lam) := soEvenIrrepSpace_isIrreducible hk hlam
  have hW := (complex_weyl_character_and_dimension_formula (soEvenPosBase k hk) (soEvenIrrepHWVec_isHighestWeightVector hk hlam)).1
  have hev := congrArg (evalSoEvenTorus k θ) hW
  rw [map_mul, weylRho_soEven_eq k hk, evalSoEvenTorus_formalChar_eq_groupChar] at hev
  have hsum : soEvenWtFun (fun i => (lam i : ℂ)) + soEvenWtFun (fun i => ((soEvenRhoWeight k i : ℤ) : ℂ)) =
      soEvenWtFun (fun i => ((lam i + soEvenRhoWeight k i : ℤ) : ℂ)) :=
    LinearMap.ext fun H => by simp only [LinearMap.add_apply, soEvenWtFun, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_add, add_mul, Finset.sum_add_distrib]
  rw [hsum, evalSoEvenTorus_weylAlt, evalSoEvenTorus_weylAlt] at hev
  exact hev

/-! ### 2. Lie Differentiation and Group Schur's Lemma -/

private lemma soEven_lie_commute_of_curve {k : ℕ} (lam : Fin k → ℤ)
    (P : soEvenGroupIrrepSpace k lam →ₗ[ℂ] soEvenGroupIrrepSpace k lam)
    (hP : ∀ O : CompactSO (2 * k), P.comp (soEvenGroupIrrep k lam O) = (soEvenGroupIrrep k lam O).comp P)
    (γ : ℝ → CompactSO (2 * k)) (Y : SOEvenC k) (h0 : γ 0 = 1)
    (hd : ∀ r c, HasDerivAt (fun t : ℝ => (soEvenToSU k (γ t)).1 r c) ((soEvenToSL k Y).1 r c) 0)
    (w : soEvenGroupIrrepSpace k lam) : P ⁅Y, w⁆ = ⁅Y, P w⁆ := by
  let V := soEvenIrrepSubmodule k lam; let ks := soEvenFundFactors k lam
  let Q : TensorSpace (2 * k) ks →L[ℝ] TensorSpace (2 * k) ks :=
    (LinearMap.toContinuousLinearMap (V.toSubmodule.subtype.comp (P.comp V.toSubmodule.orthogonalProjectionOnto.toLinearMap))).restrictScalars ℝ
  have hQv (u : soEvenGroupIrrepSpace k lam) : Q u.1 = (P u).1 := by
    change (P (V.toSubmodule.orthogonalProjectionOnto u.1)).1 = (P u).1
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u]
  have hvec (M : Matrix (TensorIdx (2 * k) ks) (TensorIdx (2 * k) ks) ℂ) (u : TensorSpace (2 * k) ks) :
      Matrix.toEuclideanLin M u = ∑ α : TensorIdx (2 * k) ks, (∑ β : TensorIdx (2 * k) ks, M α β * u.ofLp β) • EuclideanSpace.single α (1 : ℂ) := by
    apply WithLp.ofLp_injective; ext α
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hdv (u : TensorSpace (2 * k) ks) :
      HasDerivAt (fun t : ℝ => soEvenTensorGroupAct ks (γ t) u) (Matrix.toEuclideanLin (tensorLieMat ks (soEvenToSL k Y).1) u) 0 := by
    change HasDerivAt (fun t : ℝ => Matrix.toEuclideanLin (tensorGroupMat ks (soEvenToSU k (γ t)).1) u) _ 0
    simp_rw [hvec]; exact HasDerivAt.fun_sum fun α _ =>
      (HasDerivAt.fun_sum fun β _ => (hasDerivAt_tensorGroupMat ks (by rw [h0, map_one]; rfl) hd α β).mul_const (u.ofLp β)).smul_const _
  have hL : HasDerivAt (fun t : ℝ => Q (soEvenTensorGroupAct ks (γ t) w.1)) (Q (Matrix.toEuclideanLin (tensorLieMat ks (soEvenToSL k Y).1) w.1)) 0 :=
    Q.hasFDerivAt.comp_hasDerivAt 0 (hdv w.1)
  have hR := hdv (P w).1
  have hfun : (fun t : ℝ => Q (soEvenTensorGroupAct ks (γ t) w.1)) = fun t => soEvenTensorGroupAct ks (γ t) (P w).1 := funext fun t =>
    (hQv (soEvenGroupIrrep k lam (γ t) w)).trans (congrArg Subtype.val (LinearMap.congr_fun (hP (γ t)) w))
  rw [hfun] at hL; exact Subtype.ext ((hQv ⁅Y, w⁆).symm.trans (hL.unique hR))

private lemma commute_soEvenC_of_commute_soEven {k : ℕ} (lam : Fin k → ℤ)
    (P : soEvenGroupIrrepSpace k lam →ₗ[ℂ] soEvenGroupIrrepSpace k lam)
    (hP : ∀ O : CompactSO (2 * k), P.comp (soEvenGroupIrrep k lam O) = (soEvenGroupIrrep k lam O).comp P)
    (X : SOEvenC k) (v : soEvenGroupIrrepSpace k lam) : P ⁅X, v⁆ = ⁅X, P v⁆ := by
  let S : Submodule ℂ (SOEvenC k) :=
    { carrier := {Y : SOEvenC k | ∀ w : soEvenGroupIrrepSpace k lam, P ⁅Y, w⁆ = ⁅Y, P w⁆}
      zero_mem' := fun _ => by simp
      add_mem' := fun h₁ h₂ w => by rw [add_lie, map_add, h₁ w, h₂ w, add_lie]
      smul_mem' := fun c {_} hY w => by rw [smul_lie, map_smul, hY w, smul_lie] }
  have hgen (a b : Fin (2 * k)) (hab : a ≠ b) :
      soEvenSkewToC (Matrix.single b a (1 : ℂ) - Matrix.single a b (1 : ℂ)) (by ext x y; simp [Matrix.single, and_comm]) ∈ S :=
    soEven_lie_commute_of_curve lam P hP (soEvenRot a b hab) _ (soEvenRot_zero a b hab) (hasDerivAt_soEvenToSU_rot a b hab)
  let A : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ := soEvenWittMat k * (soEvenToSL k X).1 * (soEvenWittMat k)ᴴ
  have hA : Aᵀ = -A := soEven_conj_skew X
  have hA_decomp : A = ∑ a : Fin (2 * k), ∑ b : Fin (2 * k),
      if a ≠ b then (-(2 : ℂ)⁻¹ * A a b) • (Matrix.single b a (1 : ℂ) - Matrix.single a b (1 : ℂ)) else 0 := by
    ext r c; simp only [Matrix.sum_apply, Matrix.ite_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul]
    by_cases hrc : r = c
    · subst hrc
      have h0 : A r r = 0 := by
        have h := congrFun (congrFun hA r) r; simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
        have h2 : (2 : ℂ) * A r r = 0 := by linear_combination h
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      rw [h0]; symm; refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      split_ifs with hab
      · have h1 : ¬(b = r ∧ a = r) := fun h => hab (h.2.trans h.1.symm)
        have h2 : ¬(a = r ∧ b = r) := fun h => hab (h.1.trans h.2.symm)
        simp [Matrix.single, h1, h2]
      · rfl
    · have hswap : A c r = -A r c := by have h := congrFun (congrFun hA r) c; simpa [Matrix.transpose_apply] using h
      have hterm (a b : Fin (2 * k)) :
          (if a ≠ b then -(2 : ℂ)⁻¹ * A a b * (Matrix.single b a (1 : ℂ) r c - Matrix.single a b (1 : ℂ) r c) else 0) =
            (if a = c ∧ b = r then -(2 : ℂ)⁻¹ * A c r else 0) + (if a = r ∧ b = c then (2 : ℂ)⁻¹ * A r c else 0) := by
        by_cases h1 : a = c ∧ b = r
        · obtain ⟨rfl, rfl⟩ := h1; simp [Ne.symm hrc, hrc, Matrix.single]
        · by_cases h2 : a = r ∧ b = c
          · obtain ⟨rfl, rfl⟩ := h2; simp [hrc, Ne.symm hrc, Matrix.single]
          · split_ifs with hab
            · have hba : ¬(b = r ∧ a = c) := fun h => h1 ⟨h.2, h.1⟩
              simp only [Matrix.single, Matrix.of_apply, h2, hba, ↓reduceIte, sub_self, mul_zero, add_zero]
            · ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have s1 : ∑ a : Fin (2 * k), ∑ b : Fin (2 * k), (if a = c ∧ b = r then -(2 : ℂ)⁻¹ * A c r else 0) = -(2 : ℂ)⁻¹ * A c r := by
        rw [Finset.sum_eq_single c (fun a _ hac => Finset.sum_eq_zero fun b _ => by simp [hac]) (fun h => absurd (Finset.mem_univ _) h)]
        simp
      have s2 : ∑ a : Fin (2 * k), ∑ b : Fin (2 * k), (if a = r ∧ b = c then (2 : ℂ)⁻¹ * A r c else 0) = (2 : ℂ)⁻¹ * A r c := by
        rw [Finset.sum_eq_single r (fun a _ har => Finset.sum_eq_zero fun b _ => by simp [har]) (fun h => absurd (Finset.mem_univ _) h)]
        simp
      rw [s1, s2, hswap]; ring
  have hX_eq : X = ∑ a : Fin (2 * k), ∑ b : Fin (2 * k),
      if hab : a ≠ b then (-(2 : ℂ)⁻¹ * A a b) • soEvenSkewToC (Matrix.single b a (1 : ℂ) - Matrix.single a b (1 : ℂ))
        (by ext x y; simp [Matrix.single, and_comm]) else 0 := by
    let Xsum : SOEvenC k := ∑ a : Fin (2 * k), ∑ b : Fin (2 * k),
      if hab : a ≠ b then (-(2 : ℂ)⁻¹ * A a b) • soEvenSkewToC (Matrix.single b a (1 : ℂ) - Matrix.single a b (1 : ℂ))
        (by ext x y; simp [Matrix.single, and_comm]) else 0
    have hsl : (soEvenToSL k X).1 = (soEvenToSL k Xsum).1 := by
      have hP : (soEvenWittMat k)ᴴ * A * soEvenWittMat k = (soEvenToSL k X).1 := by
        calc (soEvenWittMat k)ᴴ * A * soEvenWittMat k
            = ((soEvenWittMat k)ᴴ * soEvenWittMat k) * (soEvenToSL k X).1 * ((soEvenWittMat k)ᴴ * soEvenWittMat k) := by simp only [A, Matrix.mul_assoc]
          _ = (soEvenToSL k X).1 := by rw [soEvenWittMat_conjTranspose_mul, Matrix.one_mul, Matrix.mul_one]
      conv_lhs => rw [← hP, hA_decomp]
      dsimp only [Xsum]
      rw [Matrix.mul_sum, Matrix.sum_mul, map_sum, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_sum, Matrix.sum_mul, map_sum, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a ≠ b
      · rw [if_pos hab, dif_pos hab, map_smul]
        change (soEvenWittMat k)ᴴ * ((-(2 : ℂ)⁻¹ * A a b) • (Matrix.single b a (1 : ℂ) - Matrix.single a b (1 : ℂ))) * soEvenWittMat k =
          (-(2 : ℂ)⁻¹ * A a b) • (soEvenToSL k (soEvenSkewToC _ _)).1
        rw [soEvenToSL_skewToC, Matrix.mul_smul, Matrix.smul_mul]
      · simp [hab]
    apply Subtype.ext; ext x y
    have hxy := congrFun (congrFun hsl (soEvenIdxEquiv k x)) (soEvenIdxEquiv k y)
    change X.val x y = Xsum.val x y
    simpa [soEvenToSL, Matrix.reindex_apply, Matrix.submatrix_apply] using hxy
  have hX : X ∈ S := by
    rw [hX_eq]; refine Submodule.sum_mem S fun a _ => Submodule.sum_mem S fun b _ => ?_
    by_cases hab : a ≠ b <;> [ (rw [dif_pos hab]; exact S.smul_mem _ (hgen a b hab)); (rw [dif_neg hab]; exact S.zero_mem) ]
  exact hX v

/-- **All-Rank Group Schur's Lemma for `CompactSO (2 * k)` (`k ≥ 2`):**
every `CompactSO (2 * k)`-intertwiner on `soEvenGroupIrrepSpace k lam` is a complex scalar multiple
of the identity. -/
theorem soEvenGroupIrrep_schur {k : ℕ} (hk : 2 ≤ k) (lam : Fin k → ℤ) (hlam : IsSOEvenDom k lam)
    (P : soEvenGroupIrrepSpace k lam →ₗ[ℂ] soEvenGroupIrrepSpace k lam)
    (hP : ∀ O : CompactSO (2 * k), P.comp (soEvenGroupIrrep k lam O) = (soEvenGroupIrrep k lam O).comp P) :
    ∃ c : ℂ, P = c • LinearMap.id := by
  have : LieAlgebra.IsKilling ℂ (SOEvenC k) := soEvenC_isKilling k hk
  have : LieModule.IsIrreducible ℂ (SOEvenC k) (soEvenGroupIrrepSpace k lam) := soEvenIrrepSpace_isIrreducible hk hlam
  have hlie := commute_soEvenC_of_commute_soEven lam P hP
  have hv := soEvenIrrepHWVec_isHighestWeightVector hk hlam
  have hPwt : P (soEvenIrrepHWVec k lam) ∈ genWeightSpace (soEvenGroupIrrepSpace k lam) (soEvenWtFun fun i => (lam i : ℂ)) :=
    (mem_genWeightSpace _ _ _).mpr fun H => ⟨1, by
      rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]
      change ⁅(H : SOEvenC k), P (soEvenIrrepHWVec k lam)⁆ - soEvenWtFun (fun i => (lam i : ℂ)) H • P (soEvenIrrepHWVec k lam) = 0
      rw [← hlie H.1, show ⁅(H : SOEvenC k), soEvenIrrepHWVec k lam⁆ = ⁅H, soEvenIrrepHWVec k lam⁆ from rfl, hv.lie_cartan H, map_smul, sub_self]⟩
  have hcyc : LieSubmodule.lieSpan ℂ (SOEvenC k) {soEvenIrrepHWVec k lam} = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left fun hb => hv.ne_zero (by
      have hm : soEvenIrrepHWVec k lam ∈ LieSubmodule.lieSpan ℂ (SOEvenC k) {soEvenIrrepHWVec k lam} := LieSubmodule.subset_lieSpan rfl
      rwa [hb] at hm)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    ((cyclic_inf_genWeightSpace_eq_span_singleton (soEvenPosBase k hk) hv).le ⟨by rw [hcyc]; trivial, hPwt⟩)
  let K : LieSubmodule ℂ (SOEvenC k) (soEvenGroupIrrepSpace k lam) :=
    { toSubmodule := LinearMap.ker (P - c • LinearMap.id)
      lie_mem := fun {X w} hw => by
        have hw' : P w = c • w := sub_eq_zero.mp hw
        change P ⁅X, w⁆ - c • ⁅X, w⁆ = 0; rw [hlie X w, hw', lie_smul, sub_self] }
  have hKtop : K = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top K).resolve_left fun hb => hv.ne_zero (by
    have hm : soEvenIrrepHWVec k lam ∈ K := by change P (soEvenIrrepHWVec k lam) - c • soEvenIrrepHWVec k lam = 0; rw [← hc, sub_self]
    rwa [hb] at hm)
  exact ⟨c, LinearMap.ext fun w => sub_eq_zero.mp (show w ∈ K by rw [hKtop]; trivial)⟩

/-! ### 3. All-Rank Haar-Measure Character Vanishing and Concrete `SO(4)` / `SO(6)` Checks -/

/-- **All-Rank Haar-Measure Character Vanishing for `CompactSO (2 * k)` (`k ≥ 2`):**
for any bi-invariant Borel probability measure `μ` on `CompactSO (2 * k)` and every dominant weight `lam`,
`∫ g, Tr(soEvenGroupIrrep k lam g) ∂μ = if lam = 0 then 1 else 0`. -/
theorem soEven_haar_integral_irrep_char {k : ℕ} (hk : 2 ≤ k)
    (lam : Fin k → ℤ) (hlam : IsSOEvenDom k lam)
    [IsTopologicalGroup (CompactSO (2 * k))] [MeasurableSpace (CompactSO (2 * k))]
    [BorelSpace (CompactSO (2 * k))]
    (μ : Measure (CompactSO (2 * k)))
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ] [IsProbabilityMeasure μ] :
    ∫ g : CompactSO (2 * k), LinearMap.trace ℂ (soEvenGroupIrrepSpace k lam) (soEvenGroupIrrep k lam g) ∂μ =
      if lam = 0 then 1 else 0 := by
  by_cases h0 : lam = 0
  · subst h0; rw [if_pos rfl]
    have hfac : soEvenFundFactors k 0 = [] := by
      unfold soEvenFundFactors
      have h1 : ((List.finRange (k - 1)).flatMap fun j => List.replicate (soEvenAbsLam k 0 ⟨j.1, by omega⟩ - soEvenAbsLam k 0 ⟨j.1 + 1, by omega⟩) (j.1 + 1)) = [] :=
        List.flatMap_eq_nil_iff.mpr fun j _ => by simp [soEvenAbsLam]
      rw [h1, List.nil_append]; split_ifs <;> simp [soEvenAbsLam]
    have hemp : IsEmpty (Fin (soEvenFundFactors k 0).length) := by rw [hfac]; exact Fin.isEmpty
    have hconst : (fun g : CompactSO (2 * k) => LinearMap.trace ℂ (soEvenGroupIrrepSpace k 0) (soEvenGroupIrrep k 0 g)) = fun _ => 1 := funext fun g => by
      have hid : soEvenGroupIrrep k 0 g = LinearMap.id := LinearMap.ext fun v => Subtype.ext <| WithLp.ofLp_injective 2 <| funext fun α => by
        change (tensorGroupMat (soEvenFundFactors k 0) (soEvenToSU k g).1 *ᵥ v.1.ofLp) α = v.1.ofLp α
        have hmat : tensorGroupMat (soEvenFundFactors k 0) (soEvenToSU k g).1 = 1 := by
          ext β γ; have hβγ : β = γ := funext fun r => hemp.elim r
          subst hβγ; simp [tensorGroupMat, Finset.univ_eq_empty]
        rw [hmat, Matrix.one_mulVec]
      have hdim : Module.finrank ℂ (soEvenGroupIrrepSpace k 0) = 1 := by
        have : LieAlgebra.IsKilling ℂ (SOEvenC k) := soEvenC_isKilling k hk
        have h1 : Module.finrank ℂ (TensorSpace (2 * k) (soEvenFundFactors k 0)) = 1 := by
          rw [finrank_euclideanSpace, Fintype.card_pi, Finset.univ_eq_empty, Finset.prod_empty]
        have hle : Module.finrank ℂ (soEvenGroupIrrepSpace k 0) ≤ 1 := h1 ▸ Submodule.finrank_le (soEvenIrrepSubmodule k 0).toSubmodule
        have hpos : 0 < Module.finrank ℂ (soEvenGroupIrrepSpace k 0) :=
          Module.finrank_pos_iff.mpr ⟨⟨soEvenIrrepHWVec k 0, 0, (soEvenIrrepHWVec_isHighestWeightVector hk hlam).ne_zero⟩⟩
        omega
      rw [hid, LinearMap.trace_id, hdim, Nat.cast_one]
    rw [hconst, integral_const, probReal_univ, one_smul]
  · rw [if_neg h0]
    let ρ : CompactSO (2 * k) → (soEvenGroupIrrepSpace k lam →L[ℂ] soEvenGroupIrrepSpace k lam) :=
      fun g => LinearMap.toContinuousLinearMap (soEvenGroupIrrep k lam g)
    have hρ_int : Integrable ρ μ :=
      (continuous_soEvenGroupIrrep_clm k lam).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    let Pclm : soEvenGroupIrrepSpace k lam →L[ℂ] soEvenGroupIrrepSpace k lam := ∫ g : CompactSO (2 * k), ρ g ∂μ
    have hleft (h : CompactSO (2 * k)) : (soEvenGroupIrrep k lam h).comp Pclm.toLinearMap = Pclm.toLinearMap := by
      let L := ContinuousLinearMap.compL ℂ (soEvenGroupIrrepSpace k lam) (soEvenGroupIrrepSpace k lam) (soEvenGroupIrrepSpace k lam) (ρ h)
      have hL_eq : (fun g : CompactSO (2 * k) => L (ρ g)) = fun g => ρ (h * g) := funext fun g => by ext v; simp [L, ρ, map_mul]
      exact congrArg ContinuousLinearMap.toLinearMap (by rw [← L.integral_comp_comm hρ_int, hL_eq, integral_mul_left_eq_self ρ h] : L Pclm = Pclm)
    have hright (h : CompactSO (2 * k)) : Pclm.toLinearMap.comp (soEvenGroupIrrep k lam h) = Pclm.toLinearMap := by
      let R := (ContinuousLinearMap.compL ℂ (soEvenGroupIrrepSpace k lam) (soEvenGroupIrrepSpace k lam) (soEvenGroupIrrepSpace k lam)).flip (ρ h)
      have hR_eq : (fun g : CompactSO (2 * k) => R (ρ g)) = fun g => ρ (g * h) := funext fun g => by ext v; simp [R, ρ, map_mul]
      exact congrArg ContinuousLinearMap.toLinearMap (by rw [← R.integral_comp_comm hρ_int, hR_eq, integral_mul_right_eq_self ρ h] : R Pclm = Pclm)
    obtain ⟨c, hc⟩ := soEvenGroupIrrep_schur hk lam hlam Pclm.toLinearMap fun h => by rw [hright h, hleft h]
    have hlam0_pos : 0 < lam ⟨0, by omega⟩ := by
      by_contra hle; push Not at hle; apply h0; funext i
      by_cases hi : i.1 = 0
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [hi0]
        have hge : 0 ≤ lam ⟨0, by omega⟩ := le_trans (abs_nonneg _) (hlam ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega)))
        change lam ⟨0, by omega⟩ = 0; omega
      · have hdom := hlam ⟨0, by omega⟩ i (Fin.lt_def.mpr (by dsimp; omega))
        have habs : |lam i| ≤ 0 := le_trans hdom hle
        exact abs_nonpos_iff.mp habs
    let θ₀ : Fin k → ℝ := Pi.single ⟨0, by omega⟩ (Real.pi / (lam ⟨0, by omega⟩ : ℝ))
    have : LieAlgebra.IsKilling ℂ (SOEvenC k) := soEvenC_isKilling k hk
    have hneg1 : soEvenGroupIrrep k lam (soEvenTorus k θ₀) (soEvenIrrepHWVec k lam) = (-1 : ℂ) • soEvenIrrepHWVec k lam := by
      rw [soEvenGroupIrrep_torus_on_weightSpace lam θ₀ (soEvenWtFun fun i => (lam i : ℂ)) (soEvenIrrepHWVec k lam)
        ((soEvenIrrepHWVec_isHighestWeightVector hk hlam).mem_genWeightSpace (soEvenPosBase k hk))]
      congr 1; rw [soEvenTorusLie_val_wtFun]
      have harg : ∑ i : Fin k, (lam i : ℂ) * (θ₀ i : ℂ) * Complex.I = Real.pi * Complex.I := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun i _ hi => by simp [θ₀, Pi.single_eq_of_ne hi]) (fun h => absurd (Finset.mem_univ _) h)]
        have hneC : (lam ⟨0, by omega⟩ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hlam0_pos)
        simp only [θ₀, Pi.single_eq_same, Complex.ofReal_div, Complex.ofReal_intCast]
        field_simp [hneC]
      rw [harg, Complex.exp_pi_mul_I]
    have hc0 : c = 0 := by
      have h1 := LinearMap.congr_fun (hleft (soEvenTorus k θ₀)) (soEvenIrrepHWVec k lam)
      rw [hc] at h1; simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul, hneg1, smul_smul] at h1
      have h2 : (c * -1 - c) • soEvenIrrepHWVec k lam = 0 := by rw [sub_smul, h1, sub_self]
      rcases smul_eq_zero.mp h2 with hs | hv0
      · linear_combination -hs / 2
      · exact absurd hv0 (soEvenIrrepHWVec_isHighestWeightVector hk hlam).ne_zero
    let trL : (soEvenGroupIrrepSpace k lam →L[ℂ] soEvenGroupIrrepSpace k lam) →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ (soEvenGroupIrrepSpace k lam)).comp (ContinuousLinearMap.coeLM ℂ))
    change ∫ g : CompactSO (2 * k), trL (ρ g) ∂μ = 0
    rw [trL.integral_comp_comm hρ_int]; change LinearMap.trace ℂ (soEvenGroupIrrepSpace k lam) Pclm.toLinearMap = 0
    rw [hc, hc0, zero_smul, map_zero]

/-- Concrete sanity checks for `k = 2` (`SO(4)`) and `k = 3` (`SO(6)`), covering trivial, vector,
and negative-chirality highest weights. -/
theorem soEven_haar_sanity_k2_k3
    [IsTopologicalGroup (CompactSO 4)] [MeasurableSpace (CompactSO 4)] [BorelSpace (CompactSO 4)]
    (μ4 : Measure (CompactSO 4))
    [Measure.IsMulLeftInvariant μ4] [Measure.IsMulRightInvariant μ4] [IsProbabilityMeasure μ4]
    [IsTopologicalGroup (CompactSO 6)] [MeasurableSpace (CompactSO 6)] [BorelSpace (CompactSO 6)]
    (μ6 : Measure (CompactSO 6))
    [Measure.IsMulLeftInvariant μ6] [Measure.IsMulRightInvariant μ6] [IsProbabilityMeasure μ6] :
    (∫ g : CompactSO 4, LinearMap.trace ℂ _ (soEvenGroupIrrep 2 0 g) ∂μ4 = 1) ∧
    (∫ g : CompactSO 4, LinearMap.trace ℂ _ (soEvenGroupIrrep 2 ![1, -1] g) ∂μ4 = 0) ∧
    (∫ g : CompactSO 6, LinearMap.trace ℂ _ (soEvenGroupIrrep 3 ![1, 1, -1] g) ∂μ6 = 0) ∧
    (∀ θ : Fin 2 → ℝ, soEvenWeylDenom 2 θ * LinearMap.trace ℂ _ (soEvenGroupIrrep 2 ![1, -1] (soEvenTorus 2 θ)) =
      soEvenAlt 2 (fun i => ![1, -1] i + soEvenRhoWeight 2 i) θ) ∧
    (∀ θ : Fin 3 → ℝ, soEvenWeylDenom 3 θ * LinearMap.trace ℂ _ (soEvenGroupIrrep 3 ![1, 1, -1] (soEvenTorus 3 θ)) =
      soEvenAlt 3 (fun i => ![1, 1, -1] i + soEvenRhoWeight 3 i) θ) := by
  have hd0 : IsSOEvenDom 2 (0 : Fin 2 → ℤ) := fun i j _ => by simp
  have hd4 : IsSOEvenDom 2 (![1, -1] : Fin 2 → ℤ) := fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all
  have hd6 : IsSOEvenDom 3 (![1, 1, -1] : Fin 3 → ℤ) := fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨by simpa using soEven_haar_integral_irrep_char (k := 2) (by omega) 0 hd0 μ4,
    by rw [soEven_haar_integral_irrep_char (k := 2) (by omega) ![1, -1] hd4 μ4, if_neg (fun h => by have := congrFun h 0; simp at this)],
    by rw [soEven_haar_integral_irrep_char (k := 3) (by omega) ![1, 1, -1] hd6 μ6, if_neg (fun h => by have := congrFun h 0; simp at this)],
    fun θ => soEvenGroupIrrep_torus_weyl_character (k := 2) (by omega) ![1, -1] hd4 θ,
    fun θ => soEvenGroupIrrep_torus_weyl_character (k := 3) (by omega) ![1, 1, -1] hd6 θ⟩

end
end EverythingIsALie.CompactLie