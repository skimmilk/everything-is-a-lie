/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import EverythingIsALie.Lie.Algebras.SplitTriangularizability

/-!
# All-Rank Formal Character Ring, Tensor-Product Multiplicativity, and Brauer–Klimyk Formula

Ring-theoretic functoriality of `formalChar H M` in `AddMonoidAlgebra ℤ (Dual K H)`, linear
independence and uniqueness of irreducible characters, and the all-rank Brauer–Klimyk
tensor-product character and multiplicity formulas for every finite-dimensional split semisimple
`[LieAlgebra.IsKilling K L]` Lie algebra over any characteristic-zero field `K`.
-/

namespace EverythingIsALie.Lie.BrauerKlimykTensorFormula
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
noncomputable section
open scoped DirectSum TensorProduct BigOperators EverythingIsALie.Lie.WeylGroupWeightInvariance
open LieAlgebra LieAlgebra.IsKilling LieModule Module RootPairing
open EverythingIsALie.Lie EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.VermaModuleExistence
open EverythingIsALie.Lie.WeylDimension (weylRho weylAlt weylDenom weylDim weylSign posRoots
  mem_posRoots weylRho_pairing_simple isPos_flip_iff)
open EverythingIsALie.Lie.WeylCharacterRing (weylAction weylAction_single weylSign_inv
  weylAlt_coeff coeff_single_mul_apply coroot'_weylGroup_smul)
open EverythingIsALie.Lie.WeylGroupWeightInvariance EverythingIsALie.Lie.ComplexWeylCharacterTheorem
open EverythingIsALie.Lie.CartanWeylExistence EverythingIsALie.Lie.GeneralWeylDimensionTheorem
open EverythingIsALie.Lie.SplitTriangularizability

/-! ### 1. Additivity, Submodule–Quotient Exactness, Tensor-Product Multiplicativity, and Duality -/
section WeightBasisHelpers
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] (H : LieSubalgebra K L)
private lemma genWeightSpace_eq_span_of_basis [LieRing.IsNilpotent H] {M ι : Type*} [Fintype ι]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (B : Basis ι K M) (wt : ι → Dual K H) (hB : ∀ i, B i ∈ genWeightSpace M (wt i)) (γ : Dual K H) :
    (genWeightSpace M γ).toSubmodule = Submodule.span K (Set.range (B ∘ (Subtype.val : {i : ι // wt i = γ} → ι))) := by
  classical
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr (by rintro _ ⟨⟨i, hi⟩, rfl⟩; exact hi ▸ hB i))
  set S : Finset ι := Finset.univ.filter fun i ↦ wt i = γ
  have hdec : x = (∑ i ∈ S, B.repr x i • B i) + (∑ i ∈ Sᶜ, B.repr x i • B i) := by rw [Finset.sum_add_sum_compl, B.sum_repr]
  have hx₁ : ∑ i ∈ S, B.repr x i • B i ∈ genWeightSpace M γ := sum_mem fun i hi ↦ SMulMemClass.smul_mem _ ((Finset.mem_filter.mp hi).2 ▸ hB i)
  have hx₂ : ∑ i ∈ Sᶜ, B.repr x i • B i ∈ genWeightSpace M γ := by rw [eq_sub_of_add_eq' hdec.symm]; exact sub_mem hx hx₁
  have hx₂' : ∑ i ∈ Sᶜ, B.repr x i • B i ∈ ⨆ (χ : H → K) (_ : χ ≠ (γ : H → K)), genWeightSpace M χ :=
    sum_mem fun i hi ↦ SMulMemClass.smul_mem _ (LieSubmodule.mem_iSup_of_mem (wt i : H → K)
      (LieSubmodule.mem_iSup_of_mem (fun h ↦ (by simpa [S] using hi : wt i ≠ γ) (DFunLike.coe_injective h)) (hB i)))
  rw [hdec, (disjoint_iff.mp (iSupIndep_genWeightSpace K H M (γ : H → K))).le ⟨hx₂, hx₂'⟩, add_zero]
  exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, rfl⟩)
private lemma finrank_genWeightSpace_of_basis [LieRing.IsNilpotent H] {M ι : Type*} [Fintype ι]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (B : Basis ι K M) (wt : ι → Dual K H) (hB : ∀ i, B i ∈ genWeightSpace M (wt i)) (γ : Dual K H) :
    Module.finrank K (genWeightSpace M γ) = letI := Classical.decEq (Dual K H); Fintype.card {i : ι // wt i = γ} := by
  classical
  change Module.finrank K (genWeightSpace M γ).toSubmodule = _
  rw [genWeightSpace_eq_span_of_basis H B wt hB γ, finrank_span_eq_card (B.linearIndependent.comp Subtype.val Subtype.val_injective)]
private def weightBasis [LieRing.IsNilpotent H] [CharZero K] (M : Type*) [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] [LieRingModule L M] [LieModule K L M] [IsTriangularizable K H M] :
    Basis (Σ χ : Weight K H M, Fin (Module.finrank K (genWeightSpace M χ))) K M := by
  classical
  have hds := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (LieSubmodule.iSupIndep_toSubmodule.mpr <| iSupIndep_genWeightSpace' K H M)
    (LieSubmodule.iSup_toSubmodule_eq_top.mpr <| iSup_genWeightSpace_eq_top' K H M)
  exact (Pi.basis fun χ : Weight K H M ↦ Module.finBasis K (genWeightSpace M χ).toSubmodule).map <|
    (DirectSum.linearEquivFunOnFintype K (Weight K H M) (fun χ : Weight K H M ↦ (genWeightSpace M χ).toSubmodule)).symm.trans
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hds)
private lemma weightBasis_mem [LieRing.IsNilpotent H] [CharZero K] (M : Type*) [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] [LieRingModule L M] [LieModule K L M] [IsTriangularizable K H M]
    (p : Σ χ : Weight K H M, Fin (Module.finrank K (genWeightSpace M χ))) : weightBasis H M p ∈ genWeightSpace M p.1.toLinear := by
  classical
  dsimp only [weightBasis, Basis.map_apply, LinearEquiv.trans_apply]
  let F := DirectSum.linearEquivFunOnFintype K (Weight K H M) (fun χ : Weight K H M ↦ (genWeightSpace M χ).toSubmodule)
  have hof : F.symm ((Pi.basis fun χ : Weight K H M ↦ Module.finBasis K (genWeightSpace M χ).toSubmodule) p) =
      DirectSum.of (fun χ : Weight K H M ↦ (genWeightSpace M χ).toSubmodule) p.1 (Module.finBasis K (genWeightSpace M p.1).toSubmodule p.2) := by
    apply F.injective; rw [LinearEquiv.apply_symm_apply, Pi.basis_apply]; funext χ
    by_cases hχ : χ = p.1
    · subst hχ; simp [F, DirectSum.linearEquivFunOnFintype, DFinsupp.linearEquivFunOnFintype]
    · simp [F, DirectSum.linearEquivFunOnFintype, DFinsupp.linearEquivFunOnFintype, Pi.single_eq_of_ne hχ, DirectSum.of_eq_of_ne _ _ _ hχ]
  change (DirectSum.coeLinearMap _) _ ∈ _; rw [hof, DirectSum.coeLinearMap_of]; exact (Module.finBasis K (genWeightSpace M p.1).toSubmodule p.2).2
private lemma pow_sub_smul_dual {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (h : H) (c : K) : ∀ (k : ℕ) (f : Module.Dual K M) (m : M),
      ((toEnd K H (Module.Dual K M) h - (-c) • (1 : Module.End K (Module.Dual K M))) ^ k) f m =
        (-1 : K) ^ k * f (((toEnd K H M h - c • (1 : Module.End K M)) ^ k) m)
  | 0, _, _ => by simp
  | k + 1, f, m => by
    have hstep (g : Module.Dual K M) (x : M) : (toEnd K H (Module.Dual K M) h - (-c) • 1) g x = -g ((toEnd K H M h - c • 1) x) := by
      simp only [LinearMap.sub_apply, toEnd_apply_apply, LinearMap.smul_apply, Module.End.one_apply, neg_smul, sub_neg_eq_add, map_sub, map_smul, smul_eq_mul]; change ⁅(h : L), g⁆ x + c * g x = -(g ⁅(h : L), x⁆ - c * g x); rw [Module.Dual.lie_apply]; ring
    conv_lhs => rw [pow_succ', Module.End.mul_apply]
    conv_rhs => rw [pow_succ (a := (-1 : K)), pow_succ (a := toEnd K H M h - c • 1), Module.End.mul_apply]
    rw [hstep, pow_sub_smul_dual h c k]; ring
end WeightBasisHelpers

/-- Direct-sum additivity: `formalChar H (M × N) = formalChar H M + formalChar H N`. -/
theorem formalChar_prod {K L M N : Type*} [Field K] [LieRing L] [LieAlgebra K L] (H : LieSubalgebra K L)
    [LieRing.IsNilpotent H] [AddCommGroup M] [Module K M] [FiniteDimensional K M] [LieRingModule L M] [LieModule K L M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N] [LieRingModule L N] [LieModule K L N] :
    formalChar H (M × N) = formalChar H M + formalChar H N := formalChar_additive H
section CharacterFunctoriality
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [IsKilling K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
/-- Short-exact-sequence additivity: `formalChar H M = formalChar H N + formalChar H (M ⧸ N)`. -/
theorem formalChar_eq_add_quotient {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [LieRingModule L M] [LieModule K L M] (N : LieSubmodule K L M) :
    formalChar H M = formalChar H N + formalChar H (M ⧸ N) := by
  have : IsTriangularizable K H M := isTriangularizable_of_isKilling
  ext μ; rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, formalChar_apply, formalChar_apply, formalChar_apply]
  let qH : M →ₗ⁅K, H⁆ M ⧸ N := ⟨(LieSubmodule.Quotient.mk' N).toLinearMap, fun {x m} ↦ (LieSubmodule.Quotient.mk' N).map_lie (x : L) m⟩
  let iH : N →ₗ⁅K, H⁆ M := ⟨N.incl.toLinearMap, fun {x m} ↦ N.incl.map_lie (x : L) m⟩
  let qμ : genWeightSpace M μ →ₗ[K] genWeightSpace (M ⧸ N) μ :=
    ⟨⟨fun v ↦ ⟨qH v.1, map_genWeightSpace_le qH ⟨v.1, v.2, rfl⟩⟩, fun _ _ ↦ Subtype.ext (map_add qH _ _)⟩, fun c _ ↦ Subtype.ext (map_smul qH c _)⟩
  have hsurj : Function.Surjective qμ := fun y ↦ by
    obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective N.toSubmodule y.1
    have hsplit : (⊤ : LieSubmodule K H M) ≤ genWeightSpace M μ ⊔ ⨆ (χ : H → K) (_ : χ ≠ (μ : H → K)), genWeightSpace M χ := by
      classical
      rw [← iSup_genWeightSpace_eq_top K H M]
      exact iSup_le fun χ ↦ if hχ : χ = (μ : H → K) then hχ ▸ le_sup_left else le_sup_of_le_right (le_iSup₂_of_le χ hχ le_rfl)
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Submodule.mem_sup.mp (by rw [← LieSubmodule.sup_toSubmodule]; exact hsplit trivial :
      m ∈ (genWeightSpace M μ).toSubmodule ⊔ (⨆ (χ : H → K) (_ : χ ≠ (μ : H → K)), genWeightSpace M χ).toSubmodule)
    have hqm₁₂ : qH m₁ + qH m₂ = y.1 := by change Submodule.Quotient.mk m₁ + Submodule.Quotient.mk m₂ = y.1; rwa [← Submodule.Quotient.mk_add]
    have hqm₂ : qH m₂ ∈ genWeightSpace (M ⧸ N) μ := by rw [eq_sub_of_add_eq' hqm₁₂]; exact sub_mem y.2 (map_genWeightSpace_le qH ⟨m₁, hm₁, rfl⟩)
    have hqm₂' : qH m₂ ∈ ⨆ (χ : H → K) (_ : χ ≠ (μ : H → K)), genWeightSpace (M ⧸ N) χ :=
      (by simp only [LieSubmodule.map_iSup]; exact iSup₂_mono fun _ _ ↦ map_genWeightSpace_le qH : (⨆ (χ : H → K) (_ : χ ≠ (μ : H → K)), genWeightSpace M χ).map qH ≤ _) ⟨m₂, hm₂, rfl⟩
    have h0 : qH m₂ = 0 := (disjoint_iff.mp (iSupIndep_genWeightSpace K H (M ⧸ N) (μ : H → K))).le ⟨hqm₂, hqm₂'⟩
    exact ⟨⟨m₁, hm₁⟩, Subtype.ext (by simpa [qμ, h0] using hqm₁₂)⟩
  have hmemN (v : N) : v ∈ genWeightSpace N μ ↔ (v : M) ∈ genWeightSpace M μ := by rw [← comap_genWeightSpace_eq_of_injective (R := K) (L := H) (χ := μ) (f := iH) Subtype.val_injective]; rfl
  let eKer : LinearMap.ker qμ ≃ₗ[K] genWeightSpace N μ :=
    { toFun := fun x ↦ have hxN : x.1.1 ∈ N := (Submodule.Quotient.mk_eq_zero N.toSubmodule).mp (show Submodule.Quotient.mk x.1.1 = (0 : M ⧸ N) from congrArg Subtype.val (LinearMap.mem_ker.mp x.2))
                       ⟨⟨x.1.1, hxN⟩, (hmemN ⟨x.1.1, hxN⟩).mpr x.1.2⟩
      invFun := fun y ↦ ⟨⟨y.1.1, (hmemN y.1).mp y.2⟩, LinearMap.mem_ker.mpr <| Subtype.ext <| show Submodule.Quotient.mk y.1.1 = (0 : M ⧸ N) from (Submodule.Quotient.mk_eq_zero N.toSubmodule).mpr y.1.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hdim := LinearMap.finrank_range_add_finrank_ker qμ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, eKer.finrank_eq, add_comm] at hdim; exact_mod_cast hdim.symm

/-- Tensor-product multiplicativity: `formalChar H (M ⊗[K] N) = formalChar H M * formalChar H N`. -/
theorem formalChar_tensorProduct {M N : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] [LieRingModule L M] [LieModule K L M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N] [LieRingModule L N] [LieModule K L N] :
    formalChar H (M ⊗[K] N) = formalChar H M * formalChar H N := by
  classical
  have : IsTriangularizable K H M := isTriangularizable_of_isKilling; have : IsTriangularizable K H N := isTriangularizable_of_isKilling
  let BM := weightBasis H M; let BN := weightBasis H N; let B := BM.tensorProduct BN
  let wt : (Σ α : Weight K H M, Fin (Module.finrank K (genWeightSpace M α))) ×
      (Σ β : Weight K H N, Fin (Module.finrank K (genWeightSpace N β))) → Dual K H := fun p ↦ p.1.1.toLinear + p.2.1.toLinear
  have hB : ∀ p, B p ∈ genWeightSpace (M ⊗[K] N) (wt p) := fun p ↦ by
    rw [Module.Basis.tensorProduct_apply', mem_genWeightSpace]; intro h
    exact (Module.End.mem_maxGenEigenspace _ _ _).mp <| LieModule.weight_vector_multiplication (R := K) (L := H) M N (M ⊗[K] N)
      LieModuleHom.id ((p.1.1.toLinear : Dual K H) h) ((p.2.1.toLinear : Dual K H) h) h
      ⟨⟨BM p.1, genWeightSpace_le_genWeightSpaceOf M h p.1.1.toLinear (weightBasis_mem H M p.1)⟩ ⊗ₜ
        ⟨BN p.2, genWeightSpace_le_genWeightSpaceOf N h p.2.1.toLinear (weightBasis_mem H N p.2)⟩, rfl⟩
  ext γ; rw [formalChar_apply, finrank_genWeightSpace_of_basis H B wt hB γ]
  have hcard : Fintype.card {p // wt p = γ} = ∑ α : Weight K H M, ∑ β : Weight K H N,
      if α.toLinear + β.toLinear = γ then Module.finrank K (genWeightSpace M α) * Module.finrank K (genWeightSpace N β) else 0 := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]; simp_rw [Fintype.sum_sigma, wt]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hinner (β : Weight K H N) : ∑ _ : Fin (Module.finrank K (genWeightSpace N β)), (if α.toLinear + β.toLinear = γ then 1 else 0) = if α.toLinear + β.toLinear = γ then Module.finrank K (genWeightSpace N β) else 0 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; split_ifs <;> simp
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by split_ifs <;> simp
  rw [hcard, Nat.cast_sum, AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  refine Finset.sum_bij (fun α _ ↦ α.toLinear) (fun α _ ↦ (formalChar_support_iff H M _).mpr α.genWeightSpace_ne_bot) (fun _ _ _ _ h ↦ Weight.ext fun x ↦ DFunLike.congr_fun h x) (fun μ hμ ↦ ⟨⟨μ, (formalChar_support_iff H M μ).mp hμ⟩, Finset.mem_univ _, by ext; rfl⟩) fun α _ ↦ ?_
  rw [Nat.cast_sum, Finsupp.sum]
  exact Finset.sum_bij (fun β _ ↦ β.toLinear) (fun β _ ↦ (formalChar_support_iff H N _).mpr β.genWeightSpace_ne_bot) (fun _ _ _ _ h ↦ Weight.ext fun x ↦ DFunLike.congr_fun h x) (fun ν hν ↦ ⟨⟨ν, (formalChar_support_iff H N ν).mp hν⟩, Finset.mem_univ _, by ext; rfl⟩) fun β _ ↦ by split_ifs <;> simp only [formalChar_apply, Nat.cast_mul, Nat.cast_zero]; rfl

/-- Dual-module weight multiplicity identity: `m_{M*}(μ) = m_M(-μ)`. -/
theorem formalChar_dual_coeff {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [LieRingModule L M] [LieModule K L M] (μ : Dual K H) :
    (formalChar H (Module.Dual K M)).coeff μ = (formalChar H M).coeff (-μ) := by
  classical
  have : IsTriangularizable K H M := isTriangularizable_of_isKilling
  let BM := weightBasis H M; let BD := BM.dualBasis
  have hBD : ∀ p, BD p ∈ genWeightSpace (Module.Dual K M) (-p.1.toLinear) := fun p ↦ by
    rw [mem_genWeightSpace]; intro h
    obtain ⟨k, hk⟩ := exists_genWeightSpace_le_ker_of_isNoetherian (R := K) (L := H) M p.1.toLinear h
    refine ⟨k, BM.ext fun q ↦ ?_⟩
    rw [LinearMap.zero_apply, Pi.neg_apply, pow_sub_smul_dual H h ((p.1.toLinear : Dual K H) h) k]
    by_cases hqp : q.1 = p.1
    · have h0 := LinearMap.mem_ker.mp (hk (hqp ▸ weightBasis_mem H M q)); rw [Algebra.algebraMap_eq_smul_one] at h0; rw [h0, map_zero, mul_zero]
    · have hinv : ∀ n : ℕ, ∀ v ∈ genWeightSpace M q.1.toLinear,
          ((toEnd K H M h - (p.1.toLinear : Dual K H) h • (1 : Module.End K M)) ^ n) v ∈ genWeightSpace M q.1.toLinear := fun n ↦ by
        induction n with
        | zero => intro v hv; simpa using hv
        | succ n ih => intro v hv; rw [pow_succ', Module.End.mul_apply]; exact sub_mem ((genWeightSpace M q.1.toLinear).lie_mem (ih v hv)) (SMulMemClass.smul_mem _ (ih v hv))
      have hw_span : ((toEnd K H M h - (p.1.toLinear : Dual K H) h • (1 : Module.End K M)) ^ k) (BM q) ∈
          Submodule.span K (Set.range (BM ∘ (Subtype.val : {r // r.1.toLinear = q.1.toLinear} → _))) := by
        rw [← genWeightSpace_eq_span_of_basis H BM (fun r ↦ r.1.toLinear) (weightBasis_mem H M) q.1.toLinear]; exact hinv k (BM q) (weightBasis_mem H M q)
      have h0 : BD p (((toEnd K H M h - (p.1.toLinear : Dual K H) h • (1 : Module.End K M)) ^ k) (BM q)) = 0 :=
        Submodule.span_induction (fun _ ⟨⟨r, hr⟩, hreq⟩ ↦ by
            have hpr : p ≠ r := fun h ↦ hqp (Weight.ext fun x ↦ by have := LinearMap.congr_fun hr x; rwa [← h] at this).symm
            rw [← hreq]; change BM.dualBasis p (BM r) = 0; simp [hpr])
          (map_zero _) (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero]) (fun c _ _ h₁ ↦ by rw [map_smul, h₁, smul_zero]) hw_span
      rw [h0, mul_zero]
  rw [formalChar_apply, finrank_genWeightSpace_of_basis H BD (fun p ↦ -p.1.toLinear) hBD μ,
    formalChar_apply, finrank_genWeightSpace_of_basis H BM (fun p ↦ p.1.toLinear) (weightBasis_mem H M) (-μ)]
  exact congrArg Nat.cast <| Fintype.card_congr ⟨fun ⟨p, hp⟩ ↦ ⟨p, neg_eq_iff_eq_neg.mp hp⟩, fun ⟨p, hp⟩ ↦ ⟨p, neg_eq_iff_eq_neg.mpr hp⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Dual-module formal character identity via weight negation. -/
theorem formalChar_dual {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M] [LieRingModule L M] [LieModule K L M] :
    formalChar H (Module.Dual K M) = AddMonoidAlgebra.mapDomain (-·) (formalChar H M) := by
  ext μ; rw [formalChar_dual_coeff, AddMonoidAlgebra.coeff_mapDomain]; conv_rhs => rw [show μ = -(-μ) by simp]
  rw [Finsupp.mapDomain_apply neg_injective]
end CharacterFunctoriality

/-! ### 2. Linear Independence of Irreducible Characters and Character Uniqueness -/
private lemma nontrivial_of_isIrreducible {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] [LieModule.IsIrreducible K L M] : Nontrivial M := by
  by_contra h; rw [not_nontrivial_iff_subsingleton] at h; exact (bot_ne_top : (⊥ : LieSubmodule K L M) ≠ ⊤) (Subsingleton.elim _ _)
section LinearIndependenceAndUniqueness
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [IsKilling K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
private lemma exists_pos_nat_pairing_add_weylRho {b : (rootSystem H).Base} {lam : Dual K H}
    (hlam : IsDominantIntegral b lam) {α : H.root} (hα : α ∈ posRoots b) :
    ∃ m : ℕ, 1 ≤ m ∧ (rootSystem H).coroot' α (lam + weylRho b) = (m : K) := by
  classical
  have hpos : 0 < b.flip.height α := (isPos_flip_iff b α).mpr (mem_posRoots.mp hα)
  obtain ⟨f, -, hf | hf⟩ := b.flip.exists_root_eq_sum_nat_or_neg α
  · have hht : b.flip.height α = ((∑ j ∈ b.support, f j : ℕ) : ℤ) := by rw [Nat.cast_sum]; exact b.flip.height_eq_sum (by simpa [natCast_zsmul] using hf)
    choose n hn using hlam
    refine ⟨∑ j ∈ b.support.attach, f j.1 * (n j.1 j.2 + 1),
      (by omega : 1 ≤ ∑ j ∈ b.support, f j).trans <| (Finset.sum_attach _ _).symm.le.trans <| Finset.sum_le_sum fun j _ ↦ Nat.le_mul_of_pos_right _ (Nat.succ_pos _), ?_⟩
    change (lam + weylRho b) ((rootSystem H).coroot α) = _
    have hcor : (rootSystem H).coroot α = ∑ j ∈ b.support, f j • (rootSystem H).coroot j := hf
    rw [hcor, map_sum, ← Finset.sum_attach b.support, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_nsmul, LinearMap.add_apply, show lam ((rootSystem H).coroot j.1) = (n j.1 j.2 : K) from hn j.1 j.2,
        show weylRho b ((rootSystem H).coroot j.1) = 1 from weylRho_pairing_simple j.2, nsmul_eq_mul]; push_cast; ring
  · have hneg_ht : b.flip.height α = ∑ j ∈ b.flip.support, (-(f j : ℤ)) :=
      b.flip.height_eq_sum (by rw [hf, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by rw [neg_smul, natCast_zsmul])
    have : ∑ j ∈ b.flip.support, (-(f j : ℤ)) ≤ 0 := Finset.sum_nonpos fun _ _ ↦ by omega
    omega
private lemma dominantIntegral_eq_of_weylGroup_smul_add_weylRho {b : (rootSystem H).Base}
    {lam η : Dual K H} (hlam : IsDominantIntegral b lam) (hη : IsDominantIntegral b η)
    {w : (rootSystem H).weylGroup} (hw : w • (lam + weylRho b) = η + weylRho b) : lam = η := by
  classical
  have hpos : ∀ α ∈ posRoots b, (rootSystem H).weylGroupToPerm w α ∈ posRoots b := fun α hα ↦ by
    rw [mem_posRoots]; by_contra hneg; let _ := (rootSystem H).indexNeg
    obtain ⟨m, hm1, hm⟩ := exists_pos_nat_pairing_add_weylRho hlam hα
    obtain ⟨k, hk1, hk⟩ := exists_pos_nat_pairing_add_weylRho hη (mem_posRoots.mpr ((Base.IsPos.neg_iff_not b _).mpr hneg))
    have hpair : (rootSystem H).coroot' ((rootSystem H).weylGroupToPerm w α) (η + weylRho b) = (m : K) := by rw [← hw, coroot'_weylGroup_smul]; simpa [← map_mul] using hm
    have hcor_neg : (rootSystem H).coroot' (-((rootSystem H).weylGroupToPerm w α)) (η + weylRho b) = -(rootSystem H).coroot' ((rootSystem H).weylGroupToPerm w α) (η + weylRho b) := by
      change (η + weylRho b) ((rootSystem H).coroot ((rootSystem H).reflectionPerm ((rootSystem H).weylGroupToPerm w α) ((rootSystem H).weylGroupToPerm w α))) = _
      rw [(rootSystem H).coroot_reflectionPerm, (rootSystem H).coreflection_apply_self, map_neg]; rfl
    rw [hcor_neg, hpair] at hk; have : m + k = 0 := Nat.cast_eq_zero.mp (by push_cast; rw [← hk]; ring : ((m + k : ℕ) : K) = 0); omega
  have hsurj := Finset.surj_on_of_inj_on_of_card_le (fun α _ ↦ (rootSystem H).weylGroupToPerm w α)
    (fun α hα ↦ hpos α hα) (fun _ _ _ _ h ↦ ((rootSystem H).weylGroupToPerm w).injective h) le_rfl
  have hrho : w • weylRho b = weylRho b := by
    unfold weylRho; rw [smul_comm, Finset.smul_sum]; congr 1; simp_rw [(rootSystem H).weylGroup_apply_root]
    exact Finset.sum_bij (fun α _ ↦ (rootSystem H).weylGroupToPerm w α) (fun α hα ↦ hpos α hα)
      (fun _ _ _ _ h ↦ ((rootSystem H).weylGroupToPerm w).injective h) (fun β hβ ↦ let ⟨α, hα, hαβ⟩ := hsurj β hβ; ⟨α, hα, hαβ.symm⟩) (fun _ _ ↦ rfl)
  have hwlam : w • lam = η := add_right_cancel (b := weylRho b) (by rw [← hrho, ← smul_add, hw, hrho])
  have hle (μ ν : Dual K H) (hμ : IsDominantIntegral b μ) (g : (rootSystem H).weylGroup) (hg : g • μ = ν) : WeightLE b ν μ := by
    let _ := simpleHighestWeight_finiteDimensional b hμ; have := simpleHighestWeight_isIrreducible b μ
    refine formalChar_support_le_highestWeight b (simpleGen_isHighestWeightVector b μ) ν ?_
    rw [← formalChar_weylGroup_invariant H g, ← hg, Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mapDomain,
      Finsupp.mapDomain_apply (MulAction.injective g), formalChar_highestWeight_coeff_eq_one b (simpleGen_isHighestWeightVector b μ)]; exact one_ne_zero
  exact (isPartialOrder_weightLE b).antisymm lam η (hle η lam hη w⁻¹ (inv_smul_eq_iff.mpr hwlam.symm)) (hle lam η hlam w hwlam)
private lemma weylDenom_coeff_and_support (b : (rootSystem H).Base) :
    (weylDenom (rootSystem H) b).coeff (weylRho b) = 1 ∧ ∀ x ∈ (weylDenom (rootSystem H) b).coeff.support, WeightLE b x (weylRho b) := by
  classical
  have hprod : ∀ s : Finset H.root, s ⊆ posRoots b →
      (∏ α ∈ s, (1 - AddMonoidAlgebra.single (-(rootSystem H).root α) (1 : ℤ))).coeff 0 = 1 ∧
      ∀ y ∈ (∏ α ∈ s, (1 - AddMonoidAlgebra.single (-(rootSystem H).root α) (1 : ℤ))).coeff.support,
        -y ∈ AddSubmonoid.closure ((rootSystem H).root '' b.support) := fun s hs ↦ by
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp, fun y hy ↦ by simp only [Finset.prod_empty] at hy; rw [show y = 0 by simpa using AddMonoidAlgebra.support_coeff_one_subset hy, neg_zero]; exact zero_mem _⟩
    | @insert a t ha ih =>
      obtain ⟨h0, hsupp⟩ := ih ((Finset.subset_insert a t).trans hs)
      set f := ∏ α ∈ t, (1 - AddMonoidAlgebra.single (-(rootSystem H).root α) (1 : ℤ))
      have hmul : ∏ α ∈ insert a t, (1 - AddMonoidAlgebra.single (-(rootSystem H).root α) (1 : ℤ)) =
          f - AddMonoidAlgebra.single (-(rootSystem H).root a) (1 : ℤ) * f := by rw [Finset.prod_insert ha, sub_mul, one_mul]
      have ha_cl := mem_closure_of_isPos b (mem_posRoots.mp (hs (Finset.mem_insert_self a t)))
      refine ⟨?_, fun y hy ↦ ?_⟩
      · rw [hmul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, h0, coeff_single_mul_apply, zero_sub, neg_neg, one_mul]
        suffices f.coeff ((rootSystem H).root a) = 0 by rw [this, sub_zero]
        by_contra hne; exact (rootSystem H).ne_zero a ((isPartialOrder_weightLE b).antisymm _ _ (by simpa [WeightLE] using hsupp _ (Finsupp.mem_support_iff.mpr hne)) (by simpa [WeightLE] using ha_cl))
      · rw [hmul, AddMonoidAlgebra.coeff_sub] at hy
        rcases Finset.mem_union.mp (Finsupp.support_sub hy) with h1 | h2
        · exact hsupp y h1
        · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (AddMonoidAlgebra.support_coeff_single_mul_subset f 1 _ h2)
          rw [show -(-(rootSystem H).root a + z) = (rootSystem H).root a + -z by abel]; exact add_mem ha_cl (hsupp z hz)
  obtain ⟨h0, hsupp⟩ := hprod (posRoots b) Set.Subset.rfl
  refine ⟨by unfold weylDenom; rw [coeff_single_mul_apply, sub_self, one_mul, h0], fun x hx ↦ ?_⟩
  unfold weylDenom at hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (AddMonoidAlgebra.support_coeff_single_mul_subset _ 1 (weylRho b) hx); simpa [WeightLE] using hsupp y hy

/-- Coefficient of `η + ρ` in `weylAlt (λ + ρ)` for dominant integral weights `λ, η`. -/
theorem weylAlt_coeff_of_dominantIntegral [Fintype (rootSystem H).weylGroup]
    {b : (rootSystem H).Base} {lam η : Dual K H} (hlam : IsDominantIntegral b lam) (hη : IsDominantIntegral b η) :
    (weylAlt (rootSystem H) (lam + weylRho b)).coeff (η + weylRho b) = letI := Classical.decEq (Dual K H); if lam = η then 1 else 0 := by
  classical
  by_cases h : lam = η
  · subst h; rw [if_pos rfl]
    let _ := simpleHighestWeight_finiteDimensional b hlam; have := simpleHighestWeight_isIrreducible b lam
    rw [← (charZero_weyl_character_formula b (simpleGen_isHighestWeightVector b lam)).2, AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    obtain ⟨hΔρ, hΔle⟩ := weylDenom_coeff_and_support b
    rw [Finset.sum_eq_single (weylRho b)]
    · rw [Finsupp.sum, Finset.sum_eq_single lam]
      · rw [if_pos (add_comm _ _), hΔρ, formalChar_highestWeight_coeff_eq_one b (simpleGen_isHighestWeightVector b lam), mul_one]
      · intro ν _ hne; rw [if_neg fun heq ↦ hne (add_left_cancel (heq.trans (add_comm _ _)))]
      · intro hnot; exact absurd (formalChar_mem_support_highestWeight b (simpleGen_isHighestWeightVector b lam)) hnot
    · intro x hx hne; rw [Finsupp.sum]; refine Finset.sum_eq_zero fun ν hν ↦ if_neg fun heq ↦ hne ?_
      have hνle := formalChar_support_le_highestWeight b (simpleGen_isHighestWeightVector b lam) ν hν
      have hlamν : WeightLE b lam ν := by have hxle := hΔle x hx; rwa [WeightLE, show ν - lam = weylRho b - x by rw [sub_eq_sub_iff_add_eq_add, add_comm ν, heq, add_comm]]
      exact add_right_cancel (by rwa [(isPartialOrder_weightLE b).antisymm ν lam hνle hlamν, add_comm lam] at heq)
    · intro hnot; exact absurd (Finsupp.mem_support_iff.mpr (by rw [hΔρ]; exact one_ne_zero)) hnot
  · rw [if_neg h, weylAlt_coeff]; exact Finset.sum_eq_zero fun w _ ↦ if_neg fun heq ↦ h (dominantIntegral_eq_of_weylGroup_smul_add_weylRho hlam hη heq)

/-- The Weyl alternators `{A(λ + ρ)}` over dominant integral weights are `ℤ`-linearly independent. -/
theorem weylAlt_dominant_linearIndependent [Fintype (rootSystem H).weylGroup] (b : (rootSystem H).Base) :
    LinearIndependent ℤ (fun lam : {μ : Dual K H // IsDominantIntegral b μ} ↦ weylAlt (rootSystem H) (lam.1 + weylRho b)) := by
  classical
  rw [linearIndependent_iff']; intro s g hsum η hη
  have h0 := congrArg (fun f : AddMonoidAlgebra ℤ (Dual K H) ↦ f.coeff (η.1 + weylRho b)) hsum
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h0
  refine Eq.trans ?_ h0
  rw [Finset.sum_eq_single η (fun lam _ hne ↦ by rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, weylAlt_coeff_of_dominantIntegral lam.2 η.2, if_neg (fun heq ↦ hne (Subtype.ext heq)), smul_eq_mul, mul_zero])
    (fun hnot ↦ absurd hη hnot), AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, weylAlt_coeff_of_dominantIntegral η.2 η.2, if_pos rfl, smul_eq_mul, mul_one]

/-- The formal characters `{formalChar H (SimpleHighestWeight b λ)}` over dominant integral
weights are `ℤ`-linearly independent in `AddMonoidAlgebra ℤ (Dual K H)`. -/
theorem formalChar_irred_linearIndependent (b : (rootSystem H).Base) :
    LinearIndependent ℤ (fun lam : {μ : Dual K H // IsDominantIntegral b μ} ↦
      letI : FiniteDimensional K (SimpleHighestWeight b lam.1) := simpleHighestWeight_finiteDimensional b lam.2
      formalChar H (SimpleHighestWeight b lam.1)) := by
  have : Finite (rootSystem H).weylGroup := finite_weylGroup_charZero (H := H); let _ : Fintype (rootSystem H).weylGroup := Fintype.ofFinite _
  refine LinearIndependent.of_comp (LinearMap.mulLeft ℤ (weylDenom (rootSystem H) b)) ?_
  have hcomp : LinearMap.mulLeft ℤ (weylDenom (rootSystem H) b) ∘ (fun lam : {μ : Dual K H // IsDominantIntegral b μ} ↦ letI := simpleHighestWeight_finiteDimensional b lam.2; formalChar H (SimpleHighestWeight b lam.1)) =
      fun lam ↦ weylAlt (rootSystem H) (lam.1 + weylRho b) := funext fun lam ↦ by
    let _ := simpleHighestWeight_finiteDimensional b lam.2; have := simpleHighestWeight_isIrreducible b lam.1
    exact (charZero_weyl_character_formula b (simpleGen_isHighestWeightVector b lam.1)).2
  rw [hcomp]; exact weylAlt_dominant_linearIndependent b

/-- **Character Determines Irreducible Module:** equal formal characters imply `M₁ ≃ₗ⁅K, L⁆ M₂`. -/
theorem equiv_of_formalChar_eq {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁] [LieRingModule L M₁] [LieModule K L M₁] [LieModule.IsIrreducible K L M₁]
    [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂] [LieRingModule L M₂] [LieModule K L M₂] [LieModule.IsIrreducible K L M₂]
    (hchar : formalChar H M₁ = formalChar H M₂) : Nonempty (M₁ ≃ₗ⁅K, L⁆ M₂) := by
  have := nontrivial_of_isIrreducible (K := K) (L := L) (M := M₁); have := nontrivial_of_isIrreducible (K := K) (L := L) (M := M₂)
  obtain ⟨b⟩ := (rootSystem H).nonempty_base
  obtain ⟨lam₁, v₁, hv₁⟩ := unconditional_charZero_exists_highestWeightVector (M := M₁) b
  obtain ⟨lam₂, v₂, hv₂⟩ := unconditional_charZero_exists_highestWeightVector (M := M₂) b
  exact ⟨equivOfIsHighestWeightVector b hv₁ ((isPartialOrder_weightLE b).antisymm _ _
    (formalChar_support_le_highestWeight b hv₂ lam₁ (hchar ▸ formalChar_mem_support_highestWeight b hv₁))
    (formalChar_support_le_highestWeight b hv₁ lam₂ (hchar.symm ▸ formalChar_mem_support_highestWeight b hv₂)) ▸ hv₂)⟩
end LinearIndependenceAndUniqueness

/-! ### 3. All-Rank Brauer–Klimyk Character and Multiplicity Formulas -/
private lemma addMonoidAlgebra_eq_sum_single {G : Type*} [AddCommGroup G] (f : AddMonoidAlgebra ℤ G) :
    f = ∑ ν ∈ f.coeff.support, f.coeff ν • AddMonoidAlgebra.single ν (1 : ℤ) := by
  classical
  ext μ; rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hμ : μ ∈ f.coeff.support
  · rw [Finset.sum_eq_single μ (fun ν _ hne ↦ by rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg hne, smul_zero])
      (fun h ↦ absurd hμ h), AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_pos rfl, smul_eq_mul, mul_one]
  · rw [Finsupp.notMem_support_iff.mp hμ]; exact (Finset.sum_eq_zero fun ν hν ↦ by rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (fun (heq : ν = μ) ↦ hμ (heq ▸ hν)), smul_zero]).symm
section BrauerKlimyk
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [IsKilling K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base) {M N : Type*}
  [AddCommGroup M] [Module K M] [FiniteDimensional K M] [LieRingModule L M] [LieModule K L M]
  [AddCommGroup N] [Module K N] [FiniteDimensional K N] [LieRingModule L N] [LieModule K L N]
/-- **All-Rank Brauer–Klimyk Character Formula:** `Δ · (χ(M) · χ(N)) = ∑_{ν} m_N(ν) · A(λ + ν + ρ)`. -/
theorem brauer_klimyk_character_formula [Fintype (rootSystem H).weylGroup]
    [LieModule.IsIrreducible K L M] {v : M} {lam : Dual K H} (hv : IsHighestWeightVector b v lam) :
    weylDenom (rootSystem H) b * (formalChar H M * formalChar H N) =
      ∑ ν ∈ (formalChar H N).coeff.support, (formalChar H N).coeff ν • weylAlt (rootSystem H) (lam + ν + weylRho b) := by
  rw [← mul_assoc, (charZero_weyl_character_formula b hv).2]
  have hmap (w : (rootSystem H).weylGroup) : formalChar H N = ∑ ν ∈ (formalChar H N).coeff.support, (formalChar H N).coeff ν • AddMonoidAlgebra.single (w • ν) (1 : ℤ) := by
    have hact : weylAction (rootSystem H) w (formalChar H N) = formalChar H N := formalChar_weylGroup_invariant H (M := N) w
    conv_lhs => rw [← hact, addMonoidAlgebra_eq_sum_single (formalChar H N)]
    rw [map_sum]; exact Finset.sum_congr rfl fun ν _ ↦ by rw [map_zsmul, weylAction_single]
  unfold weylAlt; rw [Finset.sum_mul]
  calc ∑ w : (rootSystem H).weylGroup, weylSign (rootSystem H) w • AddMonoidAlgebra.single (w • (lam + weylRho b)) 1 * formalChar H N
    _ = ∑ w : (rootSystem H).weylGroup, ∑ ν ∈ (formalChar H N).coeff.support, (formalChar H N).coeff ν • (weylSign (rootSystem H) w • AddMonoidAlgebra.single (w • (lam + ν + weylRho b)) 1) := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      conv_lhs => rw [hmap w]; rw [smul_mul_assoc, Finset.mul_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun ν _ ↦ by rw [mul_smul_comm, AddMonoidAlgebra.single_mul_single, one_mul, smul_comm, ← smul_add, add_right_comm]
    _ = ∑ ν ∈ (formalChar H N).coeff.support, (formalChar H N).coeff ν • ∑ w : (rootSystem H).weylGroup, weylSign (rootSystem H) w • AddMonoidAlgebra.single (w • (lam + ν + weylRho b)) 1 := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.smul_sum).symm

/-- Tensor-product form of `brauer_klimyk_character_formula`. -/
theorem brauer_klimyk_tensorProduct_formula [Fintype (rootSystem H).weylGroup]
    [LieModule.IsIrreducible K L M] {v : M} {lam : Dual K H} (hv : IsHighestWeightVector b v lam) :
    weylDenom (rootSystem H) b * formalChar H (M ⊗[K] N) =
      ∑ ν ∈ (formalChar H N).coeff.support, (formalChar H N).coeff ν • weylAlt (rootSystem H) (lam + ν + weylRho b) := by
  rw [formalChar_tensorProduct, brauer_klimyk_character_formula b hv]

/-- Formal character of an `ℕ`-linear combination of dominant irreducible characters. -/
def irredCharSum (b : (rootSystem H).Base) (c : Dual K H →₀ ℕ) : AddMonoidAlgebra ℤ (Dual K H) := by
  classical
  exact ∑ η ∈ c.support, (c η : ℤ) • if h : IsDominantIntegral b η then
    letI : FiniteDimensional K (SimpleHighestWeight b η) := simpleHighestWeight_finiteDimensional b h
    formalChar H (SimpleHighestWeight b η) else 0

private lemma irredCharSum_add (b : (rootSystem H).Base) (c₁ c₂ : Dual K H →₀ ℕ) : irredCharSum b (c₁ + c₂) = irredCharSum b c₁ + irredCharSum b c₂ := by
  classical
  let f (η : Dual K H) : AddMonoidAlgebra ℤ (Dual K H) := if h : IsDominantIntegral b η then letI : FiniteDimensional K (SimpleHighestWeight b η) := simpleHighestWeight_finiteDimensional b h; formalChar H (SimpleHighestWeight b η) else 0
  have hsub (c : Dual K H →₀ ℕ) {S : Finset (Dual K H)} (hS : c.support ⊆ S) : irredCharSum b c = ∑ η ∈ S, (c η : ℤ) • f η := Finset.sum_subset hS fun η _ hnot ↦ by simp [Finsupp.notMem_support_iff.mp hnot]
  rw [hsub (c₁ + c₂) Finsupp.support_add, hsub c₁ Finset.subset_union_left, hsub c₂ Finset.subset_union_right, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finsupp.add_apply, add_smul]
omit [CharZero K] [FiniteDimensional K L] [IsKilling K L] [IsTriangularizable K H L] in
private lemma formalChar_eq_of_equiv {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁] [LieRingModule L M₁] [LieModule K L M₁]
    [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂] [LieRingModule L M₂] [LieModule K L M₂] (e : M₁ ≃ₗ⁅K, L⁆ M₂) : formalChar H M₁ = formalChar H M₂ := by
  ext μ; rw [formalChar_apply, formalChar_apply]
  let eH : M₁ →ₗ⁅K, H⁆ M₂ := ⟨e.toLinearMap, fun {x m} ↦ e.map_lie (x : L) m⟩; let eH' : M₂ →ₗ⁅K, H⁆ M₁ := ⟨e.symm.toLinearMap, fun {x m} ↦ e.symm.map_lie (x : L) m⟩
  let eqμ : genWeightSpace M₁ μ ≃ₗ[K] genWeightSpace M₂ μ :=
    { toFun := fun v ↦ ⟨eH v.1, map_genWeightSpace_le eH ⟨v.1, v.2, rfl⟩⟩, invFun := fun w ↦ ⟨eH' w.1, map_genWeightSpace_le eH' ⟨w.1, w.2, rfl⟩⟩,
      left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.1), right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1),
      map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _), map_smul' := fun _ _ ↦ Subtype.ext (map_smul e _ _) }
  exact congrArg Nat.cast eqμ.finrank_eq

/-- **Unconditional Existence and Uniqueness of Irreducible Character Decomposition:** every
finite-dimensional `L`-module has a unique formal-character expansion into dominant irreducibles. -/
theorem exists_unique_formalChar_irred_decomp.{u} (b : (rootSystem H).Base) (V : Type u)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [LieRingModule L V] [LieModule K L V] :
    ∃! c : Dual K H →₀ ℕ, (∀ η ∈ c.support, IsDominantIntegral b η) ∧ formalChar H V = irredCharSum b c := by
  classical
  have hex : ∀ (n : ℕ) (W : Type u) [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      [LieRingModule L W] [LieModule K L W], Module.finrank K W = n →
      ∃ c : Dual K H →₀ ℕ, (∀ η ∈ c.support, IsDominantIntegral b η) ∧ formalChar H W = irredCharSum b c := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W _ _ _ _ _ hfin
      by_cases hnt : Nontrivial W
      · by_cases hirr : LieModule.IsIrreducible K L W
        · obtain ⟨η, w, hw⟩ := unconditional_charZero_exists_highestWeightVector (M := W) b; have hη : IsDominantIntegral b η := hw.isDominantIntegral b
          let _ := simpleHighestWeight_finiteDimensional b hη; have := simpleHighestWeight_isIrreducible b η
          refine ⟨Finsupp.single η 1, fun μ hμ ↦ Finset.mem_singleton.mp (Finsupp.support_single_subset hμ) ▸ hη, ?_⟩
          rw [formalChar_eq_of_equiv (equivOfIsHighestWeightVector b hw (simpleGen_isHighestWeightVector b η))]; unfold irredCharSum; simp [hη]
        · have : Nontrivial (LieSubmodule K L W) := ⟨⟨⊥, ⊤, fun h ↦ by obtain ⟨x, y, hxy⟩ := hnt; exact hxy (sub_eq_zero.mp (h ▸ trivial : x - y ∈ (⊥ : LieSubmodule K L W)))⟩⟩
          obtain ⟨S, hS_bot, hS_top⟩ : ∃ S : LieSubmodule K L W, S ≠ ⊥ ∧ S ≠ ⊤ := by by_contra hall; push Not at hall; exact hirr ⟨fun S ↦ if hS : S = ⊥ then Or.inl hS else Or.inr (hall S hS)⟩
          have hdim_sum : Module.finrank K (W ⧸ S) + Module.finrank K S = n := hfin ▸ Submodule.finrank_quotient_add_finrank S.toSubmodule
          have hS_pos : 0 < Module.finrank K S := Module.finrank_pos_iff.mpr <| Submodule.nontrivial_iff_ne_bot.mpr (fun h ↦ hS_bot (LieSubmodule.toSubmodule_injective h))
          have hQ_pos : 0 < Module.finrank K (W ⧸ S) := Module.finrank_pos_iff.mpr <| by
            obtain ⟨x, hx⟩ : ∃ x : W, x ∉ S := by by_contra h; push Not at h; exact hS_top (eq_top_iff.mpr fun x _ ↦ h x)
            exact ⟨⟨Submodule.Quotient.mk x, 0, fun h0 ↦ hx ((Submodule.Quotient.mk_eq_zero S.toSubmodule).mp h0)⟩⟩
          obtain ⟨c₁, hc₁_dom, hc₁_eq⟩ := ih (Module.finrank K S) (by omega) S rfl; obtain ⟨c₂, hc₂_dom, hc₂_eq⟩ := ih (Module.finrank K (W ⧸ S)) (by omega) (W ⧸ S) rfl
          refine ⟨c₁ + c₂, fun η hη ↦ ?_, by rw [formalChar_eq_add_quotient H S, hc₁_eq, hc₂_eq, irredCharSum_add]⟩
          rcases Finset.mem_union.mp (Finsupp.support_add hη) with h1 | h2; exacts [hc₁_dom η h1, hc₂_dom η h2]
      · rw [not_nontrivial_iff_subsingleton] at hnt; refine ⟨0, by simp, ?_⟩; unfold irredCharSum; simp only [Finsupp.support_zero, Finset.sum_empty]
        ext μ; rw [formalChar_apply, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Nat.cast_eq_zero]; exact Module.finrank_zero_of_subsingleton
  obtain ⟨c, hc_dom, hc_eq⟩ := hex (Module.finrank K V) V rfl
  refine ⟨c, ⟨hc_dom, hc_eq⟩, fun c' ⟨hc'_dom, hc'_eq⟩ ↦ ?_⟩
  let S : Finset {μ : Dual K H // IsDominantIntegral b μ} :=
    (c.support.attach.image fun x ↦ ⟨x.1, hc_dom x.1 x.2⟩) ∪ (c'.support.attach.image fun x ↦ ⟨x.1, hc'_dom x.1 x.2⟩)
  have hsum_eq (d : Dual K H →₀ ℕ) (hd : ∀ η ∈ d.support, IsDominantIntegral b η)
      (hsub : d.support.attach.image (fun x ↦ (⟨x.1, hd x.1 x.2⟩ : {μ : Dual K H // IsDominantIntegral b μ})) ⊆ S) :
      irredCharSum b d = ∑ x ∈ S, (d x.1 : ℤ) • (letI := simpleHighestWeight_finiteDimensional b x.2; formalChar H (SimpleHighestWeight b x.1)) := by
    unfold irredCharSum; rw [← Finset.sum_attach d.support]
    refine (Finset.sum_congr rfl fun x _ ↦ by rw [dif_pos (hd x.1 x.2)]).trans ?_
    rw [← Finset.sum_image (f := fun x : {μ : Dual K H // IsDominantIntegral b μ} ↦ (d x.1 : ℤ) • (letI := simpleHighestWeight_finiteDimensional b x.2; formalChar H (SimpleHighestWeight b x.1)))
      (g := fun x : {μ // μ ∈ d.support} ↦ (⟨x.1, hd x.1 x.2⟩ : {μ : Dual K H // IsDominantIntegral b μ}))
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {μ : Dual K H // IsDominantIntegral b μ} → Dual K H) h))]
    exact Finset.sum_subset hsub fun x _ hnot ↦ by simp [Finsupp.notMem_support_iff.mp (fun hm ↦ hnot (Finset.mem_image.mpr ⟨⟨x.1, hm⟩, Finset.mem_attach _ _, rfl⟩))]
  have hdiff : ∑ x ∈ S, ((c' x.1 : ℤ) - (c x.1 : ℤ)) • (letI := simpleHighestWeight_finiteDimensional b x.2; formalChar H (SimpleHighestWeight b x.1)) = 0 := by
    simp_rw [sub_smul]; rw [Finset.sum_sub_distrib, ← hsum_eq c' hc'_dom Finset.subset_union_right, ← hsum_eq c hc_dom Finset.subset_union_left, ← hc'_eq, ← hc_eq, sub_self]
  have hli := (linearIndependent_iff'.mp (formalChar_irred_linearIndependent b)) S (fun x ↦ (c' x.1 : ℤ) - (c x.1 : ℤ)) hdiff
  ext η; by_cases hmem : η ∈ c.support ∪ c'.support
  · have hη : IsDominantIntegral b η := by rcases Finset.mem_union.mp hmem with h1 | h2; exacts [hc_dom η h1, hc'_dom η h2]
    have hxS : (⟨η, hη⟩ : {μ : Dual K H // IsDominantIntegral b μ}) ∈ S := by
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨η, h1⟩, Finset.mem_attach _ _, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨η, h2⟩, Finset.mem_attach _ _, rfl⟩)
    have h0 := hli ⟨η, hη⟩ hxS; dsimp only at h0; omega
  · rw [Finsupp.notMem_support_iff.mp (fun h ↦ hmem (Finset.mem_union_left _ h)), Finsupp.notMem_support_iff.mp (fun h ↦ hmem (Finset.mem_union_right _ h))]

/-- **Unconditional All-Rank Brauer–Klimyk Multiplicity Formula:** `M ⊗ N` has a unique
irreducible character decomposition `c`, with `c(η) = ∑_{w ∈ W} ε(w) · m_N(w • (η + ρ) - (λ + ρ))`. -/
theorem brauer_klimyk_multiplicity [Fintype (rootSystem H).weylGroup]
    [LieModule.IsIrreducible K L M] {v : M} {lam : Dual K H} (hv : IsHighestWeightVector b v lam) :
    ∃! c : Dual K H →₀ ℕ, (∀ η ∈ c.support, IsDominantIntegral b η) ∧ formalChar H (M ⊗[K] N) = irredCharSum b c ∧
      ∀ η : Dual K H, IsDominantIntegral b η → (c η : ℤ) = ∑ w : (rootSystem H).weylGroup, weylSign (rootSystem H) w * (formalChar H N).coeff (w • (η + weylRho b) - (lam + weylRho b)) := by
  classical
  obtain ⟨c, ⟨hc_dom, hdecomp⟩, huniq⟩ := exists_unique_formalChar_irred_decomp b (M ⊗[K] N)
  refine ⟨c, ⟨hc_dom, hdecomp, fun η hη ↦ ?_⟩, fun c' ⟨hc'_dom, hc'_eq, _⟩ ↦ huniq c' ⟨hc'_dom, hc'_eq⟩⟩
  have hmul : ∑ μ ∈ c.support, (c μ : ℤ) • weylAlt (rootSystem H) (μ + weylRho b) = weylAlt (rootSystem H) (lam + weylRho b) * formalChar H N := by
    have h1 := congrArg (weylDenom (rootSystem H) b * ·) hdecomp; rw [formalChar_tensorProduct, ← mul_assoc, (charZero_weyl_character_formula b hv).2, irredCharSum, Finset.mul_sum] at h1
    rw [h1]; refine Finset.sum_congr rfl fun μ hμ ↦ ?_; have hμ_dom := hc_dom μ hμ; let _ := simpleHighestWeight_finiteDimensional b hμ_dom; have := simpleHighestWeight_isIrreducible b μ
    rw [dif_pos hμ_dom, mul_smul_comm, (charZero_weyl_character_formula b (simpleGen_isHighestWeightVector b μ)).2]
  have hcoeff := congrArg (fun f : AddMonoidAlgebra ℤ (Dual K H) ↦ f.coeff (η + weylRho b)) hmul
  have hlhs : (∑ μ ∈ c.support, (c μ : ℤ) • weylAlt (rootSystem H) (μ + weylRho b)).coeff (η + weylRho b) = (c η : ℤ) := by
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]; by_cases hmem : η ∈ c.support
    · rw [Finset.sum_eq_single η (fun μ hμ hne ↦ by rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, weylAlt_coeff_of_dominantIntegral (hc_dom μ hμ) hη, if_neg hne, smul_eq_mul, mul_zero]) (fun hnot ↦ absurd hmem hnot), AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, weylAlt_coeff_of_dominantIntegral hη hη, if_pos rfl, smul_eq_mul, mul_one]
    · rw [Finsupp.notMem_support_iff.mp hmem, Nat.cast_zero]; exact Finset.sum_eq_zero fun μ hμ ↦ by rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, weylAlt_coeff_of_dominantIntegral (hc_dom μ hμ) hη, if_neg (fun (heq : μ = η) ↦ hmem (heq ▸ hμ)), smul_eq_mul, mul_zero]
  have hrhs : (weylAlt (rootSystem H) (lam + weylRho b) * formalChar H N).coeff (η + weylRho b) = ∑ w : (rootSystem H).weylGroup, weylSign (rootSystem H) w * (formalChar H N).coeff (w • (η + weylRho b) - (lam + weylRho b)) := by
    unfold weylAlt; rw [Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]; refine Finset.sum_equiv (Equiv.inv (rootSystem H).weylGroup) (fun _ ↦ by simp) fun w _ ↦ ?_
    rw [smul_mul_assoc, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_single_mul_apply, one_mul, smul_eq_mul, Equiv.inv_apply, weylSign_inv, formalChar_apply, formalChar_apply]; congr 1; rw [← finrank_genWeightSpace_weylGroup H (M := N) w⁻¹, smul_sub, inv_smul_smul]
  exact hlhs.symm.trans (hcoeff.trans hrhs)
end BrauerKlimyk

/-! ### 4. Concrete Non-Vacuity Check: `2 ⊗ 2 = 3 ⊕ 1` on `sl₂(ℚ)` -/
section ConcreteSL2TensorCheck
private lemma formalChar_eq_sum_single_of_ge_one {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    (H : LieSubalgebra K L) [LieRing.IsNilpotent H] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [LieRingModule L M] [LieModule K L M] [IsTriangularizable K H M] (S : Finset (Dual K H))
    (hS : ∀ μ ∈ S, 1 ≤ (formalChar H M).coeff μ) (hdim : Module.finrank K M = S.card) :
    formalChar H M = ∑ μ ∈ S, AddMonoidAlgebra.single μ (1 : ℤ) := by
  classical
  have hsub : S ⊆ (formalChar H M).coeff.support := fun μ hμ ↦ Finsupp.mem_support_iff.mpr (by linarith [hS μ hμ])
  have hsum : (formalChar H M).coeff.sum (fun _ c ↦ c) = (S.card : ℤ) := by rw [formalChar_sum_eq_finrank, hdim]
  have hS_le : ∑ x ∈ S, (formalChar H M).coeff x ≤ (S.card : ℤ) := (Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ (formalChar H M).coeff x) hsub fun x _ _ ↦ by rw [formalChar_apply]; exact Nat.cast_nonneg _).trans_eq hsum
  have hSeq (μ : Dual K H) (hμ : μ ∈ S) : (formalChar H M).coeff μ = 1 := by
    have h1 := Finset.sum_le_sum (s := S.erase μ) fun x hx ↦ hS x (Finset.mem_of_mem_erase hx); rw [Finset.sum_const, Finset.card_erase_of_mem hμ, nsmul_eq_mul, mul_one] at h1
    have h2 : (formalChar H M).coeff μ + ∑ x ∈ S.erase μ, (formalChar H M).coeff x ≤ (S.card : ℤ) := by rwa [Finset.add_sum_erase S _ hμ]
    have := Finset.card_pos.mpr ⟨μ, hμ⟩; have := hS μ hμ; omega
  have hzero (μ : Dual K H) (hμ : μ ∉ S) : (formalChar H M).coeff μ = 0 := by
    by_contra hne; have hge : 1 ≤ (formalChar H M).coeff μ := by rw [formalChar_apply] at hne ⊢; omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ (formalChar H M).coeff x) (Finset.insert_subset_iff.mpr ⟨Finsupp.mem_support_iff.mpr hne, hsub⟩) fun x _ _ ↦ by rw [formalChar_apply]; exact Nat.cast_nonneg _
    rw [Finset.sum_insert hμ, Finset.sum_congr rfl fun x hx ↦ hSeq x hx, Finset.sum_const, nsmul_eq_mul, mul_one] at hle; change _ ≤ (formalChar H M).coeff.sum (fun _ c ↦ c) at hle; omega
  ext μ; rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hμ : μ ∈ S
  · rw [hSeq μ hμ, Finset.sum_eq_single μ (fun ν _ hne ↦ by rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg hne]) (fun h ↦ absurd hμ h), AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_pos rfl]
  · rw [hzero μ hμ]; exact (Finset.sum_eq_zero fun ν hν ↦ by rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (fun (heq : ν = μ) ↦ hμ (heq ▸ hν))]).symm
private lemma rankOne_two_by_two {K L V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [IsKilling K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
    [IsTriangularizable K H L] (b : (rootSystem H).Base) [Fintype (rootSystem H).weylGroup]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [LieRingModule L V] [LieModule K L V]
    [LieModule.IsIrreducible K L V] [LieModule.IsIrreducible K L L] {ω₁ : Dual K H} {v : V} {α : H.root} {v_adj : L}
    (hcard : b.support.card = 1) (hv : IsHighestWeightVector b v ω₁) (hω₁ : ∀ β ∈ b.support, ω₁ (coroot β.1) = 1)
    (hfrV : Module.finrank K V = 2) (hα_pos : b.IsPos α) (hv_adj : IsHighestWeightVector b v_adj α.1.toLinear)
    (hfrL : Module.finrank K L = 3) (h0 : genWeightSpace L (0 : Dual K H) ≠ ⊥) :
    formalChar H (V ⊗[K] V) = formalChar H V * formalChar H V ∧
    formalChar H (V ⊗[K] V) = formalChar H L + formalChar H (TrivialLieModule K L K) ∧
    weylDenom (rootSystem H) b * formalChar H (V ⊗[K] V) = weylAlt (rootSystem H) (2 • ω₁ + weylRho b) + weylAlt (rootSystem H) (0 + weylRho b) := by
  classical
  have : IsTriangularizable K H V := isTriangularizable_of_isKilling
  obtain ⟨β, hsupp⟩ := Finset.card_eq_one.mp hcard; have hβ : β ∈ b.support := by rw [hsupp]; exact Finset.mem_singleton_self β
  have hαβ : α = β := by
    obtain ⟨f, -, hf | hf⟩ := b.exists_root_eq_sum_nat_or_neg α
    · rw [hsupp, Finset.sum_singleton] at hf; have hlin : (rootSystem H).root α = (f β : K) • (rootSystem H).root β := by rw [hf, Nat.cast_smul_eq_nsmul]
      have hdep : ¬ LinearIndependent K ![(rootSystem H).root α, (rootSystem H).root β] := fun hli ↦ by have h1 := Fintype.linearIndependent_iff.mp hli ![(1 : K), -(f β : K)] (by simp [Fin.sum_univ_two, hlin]) 0; norm_num at h1
      rcases RootPairing.IsReduced.eq_or_eq_neg (P := rootSystem H) α β hdep with heq | hneg
      · exact (rootSystem H).root.injective heq
      · exact absurd (smul_eq_zero.mp (by rw [add_smul, one_smul, ← hlin, hneg, neg_add_cancel] : ((f β : K) + 1) • (rootSystem H).root β = 0)) (not_or.mpr ⟨by positivity, (rootSystem H).ne_zero β⟩)
    · exfalso; rw [hsupp, Finset.sum_singleton] at hf
      have hht := b.height_eq_sum (show (rootSystem H).root α = ∑ j ∈ b.support, (-(f j : ℤ)) • (rootSystem H).root j by rw [hsupp, Finset.sum_singleton, hf, neg_smul, natCast_zsmul])
      rw [hsupp, Finset.sum_singleton] at hht; have : 0 < b.height α := hα_pos; omega
  subst hαβ
  have hα_eq : α.1.toLinear = 2 • ω₁ := b.flip.toWeightBasis.ext fun i ↦ by
    have hi : i.1 = α := Finset.mem_singleton.mp (hsupp ▸ i.2); rw [RootPairing.Base.toWeightBasis_apply]
    change (rootSystem H).root α ((rootSystem H).coroot i.1) = (2 • ω₁) ((rootSystem H).coroot i.1); rw [hi]
    change (rootSystem H).pairing α α = (2 • ω₁) ((rootSystem H).coroot α); rw [(rootSystem H).pairing_same α, LinearMap.smul_apply, show ω₁ ((rootSystem H).coroot α) = 1 from hω₁ α hβ, two_smul]; norm_num
  have hω₁_ne : ω₁ ≠ -ω₁ := fun h ↦ by have h1 := LinearMap.congr_fun h (coroot α.1); rw [LinearMap.neg_apply, hω₁ α hβ] at h1; norm_num at h1
  have hV : formalChar H V = AddMonoidAlgebra.single ω₁ 1 + AddMonoidAlgebra.single (-ω₁) 1 := by
    have hc1 := formalChar_highestWeight_coeff_eq_one b hv
    have hc2 : (formalChar H V).coeff (-ω₁) = 1 := by rw [← show (rootSystem H).reflection α ω₁ = -ω₁ by rw [RootPairing.reflection_apply]; change ω₁ - ω₁ (coroot α.1) • α.1.toLinear = -ω₁; rw [hω₁ α hβ, one_smul, hα_eq, two_smul]; abel, formalChar_apply, finrank_genWeightSpace_reflection]; exact hc1
    simpa [Finset.sum_pair hω₁_ne] using formalChar_eq_sum_single_of_ge_one H (M := V) {ω₁, -ω₁}
      (fun μ hμ ↦ by rcases Finset.mem_insert.mp hμ with rfl | h2; exact hc1.ge; rw [Finset.mem_singleton.mp h2]; exact hc2.ge) (by rw [hfrV, Finset.card_pair hω₁_ne])
  have hL : formalChar H L = AddMonoidAlgebra.single (2 • ω₁) 1 + AddMonoidAlgebra.single 0 1 + AddMonoidAlgebra.single (-(2 • ω₁)) 1 := by
    have h2ne0 : (2 • ω₁ : Dual K H) ≠ 0 := fun h ↦ by have h1 := LinearMap.congr_fun h (coroot α.1); simp [two_smul, hω₁ α hβ] at h1
    have h2ne : (2 • ω₁ : Dual K H) ≠ -(2 • ω₁) := fun h ↦ by have h1 := LinearMap.congr_fun h (coroot α.1); simp [two_smul, hω₁ α hβ] at h1; norm_num at h1
    have hc1 : (formalChar H L).coeff (2 • ω₁) = 1 := by rw [← hα_eq]; exact formalChar_highestWeight_coeff_eq_one b hv_adj
    have hc3 : (formalChar H L).coeff (-(2 • ω₁)) = 1 := by rw [← show (rootSystem H).reflection α (2 • ω₁) = -(2 • ω₁) by rw [← hα_eq]; exact (rootSystem H).reflection_apply_self α, formalChar_apply, finrank_genWeightSpace_reflection]; exact hc1
    have hc0 : 1 ≤ (formalChar H L).coeff 0 := by have hnz := Finsupp.mem_support_iff.mp ((formalChar_support_iff H L 0).mpr h0); rw [formalChar_apply] at hnz ⊢; omega
    have h := formalChar_eq_sum_single_of_ge_one H (M := L) {2 • ω₁, 0, -(2 • ω₁)}
      (fun μ hμ ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hμ; rcases hμ with rfl | rfl | rfl <;> omega)
      (by rw [hfrL, Finset.card_insert_of_notMem (by simp [h2ne0, h2ne]), Finset.card_pair (Ne.symm (neg_ne_zero.mpr h2ne0))])
    rw [Finset.sum_insert (by simp [h2ne0, h2ne]), Finset.sum_pair (Ne.symm (neg_ne_zero.mpr h2ne0))] at h; rw [h, ← add_assoc]
  refine ⟨formalChar_tensorProduct H, ?_, ?_⟩
  · rw [formalChar_tensorProduct, hV, hL, formalChar_trivial, mul_add, add_mul, add_mul, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
    simp only [mul_one, ← two_smul ℕ, smul_neg, add_neg_cancel, neg_add_cancel]; abel
  · rw [brauer_klimyk_tensorProduct_formula b hv]
    have hsupp : (formalChar H V).coeff.support = {ω₁, -ω₁} := by
      ext μ; simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton, hV, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases h1 : ω₁ = μ; · subst h1; simp [hω₁_ne.symm]
      · by_cases h2 : -ω₁ = μ; · subst h2; simp [hω₁_ne]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    rw [hsupp, Finset.sum_pair hω₁_ne, hV]; simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg hω₁_ne, if_neg hω₁_ne.symm, ite_true, add_zero, zero_add, one_smul, ← two_smul ℕ, add_neg_cancel]

/-- Non-vacuity check on `sl₂(ℚ)`: verifies tensor-product multiplicativity, `2 ⊗ 2 = 3 ⊕ 1`,
and the Brauer–Klimyk character formula directly on `SL2Fund ℚ ⊗[ℚ] SL2Fund ℚ`. -/
theorem sl2_rat_tensor_two_by_two_check :
    letI : LieRingModule (SpecialLinear.sl (Fin 2) ℚ) (SL2Fund ℚ) := sl2FundLieRingModule ℚ
    letI : LieModule ℚ (SpecialLinear.sl (Fin 2) ℚ) (SL2Fund ℚ) := sl2FundLieModule ℚ
    letI : Finite (rootSystem (sl2CartanLie ℚ)).weylGroup := finite_weylGroup_charZero (H := sl2CartanLie ℚ)
    letI : Fintype (rootSystem (sl2CartanLie ℚ)).weylGroup := Fintype.ofFinite _
    ∃ (b : (rootSystem (sl2CartanLie ℚ)).Base) (ω₁ : Dual ℚ (sl2CartanLie ℚ)),
      formalChar (sl2CartanLie ℚ) (SL2Fund ℚ ⊗[ℚ] SL2Fund ℚ) = formalChar (sl2CartanLie ℚ) (SL2Fund ℚ) * formalChar (sl2CartanLie ℚ) (SL2Fund ℚ) ∧
      formalChar (sl2CartanLie ℚ) (SL2Fund ℚ ⊗[ℚ] SL2Fund ℚ) = formalChar (sl2CartanLie ℚ) (SpecialLinear.sl (Fin 2) ℚ) + formalChar (sl2CartanLie ℚ) (TrivialLieModule ℚ (SpecialLinear.sl (Fin 2) ℚ) ℚ) ∧
      weylDenom (rootSystem (sl2CartanLie ℚ)) b * formalChar (sl2CartanLie ℚ) (SL2Fund ℚ ⊗[ℚ] SL2Fund ℚ) =
        weylAlt (rootSystem (sl2CartanLie ℚ)) (2 • ω₁ + weylRho b) + weylAlt (rootSystem (sl2CartanLie ℚ)) (0 + weylRho b) := by
  let _ := sl2FundLieRingModule ℚ; let _ := sl2FundLieModule ℚ; have : Finite (rootSystem (sl2CartanLie ℚ)).weylGroup := finite_weylGroup_charZero (H := sl2CartanLie ℚ); let _ : Fintype (rootSystem (sl2CartanLie ℚ)).weylGroup := Fintype.ofFinite _
  have : LieModule.IsIrreducible ℚ (SpecialLinear.sl (Fin 2) ℚ) (SL2Fund ℚ) := sl2_fund_isIrreducible ℚ
  have : LieModule.IsIrreducible ℚ (SpecialLinear.sl (Fin 2) ℚ) (SpecialLinear.sl (Fin 2) ℚ) := ⟨(sl_isSimple 2 (by decide) : LieAlgebra.IsSimple ℚ (SpecialLinear.sl (Fin 2) ℚ)).eq_bot_or_eq_top⟩
  obtain ⟨b, ω₁, v, hv, hω₁_pair, -, -, hfr2, -, -⟩ := sl2_rat_fund_weyl_dimension_check; obtain ⟨α, v_adj, hα_pos, hv_adj, -, -, hfr3, -, -⟩ := sl2_rat_adjoint_weyl_dimension_check b
  have hcard : b.support.card = 1 := by
    let e : sl2CartanLie ℚ ≃ₗ[ℚ] ℚ := ⟨⟨⟨fun h ↦ h.1.val 0 0, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, fun c ↦ ⟨c • sl2GenHK ℚ, Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩, fun ⟨_, hA⟩ ↦ by obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hA; apply Subtype.ext; simp [sl2GenHK], fun _ ↦ by simp [sl2GenHK]⟩
    have hdual : Module.finrank ℚ (Dual ℚ (sl2CartanLie ℚ)) = 1 := by rw [Subspace.dual_finrank_eq, e.finrank_eq, Module.finrank_self]
    have hb := Module.finrank_eq_card_basis b.toWeightBasis; rw [Fintype.card_coe] at hb; omega
  have h0 : genWeightSpace (SpecialLinear.sl (Fin 2) ℚ) (0 : Dual ℚ (sl2CartanLie ℚ)) ≠ ⊥ := fun hbot ↦ by
    have hmem : sl2GenHK ℚ ∈ genWeightSpace (SpecialLinear.sl (Fin 2) ℚ) (0 : Dual ℚ (sl2CartanLie ℚ)) := (mem_genWeightSpace _ _ _).mpr fun h ↦ ⟨1, by simp only [pow_one, toEnd_apply_apply, LinearMap.zero_apply, zero_smul, sub_zero]; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h.2; change ⁅(h : SpecialLinear.sl (Fin 2) ℚ), sl2GenHK ℚ⁆ = 0; rw [← hc, smul_lie, lie_self, smul_zero]⟩
    rw [hbot] at hmem; have h00 := congrArg (fun x : SpecialLinear.sl (Fin 2) ℚ ↦ x.val 0 0) hmem; simp [sl2GenHK] at h00
  exact ⟨b, ω₁, rankOne_two_by_two b hcard hv hω₁_pair hfr2 hα_pos hv_adj hfr3 h0⟩
end ConcreteSL2TensorCheck
end
end EverythingIsALie.Lie.BrauerKlimykTensorFormula
