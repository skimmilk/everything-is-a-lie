/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.LinearAlgebra.Trace
import EverythingIsALie.Lie.Representations.CasimirHighestWeight
import EverythingIsALie.Lie.Representations.WeylGroupWeightInvariance
import EverythingIsALie.Lie.Representations.WeylCharacterRing

/-!
# Freudenthal's Multiplicity Formula and the General All-Rank Weyl Character Formula

Proves Freudenthal's multiplicity formula, the Kac–Freudenthal Casimir-product identity on the
formal character ring, and the general all-rank Weyl character formula for every finite-dimensional
irreducible representation of every split semisimple `[LieAlgebra.IsKilling K L]` Lie algebra:
`trace_casimirEnd_genWeightSpace`, `freudenthal_multiplicity_formula`,
`normOp_mul_weylDenom_eq_of_norm`, `casimir_mul_weylDenom_eq`,
`casimir_mul_weylDenom_formalChar`, and `general_weyl_character_formula`.
-/

namespace EverythingIsALie.Lie.FreudenthalMultiplicity
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
noncomputable section

open LieAlgebra LieAlgebra.IsKilling LieModule Module RootPairing
open EverythingIsALie.Lie EverythingIsALie.Lie.HighestWeight
open EverythingIsALie.Lie.WeylDimension EverythingIsALie.Lie.WeylGroupWeightInvariance
open EverythingIsALie.Lie.WeylCharacterRing

/-! ### 1. Cartan–Root Casimir Decomposition and Freudenthal's Multiplicity Formula -/

section FreudenthalFormula
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]

private def negRoot (α : H.root) : H.root :=
  ⟨-α.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Weight.IsNonZero.neg (H.isNonZero_coe_root α)⟩⟩
omit [CharZero K] in
private lemma negRoot_negRoot (α : H.root) : negRoot H (negRoot H α) = α := by ext h; simp [negRoot]
private lemma negRoot_eq_indexNeg (α : H.root) : letI := (rootSystem H).indexNeg; negRoot H α = -α := by
  let _ := (rootSystem H).indexNeg; apply (rootSystem H).root.injective
  change (-α.1 : Weight K H L).toLinear = (rootSystem H).root ((rootSystem H).reflectionPerm α α)
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]; rfl
private def rootVec (α : H.root) : L := α.1.exists_ne_zero.choose
omit [CharZero K] [IsKilling K L] [IsTriangularizable K H L] in
private lemma rootVec_mem (α : H.root) : rootVec H α ∈ rootSpace H (α.1 : H → K) := α.1.exists_ne_zero.choose_spec.1
omit [CharZero K] [IsKilling K L] [IsTriangularizable K H L] in
private lemma rootVec_ne_zero (α : H.root) : rootVec H α ≠ 0 := α.1.exists_ne_zero.choose_spec.2
private lemma rootVec_killingForm_neg_ne_zero (α : H.root) :
    killingForm K L (rootVec H α) (rootVec H (negRoot H α)) ≠ 0 := fun h0 => by
  have hker : rootVec H α ∈ LinearMap.ker (killingForm K L) :=
    mem_ker_killingForm_of_mem_rootSpace_of_forall_rootSpace_neg K L H (rootVec_mem H α) fun y hy => by
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' ⟨rootVec H (negRoot H α), rootVec_mem H (negRoot H α)⟩
        (fun h => rootVec_ne_zero H (negRoot H α) (congrArg Subtype.val h))).mp
        (finrank_rootSpace_eq_one (-α.1) (Weight.IsNonZero.neg (H.isNonZero_coe_root α))) ⟨y, hy⟩
      have hyc : y = c • rootVec H (negRoot H α) := (congrArg Subtype.val hc).symm
      rw [hyc, map_smul, h0, smul_zero]
  rw [IsKilling.ker_killingForm_eq_bot] at hker; exact rootVec_ne_zero H α hker
private def rootDualVec (α : H.root) : L :=
  (killingForm K L (rootVec H α) (rootVec H (negRoot H α)))⁻¹ • rootVec H (negRoot H α)
omit [CharZero K] in
private lemma rootDualVec_mem (α : H.root) : rootDualVec H α ∈ rootSpace H ((-α.1 : Weight K H L) : H → K) :=
  Submodule.smul_mem _ _ (rootVec_mem H (negRoot H α))
private lemma rootVec_killingForm_dual_self (α : H.root) : killingForm K L (rootVec H α) (rootDualVec H α) = 1 := by
  rw [rootDualVec, map_smul, smul_eq_mul, inv_mul_cancel₀ (rootVec_killingForm_neg_ne_zero H α)]
private lemma rootVec_lie_rootDualVec (α : H.root) :
    ⁅rootVec H α, rootDualVec H α⁆ = ((cartanEquivDual H).symm α.1.toLinear : L) := by
  rw [lie_eq_killingForm_smul_of_mem_rootSpace_of_mem_rootSpace_neg (rootVec_mem H α) (rootDualVec_mem H α),
    rootVec_killingForm_dual_self H α, one_smul]
private def posNegVec (b : (rootSystem H).Base) : Fin (Module.finrank K H) ⊕ H.root → L
  | Sum.inl a => (Module.finBasis K H a : L)
  | Sum.inr α => open Classical in if α ∈ posRoots b then rootVec H α else rootDualVec H (negRoot H α)
private def posNegDual (b : (rootSystem H).Base) : Fin (Module.finrank K H) ⊕ H.root → L
  | Sum.inl a => ((traceForm K H L).dualBasis (traceForm_cartan_nondegenerate K L H) (Module.finBasis K H) a : L)
  | Sum.inr α => open Classical in if α ∈ posRoots b then rootDualVec H α else rootVec H (negRoot H α)
private lemma posNegVec_root_mem (b : (rootSystem H).Base) (α : H.root) : posNegVec H b (Sum.inr α) ∈ rootSpace H (α.1 : H → K) := by
  classical
  dsimp only [posNegVec]; split_ifs; · exact rootVec_mem H α
  · have h := rootDualVec_mem H (negRoot H α); rwa [show ((-((negRoot H α).1) : Weight K H L) : H → K) = (α.1 : H → K) by ext x; simp [negRoot]] at h
private lemma posNegDual_root_mem (b : (rootSystem H).Base) (α : H.root) : posNegDual H b (Sum.inr α) ∈ rootSpace H ((-α.1 : Weight K H L) : H → K) := by
  classical
  dsimp only [posNegDual]; split_ifs; · exact rootDualVec_mem H α
  · exact rootVec_mem H (negRoot H α)
private lemma posNeg_killingForm_dual (b : (rootSystem H).Base) [DecidableEq (Fin (Module.finrank K H) ⊕ H.root)] (i j : Fin (Module.finrank K H) ⊕ H.root) :
    killingForm K L (posNegVec H b i) (posNegDual H b j) = if i = j then 1 else 0 := by
  classical
  have hH : ∀ x : H, (x : L) ∈ rootSpace H (0 : H → K) := fun x => by rw [rootSpace_zero_eq]; exact x.2
  cases i with
  | inl a => cases j with
    | inl c => simp only [posNegVec, posNegDual, Sum.inl.injEq]; exact LinearMap.BilinForm.apply_dualBasis_right (traceForm_cartan_nondegenerate K L H) ⟨fun x y => traceForm_comm K H L x y⟩ (Module.finBasis K H) a c
    | inr β => simp only [posNegVec, reduceCtorEq, ↓reduceIte]; exact killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K L H (hH _) (posNegDual_root_mem H b β) (by rw [zero_add]; exact Weight.IsNonZero.neg (H.isNonZero_coe_root β))
  | inr α => cases j with
    | inl c => simp only [posNegDual, reduceCtorEq, ↓reduceIte]; exact killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K L H (posNegVec_root_mem H b α) (hH _) (by rw [add_zero]; exact H.isNonZero_coe_root α)
    | inr β =>
      by_cases hαβ : α = β
      · subst hαβ; simp only [posNegVec, posNegDual, ↓reduceIte]; split_ifs; · exact rootVec_killingForm_dual_self H α
        · rw [killingForm_symm]; exact rootVec_killingForm_dual_self H (negRoot H α)
      · rw [if_neg (by simpa using hαβ)]; exact killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K L H (posNegVec_root_mem H b α) (posNegDual_root_mem H b β) fun hsum => hαβ <| Subtype.ext <| by
          ext x; have hx := congrFun hsum x; simp only [Pi.add_apply, Weight.coe_neg, Pi.neg_apply, Pi.zero_apply] at hx; exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact hx)
private def posNegBasis (b : (rootSystem H).Base) : Module.Basis (Fin (Module.finrank K H) ⊕ H.root) K L :=
  Module.Basis.mk (v := posNegVec H b)
    (by
      classical
      rw [Fintype.linearIndependent_iff]; intro c hc j
      have h0 := congrArg (fun x => killingForm K L x (posNegDual H b j)) hc
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, map_zero, LinearMap.zero_apply,
        posNeg_killingForm_dual, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0; exact h0)
    (by
      classical
      rw [top_le_iff, eq_top_iff]; intro x hx_top; clear hx_top
      have hx : x ∈ ⨆ χ : H → K, rootSpace H χ := by rw [iSup_genWeightSpace_eq_top K H L]; trivial
      induction hx using LieSubmodule.iSup_induction' with
      | mem χ y hy =>
        by_cases hbot : rootSpace H χ = ⊥
        · rw [hbot] at hy; rw [hy]; exact Submodule.zero_mem _
        · let w : Weight K H L := ⟨χ, hbot⟩
          by_cases hw : w.IsZero
          · have hyH : y ∈ H := by have hχ0 : χ = 0 := hw; rw [hχ0, rootSpace_zero_eq] at hy; exact hy
            have hrepr : y = ∑ a, (Module.finBasis K H).repr ⟨y, hyH⟩ a • (Module.finBasis K H a : L) := by
              simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using congrArg Subtype.val ((Module.finBasis K H).sum_repr ⟨y, hyH⟩).symm
            rw [hrepr]; exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl a, rfl⟩)
          · let α : H.root := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
            have hne : posNegVec H b (Sum.inr α) ≠ 0 := fun h0 => by
              have h1 := posNeg_killingForm_dual H b (Sum.inr α) (Sum.inr α); rw [h0, map_zero, LinearMap.zero_apply, if_pos rfl] at h1; exact zero_ne_one h1
            obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' ⟨posNegVec H b (Sum.inr α), posNegVec_root_mem H b α⟩
              (fun h => hne (congrArg Subtype.val h))).mp (finrank_rootSpace_eq_one w hw) ⟨y, hy⟩
            have hyc : y = c • posNegVec H b (Sum.inr α) := (congrArg Subtype.val hc).symm
            rw [hyc]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr α, rfl⟩)
      | zero => exact Submodule.zero_mem _ | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂)

private lemma casimirEnd_eq_posRoots_decomp {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] (b : (rootSystem H).Base) :
    casimirEnd K L M =
      (∑ a : Fin (Module.finrank K H), toEnd K L M (Module.finBasis K H a : L) *
          toEnd K L M ((traceForm K H L).dualBasis (traceForm_cartan_nondegenerate K L H) (Module.finBasis K H) a : L)) +
      (∑ α ∈ posRoots b, toEnd K L M ((cartanEquivDual H).symm α.1.toLinear : L)) +
      (2 : K) • ∑ α ∈ posRoots b, toEnd K L M (rootDualVec H α) * toEnd K L M (rootVec H α) := by
  classical
  rw [casimirEnd_eq_sum_dual (M := M) (posNegBasis H b) (posNegDual H b) (fun i j => by simpa [posNegBasis] using posNeg_killingForm_dual H b i j), Fintype.sum_sum_type]
  have hH : ∑ a : Fin (Module.finrank K H), toEnd K L M (posNegBasis H b (Sum.inl a)) * toEnd K L M (posNegDual H b (Sum.inl a)) =
      ∑ a : Fin (Module.finrank K H), toEnd K L M (Module.finBasis K H a : L) *
        toEnd K L M ((traceForm K H L).dualBasis (traceForm_cartan_nondegenerate K L H) (Module.finBasis K H) a : L) :=
    Finset.sum_congr rfl fun _ _ => by simp [posNegBasis, posNegVec, posNegDual]
  rw [hH, add_assoc]; congr 1; rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ posRoots b)]
  have hpos : ∑ α ∈ Finset.univ.filter (· ∈ posRoots b), toEnd K L M (posNegBasis H b (Sum.inr α)) * toEnd K L M (posNegDual H b (Sum.inr α)) =
      ∑ α ∈ posRoots b, toEnd K L M (rootVec H α) * toEnd K L M (rootDualVec H α) := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]; exact Finset.sum_congr rfl fun α hα => by simp [posNegBasis, posNegVec, posNegDual, hα]
  have hneg : ∑ α ∈ Finset.univ.filter (· ∉ posRoots b), toEnd K L M (posNegBasis H b (Sum.inr α)) * toEnd K L M (posNegDual H b (Sum.inr α)) =
      ∑ α ∈ posRoots b, toEnd K L M (rootDualVec H α) * toEnd K L M (rootVec H α) := by
    refine Finset.sum_equiv ⟨negRoot H, negRoot H, negRoot_negRoot H, negRoot_negRoot H⟩ (fun α => ?_) fun α hα => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_posRoots]
      let _ := (rootSystem H).indexNeg; change ¬ b.IsPos α ↔ b.IsPos (negRoot H α); rw [negRoot_eq_indexNeg H α, Base.IsPos.neg_iff_not]
    · simp [posNegBasis, posNegVec, posNegDual, (Finset.mem_filter.mp hα).2]
  rw [hpos, hneg, ← Finset.sum_add_distrib, two_smul, ← add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_; ext m
  change ⁅rootVec H α, ⁅rootDualVec H α, m⁆⁆ + ⁅rootDualVec H α, ⁅rootVec H α, m⁆⁆ =
    ⁅((cartanEquivDual H).symm α.1.toLinear : L), m⁆ + ⁅rootDualVec H α, ⁅rootVec H α, m⁆⁆ + ⁅rootDualVec H α, ⁅rootVec H α, m⁆⁆
  rw [leibniz_lie, rootVec_lie_rootDualVec]

section WeightSpaceTrace
variable {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M] [LieRingModule L M] [LieModule K L M]

omit [CharZero K] [IsTriangularizable K H L] in
private lemma trace_cartan_comp (μ : Dual K H) (h₁ h₂ : H) :
    LinearMap.trace K (genWeightSpace M μ) (toEnd K H (genWeightSpace M μ) h₁ ∘ₗ toEnd K H (genWeightSpace M μ) h₂) =
      (μ h₁ * μ h₂) * (Module.finrank K (genWeightSpace M μ) : K) := by
  have hcomm : Commute (toEnd K H (genWeightSpace M μ) h₁) (toEnd K H (genWeightSpace M μ) h₂) := by
    ext ⟨m, hm⟩; change ⁅(h₁ : L), ⁅(h₂ : L), m⁆⁆ = ⁅(h₂ : L), ⁅(h₁ : L), m⁆⁆
    rw [leibniz_lie, show ⁅(h₁ : L), (h₂ : L)⁆ = 0 from congrArg Subtype.val (LieModule.IsTrivial.trivial h₁ h₂), zero_lie, zero_add]
  rw [LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent (μ h₂) hcomm (isNilpotent_toEnd_sub_algebraMap M μ h₂),
    trace_toEnd_genWeightSpace, nsmul_eq_mul]; ring
private def rootUp (α : H.root) (ν : Dual K H) : genWeightSpace M ν →ₗ[K] genWeightSpace M (ν + α.1.toLinear) where
  toFun m := ⟨⁅rootVec H α, m.1⁆, by
    have hmem := lie_mem_genWeightSpace_of_mem_genWeightSpace (rootVec_mem H α) m.2
    rwa [show ((α.1 : H → K) + (ν : H → K)) = ((ν + α.1.toLinear : Dual K H) : H → K) by ext h; simp [add_comm]] at hmem⟩
  map_add' _ _ := Subtype.ext (lie_add _ _ _); map_smul' _ _ := Subtype.ext (lie_smul _ _ _)
private def rootDown (α : H.root) (ν : Dual K H) : genWeightSpace M (ν + α.1.toLinear) →ₗ[K] genWeightSpace M ν where
  toFun m := ⟨⁅rootDualVec H α, m.1⁆, by
    have hmem := lie_mem_genWeightSpace_of_mem_genWeightSpace (rootDualVec_mem H α) m.2
    rwa [show (((-α.1 : Weight K H L) : H → K) + ((ν + α.1.toLinear : Dual K H) : H → K)) = (ν : H → K) by ext h; simp] at hmem⟩
  map_add' _ _ := Subtype.ext (lie_add _ _ _); map_smul' _ _ := Subtype.ext (lie_smul _ _ _)
private lemma trace_rootDown_comp_rootUp_eq_sum (α : H.root) (μ : Dual K H) {N : ℕ}
    (hbot : genWeightSpace M (μ + (N + 1) • α.1.toLinear) = ⊥) :
    LinearMap.trace K (genWeightSpace M μ) (rootDown H α μ ∘ₗ rootUp H α μ) =
      ∑ k ∈ Finset.Icc 1 N, killingDualForm H (μ + k • α.1.toLinear) α.1.toLinear *
        (Module.finrank K (genWeightSpace M (μ + k • α.1.toLinear)) : K) := by
  have hstep : ∀ ν : Dual K H, LinearMap.trace K (genWeightSpace M ν) (rootDown H α ν ∘ₗ rootUp H α ν) =
      killingDualForm H (ν + α.1.toLinear) α.1.toLinear * (Module.finrank K (genWeightSpace M (ν + α.1.toLinear)) : K) +
        LinearMap.trace K (genWeightSpace M (ν + α.1.toLinear)) (rootDown H α (ν + α.1.toLinear) ∘ₗ rootUp H α (ν + α.1.toLinear)) := fun ν => by
    rw [LinearMap.trace_comp_comm']
    have hcomp : rootUp H (M := M) α ν ∘ₗ rootDown H (M := M) α ν =
        toEnd K H (genWeightSpace M (ν + α.1.toLinear)) ((cartanEquivDual H).symm α.1.toLinear) + (rootDown H α (ν + α.1.toLinear) ∘ₗ rootUp H α (ν + α.1.toLinear)) := by
      ext ⟨m, hm⟩; change ⁅rootVec H α, ⁅rootDualVec H α, m⁆⁆ = ⁅((cartanEquivDual H).symm α.1.toLinear : L), m⁆ + ⁅rootDualVec H α, ⁅rootVec H α, m⁆⁆
      rw [leibniz_lie, rootVec_lie_rootDualVec]
    rw [hcomp, map_add, trace_toEnd_genWeightSpace, nsmul_eq_mul, mul_comm, killingDualForm_apply]
  have hiter : ∀ n : ℕ, LinearMap.trace K (genWeightSpace M μ) (rootDown H α μ ∘ₗ rootUp H α μ) =
      (∑ k ∈ Finset.Icc 1 n, killingDualForm H (μ + k • α.1.toLinear) α.1.toLinear * (Module.finrank K (genWeightSpace M (μ + k • α.1.toLinear)) : K)) +
      LinearMap.trace K (genWeightSpace M (μ + n • α.1.toLinear)) (rootDown H α (μ + n • α.1.toLinear) ∘ₗ rootUp H α (μ + n • α.1.toLinear)) := fun n => by
    induction n with
    | zero => rw [show μ + 0 • α.1.toLinear = μ by simp]; simp only [Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.sum_empty, zero_add]
    | succ n ih =>
      rw [ih, hstep (μ + n • α.1.toLinear), show μ + n • α.1.toLinear + α.1.toLinear = μ + (n + 1) • α.1.toLinear by rw [add_smul, one_smul, add_assoc],
        ← add_assoc, ← Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n))]
  rw [hiter N]
  have hzero : rootDown H (M := M) α (μ + N • α.1.toLinear) ∘ₗ rootUp H (M := M) α (μ + N • α.1.toLinear) = 0 := by
    ext ⟨m, hm⟩
    have hmem : ⁅rootVec H α, m⁆ ∈ genWeightSpace (R := K) (L := H) M ((μ + (N + 1) • α.1.toLinear : Dual K H) : H → K) := by
      have h := lie_mem_genWeightSpace_of_mem_genWeightSpace (rootVec_mem H α) hm
      rwa [show ((α.1 : H → K) + ((μ + N • α.1.toLinear : Dual K H) : H → K)) = ((μ + (N + 1) • α.1.toLinear : Dual K H) : H → K) by ext h; simp [add_smul]; ring] at h
    rw [hbot] at hmem; change ⁅rootDualVec H α, ⁅rootVec H α, m⁆⁆ = 0; rw [show ⁅rootVec H α, m⁆ = 0 from hmem, lie_zero]
  rw [hzero, map_zero, add_zero]
omit [CharZero K] [IsTriangularizable K H L] [FiniteDimensional K M] in
private lemma casimirEnd_mapsTo_genWeightSpace (μ : Dual K H) : ∀ m ∈ genWeightSpace M μ, casimirEnd K L M m ∈ genWeightSpace M μ := by
  intro m hm; rw [mem_genWeightSpace] at hm ⊢; intro h; obtain ⟨k, hk⟩ := hm h; refine ⟨k, ?_⟩
  have hpow : ∀ n : ℕ, ((toEnd K H M h - μ h • 1) ^ n) (casimirEnd K L M m) = casimirEnd K L M (((toEnd K H M h - μ h • 1) ^ n) m) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
      simp only [LinearMap.sub_apply, toEnd_apply_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul]
      exact congrArg (· - _) (casimirEnd_apply_lie (h : L) _)
  rw [hpow k, hk, map_zero]

/-- **Weight-Space Trace Formula for the Quadratic Casimir.** -/
theorem trace_casimirEnd_genWeightSpace (b : (rootSystem H).Base) (μ : Dual K H) {N : ℕ}
    (hcut : ∀ α ∈ posRoots b, genWeightSpace M (μ + (N + 1) • α.1.toLinear) = ⊥) :
    LinearMap.trace K (genWeightSpace M μ) ((casimirEnd K L M).restrict (casimirEnd_mapsTo_genWeightSpace H μ)) =
      (killingDualForm H (μ + weylRho b) (μ + weylRho b) - killingDualForm H (weylRho b) (weylRho b)) * (Module.finrank K (genWeightSpace M μ) : K) +
      2 * ∑ α ∈ posRoots b, ∑ k ∈ Finset.Icc 1 N, killingDualForm H (μ + k • α.1.toLinear) α.1.toLinear *
        (Module.finrank K (genWeightSpace M (μ + k • α.1.toLinear)) : K) := by
  let bH := Module.finBasis K H; let bHDual := (traceForm K H L).dualBasis (traceForm_cartan_nondegenerate K L H) bH
  have hres : (casimirEnd K L M).restrict (casimirEnd_mapsTo_genWeightSpace H μ) =
      (∑ a : Fin (Module.finrank K H), toEnd K H (genWeightSpace M μ) (bH a) ∘ₗ toEnd K H (genWeightSpace M μ) (bHDual a)) +
      (∑ α ∈ posRoots b, toEnd K H (genWeightSpace M μ) ((cartanEquivDual H).symm α.1.toLinear)) + (2 : K) • ∑ α ∈ posRoots b, rootDown H α μ ∘ₗ rootUp H α μ := by
    ext ⟨m, hm⟩; have happ := congrArg (fun f : Module.End K M => f m) (casimirEnd_eq_posRoots_decomp H b)
    have htoe : ∀ (h : H) (x : genWeightSpace M μ), ((toEnd K H (genWeightSpace M μ) h) x : M) = ⁅(h : L), x.1⁆ := fun _ _ => rfl
    simpa [bH, bHDual, rootUp, rootDown, htoe] using happ
  rw [hres, map_add, map_add, map_sum, map_sum, map_smul, map_sum, smul_eq_mul]
  have h1 : ∑ a : Fin (Module.finrank K H), LinearMap.trace K (genWeightSpace M μ)
      (toEnd K H (genWeightSpace M μ) (bH a) ∘ₗ toEnd K H (genWeightSpace M μ) (bHDual a)) = killingDualForm H μ μ * (Module.finrank K (genWeightSpace M μ) : K) := by
    simp_rw [trace_cartan_comp, ← Finset.sum_mul]; congr 1
    exact (killingDualForm_eq_sum_dual H bH bHDual (fun i j => LinearMap.BilinForm.apply_dualBasis_right
      (traceForm_cartan_nondegenerate K L H) ⟨fun x y => traceForm_comm K H L x y⟩ bH i j) μ μ).symm
  have h2 : ∑ α ∈ posRoots b, LinearMap.trace K (genWeightSpace M μ) (toEnd K H (genWeightSpace M μ) ((cartanEquivDual H).symm α.1.toLinear)) =
      2 * killingDualForm H (weylRho b) μ * (Module.finrank K (genWeightSpace M μ) : K) := by
    simp_rw [trace_toEnd_genWeightSpace, nsmul_eq_mul, mul_comm (Module.finrank K _ : K), ← Finset.sum_mul]; congr 1
    have h2rho : (2 : K) • weylRho b = ∑ α ∈ posRoots b, α.1.toLinear := by rw [weylRho, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]; rfl
    calc ∑ α ∈ posRoots b, μ ((cartanEquivDual H).symm α.1.toLinear)
        = ∑ α ∈ posRoots b, killingDualForm H α.1.toLinear μ := Finset.sum_congr rfl fun α _ => (killingDualForm_apply_root H α.1 μ).symm
      _ = killingDualForm H (∑ α ∈ posRoots b, α.1.toLinear) μ := by rw [map_sum, LinearMap.sum_apply]
      _ = 2 * killingDualForm H (weylRho b) μ := by rw [← h2rho, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have h3 : ∑ α ∈ posRoots b, LinearMap.trace K (genWeightSpace M μ) (rootDown H α μ ∘ₗ rootUp H α μ) =
      ∑ α ∈ posRoots b, ∑ k ∈ Finset.Icc 1 N, killingDualForm H (μ + k • α.1.toLinear) α.1.toLinear * (Module.finrank K (genWeightSpace M (μ + k • α.1.toLinear)) : K) :=
    Finset.sum_congr rfl fun α hα => trace_rootDown_comp_rootUp_eq_sum H α μ (hcut α hα)
  rw [h1, h2, h3, show killingDualForm H (μ + weylRho b) (μ + weylRho b) - killingDualForm H (weylRho b) (weylRho b) =
    killingDualForm H μ μ + 2 * killingDualForm H (weylRho b) μ by simp only [map_add, LinearMap.add_apply]; rw [killingDualForm_symm H μ (weylRho b)]; ring]; ring

/-- **Freudenthal's Multiplicity Formula:** for every finite-dimensional irreducible `L`-module `M`
with highest-weight vector `v` of weight `lam`, every weight `μ`, and every cutoff `N` above the
`μ + k • α` weights (`α ∈ Φ⁺`),
`(B(λ + ρ, λ + ρ) - B(μ + ρ, μ + ρ)) · dim(M_μ) = 2 ∑_{α ∈ Φ⁺} ∑_{k=1}^N B(μ + kα, α) · dim(M_{μ + kα})`. -/
theorem freudenthal_multiplicity_formula [LieModule.IsIrreducible K L M] (b : (rootSystem H).Base)
    {v : M} {lam : Dual K H} (hv : IsHighestWeightVector b v lam) (μ : Dual K H) {N : ℕ}
    (hcut : ∀ α ∈ posRoots b, genWeightSpace M (μ + (N + 1) • α.1.toLinear) = ⊥) :
    (killingDualForm H (lam + weylRho b) (lam + weylRho b) - killingDualForm H (μ + weylRho b) (μ + weylRho b)) *
      (Module.finrank K (genWeightSpace M μ) : K) =
    2 * ∑ α ∈ posRoots b, ∑ k ∈ Finset.Icc 1 N, killingDualForm H (μ + k • α.1.toLinear) α.1.toLinear *
      (Module.finrank K (genWeightSpace M (μ + k • α.1.toLinear)) : K) := by
  set c : K := killingDualForm H (lam + weylRho b) (lam + weylRho b) - killingDualForm H (weylRho b) (weylRho b)
  have hcas : (casimirEnd K L M).restrict (casimirEnd_mapsTo_genWeightSpace H μ) = c • LinearMap.id := by
    ext ⟨m, hm⟩; exact casimirEnd_eq_eigenvalue_on_irred H b lam hv.ne_zero hv.lie_cartan (fun α hα x hx => hv.lie_pos_root α (mem_posRoots.mp hα) x hx) m
  have htr : LinearMap.trace K (genWeightSpace M μ) ((casimirEnd K L M).restrict (casimirEnd_mapsTo_genWeightSpace H μ)) = c * (Module.finrank K (genWeightSpace M μ) : K) := by
    rw [hcas, map_smul, LinearMap.trace_id, smul_eq_mul]
  have hmain := trace_casimirEnd_genWeightSpace H b μ hcut; rw [htr] at hmain; linear_combination hmain
end WeightSpaceTrace
end FreudenthalFormula

/-! ### 2. Diagonal Casimir Operators and Kac–Freudenthal Casimir-Product Identity -/

section KacFreudenthalOperator
section BilinearOperators
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

private def diagOp (φ : M → K) : AddMonoidAlgebra K M →ₗ[K] AddMonoidAlgebra K M where
  toFun f := AddMonoidAlgebra.ofCoeff (f.coeff.sum fun μ c => Finsupp.single μ (φ μ * c))
  map_add' f g := by rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ => by rw [mul_zero, Finsupp.single_zero]) (fun _ _ _ => by rw [mul_add, Finsupp.single_add])]; rfl
  map_smul' r f := by
    classical
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.sum_smul_index' (fun _ => by rw [mul_zero, Finsupp.single_zero])]
    ext μ; simp only [RingHom.id_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul, Finset.mul_sum, Finsupp.sum]
    exact Finset.sum_congr rfl fun ν _ => by simp only [Finsupp.single_apply]; split_ifs <;> ring
omit [AddCommGroup M] [Module K M] in
private lemma diagOp_single (φ : M → K) (μ : M) (c : K) : diagOp φ (AddMonoidAlgebra.single μ c) = AddMonoidAlgebra.single μ (φ μ * c) := by ext ν; simp [diagOp]
omit [Module K M] in
private lemma diagOp_coeff (φ : M → K) (f : AddMonoidAlgebra K M) (μ : M) : (diagOp φ f).coeff μ = φ μ * f.coeff μ := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih₁, ih₂, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]
  | single ν c =>
    rw [diagOp_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : ν = μ <;> simp [h]

variable (B : LinearMap.BilinForm K M)
/-- Diagonal Casimir-norm operator sending `e^μ ↦ B(μ, μ) e^μ` on `AddMonoidAlgebra K M`. -/
def normOp : AddMonoidAlgebra K M →ₗ[K] AddMonoidAlgebra K M := diagOp (fun μ => B μ μ)
@[simp] lemma normOp_single (μ : M) (c : K) : normOp B (AddMonoidAlgebra.single μ c) = AddMonoidAlgebra.single μ (B μ μ * c) := diagOp_single _ μ c
@[simp] lemma normOp_coeff (f : AddMonoidAlgebra K M) (μ : M) : (normOp B f).coeff μ = B μ μ * f.coeff μ := diagOp_coeff _ f μ
/-- Directional derivative operator sending `e^μ ↦ B(v, μ) e^μ` on `AddMonoidAlgebra K M`. -/
def dirDeriv (v : M) : AddMonoidAlgebra K M →ₗ[K] AddMonoidAlgebra K M := diagOp (fun μ => B v μ)
@[simp] lemma dirDeriv_single (v μ : M) (c : K) : dirDeriv B v (AddMonoidAlgebra.single μ c) = AddMonoidAlgebra.single μ (B v μ * c) := diagOp_single _ μ c
@[simp] lemma dirDeriv_coeff (v : M) (f : AddMonoidAlgebra K M) (μ : M) : (dirDeriv B v f).coeff μ = B v μ * f.coeff μ := diagOp_coeff _ f μ
/-- Bilinear gradient-pairing bi-derivation `(f, g) ↦ (1/2) (normOp B (f*g) - normOp B f * g - f * normOp B g)`. -/
def gradDot (f g : AddMonoidAlgebra K M) : AddMonoidAlgebra K M := (2 : K)⁻¹ • (normOp B (f * g) - normOp B f * g - f * normOp B g)
lemma normOp_mul [CharZero K] (f g : AddMonoidAlgebra K M) : normOp B (f * g) = normOp B f * g + f * normOp B g + (2 : K) • gradDot B f g := by rw [gradDot, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]; abel
private lemma gradDot_add_left (f₁ f₂ g : AddMonoidAlgebra K M) : gradDot B (f₁ + f₂) g = gradDot B f₁ g + gradDot B f₂ g := by simp only [gradDot, add_mul, map_add, ← smul_add]; congr 1; abel
private lemma gradDot_add_right (f g₁ g₂ : AddMonoidAlgebra K M) : gradDot B f (g₁ + g₂) = gradDot B f g₁ + gradDot B f g₂ := by simp only [gradDot, mul_add, map_add, ← smul_add]; congr 1; abel
lemma gradDot_single [CharZero K] (hB : LinearMap.IsSymm B) (x y : M) (a b : K) : gradDot B (AddMonoidAlgebra.single x a) (AddMonoidAlgebra.single y b) = AddMonoidAlgebra.single (x + y) (B x y * (a * b)) := by
  simp only [gradDot, AddMonoidAlgebra.single_mul_single, normOp_single, ← AddMonoidAlgebra.single_sub, AddMonoidAlgebra.smul_single, smul_eq_mul]
  congr 1; have hsym : B y x = B x y := by simpa using hB.eq y x
  simp only [map_add, LinearMap.add_apply]; rw [hsym]; field_simp; ring
lemma gradDot_single_left [CharZero K] (hB : LinearMap.IsSymm B) (v : M) (g : AddMonoidAlgebra K M) : gradDot B (AddMonoidAlgebra.single v 1) g = AddMonoidAlgebra.single v 1 * dirDeriv B v g := by
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simp [gradDot] | add _ _ ih₁ ih₂ => rw [gradDot_add_right, map_add, mul_add, ih₁, ih₂]
  | single y b => rw [gradDot_single B hB, dirDeriv_single, AddMonoidAlgebra.single_mul_single, one_mul, one_mul]
lemma gradDot_one_sub_single_neg [CharZero K] (hB : LinearMap.IsSymm B) (v : M) (g : AddMonoidAlgebra K M) : gradDot B (1 - AddMonoidAlgebra.single (-v) 1) g = AddMonoidAlgebra.single (-v) 1 * dirDeriv B v g := by
  have hsub : gradDot B (1 - AddMonoidAlgebra.single (-v) 1) g = gradDot B 1 g - gradDot B (AddMonoidAlgebra.single (-v) 1) g := by simp only [gradDot, sub_mul, map_sub, ← smul_sub]; congr 1; abel
  have h1 : gradDot B (1 : AddMonoidAlgebra K M) g = 0 := by rw [show (1 : AddMonoidAlgebra K M) = AddMonoidAlgebra.single 0 1 from rfl, gradDot_single_left B hB, show dirDeriv B 0 g = 0 by ext μ; simp, mul_zero]
  rw [hsub, h1, zero_sub, gradDot_single_left B hB, show dirDeriv B (-v) g = -dirDeriv B v g by ext μ; simp [AddMonoidAlgebra.coeff_neg], mul_neg, neg_neg]
lemma gradDot_mul_left [CharZero K] (hB : LinearMap.IsSymm B) (f₁ f₂ g : AddMonoidAlgebra K M) :
    gradDot B (f₁ * f₂) g = f₁ * gradDot B f₂ g + f₂ * gradDot B f₁ g := by
  induction f₁ using AddMonoidAlgebra.induction_linear with
  | zero => simp [gradDot] | add _ _ iha ihb => rw [add_mul, gradDot_add_left, iha, ihb, add_mul, gradDot_add_left, mul_add]; abel
  | single x a =>
    induction f₂ using AddMonoidAlgebra.induction_linear with
    | zero => simp [gradDot] | add _ _ ihc ihd => rw [mul_add, gradDot_add_left, ihc, ihd, gradDot_add_left, mul_add, add_mul]; abel
    | single y b =>
      induction g using AddMonoidAlgebra.induction_linear with
      | zero => simp [gradDot] | add _ _ ihu ihv => rw [gradDot_add_right, ihu, ihv, gradDot_add_right, gradDot_add_right, mul_add, mul_add]; abel
      | single z c =>
        simp only [AddMonoidAlgebra.single_mul_single, gradDot_single B hB, map_add, LinearMap.add_apply]
        rw [show x + (y + z) = x + y + z by abel, show y + (x + z) = x + y + z by abel, ← AddMonoidAlgebra.single_add]; congr 1; ring
lemma gradDot_finset_prod_left [CharZero K] (hB : LinearMap.IsSymm B) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → AddMonoidAlgebra K M) (g : AddMonoidAlgebra K M) :
    gradDot B (∏ i ∈ s, f i) g = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * gradDot B (f i) g := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, show (1 : AddMonoidAlgebra K M) = AddMonoidAlgebra.single 0 1 from rfl,
      gradDot_single_left B hB, show dirDeriv B 0 g = 0 by ext μ; simp, mul_zero]
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, gradDot_mul_left B hB, ih, Finset.mul_sum, Finset.sum_insert ha, Finset.erase_insert ha, add_comm]
    congr 1; refine Finset.sum_congr rfl fun i hi => ?_
    have hne : a ≠ i := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h)), mul_assoc]
end BilinearOperators

private lemma one_sub_mul_sum_pow {R : Type*} [CommRing R] (x : R) (N : ℕ) :
    (1 - x) * ∑ k ∈ Finset.Icc 1 N, x ^ k = x - x ^ (N + 1) := by
  induction N with | zero => simp | succ N ih => rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N)), mul_add, ih]; ring
private lemma single_pow_eq {K M : Type*} [Field K] [AddCommGroup M] (r : M) (k : ℕ) :
    (AddMonoidAlgebra.single r (1 : K)) ^ k = AddMonoidAlgebra.single (k • r) (1 : K) := by
  induction k with | zero => simp [AddMonoidAlgebra.one_def] | succ k ih => rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul, succ_nsmul]
private lemma coeff_single_mul_apply_field {K M : Type*} [Field K] [AddCommGroup M] (a : M) (r : K) (f : AddMonoidAlgebra K M) (m : M) :
    (AddMonoidAlgebra.single a r * f).coeff m = r * f.coeff (m - a) := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => rw [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih₁, ih₂, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]
  | single b s =>
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    have hiff : a + b = m ↔ b = m - a := ⟨eq_sub_of_add_eq', fun h => by rw [h, add_sub_cancel]⟩; split_ifs <;> simp_all
private lemma coeff_mul_eq_sum_support {K M : Type*} [Field K] [AddCommGroup M] (f g : AddMonoidAlgebra K M) (μ : M) :
    (f * g).coeff μ = ∑ δ ∈ f.coeff.support, f.coeff δ * g.coeff (μ - δ) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  rw [Finsupp.sum, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun δ _ => coeff_single_mul_apply_field δ (f.coeff δ) g μ
private lemma exists_nat_nsmul_not_mem {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M] (T : Finset M) {r : M} (hr : r ≠ 0) :
    ∃ N : ℕ, ∀ k : ℕ, N < k → k • r ∉ T := by
  classical
  let f : M → ℕ := fun t => if h : ∃ k : ℕ, k • r = t then h.choose else 0
  refine ⟨T.sup f, fun k hk hmem => ?_⟩
  have hex : ∃ m : ℕ, m • r = k • r := ⟨k, rfl⟩
  have heq : hex.choose = k := Nat.cast_injective <| smul_left_injective K hr <| by simpa [Nat.cast_smul_eq_nsmul] using hex.choose_spec
  have hle : f (k • r) ≤ T.sup f := Finset.le_sup (f := f) hmem; have hfk : f (k • r) = k := by simp only [f, dif_pos hex, heq]
  omega

/-- Cast homomorphism `AddMonoidAlgebra ℤ M →+* AddMonoidAlgebra K M`. -/
def toCoeffField (K M : Type*) [Field K] [AddCommGroup M] : AddMonoidAlgebra ℤ M →+* AddMonoidAlgebra K M :=
  AddMonoidAlgebra.mapRingHom M (Int.castRingHom K)
@[simp] lemma toCoeffField_coeff {K M : Type*} [Field K] [AddCommGroup M] (f : AddMonoidAlgebra ℤ M) (μ : M) :
    (toCoeffField K M f).coeff μ = (f.coeff μ : K) := by simp [toCoeffField, AddMonoidAlgebra.coeff_mapRingHom]
@[simp] lemma toCoeffField_single {K M : Type*} [Field K] [AddCommGroup M] (μ : M) (r : ℤ) :
    toCoeffField K M (AddMonoidAlgebra.single μ r) = AddMonoidAlgebra.single μ (r : K) := by simp [toCoeffField, AddMonoidAlgebra.mapRingHom_single]
/-- Freudenthal's recursive multiplicity relation for a formal character `χ` at highest weight `lam`. -/
def SatisfiesFreudenthal {ι K M N : Type*} [Fintype ι] [Field K] [CharZero K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {P : RootPairing ι K M N} (b : P.Base) (B : LinearMap.BilinForm K M) (lam : M) (χ : AddMonoidAlgebra K M) : Prop :=
  ∀ ν : M, ∀ N : ℕ, (∀ α ∈ posRoots b, ∀ k : ℕ, N < k → χ.coeff (ν + k • P.root α) = 0) →
    (B (lam + weylRho b) (lam + weylRho b) - B (ν + weylRho b) (ν + weylRho b)) * χ.coeff ν =
      2 * ∑ α ∈ posRoots b, ∑ k ∈ Finset.Icc 1 N, B (ν + k • P.root α) (P.root α) * χ.coeff (ν + k • P.root α)

/-- **Kac–Freudenthal Casimir-Product Identity (Abstract Form):** over any char-zero field `K`,
`normOp B (Δ_K * χ) = B(lam + ρ, lam + ρ) • (Δ_K * χ)`. -/
theorem normOp_mul_weylDenom_eq_of_norm {ι K M N : Type*} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {P : RootPairing ι K M N} (b : P.Base)
    (B : LinearMap.BilinForm K M) (hB : LinearMap.IsSymm B) (lam : M) (χ : AddMonoidAlgebra K M)
    (hΔ_norm : normOp B (toCoeffField K M (weylDenom P b)) = B (weylRho b) (weylRho b) • toCoeffField K M (weylDenom P b))
    (hfreud : SatisfiesFreudenthal b B lam χ) :
    normOp B (toCoeffField K M (weylDenom P b) * χ) = B (lam + weylRho b) (lam + weylRho b) • (toCoeffField K M (weylDenom P b) * χ) := by
  classical
  have hsym : ∀ x y : M, B x y = B y x := fun x y => by simpa using hB.eq x y
  set ΔK : AddMonoidAlgebra K M := toCoeffField K M (weylDenom P b)
  set D : AddMonoidAlgebra K M := ∏ α ∈ posRoots b, (1 - AddMonoidAlgebra.single (-P.root α) (1 : K))
  set D_erase : ι → AddMonoidAlgebra K M := fun α => ∏ β ∈ (posRoots b).erase α, (1 - AddMonoidAlgebra.single (-P.root β) (1 : K))
  have hΔK_eq : ΔK = AddMonoidAlgebra.single (weylRho b) (1 : K) * D := by simp [ΔK, D, weylDenom, map_mul, map_prod, map_sub, map_one]
  have hΔK_factor : ∀ α ∈ posRoots b, AddMonoidAlgebra.single (weylRho b) (1 : K) * D_erase α * (1 - AddMonoidAlgebra.single (-P.root α) (1 : K)) = ΔK :=
    fun α hα => by rw [hΔK_eq, mul_assoc]; congr 1; exact Finset.prod_erase_mul (posRoots b) _ hα
  have hgradΔ : gradDot B ΔK χ = ΔK * dirDeriv B (weylRho b) χ + ∑ α ∈ posRoots b,
      AddMonoidAlgebra.single (weylRho b) (1 : K) * D_erase α * (AddMonoidAlgebra.single (-P.root α) (1 : K) * dirDeriv B (P.root α) χ) := by
    rw [hΔK_eq, gradDot_mul_left B hB, gradDot_single_left B hB, gradDot_finset_prod_left B hB, Finset.mul_sum, add_comm]
    congr 1; · rw [← mul_assoc, mul_comm D]
    · exact Finset.sum_congr rfl fun α _ => by rw [gradDot_one_sub_single_neg B hB, mul_assoc]
  ext μ; rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  let T₁ : Finset M := (ΔK.coeff.support ×ˢ χ.coeff.support).image fun p => p.2 - (μ - p.1)
  let T₂ : ι → Finset M := fun α => ((AddMonoidAlgebra.single (weylRho b) (1 : K) * D_erase α).coeff.support ×ˢ (dirDeriv B (P.root α) χ).coeff.support).image fun p => p.1 + p.2 - μ
  have hexN : ∀ α : ι, ∃ N : ℕ, ∀ k : ℕ, N < k → k • P.root α ∉ T₁ ∪ T₂ α := fun α => exists_nat_nsmul_not_mem (K := K) (T₁ ∪ T₂ α) (P.ne_zero α)
  let N : ℕ := (posRoots b).sup fun α => (hexN α).choose
  have hN_spec : ∀ α ∈ posRoots b, ∀ k : ℕ, N < k → k • P.root α ∉ T₁ ∪ T₂ α := fun α hα k hk =>
    (hexN α).choose_spec k (lt_of_le_of_lt (Finset.le_sup (f := fun α => (hexN α).choose) hα) hk)
  let F : ι → AddMonoidAlgebra K M := fun α => (∑ k ∈ Finset.Icc (1 : ℕ) N, AddMonoidAlgebra.single (-(k • P.root α)) (1 : K)) * dirDeriv B (P.root α) χ
  let R : AddMonoidAlgebra K M := ∑ α ∈ posRoots b, AddMonoidAlgebra.single (weylRho b) (1 : K) * D_erase α * (AddMonoidAlgebra.single (-((N + 1) • P.root α)) (1 : K) * dirDeriv B (P.root α) χ)
  let S : AddMonoidAlgebra K M := B (weylRho b) (weylRho b) • χ + normOp B χ + (2 : K) • dirDeriv B (weylRho b) χ + (2 : K) • ∑ α ∈ posRoots b, F α
  have hdecomp : normOp B (ΔK * χ) = ΔK * S + (2 : K) • R := by
    have hgrad_tele : gradDot B ΔK χ = ΔK * dirDeriv B (weylRho b) χ + ΔK * (∑ α ∈ posRoots b, F α) + R := by
      rw [hgradΔ, Finset.mul_sum, add_assoc]; congr 1; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α hα => ?_
      have htele : (1 - AddMonoidAlgebra.single (-P.root α) (1 : K)) * (∑ k ∈ Finset.Icc (1 : ℕ) N, AddMonoidAlgebra.single (-(k • P.root α)) (1 : K)) =
          AddMonoidAlgebra.single (-P.root α) (1 : K) - AddMonoidAlgebra.single (-((N + 1) • P.root α)) (1 : K) := by
        have h := one_sub_mul_sum_pow (AddMonoidAlgebra.single (-P.root α) (1 : K)) N; simp_rw [single_pow_eq, smul_neg] at h; exact h
      rw [← hΔK_factor α hα, show (AddMonoidAlgebra.single (weylRho b) (1 : K) * D_erase α * (1 - AddMonoidAlgebra.single (-P.root α) (1 : K))) * F α =
        AddMonoidAlgebra.single (weylRho b) (1 : K) * D_erase α * (((1 - AddMonoidAlgebra.single (-P.root α) (1 : K)) *
          ∑ k ∈ Finset.Icc (1 : ℕ) N, AddMonoidAlgebra.single (-(k • P.root α)) (1 : K)) * dirDeriv B (P.root α) χ) by dsimp only [F]; ring, htele, sub_mul, mul_sub, sub_add_cancel]
    rw [normOp_mul, hΔ_norm, hgrad_tele]; dsimp only [S]; simp only [mul_add, smul_add, smul_mul_assoc, mul_smul_comm]; abel
  have hRμ : R.coeff μ = 0 := by
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]; refine Finset.sum_eq_zero fun α hα => ?_; by_contra hne
    obtain ⟨γ, hγ, z, hz, hγz⟩ := Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ (Finsupp.mem_support_iff.mpr hne))
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp (AddMonoidAlgebra.support_coeff_single_mul_subset _ (1 : K) (-((N + 1) • P.root α)) hz)
    exact hN_spec α hα (N + 1) (Nat.lt_succ_self N) (Finset.mem_union_right _ <| Finset.mem_image.mpr ⟨(γ, ν), Finset.mem_product.mpr ⟨hγ, hν⟩, by dsimp only; rw [← hγz]; abel⟩)
  have hF_coeff : ∀ (α : ι) (ν : M), (F α).coeff ν = ∑ k ∈ Finset.Icc 1 N, B (ν + k • P.root α) (P.root α) * χ.coeff (ν + k • P.root α) := fun α ν => by
    simp only [F, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [coeff_single_mul_apply_field, one_mul, sub_neg_eq_add, dirDeriv_coeff, hsym]
  have hS_coeff : ∀ δ ∈ ΔK.coeff.support, S.coeff (μ - δ) = B (lam + weylRho b) (lam + weylRho b) * χ.coeff (μ - δ) := fun δ hδ => by
    have hcut : ∀ α ∈ posRoots b, ∀ k : ℕ, N < k → χ.coeff ((μ - δ) + k • P.root α) = 0 := fun α hα k hk => by
      by_contra hne; exact hN_spec α hα k hk (Finset.mem_union_left _ <| Finset.mem_image.mpr ⟨(δ, (μ - δ) + k • P.root α), Finset.mem_product.mpr ⟨hδ, Finsupp.mem_support_iff.mpr hne⟩, by dsimp only; abel⟩)
    have hf := hfreud (μ - δ) N hcut
    simp only [S, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_sum, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul, normOp_coeff, dirDeriv_coeff, hF_coeff]
    have hshift : B (μ - δ + weylRho b) (μ - δ + weylRho b) = B (weylRho b) (weylRho b) + B (μ - δ) (μ - δ) + 2 * B (weylRho b) (μ - δ) := by
      simp only [map_add, LinearMap.add_apply]; rw [hsym (μ - δ) (weylRho b)]; ring
    rw [hshift] at hf; linear_combination -hf
  rw [hdecomp, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_smul, Finsupp.add_apply, Finsupp.smul_apply,
    smul_eq_mul, hRμ, mul_zero, add_zero, coeff_mul_eq_sum_support, coeff_mul_eq_sum_support, Finset.mul_sum]
  exact Finset.sum_congr rfl fun δ hδ => by rw [hS_coeff δ hδ]; ring

section OrderedKacFreudenthal
variable {ι K M N : Type*} [Fintype ι] [DecidableEq ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup M] [Module K M] [Module.Finite K M] [AddCommGroup N] [Module K N]
  {P : RootPairing ι K M N} [P.IsCrystallographic] [P.IsReduced]

/-- Over an ordered field, every weight in `weylDenom P b` has the same `B`-norm as `weylRho b`. -/
theorem normOp_weylDenom_eq (b : P.Base) (B : P.InvariantForm) :
    normOp B.form (toCoeffField K M (weylDenom P b)) = B.form (weylRho b) (weylRho b) • toCoeffField K M (weylDenom P b) := by
  have : Finite P.weylGroup := finite_weylGroup (P := P); let _ : Fintype P.weylGroup := Fintype.ofFinite P.weylGroup
  rw [weylDenom_eq_weylAlt_weylRho b]; unfold weylAlt; rw [map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_zsmul, map_zsmul, toCoeffField_single, Int.cast_one, normOp_single, invariantForm_weylGroup_apply B w (weylRho b) (weylRho b),
    mul_one, show B.form (weylRho b) (weylRho b) = B.form (weylRho b) (weylRho b) • (1 : K) by simp, ← AddMonoidAlgebra.smul_single, smul_comm]; simp
/-- **Kac–Freudenthal Casimir-Product Identity:** `normOp B (Δ · χ) = B(lam + ρ, lam + ρ) • (Δ · χ)`. -/
theorem casimir_mul_weylDenom_eq (b : P.Base) (B : P.InvariantForm) (lam : M) (χ : AddMonoidAlgebra ℤ M)
    (hfreud : SatisfiesFreudenthal b B.form lam (toCoeffField K M χ)) :
    normOp B.form (toCoeffField K M (weylDenom P b * χ)) = B.form (lam + weylRho b) (lam + weylRho b) • toCoeffField K M (weylDenom P b * χ) := by
  rw [map_mul]; exact normOp_mul_weylDenom_eq_of_norm b B.form B.symm lam (toCoeffField K M χ) (normOp_weylDenom_eq b B) hfreud
/-- Every weight in the support of `weylDenom P b * χ` has `B`-norm equal to `B(lam + ρ, lam + ρ)`. -/
theorem mem_support_mul_weylDenom_norm_eq (b : P.Base) (B : P.InvariantForm) (lam : M) (χ : AddMonoidAlgebra ℤ M)
    (hfreud : SatisfiesFreudenthal b B.form lam (toCoeffField K M χ)) {μ : M} (hμ : μ ∈ (weylDenom P b * χ).coeff.support) :
    B.form μ μ = B.form (lam + weylRho b) (lam + weylRho b) := by
  have h := congrArg (fun f : AddMonoidAlgebra K M => f.coeff μ) (casimir_mul_weylDenom_eq b B lam χ hfreud)
  simp only [normOp_coeff, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, toCoeffField_coeff] at h
  exact mul_right_cancel₀ (Int.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp hμ)) h
end OrderedKacFreudenthal
end KacFreudenthalOperator

/-! ### 3. The General All-Rank Weyl Character Formula -/

section GeneralWeylCharacterFormula
variable {K L M : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [IsKilling K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L] (b : (rootSystem H).Base)
  [AddCommGroup M] [Module K M] [FiniteDimensional K M] [LieRingModule L M] [LieModule K L M] [LieModule.IsIrreducible K L M]

private lemma closure_subset_nonnegSimpleCone {d : Dual K H} (h : d ∈ AddSubmonoid.closure ((rootSystem H).root '' b.support)) : d ∈ NonnegSimpleCone b := by
  induction h using AddSubmonoid.closure_induction with
  | mem x hx => obtain ⟨i, hi, rfl⟩ := hx; exact root_mem_nonnegSimpleCone (support_subset_posRoots b hi)
  | zero => exact zero_mem_nonnegSimpleCone b
  | add _ _ _ _ hx hy => exact add_mem_nonnegSimpleCone hx hy

/-- **Kac–Freudenthal Casimir-Product Identity for Irreducible Representations:**
`normOp (killingDualForm H) (Δ · ch(M)) = B(λ + ρ, λ + ρ) • (Δ · ch(M))`. -/
theorem casimir_mul_weylDenom_formalChar {v : M} {lam : Dual K H} (hv : IsHighestWeightVector b v lam) :
    normOp (killingDualForm H) (toCoeffField K (Dual K H) (weylDenom (rootSystem H) b * formalChar H M)) =
      killingDualForm H (lam + weylRho b) (lam + weylRho b) • toCoeffField K (Dual K H) (weylDenom (rootSystem H) b * formalChar H M) := by
  classical
  refine casimir_mul_weylDenom_eq b (killingInvariantForm H) lam (formalChar H M) fun ν N hcut => ?_
  have hbot : ∀ α ∈ posRoots b, genWeightSpace M (ν + (N + 1) • α.1.toLinear) = ⊥ := fun α hα => by
    by_contra hne; exact Finsupp.mem_support_iff.mp ((formalChar_support_iff H M _).mpr hne)
      (Int.cast_eq_zero.mp (by simpa only [toCoeffField_coeff, IsKilling.rootSystem_root_apply] using hcut α hα (N + 1) (Nat.lt_succ_self N)))
  simpa only [toCoeffField_coeff, formalChar_apply, Int.cast_natCast, killingInvariantForm, IsKilling.rootSystem_root_apply] using
    freudenthal_multiplicity_formula H b hv ν hbot

/-- **General All-Rank Weyl Character Formula:** for every finite-dimensional irreducible
representation `M` of a split semisimple `[LieAlgebra.IsKilling K L]` Lie algebra over an ordered
field `K`, with highest-weight vector `v` of weight `lam`,
`A(ρ) · formalChar H M = A(lam + ρ)` and `Δ · formalChar H M = A(lam + ρ)`. -/
theorem general_weyl_character_formula [Fintype (rootSystem H).weylGroup] {v : M} {lam : Dual K H} (hv : IsHighestWeightVector b v lam) :
    weylAlt (rootSystem H) (weylRho b) * formalChar H M = weylAlt (rootSystem H) (lam + weylRho b) ∧
      weylDenom (rootSystem H) b * formalChar H M = weylAlt (rootSystem H) (lam + weylRho b) := by
  classical
  have hB : ∀ i ∈ b.support, 0 < (killingInvariantForm H).form ((rootSystem H).root i) ((rootSystem H).root i) := fun i _ => killingDualForm_pos_root H i
  have hlam : IsDominant b lam := fun i hi => by
    obtain ⟨n, hn⟩ := hv.exists_nat_apply_coroot b (b.isPos_of_mem_support hi); change 0 ≤ lam (coroot i.1); rw [hn]; exact Nat.cast_nonneg n
  have hnorm : ∀ μ ∈ (weylAlt (rootSystem H) (weylRho b) * formalChar H M).coeff.support, IsStrictlyDominant b μ →
      (killingInvariantForm H).form μ μ = (killingInvariantForm H).form (lam + weylRho b) (lam + weylRho b) := by
    intro μ hμ _; rw [← weylDenom_eq_weylAlt_weylRho b] at hμ
    have h := congrArg (fun f : AddMonoidAlgebra K (Dual K H) => f.coeff μ) (casimir_mul_weylDenom_formalChar b hv)
    simp only [normOp_coeff, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, toCoeffField_coeff] at h
    exact mul_right_cancel₀ (Int.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp hμ)) h
  exact weyl_character_formula_of_invariantForm (killingInvariantForm H) hB hlam (fun w => formalChar_weylGroup_invariant H w)
    (formalChar_highestWeight_coeff_eq_one b hv) (fun ν hν => closure_subset_nonnegSimpleCone b (formalChar_support_le_highestWeight b hv ν hν)) hnorm
end GeneralWeylCharacterFormula

/-! ### 4. Concrete Non-Vacuity Check on `sl₂(ℚ)` -/

section ConcreteSL2Check
private instance : Nontrivial (TrivialLieModule ℚ (SpecialLinear.sl (Fin 2) ℚ) ℚ) :=
  (TrivialLieModule.equiv ℚ (SpecialLinear.sl (Fin 2) ℚ) ℚ).symm.injective.nontrivial
private instance : LieModule.IsIrreducible ℚ (SpecialLinear.sl (Fin 2) ℚ) (TrivialLieModule ℚ (SpecialLinear.sl (Fin 2) ℚ) ℚ) := by
  refine LieModule.IsIrreducible.mk fun N hN => ?_; rw [eq_top_iff]; intro w _
  obtain ⟨v, hvN, hv0⟩ : ∃ v ∈ N, v ≠ 0 := by by_contra! hall; exact hN (eq_bot_iff.mpr fun v hv => hall v hv)
  let e := TrivialLieModule.equiv ℚ (SpecialLinear.sl (Fin 2) ℚ) ℚ
  have hv_ne : e v ≠ 0 := fun h => hv0 (e.injective (by simpa [e] using h))
  have hw : w = (e w * (e v)⁻¹) • v := e.injective <| by rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv_ne, mul_one]
  rw [hw]; exact N.smul_mem _ hvN

/-- Non-vacuity check: `general_weyl_character_formula` applies directly to the 1-dimensional
trivial irreducible representation of `sl₂(ℚ)`. -/
theorem sl2_rat_trivial_weyl_character_formula :
    letI : Finite (rootSystem (sl2CartanLie ℚ)).weylGroup := finite_weylGroup (P := rootSystem (sl2CartanLie ℚ))
    letI : Fintype (rootSystem (sl2CartanLie ℚ)).weylGroup := Fintype.ofFinite (rootSystem (sl2CartanLie ℚ)).weylGroup
    ∃ b : (rootSystem (sl2CartanLie ℚ)).Base,
      weylAlt (rootSystem (sl2CartanLie ℚ)) (weylRho b) * formalChar (sl2CartanLie ℚ) (TrivialLieModule ℚ (SpecialLinear.sl (Fin 2) ℚ) ℚ) =
        weylAlt (rootSystem (sl2CartanLie ℚ)) (0 + weylRho b) ∧
      weylDenom (rootSystem (sl2CartanLie ℚ)) b * formalChar (sl2CartanLie ℚ) (TrivialLieModule ℚ (SpecialLinear.sl (Fin 2) ℚ) ℚ) =
        weylAlt (rootSystem (sl2CartanLie ℚ)) (0 + weylRho b) := by
  have : Finite (rootSystem (sl2CartanLie ℚ)).weylGroup := finite_weylGroup (P := rootSystem (sl2CartanLie ℚ))
  let _ : Fintype (rootSystem (sl2CartanLie ℚ)).weylGroup := Fintype.ofFinite (rootSystem (sl2CartanLie ℚ)).weylGroup
  obtain ⟨b⟩ := (rootSystem (sl2CartanLie ℚ)).nonempty_base; let e := TrivialLieModule.equiv ℚ (SpecialLinear.sl (Fin 2) ℚ) ℚ
  have hv : IsHighestWeightVector b (e.symm 1) (0 : Dual ℚ (sl2CartanLie ℚ)) :=
    ⟨fun h => (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa [e] using congrArg e h), fun _ => by simp [IsTrivial.trivial], fun _ _ _ _ => by simp [IsTrivial.trivial]⟩
  exact ⟨b, general_weyl_character_formula b hv⟩
end ConcreteSL2Check
end
end EverythingIsALie.Lie.FreudenthalMultiplicity
