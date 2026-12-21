/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Dimension.Finrank
import EverythingIsALie.Lie.Representations.HighestWeight
import EverythingIsALie.Lie.Representations.NilpotentWeylAction
import EverythingIsALie.Lie.Anomalies.IsKillingWeylAnomalyComplete

/-!
# Formal Characters and Weyl-Group Invariance of Weight Multiplicities

Defines the formal character `formalChar H M : AddMonoidAlgebra ℤ (Module.Dual K H)` of any
finite-dimensional Lie module `M` over a field `K` relative to a nilpotent subalgebra `H`, and
proves all-rank Weyl-group invariance of generalized weight spaces and formal characters for
finite-dimensional `[LieAlgebra.IsKilling K L]` Lie algebras with a splitting Cartan subalgebra `H`.

## Main definitions
* `formalChar`: formal character in `AddMonoidAlgebra ℤ (Module.Dual K H)` whose coefficient at
  `μ` is `(Module.finrank K (LieModule.genWeightSpace M μ) : ℤ)`.
* `genWeightSpace_reflection_equiv`, `genWeightSpace_weylGroup_equiv`: linear equivalences between
  generalized weight spaces under root reflections and Weyl group elements.

## Main results
* `formalChar_apply`, `formalChar_sum_eq_finrank`, `formalChar_trivial`, `formalChar_additive`,
  `formalChar_equiv`: basic functoriality and dimension sum of formal characters.
* `finrank_genWeightSpace_reflection`, `finrank_genWeightSpace_weylGroup`,
  `formalChar_weylGroup_invariant`: all-rank Weyl-group invariance of weight multiplicities and
  formal characters via Chevalley nilpotent exponentials.
* `formalChar_highestWeight_coeff_eq_one`, `formalChar_support_le_highestWeight`: multiplicity-one
  highest weight and dominance upper bound on the character support for irreducible modules.
-/

namespace EverythingIsALie.Lie.WeylGroupWeightInvariance
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

noncomputable section

open scoped DirectSum
open LieAlgebra LieAlgebra.IsKilling LieModule Module
open EverythingIsALie.Lie EverythingIsALie.Lie.HighestWeight

instance instFiniteDimensionalTrivialLieModule {K L M : Type*} [Field K] [AddCommGroup M]
    [Module K M] [FiniteDimensional K M] :
    FiniteDimensional K (TrivialLieModule K L M) :=
  (TrivialLieModule.equiv K L M).symm.finiteDimensional

/-! ### 1. Formal Character of a Finite-Dimensional Lie Module -/

section FormalCharacter

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  (H : LieSubalgebra K L) [LieRing.IsNilpotent H]

private lemma finite_support_finrank_genWeightSpace
    (M : Type*) [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [LieRingModule L M] [LieModule K L M] :
    (Function.support fun μ : Dual K H ↦
      (Module.finrank K (genWeightSpace M μ) : ℤ)).Finite := by
  refine Set.Finite.of_finite_image ?_ DFunLike.coe_injective.injOn
  refine (LieModule.finite_genWeightSpace_ne_bot K H M).subset ?_
  rintro _ ⟨μ, hμ, rfl⟩
  simp only [Function.mem_support, ne_eq, Nat.cast_eq_zero] at hμ
  intro hbot; apply hμ
  change Module.finrank K (genWeightSpace M μ).toSubmodule = 0
  rw [hbot, LieSubmodule.bot_toSubmodule]; exact Submodule.finrank_eq_zero.mpr rfl

/-- The formal character of a finite-dimensional `L`-module `M` relative to a nilpotent
subalgebra `H`, valued in `AddMonoidAlgebra ℤ (Module.Dual K H)`. -/
def formalChar (M : Type*) [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [LieRingModule L M] [LieModule K L M] : AddMonoidAlgebra ℤ (Dual K H) :=
  AddMonoidAlgebra.ofCoeff <|
    Finsupp.ofSupportFinite
      (fun μ : Dual K H ↦ (Module.finrank K (genWeightSpace M μ) : ℤ))
      (finite_support_finrank_genWeightSpace H M)

@[simp]
theorem formalChar_apply (M : Type*) [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [LieRingModule L M] [LieModule K L M] (μ : Dual K H) :
    (formalChar H M).coeff μ = (Module.finrank K (genWeightSpace M μ) : ℤ) :=
  rfl

theorem formalChar_support_iff (M : Type*) [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [LieRingModule L M] [LieModule K L M] (μ : Dual K H) :
    μ ∈ (formalChar H M).coeff.support ↔ genWeightSpace M μ ≠ ⊥ := by
  simp only [Finsupp.mem_support_iff, formalChar_apply, ne_eq, Nat.cast_eq_zero]
  rw [show Module.finrank K (genWeightSpace M μ) =
      Module.finrank K (genWeightSpace M μ).toSubmodule from rfl,
    Submodule.finrank_eq_zero, ← LieSubmodule.bot_toSubmodule (R := K) (L := H) (M := M),
    LieSubmodule.toSubmodule_inj]

/-- The sum of the coefficients of `formalChar H M` equals `Module.finrank K M`. -/
theorem formalChar_sum_eq_finrank [CharZero K]
    (M : Type*) [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [LieRingModule L M] [LieModule K L M] [IsTriangularizable K H M] :
    (formalChar H M).coeff.sum (fun _ c ↦ c) = (Module.finrank K M : ℤ) := by
  classical
  have hds : DirectSum.IsInternal (fun χ : Weight K H M ↦ (genWeightSpace M χ).toSubmodule) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (LieSubmodule.iSupIndep_toSubmodule.mpr <| iSupIndep_genWeightSpace' K H M)
      (LieSubmodule.iSup_toSubmodule_eq_top.mpr <| iSup_genWeightSpace_eq_top' K H M)
  have hdim : Module.finrank K M = ∑ χ : Weight K H M, Module.finrank K (genWeightSpace M χ) := by
    let e₁ : (⨁ χ : Weight K H M, (genWeightSpace M χ).toSubmodule) ≃ₗ[K] M :=
      LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hds
    let e₂ := DirectSum.linearEquivFunOnFintype K (Weight K H M)
      (fun χ : Weight K H M ↦ (genWeightSpace M χ).toSubmodule)
    rw [← (e₂.symm.trans e₁).finrank_eq, Module.finrank_pi_fintype]
    rfl
  rw [hdim, Nat.cast_sum, Finsupp.sum]; symm
  refine Finset.sum_bij (fun χ _ ↦ χ.toLinear) ?_ ?_ ?_ ?_
  · intro χ _; rw [formalChar_support_iff]; exact χ.genWeightSpace_ne_bot
  · intro χ₁ _ χ₂ _ hEq; exact LieModule.Weight.ext fun h ↦ DFunLike.congr_fun hEq h
  · intro μ hμ
    exact ⟨⟨μ, (formalChar_support_iff H M μ).mp hμ⟩, Finset.mem_univ _, by ext; rfl⟩
  · intro χ _; rw [formalChar_apply]; rfl

/-- Every trivial `L`-module has formal character concentrated at weight `0` with multiplicity
`Module.finrank K M`. -/
theorem formalChar_of_isTrivial (M : Type*) [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [LieRingModule L M] [LieModule K L M] [IsTrivial L M] :
    formalChar H M = AddMonoidAlgebra.single 0 (Module.finrank K M : ℤ) := by
  classical
  ext μ
  rw [formalChar_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hμ : (0 : Dual K H) = μ
  · subst hμ; rw [if_pos rfl]
    have htop : genWeightSpace M (0 : Dual K H) = ⊤ := by
      rw [eq_top_iff]; intro v _; rw [mem_genWeightSpace]
      exact fun _ ↦ ⟨1, by simp [IsTrivial.trivial]⟩
    have hfr : Module.finrank K (genWeightSpace M (0 : Dual K H)) = Module.finrank K M := by
      rw [htop]
      exact LinearEquiv.finrank_eq
        { toFun := Subtype.val, invFun := fun x ↦ ⟨x, trivial⟩, left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact congrArg Nat.cast hfr
  · rw [if_neg hμ]
    obtain ⟨h, hh⟩ : ∃ h : H, μ h ≠ 0 := by
      by_contra! hall; exact (Ne.symm hμ) (LinearMap.ext hall)
    have hbot : genWeightSpace M μ = ⊥ := by
      rw [eq_bot_iff]; intro v hv
      obtain ⟨k, hk⟩ := (mem_genWeightSpace M μ v).mp hv h
      have hpow : ∀ n : ℕ, ((toEnd K H M h - μ h • 1) ^ n) v = (-μ h) ^ n • v := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', Module.End.mul_apply, ih, LinearMap.sub_apply, toEnd_apply_apply,
            LinearMap.smul_apply, Module.End.one_apply]
          change ⁅(h : L), (-μ h) ^ n • v⁆ - μ h • ((-μ h) ^ n • v) = _
          rw [IsTrivial.trivial, zero_sub, smul_smul, ← neg_smul, ← mul_neg]
          congr 1; rw [pow_succ']; ring
      rw [hpow k] at hk
      exact (smul_eq_zero.mp hk).resolve_left (pow_ne_zero k (neg_ne_zero.mpr hh))
    have hfr : Module.finrank K (genWeightSpace M μ) = 0 := by
      change Module.finrank K (genWeightSpace M μ).toSubmodule = 0
      rw [hbot, LieSubmodule.bot_toSubmodule]; exact Submodule.finrank_eq_zero.mpr rfl
    exact congrArg Nat.cast hfr

/-- The formal character of the 1-dimensional trivial `L`-module is `single 0 1`. -/
theorem formalChar_trivial :
    formalChar H (TrivialLieModule K L K) = AddMonoidAlgebra.single 0 1 := by
  rw [formalChar_of_isTrivial]
  have h1 : Module.finrank K (TrivialLieModule K L K) = 1 := by
    rw [(TrivialLieModule.equiv K L K).finrank_eq, Module.finrank_self]
  rw [h1]
  rfl

/-- Variant of `formalChar_trivial` for `K` endowed with a trivial `L`-module structure. -/
theorem formalChar_trivial_self [LieRingModule L K] [LieModule K L K] [IsTrivial L K] :
    formalChar H K = AddMonoidAlgebra.single 0 1 := by
  rw [formalChar_of_isTrivial, Module.finrank_self]
  rfl

/-- Isomorphic finite-dimensional `L`-modules have equal formal characters. -/
theorem formalChar_equiv {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁]
    [LieRingModule L M₁] [LieModule K L M₁]
    [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂]
    [LieRingModule L M₂] [LieModule K L M₂]
    (e : M₁ ≃ₗ⁅K,L⁆ M₂) :
    formalChar H M₁ = formalChar H M₂ := by
  ext μ
  rw [formalChar_apply, formalChar_apply]
  have hstep : ∀ (h : H) (k : ℕ) (v : M₁),
      ((toEnd K H M₂ h - μ h • 1) ^ k) (e v) = e (((toEnd K H M₁ h - μ h • 1) ^ k) v) := by
    intro h k
    induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
      simp only [LinearMap.sub_apply, toEnd_apply_apply, LinearMap.smul_apply, Module.End.one_apply,
        map_sub, map_smul]
      change ⁅(h : L), e _⁆ - _ = e ⁅(h : L), _⁆ - _
      exact congrArg (· - _) (e.map_lie' (x := (h : L))).symm
  have hmem : ∀ v : M₁, v ∈ genWeightSpace M₁ μ ↔ e v ∈ genWeightSpace M₂ μ := by
    intro v
    simp only [mem_genWeightSpace, hstep]
    exact forall_congr' fun _ ↦ exists_congr fun _ ↦
      ⟨fun hv ↦ by rw [hv, map_zero], fun hv ↦ e.injective (by rw [hv, map_zero])⟩
  let eμ : genWeightSpace M₁ μ ≃ₗ[K] genWeightSpace M₂ μ :=
    { toFun := fun v ↦ ⟨e v.1, (hmem v.1).mp v.2⟩
      invFun := fun w ↦ ⟨e.symm w.1, (hmem (e.symm w.1)).mpr (by simp [w.2])⟩
      left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1)
      map_add' := fun u v ↦ Subtype.ext (e.map_add u.1 v.1)
      map_smul' := fun c v ↦ Subtype.ext (e.map_smul c v.1) }
  exact congrArg Nat.cast eμ.finrank_eq

section DirectSumProd

variable {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁] [LieRingModule L M₁] [LieModule K L M₁]
  [AddCommGroup M₂] [Module K M₂] [LieRingModule L M₂] [LieModule K L M₂]

/-- Coordinatewise `LieRingModule` structure on a product of two `L`-modules. -/
scoped instance prodLieRingModule : LieRingModule L (M₁ × M₂) where
  bracket x p := (⁅x, p.1⁆, ⁅x, p.2⁆)
  add_lie _ _ _ := Prod.ext (add_lie ..) (add_lie ..)
  lie_add _ _ _ := Prod.ext (lie_add ..) (lie_add ..)
  leibniz_lie _ _ _ := Prod.ext (leibniz_lie ..) (leibniz_lie ..)

/-- Coordinatewise `LieModule` structure on a product of two `L`-modules. -/
scoped instance prodLieModule : LieModule K L (M₁ × M₂) where
  smul_lie _ _ _ := Prod.ext (smul_lie ..) (smul_lie ..)
  lie_smul _ _ _ := Prod.ext (lie_smul ..) (lie_smul ..)

/-- Formal characters are additive on any coordinatewise direct-sum `L`-module `M₁ × M₂`. -/
theorem formalChar_additive_of_bracket [FiniteDimensional K M₁] [FiniteDimensional K M₂]
    [LieRingModule L (M₁ × M₂)] [LieModule K L (M₁ × M₂)]
    (hbr : ∀ (x : L) (p : M₁ × M₂), ⁅x, p⁆ = (⁅x, p.1⁆, ⁅x, p.2⁆)) :
    formalChar H (M₁ × M₂) = formalChar H M₁ + formalChar H M₂ := by
  ext μ
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, formalChar_apply, formalChar_apply,
    formalChar_apply]
  have hpow : ∀ (h : H) (k : ℕ) (p : M₁ × M₂),
      ((toEnd K H (M₁ × M₂) h - μ h • 1) ^ k) p =
        (((toEnd K H M₁ h - μ h • 1) ^ k) p.1, ((toEnd K H M₂ h - μ h • 1) ^ k) p.2) := by
    intro h k
    induction k with
    | zero => intro p; rfl
    | succ k ih =>
      intro p
      rw [pow_succ', pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
        Module.End.mul_apply, ih]
      simp only [LinearMap.sub_apply, toEnd_apply_apply, LinearMap.smul_apply, Module.End.one_apply]
      exact Prod.ext (by simp [hbr (h : L)]) (by simp [hbr (h : L)])
  have hmem : ∀ p : M₁ × M₂,
      p ∈ genWeightSpace (M₁ × M₂) μ ↔ p.1 ∈ genWeightSpace M₁ μ ∧ p.2 ∈ genWeightSpace M₂ μ := by
    intro p
    simp only [mem_genWeightSpace, hpow]
    constructor
    · intro hp
      exact ⟨fun h ↦ let ⟨k, hk⟩ := hp h; ⟨k, congrArg Prod.fst hk⟩,
        fun h ↦ let ⟨k, hk⟩ := hp h; ⟨k, congrArg Prod.snd hk⟩⟩
    · rintro ⟨hp₁, hp₂⟩ h
      obtain ⟨k₁, hk₁⟩ := hp₁ h
      obtain ⟨k₂, hk₂⟩ := hp₂ h
      refine ⟨max k₁ k₂, Prod.ext ?_ ?_⟩
      · dsimp only
        rw [show max k₁ k₂ = (max k₁ k₂ - k₁) + k₁ by omega, pow_add, Module.End.mul_apply, hk₁,
          map_zero]
        rfl
      · dsimp only
        rw [show max k₁ k₂ = (max k₁ k₂ - k₂) + k₂ by omega, pow_add, Module.End.mul_apply, hk₂,
          map_zero]
        rfl
  let eμ : genWeightSpace (M₁ × M₂) μ ≃ₗ[K] (genWeightSpace M₁ μ × genWeightSpace M₂ μ) :=
    { toFun := fun p ↦ (⟨p.1.1, ((hmem p.1).mp p.2).1⟩, ⟨p.1.2, ((hmem p.1).mp p.2).2⟩)
      invFun := fun q ↦ ⟨(q.1.1, q.2.1), (hmem (q.1.1, q.2.1)).mpr ⟨q.1.2, q.2.2⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hfr : Module.finrank K (genWeightSpace (M₁ × M₂) μ) =
      Module.finrank K (genWeightSpace M₁ μ) + Module.finrank K (genWeightSpace M₂ μ) := by
    rw [eμ.finrank_eq, Module.finrank_prod]
  exact_mod_cast hfr

/-- Formal characters are additive on direct sums `M₁ × M₂`. -/
theorem formalChar_additive [FiniteDimensional K M₁] [FiniteDimensional K M₂] :
    formalChar H (M₁ × M₂) = formalChar H M₁ + formalChar H M₂ :=
  formalChar_additive_of_bracket H fun _ _ ↦ rfl

end DirectSumProd

end FormalCharacter

/-! ### 2. All-Rank Weyl-Group Invariance of Generalized Weight Spaces and Formal Characters -/

private lemma linearEquiv_conj_pow_sub_smul {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (U : M ≃ₗ[K] M) (X : Module.End K M) (c : K) :
    ∀ k : ℕ, (U.conj X - c • 1) ^ k = U.conj ((X - c • 1) ^ k) := by
  have h1 : U.conj X - c • 1 = U.conj (X - c • 1) := by
    ext v
    simp [LinearEquiv.conj_apply]
  intro k
  induction k with
  | zero => ext v; simp [LinearEquiv.conj_apply]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih, h1]
    ext v
    simp [LinearEquiv.conj_apply]

section WeylGroupInvariance

variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  [LieRingModule L M] [LieModule K L M]

private def genWeightSpace_equiv_of_conj (U : M ≃ₗ[K] M) (f : H ≃ₗ[K] H) (μ ν : Dual K H)
    (hU : ∀ h : H, U.conj (toEnd K H M h) = toEnd K H M (f h))
    (hμ : ∀ h : H, ν (f h) = μ h) :
    genWeightSpace M μ ≃ₗ[K] genWeightSpace M ν where
  toFun v := ⟨U v.1, (mem_genWeightSpace M ν (U v.1)).mpr fun h' ↦ by
    obtain ⟨k, hk⟩ := (mem_genWeightSpace M μ v.1).mp v.2 (f.symm h')
    refine ⟨k, ?_⟩
    have hconj := hU (f.symm h')
    rw [LinearEquiv.apply_symm_apply] at hconj
    have hval : ν h' = μ (f.symm h') := by
      simpa [LinearEquiv.apply_symm_apply] using hμ (f.symm h')
    rw [hval, ← hconj, linearEquiv_conj_pow_sub_smul]
    simp [LinearEquiv.conj_apply, hk]⟩
  invFun w := ⟨U.symm w.1, (mem_genWeightSpace M μ (U.symm w.1)).mpr fun h ↦ by
    obtain ⟨k, hk⟩ := (mem_genWeightSpace M ν w.1).mp w.2 (f h)
    refine ⟨k, ?_⟩
    have hconj : U.symm.conj (toEnd K H M (f h)) = toEnd K H M h := by
      rw [← hU h]
      ext v
      simp [LinearEquiv.conj_apply]
    rw [← hμ h, ← hconj, linearEquiv_conj_pow_sub_smul]
    simp [LinearEquiv.conj_apply, hk]⟩
  left_inv v := Subtype.ext (U.symm_apply_apply v.1)
  right_inv w := Subtype.ext (U.apply_symm_apply w.1)
  map_add' u v := Subtype.ext (U.map_add u.1 v.1)
  map_smul' c v := Subtype.ext (U.map_smul c v.1)

/-- For every root `i` and weight `μ`, the Chevalley nilpotent Weyl operator restricts to a
`K`-linear equivalence `genWeightSpace M μ ≃ₗ[K] genWeightSpace M (s_i μ)`. -/
def genWeightSpace_reflection_equiv (i : H.root) (μ : Dual K H) :
    genWeightSpace M μ ≃ₗ[K] genWeightSpace M ((rootSystem H).reflection i μ) := by
  let P := rootSystem H
  let U : M ≃ₗ[K] M :=
    Classical.choose (isKilling_coreflection_conj_cartan H (toEnd K L M) i)
  have hU : ∀ h : H, U.conj (toEnd K H M h) = toEnd K H M (P.coreflection i h) :=
    Classical.choose_spec (isKilling_coreflection_conj_cartan H (toEnd K L M) i)
  refine genWeightSpace_equiv_of_conj H U (P.coreflection i) μ (P.reflection i μ) hU fun h ↦ ?_
  have ht := LinearMap.congr_fun
    ((RootPairing.Equiv.reflection P i).toHom.weight_coweight_transpose_apply P P (P.coreflection i h)) μ
  change (P.reflection i μ) (P.coreflection i h) =
    μ (P.coreflection i (P.coreflection i h)) at ht
  rw [ht, RootPairing.coreflection_same]

/-- Every root reflection preserves the dimension of every generalized weight space. -/
theorem finrank_genWeightSpace_reflection (i : H.root) (μ : Dual K H) :
    Module.finrank K (genWeightSpace M ((rootSystem H).reflection i μ)) =
      Module.finrank K (genWeightSpace M μ) :=
  (genWeightSpace_reflection_equiv H i μ).symm.finrank_eq

/-- Every element of `(rootSystem H).weylGroup` induces a `K`-linear equivalence between
the generalized weight spaces of `μ` and `w • μ`. -/
def genWeightSpace_weylGroup_equiv (w : (rootSystem H).weylGroup) (μ : Dual K H) :
    genWeightSpace M μ ≃ₗ[K] genWeightSpace M (w • μ) := by
  let P := rootSystem H
  have hinv : w.1⁻¹ ∈ P.weylGroup := inv_mem w.2
  let U : M ≃ₗ[K] M :=
    Classical.choose (isKilling_weyl_conj_cartan H (toEnd K L M) w.1⁻¹ hinv)
  have hU : ∀ h : H, U.conj (toEnd K H M h) = toEnd K H M (w.1⁻¹.coweightMap h) :=
    Classical.choose_spec (isKilling_weyl_conj_cartan H (toEnd K L M) w.1⁻¹ hinv)
  refine genWeightSpace_equiv_of_conj H U (RootPairing.Equiv.coweightEquiv P P w.1⁻¹) μ (w • μ)
    (fun h ↦ hU h) fun h ↦ ?_
  change (w • μ) (w.1⁻¹.coweightMap h) = μ h
  have ht := LinearMap.congr_fun
    (w.1.toHom.weight_coweight_transpose_apply P P (w.1⁻¹.coweightMap h)) μ
  change (w • μ) (w.1⁻¹.coweightMap h) = μ (w.1.coweightMap (w.1⁻¹.coweightMap h)) at ht
  have hcomp : w.1.coweightMap (w.1⁻¹.coweightMap h) = h := by
    have hmul := LinearMap.congr_fun (RootPairing.Hom.coweightMap_mul P w.1⁻¹.toHom w.1.toHom) h
    have hone : w.1⁻¹.toHom * w.1.toHom = (1 : RootPairing.Hom P P) := by
      change (w.1⁻¹ * w.1).toHom = (1 : RootPairing.Aut P).toHom
      rw [inv_mul_cancel]
    rw [hone, RootPairing.Hom.coweightMap_one] at hmul
    exact hmul.symm
  exact ht.trans (congrArg μ hcomp)

/-- **All-Rank Weyl-Group Invariance of Weight Multiplicities:**
For every `w : (IsKilling.rootSystem H).weylGroup` and every weight `μ : Dual K H`,
`finrank K (genWeightSpace M (w • μ)) = finrank K (genWeightSpace M μ)`. -/
theorem finrank_genWeightSpace_weylGroup (w : (rootSystem H).weylGroup) (μ : Dual K H) :
    Module.finrank K (genWeightSpace M (w • μ)) = Module.finrank K (genWeightSpace M μ) := by
  let P := rootSystem H
  suffices ∀ g ∈ P.weylGroup, ∀ ν : Dual K H,
      Module.finrank K (genWeightSpace M (g • ν)) = Module.finrank K (genWeightSpace M ν) from
    this w.1 w.2 μ
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact finrank_genWeightSpace_reflection H i
  | one => intro ν; rw [one_smul]
  | mul x y _ _ ihx ihy => intro ν; rw [mul_smul, ihx (y • ν), ihy ν]
  | inv x _ ihx => intro ν; rw [← ihx (x⁻¹ • ν), smul_inv_smul]

/-- **All-Rank Weyl-Group Invariance of the Formal Character:**
Every Weyl-group element leaves `formalChar H M` invariant under `AddMonoidAlgebra.mapDomain`. -/
theorem formalChar_weylGroup_invariant (w : (rootSystem H).weylGroup) :
    AddMonoidAlgebra.mapDomain (w • ·) (formalChar H M) = formalChar H M := by
  ext μ
  rw [AddMonoidAlgebra.coeff_mapDomain]
  have hEq : μ = w • (w⁻¹ • μ) := (smul_inv_smul w μ).symm
  conv_lhs => rw [hEq]
  rw [Finsupp.mapDomain_apply (MulAction.injective w), formalChar_apply, formalChar_apply]
  exact congrArg Nat.cast (finrank_genWeightSpace_weylGroup H w⁻¹ μ)

/-- Single-reflection form of `formalChar_weylGroup_invariant`. -/
theorem formalChar_reflection_invariant (i : H.root) :
    AddMonoidAlgebra.mapDomain ((rootSystem H).reflection i) (formalChar H M) = formalChar H M := by
  simpa [RootPairing.weylGroup.ofIdx_smul] using
    formalChar_weylGroup_invariant H (M := M) (RootPairing.weylGroup.ofIdx (rootSystem H) i)

end WeylGroupInvariance

/-! ### 3. Highest-Weight Multiplicity One & Upper Weight Bound for Irreducible Modules -/

private lemma lieSpan_singleton_eq_top {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] [IsIrreducible K L M]
    {v : M} (hv : v ≠ 0) :
    LieSubmodule.lieSpan K L {v} = ⊤ :=
  (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left fun hb ↦ hv <| by
    have hmem : v ∈ LieSubmodule.lieSpan K L {v} := LieSubmodule.subset_lieSpan rfl
    rwa [hb] at hmem

section IrreducibleHighestWeight

variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base)
  [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  [LieRingModule L M] [LieModule K L M] [IsIrreducible K L M]

omit [FiniteDimensional K M] in
/-- In an irreducible `L`-module with highest-weight vector `v` of weight `lam`, the `lam`-weight
space is the 1-dimensional line `K ∙ v`. -/
theorem genWeightSpace_highestWeight_eq_span {v : M} {lam : Dual K H}
    (hv : IsHighestWeightVector b v lam) :
    (genWeightSpace M lam).toSubmodule = K ∙ v := by
  have h := cyclic_inf_genWeightSpace_eq_span_singleton b hv
  have htop : (LieSubmodule.lieSpan K L {v}).restr H = ⊤ := by
    rw [lieSpan_singleton_eq_top hv.ne_zero]; ext x; simp
  rwa [htop, top_inf_eq] at h

/-- **Highest-Weight Multiplicity One:** in a finite-dimensional irreducible `L`-module with
highest weight `lam`, the coefficient of `lam` in `formalChar H M` is `1`. -/
theorem formalChar_highestWeight_coeff_eq_one {v : M} {lam : Dual K H}
    (hv : IsHighestWeightVector b v lam) :
    (formalChar H M).coeff lam = 1 := by
  rw [formalChar_apply]
  have hfr : Module.finrank K (genWeightSpace M lam) = 1 := by
    change Module.finrank K (genWeightSpace M lam).toSubmodule = 1
    rw [genWeightSpace_highestWeight_eq_span b hv, finrank_span_singleton hv.ne_zero]
  rw [hfr]
  rfl

/-- The highest weight `lam` lies in the support of `formalChar H M`. -/
theorem formalChar_mem_support_highestWeight {v : M} {lam : Dual K H}
    (hv : IsHighestWeightVector b v lam) :
    lam ∈ (formalChar H M).coeff.support := by
  rw [Finsupp.mem_support_iff, formalChar_highestWeight_coeff_eq_one b hv]
  exact one_ne_zero

/-- **Upper Weight Bound:** every weight `μ` in the support of `formalChar H M` satisfies
`WeightLE b μ lam`. -/
theorem formalChar_support_le_highestWeight {v : M} {lam : Dual K H}
    (hv : IsHighestWeightVector b v lam) :
    ∀ μ ∈ (formalChar H M).coeff.support, WeightLE b μ lam := by
  intro μ hμ
  have hne : genWeightSpace M μ ≠ ⊥ := (formalChar_support_iff H M μ).mp hμ
  have htop : (LieSubmodule.lieSpan K L {v}).restr H = ⊤ := by
    rw [lieSpan_singleton_eq_top hv.ne_zero]; ext x; simp
  exact weightLE_of_inf_genWeightSpace_ne_bot b hv (by rwa [htop, top_inf_eq])

end IrreducibleHighestWeight

/-! ### 4. Concrete Non-Vacuity Checks on `sl₂(ℂ)` -/

section ConcreteSL2Checks

private def sl2ComplexEquiv : SpecialLinear.sl (Fin 2) ℂ ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun A := ![A.val 0 0, A.val 0 1, A.val 1 0]
  invFun v := ⟨!![v 0, v 1; v 2, -v 0], by
    change Matrix.trace !![v 0, v 1; v 2, -v 0] = 0
    simp [Matrix.trace, Fin.sum_univ_two]⟩
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv A := by
    have htr : A.val 0 0 + A.val 1 1 = 0 := by
      simpa [Matrix.traceLinearMap, Matrix.trace, Fin.sum_univ_two] using LinearMap.mem_ker.mp A.2
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    exact eq_neg_of_add_eq_zero_right htr |>.symm
  right_inv _ := by ext i; fin_cases i <;> rfl

/-- Non-vacuity check: the 1-dimensional trivial `sl₂(ℂ)`-module has formal character `single 0 1`. -/
theorem sl2_trivial_formalChar :
    formalChar (sl2CartanLie ℂ) (TrivialLieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) ℂ) =
      AddMonoidAlgebra.single 0 1 :=
  formalChar_trivial (sl2CartanLie ℂ)

/-- Non-vacuity check: the 3-dimensional adjoint `sl₂(ℂ)`-module has character sum `3`. -/
theorem sl2_adjoint_formalChar_sum_eq_three :
    (formalChar (sl2CartanLie ℂ) (SpecialLinear.sl (Fin 2) ℂ)).coeff.sum (fun _ c ↦ c) = 3 := by
  rw [formalChar_sum_eq_finrank]
  have hfr : Module.finrank ℂ (SpecialLinear.sl (Fin 2) ℂ) = 3 := by
    rw [sl2ComplexEquiv.finrank_eq, Module.finrank_fin_fun]
  rw [hfr]
  rfl

/-- Non-vacuity check: the formal character of the 3-dimensional adjoint `sl₂(ℂ)`-module is
invariant under the entire Weyl group of `sl₂(ℂ)`. -/
theorem sl2_adjoint_formalChar_weylGroup_invariant
    (w : (rootSystem (sl2CartanLie ℂ)).weylGroup) :
    AddMonoidAlgebra.mapDomain (w • ·)
        (formalChar (sl2CartanLie ℂ) (SpecialLinear.sl (Fin 2) ℂ)) =
      formalChar (sl2CartanLie ℂ) (SpecialLinear.sl (Fin 2) ℂ) :=
  formalChar_weylGroup_invariant (sl2CartanLie ℂ) w

/-- Non-vacuity check: additivity and dimension sum on the 4-dimensional direct sum
`1 ⊕ ad` of `sl₂(ℂ)`-modules. -/
theorem sl2_trivial_add_adjoint_formalChar_sum :
    (formalChar (sl2CartanLie ℂ)
      (TrivialLieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) ℂ ×
        SpecialLinear.sl (Fin 2) ℂ)).coeff.sum (fun _ c ↦ c) = 4 := by
  rw [formalChar_additive (sl2CartanLie ℂ), AddMonoidAlgebra.coeff_add,
    Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    sl2_trivial_formalChar, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index rfl, sl2_adjoint_formalChar_sum_eq_three]
  norm_num

end ConcreteSL2Checks

end

end EverythingIsALie.Lie.WeylGroupWeightInvariance
