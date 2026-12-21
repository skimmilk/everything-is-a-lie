/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import Mathlib.LinearAlgebra.RootSystem.RootPositive
import Mathlib.Tactic
import EverythingIsALie.Lie.Anomalies.UniversalWhiteheadIsKilling
import EverythingIsALie.Lie.Representations.WeylDimensionFormula

/-!
# Basis-Independent Quadratic Casimir, Highest-Weight Eigenvalue, and Humphreys' Norm Maximality

Algebraic Casimir engine for finite-dimensional `[LieAlgebra.IsKilling K L]` Lie algebras:
1. **Central Quadratic Casimir & Schur's Lemma (`§1`):** `casimirEnd`, `casimirEnd_eq_sum_dual`,
   `casimirEnd_comm_toEnd`, `casimirHom`, `casimirEnd_eq_smul_of_isIrreducible`,
   `casimirEnd_exists_smul_of_isIrreducible_isAlgClosed`.
2. **Killing Dual Form & Highest-Weight Eigenvalue (`§2`):** `killingDualForm`,
   `killingDualForm_eq_sum_dual`, `casimirEnd_apply_cartan_root_decomp`,
   `casimirEnd_apply_highestWeight`, `casimirEnd_apply_highestWeight_shifted`,
   `casimirEnd_eq_eigenvalue_on_irred`, `highestWeight_shifted_norm_eq_of_isIrreducible`.
3. **Weyl Invariance & Humphreys' Strict Norm-Maximality (`§3`):** `killingInvariantForm`,
   `killingDualForm_weylGroup_invariant`, `humphreys_strict_norm_maximality`,
   `killingDualForm_pos_of_ne_zero`, `killingDualForm_strict_norm_maximality`,
   `irred_no_strictly_lower_dominant_highestWeight`.
4. **Concrete Non-Vacuity Checks (`§4`):** `sl₂(K)` adjoint Casimir `= id`, irreducible 2D
   fundamental Casimir `= (3/8) • id`, and highest-weight formula checks on `sl₂(ℂ)` and `sl₂(ℚ)`.
-/

namespace EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open scoped Matrix
open LieAlgebra LieModule

/-! ### 1. Basis-Independent Central Quadratic Casimir & Schur's Lemma -/

section BasisIndependentCasimir
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [LieAlgebra.IsKilling K L]

/-- Contraction of any `K`-bilinear map over a finite basis and its Killing dual is basis-independent. -/
theorem sum_bilinear_dual_basis_eq {ι₁ ι₂ N : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [AddCommGroup N] [Module K N]
    (b₁ : Module.Basis ι₁ K L) (b₂ : Module.Basis ι₂ K L) (Φ : L →ₗ[K] L →ₗ[K] N) :
    ∑ i : ι₁, Φ (b₁ i) (killingDualBasis b₁ i) = ∑ j : ι₂, Φ (b₂ j) (killingDualBasis b₂ j) := by
  have h1 : ∑ i : ι₁, Φ (b₁ i) (killingDualBasis b₁ i) =
      ∑ i : ι₁, ∑ j : ι₂, killingForm K L (b₁ i) (killingDualBasis b₂ j) • Φ (b₂ j) (killingDualBasis b₁ i) :=
    Finset.sum_congr rfl fun i _ => by conv_lhs => rw [← killingForm_dual_sum_right b₂ (b₁ i)]; simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [← killingForm_dual_sum_left b₁ (killingDualBasis b₂ j)]; simp only [map_sum, map_smul]

/-- Uniqueness of the Killing-dual family: `κ(b i, f j) = δ_{ij}` implies `f = killingDualBasis b`. -/
theorem eq_killingDualBasis_of_killingForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (f : ι → L)
    (hdual : ∀ i j : ι, killingForm K L (b i) (f j) = if i = j then 1 else 0) (j : ι) :
    f j = killingDualBasis b j := by
  have hker : f j - killingDualBasis b j ∈ LinearMap.ker (killingForm K L) := by
    rw [LinearMap.mem_ker]; refine b.ext fun i => ?_
    rw [LinearMap.zero_apply, killingForm_symm (f j - killingDualBasis b j), map_sub,
      hdual i j, killingForm_basis_dual b i j, sub_self]
  rw [LieAlgebra.IsKilling.ker_killingForm_eq_bot] at hker; exact sub_eq_zero.mp hker

variable [FiniteDimensional K L]
/-- Basis-independent quadratic Casimir endomorphism `C_M = ∑ i, ρ(e_i) ∘ ρ(f_i)`. -/
noncomputable def casimirEnd (K L M : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] : Module.End K M :=
  casimirOp (Module.finBasis K L)

variable {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
/-- `casimirEnd` agrees with `casimirOp b` for every finite basis `b` of `L`. -/
theorem casimirEnd_eq_casimirOp {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K L) :
    casimirEnd K L M = casimirOp b :=
  sum_bilinear_dual_basis_eq (Module.finBasis K L) b
    { toFun := fun x => { toFun := fun y => (LieModule.toEnd K L M x).comp (LieModule.toEnd K L M y)
                          map_add' := fun _ _ => (by ext m; simp)
                          map_smul' := fun _ _ => (by ext m; simp) }
      map_add' := fun _ _ => LinearMap.ext fun _ => by ext m; simp
      map_smul' := fun _ _ => LinearMap.ext fun _ => by ext m; simp }
/-- **Basis Independence of `casimirEnd`:** `casimirEnd = ∑ i, ρ(e_i) * ρ(f_i)` for any dual pair. -/
theorem casimirEnd_eq_sum_dual {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι K L) (f : ι → L)
    (hdual : ∀ i j : ι, killingForm K L (e i) (f j) = if i = j then 1 else 0) :
    casimirEnd K L M = ∑ i : ι, LieModule.toEnd K L M (e i) * LieModule.toEnd K L M (f i) := by
  rw [casimirEnd_eq_casimirOp e, casimirOp]
  exact Finset.sum_congr rfl fun i _ => by rw [eq_killingDualBasis_of_killingForm e f hdual i]; rfl
theorem casimirEnd_apply_lie (x : L) (m : M) : ⁅x, casimirEnd K L M m⁆ = casimirEnd K L M ⁅x, m⁆ :=
  casimirOp_lie (Module.finBasis K L) x m
/-- The quadratic Casimir commutes with `LieModule.toEnd K L M x` for every `x ∈ L`. -/
theorem casimirEnd_comm_toEnd (x : L) :
    casimirEnd K L M * LieModule.toEnd K L M x = LieModule.toEnd K L M x * casimirEnd K L M := by
  ext m; exact (casimirEnd_apply_lie x m).symm
/-- The quadratic Casimir bundled as a `LieModuleHom` `M →ₗ⁅K,L⁆ M`. -/
noncomputable def casimirHom (K L M : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] : M →ₗ⁅K,L⁆ M where
  toLinearMap := casimirEnd K L M
  map_lie' {x m} := (casimirEnd_apply_lie x m).symm
@[simp] theorem casimirHom_apply (m : M) : casimirHom K L M m = casimirEnd K L M m := rfl
/-- **Schur's Lemma for Casimir (Arbitrary Field):** a single nonzero eigenvector forces `casimirEnd = c • id`. -/
theorem casimirEnd_eq_smul_of_isIrreducible [LieModule.IsIrreducible K L M]
    {v : M} (hv : v ≠ 0) {c : K} (hcv : casimirEnd K L M v = c • v) :
    casimirEnd K L M = c • LinearMap.id := by
  let eigSub : LieSubmodule K L M :=
    { toSubmodule := LinearMap.ker (casimirEnd K L M - c • (LinearMap.id : Module.End K M))
      lie_mem := fun {x m} hm => by
        change (casimirEnd K L M - c • (LinearMap.id : Module.End K M)) m = 0 at hm
        change (casimirEnd K L M - c • (LinearMap.id : Module.End K M)) ⁅x, m⁆ = 0
        rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hm ⊢
        rw [← casimirEnd_apply_lie, hm, lie_smul] }
  have hv_mem : v ∈ eigSub := by change casimirEnd K L M v - c • v = 0; rw [hcv, sub_self]
  have htop : eigSub = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top eigSub).resolve_left fun hbot => hv (by rw [hbot] at hv_mem; exact hv_mem)
  ext w; have hw : w ∈ eigSub := by rw [htop]; trivial
  rw [LinearMap.smul_apply, LinearMap.id_apply]; exact sub_eq_zero.mp hw
/-- **Schur's Lemma over `[IsAlgClosed K]`:** on finite-dimensional irreducible modules, `casimirEnd = c • id`. -/
theorem casimirEnd_exists_smul_of_isIrreducible_isAlgClosed
    [IsAlgClosed K] [FiniteDimensional K M] [LieModule.IsIrreducible K L M] :
    ∃ c : K, casimirEnd K L M = c • LinearMap.id := by
  have : Nontrivial M := LieModule.nontrivial_of_isIrreducible K L M
  obtain ⟨c, hc⟩ := (casimirEnd K L M).exists_eigenvalue; obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  exact ⟨c, casimirEnd_eq_smul_of_isIrreducible hv.2 hv.apply_eq_smul⟩
end BasisIndependentCasimir

/-! ### 2. Killing Dual Form, Cartan–Root Decomposition, and Highest-Weight Eigenvalue -/

section KillingDualFormSection
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.IsKilling K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra]

/-- The Killing dual bilinear form `⟨μ, ν⟩_K = μ (κ_H⁻¹(ν))` on `Dual K H`. -/
noncomputable def killingDualForm : LinearMap.BilinForm K (Module.Dual K H) where
  toFun μ := { toFun := fun ν => μ ((IsKilling.cartanEquivDual H).symm ν),
               map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp }
  map_add' _ _ := LinearMap.ext fun _ => by simp
  map_smul' _ _ := LinearMap.ext fun _ => by simp
@[simp] theorem killingDualForm_apply (μ ν : Module.Dual K H) :
    killingDualForm H μ ν = μ ((IsKilling.cartanEquivDual H).symm ν) := rfl
theorem killingDualForm_eq_traceForm (μ ν : Module.Dual K H) :
    killingDualForm H μ ν = traceForm K H L ((IsKilling.cartanEquivDual H).symm μ) ((IsKilling.cartanEquivDual H).symm ν) :=
  (congrArg (fun f : Module.Dual K H => f ((IsKilling.cartanEquivDual H).symm ν))
    (LinearEquiv.apply_symm_apply (IsKilling.cartanEquivDual H) μ)).symm
theorem killingDualForm_symm (μ ν : Module.Dual K H) : killingDualForm H μ ν = killingDualForm H ν μ := by
  rw [killingDualForm_eq_traceForm, killingDualForm_eq_traceForm, traceForm_comm]
theorem killingDualForm_isSymm : LinearMap.IsSymm (killingDualForm H) := ⟨killingDualForm_symm H⟩
/-- Dual-basis expansion: `killingDualForm H μ ν = ∑ a, μ (h a) * ν (hDual a)`. -/
theorem killingDualForm_eq_sum_dual {ι : Type*} [Fintype ι] [DecidableEq ι] (h : Module.Basis ι K H) (hDual : ι → H)
    (hpair : ∀ a b : ι, traceForm K H L (h a) (hDual b) = if a = b then 1 else 0) (μ ν : Module.Dual K H) :
    killingDualForm H μ ν = ∑ a : ι, μ (h a) * ν (hDual a) := by
  let hnd := IsKilling.traceForm_cartan_nondegenerate K L H
  have hsym : (traceForm K H L).IsSymm := ⟨fun x y => traceForm_comm K H L x y⟩
  have h_eq : ∀ b : ι, hDual b = (traceForm K H L).dualBasis hnd h b := fun b => by
    have hker : hDual b - (traceForm K H L).dualBasis hnd h b ∈ LinearMap.ker (traceForm K H L) := by
      rw [LinearMap.mem_ker]; refine h.ext fun a => by
        rw [LinearMap.zero_apply, traceForm_comm, map_sub, hpair a b, LinearMap.BilinForm.apply_dualBasis_right hnd hsym h a b, sub_self]
    rw [IsKilling.ker_traceForm_eq_bot_of_isCartanSubalgebra] at hker; exact sub_eq_zero.mp hker
  have hexp : ∀ x : H, ∑ a : ι, traceForm K H L x (hDual a) • h a = x := fun x => by
    let d := (traceForm K H L).dualBasis hnd h; have hdd := LinearMap.BilinForm.dualBasis_dualBasis hnd hsym h
    simp_rw [show ∀ a, traceForm K H L x (hDual a) = h.repr x a from fun a => by
      rw [h_eq a]; have hr := LinearMap.BilinForm.dualBasis_repr_apply hnd d x a; rw [hdd] at hr; exact hr.symm]
    exact h.sum_repr x
  have hν : ∀ a : ι, ν (hDual a) = traceForm K H L ((IsKilling.cartanEquivDual H).symm ν) (hDual a) :=
    fun a => (congrArg (fun f : Module.Dual K H => f (hDual a)) (LinearEquiv.apply_symm_apply (IsKilling.cartanEquivDual H) ν)).symm
  rw [show killingDualForm H μ ν = μ (∑ a : ι, traceForm K H L ((IsKilling.cartanEquivDual H).symm ν) (hDual a) • h a) by rw [hexp]; rfl, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, ← hν a, mul_comm]
theorem killingDualForm_apply_root (α : Weight K H L) (μ : Module.Dual K H) :
    killingDualForm H α.toLinear μ = μ ((IsKilling.cartanEquivDual H).symm α.toLinear) := by
  rw [killingDualForm_symm, killingDualForm_apply]
end KillingDualFormSection

section CartanRootCasimir
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]

private noncomputable def negRoot (α : H.root) : H.root :=
  ⟨-α.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Weight.IsNonZero.neg (H.isNonZero_coe_root α)⟩⟩
private lemma negRoot_eq_indexNeg (α : H.root) : let _ := (IsKilling.rootSystem H).indexNeg; negRoot H α = -α := by
  let _ := (IsKilling.rootSystem H).indexNeg; apply (IsKilling.rootSystem H).root.injective
  change (-α.1 : Weight K H L).toLinear = (IsKilling.rootSystem H).root ((IsKilling.rootSystem H).reflectionPerm α α)
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]; rfl
private noncomputable def rootVec (α : H.root) : L := α.1.exists_ne_zero.choose
omit [CharZero K] [IsKilling K L] [IsTriangularizable K H L] in
private lemma rootVec_mem (α : H.root) : rootVec H α ∈ rootSpace H (α.1 : H → K) := α.1.exists_ne_zero.choose_spec.1
omit [CharZero K] [IsKilling K L] [IsTriangularizable K H L] in
private lemma rootVec_ne_zero (α : H.root) : rootVec H α ≠ 0 := α.1.exists_ne_zero.choose_spec.2
private lemma rootVec_killingForm_neg_ne_zero (α : H.root) : killingForm K L (rootVec H α) (rootVec H (negRoot H α)) ≠ 0 := by
  intro h0
  have hker : rootVec H α ∈ LinearMap.ker (killingForm K L) :=
    mem_ker_killingForm_of_mem_rootSpace_of_forall_rootSpace_neg K L H (rootVec_mem H α) fun y hy => by
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' ⟨rootVec H (negRoot H α), rootVec_mem H (negRoot H α)⟩
        (fun h => rootVec_ne_zero H (negRoot H α) (congrArg Subtype.val h))).mp
        (IsKilling.finrank_rootSpace_eq_one (-α.1) (Weight.IsNonZero.neg (H.isNonZero_coe_root α))) ⟨y, hy⟩
      have hyc : y = c • rootVec H (negRoot H α) := (congrArg Subtype.val hc).symm
      rw [hyc, map_smul, h0, smul_zero]
  rw [IsKilling.ker_killingForm_eq_bot] at hker; exact rootVec_ne_zero H α hker
private noncomputable def rootDualVec (α : H.root) : L :=
  (killingForm K L (rootVec H α) (rootVec H (negRoot H α)))⁻¹ • rootVec H (negRoot H α)
omit [CharZero K] in
private lemma rootDualVec_mem (α : H.root) : rootDualVec H α ∈ rootSpace H ((-α.1 : Weight K H L) : H → K) :=
  Submodule.smul_mem _ _ (rootVec_mem H (negRoot H α))
private lemma rootVec_killingForm_dual_self (α : H.root) : killingForm K L (rootVec H α) (rootDualVec H α) = 1 := by
  rw [rootDualVec, map_smul, smul_eq_mul, inv_mul_cancel₀ (rootVec_killingForm_neg_ne_zero H α)]
private lemma rootVec_lie_rootDualVec (α : H.root) :
    ⁅rootVec H α, rootDualVec H α⁆ = ((IsKilling.cartanEquivDual H).symm α.1.toLinear : L) := by
  rw [IsKilling.lie_eq_killingForm_smul_of_mem_rootSpace_of_mem_rootSpace_neg (rootVec_mem H α) (rootDualVec_mem H α),
    rootVec_killingForm_dual_self H α, one_smul]
private noncomputable def cartanRootVec : Fin (Module.finrank K H) ⊕ H.root → L
  | Sum.inl a => (Module.finBasis K H a : L) | Sum.inr α => rootVec H α
private noncomputable def cartanRootDualVec : Fin (Module.finrank K H) ⊕ H.root → L
  | Sum.inl a => ((traceForm K H L).dualBasis (IsKilling.traceForm_cartan_nondegenerate K L H) (Module.finBasis K H) a : L)
  | Sum.inr α => rootDualVec H α
private lemma cartanRoot_killingForm_dual [DecidableEq (Fin (Module.finrank K H) ⊕ H.root)]
    (i j : Fin (Module.finrank K H) ⊕ H.root) : killingForm K L (cartanRootVec H i) (cartanRootDualVec H j) = if i = j then 1 else 0 := by
  have hH : ∀ x : H, (x : L) ∈ rootSpace H (0 : H → K) := fun x => by rw [rootSpace_zero_eq]; exact x.2
  cases i with
  | inl a => cases j with
    | inl b => simp only [cartanRootVec, cartanRootDualVec, Sum.inl.injEq]; exact LinearMap.BilinForm.apply_dualBasis_right (IsKilling.traceForm_cartan_nondegenerate K L H) ⟨fun x y => traceForm_comm K H L x y⟩ (Module.finBasis K H) a b
    | inr β => simp only [cartanRootVec, cartanRootDualVec, reduceCtorEq, ↓reduceIte]; exact killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K L H (hH _) (rootDualVec_mem H β) (by rw [zero_add]; exact Weight.IsNonZero.neg (H.isNonZero_coe_root β))
  | inr α => cases j with
    | inl b => simp only [cartanRootVec, cartanRootDualVec, reduceCtorEq, ↓reduceIte]; exact killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K L H (rootVec_mem H α) (hH _) (by rw [add_zero]; exact H.isNonZero_coe_root α)
    | inr β =>
      by_cases hαβ : α = β
      · subst hαβ; simp [cartanRootVec, cartanRootDualVec, rootVec_killingForm_dual_self]
      · rw [if_neg (by simpa using hαβ)]; exact killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K L H (rootVec_mem H α) (rootDualVec_mem H β) fun hsum => hαβ <| Subtype.ext <| by
          ext x; have hx := congrFun hsum x; simp only [Pi.add_apply, Weight.coe_neg, Pi.neg_apply, Pi.zero_apply] at hx; exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact hx)
private noncomputable def cartanRootBasis : Module.Basis (Fin (Module.finrank K H) ⊕ H.root) K L :=
  Module.Basis.mk (v := cartanRootVec H)
    (by
      classical
      rw [Fintype.linearIndependent_iff]; intro c hc j
      have h0 := congrArg (fun x => killingForm K L x (cartanRootDualVec H j)) hc
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, map_zero, LinearMap.zero_apply, cartanRoot_killingForm_dual, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0; exact h0)
    (by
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
            obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' ⟨rootVec H α, rootVec_mem H α⟩ (fun h => rootVec_ne_zero H α (congrArg Subtype.val h))).mp (IsKilling.finrank_rootSpace_eq_one w hw) ⟨y, hy⟩
            have hyc : y = c • rootVec H α := (congrArg Subtype.val hc).symm
            rw [hyc]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr α, rfl⟩)
      | zero => exact Submodule.zero_mem _ | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂)
/-- **Cartan + Root-Space Decomposition of `casimirEnd`.** -/
theorem casimirEnd_apply_cartan_root_decomp {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] (v : M) :
    casimirEnd K L M v = (∑ a : Fin (Module.finrank K H), ⁅(Module.finBasis K H a : L),
        ⁅((traceForm K H L).dualBasis (IsKilling.traceForm_cartan_nondegenerate K L H) (Module.finBasis K H) a : L), v⁆⁆) +
      ∑ α : H.root, ⁅rootVec H α, ⁅rootDualVec H α, v⁆⁆ := by
  classical
  rw [casimirEnd_eq_sum_dual (M := M) (cartanRootBasis H) (cartanRootDualVec H) (fun i j => by simpa [cartanRootBasis] using cartanRoot_killingForm_dual H i j), LinearMap.sum_apply, Fintype.sum_sum_type]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by simp [cartanRootBasis, cartanRootVec, cartanRootDualVec]
/-- **Highest-Weight Casimir Eigenvalue Theorem:** `casimirEnd v = (⟨lam, lam⟩_K + 2⟨ρ, lam⟩_K) • v`. -/
theorem casimirEnd_apply_highestWeight {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (b : (IsKilling.rootSystem H).Base) (lam : Module.Dual K H) (v : M) (hwt : ∀ h : H, ⁅(h : L), v⁆ = lam h • v)
    (hpos : ∀ α ∈ WeylDimension.posRoots b, ∀ x ∈ rootSpace H (α.1 : H → K), ⁅x, v⁆ = 0) :
    casimirEnd K L M v = (killingDualForm H lam lam + 2 * killingDualForm H (WeylDimension.weylRho b) lam) • v := by
  classical
  let bH := Module.finBasis K H; let bHDual := (traceForm K H L).dualBasis (IsKilling.traceForm_cartan_nondegenerate K L H) bH
  have hcartan : ∑ a : Fin (Module.finrank K H), ⁅(bH a : L), ⁅(bHDual a : L), v⁆⁆ = killingDualForm H lam lam • v := by
    rw [show ∑ a, ⁅(bH a : L), ⁅(bHDual a : L), v⁆⁆ = (∑ a, lam (bH a) * lam (bHDual a)) • v by
      rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun a _ => by rw [hwt (bHDual a), lie_smul, hwt (bH a), smul_smul, mul_comm],
      ← killingDualForm_eq_sum_dual H bH bHDual (fun i j => LinearMap.BilinForm.apply_dualBasis_right (IsKilling.traceForm_cartan_nondegenerate K L H) ⟨fun x y => traceForm_comm K H L x y⟩ bH i j) lam lam]
  have hroots : ∑ α : H.root, ⁅rootVec H α, ⁅rootDualVec H α, v⁆⁆ = (2 * killingDualForm H (WeylDimension.weylRho b) lam) • v := by
    have hterm : ∀ α : H.root, ⁅rootVec H α, ⁅rootDualVec H α, v⁆⁆ = if α ∈ WeylDimension.posRoots b then killingDualForm H α.1.toLinear lam • v else 0 := fun α => by
      by_cases hα : α ∈ WeylDimension.posRoots b
      · rw [if_pos hα, leibniz_lie, rootVec_lie_rootDualVec H α, hpos α hα (rootVec H α) (rootVec_mem H α), lie_zero, add_zero, hwt ((IsKilling.cartanEquivDual H).symm α.1.toLinear), killingDualForm_apply_root]
      · rw [if_neg hα]
        have hneg_pos : negRoot H α ∈ WeylDimension.posRoots b := by rw [WeylDimension.mem_posRoots] at hα ⊢; let _ := (IsKilling.rootSystem H).indexNeg; rw [negRoot_eq_indexNeg H α, RootPairing.Base.IsPos.neg_iff_not]; exact hα
        rw [hpos (negRoot H α) hneg_pos (rootDualVec H α) (rootDualVec_mem H α), lie_zero]
    simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_smul]; congr 1
    have h2rho : (2 : K) • WeylDimension.weylRho b = ∑ α ∈ WeylDimension.posRoots b, α.1.toLinear := by rw [WeylDimension.weylRho, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]; rfl
    rw [show ∑ α ∈ WeylDimension.posRoots b, killingDualForm H α.1.toLinear lam = killingDualForm H (∑ α ∈ WeylDimension.posRoots b, α.1.toLinear) lam by rw [map_sum, LinearMap.sum_apply], ← h2rho, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [casimirEnd_apply_cartan_root_decomp H v, hcartan, hroots, ← add_smul]
/-- Shifted-norm form: `casimirEnd K L M v = (⟨lam + ρ, lam + ρ⟩_K - ⟨ρ, ρ⟩_K) • v`. -/
theorem casimirEnd_apply_highestWeight_shifted {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (b : (IsKilling.rootSystem H).Base) (lam : Module.Dual K H) (v : M) (hwt : ∀ h : H, ⁅(h : L), v⁆ = lam h • v)
    (hpos : ∀ α ∈ WeylDimension.posRoots b, ∀ x ∈ rootSpace H (α.1 : H → K), ⁅x, v⁆ = 0) :
    casimirEnd K L M v = (killingDualForm H (lam + WeylDimension.weylRho b) (lam + WeylDimension.weylRho b) - killingDualForm H (WeylDimension.weylRho b) (WeylDimension.weylRho b)) • v := by
  rw [casimirEnd_apply_highestWeight H b lam v hwt hpos]; congr 1
  set ρ := WeylDimension.weylRho b; simp only [map_add, LinearMap.add_apply]; rw [killingDualForm_symm H lam ρ]; ring
/-- **Global Irreducible Casimir Eigenvalue:** `casimirEnd w = (⟨lam + ρ, lam + ρ⟩_K - ⟨ρ, ρ⟩_K) • w`. -/
theorem casimirEnd_eq_eigenvalue_on_irred {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [LieModule.IsIrreducible K L M] (b : (IsKilling.rootSystem H).Base) (lam : Module.Dual K H) {v : M} (hv : v ≠ 0)
    (hwt : ∀ h : H, ⁅(h : L), v⁆ = lam h • v) (hpos : ∀ α ∈ WeylDimension.posRoots b, ∀ x ∈ rootSpace H (α.1 : H → K), ⁅x, v⁆ = 0) (w : M) :
    casimirEnd K L M w = (killingDualForm H (lam + WeylDimension.weylRho b) (lam + WeylDimension.weylRho b) - killingDualForm H (WeylDimension.weylRho b) (WeylDimension.weylRho b)) • w := by
  simpa using congrArg (fun f : Module.End K M => f w) (casimirEnd_eq_smul_of_isIrreducible hv (casimirEnd_apply_highestWeight_shifted H b lam v hwt hpos))
/-- **Harish-Chandra Linkage:** two nonzero highest-weight vectors in an irreducible module have equal `⟨· + ρ, · + ρ⟩`. -/
theorem highestWeight_shifted_norm_eq_of_isIrreducible {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [LieModule.IsIrreducible K L M] (b : (IsKilling.rootSystem H).Base) (lam mu : Module.Dual K H) {v u : M} (hv : v ≠ 0) (hu : u ≠ 0)
    (hwt_v : ∀ h : H, ⁅(h : L), v⁆ = lam h • v) (hpos_v : ∀ α ∈ WeylDimension.posRoots b, ∀ x ∈ rootSpace H (α.1 : H → K), ⁅x, v⁆ = 0)
    (hwt_u : ∀ h : H, ⁅(h : L), u⁆ = mu h • u) (hpos_u : ∀ α ∈ WeylDimension.posRoots b, ∀ x ∈ rootSpace H (α.1 : H → K), ⁅x, u⁆ = 0) :
    killingDualForm H (mu + WeylDimension.weylRho b) (mu + WeylDimension.weylRho b) = killingDualForm H (lam + WeylDimension.weylRho b) (lam + WeylDimension.weylRho b) :=
  sub_left_inj.mp (smul_left_injective K hu ((casimirEnd_apply_highestWeight_shifted H b mu u hwt_u hpos_u).symm.trans (casimirEnd_eq_eigenvalue_on_irred H b lam hv hwt_v hpos_v u)))
end CartanRootCasimir

/-! ### 3. Weyl-Group Invariance & Humphreys' Strict Norm-Maximality Lemma -/

section WeylInvarianceAndHumphreys
/-- Every `RootPairing.InvariantForm` is invariant under the entire Weyl group. -/
theorem invariantForm_weylGroup_apply {ι K M N : Type*} [CommRing K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {P : RootPairing ι K M N} (B : P.InvariantForm) (w : P.weylGroup) (x y : M) : B.form (w • x) (w • y) = B.form x y := by
  obtain ⟨g, hg⟩ := w
  induction hg using RootPairing.weylGroup.induction generalizing x y with
  | mem i => exact B.isOrthogonal_reflection i x y | one => rfl
  | mul g₁ g₂ _ _ ih₁ ih₂ => exact (ih₁ (g₂ • x) (g₂ • y)).trans (ih₂ x y)

/-- Pairing any weight with a root under an `InvariantForm`: `2 B(α_i, x) = ⟨x, α_i^∨⟩ B(α_i, α_i)`. -/
theorem invariantForm_two_mul_root_apply {ι K M N : Type*} [CommRing K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {P : RootPairing ι K M N} (B : P.InvariantForm) (i : ι) (x : M) :
    2 * B.form (P.root i) x = P.toLinearMap x (P.coroot i) * B.form (P.root i) (P.root i) := by
  have hrefl := B.isOrthogonal_reflection i x (P.root i)
  rw [RootPairing.reflection_apply, RootPairing.reflection_apply_self, LinearMap.map_sub₂, LinearMap.map_smul₂, smul_eq_mul, map_neg, map_neg, mul_neg, neg_sub_neg] at hrefl
  have hsym : B.form (P.root i) x = B.form x (P.root i) := B.symm.eq (P.root i) x
  rw [hsym]; change 2 * B.form x (P.root i) = P.coroot' i x * _; linear_combination -hrefl
/-- **Humphreys' Strict Norm-Maximality Lemma (Invariant-Form Version):** `B(mu + ρ, mu + ρ) < B(lam + ρ, lam + ρ)`. -/
theorem humphreys_strict_norm_maximality {ι F M N : Type*} [Fintype ι] [DecidableEq ι] [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N] {P : RootPairing ι F M N} [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) (B : P.InvariantForm) (hpos : ∀ i ∈ b.support, 0 < B.form (P.root i) (P.root i))
    {lam mu : M} {c : ι → F} (hlam : ∀ i ∈ b.support, 0 ≤ B.form (P.root i) lam)
    (hmu : ∀ i ∈ b.support, 0 ≤ B.form (P.root i) (mu + WeylDimension.weylRho b))
    (hdiff : lam - mu = ∑ i ∈ b.support, c i • P.root i) (hc : ∀ i ∈ b.support, 0 ≤ c i) (hne : lam ≠ mu) :
    B.form (mu + WeylDimension.weylRho b) (mu + WeylDimension.weylRho b) < B.form (lam + WeylDimension.weylRho b) (lam + WeylDimension.weylRho b) := by
  set ρ := WeylDimension.weylRho b
  have hρ_pos : ∀ i ∈ b.support, 0 < B.form (P.root i) ρ := fun i hi => by
    have h2 := invariantForm_two_mul_root_apply B i ρ; rw [WeylDimension.weylRho_pairing_simple hi, one_mul] at h2; linarith [hpos i hi]
  have hex : ∃ i ∈ b.support, 0 < c i := by
    by_contra! hall; apply hne; apply sub_eq_zero.mp; rw [hdiff]
    exact Finset.sum_eq_zero fun i hi => by rw [le_antisymm (hall i hi) (hc i hi), zero_smul]
  have hsub : B.form (lam + ρ) (lam + ρ) - B.form (mu + ρ) (mu + ρ) =
      ∑ i ∈ b.support, c i * (B.form (P.root i) lam + B.form (P.root i) ρ + B.form (P.root i) (mu + ρ)) := by
    have h1 : B.form (lam + ρ) (lam + ρ) - B.form (mu + ρ) (mu + ρ) = B.form (lam - mu) ((lam + ρ) + (mu + ρ)) := by
      have hs1 : B.form ρ lam = B.form lam ρ := B.symm.eq ρ lam; have hs2 : B.form ρ mu = B.form mu ρ := B.symm.eq ρ mu
      have hs3 : B.form mu lam = B.form lam mu := B.symm.eq mu lam
      simp only [LinearMap.map_sub₂, map_add, LinearMap.add_apply]; rw [hs1, hs2, hs3]; ring
    rw [h1, hdiff, map_sum, LinearMap.sum_apply]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_add, map_add]
  have hsum_pos : 0 < B.form (lam + ρ) (lam + ρ) - B.form (mu + ρ) (mu + ρ) := by
    rw [hsub]; refine Finset.sum_pos' (fun i hi => mul_nonneg (hc i hi) (by linarith [hlam i hi, hρ_pos i hi, hmu i hi])) ?_
    obtain ⟨i₀, hi₀, hc₀⟩ := hex; exact ⟨i₀, hi₀, mul_pos hc₀ (by linarith [hlam i₀ hi₀, hρ_pos i₀ hi₀, hmu i₀ hi₀])⟩
  linarith
/-- **Humphreys' Strict Norm-Maximality Lemma (Coroot-Pairing Dominance Form).** -/
theorem humphreys_strict_norm_maximality_of_coroot_nonneg {ι F M N : Type*} [Fintype ι] [DecidableEq ι] [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N] {P : RootPairing ι F M N} [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) (B : P.InvariantForm) (hpos : ∀ i ∈ b.support, 0 < B.form (P.root i) (P.root i))
    {lam mu : M} {c : ι → F} (hlam : ∀ i ∈ b.support, 0 ≤ P.toLinearMap lam (P.coroot i))
    (hmu : ∀ i ∈ b.support, 0 ≤ P.toLinearMap (mu + WeylDimension.weylRho b) (P.coroot i))
    (hdiff : lam - mu = ∑ i ∈ b.support, c i • P.root i) (hc : ∀ i ∈ b.support, 0 ≤ c i) (hne : lam ≠ mu) :
    B.form (mu + WeylDimension.weylRho b) (mu + WeylDimension.weylRho b) < B.form (lam + WeylDimension.weylRho b) (lam + WeylDimension.weylRho b) :=
  humphreys_strict_norm_maximality b B hpos
    (fun i hi => by have := invariantForm_two_mul_root_apply B i lam; linarith [mul_nonneg (hlam i hi) (hpos i hi).le])
    (fun i hi => by have := invariantForm_two_mul_root_apply B i (mu + WeylDimension.weylRho b); linarith [mul_nonneg (hmu i hi) (hpos i hi).le]) hdiff hc hne

section KillingWeylInvariance
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.IsKilling K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]

/-- `killingDualForm H` is orthogonal under every root reflection of `IsKilling.rootSystem H`. -/
theorem killingDualForm_reflection_reflection (α : H.root) (μ ν : Module.Dual K H) :
    killingDualForm H ((IsKilling.rootSystem H).reflection α μ) ((IsKilling.rootSystem H).reflection α ν) = killingDualForm H μ ν := by
  set c : K := killingDualForm H α.1.toLinear α.1.toLinear
  have hc : c ≠ 0 := IsKilling.root_apply_cartanEquivDual_symm_ne_zero (H.isNonZero_coe_root α)
  have hpair : ∀ η : Module.Dual K H, (IsKilling.rootSystem H).coroot' α η = 2 * c⁻¹ * killingDualForm H η α.1.toLinear := fun η => by
    change η (IsKilling.coroot α.1) = _; rw [IsKilling.coroot, map_nsmul, map_smul, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, ← mul_assoc]; rfl
  simp only [RootPairing.reflection_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hpair, IsKilling.rootSystem_root_apply]
  rw [killingDualForm_symm H α.1.toLinear ν, show killingDualForm H α.1.toLinear α.1.toLinear = c from rfl]; field_simp [hc]; ring
/-- `killingDualForm H` packaged as a Mathlib `RootPairing.InvariantForm` on `rootSystem H`. -/
noncomputable def killingInvariantForm : (IsKilling.rootSystem H).InvariantForm where
  form := killingDualForm H; symm := killingDualForm_isSymm H
  ne_zero α := IsKilling.root_apply_cartanEquivDual_symm_ne_zero (H.isNonZero_coe_root α)
  isOrthogonal_reflection α := killingDualForm_reflection_reflection H α
/-- **Weyl-Group Invariance of `killingDualForm H`:** `⟨w • μ, w • ν⟩_K = ⟨μ, ν⟩_K`. -/
theorem killingDualForm_weylGroup_invariant (w : (IsKilling.rootSystem H).weylGroup) (μ ν : Module.Dual K H) :
    killingDualForm H (w • μ) (w • ν) = killingDualForm H μ ν := invariantForm_weylGroup_apply (killingInvariantForm H) w μ ν
end KillingWeylInvariance

section OrderedFieldKilling
variable {F L : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [LieAlgebra.IsKilling F L]
  (H : LieSubalgebra F L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L]

/-- Over any ordered field (`ℚ`, `ℝ`), `killingDualForm H` is positive-definite on `Dual F H`. -/
theorem killingDualForm_pos_of_ne_zero {μ : Module.Dual F H} (hμ : μ ≠ 0) : 0 < killingDualForm H μ μ := by
  let t : H := (IsKilling.cartanEquivDual H).symm μ
  have hsum : killingDualForm H μ μ = ∑ β : H.root, (β.1 t) * (β.1 t) := by
    rw [killingDualForm_eq_traceForm]; change ((killingForm F L).restrict H) t t = _
    rw [← IsKilling.corootForm_rootSystem_eq_killing, RootPairing.corootForm_apply_apply]; rfl
  refine lt_of_le_of_ne (hsum ▸ Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (fun h0 => hμ ?_)
  have hall : ∀ β : H.root, β.1 t = 0 := fun β =>
    mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).mp (hsum.symm.trans h0.symm) β (Finset.mem_univ β))
  have ht : t ∈ LinearMap.ker (traceForm F H L) := by
    rw [LinearMap.mem_ker]; ext x; change ((killingForm F L).restrict H) t x = 0
    rw [← IsKilling.corootForm_rootSystem_eq_killing, RootPairing.corootForm_apply_apply]
    exact Finset.sum_eq_zero fun β _ => by change β.1 t * β.1 x = 0; rw [hall β, zero_mul]
  rw [IsKilling.ker_traceForm_eq_bot_of_isCartanSubalgebra, Submodule.mem_bot] at ht
  exact (IsKilling.cartanEquivDual H).symm.injective (by simpa [t] using ht)
theorem killingDualForm_pos_root (α : H.root) : 0 < killingDualForm H α.1.toLinear α.1.toLinear :=
  killingDualForm_pos_of_ne_zero H fun h0 => IsKilling.root_apply_cartanEquivDual_symm_ne_zero (H.isNonZero_coe_root α)
    (by change killingDualForm H α.1.toLinear α.1.toLinear = 0; rw [h0]; simp)
/-- **Humphreys' Strict Norm-Maximality for `killingDualForm H` over Ordered Fields (`ℚ`, `ℝ`).** -/
theorem killingDualForm_strict_norm_maximality (b : (IsKilling.rootSystem H).Base) {lam mu : Module.Dual F H} {c : H.root → F}
    (hlam : ∀ i ∈ b.support, 0 ≤ lam (IsKilling.coroot i.1)) (hmu : ∀ i ∈ b.support, 0 ≤ (mu + WeylDimension.weylRho b) (IsKilling.coroot i.1))
    (hdiff : lam - mu = ∑ i ∈ b.support, c i • i.1.toLinear) (hc : ∀ i ∈ b.support, 0 ≤ c i) (hne : lam ≠ mu) :
    killingDualForm H (mu + WeylDimension.weylRho b) (mu + WeylDimension.weylRho b) <
      killingDualForm H (lam + WeylDimension.weylRho b) (lam + WeylDimension.weylRho b) := by
  classical
  exact humphreys_strict_norm_maximality_of_coroot_nonneg b (killingInvariantForm H) (fun i _ => killingDualForm_pos_root H i) hlam hmu hdiff hc hne
/-- **Casimir Linkage Obstruction:** no strictly lower `mu` (`mu + ρ` dominant) can also be a highest weight of an irreducible module. -/
theorem irred_no_strictly_lower_dominant_highestWeight {M : Type*} [AddCommGroup M] [Module F M] [LieRingModule L M] [LieModule F L M]
    [LieModule.IsIrreducible F L M] (b : (IsKilling.rootSystem H).Base) {lam mu : Module.Dual F H} {c : H.root → F} {v u : M} (hv : v ≠ 0) (hu : u ≠ 0)
    (hwt_v : ∀ h : H, ⁅(h : L), v⁆ = lam h • v) (hpos_v : ∀ α ∈ WeylDimension.posRoots b, ∀ x ∈ rootSpace H (α.1 : H → F), ⁅x, v⁆ = 0)
    (hwt_u : ∀ h : H, ⁅(h : L), u⁆ = mu h • u) (hpos_u : ∀ α ∈ WeylDimension.posRoots b, ∀ x ∈ rootSpace H (α.1 : H → F), ⁅x, u⁆ = 0)
    (hlam : ∀ i ∈ b.support, 0 ≤ lam (IsKilling.coroot i.1)) (hmu : ∀ i ∈ b.support, 0 ≤ (mu + WeylDimension.weylRho b) (IsKilling.coroot i.1))
    (hdiff : lam - mu = ∑ i ∈ b.support, c i • i.1.toLinear) (hc : ∀ i ∈ b.support, 0 ≤ c i) : mu = lam := by
  by_contra hne
  exact (killingDualForm_strict_norm_maximality H b hlam hmu hdiff hc (Ne.symm hne)).ne
    (highestWeight_shifted_norm_eq_of_isIrreducible H b lam mu hv hu hwt_v hpos_v hwt_u hpos_u)
end OrderedFieldKilling
end WeylInvarianceAndHumphreys

/-! ### 4. Concrete Non-Vacuity Sanity Checks on `sl₂(K)`, `sl₂(ℚ)`, and `sl₂(ℂ)` -/

section ConcreteSL2Checks
abbrev SL2Fund (K : Type*) := Fin 2 → K
section SL2FundModule
variable (K : Type*) [Field K]
local instance sl2FundLieRingModule : LieRingModule (SpecialLinear.sl (Fin 2) K) (SL2Fund K) where
  bracket A v := A.val *ᵥ v
  add_lie _ _ _ := by ext i; simp [Matrix.add_mulVec]
  lie_add _ _ _ := by ext i; simp [Matrix.mulVec_add]
  leibniz_lie A B v := by
    ext i; change (A.val *ᵥ (B.val *ᵥ v)) i = ((A.val * B.val - B.val * A.val) *ᵥ v + B.val *ᵥ (A.val *ᵥ v)) i
    simp [Matrix.sub_mulVec, Matrix.mulVec_mulVec]
local instance sl2FundLieModule : LieModule K (SpecialLinear.sl (Fin 2) K) (SL2Fund K) where
  smul_lie _ _ _ := by ext i; simp
  lie_smul _ _ _ := by ext i; simp
/-- **Concrete Check 1 (`sl₂` Adjoint Casimir = `1 • id`, matching `n(n+2)/8` for `n = 2`):** -/
theorem sl2_adjoint_casimirEnd_eq_id [CharZero K] :
    casimirEnd K (SpecialLinear.sl (Fin 2) K) (SpecialLinear.sl (Fin 2) K) = LinearMap.id :=
  isKilling_casimirOp_adjoint_eq_id (Module.finBasis K (SpecialLinear.sl (Fin 2) K))
private lemma sl2_gen_vals : (sl2GenHK K).val = !![(1 : K), 0; 0, -1] ∧
    (sl2GenEK K).val = !![(0 : K), 1; 0, 0] ∧ (sl2GenFK K).val = !![(0 : K), 0; 1, 0] :=
  ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [sl2GenHK],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [sl2GenEK],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [sl2GenFK]⟩
private noncomputable def sl2ChevBasis : Module.Basis (Fin 3) K (SpecialLinear.sl (Fin 2) K) :=
  (Pi.basisFun K (Fin 3)).map (LinearEquiv.symm
    { toFun := fun A => ![A.val 0 0, A.val 0 1, A.val 1 0]
      invFun := fun v => ⟨!![v 0, v 1; v 2, -v 0], by change Matrix.trace !![v 0, v 1; v 2, -v 0] = 0; simp [Matrix.trace, Fin.sum_univ_two]⟩
      map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl
      left_inv := fun A => by
        have htr : A.val 0 0 + A.val 1 1 = 0 := by simpa [Matrix.traceLinearMap, Matrix.trace, Fin.sum_univ_two] using LinearMap.mem_ker.mp A.2
        apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp; exact (eq_neg_of_add_eq_zero_right htr).symm
      right_inv := fun _ => by ext i; fin_cases i <;> rfl })
/-- **Concrete Check 2 (`sl₂` Fundamental 2D Casimir = `(3/8) • id`, matching `n(n+2)/8` for `n = 1`):** -/
theorem sl2_fund_casimirEnd_eq [CharZero K] :
    casimirEnd K (SpecialLinear.sl (Fin 2) K) (SL2Fund K) = ((3 : K) / 8) • LinearMap.id := by
  obtain ⟨hH, hE, hF⟩ := sl2_gen_vals K
  have h0 : sl2ChevBasis K 0 = sl2GenHK K := Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp [sl2ChevBasis, hH]
  have h1 : sl2ChevBasis K 1 = sl2GenEK K := Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp [sl2ChevBasis, hE]
  have h2 : sl2ChevBasis K 2 = sl2GenFK K := Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp [sl2ChevBasis, hF]
  let f : Fin 3 → SpecialLinear.sl (Fin 2) K := ![((8 : K)⁻¹) • sl2GenHK K, ((4 : K)⁻¹) • sl2GenFK K, ((4 : K)⁻¹) • sl2GenEK K]
  rw [casimirEnd_eq_sum_dual (sl2ChevBasis K) f (fun i j => by fin_cases i <;> fin_cases j <;> simp [f, h0, h1, h2, sl2_killingForm_field, hH, hE, hF])]
  apply LinearMap.ext; intro v; funext k; simp only [Fin.sum_univ_three, LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul]
  change ((sl2ChevBasis K 0).val *ᵥ ((f 0).val *ᵥ v)) k + ((sl2ChevBasis K 1).val *ᵥ ((f 1).val *ᵥ v)) k +
    ((sl2ChevBasis K 2).val *ᵥ ((f 2).val *ᵥ v)) k = (3 : K) / 8 * v k
  fin_cases k <;> (simp [f, h0, h1, h2, hH, hE, hF, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring)
/-- The 2-dimensional fundamental representation of `sl(2, K)` is irreducible. -/
theorem sl2_fund_isIrreducible [CharZero K] : LieModule.IsIrreducible K (SpecialLinear.sl (Fin 2) K) (SL2Fund K) := by
  obtain ⟨-, hE, hF⟩ := sl2_gen_vals K
  refine LieModule.IsIrreducible.mk fun N hN => by
    rw [eq_top_iff]; intro w _
    obtain ⟨v, hvN, hv0⟩ : ∃ v ∈ N, v ≠ 0 := by by_contra! hall; apply hN; rw [eq_bot_iff]; exact fun v hv => hall v hv
    have he0 : ![1, (0 : K)] ∈ N := by
      by_cases hv1 : v 1 = 0
      · have hv0' : v 0 ≠ 0 := fun h => hv0 (by ext i; fin_cases i <;> assumption)
        exact (by ext i; fin_cases i <;> simp [hv1, inv_mul_cancel₀ hv0'] : (v 0)⁻¹ • v = ![1, (0 : K)]) ▸ N.smul_mem (v 0)⁻¹ hvN
      · have hEv : ⁅sl2GenEK K, v⁆ = v 1 • ![1, (0 : K)] := by
          ext i; change ((sl2GenEK K).val *ᵥ v) i = _; fin_cases i <;> simp [hE, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        have hmem := N.smul_mem (v 1)⁻¹ (hEv ▸ (N.lie_mem hvN : ⁅sl2GenEK K, v⁆ ∈ N)); rwa [smul_smul, inv_mul_cancel₀ hv1, one_smul] at hmem
    have he1 : ![(0 : K), 1] ∈ N :=
      (by ext i; change ((sl2GenFK K).val *ᵥ ![(1 : K), 0]) i = _; fin_cases i <;> simp [hF, Matrix.mulVec, dotProduct, Fin.sum_univ_two] :
        ⁅sl2GenFK K, ![(1 : K), 0]⁆ = ![(0 : K), 1]) ▸ (N.lie_mem he0 : ⁅sl2GenFK K, ![(1 : K), 0]⁆ ∈ N)
    rw [show w = w 0 • ![1, (0 : K)] + w 1 • ![(0 : K), 1] by ext i; fin_cases i <;> simp]
    exact N.add_mem (N.smul_mem _ he0) (N.smul_mem _ he1)
private lemma sl2_root_eigen_eq [CharZero K] (c : K) (hc : c ≠ 0) (x : SpecialLinear.sl (Fin 2) K)
    (hx : ⁅sl2GenHK K, x⁆ = c • x) : x.val 0 0 = 0 ∧ x.val 1 1 = 0 ∧ (2 - c) * x.val 0 1 = 0 ∧ (-2 - c) * x.val 1 0 = 0 := by
  obtain ⟨hH, -, -⟩ := sl2_gen_vals K
  have htr : x.val 0 0 + x.val 1 1 = 0 := by simpa [Matrix.traceLinearMap, Matrix.trace, Fin.sum_univ_two] using LinearMap.mem_ker.mp x.2
  have hx00 : x.val 0 0 = 0 := by
    have h := congrArg (fun M : SpecialLinear.sl (Fin 2) K => M.val 0 0) hx
    rw [SpecialLinear.sl_bracket] at h; simp [hH, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h; exact h.resolve_left hc
  refine ⟨hx00, by simpa [hx00] using htr, ?_, ?_⟩
  · have h := congrArg (fun M : SpecialLinear.sl (Fin 2) K => M.val 0 1) hx; rw [SpecialLinear.sl_bracket] at h; simp [hH, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h; linear_combination h
  · have h := congrArg (fun M : SpecialLinear.sl (Fin 2) K => M.val 1 0) hx; rw [SpecialLinear.sl_bracket] at h; simp [hH, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h; linear_combination h
/-- **Concrete Non-Vacuity Check 3:** instantiates `casimirEnd_apply_highestWeight_shifted` on `sl(2, K)` (`⟨λ+ρ, λ+ρ⟩ - ⟨ρ, ρ⟩ = 3/8`). -/
theorem sl2_fund_highestWeight_formula_eq_three_eighths [CharZero K] :
    ∃ (b : (IsKilling.rootSystem (sl2CartanLie K)).Base) (lam : Module.Dual K (sl2CartanLie K)) (v : SL2Fund K),
      v ≠ 0 ∧ (∀ h : sl2CartanLie K, ⁅(h : SpecialLinear.sl (Fin 2) K), v⁆ = lam h • v) ∧
      (∀ α ∈ WeylDimension.posRoots b, ∀ x ∈ rootSpace (sl2CartanLie K) (α.1 : sl2CartanLie K → K), ⁅x, v⁆ = 0) ∧
      killingDualForm (sl2CartanLie K) (lam + WeylDimension.weylRho b) (lam + WeylDimension.weylRho b) -
        killingDualForm (sl2CartanLie K) (WeylDimension.weylRho b) (WeylDimension.weylRho b) = (3 : K) / 8 := by
  obtain ⟨b⟩ := (IsKilling.rootSystem (sl2CartanLie K)).nonempty_base
  obtain ⟨hH, hE, hF⟩ := sl2_gen_vals K; let h0 : sl2CartanLie K := ⟨sl2GenHK K, Submodule.subset_span rfl⟩
  have hroot : ∀ (α : (sl2CartanLie K).root) (x : SpecialLinear.sl (Fin 2) K), x ∈ rootSpace (sl2CartanLie K) (α.1 : sl2CartanLie K → K) →
      (α.1 h0 = 2 ∧ ∃ c : K, x = c • sl2GenEK K) ∨ (α.1 h0 = -2 ∧ ∃ c : K, x = c • sl2GenFK K) := fun α x hx => by
    have hα0 : α.1 h0 ≠ 0 := fun hz => (sl2CartanLie K).isNonZero_coe_root α <| by
      ext ⟨A, hA⟩; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hA
      change α.1 (c • h0) = 0; rw [← Weight.toLinear_apply, map_smul, smul_eq_mul, Weight.toLinear_apply, hz, mul_zero]
    obtain ⟨hx00, hx11, hx01, hx10⟩ := sl2_root_eigen_eq K (α.1 h0) hα0 x (IsKilling.lie_eq_smul_of_mem_rootSpace hx h0)
    obtain ⟨y, hy, hy0⟩ := α.1.exists_ne_zero
    obtain ⟨hy00, hy11, hy01, hy10⟩ := sl2_root_eigen_eq K (α.1 h0) hα0 y (IsKilling.lie_eq_smul_of_mem_rootSpace hy h0)
    have hα2 : α.1 h0 = 2 ∨ α.1 h0 = -2 := by
      by_cases hy01' : y.val 0 1 = 0
      · have hy10' : y.val 1 0 ≠ 0 := fun hz => hy0 (Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp [hy00, hy11, hy01', hz])
        right; linear_combination -((mul_eq_zero.mp hy10).resolve_right hy10')
      · left; linear_combination -((mul_eq_zero.mp hy01).resolve_right hy01')
    rcases hα2 with h2 | hm2
    · exact Or.inl ⟨h2, x.val 0 1, Subtype.ext <| by
        have hx10' : x.val 1 0 = 0 := (mul_eq_zero.mp (h2 ▸ hx10)).resolve_left (by norm_num)
        ext i j; fin_cases i <;> fin_cases j <;> simp [hE, hx00, hx11, hx10']⟩
    · exact Or.inr ⟨hm2, x.val 1 0, Subtype.ext <| by
        have hx01' : x.val 0 1 = 0 := (mul_eq_zero.mp (hm2 ▸ hx01)).resolve_left (by norm_num)
        ext i j; fin_cases i <;> fin_cases j <;> simp [hF, hx00, hx11, hx01']⟩
  have hnot_opp : ∀ α β : (sl2CartanLie K).root, α ∈ WeylDimension.posRoots b → β ∈ WeylDimension.posRoots b → β.1 h0 = -(α.1 h0) → False :=
    fun α β hα hβ hopp => by
      have hneg : β = negRoot (sl2CartanLie K) α := Subtype.ext <| by
        ext ⟨A, hA⟩; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hA; change β.1 (c • h0) = -(α.1 (c • h0))
        rw [← Weight.toLinear_apply, ← Weight.toLinear_apply, map_smul, map_smul, Weight.toLinear_apply, Weight.toLinear_apply, hopp, smul_neg]
      rw [WeylDimension.mem_posRoots] at hα hβ; let _ := (IsKilling.rootSystem (sl2CartanLie K)).indexNeg
      rw [hneg, negRoot_eq_indexNeg, RootPairing.Base.IsPos.neg_iff_not] at hβ; exact hβ hα
  have hsign : (∀ α ∈ WeylDimension.posRoots b, α.1 h0 = 2) ∨ (∀ α ∈ WeylDimension.posRoots b, α.1 h0 = -2) := by
    by_cases hemp : (WeylDimension.posRoots b).Nonempty
    · obtain ⟨α₀, hα₀⟩ := hemp; obtain ⟨x₀, hx₀, -⟩ := α₀.1.exists_ne_zero
      rcases hroot α₀ x₀ hx₀ with ⟨h2, _⟩ | ⟨hm2, _⟩
      · exact Or.inl fun α hα => let ⟨x, hx, _⟩ := α.1.exists_ne_zero; (hroot α x hx).elim And.left fun ⟨h, _⟩ => absurd (by rw [h, h2]) (hnot_opp α₀ α hα₀ hα)
      · exact Or.inr fun α hα => let ⟨x, hx, _⟩ := α.1.exists_ne_zero; (hroot α x hx).elim (fun ⟨h, _⟩ => absurd (by rw [h, hm2, neg_neg]) (hnot_opp α₀ α hα₀ hα)) And.left
    · exact Or.inl fun α hα => absurd ⟨α, hα⟩ hemp
  let lamPlus : Module.Dual K (sl2CartanLie K) := { toFun := fun h => h.1.val 0 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have finish : ∀ (lam : Module.Dual K (sl2CartanLie K)) (v : SL2Fund K), v ≠ 0 →
      (∀ h : sl2CartanLie K, ⁅(h : SpecialLinear.sl (Fin 2) K), v⁆ = lam h • v) →
      (∀ α ∈ WeylDimension.posRoots b, ∀ x ∈ rootSpace (sl2CartanLie K) (α.1 : sl2CartanLie K → K), ⁅x, v⁆ = 0) →
      killingDualForm (sl2CartanLie K) (lam + WeylDimension.weylRho b) (lam + WeylDimension.weylRho b) -
        killingDualForm (sl2CartanLie K) (WeylDimension.weylRho b) (WeylDimension.weylRho b) = (3 : K) / 8 :=
    fun lam v hv hwt hpos => smul_left_injective K hv <|
      (casimirEnd_apply_highestWeight_shifted (sl2CartanLie K) b lam v hwt hpos).symm.trans (by rw [sl2_fund_casimirEnd_eq]; rfl)
  rcases hsign with hEpos | hFpos
  · let v : SL2Fund K := ![(1 : K), 0]; have hv : v ≠ 0 := fun hz => one_ne_zero (congrFun hz 0)
    have hwt : ∀ h : sl2CartanLie K, ⁅(h : SpecialLinear.sl (Fin 2) K), v⁆ = lamPlus h • v := by
      rintro ⟨A, hA⟩; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hA; ext i; change ((c • sl2GenHK K).val *ᵥ v) i = (c • sl2GenHK K).val 0 0 * v i; fin_cases i <;> simp [v, hH, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hpos : ∀ α ∈ WeylDimension.posRoots b, ∀ x ∈ rootSpace (sl2CartanLie K) (α.1 : sl2CartanLie K → K), ⁅x, v⁆ = 0 :=
      fun α hα x hx => (hroot α x hx).elim (fun ⟨_, c, hx'⟩ => hx' ▸ by ext i; change ((c • sl2GenEK K).val *ᵥ v) i = 0; fin_cases i <;> simp [v, hE, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
        fun ⟨hm2, _⟩ => by exfalso; have := (hEpos α hα).symm.trans hm2; norm_num at this
    exact ⟨b, lamPlus, v, hv, hwt, hpos, finish lamPlus v hv hwt hpos⟩
  · let v : SL2Fund K := ![(0 : K), 1]; have hv : v ≠ 0 := fun hz => one_ne_zero (congrFun hz 1)
    have hwt : ∀ h : sl2CartanLie K, ⁅(h : SpecialLinear.sl (Fin 2) K), v⁆ = (-lamPlus) h • v := by
      rintro ⟨A, hA⟩; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hA; ext i; change ((c • sl2GenHK K).val *ᵥ v) i = -((c • sl2GenHK K).val 0 0) * v i; fin_cases i <;> simp [v, hH, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hpos : ∀ α ∈ WeylDimension.posRoots b, ∀ x ∈ rootSpace (sl2CartanLie K) (α.1 : sl2CartanLie K → K), ⁅x, v⁆ = 0 :=
      fun α hα x hx => (hroot α x hx).elim (fun ⟨h2, _⟩ => by exfalso; have := (hFpos α hα).symm.trans h2; norm_num at this)
        fun ⟨_, c, hx'⟩ => hx' ▸ by ext i; change ((c • sl2GenFK K).val *ᵥ v) i = 0; fin_cases i <;> simp [v, hF, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact ⟨b, -lamPlus, v, hv, hwt, hpos, finish (-lamPlus) v hv hwt hpos⟩
end SL2FundModule
/-- Concrete specializations over `ℂ` and `ℚ`: `sl₂` adjoint Casimir `= id` and fundamental 2D eigenvalue `3/8`. -/
theorem sl2_complex_casimir_checks : casimirEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) (SpecialLinear.sl (Fin 2) ℂ) = LinearMap.id ∧
    (∃ (b : (IsKilling.rootSystem (sl2CartanLie ℂ)).Base) (lam : Module.Dual ℂ (sl2CartanLie ℂ)),
      killingDualForm (sl2CartanLie ℂ) (lam + WeylDimension.weylRho b) (lam + WeylDimension.weylRho b) -
        killingDualForm (sl2CartanLie ℂ) (WeylDimension.weylRho b) (WeylDimension.weylRho b) = (3 : ℂ) / 8) := by
  obtain ⟨b, lam, _, _, _, _, heq⟩ := sl2_fund_highestWeight_formula_eq_three_eighths ℂ; exact ⟨sl2_adjoint_casimirEnd_eq_id ℂ, b, lam, heq⟩
theorem sl2_rat_casimir_checks : casimirEnd ℚ (SpecialLinear.sl (Fin 2) ℚ) (SpecialLinear.sl (Fin 2) ℚ) = LinearMap.id ∧
    (∃ (b : (IsKilling.rootSystem (sl2CartanLie ℚ)).Base) (lam : Module.Dual ℚ (sl2CartanLie ℚ)),
      killingDualForm (sl2CartanLie ℚ) (lam + WeylDimension.weylRho b) (lam + WeylDimension.weylRho b) -
        killingDualForm (sl2CartanLie ℚ) (WeylDimension.weylRho b) (WeylDimension.weylRho b) = (3 : ℚ) / 8) := by
  obtain ⟨b, lam, _, _, _, _, heq⟩ := sl2_fund_highestWeight_formula_eq_three_eighths ℚ; exact ⟨sl2_adjoint_casimirEnd_eq_id ℚ, b, lam, heq⟩
end ConcreteSL2Checks
end EverythingIsALie.Lie.Representations