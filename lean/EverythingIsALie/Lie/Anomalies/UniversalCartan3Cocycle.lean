/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic
import EverythingIsALie.Lie.Anomalies.IsKillingChevalleyBridge

/-!
# Universal Cartan 3-Cocycle (`H³(L, K) ≠ 0`), Center Triviality & Perfectness

Proves unconditionally for EVERY finite-dimensional Mathlib `[LieAlgebra.IsKilling K L]` over
ANY characteristic-zero field `K` (`A_n, B_n, C_n, D_n, G₂, F₄, E₆, E₇, E₈` and all semisimple
direct sums):
1. **Universal Center Triviality, Perfectness & `H¹(L, K) = 0` (`Section 2`):**
   `isKilling_center_eq_bot`, `isKilling_lieCenter_eq_bot`, `isKilling_derived_eq_top`,
   `isKilling_derivedSeries_one_eq_top`, `isKilling_H1_trivial_coeffs_eq_zero`,
   `isKilling_lieHom_to_abelian_eq_zero`, `isKilling_lieHom_to_field_eq_zero`.
2. **Universal Chevalley–Eilenberg Complex & Cartan 3-Cocycle (`Section 3`):**
   `ceDiff1K`, `ceDiff2K`, `ceDiff3K`, `ceDiff2K_ceDiff1K_eq_zero`, `ceDiff3K_ceDiff2K_eq_zero`,
   `cartan3CocycleK`, total skew-symmetry, and exact 4-argument closure (`cartan3CocycleK_closed`).
3. **Unconditional Non-Triviality of `H³(L, K)` via Casimir Contraction (`Section 4`):**
   `casimirPairing3` evaluates to `(Module.finrank K L : K)` on `cartan3CocycleK` and to `0` on
   every `ceDiff2K β` (`IsAlternatingBilin β`), yielding `isKilling_cartan3Cocycle_not_coboundary`
   and `isKilling_H3_nontrivial` for every `[Nontrivial L]`.
4. **Concrete Non-Vacuity Instantiations & Abelian Contrast (`Section 5`):**
   `sl (Fin 2) K` (`ℂ`, `ℚ`: pairing `= 3`), `sl (Fin 3) ℚ` (pairing `= 8`), and
   `abelian_cartan3Cocycle_trivial`.
-/

namespace EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Algebras
open LieAlgebra
open scoped BigOperators

/-! ### 1. Self-Contained Killing-Dual Basis & Adjoint Casimir Identity -/

section KillingFormBasic
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

private theorem kf_symm (x y : L) : killingForm K L x y = killingForm K L y x :=
  LieModule.traceForm_comm K L L x y
private theorem kf_lie_left (x y z : L) : killingForm K L ⁅x, y⁆ z = -killingForm K L y ⁅x, z⁆ :=
  LieModule.traceForm_apply_lie_apply' K L L x y z
private theorem kf_assoc (x y z : L) : killingForm K L ⁅x, y⁆ z = killingForm K L x ⁅y, z⁆ := by
  rw [← lie_skew x y, map_neg, LinearMap.neg_apply, kf_lie_left, neg_neg]
end KillingFormBasic

section KillingCasimirInternal
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [LieAlgebra.IsKilling K L]

private theorem kf_eq_zero_of_forall [FiniteDimensional K L] {x : L}
    (hx : ∀ y : L, killingForm K L x y = 0) : x = 0 :=
  ((killingForm K L).toDual (LieAlgebra.IsKilling.killingForm_nondegenerate K L)).injective
    ((LinearMap.ext hx).trans (map_zero _).symm)

private noncomputable def kfDualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) : Module.Basis ι K L :=
  (killingForm K L).dualBasis (LieAlgebra.IsKilling.killingForm_nondegenerate K L) b
private theorem kf_dual_basis {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K L) (i j : ι) :
    killingForm K L (kfDualBasis b i) (b j) = if i = j then 1 else 0 := by
  simpa [kfDualBasis, eq_comm] using
    LinearMap.BilinForm.apply_dualBasis_left (LieAlgebra.IsKilling.killingForm_nondegenerate K L) b i j
private theorem kf_basis_dual {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K L) (i j : ι) :
    killingForm K L (b i) (kfDualBasis b j) = if i = j then 1 else 0 := by
  rw [kf_symm, kf_dual_basis]; simp [eq_comm]
private theorem kfDualBasis_invol {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K L) :
    kfDualBasis (kfDualBasis b) = b :=
  LinearMap.BilinForm.dualBasis_dualBasis (LieAlgebra.IsKilling.killingForm_nondegenerate K L)
    (LinearMap.BilinForm.isSymm_def.mpr fun x y => kf_symm (K := K) x y) b
private theorem kf_dual_sum_left {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K L) (x : L) :
    ∑ i : ι, killingForm K L (b i) x • kfDualBasis b i = x := by
  have hrepr : ∀ i : ι, killingForm K L (b i) x = (kfDualBasis b).repr x i := fun i => by
    rw [kfDualBasis, LinearMap.BilinForm.dualBasis_repr_apply, kf_symm]
  simp_rw [hrepr]; exact (kfDualBasis b).sum_repr x
private theorem kf_dual_sum_right {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K L) (x : L) :
    ∑ i : ι, killingForm K L x (kfDualBasis b i) • b i = x := by
  simpa [kfDualBasis_invol, kf_symm] using kf_dual_sum_left (kfDualBasis b) x
private theorem kf_basis_repr {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K L) (x : L) (i : ι) :
    b.repr x i = killingForm K L (kfDualBasis b i) x := by
  have h := LinearMap.BilinForm.dualBasis_repr_apply
    (LieAlgebra.IsKilling.killingForm_nondegenerate K L) (kfDualBasis b) x i
  rw [show (killingForm K L).dualBasis (LieAlgebra.IsKilling.killingForm_nondegenerate K L)
    (kfDualBasis b) = b from kfDualBasis_invol b] at h; rw [h, kf_symm]

private theorem kf_sum_lie_dual_antisymm {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module K M] (b : Module.Basis ι K L) (Φ : L →ₗ[K] L →ₗ[K] M) (x : L) :
    ∑ i : ι, Φ ⁅x, b i⁆ (kfDualBasis b i) + ∑ i : ι, Φ (b i) ⁅x, kfDualBasis b i⁆ = 0 := by
  have h1 : ∑ i : ι, Φ ⁅x, b i⁆ (kfDualBasis b i) =
      ∑ j : ι, ∑ i : ι, killingForm K L ⁅x, b i⁆ (kfDualBasis b j) • Φ (b j) (kfDualBasis b i) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← kf_dual_sum_right b ⁅x, b i⁆]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have h2 : ∑ i : ι, Φ (b i) ⁅x, kfDualBasis b i⁆ =
      ∑ j : ι, ∑ i : ι, killingForm K L (b i) ⁅x, kfDualBasis b j⁆ • Φ (b j) (kfDualBasis b i) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← kf_dual_sum_left b ⁅x, kfDualBasis b j⁆]; simp only [map_sum, map_smul]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_; rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ => by
    rw [← add_smul, kf_lie_left, kf_symm (b i) ⁅x, kfDualBasis b j⁆, neg_add_cancel, zero_smul]

private theorem kf_casimir_ad_eq_id [FiniteDimensional K L] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (x : L) : ∑ i : ι, ⁅b i, ⁅kfDualBasis b i, x⁆⁆ = x := by
  have hpair : ∀ y : L,
      killingForm K L (∑ i : ι, ⁅b i, ⁅kfDualBasis b i, x⁆⁆) y = killingForm K L x y := fun y => by
    rw [map_sum, LinearMap.sum_apply]
    have hterm : ∀ i : ι, killingForm K L ⁅b i, ⁅kfDualBasis b i, x⁆⁆ y =
        killingForm K L (kfDualBasis b i) ⁅x, ⁅y, b i⁆⁆ := fun i => by
      calc killingForm K L ⁅b i, ⁅kfDualBasis b i, x⁆⁆ y
          = -killingForm K L ⁅kfDualBasis b i, x⁆ ⁅b i, y⁆ := kf_lie_left _ _ _
        _ = killingForm K L ⁅x, kfDualBasis b i⁆ ⁅b i, y⁆ := by
            rw [← lie_skew (kfDualBasis b i) x, map_neg, LinearMap.neg_apply, neg_neg]
        _ = -killingForm K L (kfDualBasis b i) ⁅x, ⁅b i, y⁆⁆ := kf_lie_left _ _ _
        _ = killingForm K L (kfDualBasis b i) ⁅x, ⁅y, b i⁆⁆ := by
            rw [← lie_skew (b i) y, lie_neg, map_neg, neg_neg]
    simp_rw [hterm]
    have htr : ∑ i : ι, killingForm K L (kfDualBasis b i) ⁅x, ⁅y, b i⁆⁆ =
        Matrix.trace (LinearMap.toMatrix b b (LieAlgebra.ad K L x ∘ₗ LieAlgebra.ad K L y)) := by
      simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, LinearMap.comp_apply, LieAlgebra.ad_apply]
      exact Finset.sum_congr rfl fun i _ => (kf_basis_repr b _ i).symm
    rw [htr, ← LinearMap.trace_eq_matrix_trace K b, ← killingForm_apply_apply]
  exact sub_eq_zero.mp (kf_eq_zero_of_forall (K := K) fun y => by
    rw [map_sub, LinearMap.sub_apply, hpair y, sub_self])

private theorem kf_casimir_ad_dual_eq_id [FiniteDimensional K L] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι K L) (x : L) :
    ∑ i : ι, ⁅kfDualBasis b i, ⁅b i, x⁆⁆ = x := by
  simpa [kfDualBasis_invol] using kf_casimir_ad_eq_id (kfDualBasis b) x
end KillingCasimirInternal

/-! ### 2. Universal Center Triviality, Perfectness `[L, L] = ⊤`, and `H¹(L, K) = 0` -/

section UniversalStructure
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.IsKilling K L]

/-- **Universal Center Triviality:** Every central element `z` of `[LieAlgebra.IsKilling K L]` is `0`. -/
theorem isKilling_center_eq_bot (K : Type*) [Field K] {L : Type*} [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieAlgebra.IsKilling K L] (z : L) (hz : ∀ x : L, ⁅z, x⁆ = 0) : z = 0 := by
  apply kf_eq_zero_of_forall (K := K); intro y
  rw [killingForm_apply_apply, show LieAlgebra.ad K L z = 0 from LinearMap.ext hz, LinearMap.zero_comp, map_zero]
/-- **Universal Mathlib Center Ideal Triviality:** `LieAlgebra.center K L = ⊥`. -/
theorem isKilling_lieCenter_eq_bot : LieAlgebra.center K L = ⊥ := by
  ext z; simp only [LieModule.mem_maxTrivSubmodule, LieSubmodule.mem_bot]
  exact ⟨fun hz => isKilling_center_eq_bot K z fun x => by rw [← lie_skew z x, hz x, neg_zero],
    fun hz x => by rw [hz, lie_zero]⟩
/-- **Universal Perfectness (Span):** Every `x : L` is a finite sum of brackets via Casimir. -/
theorem isKilling_derived_eq_top : Submodule.span K {z : L | ∃ a b : L, ⁅a, b⁆ = z} = ⊤ := by
  rw [eq_top_iff]; intro x _; let b := Module.finBasis K L; rw [← kf_casimir_ad_eq_id b x]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨b i, ⁅kfDualBasis b i, x⁆, rfl⟩
/-- **Universal Perfectness (Mathlib Derived Series):** `LieAlgebra.derivedSeries K L 1 = ⊤`. -/
theorem isKilling_derivedSeries_one_eq_top : LieAlgebra.derivedSeries K L 1 = ⊤ := by
  rw [eq_top_iff]; intro x _; let b := Module.finBasis K L; rw [← kf_casimir_ad_eq_id b x]
  change (∑ i, ⁅b i, ⁅kfDualBasis b i, x⁆⁆) ∈ ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆
  exact Submodule.sum_mem _ fun i _ => LieSubmodule.lie_mem_lie trivial trivial
/-- **Universal Trivial-Coefficient `H¹(L, K) = 0`:** Every 1-cocycle `α : L →ₗ[K] K` vanishes. -/
theorem isKilling_H1_trivial_coeffs_eq_zero (α : L →ₗ[K] K) (hα : ∀ x y : L, α ⁅x, y⁆ = 0) : α = 0 := by
  ext x; let b := Module.finBasis K L; rw [← kf_casimir_ad_eq_id b x, map_sum]
  exact Finset.sum_eq_zero fun i _ => hα (b i) ⁅kfDualBasis b i, x⁆
/-- Every Lie homomorphism from `[LieAlgebra.IsKilling K L]` into an abelian Lie algebra is `0`. -/
theorem isKilling_lieHom_to_abelian_eq_zero {A : Type*} [LieRing A] [LieAlgebra K A]
    [IsLieAbelian A] (f : L →ₗ⁅K⁆ A) : f = 0 := by
  ext x; let b := Module.finBasis K L; rw [← kf_casimir_ad_eq_id b x, map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [f.map_lie, trivial_lie_zero]
/-- Every Lie homomorphism `L →ₗ⁅K⁆ K` into the abelian scalar Lie algebra `K` is `0`. -/
theorem isKilling_lieHom_to_field_eq_zero :
    letI : LieRing K := LieRing.ofAssociativeRing
    letI : LieAlgebra K K := LieAlgebra.ofAssociativeAlgebra
    ∀ f : L →ₗ⁅K⁆ K, f = 0 := by
  let _ : LieRing K := LieRing.ofAssociativeRing
  let _ : LieAlgebra K K := LieAlgebra.ofAssociativeAlgebra
  have _ : IsLieAbelian K := ⟨fun a b => by change a * b - b * a = 0; rw [mul_comm, sub_self]⟩
  exact fun f => isKilling_lieHom_to_abelian_eq_zero f
end UniversalStructure

/-! ### 3. Universal Chevalley–Eilenberg Complex & Cartan 3-Cocycle -/

section ChevalleyEilenbergUniversal
variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]

/-- Alternating bilinear 2-cochain predicate (`β x x = 0` for all `x`). -/
def IsAlternatingBilin (β : L →ₗ[K] L →ₗ[K] K) : Prop := ∀ x : L, β x x = 0

theorem isAlternatingBilin_skew {β : L →ₗ[K] L →ₗ[K] K} (hβ : IsAlternatingBilin β) (x y : L) :
    β y x = -β x y := by
  have h := hβ (x + y); simp only [map_add, LinearMap.add_apply, hβ x, hβ y, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Trivial-coefficient CE differential `d¹` on 1-cochains: `(d¹ α)(x, y) = -α ⁅x, y⁆`. -/
def ceDiff1K (α : L →ₗ[K] K) : L →ₗ[K] L →ₗ[K] K where
  toFun x := { toFun := fun y => -α ⁅x, y⁆
               map_add' := fun _ _ => by simp only [lie_add, map_add, neg_add]
               map_smul' := fun _ _ => by simp only [lie_smul, map_smul, smul_eq_mul, RingHom.id_apply, mul_neg] }
  map_add' _ _ := LinearMap.ext fun _ => by simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_lie, map_add, neg_add]
  map_smul' _ _ := LinearMap.ext fun _ => by simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_lie, map_smul, smul_eq_mul, RingHom.id_apply, mul_neg]

theorem ceDiff1K_alternating (α : L →ₗ[K] K) : IsAlternatingBilin (ceDiff1K α) := fun x => by
  change -α ⁅x, x⁆ = 0; rw [lie_self, map_zero, neg_zero]

/-- Trivial-coefficient CE differential `d²` on 2-cochains. -/
def ceDiff2K (β : L →ₗ[K] L →ₗ[K] K) (x y z : L) : K := -(β ⁅x, y⁆ z + β ⁅y, z⁆ x + β ⁅z, x⁆ y)
/-- Trivial-coefficient CE differential `d³` on 3-cochains. -/
def ceDiff3K (ω : L → L → L → K) (w x y z : L) : K :=
  -ω ⁅w, x⁆ y z + ω ⁅w, y⁆ x z - ω ⁅w, z⁆ x y - ω ⁅x, y⁆ w z + ω ⁅x, z⁆ w y - ω ⁅y, z⁆ w x

/-- **CE Complex Identity `d² ∘ d¹ = 0`** over any commutative ring `K`. -/
theorem ceDiff2K_ceDiff1K_eq_zero (α : L →ₗ[K] K) (x y z : L) : ceDiff2K (ceDiff1K α) x y z = 0 := by
  change -(-α ⁅⁅x, y⁆, z⁆ + -α ⁅⁅y, z⁆, x⁆ + -α ⁅⁅z, x⁆, y⁆) = 0
  have hjac : ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
    rw [← lie_skew ⁅x, y⁆ z, ← lie_skew ⁅y, z⁆ x, ← lie_skew ⁅z, x⁆ y]
    calc -⁅z, ⁅x, y⁆⁆ + -⁅x, ⁅y, z⁆⁆ + -⁅y, ⁅z, x⁆⁆ = -(⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆) := by abel
      _ = 0 := by rw [lie_jacobi x y z, neg_zero]
  have h0 : α ⁅⁅x, y⁆, z⁆ + α ⁅⁅y, z⁆, x⁆ + α ⁅⁅z, x⁆, y⁆ = 0 := by rw [← map_add, ← map_add, hjac, map_zero]
  linear_combination h0

/-- **CE Complex Identity `d³ ∘ d² = 0`** for every alternating bilinear 2-cochain `β`. -/
theorem ceDiff3K_ceDiff2K_eq_zero (β : L →ₗ[K] L →ₗ[K] K) (hβ : IsAlternatingBilin β) (w x y z : L) :
    ceDiff3K (ceDiff2K β) w x y z = 0 := by
  unfold ceDiff3K ceDiff2K
  have hsk1 := isAlternatingBilin_skew hβ ⁅y, z⁆ ⁅w, x⁆
  have hsk2 := isAlternatingBilin_skew hβ ⁅x, z⁆ ⁅w, y⁆
  have hsk3 := isAlternatingBilin_skew hβ ⁅x, y⁆ ⁅w, z⁆
  have hjac : ∀ a b c d : L, β ⁅a, ⁅b, c⁆⁆ d + β ⁅b, ⁅c, a⁆⁆ d + β ⁅c, ⁅a, b⁆⁆ d = 0 := fun a b c d => by
    rw [← LinearMap.add_apply, ← LinearMap.add_apply, ← map_add, ← map_add, lie_jacobi a b c, map_zero, LinearMap.zero_apply]
  have jw := hjac x y z w; have jx := hjac w y z x; have jy := hjac w z x y; have jz := hjac w x y z
  have s1 : β ⁅⁅w, x⁆, y⁆ z = -β ⁅y, ⁅w, x⁆⁆ z := by rw [← lie_skew ⁅w, x⁆ y, map_neg, LinearMap.neg_apply]
  have s2 : β ⁅⁅w, y⁆, x⁆ z = β ⁅x, ⁅y, w⁆⁆ z := by rw [← lie_skew ⁅w, y⁆ x, ← lie_skew w y, lie_neg, neg_neg]
  have s3 : β ⁅⁅x, y⁆, w⁆ z = -β ⁅w, ⁅x, y⁆⁆ z := by rw [← lie_skew ⁅x, y⁆ w, map_neg, LinearMap.neg_apply]
  have s4 : β ⁅y, ⁅w, z⁆⁆ x = -β ⁅y, ⁅z, w⁆⁆ x := by rw [← lie_skew w z, lie_neg, map_neg, LinearMap.neg_apply]
  have s5 : β ⁅⁅y, z⁆, w⁆ x = -β ⁅w, ⁅y, z⁆⁆ x := by rw [← lie_skew ⁅y, z⁆ w, map_neg, LinearMap.neg_apply]
  have s6 : β ⁅⁅w, z⁆, x⁆ y = -β ⁅x, ⁅w, z⁆⁆ y := by rw [← lie_skew ⁅w, z⁆ x, map_neg, LinearMap.neg_apply]
  have s7 : β ⁅⁅x, z⁆, w⁆ y = β ⁅w, ⁅z, x⁆⁆ y := by rw [← lie_skew ⁅x, z⁆ w, ← lie_skew x z, lie_neg, neg_neg]
  have s8 : β ⁅z, ⁅w, x⁆⁆ y = -β ⁅z, ⁅x, w⁆⁆ y := by rw [← lie_skew w x, lie_neg, map_neg, LinearMap.neg_apply]
  have s9 : β ⁅y, ⁅x, z⁆⁆ w = -β ⁅y, ⁅z, x⁆⁆ w := by rw [← lie_skew x z, lie_neg, map_neg, LinearMap.neg_apply]
  rw [hsk1, hsk2, hsk3, s1, s2, s3, s4, s5, s6, s7, s8, s9]; linear_combination jw - jx - jy - jz
end ChevalleyEilenbergUniversal

section UniversalCartan3CocycleDef
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- **Universal Cartan–WZW 3-Cocycle** `ω₃(x, y, z) = killingForm K L ⁅x, y⁆ z`. -/
noncomputable def cartan3CocycleK (x y z : L) : K := killingForm K L ⁅x, y⁆ z

theorem cartan3CocycleK_self_12 (x z : L) : cartan3CocycleK (K := K) x x z = 0 := by
  unfold cartan3CocycleK; rw [lie_self, map_zero, LinearMap.zero_apply]
theorem cartan3CocycleK_cyclic (x y z : L) :
    cartan3CocycleK (K := K) x y z = cartan3CocycleK (K := K) y z x := by
  unfold cartan3CocycleK; rw [kf_assoc, kf_symm]
theorem cartan3CocycleK_self_23 (x y : L) : cartan3CocycleK (K := K) x y y = 0 := by
  rw [cartan3CocycleK_cyclic, cartan3CocycleK_self_12]
theorem cartan3CocycleK_self_13 (x y : L) : cartan3CocycleK (K := K) x y x = 0 := by
  rw [cartan3CocycleK_cyclic, cartan3CocycleK_cyclic, cartan3CocycleK_self_12]
theorem cartan3CocycleK_skew_12 (x y z : L) :
    cartan3CocycleK (K := K) y x z = -cartan3CocycleK (K := K) x y z := by
  unfold cartan3CocycleK; rw [← lie_skew y x, map_neg, LinearMap.neg_apply]
theorem cartan3CocycleK_skew_23 (x y z : L) :
    cartan3CocycleK (K := K) x z y = -cartan3CocycleK (K := K) x y z := by
  rw [cartan3CocycleK_cyclic, cartan3CocycleK_skew_12, ← cartan3CocycleK_cyclic]

/-- **Universal Exact Closure of the Cartan 3-Cocycle (`d³ ω₃ = 0`):**
For EVERY Lie algebra `L` over ANY field `K`, `ceDiff3K cartan3CocycleK w x y z = 0`. -/
theorem cartan3CocycleK_closed (w x y z : L) : ceDiff3K (cartan3CocycleK (K := K)) w x y z = 0 := by
  unfold ceDiff3K cartan3CocycleK
  have t1 : killingForm K L ⁅⁅w, x⁆, y⁆ z = killingForm K L w ⁅x, ⁅y, z⁆⁆ := by rw [kf_assoc, kf_assoc]
  have t2 : killingForm K L ⁅⁅w, y⁆, x⁆ z = -killingForm K L w ⁅y, ⁅z, x⁆⁆ := by
    rw [kf_assoc, kf_assoc, ← lie_skew x z, lie_neg, map_neg]
  have t3 : killingForm K L ⁅⁅w, z⁆, x⁆ y = killingForm K L w ⁅z, ⁅x, y⁆⁆ := by rw [kf_assoc, kf_assoc]
  have t4 : killingForm K L ⁅⁅x, y⁆, w⁆ z = killingForm K L w ⁅z, ⁅x, y⁆⁆ := by rw [kf_assoc, kf_symm, kf_assoc]
  have t5 : killingForm K L ⁅⁅x, z⁆, w⁆ y = -killingForm K L w ⁅y, ⁅z, x⁆⁆ := by
    rw [kf_assoc, kf_symm, kf_assoc, ← lie_skew x z, lie_neg, map_neg]
  have t6 : killingForm K L ⁅⁅y, z⁆, w⁆ x = killingForm K L w ⁅x, ⁅y, z⁆⁆ := by rw [kf_assoc, kf_symm, kf_assoc]
  rw [t1, t2, t3, t4, t5, t6]
  have hjac : killingForm K L w ⁅x, ⁅y, z⁆⁆ + killingForm K L w ⁅y, ⁅z, x⁆⁆ +
      killingForm K L w ⁅z, ⁅x, y⁆⁆ = 0 := by rw [← map_add, ← map_add, lie_jacobi x y z, map_zero]
  linear_combination -2 * hjac
end UniversalCartan3CocycleDef

/-! ### 4. Unconditional Non-Triviality of `H³(L, K)` via Casimir Contraction -/

section UniversalH3Nontriviality
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.IsKilling K L]

/-- **Casimir 3-Cochain Contraction Functional** `∑ i j, ω (b i) (b j) ⁅bDual j, bDual i⁆`. -/
noncomputable def casimirPairing3 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (ω : L → L → L → K) : K :=
  ∑ i : ι, ∑ j : ι, ω (b i) (b j) ⁅kfDualBasis b j, kfDualBasis b i⁆

/-- **Step A:** On `cartan3CocycleK`, the Casimir contraction equals `(Fintype.card ι : K)`. -/
theorem casimirPairing3_cartan3CocycleK {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) : casimirPairing3 b (cartan3CocycleK (K := K)) = (Fintype.card ι : K) := by
  unfold casimirPairing3 cartan3CocycleK
  calc ∑ i : ι, ∑ j : ι, killingForm K L ⁅b i, b j⁆ ⁅kfDualBasis b j, kfDualBasis b i⁆
      = ∑ i : ι, ∑ j : ι, killingForm K L (b i) ⁅b j, ⁅kfDualBasis b j, kfDualBasis b i⁆⁆ :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => kf_assoc _ _ _
    _ = ∑ i : ι, killingForm K L (b i) (∑ j : ι, ⁅b j, ⁅kfDualBasis b j, kfDualBasis b i⁆⁆) :=
        Finset.sum_congr rfl fun i _ => (map_sum (killingForm K L (b i)) _ _).symm
    _ = ∑ i : ι, killingForm K L (b i) (kfDualBasis b i) :=
        Finset.sum_congr rfl fun i _ => by rw [kf_casimir_ad_eq_id b (kfDualBasis b i)]
    _ = ∑ _i : ι, (1 : K) := Finset.sum_congr rfl fun i _ => by simp [kf_basis_dual]
    _ = (Fintype.card ι : K) := by simp

/-- On `Module.finBasis K L`, `casimirPairing3` evaluates `cartan3CocycleK` to `dim_K L`. -/
theorem casimirPairing3_finBasis_cartan3CocycleK :
    casimirPairing3 (Module.finBasis K L) (cartan3CocycleK (K := K)) = (Module.finrank K L : K) := by
  rw [casimirPairing3_cartan3CocycleK, Fintype.card_fin]

variable [CharZero K]

omit [FiniteDimensional K L] in
private theorem sum_alt_dual_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (β : L →ₗ[K] L →ₗ[K] K) (hβ : IsAlternatingBilin β) :
    ∑ i : ι, β (b i) (kfDualBasis b i) = 0 := by
  have hexp : ∑ i : ι, β (b i) (kfDualBasis b i) =
      ∑ i : ι, ∑ j : ι, killingForm K L (b j) (b i) * β (kfDualBasis b j) (kfDualBasis b i) := by
    refine Finset.sum_congr rfl fun i _ => ?_; conv_lhs => rw [← kf_dual_sum_left b (b i)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  set S : K := ∑ i : ι, ∑ j : ι, killingForm K L (b j) (b i) * β (kfDualBasis b j) (kfDualBasis b i)
  have hneg : S = -S := by
    calc S = ∑ j : ι, ∑ i : ι, killingForm K L (b j) (b i) * β (kfDualBasis b j) (kfDualBasis b i) := Finset.sum_comm
      _ = ∑ j : ι, ∑ i : ι, -(killingForm K L (b i) (b j) * β (kfDualBasis b i) (kfDualBasis b j)) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
            rw [kf_symm (b j) (b i), isAlternatingBilin_skew hβ (kfDualBasis b i) (kfDualBasis b j), mul_neg]
      _ = -S := by simp only [Finset.sum_neg_distrib, S]
  rw [hexp]; exact (mul_eq_zero.mp (show (2 : K) * S = 0 by linear_combination hneg)).resolve_left (by norm_num)

omit [FiniteDimensional K L] in
private theorem sum_alt_dual_rev_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (β : L →ₗ[K] L →ₗ[K] K) (hβ : IsAlternatingBilin β) :
    ∑ i : ι, β (kfDualBasis b i) (b i) = 0 := by
  rw [show ∑ i : ι, β (kfDualBasis b i) (b i) = -(∑ i : ι, β (b i) (kfDualBasis b i)) by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => isAlternatingBilin_skew hβ _ _,
    sum_alt_dual_eq_zero b β hβ, neg_zero]

/-- **Step B:** On EVERY 3-coboundary `ceDiff2K β` of ANY alternating bilinear 2-cochain `β`,
the Casimir contraction vanishes identically (`casimirPairing3 b (ceDiff2K β) = 0`). -/
theorem casimirPairing3_ceDiff2K_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (β : L →ₗ[K] L →ₗ[K] K) (hβ : IsAlternatingBilin β) :
    casimirPairing3 b (ceDiff2K β) = 0 := by
  unfold casimirPairing3 ceDiff2K
  have hT1 : ∑ i : ι, ∑ j : ι, β ⁅b i, b j⁆ ⁅kfDualBasis b j, kfDualBasis b i⁆ = 0 := by
    have hstep : ∀ i : ι, ∑ j : ι, β ⁅b i, b j⁆ ⁅kfDualBasis b j, kfDualBasis b i⁆ =
        ∑ j : ι, β (b j) ⁅kfDualBasis b i, ⁅b i, kfDualBasis b j⁆⁆ := fun i => by
      let Ψ : L →ₗ[K] L →ₗ[K] K :=
        { toFun := fun u => { toFun := fun v => β u ⁅v, kfDualBasis b i⁆
                              map_add' := fun _ _ => by simp only [add_lie, map_add]
                              map_smul' := fun _ _ => by simp only [smul_lie, map_smul, RingHom.id_apply] }
          map_add' := fun _ _ => LinearMap.ext fun _ => by simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
          map_smul' := fun _ _ => LinearMap.ext fun _ => by simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, RingHom.id_apply] }
      have hneg : ∑ j : ι, β ⁅b i, b j⁆ ⁅kfDualBasis b j, kfDualBasis b i⁆ =
          -(∑ j : ι, β (b j) ⁅⁅b i, kfDualBasis b j⁆, kfDualBasis b i⁆) :=
        eq_neg_of_add_eq_zero_left (kf_sum_lie_dual_antisymm b Ψ (b i))
      rw [hneg, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← lie_skew ⁅b i, kfDualBasis b j⁆ (kfDualBasis b i), map_neg, neg_neg]
    simp_rw [hstep]; rw [Finset.sum_comm]
    calc ∑ j : ι, ∑ i : ι, β (b j) ⁅kfDualBasis b i, ⁅b i, kfDualBasis b j⁆⁆
        = ∑ j : ι, β (b j) (∑ i : ι, ⁅kfDualBasis b i, ⁅b i, kfDualBasis b j⁆⁆) :=
          Finset.sum_congr rfl fun j _ => (map_sum (β (b j)) _ _).symm
      _ = ∑ j : ι, β (b j) (kfDualBasis b j) := Finset.sum_congr rfl fun j _ => by rw [kf_casimir_ad_dual_eq_id]
      _ = 0 := sum_alt_dual_eq_zero b β hβ
  have hT2 : ∑ i : ι, ∑ j : ι, β ⁅b j, ⁅kfDualBasis b j, kfDualBasis b i⁆⁆ (b i) = 0 := by
    calc ∑ i : ι, ∑ j : ι, β ⁅b j, ⁅kfDualBasis b j, kfDualBasis b i⁆⁆ (b i)
        = ∑ i : ι, β (∑ j : ι, ⁅b j, ⁅kfDualBasis b j, kfDualBasis b i⁆⁆) (b i) :=
          Finset.sum_congr rfl fun i _ => by simp only [map_sum, LinearMap.sum_apply]
      _ = ∑ i : ι, β (kfDualBasis b i) (b i) := Finset.sum_congr rfl fun i _ => by rw [kf_casimir_ad_eq_id]
      _ = 0 := sum_alt_dual_rev_eq_zero b β hβ
  have hT3 : ∑ i : ι, ∑ j : ι, β ⁅⁅kfDualBasis b j, kfDualBasis b i⁆, b i⁆ (b j) = 0 := by
    rw [Finset.sum_comm]
    simp_rw [show ∀ j i : ι, β ⁅⁅kfDualBasis b j, kfDualBasis b i⁆, b i⁆ (b j) =
      β ⁅b i, ⁅kfDualBasis b i, kfDualBasis b j⁆⁆ (b j) from fun j i => by
        rw [← lie_skew ⁅kfDualBasis b j, kfDualBasis b i⁆ (b i),
          ← lie_skew (kfDualBasis b j) (kfDualBasis b i), lie_neg, neg_neg]]
    calc ∑ j : ι, ∑ i : ι, β ⁅b i, ⁅kfDualBasis b i, kfDualBasis b j⁆⁆ (b j)
        = ∑ j : ι, β (∑ i : ι, ⁅b i, ⁅kfDualBasis b i, kfDualBasis b j⁆⁆) (b j) :=
          Finset.sum_congr rfl fun j _ => by simp only [map_sum, LinearMap.sum_apply]
      _ = ∑ j : ι, β (kfDualBasis b j) (b j) := Finset.sum_congr rfl fun j _ => by rw [kf_casimir_ad_eq_id]
      _ = 0 := sum_alt_dual_rev_eq_zero b β hβ
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, hT1, hT2, hT3, add_zero, neg_zero]

/-- **Headline Theorem (Unconditional Non-Triviality of `H³(L, K)`):**
For EVERY nonzero (`[Nontrivial L]`) finite-dimensional `[LieAlgebra.IsKilling K L]` over ANY
`[Field K] [CharZero K]`, `cartan3CocycleK` is NOT a CE 3-coboundary of any alternating `β`. -/
theorem isKilling_cartan3Cocycle_not_coboundary [Nontrivial L] :
    ¬ ∃ β : L →ₗ[K] L →ₗ[K] K, IsAlternatingBilin β ∧
      ∀ x y z : L, ceDiff2K β x y z = cartan3CocycleK (K := K) x y z := by
  rintro ⟨β, hβ, heq⟩
  have hzero : casimirPairing3 (Module.finBasis K L) (cartan3CocycleK (K := K)) = 0 := by
    rw [show (cartan3CocycleK (K := K) : L → L → L → K) = ceDiff2K β from
      funext fun x => funext fun y => funext fun z => (heq x y z).symm]
    exact casimirPairing3_ceDiff2K_eq_zero (Module.finBasis K L) β hβ
  rw [casimirPairing3_finBasis_cartan3CocycleK] at hzero
  exact Nat.cast_ne_zero.mpr (Module.finrank_pos (R := K) (M := L)).ne' hzero

/-- Packaged universal `H³(L, K) ≠ 0` theorem: `cartan3CocycleK` is closed and non-exact. -/
theorem isKilling_H3_nontrivial [Nontrivial L] :
    (∀ w x y z : L, ceDiff3K (cartan3CocycleK (K := K)) w x y z = 0) ∧
    (¬ ∃ β : L →ₗ[K] L →ₗ[K] K, IsAlternatingBilin β ∧
      ∀ x y z : L, ceDiff2K β x y z = cartan3CocycleK (K := K) x y z) :=
  ⟨cartan3CocycleK_closed, isKilling_cartan3Cocycle_not_coboundary⟩
end UniversalH3Nontriviality

/-! ### 5. Concrete Non-Vacuity Instantiations (`sl₂(K)`, `sl₂(ℂ)`, `sl₂(ℚ)`, `sl₃(ℚ)`) -/

section ConcreteInstantiations
open scoped Matrix

private def sl2LinEquivFin3 (K : Type*) [Field K] : SpecialLinear.sl (Fin 2) K ≃ₗ[K] (Fin 3 → K) where
  toFun A := ![A.val 0 0, A.val 0 1, A.val 1 0]
  invFun v := ⟨!![v 0, v 1; v 2, -v 0], by
    change Matrix.trace !![v 0, v 1; v 2, -v 0] = 0; simp [Matrix.trace, Fin.sum_univ_two]⟩
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv A := by
    have htr : A.val 0 0 + A.val 1 1 = 0 := by
      simpa [Matrix.traceLinearMap, Matrix.trace, Fin.sum_univ_two] using LinearMap.mem_ker.mp A.2
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp
    exact (eq_neg_of_add_eq_zero_right htr).symm
  right_inv _ := by ext i; fin_cases i <;> rfl

/-- **Concrete Witness 1 (`sl (Fin 2) K` over ANY `[Field K] [CharZero K]`):**
`casimirPairing3 = 3`, `H³ ≠ 0`, `H¹ = 0`, trivial center, and `[sl₂, sl₂] = ⊤`. -/
theorem sl2_field_cartan3Cocycle_nontrivial (K : Type*) [Field K] [CharZero K] :
    casimirPairing3 (Module.finBasis K (SpecialLinear.sl (Fin 2) K)) (cartan3CocycleK (K := K)) = (3 : K) ∧
    (¬ ∃ β : SpecialLinear.sl (Fin 2) K →ₗ[K] SpecialLinear.sl (Fin 2) K →ₗ[K] K, IsAlternatingBilin β ∧
      ∀ x y z, ceDiff2K β x y z = cartan3CocycleK (K := K) x y z) ∧
    (∀ α : SpecialLinear.sl (Fin 2) K →ₗ[K] K, (∀ x y : SpecialLinear.sl (Fin 2) K, α ⁅x, y⁆ = 0) → α = 0) ∧
    LieAlgebra.center K (SpecialLinear.sl (Fin 2) K) = ⊥ ∧
    LieAlgebra.derivedSeries K (SpecialLinear.sl (Fin 2) K) 1 = ⊤ := by
  have _ : Nontrivial (SpecialLinear.sl (Fin 2) K) := (sl2LinEquivFin3 K).symm.injective.nontrivial
  have hdim : Module.finrank K (SpecialLinear.sl (Fin 2) K) = 3 := by rw [(sl2LinEquivFin3 K).finrank_eq, Module.finrank_fin_fun]
  refine ⟨?_, isKilling_cartan3Cocycle_not_coboundary, isKilling_H1_trivial_coeffs_eq_zero,
    isKilling_lieCenter_eq_bot, isKilling_derivedSeries_one_eq_top⟩
  rw [casimirPairing3_finBasis_cartan3CocycleK, hdim]; norm_num

/-- **Concrete Witness 2 (`sl (Fin 2) ℂ`):** `H³(sl₂(ℂ), ℂ) ≠ 0` (Casimir contraction `= 3`). -/
theorem sl2_complex_H3_nontrivial :
    casimirPairing3 (Module.finBasis ℂ (SpecialLinear.sl (Fin 2) ℂ)) (cartan3CocycleK (K := ℂ)) = (3 : ℂ) ∧
    (¬ ∃ β : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] ℂ, IsAlternatingBilin β ∧
      ∀ x y z, ceDiff2K β x y z = cartan3CocycleK (K := ℂ) x y z) :=
  ⟨(sl2_field_cartan3Cocycle_nontrivial ℂ).1, (sl2_field_cartan3Cocycle_nontrivial ℂ).2.1⟩
/-- **Concrete Witness 3 (`sl (Fin 2) ℚ`):** `H³(sl₂(ℚ), ℚ) ≠ 0` (Casimir contraction `= 3`). -/
theorem sl2_rat_H3_nontrivial :
    casimirPairing3 (Module.finBasis ℚ (SpecialLinear.sl (Fin 2) ℚ)) (cartan3CocycleK (K := ℚ)) = (3 : ℚ) ∧
    (¬ ∃ β : SpecialLinear.sl (Fin 2) ℚ →ₗ[ℚ] SpecialLinear.sl (Fin 2) ℚ →ₗ[ℚ] ℚ, IsAlternatingBilin β ∧
      ∀ x y z, ceDiff2K β x y z = cartan3CocycleK (K := ℚ) x y z) :=
  ⟨(sl2_field_cartan3Cocycle_nontrivial ℚ).1, (sl2_field_cartan3Cocycle_nontrivial ℚ).2.1⟩
/-- **Concrete Witness 4 (`sl (Fin 3) ℚ`):** `H³(sl₃(ℚ), ℚ) ≠ 0` (Casimir contraction `= 8`),
plus `H¹ = 0`, trivial center, and `[sl₃, sl₃] = ⊤`. -/
theorem sl3_rat_H3_nontrivial :
    casimirPairing3 (Module.finBasis ℚ (SpecialLinear.sl (Fin 3) ℚ)) (cartan3CocycleK (K := ℚ)) = (8 : ℚ) ∧
    (¬ ∃ β : SpecialLinear.sl (Fin 3) ℚ →ₗ[ℚ] SpecialLinear.sl (Fin 3) ℚ →ₗ[ℚ] ℚ, IsAlternatingBilin β ∧
      ∀ x y z, ceDiff2K β x y z = cartan3CocycleK (K := ℚ) x y z) ∧
    (∀ α : SpecialLinear.sl (Fin 3) ℚ →ₗ[ℚ] ℚ, (∀ x y : SpecialLinear.sl (Fin 3) ℚ, α ⁅x, y⁆ = 0) → α = 0) ∧
    LieAlgebra.center ℚ (SpecialLinear.sl (Fin 3) ℚ) = ⊥ ∧
    LieAlgebra.derivedSeries ℚ (SpecialLinear.sl (Fin 3) ℚ) 1 = ⊤ := by
  have hdim : Module.finrank ℚ (SpecialLinear.sl (Fin 3) ℚ) = 8 := by rw [sl3CoordEquiv.finrank_eq, Module.finrank_fin_fun]
  have _ : Nontrivial (SpecialLinear.sl (Fin 3) ℚ) := sl3CoordEquiv.symm.injective.nontrivial
  refine ⟨?_, isKilling_cartan3Cocycle_not_coboundary, isKilling_H1_trivial_coeffs_eq_zero,
    isKilling_lieCenter_eq_bot, isKilling_derivedSeries_one_eq_top⟩
  rw [casimirPairing3_finBasis_cartan3CocycleK, hdim]; norm_num
/-- **Anti-Vacuity Counterexample (Abelian Lie Algebra):** On ANY abelian Lie algebra,
`cartan3CocycleK = 0 = ceDiff2K 0`, showing `[LieAlgebra.IsKilling K L]` is essential. -/
theorem abelian_cartan3Cocycle_trivial {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [IsLieAbelian L] :
    ∃ β : L →ₗ[K] L →ₗ[K] K, IsAlternatingBilin β ∧
      ∀ x y z : L, ceDiff2K β x y z = cartan3CocycleK (K := K) x y z :=
  ⟨0, fun _ => rfl, fun x y z => by simp [ceDiff2K, cartan3CocycleK, trivial_lie_zero]⟩
end ConcreteInstantiations

end EverythingIsALie.Lie.Anomalies