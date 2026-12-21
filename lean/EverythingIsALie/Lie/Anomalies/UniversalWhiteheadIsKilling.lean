/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.Lie.AdjointAction.Derivation
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Killing
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic
import EverythingIsALie.Lie.Anomalies.IsKillingChevalleyBridge

/-!
# Universal Whitehead First & Second Lemmas for Every `[LieAlgebra.IsKilling K L]`

Proves Whitehead's First Lemma (`H¹ = 0`) and Second Lemma (`H² = 0`) universally via the
coordinate-free Casimir homotopy on Mathlib's abstract `[LieAlgebra.IsKilling K L]` typeclass.
This covers **every** finite-dimensional Lie algebra with nondegenerate Killing form over **any**
field `K`—in particular, over any `[CharZero K]` field (`ℚ`, `ℝ`, `ℂ`, …), every simple Lie
algebra `A_n, B_n, C_n, D_n, G_2, F_4, E_6, E_7, E_8` and every finite semisimple direct sum at
once, without case-by-case basis tables.

## Main Results
1. **Killing-Dual Basis & Universal Casimir (`Section 1`):** `killingDualBasis`,
   `killingForm_basis_dual`, `killingForm_dual_sum_left`, `killingForm_dual_sum_right`,
   `sum_lie_dual_antisymm`, `casimirOp`, `casimirOp_lie`, `casimirOp_symm_lie`.
2. **Exact Adjoint Casimir Identity (`Section 2`):** `isKilling_casimir_ad_eq_id`
   (`∑ i, ⁅b i, ⁅bDual i, x⁆⁆ = x` for every `x : L`) and `isKilling_center_trivial`.
3. **Universal Whitehead First Lemma (`Section 3`):**
   `isKilling_whitehead_first_lemma_of_casimir_invertible`,
   `isKilling_lieDerivation_inner_of_casimir_invertible`,
   `isKilling_whitehead_first_lemma_adjoint` (`∀ D : LieDerivation K L L, ∃! z, D = LieDerivation.ad K L z`),
   `isKilling_lieDerivation_ad_bijective`, `isKilling_lieDerivation_inner_surjective`.
4. **Universal Whitehead Second Lemma (`Section 4`):** `IsCE2Cocycle`, `IsCE2Coboundary`,
   `isKilling_whitehead_second_lemma_of_casimir_invertible`,
   `isKilling_whitehead_second_lemma_adjoint`, `isKilling_whitehead_rigidity`.
5. **Concrete Non-Vacuity & Necessity (`Section 5`):** direct instantiations on
   `SpecialLinear.sl (Fin 2) K` (`[CharZero K]`), `sl (Fin 2) ℂ`, `sl (Fin 2) ℚ`, and
   `sl (Fin 3) ℚ`, nonzero 2-cocycle witnesses, and an Abelian Cartan counterexample (`H¹ ≠ 0`).

## Scope Note
Whitehead `H¹(L, L) = H²(L, L) = 0` establishes **Lie-bracket deformation rigidity** and innerness
of derivations for all semisimple Lie algebras. It does NOT constrain continuous gauge couplings,
Yukawa textures, or Yang–Mills parameter counting.
-/

namespace EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Algebras
open LieAlgebra

/-! ### 1. Killing-Dual Basis, Universal Adjoint Invariance, and Casimir Operator -/

section KillingDualAndCasimir
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

private lemma killingForm_isSymm : (killingForm K L).IsSymm :=
  ⟨fun x y => (LieModule.traceForm_isSymm K L L).eq x y⟩
theorem killingForm_symm (x y : L) : killingForm K L x y = killingForm K L y x := killingForm_isSymm.eq x y
theorem killingForm_lie_left (x y z : L) : killingForm K L ⁅x, y⁆ z = -killingForm K L y ⁅x, z⁆ :=
  LieModule.traceForm_apply_lie_apply' K L L x y z

variable [LieAlgebra.IsKilling K L]

/-- Killing-dual basis of a finite basis `b : Module.Basis ι K L` via Mathlib's `BilinForm.dualBasis`. -/
noncomputable def killingDualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) : Module.Basis ι K L :=
  (killingForm K L).dualBasis (LieAlgebra.IsKilling.killingForm_nondegenerate K L) b

theorem killingForm_basis_dual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (i j : ι) :
    killingForm K L (b i) (killingDualBasis b j) = if i = j then 1 else 0 :=
  LinearMap.BilinForm.apply_dualBasis_right (LieAlgebra.IsKilling.killingForm_nondegenerate K L) killingForm_isSymm b i j

theorem killingForm_dual_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (i j : ι) :
    killingForm K L (killingDualBasis b i) (b j) = if j = i then 1 else 0 :=
  LinearMap.BilinForm.apply_dualBasis_left (LieAlgebra.IsKilling.killingForm_nondegenerate K L) b i j

@[simp] theorem killingDualBasis_involutive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) : killingDualBasis (killingDualBasis b) = b :=
  LinearMap.BilinForm.dualBasis_dualBasis (LieAlgebra.IsKilling.killingForm_nondegenerate K L) killingForm_isSymm b

/-- Dual-basis expansion in `killingDualBasis b`: `∑ i, κ(b i, x) • bDual i = x`. -/
theorem killingForm_dual_sum_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (x : L) :
    ∑ i : ι, killingForm K L (b i) x • killingDualBasis b i = x := by
  have hrepr : ∀ i : ι, killingForm K L (b i) x = (killingDualBasis b).repr x i := fun i => by
    rw [killingDualBasis, LinearMap.BilinForm.dualBasis_repr_apply, killingForm_symm]
  simp_rw [hrepr]; exact (killingDualBasis b).sum_repr x

/-- Dual-basis expansion in `b`: `∑ i, κ(x, bDual i) • b i = x`. -/
theorem killingForm_dual_sum_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (x : L) :
    ∑ i : ι, killingForm K L x (killingDualBasis b i) • b i = x := by
  simpa [killingDualBasis_involutive, killingForm_symm] using
    killingForm_dual_sum_left (killingDualBasis b) x

/-- Coordinate formula `b.repr x i = κ(bDual i, x)`. -/
theorem basis_repr_eq_killingForm_dual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (x : L) (i : ι) :
    b.repr x i = killingForm K L (killingDualBasis b i) x := by
  have h := LinearMap.BilinForm.dualBasis_repr_apply
    (LieAlgebra.IsKilling.killingForm_nondegenerate K L) (killingDualBasis b) x i
  rw [show (killingForm K L).dualBasis (LieAlgebra.IsKilling.killingForm_nondegenerate K L)
    (killingDualBasis b) = b from killingDualBasis_involutive b] at h
  rw [h, killingForm_symm]

/-- **Universal Adjoint Invariance of the Killing Tensor:**
`∑ i, Φ ⁅x, b i⁆ (bDual i) + ∑ i, Φ (b i) ⁅x, bDual i⁆ = 0` for any `K`-bilinear `Φ`. -/
theorem sum_lie_dual_antisymm {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module K M]
    (b : Module.Basis ι K L) (x : L) (Φ : L →ₗ[K] L →ₗ[K] M) :
    ∑ i : ι, Φ ⁅x, b i⁆ (killingDualBasis b i) +
      ∑ i : ι, Φ (b i) ⁅x, killingDualBasis b i⁆ = 0 := by
  have h1 : ∑ i : ι, Φ ⁅x, b i⁆ (killingDualBasis b i) =
      ∑ j : ι, ∑ i : ι, killingForm K L ⁅x, b i⁆ (killingDualBasis b j) •
        Φ (b j) (killingDualBasis b i) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← killingForm_dual_sum_right b ⁅x, b i⁆]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have h2 : ∑ j : ι, Φ (b j) ⁅x, killingDualBasis b j⁆ =
      ∑ j : ι, ∑ i : ι, killingForm K L (b i) ⁅x, killingDualBasis b j⁆ •
        Φ (b j) (killingDualBasis b i) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← killingForm_dual_sum_left b ⁅x, killingDualBasis b j⁆]
    simp only [map_sum, map_smul]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ => by
    rw [← add_smul, killingForm_lie_left, neg_add_cancel, zero_smul]

/-- Universal quadratic Casimir operator `C_M(m) = ∑ i, ⁅b i, ⁅bDual i, m⁆⁆` on any `L`-module `M`. -/
noncomputable def casimirOp {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (b : Module.Basis ι K L) : M →ₗ[K] M :=
  ∑ i : ι, (LieModule.toEnd K L M (b i)).comp (LieModule.toEnd K L M (killingDualBasis b i))

theorem casimirOp_apply {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (b : Module.Basis ι K L) (m : M) :
    casimirOp b m = ∑ i : ι, ⁅b i, ⁅killingDualBasis b i, m⁆⁆ := by
  simp [casimirOp, LinearMap.sum_apply]

/-- **`L`-Equivariance of the Universal Casimir Operator:** `⁅x, C_M(m)⁆ = C_M(⁅x, m⁆)`. -/
theorem casimirOp_lie {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (b : Module.Basis ι K L) (x : L) (m : M) :
    ⁅x, casimirOp b m⁆ = casimirOp b ⁅x, m⁆ := by
  let Φ : L →ₗ[K] L →ₗ[K] M :=
    { toFun := fun u => (LieModule.toEnd K L M u).comp
        ((LieModule.toEnd K L M : L →ₗ[K] Module.End K M).flip m)
      map_add' := fun _ _ => by ext _; simp
      map_smul' := fun _ _ => by ext _; simp }
  have hzero : ∑ i : ι, ⁅⁅x, b i⁆, ⁅killingDualBasis b i, m⁆⁆ +
      ∑ i : ι, ⁅b i, ⁅⁅x, killingDualBasis b i⁆, m⁆⁆ = 0 := by
    simpa [Φ] using sum_lie_dual_antisymm b x Φ
  rw [casimirOp_apply, casimirOp_apply, lie_sum]
  have hstep : ∑ i : ι, ⁅x, ⁅b i, ⁅killingDualBasis b i, m⁆⁆⁆ =
      (∑ i : ι, ⁅⁅x, b i⁆, ⁅killingDualBasis b i, m⁆⁆ +
        ∑ i : ι, ⁅b i, ⁅⁅x, killingDualBasis b i⁆, m⁆⁆) +
      ∑ i : ι, ⁅b i, ⁅killingDualBasis b i, ⁅x, m⁆⁆⁆ := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [leibniz_lie x (b i), leibniz_lie x (killingDualBasis b i) m, lie_add, add_assoc]
  rw [hstep, hzero, zero_add]

/-- If `e : M ≃ₗ[K] M` agrees with `casimirOp b`, then `e.symm` is also `L`-equivariant. -/
theorem casimirOp_symm_lie {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (b : Module.Basis ι K L) (e : M ≃ₗ[K] M) (he : ∀ m : M, e m = casimirOp b m)
    (x : L) (m : M) : ⁅x, e.symm m⁆ = e.symm ⁅x, m⁆ := by
  apply e.injective
  rw [he, ← casimirOp_lie b x (e.symm m), ← he, e.apply_symm_apply, e.apply_symm_apply]
end KillingDualAndCasimir

/-! ### 2. Exact Identity `casimirAd = id_L` for Every `[LieAlgebra.IsKilling K L]` -/

section AdjointCasimirIdentity
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [LieAlgebra.IsKilling K L]

/-- The adjoint Casimir operator `∑ i, ⁅b i, ⁅bDual i, x⁆⁆` on `L`. -/
noncomputable def casimirAd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (x : L) : L :=
  ∑ i : ι, ⁅b i, ⁅killingDualBasis b i, x⁆⁆

theorem casimirAd_eq_casimirOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (x : L) : casimirAd b x = casimirOp b x :=
  (casimirOp_apply b x).symm

/-- **Exact Adjoint Casimir Identity (`casimirAd = id_L`):**
For EVERY `[LieAlgebra.IsKilling K L]` with a finite basis `b` and every `x : L`,
`∑ i, ⁅b i, ⁅killingDualBasis b i, x⁆⁆ = x`. -/
theorem isKilling_casimir_ad_eq_id {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (x : L) :
    ∑ i : ι, ⁅b i, ⁅killingDualBasis b i, x⁆⁆ = x := by
  have hpair : ∀ y : L,
      killingForm K L (∑ i : ι, ⁅b i, ⁅killingDualBasis b i, x⁆⁆) y = killingForm K L x y := by
    intro y; rw [map_sum, LinearMap.sum_apply]
    have hterm : ∀ i : ι,
        killingForm K L ⁅b i, ⁅killingDualBasis b i, x⁆⁆ y =
          LinearMap.toMatrix b b (LieAlgebra.ad K L x ∘ₗ LieAlgebra.ad K L y) i i := fun i => by
      calc killingForm K L ⁅b i, ⁅killingDualBasis b i, x⁆⁆ y
          = -killingForm K L ⁅killingDualBasis b i, x⁆ ⁅b i, y⁆ := killingForm_lie_left _ _ _
        _ = killingForm K L ⁅x, killingDualBasis b i⁆ ⁅b i, y⁆ := by
            rw [← LinearMap.neg_apply, ← map_neg, lie_skew]
        _ = -killingForm K L (killingDualBasis b i) ⁅x, ⁅b i, y⁆⁆ := killingForm_lie_left _ _ _
        _ = killingForm K L (killingDualBasis b i) ⁅x, ⁅y, b i⁆⁆ := by
            rw [← map_neg, ← lie_neg, lie_skew]
        _ = b.repr ((LieAlgebra.ad K L x ∘ₗ LieAlgebra.ad K L y) (b i)) i := by
            rw [basis_repr_eq_killingForm_dual]; rfl
        _ = LinearMap.toMatrix b b (LieAlgebra.ad K L x ∘ₗ LieAlgebra.ad K L y) i i := by
            rw [LinearMap.toMatrix_apply]
    simp_rw [hterm]
    change Matrix.trace (LinearMap.toMatrix b b (LieAlgebra.ad K L x ∘ₗ LieAlgebra.ad K L y)) = _
    rw [← LinearMap.trace_eq_matrix_trace K b, ← killingForm_apply_apply]
  have hker : (∑ i : ι, ⁅b i, ⁅killingDualBasis b i, x⁆⁆) - x ∈ LinearMap.ker (killingForm K L) :=
    LinearMap.mem_ker.mpr (LinearMap.ext fun y => by
      rw [map_sub, LinearMap.sub_apply, hpair y, sub_self, LinearMap.zero_apply])
  rw [LieAlgebra.IsKilling.ker_killingForm_eq_bot] at hker; exact sub_eq_zero.mp hker

/-- Operator form of `isKilling_casimir_ad_eq_id`: `casimirOp b = LinearMap.id` on `L`. -/
theorem isKilling_casimirOp_adjoint_eq_id {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) : casimirOp (M := L) b = LinearMap.id := by
  ext x; rw [casimirOp_apply, isKilling_casimir_ad_eq_id, LinearMap.id_apply]

/-- Triviality of the center `Z(L) = 0` for every finite-dimensional `[LieAlgebra.IsKilling K L]`. -/
theorem isKilling_center_trivial (K : Type*) [Field K] {L : Type*} [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (x : L) (hx : ∀ y : L, ⁅x, y⁆ = 0) : x = 0 := by
  let b := Module.finBasis K L
  rw [← isKilling_casimir_ad_eq_id b x]
  exact Finset.sum_eq_zero fun i _ => by
    have h0 : ⁅killingDualBasis b i, x⁆ = 0 := by rw [← lie_skew, hx, neg_zero]
    rw [h0, lie_zero]
end AdjointCasimirIdentity

/-! ### 3. Universal Whitehead First Lemma (`H¹(L, M) = 0` & `H¹(L, L) = 0`) -/

section UniversalWhiteheadFirst
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [LieAlgebra.IsKilling K L]

/-- **Universal Whitehead First Lemma for Any Module with Invertible Casimir (`H¹(L, M) = 0`):**
If `e : M ≃ₗ[K] M` satisfies `e m = casimirOp b m`, then every `K`-linear derivation
`D : L →ₗ[K] M` (`D ⁅x, y⁆ = ⁅x, D y⁆ - ⁅y, D x⁆`) is inner: `∃ m₀ : M, ∀ x : L, D x = ⁅x, m₀⁆`. -/
theorem isKilling_whitehead_first_lemma_of_casimir_invertible
    {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (b : Module.Basis ι K L) (e : M ≃ₗ[K] M) (he : ∀ m : M, e m = casimirOp b m)
    (D : L →ₗ[K] M) (hD : ∀ x y : L, D ⁅x, y⁆ = ⁅x, D y⁆ - ⁅y, D x⁆) :
    ∃ m₀ : M, ∀ x : L, D x = ⁅x, m₀⁆ := by
  let m₁ : M := ∑ i : ι, ⁅b i, D (killingDualBasis b i)⁆
  have hxm₁ : ∀ x : L, ⁅x, m₁⁆ = casimirOp b (D x) := fun x => by
    let Φ : L →ₗ[K] L →ₗ[K] M :=
      { toFun := fun u => (LieModule.toEnd K L M u).comp D
        map_add' := fun _ _ => by ext _; simp
        map_smul' := fun _ _ => by ext _; simp }
    have hanti : ∑ i : ι, ⁅⁅x, b i⁆, D (killingDualBasis b i)⁆ =
        -∑ i : ι, ⁅b i, D ⁅x, killingDualBasis b i⁆⁆ :=
      eq_neg_of_add_eq_zero_left (by simpa [Φ] using sum_lie_dual_antisymm b x Φ)
    change ⁅x, ∑ i : ι, ⁅b i, D (killingDualBasis b i)⁆⁆ = _
    rw [lie_sum, casimirOp_apply]
    have hsplit : ∑ i : ι, ⁅x, ⁅b i, D (killingDualBasis b i)⁆⁆ =
        ∑ i : ι, ⁅⁅x, b i⁆, D (killingDualBasis b i)⁆ +
          ∑ i : ι, ⁅b i, ⁅x, D (killingDualBasis b i)⁆⁆ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => leibniz_lie x (b i) (D (killingDualBasis b i))
    rw [hsplit, hanti, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← lie_sub, hD x (killingDualBasis b i), sub_sub_cancel]
  refine ⟨e.symm m₁, fun x => ?_⟩
  rw [casimirOp_symm_lie b e he x m₁, hxm₁ x, ← he (D x), e.symm_apply_apply]

/-- Mathlib `LieDerivation` form of `isKilling_whitehead_first_lemma_of_casimir_invertible`. -/
theorem isKilling_lieDerivation_inner_of_casimir_invertible
    {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (b : Module.Basis ι K L) (e : M ≃ₗ[K] M) (he : ∀ m : M, e m = casimirOp b m)
    (D : LieDerivation K L M) : ∃ m₀ : M, D = LieDerivation.inner K L M m₀ := by
  rcases isKilling_whitehead_first_lemma_of_casimir_invertible b e he D.toLinearMap
      (fun x y => D.apply_lie_eq_sub x y) with ⟨m₀, hm₀⟩
  exact ⟨m₀, by ext x; simpa [LieDerivation.inner_apply_apply] using hm₀ x⟩

variable [FiniteDimensional K L]

/-- **Universal Whitehead First Lemma (Adjoint Module, `H¹(L, L) = 0`):**
For EVERY finite-dimensional `[LieAlgebra.IsKilling K L]` over ANY field `K` and EVERY
`D : LieDerivation K L L`, there exists a UNIQUE `z : L` such that `D = LieDerivation.ad K L z`. -/
theorem isKilling_whitehead_first_lemma_adjoint (D : LieDerivation K L L) :
    ∃! z : L, D = LieDerivation.ad K L z := by
  let b := Module.finBasis K L
  have he : ∀ x : L, LinearEquiv.refl K L x = casimirOp b x := fun x => by
    rw [LinearEquiv.refl_apply, casimirOp_apply, isKilling_casimir_ad_eq_id]
  rcases isKilling_lieDerivation_inner_of_casimir_invertible b (LinearEquiv.refl K L) he D
    with ⟨m₀, hm₀⟩
  refine ⟨-m₀, by ext x; rw [hm₀, LieDerivation.inner_apply_apply, LieDerivation.ad_apply_apply,
    neg_lie, lie_skew], fun z hz => ?_⟩
  refine sub_eq_zero.mp (isKilling_center_trivial K (z - (-m₀)) fun x => ?_)
  have h1 : D x = ⁅z, x⁆ := by rw [hz, LieDerivation.ad_apply_apply]
  have h2 : D x = ⁅-m₀, x⁆ := by rw [hm₀, LieDerivation.inner_apply_apply, neg_lie, lie_skew]
  rw [sub_lie, ← h1, ← h2, sub_self]

theorem isKilling_whitehead_first_lemma_adjoint_apply (D : LieDerivation K L L) :
    ∃! z : L, ∀ x : L, D x = ⁅z, x⁆ := by
  rcases isKilling_whitehead_first_lemma_adjoint D with ⟨z, hz, huniq⟩
  exact ⟨z, fun x => by rw [hz, LieDerivation.ad_apply_apply], fun z' hz' =>
    huniq z' (by ext x; rw [hz' x, LieDerivation.ad_apply_apply])⟩
theorem isKilling_lieDerivation_ad_bijective : Function.Bijective (LieDerivation.ad K L) := by
  refine ⟨fun x y hxy => sub_eq_zero.mp (isKilling_center_trivial K (x - y) fun z => ?_),
    fun D => let ⟨z, hz⟩ := (isKilling_whitehead_first_lemma_adjoint D).exists; ⟨z, hz.symm⟩⟩
  have h := congrArg (fun d : LieDerivation K L L => d z) hxy
  simp only [LieDerivation.ad_apply_apply] at h; rw [sub_lie, h, sub_self]
/-- Construct a Mathlib `LieDerivation R L L` from an `R`-linear map satisfying
`D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆`. -/
def lieDerivationOfLinear {R L₀ : Type*} [CommRing R] [LieRing L₀] [LieAlgebra R L₀]
    (D : L₀ →ₗ[R] L₀) (hD : ∀ x y : L₀, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆) :
    LieDerivation R L₀ L₀ where
  toLinearMap := D
  leibniz' x y := by rw [hD x y, add_comm, ← lie_skew (D x) y, ← sub_eq_add_neg]

theorem isKilling_lieDerivation_inner_surjective : Function.Surjective (LieDerivation.inner K L L) := fun D => by
  rcases (isKilling_whitehead_first_lemma_adjoint_apply D).exists with ⟨z, hz⟩
  exact ⟨-z, by ext x; rw [LieDerivation.inner_apply_apply, lie_neg, lie_skew, hz x]⟩
theorem isKilling_linear_derivation_inner (D : L →ₗ[K] L)
    (hD : ∀ x y : L, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆) : ∃! z : L, ∀ x : L, D x = ⁅z, x⁆ :=
  isKilling_whitehead_first_lemma_adjoint_apply (lieDerivationOfLinear D hD)
end UniversalWhiteheadFirst

/-! ### 4. Universal Whitehead Second Lemma (`H²(L, M) = 0` & `H²(L, L) = 0`) -/

section UniversalWhiteheadSecond
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- Chevalley–Eilenberg 2-cocycle predicate for an `L`-module `M`. -/
def IsCE2Cocycle {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (ω : L →ₗ[K] L →ₗ[K] M) : Prop :=
  (∀ x : L, ω x x = 0) ∧
  (∀ x y z : L,
    ⁅x, ω y z⁆ + ⁅y, ω z x⁆ + ⁅z, ω x y⁆ - ω ⁅x, y⁆ z - ω ⁅y, z⁆ x - ω ⁅z, x⁆ y = 0)

/-- Chevalley–Eilenberg 2-coboundary predicate for an `L`-module `M`. -/
def IsCE2Coboundary {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (ω : L →ₗ[K] L →ₗ[K] M) : Prop :=
  ∃ f : L →ₗ[K] M, ∀ x y : L, ω x y = ⁅x, f y⁆ - ⁅y, f x⁆ - f ⁅x, y⁆

theorem isCE2Cocycle_skew {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] {ω : L →ₗ[K] L →ₗ[K] M} (hω : IsCE2Cocycle ω) (x y : L) :
    ω y x = -ω x y := by
  have h := hω.1 (x + y)
  rw [map_add (ω (x + y)), map_add ω, LinearMap.add_apply, LinearMap.add_apply,
    hω.1 x, hω.1 y, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

variable [LieAlgebra.IsKilling K L]

/-- **Universal Whitehead Second Lemma for Any Module with Invertible Casimir (`H²(L, M) = 0`):**
If `e : M ≃ₗ[K] M` satisfies `e m = casimirOp b m`, then every 2-cocycle `ω` is a 2-coboundary. -/
theorem isKilling_whitehead_second_lemma_of_casimir_invertible
    {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (b : Module.Basis ι K L) (e : M ≃ₗ[K] M) (he : ∀ m : M, e m = casimirOp b m)
    (ω : L →ₗ[K] L →ₗ[K] M) (hω : IsCE2Cocycle ω) : IsCE2Coboundary ω := by
  let g : L →ₗ[K] M := ∑ i : ι, (LieModule.toEnd K L M (b i)).comp (ω (killingDualBasis b i))
  have hg_apply : ∀ y : L, g y = ∑ i : ι, ⁅b i, ω (killingDualBasis b i) y⁆ := fun y => by
    simp [g, LinearMap.sum_apply]
  have hshift : ∀ x y : L,
      ⁅x, g y⁆ = ∑ i : ι, ⁅b i, ⁅x, ω (killingDualBasis b i) y⁆ - ω ⁅x, killingDualBasis b i⁆ y⁆ :=
    fun x y => by
      let Φ : L →ₗ[K] L →ₗ[K] M :=
        { toFun := fun u => (LieModule.toEnd K L M u).comp (ω.flip y)
          map_add' := fun _ _ => by ext _; simp
          map_smul' := fun _ _ => by ext _; simp }
      have hanti : ∑ i : ι, ⁅⁅x, b i⁆, ω (killingDualBasis b i) y⁆ =
          -∑ i : ι, ⁅b i, ω ⁅x, killingDualBasis b i⁆ y⁆ :=
        eq_neg_of_add_eq_zero_left (by simpa [Φ] using sum_lie_dual_antisymm b x Φ)
      rw [hg_apply y, lie_sum]
      have hsplit : ∑ i : ι, ⁅x, ⁅b i, ω (killingDualBasis b i) y⁆⁆ =
          ∑ i : ι, ⁅⁅x, b i⁆, ω (killingDualBasis b i) y⁆ +
            ∑ i : ι, ⁅b i, ⁅x, ω (killingDualBasis b i) y⁆⁆ := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => leibniz_lie x (b i) (ω (killingDualBasis b i) y)
      rw [hsplit, hanti, neg_add_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => (lie_sub _ _ _).symm
  have hdg : ∀ x y : L, ⁅x, g y⁆ - ⁅y, g x⁆ - g ⁅x, y⁆ = casimirOp b (ω x y) := fun x y => by
    rw [hshift x y, hshift y x, hg_apply ⁅x, y⁆, casimirOp_apply,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← lie_sub, ← lie_sub]; congr 1
    set z : L := killingDualBasis b i
    have hcoc := hω.2 x y z
    rw [isCE2Cocycle_skew hω z y, isCE2Cocycle_skew hω z ⁅x, y⁆, (lie_skew z x).symm,
      lie_neg, map_neg, LinearMap.neg_apply] at hcoc
    exact eq_of_sub_eq_zero (by rw [← neg_zero, ← hcoc]; abel)
  refine ⟨e.symm.toLinearMap.comp g, fun x y => ?_⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [casimirOp_symm_lie b e he x (g y), casimirOp_symm_lie b e he y (g x),
    ← map_sub, ← map_sub, hdg x y, ← he (ω x y), e.symm_apply_apply]

variable [FiniteDimensional K L]

/-- **Universal Whitehead Second Lemma (Adjoint Module, `H²(L, L) = 0`):**
For EVERY finite-dimensional `[LieAlgebra.IsKilling K L]` over ANY field `K`, every adjoint
Chevalley–Eilenberg 2-cocycle `ω : L →ₗ[K] L →ₗ[K] L` is a 2-coboundary. -/
theorem isKilling_whitehead_second_lemma_adjoint
    (ω : L →ₗ[K] L →ₗ[K] L) (hω : IsCE2Cocycle ω) : IsCE2Coboundary ω := by
  let b := Module.finBasis K L
  have he : ∀ x : L, LinearEquiv.refl K L x = casimirOp b x := fun x => by
    rw [LinearEquiv.refl_apply, casimirOp_apply, isKilling_casimir_ad_eq_id]
  exact isKilling_whitehead_second_lemma_of_casimir_invertible b (LinearEquiv.refl K L) he ω hω

/-- **Combined Universal Whitehead Rigidity (`H¹(L, L) = H²(L, L) = 0`)** for every
finite-dimensional `[LieAlgebra.IsKilling K L]` over any field `K`. -/
theorem isKilling_whitehead_rigidity :
    (∀ D : LieDerivation K L L, ∃! z : L, D = LieDerivation.ad K L z) ∧
    (∀ ω : L →ₗ[K] L →ₗ[K] L, IsCE2Cocycle ω → IsCE2Coboundary ω) :=
  ⟨isKilling_whitehead_first_lemma_adjoint, isKilling_whitehead_second_lemma_adjoint⟩
end UniversalWhiteheadSecond

/-! ### 5. Concrete Non-Vacuity Instantiations (`sl₂(K)`, `sl₂(ℂ)`, `sl₂(ℚ)`, `sl₃(ℚ)`) & Counterexample -/

section ConcreteInstantiations
/-- Universal Whitehead `H¹ = H² = 0` on `SpecialLinear.sl (Fin 2) K` over ANY `[CharZero K]` field. -/
theorem sl2_field_whitehead_h1_and_h2 (K : Type*) [Field K] [CharZero K] :
    (∀ D : LieDerivation K (SpecialLinear.sl (Fin 2) K) (SpecialLinear.sl (Fin 2) K),
      ∃! z, D = LieDerivation.ad K (SpecialLinear.sl (Fin 2) K) z) ∧
    (∀ ω : SpecialLinear.sl (Fin 2) K →ₗ[K] SpecialLinear.sl (Fin 2) K →ₗ[K] SpecialLinear.sl (Fin 2) K,
      IsCE2Cocycle ω → IsCE2Coboundary ω) :=
  isKilling_whitehead_rigidity

/-- **Concrete Witness 1 (`sl₂(ℂ)`):** Universal Whitehead `H¹ = H² = 0` on `sl (Fin 2) ℂ`. -/
theorem sl2_complex_whitehead_h1_and_h2 :
    (∀ D : LieDerivation ℂ (SpecialLinear.sl (Fin 2) ℂ) (SpecialLinear.sl (Fin 2) ℂ),
      ∃! z, D = LieDerivation.ad ℂ (SpecialLinear.sl (Fin 2) ℂ) z) ∧
    (∀ ω : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ,
      IsCE2Cocycle ω → IsCE2Coboundary ω) := sl2_field_whitehead_h1_and_h2 ℂ

/-- **Concrete Witness 2 (`sl₂(ℚ)`):** Universal Whitehead `H¹ = H² = 0` on `sl (Fin 2) ℚ`. -/
theorem sl2_rat_whitehead_h1_and_h2 :
    (∀ D : LieDerivation ℚ (SpecialLinear.sl (Fin 2) ℚ) (SpecialLinear.sl (Fin 2) ℚ),
      ∃! z, D = LieDerivation.ad ℚ (SpecialLinear.sl (Fin 2) ℚ) z) ∧
    (∀ ω : SpecialLinear.sl (Fin 2) ℚ →ₗ[ℚ] SpecialLinear.sl (Fin 2) ℚ →ₗ[ℚ] SpecialLinear.sl (Fin 2) ℚ,
      IsCE2Cocycle ω → IsCE2Coboundary ω) := sl2_field_whitehead_h1_and_h2 ℚ

/-- **Concrete Witness 3 (`sl₃(ℚ)`):** Universal Whitehead `H¹ = H² = 0` on `sl (Fin 3) ℚ`
directly from `sl3_isKilling_rat`. -/
theorem sl3_rat_whitehead_h1_and_h2 :
    (∀ D : LieDerivation ℚ (SpecialLinear.sl (Fin 3) ℚ) (SpecialLinear.sl (Fin 3) ℚ),
      ∃! z, D = LieDerivation.ad ℚ (SpecialLinear.sl (Fin 3) ℚ) z) ∧
    (∀ ω : SpecialLinear.sl (Fin 3) ℚ →ₗ[ℚ] SpecialLinear.sl (Fin 3) ℚ →ₗ[ℚ] SpecialLinear.sl (Fin 3) ℚ,
      IsCE2Cocycle ω → IsCE2Coboundary ω) :=
  isKilling_whitehead_rigidity

private def bracketCE2Cocycle (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] :
    L →ₗ[K] L →ₗ[K] L where
  toFun x := { toFun := fun y => ⁅x, y⁆, map_add' := lie_add x, map_smul' := fun c => lie_smul c x }
  map_add' x₁ x₂ := LinearMap.ext fun y => add_lie x₁ x₂ y
  map_smul' c x := LinearMap.ext fun y => smul_lie c x y

private theorem bracketCE2Cocycle_isCE2Cocycle (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] :
    IsCE2Cocycle (bracketCE2Cocycle K L) := ⟨fun x => lie_self x, fun x y z => by
  change ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ - ⁅⁅x, y⁆, z⁆ - ⁅⁅y, z⁆, x⁆ - ⁅⁅z, x⁆, y⁆ = 0
  rw [(lie_skew ⁅x, y⁆ z).symm, (lie_skew ⁅y, z⁆ x).symm, (lie_skew ⁅z, x⁆ y).symm]
  calc ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ - -⁅z, ⁅x, y⁆⁆ - -⁅x, ⁅y, z⁆⁆ - -⁅y, ⁅z, x⁆⁆
      = (⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆) +
          (⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆) := by abel
    _ = 0 := by rw [lie_jacobi x y z, add_zero]⟩

/-- Non-vacuity witness: `IsCE2Cocycle` admits a nonzero 2-cocycle on `sl (Fin 2) ℂ` (`⁅·, ·⁆`). -/
theorem sl2_complex_ce2_nonvacuity :
    ∃ ω : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ]
      SpecialLinear.sl (Fin 2) ℂ, IsCE2Cocycle ω ∧ ω (sl2GenHK ℂ) (sl2GenEK ℂ) ≠ 0 := by
  refine ⟨bracketCE2Cocycle ℂ _, bracketCE2Cocycle_isCE2Cocycle ℂ _, fun h0 => ?_⟩
  have hval := congrArg (fun M : SpecialLinear.sl (Fin 2) ℂ => M.val 0 1) h0
  change (⁅sl2GenHK ℂ, sl2GenEK ℂ⁆).val 0 1 = 0 at hval
  rw [SpecialLinear.sl_bracket] at hval
  simp [sl2GenHK, sl2GenEK, Matrix.mul_apply, Fin.sum_univ_two] at hval

/-- Non-vacuity witness on `SpecialLinear.sl (Fin 3) ℚ`: there exists a nonzero `IsCE2Cocycle`. -/
theorem sl3_rat_ce2_nonvacuity :
    ∃ ω : SpecialLinear.sl (Fin 3) ℚ →ₗ[ℚ] SpecialLinear.sl (Fin 3) ℚ →ₗ[ℚ]
      SpecialLinear.sl (Fin 3) ℚ, IsCE2Cocycle ω ∧
        ω (SpecialLinear.singleSubSingle (0 : Fin 3) 1 (1 : ℚ))
          (SpecialLinear.single (0 : Fin 3) 1 (by decide) (1 : ℚ)) ≠ 0 := by
  refine ⟨bracketCE2Cocycle ℚ _, bracketCE2Cocycle_isCE2Cocycle ℚ _, fun h0 => ?_⟩
  have hval := congrArg (fun M : SpecialLinear.sl (Fin 3) ℚ => M.val 0 1) h0
  change (⁅SpecialLinear.singleSubSingle (0 : Fin 3) 1 (1 : ℚ),
    SpecialLinear.single (0 : Fin 3) 1 (by decide) (1 : ℚ)⁆).val 0 1 = 0 at hval
  rw [SpecialLinear.sl_bracket] at hval
  simp [Matrix.mul_apply, Fin.sum_univ_three] at hval

/-- **Hypothesis-Necessity Counterexample:** Dropping `[LieAlgebra.IsKilling K L]` falsifies
Whitehead's First Lemma — on the 1D Abelian Cartan `sl2CartanLie ℚ`, `id` is not inner (`H¹ ≠ 0`). -/
theorem abelian_cartan_counterexample_h1_nonzero :
    ∃ (D : LieDerivation ℚ (sl2CartanLie ℚ) (sl2CartanLie ℚ)),
      ∀ z : sl2CartanLie ℚ, D ≠ LieDerivation.ad ℚ (sl2CartanLie ℚ) z := by
  let D : LieDerivation ℚ (sl2CartanLie ℚ) (sl2CartanLie ℚ) :=
    { toLinearMap := LinearMap.id, leibniz' := fun x y => by simp [trivial_lie_zero] }
  refine ⟨D, fun z hz => ?_⟩
  let h : sl2CartanLie ℚ := ⟨sl2GenHK ℚ, Submodule.subset_span rfl⟩
  have h1 : D h = LieDerivation.ad ℚ (sl2CartanLie ℚ) z h := by rw [hz]
  simp only [D, LieDerivation.mk_coe, LinearMap.id_apply, LieDerivation.ad_apply_apply,
    trivial_lie_zero] at h1
  have h00 := congrArg (fun x : sl2CartanLie ℚ => x.1.val 0 0) h1
  simp [h, sl2GenHK] at h00
end ConcreteInstantiations

end EverythingIsALie.Lie.Anomalies