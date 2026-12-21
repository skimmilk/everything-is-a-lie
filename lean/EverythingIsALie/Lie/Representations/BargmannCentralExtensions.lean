/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Derivation.Basic
import Mathlib.Algebra.Lie.Extension
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.Prod
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic
import EverythingIsALie.Lie.Anomalies.IsKillingChevalleyBridge
import EverythingIsALie.Lie.Anomalies.UniversalWhiteheadIsKilling

/-!
# Bargmann Central-Extension Splitting (`H²(L, K) = 0`) for `[LieAlgebra.IsKilling K L]` vs. `𝔥₃`

1. **Central Extensions (`Section 1`):** `IsTriv2Cocycle`, `IsTriv2Coboundary`, `CentralExt K L β`
   (`LieRing`, `LieAlgebra K`, `LieAlgebra.IsExtension`), `centralExtSplitEquiv`, and
   `centralExt_splits_iff_coboundary`.
2. **Bargmann's Theorem for Every `[LieAlgebra.IsKilling K L]` (`Section 2`):**
   `killing_ad_casimir_eq_id`, `isKilling_derivation_inner`, `derivation_of_triv_2cocycle`,
   `isKilling_triv_2cocycle_eq_killing_bracket`, `isKilling_H2_trivial_coeffs_eq_zero`, and
   `isKilling_central_extension_splits`.
3. **Sharp Non-Split Heisenberg Contrast `𝔥₃` (`Section 3`):** `Abelian2 K`, `sympCocycle2 K`,
   `heisenberg_nonabelian`, `sympCocycle2_not_coboundary`, `heisenberg_not_iso_trivial_product`,
   and `heisenberg_central_extension_nonsplit` (`H²(K², K) ≠ 0`).
4. **Concrete Mathlib Instantiations (`Section 4`):** `sl₂(ℂ)`, `sl₂(ℚ)`, `sl₃(ℚ)`, and a
   nonzero `sl₂(ℚ)` 2-cocycle non-vacuity witness.
-/

namespace EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open scoped Matrix
open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Central Extensions Built from Trivial-Coefficient 2-Cocycles -/

section CentralExtensions
variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]

/-- An alternating `K`-bilinear trivial-coefficient 2-cocycle `β : L × L → K`. -/
class IsTriv2Cocycle (β : L →ₗ[K] L →ₗ[K] K) : Prop where
  self_zero : ∀ x : L, β x x = 0
  cocycle : ∀ x y z : L, β ⁅x, y⁆ z + β ⁅y, z⁆ x + β ⁅z, x⁆ y = 0

/-- Skew-symmetry of any alternating 2-cocycle (without dividing by `2`). -/
theorem IsTriv2Cocycle.skew (β : L →ₗ[K] L →ₗ[K] K) [IsTriv2Cocycle β] (x y : L) :
    β y x = -β x y := by
  have h := IsTriv2Cocycle.self_zero (β := β) (x + y)
  simp only [map_add, LinearMap.add_apply, IsTriv2Cocycle.self_zero, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- A trivial-coefficient 2-coboundary `β x y = α ⁅x, y⁆` for some `α : L →ₗ[K] K`. -/
def IsTriv2Coboundary (β : L →ₗ[K] L →ₗ[K] K) : Prop :=
  ∃ α : L →ₗ[K] K, ∀ x y : L, β x y = α ⁅x, y⁆

/-- Every trivial-coefficient 2-coboundary is automatically a 2-cocycle (`d² = 0`). -/
theorem isTriv2Cocycle_of_coboundary (β : L →ₗ[K] L →ₗ[K] K) (hβ : IsTriv2Coboundary β) :
    IsTriv2Cocycle β := by
  rcases hβ with ⟨α, hα⟩
  refine ⟨fun x => by rw [hα, lie_self, map_zero], fun x y z => ?_⟩
  have hjac : ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
    have h1 := leibniz_lie x y z
    have h2 : ⁅x, ⁅y, z⁆⁆ = -⁅⁅y, z⁆, x⁆ := (lie_skew _ _).symm
    have h3 : ⁅y, ⁅x, z⁆⁆ = ⁅⁅z, x⁆, y⁆ := by rw [← lie_skew x z, lie_neg, lie_skew]
    rw [h2, h3] at h1
    calc ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆
        = (⁅⁅x, y⁆, z⁆ + ⁅⁅z, x⁆, y⁆) + ⁅⁅y, z⁆, x⁆ := by abel
      _ = -⁅⁅y, z⁆, x⁆ + ⁅⁅y, z⁆, x⁆ := by rw [← h1]
      _ = 0 := neg_add_cancel _
  rw [hα, hα, hα, ← map_add, ← map_add, hjac, map_zero]

/-- Central extension `L ⊕_β K` of `L` by a 1-dimensional center `K` twisted by `β`. -/
@[ext]
structure CentralExt (K L : Type*) [CommRing K] [LieRing L] [LieAlgebra K L]
    (β : L →ₗ[K] L →ₗ[K] K) where
  fst : L
  snd : K

namespace CentralExt
variable {β : L →ₗ[K] L →ₗ[K] K}
instance : Zero (CentralExt K L β) := ⟨⟨0, 0⟩⟩
instance : Add (CentralExt K L β) := ⟨fun u v => ⟨u.fst + v.fst, u.snd + v.snd⟩⟩
instance : Neg (CentralExt K L β) := ⟨fun u => ⟨-u.fst, -u.snd⟩⟩
instance : Sub (CentralExt K L β) := ⟨fun u v => ⟨u.fst - v.fst, u.snd - v.snd⟩⟩
instance : AddCommGroup (CentralExt K L β) where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := CentralExt.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := CentralExt.ext (zero_add _) (zero_add _)
  add_zero _ := CentralExt.ext (add_zero _) (add_zero _)
  neg_add_cancel _ := CentralExt.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := CentralExt.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  add_comm _ _ := CentralExt.ext (add_comm _ _) (add_comm _ _)
instance : Module K (CentralExt K L β) where
  smul c u := ⟨c • u.fst, c * u.snd⟩
  one_smul _ := CentralExt.ext (one_smul _ _) (one_mul _)
  mul_smul _ _ _ := CentralExt.ext (mul_smul _ _ _) (mul_assoc _ _ _)
  smul_zero _ := CentralExt.ext (smul_zero _) (mul_zero _)
  smul_add _ _ _ := CentralExt.ext (smul_add _ _ _) (mul_add _ _ _)
  add_smul _ _ _ := CentralExt.ext (add_smul _ _ _) (add_mul _ _ _)
  zero_smul _ := CentralExt.ext (zero_smul _ _) (zero_mul _)
instance : Bracket (CentralExt K L β) (CentralExt K L β) := ⟨fun u v => ⟨⁅u.fst, v.fst⁆, β u.fst v.fst⟩⟩
@[simp] lemma zero_fst : (0 : CentralExt K L β).fst = 0 := rfl
@[simp] lemma zero_snd : (0 : CentralExt K L β).snd = 0 := rfl
@[simp] lemma add_fst (u v : CentralExt K L β) : (u + v).fst = u.fst + v.fst := rfl
@[simp] lemma add_snd (u v : CentralExt K L β) : (u + v).snd = u.snd + v.snd := rfl
@[simp] lemma smul_fst (c : K) (u : CentralExt K L β) : (c • u).fst = c • u.fst := rfl
@[simp] lemma smul_snd (c : K) (u : CentralExt K L β) : (c • u).snd = c * u.snd := rfl
@[simp] lemma bracket_fst (u v : CentralExt K L β) : ⁅u, v⁆.fst = ⁅u.fst, v.fst⁆ := rfl
@[simp] lemma bracket_snd (u v : CentralExt K L β) : ⁅u, v⁆.snd = β u.fst v.fst := rfl
instance instLieRing [IsTriv2Cocycle β] : LieRing (CentralExt K L β) where
  add_lie _ _ _ := by ext <;> simp [add_lie]
  lie_add _ _ _ := by ext <;> simp [lie_add]
  lie_self _ := by ext <;> simp [IsTriv2Cocycle.self_zero]
  leibniz_lie u v w := by
    ext
    · exact leibniz_lie u.fst v.fst w.fst
    · change β u.fst ⁅v.fst, w.fst⁆ = β ⁅u.fst, v.fst⁆ w.fst + β v.fst ⁅u.fst, w.fst⁆
      have hcoc := IsTriv2Cocycle.cocycle (β := β) u.fst v.fst w.fst
      have h1 : β ⁅v.fst, w.fst⁆ u.fst = -β u.fst ⁅v.fst, w.fst⁆ :=
        IsTriv2Cocycle.skew β u.fst ⁅v.fst, w.fst⁆
      have h2 : β ⁅w.fst, u.fst⁆ v.fst = β v.fst ⁅u.fst, w.fst⁆ := by
        rw [IsTriv2Cocycle.skew β v.fst ⁅w.fst, u.fst⁆, ← lie_skew w.fst u.fst, map_neg, neg_neg]
      rw [h1, h2] at hcoc; exact eq_of_sub_eq_zero (by linear_combination -hcoc)
instance instLieAlgebra [IsTriv2Cocycle β] : LieAlgebra K (CentralExt K L β) where
  lie_smul _ _ _ := by ext <;> simp [lie_smul]
end CentralExt

/-- Canonical surjective Lie projection `CentralExt K L β →ₗ⁅K⁆ L`. -/
def centralExtProj (β : L →ₗ[K] L →ₗ[K] K) [IsTriv2Cocycle β] : CentralExt K L β →ₗ⁅K⁆ L where
  toFun u := u.fst; map_add' _ _ := rfl; map_smul' _ _ := rfl; map_lie' := rfl

/-- Canonical injective central Lie inclusion `K →ₗ⁅K⁆ CentralExt K L β`. -/
def centralExtIncl (β : L →ₗ[K] L →ₗ[K] K) [IsTriv2Cocycle β] : K →ₗ⁅K⁆ CentralExt K L β where
  toFun a := ⟨0, a⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  map_lie' {a b} := by ext <;> simp [LieRing.of_associative_ring_bracket, mul_comm]

/-- The image of `centralExtIncl β` lies in the center of `CentralExt K L β`. -/
theorem centralExtIncl_central (β : L →ₗ[K] L →ₗ[K] K) [IsTriv2Cocycle β]
    (a : K) (u : CentralExt K L β) : ⁅centralExtIncl β a, u⁆ = 0 := by
  ext <;> simp [centralExtIncl]

/-- `0 → K → CentralExt K L β → L → 0` is a Mathlib `LieAlgebra.IsExtension`. -/
instance centralExt_isExtension (β : L →ₗ[K] L →ₗ[K] K) [IsTriv2Cocycle β] :
    LieAlgebra.IsExtension (centralExtIncl β) (centralExtProj β) where
  ker_eq_bot := by
    ext a; change centralExtIncl β a = 0 ↔ a = 0; simp [centralExtIncl, CentralExt.ext_iff]
  range_eq_top := (LieHom.range_eq_top _).mpr fun x => ⟨⟨x, 0⟩, rfl⟩
  exact := by
    ext u; change u ∈ (centralExtIncl β).range ↔ u ∈ (centralExtProj β).ker
    simp only [LieHom.mem_range, LieHom.mem_ker, centralExtIncl, centralExtProj, LieHom.coe_mk,
      CentralExt.ext_iff]
    exact ⟨fun ⟨a, ha, _⟩ => ha.symm, fun hu => ⟨u.snd, hu.symm, rfl⟩⟩

/-- Explicit splitting `LieEquiv` `CentralExt K L β ≃ₗ⁅K⁆ (L × K)` via `(x, a) ↦ (x, a - α x)`. -/
def centralExtSplitEquiv (β : L →ₗ[K] L →ₗ[K] K) [IsTriv2Cocycle β]
    (α : L →ₗ[K] K) (hα : ∀ x y : L, β x y = α ⁅x, y⁆) :
    CentralExt K L β ≃ₗ⁅K⁆ (L × K) where
  toFun u := (u.fst, u.snd - α u.fst)
  invFun p := ⟨p.1, p.2 + α p.1⟩
  left_inv u := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' u v := by ext <;> simp [sub_eq_add_neg]; abel
  map_smul' c u := by ext <;> simp [mul_sub]
  map_lie' {u v} := by
    ext
    · rfl
    · simp only [CentralExt.bracket_fst, CentralExt.bracket_snd, LieAlgebra.Prod.bracket_apply,
        LieRing.of_associative_ring_bracket, hα u.fst v.fst, sub_self, mul_comm]

/-- **Splitting Equivalence (`centralExt_splits_iff_coboundary`):** `CentralExt K L β` splits onto
`L × K` via a `LieEquiv` preserving projection `L` and central inclusion `K` iff `IsTriv2Coboundary β`. -/
theorem centralExt_splits_iff_coboundary (β : L →ₗ[K] L →ₗ[K] K) [IsTriv2Cocycle β] :
    (∃ e : CentralExt K L β ≃ₗ⁅K⁆ (L × K),
      (∀ u : CentralExt K L β, (e u).1 = u.fst) ∧ (∀ a : K, e ⟨0, a⟩ = (0, a))) ↔
      IsTriv2Coboundary β := by
  constructor
  · rintro ⟨e, _, hincl⟩
    let α : L →ₗ[K] K :=
      { toFun := fun x => -(e ⟨x, 0⟩).2
        map_add' := fun x y => by
          have h : (⟨x + y, 0⟩ : CentralExt K L β) = ⟨x, 0⟩ + ⟨y, 0⟩ := by ext <;> simp
          rw [h, map_add, Prod.snd_add, neg_add]
        map_smul' := fun c x => by
          have h : (⟨c • x, 0⟩ : CentralExt K L β) = c • ⟨x, 0⟩ := by ext <;> simp
          rw [h, map_smul, Prod.smul_snd]; simp [smul_eq_mul] }
    refine ⟨α, fun x y => ?_⟩
    have hsplit : (⟨⁅x, y⁆, β x y⟩ : CentralExt K L β) = ⟨⁅x, y⁆, 0⟩ + ⟨0, β x y⟩ := by
      ext <;> simp
    have hsnd := congrArg Prod.snd (e.map_lie (⟨x, 0⟩ : CentralExt K L β) ⟨y, 0⟩)
    change (e ⟨⁅x, y⁆, β x y⟩).2 = (e ⟨x, 0⟩).2 * (e ⟨y, 0⟩).2 - (e ⟨y, 0⟩).2 * (e ⟨x, 0⟩).2 at hsnd
    rw [hsplit, map_add, Prod.snd_add, hincl (β x y), mul_comm ((e ⟨y, 0⟩).2), sub_self] at hsnd
    change β x y = -(e ⟨⁅x, y⁆, 0⟩).2
    exact eq_neg_of_add_eq_zero_right hsnd
  · rintro ⟨α, hα⟩
    exact ⟨centralExtSplitEquiv β α hα, fun _ => rfl, fun a => Prod.ext rfl (by
      change a - α 0 = a; simp)⟩
end CentralExtensions

/-! ### 2. Bargmann's Theorem `H²(L, K) = 0` for Every `[LieAlgebra.IsKilling K L]` -/

section BargmannIsKilling
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- The Killing-dual basis of any finite basis `b` of a `[LieAlgebra.IsKilling K L]` algebra. -/
noncomputable def bargmannKillingDualBasis [LieAlgebra.IsKilling K L] {ι : Type*} [DecidableEq ι] [Finite ι]
    (b : Module.Basis ι K L) : Module.Basis ι K L :=
  (killingForm K L).dualBasis (LieAlgebra.IsKilling.killingForm_nondegenerate K L) b

private lemma killingForm_assoc (x y z : L) :
    killingForm K L ⁅x, y⁆ z = killingForm K L x ⁅y, z⁆ :=
  LieModule.traceForm_apply_lie_apply K L L x y z
private lemma eq_of_killingForm_eq (K : Type*) [Field K] [LieAlgebra K L]
    [LieAlgebra.IsKilling K L] {u v : L}
    (h : ∀ y : L, killingForm K L u y = killingForm K L v y) : u = v :=
  sub_eq_zero.mp <| (LieAlgebra.IsKilling.killingForm_nondegenerate K L).1 (u - v) fun y => by
    rw [map_sub, LinearMap.sub_apply, h y, sub_self]

/-- **Universal Adjoint Casimir Identity (`killing_ad_casimir_eq_id`):**
For EVERY `[LieAlgebra.IsKilling K L]` and finite basis `b`, `∑ i, ⁅b i, ⁅bDual i, x⁆⁆ = x`. -/
theorem killing_ad_casimir_eq_id [LieAlgebra.IsKilling K L] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (x : L) :
    ∑ i : ι, ⁅b i, ⁅bargmannKillingDualBasis b i, x⁆⁆ = x := by
  let bDual := bargmannKillingDualBasis b
  apply eq_of_killingForm_eq K; intro y
  calc
    killingForm K L (∑ i : ι, ⁅b i, ⁅bDual i, x⁆⁆) y
        = ∑ i : ι, killingForm K L ⁅b i, ⁅bDual i, x⁆⁆ y := by rw [map_sum, LinearMap.sum_apply]
    _ = ∑ i : ι, killingForm K L (b i) ⁅y, ⁅x, bDual i⁆⁆ := by
          apply Finset.sum_congr rfl; intro i _
          rw [killingForm_assoc, ← lie_skew (bDual i) x, neg_lie, ← lie_skew ⁅x, bDual i⁆ y, neg_neg]
    _ = ∑ i : ι, bDual.repr ((LieAlgebra.ad K L y ∘ₗ LieAlgebra.ad K L x) (bDual i)) i := by
          apply Finset.sum_congr rfl; intro i _
          rw [killingForm_symm]; dsimp only [bDual, bargmannKillingDualBasis]
          rw [LinearMap.BilinForm.dualBasis_repr_apply
            (LieAlgebra.IsKilling.killingForm_nondegenerate K L) b]; rfl
    _ = LinearMap.trace K L (LieAlgebra.ad K L y ∘ₗ LieAlgebra.ad K L x) := by
          rw [LinearMap.trace_eq_matrix_trace K bDual, Matrix.trace]
          apply Finset.sum_congr rfl; intro i _; simp [LinearMap.toMatrix_apply]
    _ = killingForm K L y x := (killingForm_apply_apply K L y x).symm
    _ = killingForm K L x y := killingForm_symm y x

variable [FiniteDimensional K L] [LieAlgebra.IsKilling K L]

/-- **Universal Whitehead First Lemma (`isKilling_derivation_inner`):**
Every `D : LieDerivation K L L` on a finite-dimensional `[LieAlgebra.IsKilling K L]` is uniquely inner. -/
theorem isKilling_derivation_inner (D : LieDerivation K L L) :
    ∃! z : L, ∀ x : L, D x = ⁅z, x⁆ :=
  isKilling_whitehead_first_lemma_adjoint_apply D

/-- **Triviality of the Center** for every finite-dimensional `[LieAlgebra.IsKilling K L]`. -/
theorem bargmann_isKilling_center_trivial (K : Type*) [Field K] [LieAlgebra K L]
    [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (z : L) (hz : ∀ x : L, ⁅z, x⁆ = 0) : z = 0 :=
  isKilling_center_trivial K z hz

/-- **Derivation Induced by a Trivial-Coefficient 2-Cocycle (`derivation_of_triv_2cocycle`):**
Via `B_equiv := (killingForm K L).toDual hNondeg`, `killingForm K L (D x) y = β x y`. -/
noncomputable def derivation_of_triv_2cocycle (β : L →ₗ[K] L →ₗ[K] K) [IsTriv2Cocycle β] :
    LieDerivation K L L :=
  let hNondeg := LieAlgebra.IsKilling.killingForm_nondegenerate K L
  let e := (killingForm K L).toDual hNondeg
  let Dlin : L →ₗ[K] L := e.symm.toLinearMap.comp β
  have hDpair : ∀ x y : L, killingForm K L (Dlin x) y = β x y := fun x y => by
    change (e (e.symm (β x))) y = β x y; rw [e.apply_symm_apply]
  lieDerivationOfLinear Dlin fun x y => by
    apply eq_of_killingForm_eq K; intro z
    rw [hDpair, map_add, LinearMap.add_apply, killingForm_assoc, hDpair,
      ← lie_skew x (Dlin y), map_neg, LinearMap.neg_apply, killingForm_assoc, hDpair,
      ← lie_skew x z, map_neg, neg_neg,
      IsTriv2Cocycle.skew β ⁅y, z⁆ x, IsTriv2Cocycle.skew β ⁅z, x⁆ y]
    exact eq_of_sub_eq_zero (by linear_combination IsTriv2Cocycle.cocycle (β := β) x y z)

@[simp] theorem killingForm_derivation_of_triv_2cocycle
    (β : L →ₗ[K] L →ₗ[K] K) [IsTriv2Cocycle β] (x y : L) :
    killingForm K L (derivation_of_triv_2cocycle β x) y = β x y := by
  let e := (killingForm K L).toDual (LieAlgebra.IsKilling.killingForm_nondegenerate K L)
  change (e (e.symm (β x))) y = β x y; rw [e.apply_symm_apply]

/-- **Exact Killing-Form Representation:** `∃! z₀, ∀ x y, β x y = killingForm K L z₀ ⁅x, y⁆`. -/
theorem isKilling_triv_2cocycle_eq_killing_bracket
    (β : L →ₗ[K] L →ₗ[K] K) [IsTriv2Cocycle β] :
    ∃! z₀ : L, ∀ x y : L, β x y = killingForm K L z₀ ⁅x, y⁆ := by
  obtain ⟨z₀, hz₀, huniq⟩ := isKilling_derivation_inner (derivation_of_triv_2cocycle β)
  refine ⟨z₀, fun x y => ?_, fun z₁ hz₁ => huniq z₁ fun x => eq_of_killingForm_eq K fun y => ?_⟩
  · rw [← killingForm_derivation_of_triv_2cocycle β x y, hz₀ x, killingForm_assoc]
  · rw [killingForm_derivation_of_triv_2cocycle β x y, hz₁ x y, ← killingForm_assoc]

/-- **Bargmann's Theorem (`H²(L, K) = 0`) for EVERY `[LieAlgebra.IsKilling K L]`:** -/
theorem isKilling_H2_trivial_coeffs_eq_zero
    (β : L →ₗ[K] L →ₗ[K] K) [IsTriv2Cocycle β] : IsTriv2Coboundary β :=
  let ⟨z₀, hz₀, _⟩ := isKilling_triv_2cocycle_eq_killing_bracket β; ⟨killingForm K L z₀, hz₀⟩
/-- **Bargmann Splitting (Preserving Projection & Center):** -/
theorem isKilling_central_extension_splits_preserving
    (β : L →ₗ[K] L →ₗ[K] K) [IsTriv2Cocycle β] :
    ∃ e : CentralExt K L β ≃ₗ⁅K⁆ (L × K),
      (∀ u : CentralExt K L β, (e u).1 = u.fst) ∧ (∀ a : K, e ⟨0, a⟩ = (0, a)) :=
  (centralExt_splits_iff_coboundary β).mpr (isKilling_H2_trivial_coeffs_eq_zero β)
/-- **Bargmann Central-Extension Splitting (`isKilling_central_extension_splits`):** -/
theorem isKilling_central_extension_splits
    (β : L →ₗ[K] L →ₗ[K] K) [IsTriv2Cocycle β] :
    Nonempty (CentralExt K L β ≃ₗ⁅K⁆ (L × K)) :=
  let ⟨e, _⟩ := isKilling_central_extension_splits_preserving β; ⟨e⟩
end BargmannIsKilling

/-! ### 3. Sharp Non-Split Contrast: The 3D Heisenberg Lie Algebra `𝔥₃` (`H²(K², K) ≠ 0`) -/

/-- The 2-dimensional Abelian Lie algebra `K²` with trivial bracket `⁅x, y⁆ = 0`. -/
def Abelian2 (K : Type*) := Fin 2 → K

namespace Abelian2
variable {K : Type*} [CommRing K]
instance : AddCommGroup (Abelian2 K) := inferInstanceAs (AddCommGroup (Fin 2 → K))
instance : Module K (Abelian2 K) := inferInstanceAs (Module K (Fin 2 → K))
instance : Bracket (Abelian2 K) (Abelian2 K) := ⟨fun _ _ => 0⟩
@[simp] lemma bracket_eq_zero (x y : Abelian2 K) : ⁅x, y⁆ = 0 := rfl
instance : LieRing (Abelian2 K) where
  add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  lie_self _ := rfl
  leibniz_lie _ _ _ := by simp
instance : LieAlgebra K (Abelian2 K) where lie_smul _ _ _ := by simp
instance : IsLieAbelian (Abelian2 K) := ⟨fun _ _ => rfl⟩
end Abelian2

section HeisenbergSetup
variable (K : Type*) [CommRing K]

/-- The canonical symplectic 2-cocycle `ω(x, y) = x₀ y₁ - x₁ y₀` on `Abelian2 K`. -/
def sympCocycle2 : Abelian2 K →ₗ[K] Abelian2 K →ₗ[K] K where
  toFun x :=
    { toFun := fun y => x 0 * y 1 - x 1 * y 0
      map_add' := fun y z => by change x 0 * (y 1 + z 1) - x 1 * (y 0 + z 0) = _; ring
      map_smul' := fun c y => by
        change x 0 * (c * y 1) - x 1 * (c * y 0) = c * (x 0 * y 1 - x 1 * y 0); ring }
  map_add' x y := LinearMap.ext fun z => by
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    change (x 0 + y 0) * z 1 - (x 1 + y 1) * z 0 = (x 0 * z 1 - x 1 * z 0) + (y 0 * z 1 - y 1 * z 0)
    ring
  map_smul' c x := LinearMap.ext fun z => by
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    change (c * x 0) * z 1 - (c * x 1) * z 0 = c * (x 0 * z 1 - x 1 * z 0); ring

@[simp] theorem sympCocycle2_apply (x y : Abelian2 K) : sympCocycle2 K x y = x 0 * y 1 - x 1 * y 0 := rfl
instance sympCocycle2_isTriv2Cocycle : IsTriv2Cocycle (sympCocycle2 K) where
  self_zero x := by simp [sympCocycle2_apply, mul_comm]
  cocycle x y z := by simp [Abelian2.bracket_eq_zero]
/-- The 3-dimensional Heisenberg Lie algebra `𝔥₃(K) := CentralExt K (Abelian2 K) (sympCocycle2 K)`. -/
abbrev Heisenberg3 := CentralExt K (Abelian2 K) (sympCocycle2 K)
/-- Canonical Heisenberg commutation relation `[p, q] = z` in `𝔥₃(K)`. -/
theorem heisenberg_canonical_commutator :
    ⁅(⟨![(1 : K), 0], 0⟩ : Heisenberg3 K), (⟨![(0 : K), 1], 0⟩ : Heisenberg3 K)⁆ =
      (⟨0, 1⟩ : Heisenberg3 K) :=
  CentralExt.ext rfl (by change (1 : K) * 1 - 0 * 0 = 1; ring)
/-- `Abelian2 K × K` (the trivial central extension) is Abelian. -/
instance abelian2_prod_isLieAbelian : IsLieAbelian (Abelian2 K × K) where
  trivial p q := Prod.ext (Abelian2.bracket_eq_zero p.1 q.1) (by
    change p.2 * q.2 - q.2 * p.2 = 0; rw [mul_comm, sub_self])
end HeisenbergSetup

section HeisenbergField
variable (K : Type*) [Field K]
/-- **Non-Abelianness of `𝔥₃(K)` (`heisenberg_nonabelian`):** -/
theorem heisenberg_nonabelian :
    ¬ IsLieAbelian (CentralExt K (Abelian2 K) (sympCocycle2 K)) := fun _ => by
  have h0 : ⁅(⟨![(1 : K), 0], 0⟩ : Heisenberg3 K), (⟨![(0 : K), 1], 0⟩ : Heisenberg3 K)⁆ = 0 :=
    trivial_lie_zero _ _ _ _
  rw [heisenberg_canonical_commutator] at h0; exact one_ne_zero (congrArg CentralExt.snd h0)
/-- **`H²(K², K) ≠ 0` (`sympCocycle2_not_coboundary`):** -/
theorem sympCocycle2_not_coboundary : ¬ IsTriv2Coboundary (sympCocycle2 K) := by
  rintro ⟨α, hα⟩; have h := hα (![(1 : K), 0] : Abelian2 K) (![(0 : K), 1] : Abelian2 K)
  exact one_ne_zero <| by
    calc (1 : K) = (1 : K) * 1 - 0 * 0 := by ring
      _ = sympCocycle2 K (![(1 : K), 0] : Abelian2 K) (![(0 : K), 1] : Abelian2 K) := rfl
      _ = α 0 := h
      _ = 0 := map_zero α
/-- **No Lie Algebra Isomorphism `𝔥₃(K) ≇ K² × K` (`heisenberg_not_iso_trivial_product`):** -/
theorem heisenberg_not_iso_trivial_product :
    IsEmpty (CentralExt K (Abelian2 K) (sympCocycle2 K) ≃ₗ⁅K⁆ (Abelian2 K × K)) :=
  ⟨fun e => heisenberg_nonabelian K ((lie_abelian_iff_equiv_lie_abelian e).mpr inferInstance)⟩
/-- **Combined Heisenberg Non-Split Contrast (`heisenberg_central_extension_nonsplit`):** -/
theorem heisenberg_central_extension_nonsplit :
    ¬ IsLieAbelian (CentralExt K (Abelian2 K) (sympCocycle2 K)) ∧
      ¬ IsTriv2Coboundary (sympCocycle2 K) ∧
      IsEmpty (CentralExt K (Abelian2 K) (sympCocycle2 K) ≃ₗ⁅K⁆ (Abelian2 K × K)) :=
  ⟨heisenberg_nonabelian K, sympCocycle2_not_coboundary K, heisenberg_not_iso_trivial_product K⟩
end HeisenbergField

/-! ### 4. Concrete Mathlib Instantiations (`sl₂(ℂ)`, `sl₂(ℚ)`, `sl₃(ℚ)`) -/

section ConcreteInstantiations
/-- **Concrete Instantiation 1 (`sl₂(K)` over ANY `[Field K] [CharZero K]`):** -/
theorem sl2_central_extensions_split (K : Type*) [Field K] [CharZero K]
    (β : SpecialLinear.sl (Fin 2) K →ₗ[K] SpecialLinear.sl (Fin 2) K →ₗ[K] K) [IsTriv2Cocycle β] :
    IsTriv2Coboundary β ∧
      Nonempty (CentralExt K (SpecialLinear.sl (Fin 2) K) β ≃ₗ⁅K⁆ (SpecialLinear.sl (Fin 2) K × K)) :=
  ⟨isKilling_H2_trivial_coeffs_eq_zero β, isKilling_central_extension_splits β⟩
/-- **Concrete Instantiation 2 (`sl₂(ℂ)`):** Bargmann splitting for Mathlib's `sl (Fin 2) ℂ`. -/
theorem sl2_complex_central_extensions_split
    (β : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] ℂ) [IsTriv2Cocycle β] :
    IsTriv2Coboundary β ∧
      Nonempty (CentralExt ℂ (SpecialLinear.sl (Fin 2) ℂ) β ≃ₗ⁅ℂ⁆ (SpecialLinear.sl (Fin 2) ℂ × ℂ)) :=
  sl2_central_extensions_split ℂ β
/-- **Concrete Instantiation 3 (`sl₂(ℚ)`):** Bargmann splitting for Mathlib's `sl (Fin 2) ℚ`. -/
theorem sl2_rat_central_extensions_split
    (β : SpecialLinear.sl (Fin 2) ℚ →ₗ[ℚ] SpecialLinear.sl (Fin 2) ℚ →ₗ[ℚ] ℚ) [IsTriv2Cocycle β] :
    IsTriv2Coboundary β ∧
      Nonempty (CentralExt ℚ (SpecialLinear.sl (Fin 2) ℚ) β ≃ₗ⁅ℚ⁆ (SpecialLinear.sl (Fin 2) ℚ × ℚ)) :=
  sl2_central_extensions_split ℚ β
/-- **Concrete Instantiation 4 (`sl₃(ℚ)`):** Bargmann splitting for Mathlib's `sl (Fin 3) ℚ`. -/
theorem sl3_central_extensions_split
    (β : SpecialLinear.sl (Fin 3) ℚ →ₗ[ℚ] SpecialLinear.sl (Fin 3) ℚ →ₗ[ℚ] ℚ) [IsTriv2Cocycle β] :
    IsTriv2Coboundary β ∧
      Nonempty (CentralExt ℚ (SpecialLinear.sl (Fin 3) ℚ) β ≃ₗ⁅ℚ⁆ (SpecialLinear.sl (Fin 3) ℚ × ℚ)) :=
  ⟨isKilling_H2_trivial_coeffs_eq_zero β, isKilling_central_extension_splits β⟩
/-- **Non-Vacuity Witness on `sl₂(ℚ)`:** nonzero 2-cocycle `β(x, y) = κ(H, ⁅x, y⁆)` (`β(E, F) = 8 ≠ 0`). -/
theorem sl2_rat_nonzero_triv_2cocycle_witness :
    ∃ β : SpecialLinear.sl (Fin 2) ℚ →ₗ[ℚ] SpecialLinear.sl (Fin 2) ℚ →ₗ[ℚ] ℚ,
      IsTriv2Cocycle β ∧ β (sl2GenEK ℚ) (sl2GenFK ℚ) ≠ 0 := by
  let α : SpecialLinear.sl (Fin 2) ℚ →ₗ[ℚ] ℚ := killingForm ℚ _ (sl2GenHK ℚ)
  let β : SpecialLinear.sl (Fin 2) ℚ →ₗ[ℚ] SpecialLinear.sl (Fin 2) ℚ →ₗ[ℚ] ℚ :=
    { toFun := fun x => α.comp (LieAlgebra.ad ℚ _ x)
      map_add' := fun _ _ => LinearMap.ext fun _ => by simp
      map_smul' := fun _ _ => LinearMap.ext fun _ => by simp }
  have hβ : ∀ x y, β x y = α ⁅x, y⁆ := fun _ _ => rfl
  refine ⟨β, isTriv2Cocycle_of_coboundary β ⟨α, hβ⟩, ?_⟩
  rw [hβ]
  have hEF : ⁅sl2GenEK ℚ, sl2GenFK ℚ⁆ = sl2GenHK ℚ := by
    apply Subtype.ext; rw [SpecialLinear.sl_bracket]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sl2GenHK, sl2GenEK, sl2GenFK]
  rw [hEF]; change killingForm ℚ (SpecialLinear.sl (Fin 2) ℚ) (sl2GenHK ℚ) (sl2GenHK ℚ) ≠ 0
  rw [sl2_killingForm_field]
  simp [sl2GenHK]
end ConcreteInstantiations
end EverythingIsALie.Lie.Representations