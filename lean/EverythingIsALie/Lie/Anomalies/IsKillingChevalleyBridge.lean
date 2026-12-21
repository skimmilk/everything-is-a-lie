/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.Lie.Weights.Killing
import Mathlib.Algebra.Lie.Classical
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic
import EverythingIsALie.Lie.Representations.NilpotentWeylAction

/-!
# Unconditional Mathlib `[LieAlgebra.IsKilling K L]` Off-Cartan Chevalley Cubic Bridge

Proves off-Cartan Chevalley restriction for symmetric invariant cubic forms on Mathlib
`[LieAlgebra.IsKilling K L]` Lie algebras over any characteristic-zero field `K`:
1. **General `CharZero` field lift (`§1–2`):** `repSymCubicTraceK`, `InvSym3FormK`,
   `repSymCubicFormK`, `invSym3K_polarize`, `IsRootVecK`, and `chevalley_cubic_restriction_injective_field`.
2. **Unconditional Mathlib `[LieAlgebra.IsKilling K L]` theorems (`§3`):**
   `isKilling_chevalley_cubic_restriction_injective` (`_of_isAlgClosed`),
   `isKilling_repSymCubicTrace_eq_zero_iff_cartan`, `repSymCubicTraceK_eq_zero_of_dual_equiv`,
   `repSymCubicTraceK_eq_zero_of_invariant_bilin`, `isKilling_selfDual_rep_full_off_cartan_cubic_vanishes`,
   `isKilling_neg_cartan_cubic_vanishes`, and `isKilling_adjoint_rep_full_off_cartan_cubic_vanishes`.
3. **Concrete non-vacuity instantiations (`§4`):** `sl (Fin 2) K` (`IsKilling`,
   `IsCartanSubalgebra`, `IsTriangularizable`) over `[Field K] [CharZero K]` and `sl (Fin 3) ℚ`.
-/

namespace EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Algebras
open scoped Matrix
open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. General `CommRing` / `CharZero` Field Lift of Cubic Traces & `InvSym3FormK` -/

section FieldCubicForms
variable (K : Type*) [CommRing K]
variable {L V : Type*} [LieRing L] [LieAlgebra K L] [AddCommGroup V] [Module K V]

/-- Symmetrized cubic anomaly trace `A_ρ(x, y, z) = Tr_V(ρ(x)ρ(y)ρ(z) + ρ(y)ρ(x)ρ(z))` over `K`. -/
noncomputable def repSymCubicTraceK (ρ : L →ₗ⁅K⁆ Module.End K V) (x y z : L) : K :=
  LinearMap.trace K V (ρ x * ρ y * ρ z + ρ y * ρ x * ρ z)

/-- Rational specialization of `repSymCubicTraceK`. -/
noncomputable abbrev repSymCubicTrace {L₀ V₀ : Type*} [LieRing L₀] [LieAlgebra ℚ L₀]
    [AddCommGroup V₀] [Module ℚ V₀] (ρ : L₀ →ₗ⁅ℚ⁆ Module.End ℚ V₀) (x y z : L₀) : ℚ :=
  repSymCubicTraceK ℚ ρ x y z

theorem repSymCubicTrace_diag {L₀ V₀ : Type*} [LieRing L₀] [LieAlgebra ℚ L₀]
    [AddCommGroup V₀] [Module ℚ V₀] (ρ : L₀ →ₗ⁅ℚ⁆ Module.End ℚ V₀) (x : L₀) :
    repSymCubicTrace ρ x x x = 2 * LinearMap.trace ℚ V₀ ((ρ x) ^ 3) := by
  unfold repSymCubicTrace repSymCubicTraceK; rw [map_add, ← two_mul, pow_three, mul_assoc]
theorem repSymCubicTraceK_symm12 (ρ : L →ₗ⁅K⁆ Module.End K V) (x y z : L) :
    repSymCubicTraceK K ρ y x z = repSymCubicTraceK K ρ x y z := by unfold repSymCubicTraceK; rw [add_comm]
theorem repSymCubicTraceK_symm23 (ρ : L →ₗ⁅K⁆ Module.End K V) (x y z : L) :
    repSymCubicTraceK K ρ x z y = repSymCubicTraceK K ρ x y z := by
  unfold repSymCubicTraceK
  rw [map_add, map_add,
    show LinearMap.trace K V (ρ x * ρ z * ρ y) = LinearMap.trace K V (ρ y * ρ x * ρ z) by
      rw [LinearMap.trace_mul_comm K (ρ x * ρ z) (ρ y), ← mul_assoc],
    show LinearMap.trace K V (ρ z * ρ x * ρ y) = LinearMap.trace K V (ρ x * ρ y * ρ z) by
      rw [mul_assoc (ρ z), LinearMap.trace_mul_comm K (ρ z) (ρ x * ρ y)], add_comm]
theorem repSymCubicTraceK_symm13 (ρ : L →ₗ⁅K⁆ Module.End K V) (x y z : L) :
    repSymCubicTraceK K ρ z y x = repSymCubicTraceK K ρ x y z := by
  rw [repSymCubicTraceK_symm12, repSymCubicTraceK_symm23, repSymCubicTraceK_symm12]
theorem repSymCubicTraceK_diag (ρ : L →ₗ⁅K⁆ Module.End K V) (x : L) :
    repSymCubicTraceK K ρ x x x = 2 * LinearMap.trace K V ((ρ x) ^ 3) := by
  unfold repSymCubicTraceK; rw [map_add, ← two_mul, pow_three, mul_assoc]
private lemma trace_ad_triple_zero_K (W A B C : Module.End K V) :
    LinearMap.trace K V ((W * A - A * W) * B * C + A * (W * B - B * W) * C + A * B * (W * C - C * W)) = 0 := by
  have h : (W * A - A * W) * B * C + A * (W * B - B * W) * C + A * B * (W * C - C * W) =
      W * (A * B * C) - (A * B * C) * W := by simp only [sub_mul, mul_sub, mul_assoc]; abel
  rw [h, map_sub, LinearMap.trace_mul_comm, sub_self]

/-- **Universal Lie-Invariance of `repSymCubicTraceK`** over any commutative ring `K`. -/
theorem repSymCubicTraceK_lie_invariant (ρ : L →ₗ⁅K⁆ Module.End K V) (w x y z : L) :
    repSymCubicTraceK K ρ ⁅w, x⁆ y z + repSymCubicTraceK K ρ x ⁅w, y⁆ z +
      repSymCubicTraceK K ρ x y ⁅w, z⁆ = 0 := by
  unfold repSymCubicTraceK; simp only [LieHom.map_lie, LieRing.of_associative_ring_bracket, ← map_add]
  rw [show ((ρ w * ρ x - ρ x * ρ w) * ρ y * ρ z + ρ y * (ρ w * ρ x - ρ x * ρ w) * ρ z) +
      (ρ x * (ρ w * ρ y - ρ y * ρ w) * ρ z + (ρ w * ρ y - ρ y * ρ w) * ρ x * ρ z) +
      (ρ x * ρ y * (ρ w * ρ z - ρ z * ρ w) + ρ y * ρ x * (ρ w * ρ z - ρ z * ρ w)) =
      ((ρ w * ρ x - ρ x * ρ w) * ρ y * ρ z + ρ x * (ρ w * ρ y - ρ y * ρ w) * ρ z + ρ x * ρ y * (ρ w * ρ z - ρ z * ρ w)) +
      ((ρ w * ρ y - ρ y * ρ w) * ρ x * ρ z + ρ y * (ρ w * ρ x - ρ x * ρ w) * ρ z + ρ y * ρ x * (ρ w * ρ z - ρ z * ρ w)) by abel,
    map_add, trace_ad_triple_zero_K, trace_ad_triple_zero_K, add_zero]

/-- A `K`-trilinear, fully symmetric, `L`-invariant cubic form on a Lie algebra `L` over `K`. -/
structure InvSym3FormK (K L : Type*) [CommRing K] [LieRing L] [LieAlgebra K L] where
  toFun : L →ₗ[K] L →ₗ[K] L →ₗ[K] K
  symm12 : ∀ x y z : L, toFun y x z = toFun x y z
  symm23 : ∀ x y z : L, toFun x z y = toFun x y z
  lie_inv : ∀ w x y z : L, toFun ⁅w, x⁆ y z + toFun x ⁅w, y⁆ z + toFun x y ⁅w, z⁆ = 0

instance {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] :
    CoeFun (InvSym3FormK K L) (fun _ => L → L → L → K) := ⟨fun T x y z => T.toFun x y z⟩

/-- Package `repSymCubicTraceK K ρ` as a concrete `InvSym3FormK K L`. -/
noncomputable def repSymCubicFormK (ρ : L →ₗ⁅K⁆ Module.End K V) : InvSym3FormK K L where
  toFun :=
    { toFun := fun x =>
        { toFun := fun y =>
            { toFun := fun z => repSymCubicTraceK K ρ x y z
              map_add' := fun _ _ => by simp only [repSymCubicTraceK, map_add, mul_add]; ring
              map_smul' := fun _ _ => by simp only [repSymCubicTraceK, map_add, map_smul, Algebra.mul_smul_comm, smul_eq_mul, RingHom.id_apply]; ring }
          map_add' := fun _ _ => LinearMap.ext fun _ => by simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, repSymCubicTraceK, map_add, mul_add, add_mul]; ring
          map_smul' := fun _ _ => LinearMap.ext fun _ => by simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, repSymCubicTraceK, map_add, map_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => by simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, repSymCubicTraceK, map_add, mul_add, add_mul]; ring
      map_smul' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => by simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, repSymCubicTraceK, map_add, map_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_eq_mul, RingHom.id_apply]; ring }
  symm12 := repSymCubicTraceK_symm12 K ρ; symm23 := repSymCubicTraceK_symm23 K ρ; lie_inv := repSymCubicTraceK_lie_invariant K ρ

@[simp] theorem repSymCubicFormK_apply (ρ : L →ₗ⁅K⁆ Module.End K V) (x y z : L) :
    repSymCubicFormK K ρ x y z = repSymCubicTraceK K ρ x y z := rfl
end FieldCubicForms

section InvSym3KBasic
variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]

lemma InvSym3FormK.symm12' (T : InvSym3FormK K L) (x y z : L) : T y x z = T x y z := T.symm12 x y z
lemma InvSym3FormK.symm23' (T : InvSym3FormK K L) (x y z : L) : T x z y = T x y z := T.symm23 x y z
lemma InvSym3FormK.lie_inv' (T : InvSym3FormK K L) (w x y z : L) : T ⁅w, x⁆ y z + T x ⁅w, y⁆ z + T x y ⁅w, z⁆ = 0 := T.lie_inv w x y z
lemma InvSym3FormK.symm13 (T : InvSym3FormK K L) (x y z : L) : T z y x = T x y z := by rw [T.symm12', T.symm23', T.symm12']
lemma InvSym3FormK.cycle (T : InvSym3FormK K L) (x y z : L) : T z x y = T x y z := by rw [T.symm12', T.symm23']
@[simp] lemma InvSym3FormK.add₁ (T : InvSym3FormK K L) (x₁ x₂ y z : L) : T (x₁ + x₂) y z = T x₁ y z + T x₂ y z := by change T.toFun (x₁ + x₂) y z = _; simp only [map_add, LinearMap.add_apply]
@[simp] lemma InvSym3FormK.add₂ (T : InvSym3FormK K L) (x y₁ y₂ z : L) : T x (y₁ + y₂) z = T x y₁ z + T x y₂ z := by change T.toFun x (y₁ + y₂) z = _; simp only [map_add, LinearMap.add_apply]
@[simp] lemma InvSym3FormK.add₃ (T : InvSym3FormK K L) (x y z₁ z₂ : L) : T x y (z₁ + z₂) = T x y z₁ + T x y z₂ := by change T.toFun x y (z₁ + z₂) = _; simp only [map_add]
@[simp] lemma InvSym3FormK.smul₁ (T : InvSym3FormK K L) (c : K) (x y z : L) : T (c • x) y z = c * T x y z := by change T.toFun (c • x) y z = _; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
@[simp] lemma InvSym3FormK.smul₂ (T : InvSym3FormK K L) (c : K) (x y z : L) : T x (c • y) z = c * T x y z := by change T.toFun x (c • y) z = _; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
@[simp] lemma InvSym3FormK.smul₃ (T : InvSym3FormK K L) (c : K) (x y z : L) : T x y (c • z) = c * T x y z := by change T.toFun x y (c • z) = _; simp only [map_smul, smul_eq_mul]

private lemma invSym3K_add_diag (T : InvSym3FormK K L) (a b : L) :
    T (a + b) (a + b) (a + b) = T a a a + 3 * T a a b + 3 * T a b b + T b b b := by
  simp only [T.add₁, T.add₂, T.add₃]
  change _ = T.toFun a a a + 3 * T.toFun a a b + 3 * T.toFun a b b + T.toFun b b b
  rw [T.symm12 a b a, T.symm23 a a b, T.symm12 a b b, show T.toFun b b a = T.toFun a b b from T.symm13 a b b]; ring

/-- **Cubic Polarization Identity** over any commutative ring `K`. -/
theorem invSym3K_polarize (T : InvSym3FormK K L) (x y z : L) :
    6 * T x y z = T (x + y + z) (x + y + z) (x + y + z) - T (x + y) (x + y) (x + y)
      - T (x + z) (x + z) (x + z) - T (y + z) (y + z) (y + z) + T x x x + T y y y + T z z z := by
  rw [invSym3K_add_diag T (x + y) z, invSym3K_add_diag T x z, invSym3K_add_diag T y z, T.add₁ x y z z,
    show T (x + y) (x + y) z = T x x z + 2 * T x y z + T y y z by
      simp only [T.add₁, T.add₂]; change T.toFun x x z + T.toFun x y z + (T.toFun y x z + T.toFun y y z) = _; rw [T.symm12 x y z]; ring]
  ring

/-- `x : L` is a weight vector of weight `α : H → K` under `ad H`. -/
def IsRootVecK (H : Submodule K L) (α : H → K) (x : L) : Prop := ∀ h : H, ⁅(h : L), x⁆ = α h • x

/-- Rational root-vector predicate `⁅h, x⁆ = α(h) • x` for a linear functional `α : H →ₗ[ℚ] ℚ`. -/
def IsRootVec {L₀ : Type*} [LieRing L₀] [LieAlgebra ℚ L₀]
    (H : Submodule ℚ L₀) (α : H →ₗ[ℚ] ℚ) (x : L₀) : Prop := ∀ h : H, ⁅(h : L₀), x⁆ = α h • x

/-- Purely algebraic root-space decomposition `L = H ⊕ ⨁_i ℚ·vec_i` over `ℚ`. -/
structure RootSpaceDecomp (L₀ : Type*) [LieRing L₀] [LieAlgebra ℚ L₀] (ι : Type*) where
  H : Submodule ℚ L₀
  H_abelian : ∀ h₁ h₂ : H, ⁅(h₁ : L₀), (h₂ : L₀)⁆ = 0
  zero_weight_mem_H : ∀ z : L₀, (∀ h : H, ⁅(h : L₀), z⁆ = 0) → z ∈ H
  vec : ι → L₀
  root : ι → (H →ₗ[ℚ] ℚ)
  root_ne_zero : ∀ i, root i ≠ 0
  isRootVec : ∀ i, IsRootVec H (root i) (vec i)
  span_eq_top : H ⊔ Submodule.span ℚ (Set.range vec) = ⊤
lemma IsRootVecK.bracket {H : Submodule K L} {α β : H → K} {x y : L}
    (hx : IsRootVecK H α x) (hy : IsRootVecK H β y) : IsRootVecK H (α + β) ⁅x, y⁆ := fun h => by
  rw [leibniz_lie, hx h, hy h, smul_lie, lie_smul, ← add_smul, Pi.add_apply]
private lemma exists_fun_ne_zero {ι : Type*} {f : ι → K} (hf : f ≠ 0) : ∃ a : ι, f a ≠ 0 := by
  by_contra hall; push Not at hall; exact hf (funext hall)
private lemma fun_sum_three_eq_zero {ι : Type*} {a b c : ι → K} (hsum : a + b + c = 0) : c + a = -b := by
  funext m; have hm := congrFun hsum m; simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at hm ⊢
  calc c m + a m = (a m + b m + c m) - b m := by ring
    _ = -b m := by rw [hm, zero_sub]
private lemma linearMap_eq_zero_of_iSup_eq_top {ι : Type*} {W : ι → Submodule K L}
    (hTop : (⨆ α, W α) = ⊤) (φ : L →ₗ[K] K) (hW : ∀ α, ∀ x ∈ W α, φ x = 0) : ∀ x : L, φ x = 0 := by
  have hker : (⊤ : Submodule K L) ≤ LinearMap.ker φ := by rw [← hTop]; exact iSup_le fun α x hx => LinearMap.mem_ker.mpr (hW α x hx)
  exact fun x => LinearMap.mem_ker.mp (hker trivial)
end InvSym3KBasic

/-! ### 2. Purely Algebraic Root-Space Chevalley Restriction Over Any `CharZero` Field -/

section InvSym3KChevalley
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]

/-- **Cubic Polarization on a Submodule** over any `[Field K] [CharZero K]`. -/
theorem invSym3K_vanishes_on_submodule_of_diag (T : InvSym3FormK K L) (H : Submodule K L)
    (hDiag : ∀ h ∈ H, T h h h = 0) : ∀ h₁ ∈ H, ∀ h₂ ∈ H, ∀ h₃ ∈ H, T h₁ h₂ h₃ = 0 := by
  intro h₁ hh₁ h₂ hh₂ h₃ hh₃; have hpol := invSym3K_polarize T h₁ h₂ h₃
  rw [hDiag _ (H.add_mem (H.add_mem hh₁ hh₂) hh₃), hDiag _ (H.add_mem hh₁ hh₂),
    hDiag _ (H.add_mem hh₁ hh₃), hDiag _ (H.add_mem hh₂ hh₃),
    hDiag _ hh₁, hDiag _ hh₂, hDiag _ hh₃] at hpol
  exact (mul_eq_zero.mp (show (6 : K) * T h₁ h₂ h₃ = 0 by rw [hpol]; ring)).resolve_left (by norm_num)

omit [CharZero K] in
/-- **Lemma 1 (Weight Conservation over `K`):** `α + β + γ ≠ 0 → T x y z = 0`. -/
theorem invSym3K_root_weight_conservation (T : InvSym3FormK K L) {H : Submodule K L}
    {α β γ : H → K} {x y z : L} (hx : IsRootVecK H α x) (hy : IsRootVecK H β y)
    (hz : IsRootVecK H γ z) (hne : α + β + γ ≠ 0) : T x y z = 0 := by
  obtain ⟨h, hh⟩ := exists_fun_ne_zero hne; have hinv := T.lie_inv' (h : L) x y z
  rw [hx h, hy h, hz h, T.smul₁, T.smul₂, T.smul₃] at hinv
  exact (mul_eq_zero.mp (show (α + β + γ) h * T x y z = 0 by simp only [Pi.add_apply]; linear_combination hinv)).resolve_left hh

/-- **Lemma 2 (Cartan–Root–Negative-Root Vanishing over `K`):** if `T` vanishes on `H³`, `α ≠ 0`,
`y` has weight `-α`, and `⁅y, x⁆ ∈ H`, then `T h x y = 0` for every `h ∈ H`. -/
theorem invSym3K_h_root_neg_root_zero (T : InvSym3FormK K L) {H : Submodule K L}
    (hH : ∀ h₁ ∈ H, ∀ h₂ ∈ H, ∀ h₃ ∈ H, T h₁ h₂ h₃ = 0)
    {α : H → K} (hα : α ≠ 0) {x y : L} (hy : IsRootVecK H (-α) y) (hyx : ⁅y, x⁆ ∈ H) :
    ∀ h ∈ H, T h x y = 0 := by
  have hpair : ∀ h₁ h₂ : H, α h₁ * T (h₂ : L) x y + α h₂ * T (h₁ : L) x y = 0 := fun h₁ h₂ => by
    have hinv := T.lie_inv' y (h₁ : L) (h₂ : L) x
    have hyh : ∀ h : H, ⁅y, (h : L)⁆ = α h • y := fun h => by rw [← lie_skew, hy h, Pi.neg_apply, neg_smul, neg_neg]
    rwa [hyh h₁, hyh h₂, T.smul₁, T.smul₂, hH _ h₁.2 _ h₂.2 _ hyx, add_zero, T.cycle (h₂ : L) x y, T.symm23' (h₁ : L) x y] at hinv
  obtain ⟨h₀, hh₀⟩ := exists_fun_ne_zero hα
  have h0zero : T (h₀ : L) x y = 0 :=
    (mul_eq_zero.mp (show (2 * α h₀) * T (h₀ : L) x y = 0 by linear_combination hpair h₀ h₀)).resolve_left (mul_ne_zero (by norm_num) hh₀)
  intro h hh; have hEq := hpair h₀ ⟨h, hh⟩; rw [h0zero, mul_zero, add_zero] at hEq
  exact (mul_eq_zero.mp hEq).resolve_left hh₀

/-- **Lemma 3 (Triple-Root Vanishing over `K`):** if `T` vanishes on `H³`, `x, y, z` have nonzero
weights `α, β, γ` with `α + β + γ = 0`, and `⁅⁅z, x⁆, y⁆, ⁅⁅z, y⁆, x⁆ ∈ H`, then `T x y z = 0`. -/
theorem invSym3K_three_roots_zero_of_cartan_zero (T : InvSym3FormK K L) {H : Submodule K L}
    (hH : ∀ h₁ ∈ H, ∀ h₂ ∈ H, ∀ h₃ ∈ H, T h₁ h₂ h₃ = 0)
    {α β γ : H → K} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hsum : α + β + γ = 0)
    {x y z : L} (hx : IsRootVecK H α x) (hy : IsRootVecK H β y) (hz : IsRootVecK H γ z)
    (hzxy : ⁅⁅z, x⁆, y⁆ ∈ H) (hzyx : ⁅⁅z, y⁆, x⁆ ∈ H) : T x y z = 0 := by
  have hzx : IsRootVecK H (-β) ⁅z, x⁆ := by simpa [fun_sum_three_eq_zero hsum] using hz.bracket hx
  have hzy : IsRootVecK H (-α) ⁅z, y⁆ := by
    simpa [fun_sum_three_eq_zero (show β + α + γ = 0 by rwa [add_comm β α])] using hz.bracket hy
  obtain ⟨h, hh⟩ := exists_fun_ne_zero hγ; have hinv := T.lie_inv' z x y (h : L)
  have ht1 : T ⁅z, x⁆ y (h : L) = 0 := by rw [T.symm13 (h : L) y ⁅z, x⁆]; exact invSym3K_h_root_neg_root_zero T hH hβ hzx hzxy (h : L) h.2
  have ht2 : T x ⁅z, y⁆ (h : L) = 0 := by rw [← T.cycle x ⁅z, y⁆ (h : L)]; exact invSym3K_h_root_neg_root_zero T hH hα hzy hzyx (h : L) h.2
  have hzh : ⁅z, (h : L)⁆ = (-γ h) • z := by rw [← lie_skew, hz h, neg_smul]
  rw [ht1, ht2, zero_add, zero_add, hzh, T.smul₃] at hinv
  exact (mul_eq_zero.mp hinv).resolve_left (neg_ne_zero.mpr hh)

private lemma invSym3K_zero_of_cartan_pair (T : InvSym3FormK K L) {H : Submodule K L}
    (hH : ∀ h₁ ∈ H, ∀ h₂ ∈ H, ∀ h₃ ∈ H, T h₁ h₂ h₃ = 0) (hZero : ∀ z : L, IsRootVecK H 0 z → z ∈ H)
    {β γ : H → K} {u v w : L} (hu : IsRootVecK H 0 u) (hv : IsRootVecK H β v)
    (hw : IsRootVecK H γ w) (hβ : β ≠ 0) (hbc : β + γ = 0) : T u v w = 0 := by
  have hγ : γ = -β := eq_neg_of_add_eq_zero_right hbc; subst hγ
  exact invSym3K_h_root_neg_root_zero T hH hβ hw
    (hZero _ (by have h := hw.bracket hv; rwa [neg_add_cancel] at h)) u (hZero u hu)

private lemma invSym3K_zero_on_weight_triple (T : InvSym3FormK K L) {H : Submodule K L}
    (hH : ∀ h₁ ∈ H, ∀ h₂ ∈ H, ∀ h₃ ∈ H, T h₁ h₂ h₃ = 0) (hZero : ∀ z : L, IsRootVecK H 0 z → z ∈ H)
    {α β γ : H → K} {u v w : L} (hu : IsRootVecK H α u) (hv : IsRootVecK H β v) (hw : IsRootVecK H γ w) :
    T u v w = 0 := by
  by_cases hsum : α + β + γ ≠ 0
  · exact invSym3K_root_weight_conservation T hu hv hw hsum
  push Not at hsum
  by_cases hα : α = 0
  · subst hα; by_cases hβ : β = 0
    · subst hβ; have hγ : γ = 0 := by simpa using hsum
      subst hγ; exact hH u (hZero u hu) v (hZero v hv) w (hZero w hw)
    · exact invSym3K_zero_of_cartan_pair T hH hZero hu hv hw hβ (by simpa using hsum)
  · by_cases hβ : β = 0
    · subst hβ; rw [← T.symm12']; exact invSym3K_zero_of_cartan_pair T hH hZero hv hu hw hα (by simpa using hsum)
    · by_cases hγ : γ = 0
      · subst hγ; rw [← T.cycle]; exact invSym3K_zero_of_cartan_pair T hH hZero hw hu hv hα (by simpa using hsum)
      · have hwuv : ⁅⁅w, u⁆, v⁆ ∈ H := hZero _ (by
          have h1 : IsRootVecK H (-β) ⁅w, u⁆ := by simpa [fun_sum_three_eq_zero hsum] using hw.bracket hu
          have h2 := h1.bracket hv; rwa [neg_add_cancel] at h2)
        have hwvu : ⁅⁅w, v⁆, u⁆ ∈ H := hZero _ (by
          have h1 : IsRootVecK H (-α) ⁅w, v⁆ := by
            simpa [fun_sum_three_eq_zero (show β + α + γ = 0 by rwa [add_comm β α])] using hw.bracket hv
          have h2 := h1.bracket hu; rwa [neg_add_cancel] at h2)
        exact invSym3K_three_roots_zero_of_cartan_zero T hH hα hβ hγ hsum hu hv hw hwuv hwvu

/-- **General `CharZero` Field Chevalley Cubic Restriction Injectivity (`Sym³(𝔤*)^𝔤 → Sym³(𝔥*)^W`):**
If `H ≤ L` contains its centralizer and `L = ⨆ α, W α` is spanned by `ad H`-weight spaces `W α`,
then ANY `L`-invariant symmetric trilinear form `T` vanishes on `L³` iff `T h h h = 0` on `H`. -/
theorem chevalley_cubic_restriction_injective_field
    (H : Submodule K L) (W : (H → K) → Submodule K L)
    (hZero : ∀ z : L, IsRootVecK H 0 z → z ∈ H)
    (hRoot : ∀ (α : H → K), ∀ x ∈ W α, IsRootVecK H α x)
    (hTop : (⨆ α : H → K, W α) = ⊤) (T : InvSym3FormK K L) :
    (∀ h ∈ H, T h h h = 0) ↔ (∀ x y z : L, T x y z = 0) := by
  refine ⟨fun hDiag => ?_, fun hAll h _ => hAll h h h⟩
  have hH := invSym3K_vanishes_on_submodule_of_diag T H hDiag
  have hGen : ∀ {u v : L} {α β : H → K}, IsRootVecK H α u → IsRootVecK H β v → ∀ z : L, T u v z = 0 :=
    fun {u v _ _} hu hv => linearMap_eq_zero_of_iSup_eq_top hTop (T.toFun u v) fun γ z hz =>
      invSym3K_zero_on_weight_triple T hH hZero hu hv (hRoot γ z hz)
  have hGen1 : ∀ {u : L} {α : H → K}, IsRootVecK H α u → ∀ y z : L, T u y z = 0 :=
    fun {u _} hu y z => linearMap_eq_zero_of_iSup_eq_top hTop ((T.toFun u).flip z)
      (fun β w hw => hGen hu (hRoot β w hw) z) y
  intro x y z
  exact linearMap_eq_zero_of_iSup_eq_top hTop
    { toFun := fun u => T u y z, map_add' := fun u₁ u₂ => T.add₁ u₁ u₂ y z, map_smul' := fun _ _ => by simp }
    (fun α u hu => hGen1 (hRoot α u hu) y z) x
end InvSym3KChevalley

/-! ### 3. Unconditional Mathlib `[LieAlgebra.IsKilling K L]` Theorems -/

section IsKillingBridge
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]

/-- **Headline Theorem 1 (Unconditional Mathlib `[LieAlgebra.IsKilling K L]` Chevalley Cubic
Restriction):** For EVERY finite-dimensional `[LieAlgebra.IsKilling K L]` over ANY `[CharZero K]`
field, EVERY splitting Cartan `H` (`[H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]`),
and EVERY `T : InvSym3FormK K L`: `(∀ h ∈ H, T h h h = 0) ↔ (∀ x y z : L, T x y z = 0)`. -/
theorem isKilling_chevalley_cubic_restriction_injective
    [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
    (T : InvSym3FormK K L) :
    (∀ h ∈ H, T h h h = 0) ↔ (∀ x y z : L, T x y z = 0) := by
  let W : (H.toSubmodule → K) → Submodule K L :=
    fun α => (LieAlgebra.rootSpace H (fun h : H => α ⟨h.1, h.2⟩) : Submodule K L)
  have hZero : ∀ z : L, IsRootVecK H.toSubmodule 0 z → z ∈ H.toSubmodule := fun z hz => by
    have hmem0 : z ∈ LieAlgebra.rootSpace H (0 : H → K) := by
      rw [LieAlgebra.rootSpace, LieModule.mem_genWeightSpace]
      exact fun h => ⟨1, by simpa [pow_one, LieModule.toEnd_apply_apply] using hz ⟨h.1, h.2⟩⟩
    rwa [LieAlgebra.rootSpace_zero_eq K L H] at hmem0
  have hTop : (⨆ α : H.toSubmodule → K, W α) = ⊤ := by
    rw [eq_top_iff, ← LieSubmodule.iSup_toSubmodule_eq_top.mpr (LieModule.iSup_genWeightSpace_eq_top K H L)]
    exact iSup_le fun β => le_iSup W (fun h : H.toSubmodule => β ⟨h.1, h.2⟩)
  exact chevalley_cubic_restriction_injective_field H.toSubmodule W hZero
    (fun α x hx h => LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hx ⟨h.1, h.2⟩) hTop T

/-- Over any algebraically closed `CharZero` field (such as `ℂ`), `IsTriangularizable` is automatic. -/
theorem isKilling_chevalley_cubic_restriction_injective_of_isAlgClosed
    [IsAlgClosed K] [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (H : LieSubalgebra K L) [H.IsCartanSubalgebra] (T : InvSym3FormK K L) :
    (∀ h ∈ H, T h h h = 0) ↔ (∀ x y z : L, T x y z = 0) :=
  isKilling_chevalley_cubic_restriction_injective H T

/-- **Headline Theorem 2 (Representation-Level `[LieAlgebra.IsKilling K L]` Chevalley Restriction):**
`(∀ h ∈ H, Tr_V((ρ h)³) = 0) ↔ (∀ x y z : L, repSymCubicTraceK K ρ x y z = 0)`. -/
theorem isKilling_repSymCubicTrace_eq_zero_iff_cartan
    [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
    {V : Type*} [AddCommGroup V] [Module K V] (ρ : L →ₗ⁅K⁆ Module.End K V) :
    (∀ h ∈ H, LinearMap.trace K V ((ρ h) ^ 3) = 0) ↔
      (∀ x y z : L, repSymCubicTraceK K ρ x y z = 0) := by
  have hChev := isKilling_chevalley_cubic_restriction_injective H (repSymCubicFormK K ρ)
  refine ⟨fun hH => hChev.mp fun h hh => by rw [repSymCubicFormK_apply, repSymCubicTraceK_diag, hH h hh, mul_zero],
    fun hAll h hh => (mul_eq_zero.mp (by rw [← repSymCubicTraceK_diag]; exact hChev.mpr hAll h hh)).resolve_left (by norm_num)⟩

/-- **Coordinate-Free Self-Dual Representation Cubic Vanishing (`ρ ≅ ρ*`):**
If `e : V ≃ₗ[K] Module.Dual K V` intertwines `ρ` with `x ↦ -(ρ x)ᵀ`, then both
`repSymCubicTraceK K ρ x y z = 0` and `Tr_V((ρ x)³) = 0` vanish identically on `L`. -/
theorem repSymCubicTraceK_eq_zero_of_dual_equiv
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : L →ₗ⁅K⁆ Module.End K V) (e : V ≃ₗ[K] Module.Dual K V)
    (he : ∀ x : L, Module.Dual.transpose (R := K) (ρ x) = e.conj (-(ρ x))) :
    (∀ x y z : L, repSymCubicTraceK K ρ x y z = 0) ∧
      (∀ x : L, LinearMap.trace K V ((ρ x) ^ 3) = 0) := by
  have hAll : ∀ x y z : L, repSymCubicTraceK K ρ x y z = 0 := fun x y z => by
    have htr : Module.Dual.transpose (R := K) (ρ x * ρ y * ρ z) = e.conj (-(ρ z * ρ y * ρ x)) := by
      rw [show Module.Dual.transpose (R := K) (ρ x * ρ y * ρ z) =
          Module.Dual.transpose (R := K) (ρ z) * Module.Dual.transpose (R := K) (ρ y) * Module.Dual.transpose (R := K) (ρ x) by ext _ _; rfl,
        he z, he y, he x]; ext φ v
      simp only [Module.End.mul_apply, LinearEquiv.conj_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearMap.neg_apply, map_neg, LinearEquiv.symm_apply_apply]; simp
    have h1 : LinearMap.trace K V (ρ x * ρ y * ρ z) = -LinearMap.trace K V (ρ y * ρ x * ρ z) := by
      rw [← LinearMap.trace_transpose' (ρ x * ρ y * ρ z), htr, LinearMap.trace_conj' _ e, map_neg,
        mul_assoc (ρ z), LinearMap.trace_mul_comm K (ρ z) (ρ y * ρ x)]
    unfold repSymCubicTraceK; rw [map_add, h1, neg_add_cancel]
  exact ⟨hAll, fun x => (mul_eq_zero.mp (by rw [← repSymCubicTraceK_diag]; exact hAll x x x)).resolve_left (by norm_num)⟩

/-- **Invariant Nondegenerate Bilinear Form Cubic Vanishing (Orthogonal, Symplectic, or Arbitrary
Nondegenerate `B`):** `B(ρ(x)u, v) + B(u, ρ(x)v) = 0` implies full off-Cartan cubic vanishing. -/
theorem repSymCubicTraceK_eq_zero_of_invariant_bilin
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : L →ₗ⁅K⁆ Module.End K V) (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (hInv : ∀ (x : L) (u v : V), B (ρ x u) v + B u (ρ x v) = 0) :
    (∀ x y z : L, repSymCubicTraceK K ρ x y z = 0) ∧
      (∀ x : L, LinearMap.trace K V ((ρ x) ^ 3) = 0) := by
  refine repSymCubicTraceK_eq_zero_of_dual_equiv ρ (B.toDual hB) fun x => ?_
  ext φ v; set u : V := (B.toDual hB).symm φ; rw [← (B.toDual hB).apply_symm_apply φ]
  change (B.toDual hB u) (ρ x v) = B.toDual hB (-(ρ x ((B.toDual hB).symm (B.toDual hB u)))) v
  rw [(B.toDual hB).symm_apply_apply u, LinearMap.BilinForm.toDual_def,
    LinearMap.BilinForm.toDual_def, map_neg, LinearMap.neg_apply]
  exact eq_neg_of_add_eq_zero_right (hInv x u v)

/-- **Headline Theorem 3 (Self-Dual Representation Full Off-Cartan Cubic Vanishing on `[IsKilling]`):** -/
theorem isKilling_selfDual_rep_full_off_cartan_cubic_vanishes
    [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : L →ₗ⁅K⁆ Module.End K V) (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (hInv : ∀ (x : L) (u v : V), B (ρ x u) v + B u (ρ x v) = 0) :
    (∀ x y z : L, repSymCubicTraceK K ρ x y z = 0) ∧ (∀ x : L, LinearMap.trace K V ((ρ x) ^ 3) = 0) :=
  repSymCubicTraceK_eq_zero_of_invariant_bilin ρ B hB hInv

/-- **Cartan Negation-Symmetry Corollary via Chevalley Restriction:** If `Tr_V((ρ (-h))³) = Tr_V((ρ h)³)`
on a splitting Cartan `H` of `[LieAlgebra.IsKilling K L]`, then `repSymCubicTraceK K ρ` vanishes on `L³`. -/
theorem isKilling_neg_cartan_cubic_vanishes
    [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
    {V : Type*} [AddCommGroup V] [Module K V] (ρ : L →ₗ⁅K⁆ Module.End K V)
    (hNeg : ∀ h ∈ H, LinearMap.trace K V ((ρ (-h)) ^ 3) = LinearMap.trace K V ((ρ h) ^ 3)) :
    (∀ x y z : L, repSymCubicTraceK K ρ x y z = 0) ∧ (∀ x : L, LinearMap.trace K V ((ρ x) ^ 3) = 0) := by
  have hH : ∀ h ∈ H, LinearMap.trace K V ((ρ h) ^ 3) = 0 := fun h hh => by
    have hodd : LinearMap.trace K V ((ρ (-h)) ^ 3) = -LinearMap.trace K V ((ρ h) ^ 3) := by
      rw [map_neg, show (-(ρ h)) ^ 3 = -(ρ h ^ 3) by simp [pow_three], map_neg]
    exact (mul_eq_zero.mp (show (2 : K) * LinearMap.trace K V ((ρ h) ^ 3) = 0 by linear_combination hodd - hNeg h hh)).resolve_left (by norm_num)
  have hAll := (isKilling_repSymCubicTrace_eq_zero_iff_cartan H ρ).mp hH
  exact ⟨hAll, fun x => (mul_eq_zero.mp (by rw [← repSymCubicTraceK_diag]; exact hAll x x x)).resolve_left (by norm_num)⟩

/-- **Headline Theorem 4 (Unconditional Adjoint Cubic Vanishing for EVERY `[LieAlgebra.IsKilling K L]`):** -/
theorem isKilling_adjoint_rep_full_off_cartan_cubic_vanishes
    [FiniteDimensional K L] [LieAlgebra.IsKilling K L] :
    (∀ x y z : L, repSymCubicTraceK K (LieAlgebra.ad K L) x y z = 0) ∧
      (∀ x : L, LinearMap.trace K L ((LieAlgebra.ad K L x) ^ 3) = 0) :=
  isKilling_selfDual_rep_full_off_cartan_cubic_vanishes (LieAlgebra.ad K L)
    (killingForm K L) (LieAlgebra.IsKilling.killingForm_nondegenerate K L) fun x u v => by
      change LieModule.traceForm K L L ⁅x, u⁆ v + LieModule.traceForm K L L u ⁅x, v⁆ = 0
      rw [LieModule.traceForm_apply_lie_apply', neg_add_cancel]
end IsKillingBridge

/-! ### 4. Concrete Non-Vacuity Instantiations (`sl (Fin 2) K` over `ℂ` & `ℚ`, plus `sl (Fin 3) ℚ`) -/

section ConcreteSL2Instantiation
variable (K : Type*) [Field K]

/-- Defining `n`-dimensional matrix representation of Mathlib's `SpecialLinear.sl (Fin n) ℚ`. -/
def slStdRep (n : ℕ) : SpecialLinear.sl (Fin n) ℚ →ₗ⁅ℚ⁆ Module.End ℚ (Fin n → ℚ) where
  toFun A := Matrix.toLin' A.val
  map_add' A B := map_add Matrix.toLin' A.val B.val
  map_smul' c A := map_smul Matrix.toLin' c A.val
  map_lie' {A B} := by
    change Matrix.toLin' (A.val * B.val - B.val * A.val) =
      Matrix.toLin' A.val * Matrix.toLin' B.val - Matrix.toLin' B.val * Matrix.toLin' A.val
    rw [map_sub, Matrix.toLin'_mul, Matrix.toLin'_mul]; rfl

/-- Chevalley generators `(H, E, F)` of Mathlib's `SpecialLinear.sl (Fin 2) K`. -/
def sl2GenHK : SpecialLinear.sl (Fin 2) K := SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : K)
def sl2GenEK : SpecialLinear.sl (Fin 2) K := SpecialLinear.single (0 : Fin 2) 1 (by decide) (1 : K)
def sl2GenFK : SpecialLinear.sl (Fin 2) K := SpecialLinear.single (1 : Fin 2) 0 (by decide) (1 : K)

private lemma sl2GenHK_val : (sl2GenHK K).val = !![(1 : K), 0; 0, -1] := by ext i j; fin_cases i <;> fin_cases j <;> simp [sl2GenHK]
private lemma sl2GenEK_val : (sl2GenEK K).val = !![(0 : K), 1; 0, 0] := by ext i j; fin_cases i <;> fin_cases j <;> simp [sl2GenEK]
private lemma sl2GenFK_val : (sl2GenFK K).val = !![(0 : K), 0; 1, 0] := by ext i j; fin_cases i <;> fin_cases j <;> simp [sl2GenFK]
private lemma sl2K_bracket_HE : ⁅sl2GenHK K, sl2GenEK K⁆ = (2 : K) • sl2GenEK K := by
  apply Subtype.ext; rw [SpecialLinear.sl_bracket]; ext i j; fin_cases i <;> fin_cases j <;> (simp [sl2GenHK_val, sl2GenEK_val]; try ring)
private lemma sl2K_bracket_HF : ⁅sl2GenHK K, sl2GenFK K⁆ = (-2 : K) • sl2GenFK K := by
  apply Subtype.ext; rw [SpecialLinear.sl_bracket]; ext i j; fin_cases i <;> fin_cases j <;> (simp [sl2GenHK_val, sl2GenFK_val]; try ring)

private def sl2CoordEquiv : SpecialLinear.sl (Fin 2) K ≃ₗ[K] (Fin 3 → K) where
  toFun A := ![A.val 0 0, A.val 0 1, A.val 1 0]
  invFun v := ⟨!![v 0, v 1; v 2, -v 0], by change Matrix.trace !![v 0, v 1; v 2, -v 0] = 0; simp [Matrix.trace, Fin.sum_univ_two]⟩
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv A := by
    have htr : A.val 0 0 + A.val 1 1 = 0 := by simpa [Matrix.traceLinearMap, Matrix.trace, Fin.sum_univ_two] using LinearMap.mem_ker.mp A.2
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp; exact (eq_neg_of_add_eq_zero_right htr).symm
  right_inv _ := by ext i; fin_cases i <;> rfl

private def sl2AdMatK (A : SpecialLinear.sl (Fin 2) K) : Matrix (Fin 3) (Fin 3) K :=
  !![0, -A.val 1 0, A.val 0 1; -2 * A.val 0 1, 2 * A.val 0 0, 0; 2 * A.val 1 0, 0, -2 * A.val 0 0]

lemma sl2_killingForm_field (A B : SpecialLinear.sl (Fin 2) K) :
    killingForm K (SpecialLinear.sl (Fin 2) K) A B =
      8 * A.val 0 0 * B.val 0 0 + 4 * A.val 0 1 * B.val 1 0 + 4 * A.val 1 0 * B.val 0 1 := by
  have hmat : ∀ X : SpecialLinear.sl (Fin 2) K,
      (sl2CoordEquiv K).conj (LieAlgebra.ad K (SpecialLinear.sl (Fin 2) K) X) = Matrix.toLin' (sl2AdMatK K X) := fun X => by
    have hXtr : X.val 1 1 = -X.val 0 0 := eq_neg_of_add_eq_zero_right (by simpa [Matrix.traceLinearMap, Matrix.trace, Fin.sum_univ_two] using LinearMap.mem_ker.mp X.2)
    refine LinearMap.ext fun v => funext fun i => ?_
    change (sl2CoordEquiv K ⁅X, (sl2CoordEquiv K).symm v⁆) i = (sl2AdMatK K X *ᵥ v) i
    fin_cases i <;> (simp [sl2CoordEquiv, sl2AdMatK, Ring.lie_def, Matrix.mul_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, hXtr]; ring)
  rw [killingForm_apply_apply, ← LinearMap.trace_conj' _ (sl2CoordEquiv K),
    show (sl2CoordEquiv K).conj (LieAlgebra.ad K _ A ∘ₗ LieAlgebra.ad K _ B) =
        (sl2CoordEquiv K).conj (LieAlgebra.ad K _ A) ∘ₗ (sl2CoordEquiv K).conj (LieAlgebra.ad K _ B) by ext v i; simp [LinearEquiv.conj_apply],
    hmat A, hmat B, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq]
  simp [sl2AdMatK, Matrix.trace, Fin.sum_univ_three]; ring

/-- Mathlib's `SpecialLinear.sl (Fin 2) K` satisfies `LieAlgebra.IsKilling K` over ANY `[Field K] [CharZero K]`. -/
instance sl2_isKilling_field [CharZero K] : LieAlgebra.IsKilling K (SpecialLinear.sl (Fin 2) K) := by
  constructor; ext A
  simp only [LieIdeal.mem_killingCompl, LieSubmodule.mem_top, forall_true_left, LieSubmodule.mem_bot]
  refine ⟨fun hA => ?_, fun h0 B => by rw [h0, map_zero]⟩
  have ha00 : A.val 0 0 = 0 := (mul_eq_zero.mp (by have h := hA (sl2GenHK K); rw [sl2_killingForm_field, sl2GenHK_val] at h; simpa [mul_assoc] using h : (8 : K) * A.val 0 0 = 0)).resolve_left (by norm_num)
  have ha10 : A.val 1 0 = 0 := (mul_eq_zero.mp (by have h := hA (sl2GenEK K); rw [sl2_killingForm_field, sl2GenEK_val] at h; simpa [mul_assoc] using h : (4 : K) * A.val 1 0 = 0)).resolve_left (by norm_num)
  have ha01 : A.val 0 1 = 0 := (mul_eq_zero.mp (by have h := hA (sl2GenFK K); rw [sl2_killingForm_field, sl2GenFK_val] at h; simpa [mul_assoc] using h : (4 : K) * A.val 0 1 = 0)).resolve_left (by norm_num)
  have htr : A.val 0 0 + A.val 1 1 = 0 := by simpa [Matrix.traceLinearMap, Matrix.trace, Fin.sum_univ_two] using LinearMap.mem_ker.mp A.2
  have ha11 : A.val 1 1 = 0 := by rw [ha00, zero_add] at htr; exact htr
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [ha00, ha01, ha10, ha11]

/-- The diagonal Cartan subalgebra `𝔥 = span_K {H}` inside Mathlib's `SpecialLinear.sl (Fin 2) K`. -/
def sl2CartanLie : LieSubalgebra K (SpecialLinear.sl (Fin 2) K) where
  toSubmodule := Submodule.span K {sl2GenHK K}
  lie_mem' {x y} hx hy := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx; obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]; exact Submodule.zero_mem _
instance sl2CartanLie_isLieAbelian : IsLieAbelian (sl2CartanLie K) :=
  ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext <| by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx; obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    change ⁅a • sl2GenHK K, b • sl2GenHK K⁆ = 0; rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]⟩

/-- `sl2CartanLie K` is a Mathlib `LieSubalgebra.IsCartanSubalgebra` of `sl (Fin 2) K`. -/
instance sl2CartanLie_isCartanSubalgebra [CharZero K] : (sl2CartanLie K).IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    apply le_antisymm _ (LieSubalgebra.le_normalizer _); intro z hz
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((LieSubalgebra.mem_normalizer_iff _ _).mp hz (sl2GenHK K) (Submodule.subset_span rfl))
    have hz01 : z.val 0 1 = 0 := by
      have h01 := congrArg (fun M : SpecialLinear.sl (Fin 2) K => M.val 0 1) hc
      simp [Ring.lie_def, sl2GenHK_val, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h01
      exact (mul_eq_zero.mp (show (-2 : K) * z.val 0 1 = 0 by linear_combination h01.symm)).resolve_left (by norm_num)
    have hz10 : z.val 1 0 = 0 := by
      have h10 := congrArg (fun M : SpecialLinear.sl (Fin 2) K => M.val 1 0) hc
      simp [Ring.lie_def, sl2GenHK_val, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h10
      exact (mul_eq_zero.mp (show (2 : K) * z.val 1 0 = 0 by linear_combination h10.symm)).resolve_left (by norm_num)
    have htr : z.val 0 0 + z.val 1 1 = 0 := by simpa [Matrix.traceLinearMap, Matrix.trace, Fin.sum_univ_two] using LinearMap.mem_ker.mp z.2
    refine Submodule.mem_span_singleton.mpr ⟨z.val 0 0, Subtype.ext ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [sl2GenHK_val, hz01, hz10]; exact (eq_neg_of_add_eq_zero_right htr).symm

/-- `sl2CartanLie K` splits `SpecialLinear.sl (Fin 2) K` (`IsTriangularizable`) over every `K`. -/
instance sl2CartanLie_isTriangularizable :
    LieModule.IsTriangularizable K (sl2CartanLie K) (SpecialLinear.sl (Fin 2) K) where
  maxGenEigenspace_eq_top h := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h.2; rw [eq_top_iff]; intro A _
    have htr : A.val 0 0 + A.val 1 1 = 0 := by simpa [Matrix.traceLinearMap, Matrix.trace, Fin.sum_univ_two] using LinearMap.mem_ker.mp A.2
    have hdec : A = A.val 0 0 • sl2GenHK K + (A.val 0 1 • sl2GenEK K + A.val 1 0 • sl2GenFK K) := by
      apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [sl2GenHK_val, sl2GenEK_val, sl2GenFK_val]; exact eq_neg_of_add_eq_zero_right htr
    rw [hdec]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (0 : K) ((Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨1, by simp [pow_one, LieModule.toEnd_apply_apply, ← hc, smul_lie, lie_self]⟩)))
      (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (2 * c) ((Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨1, by simp [pow_one, LieModule.toEnd_apply_apply, ← hc, smul_lie, sl2K_bracket_HE, smul_smul, mul_comm]⟩)))
        (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (-2 * c) ((Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨1, by simp [pow_one, LieModule.toEnd_apply_apply, ← hc, smul_lie, sl2K_bracket_HF, smul_smul, mul_comm]⟩))))

/-- **Concrete Non-Vacuity Witness 1 (`sl₂(ℂ)`):** `isKilling_chevalley_cubic_restriction_injective_of_isAlgClosed`. -/
theorem sl2_complex_isKilling_chevalley_cubic_restriction (T : InvSym3FormK ℂ (SpecialLinear.sl (Fin 2) ℂ)) :
    (∀ h ∈ sl2CartanLie ℂ, T h h h = 0) ↔ (∀ x y z : SpecialLinear.sl (Fin 2) ℂ, T x y z = 0) :=
  isKilling_chevalley_cubic_restriction_injective_of_isAlgClosed (sl2CartanLie ℂ) T
/-- **Concrete Non-Vacuity Witness 2 (`sl₂(ℚ)`):** `isKilling_chevalley_cubic_restriction_injective`. -/
theorem sl2_rat_isKilling_chevalley_cubic_restriction (T : InvSym3FormK ℚ (SpecialLinear.sl (Fin 2) ℚ)) :
    (∀ h ∈ sl2CartanLie ℚ, T h h h = 0) ↔ (∀ x y z : SpecialLinear.sl (Fin 2) ℚ, T x y z = 0) :=
  isKilling_chevalley_cubic_restriction_injective (sl2CartanLie ℚ) T
/-- **Concrete Non-Vacuity Witness 3 (`sl₂(ℂ)` Adjoint):** Unconditional off-Cartan cubic vanishing. -/
theorem sl2_complex_isKilling_adjoint_cubic_vanishes :
    (∀ x y z : SpecialLinear.sl (Fin 2) ℂ, repSymCubicTraceK ℂ (LieAlgebra.ad ℂ _) x y z = 0) ∧
    (∀ x : SpecialLinear.sl (Fin 2) ℂ, LinearMap.trace ℂ _ ((LieAlgebra.ad ℂ _ x) ^ 3) = 0) :=
  isKilling_adjoint_rep_full_off_cartan_cubic_vanishes
/-- Explicit `ℚ`-linear coordinate equivalence `SpecialLinear.sl (Fin 3) ℚ ≃ₗ[ℚ] (Fin 8 → ℚ)`. -/
def sl3CoordEquiv : SpecialLinear.sl (Fin 3) ℚ ≃ₗ[ℚ] (Fin 8 → ℚ) where
  toFun A := ![A.val 0 0, A.val 1 1, A.val 0 1, A.val 0 2, A.val 1 0, A.val 1 2, A.val 2 0, A.val 2 1]
  invFun v := ⟨!![v 0, v 2, v 3; v 4, v 1, v 5; v 6, v 7, -(v 0 + v 1)], by
    change Matrix.trace !![v 0, v 2, v 3; v 4, v 1, v 5; v 6, v 7, -(v 0 + v 1)] = 0
    simp [Matrix.trace, Fin.sum_univ_three]⟩
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv A := by
    have htr : A.val 0 0 + A.val 1 1 + A.val 2 2 = 0 := by
      simpa [Matrix.traceLinearMap, Matrix.trace, Fin.sum_univ_three] using LinearMap.mem_ker.mp A.2
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp; linarith
  right_inv _ := by ext i; fin_cases i <;> rfl

/-- Exact evaluation of Mathlib's `killingForm` on `SpecialLinear.sl (Fin 3) ℚ`. -/
theorem sl3_killingForm_rat (A B : SpecialLinear.sl (Fin 3) ℚ) :
    killingForm ℚ (SpecialLinear.sl (Fin 3) ℚ) A B = 6 * Matrix.trace (A.val * B.val) := by
  let b := (Pi.basisFun ℚ (Fin 8)).map sl3CoordEquiv.symm
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℚ b, Matrix.trace]
  have htr : ∀ X : SpecialLinear.sl (Fin 3) ℚ, X.val 2 2 = -(X.val 0 0 + X.val 1 1) := fun X => by
    have h : X.val 0 0 + X.val 1 1 + X.val 2 2 = 0 := by simpa [Matrix.traceLinearMap, Matrix.trace, Fin.sum_univ_three] using LinearMap.mem_ker.mp X.2
    linarith
  have hdiag : ∀ k : Fin 8, Matrix.diag (LinearMap.toMatrix b b (LieAlgebra.ad ℚ _ A ∘ₗ LieAlgebra.ad ℚ _ B)) k =
      sl3CoordEquiv ⁅A, ⁅B, sl3CoordEquiv.symm (Pi.single k 1)⁆⁆ k := fun k => by simp [b, Matrix.diag_apply, LinearMap.toMatrix_apply]
  simp_rw [hdiag]
  simp [Fin.sum_univ_eight, Fin.sum_univ_three, Matrix.trace, Matrix.mul_apply, Matrix.vecMul,
    dotProduct, sl3CoordEquiv, Ring.lie_def, Pi.single_apply, htr A, htr B]; ring

/-- Mathlib's `SpecialLinear.sl (Fin 3) ℚ` satisfies `LieAlgebra.IsKilling ℚ`. -/
instance sl3_isKilling_rat : LieAlgebra.IsKilling ℚ (SpecialLinear.sl (Fin 3) ℚ) := by
  constructor; ext A
  simp only [LieIdeal.mem_killingCompl, LieSubmodule.mem_top, forall_true_left, LieSubmodule.mem_bot]
  refine ⟨fun hA => ?_, fun h0 B => by rw [h0, map_zero]⟩
  let At : SpecialLinear.sl (Fin 3) ℚ := ⟨A.valᵀ, LinearMap.mem_ker.mpr <| by simpa [Matrix.traceLinearMap, Matrix.trace_transpose] using LinearMap.mem_ker.mp A.2⟩
  have h0 := hA At; rw [sl3_killingForm_rat] at h0
  have hsum : ∑ i : Fin 3, ∑ j : Fin 3, A.val j i * A.val j i = 0 := by
    simpa [At, Matrix.trace, Matrix.mul_apply, Matrix.transpose_apply] using (mul_eq_zero.mp h0).resolve_left (by norm_num : (6 : ℚ) ≠ 0)
  apply Subtype.ext; ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_self_nonneg (A.val b a)).mp hsum j (Finset.mem_univ j)
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => mul_self_nonneg (A.val b j)).mp hi i (Finset.mem_univ i))

/-- **Concrete Non-Vacuity Witness 4 (`sl₃(ℚ)` Adjoint vs. Fundamental `3` Contrast):** -/
theorem sl3_rat_isKilling_adjoint_cubic_vanishes :
    (∀ x y z : SpecialLinear.sl (Fin 3) ℚ, repSymCubicTraceK ℚ (LieAlgebra.ad ℚ _) x y z = 0) ∧
    (∀ x : SpecialLinear.sl (Fin 3) ℚ, LinearMap.trace ℚ _ ((LieAlgebra.ad ℚ _ x) ^ 3) = 0) :=
  isKilling_adjoint_rep_full_off_cartan_cubic_vanishes
end ConcreteSL2Instantiation

end EverythingIsALie.Lie.Anomalies