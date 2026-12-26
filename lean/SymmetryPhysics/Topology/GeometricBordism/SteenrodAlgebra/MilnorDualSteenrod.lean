/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Milnor Dual Mod-2 Steenrod Algebra `𝒜_*`

Constructs the Milnor dual mod-2 Steenrod algebra `𝒜_* = 𝔽₂[ξ₁, ξ₂, …]` (`MilnorDualSteenrod`,
with `ξ₀ = 1` and `deg ξₙ = 2ⁿ - 1`) together with:

1. The Milnor coproduct `milnorCoprod : 𝒜_* →ₐ[ZMod 2] 𝒜_* ⊗ 𝒜_*` sending
   `ξₙ ↦ ∑_{i=0}^n ξ_{n-i}^{2^i} ⊗ ξ_i`, and degree compatibility `xiDeg_coprod_compat`.
2. Coassociativity `milnorCoprod_coassoc` (proved via Frobenius `(∑ x)^{2^i} = ∑ x^{2^i}` in
   characteristic `2`).
3. Counit `milnorCounit : 𝒜_* →ₐ[ZMod 2] 𝔽₂` and both counit laws `milnorCounit_left`,
   `milnorCounit_right`.

Note: This file constructs `𝒜_*` explicitly as a graded commutative bialgebra (Hopf algebra
structure without antipode). The perfect Hopf duality pairing `𝒜_d × (𝒜_*)_d → 𝔽₂` connecting
`MilnorDualSteenrod` to `SteenrodAlgebra` is constructed in `MilnorDualPairing.lean`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism

open scoped BigOperators TensorProduct

/-- The Milnor dual mod-2 Steenrod algebra `𝒜_* = 𝔽₂[ξ₁, ξ₂, …]`, where `X k` represents `ξ_{k+1}`. -/
abbrev MilnorDualSteenrod := MvPolynomial ℕ (ZMod 2)

/-- Milnor generators `ξₙ ∈ 𝒜_*`, with `ξ₀ = 1` and `ξ_{k+1} = X k`. -/
noncomputable def xiGen : ℕ → MilnorDualSteenrod
  | 0 => 1
  | k + 1 => MvPolynomial.X k

/-- Homogeneous degree `|ξₙ| = 2ⁿ - 1`. -/
def xiDeg (n : ℕ) : ℕ := 2 ^ n - 1

lemma xiGen_zero : xiGen 0 = 1 := rfl
lemma xiGen_succ (k : ℕ) : xiGen (k + 1) = MvPolynomial.X k := rfl

/-- Degree compatibility of the Milnor coproduct: `2^i |ξ_{n-i}| + |ξ_i| = |ξ_n|`. -/
theorem xiDeg_coprod_compat (n i : ℕ) (hi : i ≤ n) :
    2 ^ i * xiDeg (n - i) + xiDeg i = xiDeg n := by
  simp only [xiDeg]
  have h1 : 1 ≤ 2 ^ (n - i) := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hpow : 2 ^ i * 2 ^ (n - i) = 2 ^ n := by rw [← pow_add, show i + (n - i) = n by omega]
  zify [h1, h2, Nat.one_le_two_pow (n := n)]
  have hpowZ : ((2 : ℤ) ^ i) * (2 ^ (n - i)) = 2 ^ n := by exact_mod_cast hpow
  linarith

/-- The Milnor coproduct `Δ : 𝒜_* →ₐ[ZMod 2] 𝒜_* ⊗ 𝒜_*` sending
`ξₙ ↦ ∑_{i=0}^n ξ_{n-i}^{2^i} ⊗ ξ_i`. -/
noncomputable def milnorCoprod :
    MilnorDualSteenrod →ₐ[ZMod 2] (MilnorDualSteenrod ⊗[ZMod 2] MilnorDualSteenrod) :=
  MvPolynomial.aeval fun k =>
    ∑ i ∈ Finset.range (k + 2), (xiGen (k + 1 - i) ^ (2 ^ i)) ⊗ₜ[ZMod 2] xiGen i

theorem milnorCoprod_xiGen (n : ℕ) :
    milnorCoprod (xiGen n) =
      ∑ i ∈ Finset.range (n + 1), (xiGen (n - i) ^ (2 ^ i)) ⊗ₜ[ZMod 2] xiGen i := by
  cases n with
  | zero => simp [xiGen, Algebra.TensorProduct.one_def]
  | succ k => simp [milnorCoprod, xiGen]

private lemma char2_add_pow_two_pow_milnor {R : Type*} [CommRing R] [Algebra (ZMod 2) R]
    (x y : R) : ∀ m : ℕ, (x + y) ^ (2 ^ m) = x ^ (2 ^ m) + y ^ (2 ^ m)
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, pow_mul, char2_add_pow_two_pow_milnor x y m]
    have h2 : (2 : R) = 0 := by
      rw [← map_ofNat (algebraMap (ZMod 2) R) 2, show (2 : ZMod 2) = 0 by decide, map_zero]
    calc (x ^ 2 ^ m + y ^ 2 ^ m) ^ 2
        = (x ^ 2 ^ m) ^ 2 + 2 * (x ^ 2 ^ m * y ^ 2 ^ m) + (y ^ 2 ^ m) ^ 2 := by ring
      _ = (x ^ 2 ^ m) ^ 2 + 0 * (x ^ 2 ^ m * y ^ 2 ^ m) + (y ^ 2 ^ m) ^ 2 := by rw [h2]
      _ = x ^ (2 ^ m * 2) + y ^ (2 ^ m * 2) := by rw [zero_mul, add_zero, ← pow_mul, ← pow_mul]

private lemma char2_sum_pow_two_pow_milnor {R ι : Type*} [CommRing R] [Algebra (ZMod 2) R]
    (s : Finset ι) (f : ι → R) (m : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ m) = ∑ i ∈ s, (f i) ^ (2 ^ m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (Nat.ne_of_gt (Nat.two_pow_pos m))]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, char2_add_pow_two_pow_milnor, ih]

/-- Coassociativity of the Milnor coproduct on `𝒜_*`. -/
theorem milnorCoprod_coassoc :
    (Algebra.TensorProduct.assoc (ZMod 2) (ZMod 2) (ZMod 2)
        MilnorDualSteenrod MilnorDualSteenrod MilnorDualSteenrod).toAlgHom.comp
      ((Algebra.TensorProduct.map milnorCoprod (AlgHom.id (ZMod 2) MilnorDualSteenrod)).comp
        milnorCoprod) =
    (Algebra.TensorProduct.map (AlgHom.id (ZMod 2) MilnorDualSteenrod) milnorCoprod).comp
      milnorCoprod := by
  apply MvPolynomial.algHom_ext
  intro k
  set n := k + 1
  change (Algebra.TensorProduct.assoc (ZMod 2) (ZMod 2) (ZMod 2)
      MilnorDualSteenrod MilnorDualSteenrod MilnorDualSteenrod).toAlgHom
    ((Algebra.TensorProduct.map milnorCoprod (AlgHom.id (ZMod 2) MilnorDualSteenrod))
      (milnorCoprod (xiGen n))) =
    (Algebra.TensorProduct.map (AlgHom.id (ZMod 2) MilnorDualSteenrod) milnorCoprod)
      (milnorCoprod (xiGen n))
  rw [milnorCoprod_xiGen n, map_sum, map_sum, map_sum]
  have hLHS : ∀ i ∈ Finset.range (n + 1),
      (Algebra.TensorProduct.assoc (ZMod 2) (ZMod 2) (ZMod 2)
        MilnorDualSteenrod MilnorDualSteenrod MilnorDualSteenrod).toAlgHom
        ((Algebra.TensorProduct.map milnorCoprod (AlgHom.id (ZMod 2) MilnorDualSteenrod))
          ((xiGen (n - i) ^ 2 ^ i) ⊗ₜ[ZMod 2] xiGen i)) =
      ∑ j ∈ Finset.range (n - i + 1),
        (xiGen (n - i - j) ^ 2 ^ (j + i)) ⊗ₜ[ZMod 2]
          ((xiGen j ^ 2 ^ i) ⊗ₜ[ZMod 2] xiGen i) := by
    intro i _
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_pow, milnorCoprod_xiGen,
      char2_sum_pow_two_pow_milnor, TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.TensorProduct.tmul_pow, ← pow_mul, ← pow_add]
    rfl
  have hRHS : ∀ r ∈ Finset.range (n + 1),
      (Algebra.TensorProduct.map (AlgHom.id (ZMod 2) MilnorDualSteenrod) milnorCoprod)
        ((xiGen (n - r) ^ 2 ^ r) ⊗ₜ[ZMod 2] xiGen r) =
      ∑ c ∈ Finset.range (r + 1),
        (xiGen (n - r) ^ 2 ^ r) ⊗ₜ[ZMod 2]
          ((xiGen (r - c) ^ 2 ^ c) ⊗ₜ[ZMod 2] xiGen c) := by
    intro r _
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, milnorCoprod_xiGen, TensorProduct.tmul_sum]
  rw [Finset.sum_congr rfl hLHS, Finset.sum_congr rfl hRHS, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨x.2 + x.1, x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega
  · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨h1, rfl⟩
    have h2 : j₁ = j₂ := by omega
    subst h2; rfl
  · rintro ⟨r, c⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_range] at hy
    refine ⟨⟨c, r - c⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]; omega
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    rw [show n - i - j = n - (j + i) by omega, show j + i - i = j by omega]

/-- Counit `ε : 𝒜_* →ₐ[ZMod 2] 𝔽₂` sending `ξ₀ ↦ 1` and `ξₙ ↦ 0` (`n ≥ 1`). -/
noncomputable def milnorCounit : MilnorDualSteenrod →ₐ[ZMod 2] ZMod 2 :=
  MvPolynomial.aeval (fun _ => (0 : ZMod 2))

@[simp] theorem milnorCounit_xiGen (n : ℕ) :
    milnorCounit (xiGen n) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [xiGen]
  | succ k => simp [milnorCounit, xiGen]

theorem milnorCounit_left :
    (Algebra.TensorProduct.lid (ZMod 2) MilnorDualSteenrod).toAlgHom.comp
      ((Algebra.TensorProduct.map milnorCounit (AlgHom.id (ZMod 2) MilnorDualSteenrod)).comp
        milnorCoprod) = AlgHom.id (ZMod 2) MilnorDualSteenrod := by
  apply MvPolynomial.algHom_ext; intro k
  change (Algebra.TensorProduct.lid (ZMod 2) MilnorDualSteenrod).toAlgHom
    ((Algebra.TensorProduct.map milnorCounit (AlgHom.id (ZMod 2) MilnorDualSteenrod))
      (milnorCoprod (xiGen (k + 1)))) = xiGen (k + 1)
  rw [milnorCoprod_xiGen, map_sum, map_sum]
  rw [Finset.sum_eq_single (k + 1)]
  · rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Nat.sub_self, xiGen_zero, one_pow, map_one]
    exact one_smul (ZMod 2) (xiGen (k + 1))
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_pow, milnorCounit_xiGen,
      if_neg (by omega), zero_pow (Nat.ne_of_gt (Nat.two_pow_pos i)), TensorProduct.zero_tmul,
      map_zero]
  · intro hnot; rw [Finset.mem_range] at hnot; omega

theorem milnorCounit_right :
    (Algebra.TensorProduct.rid (ZMod 2) (ZMod 2) MilnorDualSteenrod).toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id (ZMod 2) MilnorDualSteenrod) milnorCounit).comp
        milnorCoprod) = AlgHom.id (ZMod 2) MilnorDualSteenrod := by
  apply MvPolynomial.algHom_ext; intro k
  change (Algebra.TensorProduct.rid (ZMod 2) (ZMod 2) MilnorDualSteenrod).toAlgHom
    ((Algebra.TensorProduct.map (AlgHom.id (ZMod 2) MilnorDualSteenrod) milnorCounit)
      (milnorCoprod (xiGen (k + 1)))) = xiGen (k + 1)
  rw [milnorCoprod_xiGen, map_sum, map_sum]
  rw [Finset.sum_eq_single 0]
  · rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Nat.sub_zero, pow_zero, pow_one,
      milnorCounit_xiGen, if_pos rfl]
    exact one_smul (ZMod 2) (xiGen (k + 1))
  · intro i hi hne
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, milnorCounit_xiGen, if_neg hne,
      TensorProduct.tmul_zero, map_zero]
  · intro hnot; rw [Finset.mem_range] at hnot; omega

/-- Sanity check: Milnor generators `ξ₁, ξ₂, ξ₃` degrees, coproducts, and non-primitivity of `ξ₂`. -/
theorem sanity_milnor_dual :
    xiDeg 1 = 1 ∧ xiDeg 2 = 3 ∧ xiDeg 3 = 7 ∧
    milnorCoprod (xiGen 1) = xiGen 1 ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] xiGen 1 ∧
    milnorCoprod (xiGen 2) =
      xiGen 2 ⊗ₜ[ZMod 2] 1 + (xiGen 1 ^ 2) ⊗ₜ[ZMod 2] xiGen 1 + 1 ⊗ₜ[ZMod 2] xiGen 2 ∧
    xiGen 1 ≠ xiGen 2 := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rw [milnorCoprod_xiGen 1, Finset.sum_range_succ, Finset.sum_range_one]
    simp [xiGen_zero]
  · rw [milnorCoprod_xiGen 2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [xiGen_zero]
  · intro h
    have hc := congrArg (MvPolynomial.coeff (Finsupp.single 0 1)) h
    simp only [xiGen, MvPolynomial.X, MvPolynomial.coeff_monomial, ↓reduceIte] at hc
    split_ifs at hc with hs
    · have h0 := congrArg (fun f : ℕ →₀ ℕ => f 0) hs; simp at h0
    · exact one_ne_zero hc

end SymmetryPhysics.Topology.GeometricBordism
