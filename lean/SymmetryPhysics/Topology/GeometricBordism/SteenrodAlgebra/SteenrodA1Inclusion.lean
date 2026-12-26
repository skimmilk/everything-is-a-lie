/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodAlgebraFull
import SymmetryPhysics.Topology.AdamsBordism.SteenrodA1AlgebraBase

/-!
# Canonical Hopf Subalgebra `𝒜(1) ↪ 𝒜` and Freeness of `𝒜` as a Right `𝒜(1)`-Module

Establishes the embedding of the 8-dimensional Steenrod subalgebra `𝒜(1)` into the full
mod-2 Steenrod algebra `𝒜` and proves that `𝒜` is free as a graded right `𝒜(1)`-module:

1. **Algebra & Hopf Inclusion (`a1ToSteenrod`):** `SteenrodA1 →ₐ[ZMod 2] SteenrodAlgebra`,
   proved injective via the Serre–Cartan admissible basis in degrees `0..6`
   (`a1ToSteenrod_injective`) and compatible with the Cartan coproduct (`a1ToSteenrod_coprod`).
2. **Frobenius Socle & Freeness (`steenrodFreeOverA1Equiv`):** chooses a homogeneous
   `𝔽₂`-complement `a1Compl d` to `(𝒜 · I(𝒜(1)))_d` in each degree `d`, proves injectivity
   of right multiplication by the top class `e₇ = Sq⁵ Sq¹` via the coproduct, and deduces
   `⨁_{deg i ≤ t} a1Compl (t - deg i) ≃ₗ[ZMod 2] 𝒜_t` in every degree `t`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism

open scoped BigOperators TensorProduct
open SymmetryPhysics.Topology.SteenrodA1Algebra

/-! ### Part 1: Canonical Inclusion `a1ToSteenrod : 𝒜(1) ↪ 𝒜` -/

/-- Images in `SteenrodAlgebra` of the 8 basis elements of `𝒜(1)`. -/
def a1BasisImg : Fin 8 → SteenrodAlgebra
  | 0 => 1 | 1 => sqGen 1 | 2 => sqGen 2 | 3 => sqGen 1 * sqGen 2
  | 4 => sqGen 2 * sqGen 1 | 5 => sqGen 1 * sqGen 2 * sqGen 1
  | 6 => sqGen 2 * sqGen 1 * sqGen 2 | 7 => sqGen 1 * sqGen 2 * sqGen 1 * sqGen 2

lemma a1BasisImg_mem_deg : ∀ i : Fin 8, a1BasisImg i ∈ steenrodDeg (basisDeg i)
  | 0 => one_mem_steenrodDeg
  | 1 => sqGen_mem_steenrodDeg 1
  | 2 => sqGen_mem_steenrodDeg 2
  | 3 => by simpa [a1BasisImg, basisDeg] using mul_mem_steenrodDeg (sqGen_mem_steenrodDeg 1) (sqGen_mem_steenrodDeg 2)
  | 4 => by simpa [a1BasisImg, basisDeg] using mul_mem_steenrodDeg (sqGen_mem_steenrodDeg 2) (sqGen_mem_steenrodDeg 1)
  | 5 => by
    simpa [a1BasisImg, basisDeg] using mul_mem_steenrodDeg
      (mul_mem_steenrodDeg (sqGen_mem_steenrodDeg 1) (sqGen_mem_steenrodDeg 2)) (sqGen_mem_steenrodDeg 1)
  | 6 => by
    simpa [a1BasisImg, basisDeg] using mul_mem_steenrodDeg
      (mul_mem_steenrodDeg (sqGen_mem_steenrodDeg 2) (sqGen_mem_steenrodDeg 1)) (sqGen_mem_steenrodDeg 2)
  | 7 => by
    simpa [a1BasisImg, basisDeg] using mul_mem_steenrodDeg
      (mul_mem_steenrodDeg (mul_mem_steenrodDeg (sqGen_mem_steenrodDeg 1) (sqGen_mem_steenrodDeg 2))
        (sqGen_mem_steenrodDeg 1)) (sqGen_mem_steenrodDeg 2)

private lemma sqGen_top_rel :
    sqGen 2 * sqGen 1 * sqGen 2 * sqGen 1 = sqGen 1 * sqGen 2 * sqGen 1 * sqGen 2 := by
  calc sqGen 2 * sqGen 1 * sqGen 2 * sqGen 1
      = sqGen 2 * (sqGen 1 * sqGen 2 * sqGen 1) := by simp only [mul_assoc]
    _ = sqGen 2 * (sqGen 2 * sqGen 2) := by rw [sqGen_two_mul_two_eq_sq1_sq2_sq1]
    _ = (sqGen 2 * sqGen 2) * sqGen 2 := (mul_assoc _ _ _).symm
    _ = sqGen 1 * sqGen 2 * sqGen 1 * sqGen 2 := by rw [sqGen_two_mul_two_eq_sq1_sq2_sq1]

private lemma sq1_mul_a1BasisImg : ∀ j : Fin 8,
    sqGen 1 * a1BasisImg j = match basisMul 1 j with | some k => a1BasisImg k | none => 0
  | 0 => by simp [a1BasisImg, basisMul]
  | 1 => by simp [a1BasisImg, basisMul, sqGen_one_mul_one]
  | 2 => rfl
  | 3 => by simp [a1BasisImg, basisMul, ← mul_assoc, sqGen_one_mul_one]
  | 4 => by simp [a1BasisImg, basisMul, mul_assoc]
  | 5 => by simp [a1BasisImg, basisMul, ← mul_assoc, sqGen_one_mul_one]
  | 6 => by simp [a1BasisImg, basisMul, mul_assoc]
  | 7 => by simp [a1BasisImg, basisMul, ← mul_assoc, sqGen_one_mul_one]

private lemma sq2_mul_a1BasisImg : ∀ j : Fin 8,
    sqGen 2 * a1BasisImg j = match basisMul 2 j with | some k => a1BasisImg k | none => 0
  | 0 => by simp [a1BasisImg, basisMul]
  | 1 => rfl
  | 2 => by simp [a1BasisImg, basisMul, sqGen_two_mul_two_eq_sq1_sq2_sq1]
  | 3 => by simp [a1BasisImg, basisMul, mul_assoc]
  | 4 => by
    simp only [a1BasisImg, basisMul, ← mul_assoc, sqGen_two_mul_two_eq_sq1_sq2_sq1]
    rw [mul_assoc (sqGen 1 * sqGen 2), sqGen_one_mul_one, mul_zero]
  | 5 => by simp only [a1BasisImg, basisMul, ← mul_assoc, sqGen_top_rel]
  | 6 => by
    simp only [a1BasisImg, basisMul]
    calc sqGen 2 * (sqGen 2 * sqGen 1 * sqGen 2)
        = (sqGen 2 * sqGen 2) * (sqGen 1 * sqGen 2) := by simp only [mul_assoc]
      _ = (sqGen 1 * sqGen 2) * (sqGen 1 * sqGen 1) * sqGen 2 := by
          rw [sqGen_two_mul_two_eq_sq1_sq2_sq1]; simp only [mul_assoc]
      _ = 0 := by rw [sqGen_one_mul_one, mul_zero, zero_mul]
  | 7 => by
    simp only [a1BasisImg, basisMul]
    calc sqGen 2 * (sqGen 1 * sqGen 2 * sqGen 1 * sqGen 2)
        = (sqGen 2 * sqGen 1 * sqGen 2 * sqGen 1) * sqGen 2 := by simp only [mul_assoc]
      _ = (sqGen 1 * sqGen 2 * sqGen 1) * (sqGen 2 * sqGen 2) := by
          rw [sqGen_top_rel]; simp only [mul_assoc]
      _ = (sqGen 1 * sqGen 2) * (sqGen 1 * sqGen 1) * sqGen 2 * sqGen 1 := by
          rw [sqGen_two_mul_two_eq_sq1_sq2_sq1]; simp only [mul_assoc]
      _ = 0 := by rw [sqGen_one_mul_one, mul_zero, zero_mul, zero_mul]

private lemma sq3_mul_a1BasisImg (j : Fin 8) :
    a1BasisImg 3 * a1BasisImg j = match basisMul 3 j with | some k => a1BasisImg k | none => 0 := by
  have ha := basisMul_assoc 1 2 j
  change (sqGen 1 * sqGen 2) * a1BasisImg j = _; rw [mul_assoc, sq2_mul_a1BasisImg j]
  cases h2 : basisMul 2 j with
  | none => simp only [show basisMul 1 2 = some 3 from rfl, Option.bind_some, h2, Option.bind_none] at ha; rw [ha, mul_zero]
  | some m => simp only [show basisMul 1 2 = some 3 from rfl, Option.bind_some, h2] at ha; rw [ha, sq1_mul_a1BasisImg m]

private lemma sq4_mul_a1BasisImg (j : Fin 8) :
    a1BasisImg 4 * a1BasisImg j = match basisMul 4 j with | some k => a1BasisImg k | none => 0 := by
  have ha := basisMul_assoc 2 1 j
  change (sqGen 2 * sqGen 1) * a1BasisImg j = _; rw [mul_assoc, sq1_mul_a1BasisImg j]
  cases h1 : basisMul 1 j with
  | none => simp only [show basisMul 2 1 = some 4 from rfl, Option.bind_some, h1, Option.bind_none] at ha; rw [ha, mul_zero]
  | some m => simp only [show basisMul 2 1 = some 4 from rfl, Option.bind_some, h1] at ha; rw [ha, sq2_mul_a1BasisImg m]

private lemma sq6_mul_a1BasisImg (j : Fin 8) :
    a1BasisImg 6 * a1BasisImg j = match basisMul 6 j with | some k => a1BasisImg k | none => 0 := by
  have ha := basisMul_assoc 2 3 j
  change (sqGen 2 * sqGen 1 * sqGen 2) * a1BasisImg j = _
  rw [mul_assoc (sqGen 2) (sqGen 1) (sqGen 2), mul_assoc]
  change sqGen 2 * (a1BasisImg 3 * a1BasisImg j) = _; rw [sq3_mul_a1BasisImg j]
  cases h3 : basisMul 3 j with
  | none => simp only [show basisMul 2 3 = some 6 from rfl, Option.bind_some, h3, Option.bind_none] at ha; rw [ha, mul_zero]
  | some m => simp only [show basisMul 2 3 = some 6 from rfl, Option.bind_some, h3] at ha; rw [ha, sq2_mul_a1BasisImg m]

lemma a1BasisImg_mul : ∀ i j : Fin 8,
    a1BasisImg i * a1BasisImg j = match basisMul i j with | some k => a1BasisImg k | none => 0
  | 0, j => by simp [a1BasisImg, basisMul]
  | 1, j => sq1_mul_a1BasisImg j | 2, j => sq2_mul_a1BasisImg j
  | 3, j => sq3_mul_a1BasisImg j | 4, j => sq4_mul_a1BasisImg j
  | 5, j => by
    have ha := basisMul_assoc 1 4 j
    change (sqGen 1 * sqGen 2 * sqGen 1) * a1BasisImg j = _
    rw [mul_assoc (sqGen 1) (sqGen 2) (sqGen 1), mul_assoc]
    change sqGen 1 * (a1BasisImg 4 * a1BasisImg j) = _; rw [sq4_mul_a1BasisImg j]
    cases h4 : basisMul 4 j with
    | none => simp only [show basisMul 1 4 = some 5 from rfl, Option.bind_some, h4, Option.bind_none] at ha; rw [ha, mul_zero]
    | some m => simp only [show basisMul 1 4 = some 5 from rfl, Option.bind_some, h4] at ha; rw [ha, sq1_mul_a1BasisImg m]
  | 6, j => sq6_mul_a1BasisImg j
  | 7, j => by
    have ha := basisMul_assoc 1 6 j
    rw [show a1BasisImg 7 = sqGen 1 * a1BasisImg 6 by simp [a1BasisImg, mul_assoc], mul_assoc,
      sq6_mul_a1BasisImg j]
    cases h6 : basisMul 6 j with
    | none => simp only [show basisMul 1 6 = some 7 from rfl, Option.bind_some, h6, Option.bind_none] at ha; rw [ha, mul_zero]
    | some m => simp only [show basisMul 1 6 = some 7 from rfl, Option.bind_some, h6] at ha; rw [ha, sq1_mul_a1BasisImg m]

/-- Canonical algebra inclusion `𝒜(1) →ₐ[ZMod 2] 𝒜`. -/
def a1ToSteenrod : SteenrodA1 →ₐ[ZMod 2] SteenrodAlgebra where
  toFun x := ∑ i : Fin 8, x.coeff i • a1BasisImg i
  map_one' := by
    rw [Finset.sum_eq_single (0 : Fin 8)]
    · simp [a1BasisImg]
    · exact fun i _ hi => by simp [hi]
    · exact fun h => absurd (Finset.mem_univ 0) h
  map_mul' x y := by
    have hLHS : ∑ k : Fin 8, (x * y).coeff k • a1BasisImg k =
        ∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8,
          (if basisMul i j = some k then x.coeff i * y.coeff j else 0) • a1BasisImg k := by
      simp_rw [SteenrodA1.mul_coeff, Finset.sum_smul]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [hLHS, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, a1BasisImg_mul]
    cases h : basisMul i j with
    | none => simp
    | some k =>
      rw [Finset.sum_eq_single k]
      · simp
      · exact fun k' _ hne => by simp [Ne.symm hne]
      · exact fun hnot => absurd (Finset.mem_univ k) hnot
  map_zero' := by simp
  map_add' x y := by simp only [SteenrodA1.add_coeff, add_smul, Finset.sum_add_distrib]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Finset.sum_eq_single (0 : Fin 8)]
    · simp [a1BasisImg]
    · exact fun i _ hi => by simp [hi]
    · exact fun h => absurd (Finset.mem_univ 0) h

@[simp] lemma a1ToSteenrod_basisElem (i : Fin 8) :
    a1ToSteenrod (SteenrodA1.basisElem i) = a1BasisImg i := by
  change ∑ k : Fin 8, (if k = i then (1 : ZMod 2) else 0) • a1BasisImg k = a1BasisImg i
  rw [Finset.sum_eq_single i]
  · simp
  · exact fun k _ hk => by simp [hk]
  · exact fun h => absurd (Finset.mem_univ i) h

lemma a1BasisImg_admissible_eq :
    a1BasisImg 0 = sqMonomial [] ∧ a1BasisImg 1 = sqMonomial [1] ∧
    a1BasisImg 2 = sqMonomial [2] ∧ a1BasisImg 3 = sqMonomial [3] ∧
    a1BasisImg 4 = sqMonomial [2, 1] ∧ a1BasisImg 5 = sqMonomial [3, 1] ∧
    a1BasisImg 6 = sqMonomial [5] + sqMonomial [4, 1] ∧ a1BasisImg 7 = sqMonomial [5, 1] := by
  have h3 : a1BasisImg 3 = sqMonomial [3] := by simp [a1BasisImg, sqGen_one_mul_two]
  have h5 : a1BasisImg 5 = sqMonomial [3, 1] := by simp [a1BasisImg, sqGen_one_mul_two]
  have h6 : a1BasisImg 6 = sqMonomial [5] + sqMonomial [4, 1] := by
    simp only [a1BasisImg, mul_assoc, sqGen_one_mul_two, sqGen_two_mul_three,
      sqMonomial_cons, sqMonomial_nil, mul_one]
  have h7 : a1BasisImg 7 = sqMonomial [5, 1] := by
    change sqGen 1 * sqGen 2 * sqGen 1 * sqGen 2 = sqGen 5 * (sqGen 1 * 1)
    rw [mul_one, show sqGen 1 * sqGen 2 * sqGen 1 * sqGen 2 = sqGen 1 * a1BasisImg 6 by
      simp [a1BasisImg, mul_assoc], h6]
    simp only [sqMonomial_cons, sqMonomial_nil, mul_one, mul_add, ← mul_assoc,
      sqGen_one_mul_five, sqGen_one_mul_four, zero_add]
  exact ⟨rfl, (sqMonomial_singleton 1).symm, (sqMonomial_singleton 2).symm, h3,
    by simp [a1BasisImg], h5, h6, h7⟩

/-- **Injectivity of `𝒜(1) ↪ 𝒜`:** proved by reading off all 8 coordinates in the
Serre–Cartan admissible basis of degrees `0..6`. -/
theorem a1ToSteenrod_injective : Function.Injective a1ToSteenrod := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hadm := a1BasisImg_admissible_eq
  let seq : Fin 8 → AdmissibleSeq
    | 0 => ⟨[], trivial⟩ | 1 => ⟨[1], by decide⟩ | 2 => ⟨[2], by decide⟩
    | 3 => ⟨[3], by decide⟩ | 4 => ⟨[2, 1], by decide⟩ | 5 => ⟨[3, 1], by decide⟩
    | 6 => ⟨[5], by decide⟩ | 7 => ⟨[5, 1], by decide⟩
  let seq41 : AdmissibleSeq := ⟨[4, 1], by decide⟩
  have hseq_inj : ∀ i j : Fin 8, seq i = seq j ↔ i = j := by decide
  have hseq41_ne : ∀ j : Fin 8, seq41 ≠ seq j := by decide
  have hcoord : ∀ j : Fin 8, admissibleGlobalBasis.repr (a1ToSteenrod x) (seq j) = x.coeff j := by
    intro j
    have hsum : a1ToSteenrod x = ∑ i : Fin 8, x.coeff i • a1BasisImg i := rfl
    rw [hsum, map_sum, Finsupp.finsetSum_apply]
    have hbasis_eq : ∀ I : AdmissibleSeq, admissibleGlobalBasis.repr (sqMonomial I.1) (seq j) =
        if I = seq j then 1 else 0 := fun I => by
      rw [← admissibleGlobalBasis_apply, Module.Basis.repr_self, Finsupp.single_apply]
    have hrepr : ∀ i : Fin 8, admissibleGlobalBasis.repr (a1BasisImg i) (seq j) =
        if i = j then 1 else 0 := fun i => by
      match i with
      | 0 => rw [hadm.1, hbasis_eq (seq 0)]; simp only [hseq_inj]
      | 1 => rw [hadm.2.1, hbasis_eq (seq 1)]; simp only [hseq_inj]
      | 2 => rw [hadm.2.2.1, hbasis_eq (seq 2)]; simp only [hseq_inj]
      | 3 => rw [hadm.2.2.2.1, hbasis_eq (seq 3)]; simp only [hseq_inj]
      | 4 => rw [hadm.2.2.2.2.1, hbasis_eq (seq 4)]; simp only [hseq_inj]
      | 5 => rw [hadm.2.2.2.2.2.1, hbasis_eq (seq 5)]; simp only [hseq_inj]
      | 6 => rw [hadm.2.2.2.2.2.2.1, map_add, Finsupp.add_apply, hbasis_eq (seq 6),
          hbasis_eq seq41, if_neg (hseq41_ne j), add_zero]; simp only [hseq_inj]
      | 7 => rw [hadm.2.2.2.2.2.2.2, hbasis_eq (seq 7)]; simp only [hseq_inj]
    rw [Finset.sum_eq_single j]
    · rw [map_smul, Finsupp.smul_apply, hrepr j, if_pos rfl, smul_eq_mul, mul_one]
    · intro i _ hne; rw [map_smul, Finsupp.smul_apply, hrepr i, if_neg hne, smul_zero]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  ext j; rw [← hcoord j, hx, map_zero, Finsupp.zero_apply]; rfl

/-- Hopf-subalgebra compatibility of `a1ToSteenrod` with the Cartan coproducts of `𝒜(1)` and `𝒜`. -/
theorem a1ToSteenrod_coprod (x : SteenrodA1) :
    steenrodCoprod (a1ToSteenrod x) =
      ∑ p : Fin 8 × Fin 8, SteenrodA1.coprod x p • (a1BasisImg p.1 ⊗ₜ[ZMod 2] a1BasisImg p.2) := by
  let Φ : (Fin 8 × Fin 8 → ZMod 2) →ₗ[ZMod 2] (SteenrodAlgebra ⊗[ZMod 2] SteenrodAlgebra) :=
    { toFun := fun f => ∑ p : Fin 8 × Fin 8, f p • (a1BasisImg p.1 ⊗ₜ[ZMod 2] a1BasisImg p.2)
      map_add' := fun f g => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r f => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hΦ_tensor : ∀ a b : SteenrodA1,
      Φ (SteenrodA1.tensorElem a b) = a1ToSteenrod a ⊗ₜ[ZMod 2] a1ToSteenrod b := by
    intro a b
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, SteenrodA1.tensorElem, Fintype.sum_prod_type]
    change ∑ i : Fin 8, ∑ j : Fin 8, (a.coeff i * b.coeff j) • (a1BasisImg i ⊗ₜ[ZMod 2] a1BasisImg j) =
      (∑ i : Fin 8, a.coeff i • a1BasisImg i) ⊗ₜ[ZMod 2] (∑ j : Fin 8, b.coeff j • a1BasisImg j)
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul, mul_comm]
  have hΦ_mul : ∀ f g : Fin 8 × Fin 8 → ZMod 2, Φ (SteenrodA1.mulTensor f g) = Φ f * Φ g := by
    intro f g
    conv_lhs => rw [SteenrodA1.eq_sum_tensorElem f, SteenrodA1.eq_sum_tensorElem g]
    conv_rhs => rw [SteenrodA1.eq_sum_tensorElem f, SteenrodA1.eq_sum_tensorElem g]
    simp only [SteenrodA1.mulTensor_sum_left, SteenrodA1.mulTensor_sum_right,
      SteenrodA1.mulTensor_smul_left, SteenrodA1.mulTensor_smul_right,
      SteenrodA1.mulTensor_tensorElem, map_sum, map_smul, hΦ_tensor, Finset.sum_mul, Finset.mul_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_comm, Algebra.TensorProduct.tmul_mul_tmul,
      map_mul, map_mul]
  have h1 : steenrodCoprod (a1ToSteenrod SteenrodA1.sq1) = Φ (SteenrodA1.coprod SteenrodA1.sq1) := by
    rw [SteenrodA1.coprod_sq1, map_add, hΦ_tensor, hΦ_tensor, map_one]
    simpa [SteenrodA1.sq1, a1BasisImg] using sanity_steenrod_coprod_low.1
  have h2 : steenrodCoprod (a1ToSteenrod SteenrodA1.sq2) = Φ (SteenrodA1.coprod SteenrodA1.sq2) := by
    rw [SteenrodA1.coprod_sq2, map_add, map_add, hΦ_tensor, hΦ_tensor, hΦ_tensor, map_one]
    simpa [SteenrodA1.sq1, SteenrodA1.sq2, a1BasisImg] using sanity_steenrod_coprod_low.2
  have hmul : ∀ u v : SteenrodA1, steenrodCoprod (a1ToSteenrod u) = Φ (SteenrodA1.coprod u) →
      steenrodCoprod (a1ToSteenrod v) = Φ (SteenrodA1.coprod v) →
      steenrodCoprod (a1ToSteenrod (u * v)) = Φ (SteenrodA1.coprod (u * v)) := fun u v hu hv => by
    rw [map_mul, map_mul, hu, hv, SteenrodA1.coprod_mul, hΦ_mul]
  have hbasis : ∀ i : Fin 8, steenrodCoprod (a1ToSteenrod (SteenrodA1.basisElem i)) =
        Φ (SteenrodA1.coprod (SteenrodA1.basisElem i))
    | 0 => by rw [show SteenrodA1.basisElem 0 = 1 from rfl, SteenrodA1.coprod_one, hΦ_tensor,
        map_one, map_one, Algebra.TensorProduct.one_def]
    | 1 => h1 | 2 => h2
    | 3 => by rw [show SteenrodA1.basisElem 3 = SteenrodA1.sq1 * SteenrodA1.sq2 by simp [SteenrodA1.sq1, SteenrodA1.sq2, SteenrodA1.basisElem_mul, basisMul]]; exact hmul _ _ h1 h2
    | 4 => by rw [show SteenrodA1.basisElem 4 = SteenrodA1.sq2 * SteenrodA1.sq1 by simp [SteenrodA1.sq1, SteenrodA1.sq2, SteenrodA1.basisElem_mul, basisMul]]; exact hmul _ _ h2 h1
    | 5 => by rw [show SteenrodA1.basisElem 5 = SteenrodA1.sq1 * (SteenrodA1.sq2 * SteenrodA1.sq1) by simp [SteenrodA1.sq1, SteenrodA1.sq2, SteenrodA1.basisElem_mul, basisMul]]; exact hmul _ _ h1 (hmul _ _ h2 h1)
    | 6 => by rw [show SteenrodA1.basisElem 6 = SteenrodA1.sq2 * (SteenrodA1.sq1 * SteenrodA1.sq2) by simp [SteenrodA1.sq1, SteenrodA1.sq2, SteenrodA1.basisElem_mul, basisMul]]; exact hmul _ _ h2 (hmul _ _ h1 h2)
    | 7 => by rw [show SteenrodA1.basisElem 7 = SteenrodA1.sq1 * (SteenrodA1.sq2 * (SteenrodA1.sq1 * SteenrodA1.sq2)) by simp [SteenrodA1.sq1, SteenrodA1.sq2, SteenrodA1.basisElem_mul, basisMul]]; exact hmul _ _ h1 (hmul _ _ h2 (hmul _ _ h1 h2))
  show steenrodCoprod (a1ToSteenrod x) = Φ (SteenrodA1.coprod x)
  rw [SteenrodA1.eq_sum_basisElem x, map_sum, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [map_smul, hbasis i]

/-! ### Part 2: Freeness of `𝒜` as a Graded Right `𝒜(1)`-Module -/

/-- Degree-`d` component of the right ideal `𝒜 · I(𝒜(1)) ⊆ 𝒜`. -/
def a1AugRight (d : ℕ) : Submodule (ZMod 2) (steenrodDeg d) :=
  Submodule.span (ZMod 2)
    {x : steenrodDeg d | ∃ (i : Fin 8), i ≠ 0 ∧ ∃ (p : ℕ), p + basisDeg i = d ∧
      ∃ a ∈ steenrodDeg p, x.1 = a * a1BasisImg i}

/-- Homogeneous `𝔽₂`-complement `V_d` to `(𝒜 · I(𝒜(1)))_d` inside `𝒜_d`. -/
noncomputable def a1Compl (d : ℕ) : Submodule (ZMod 2) (steenrodDeg d) :=
  Classical.choose (Submodule.exists_isCompl (a1AugRight d))

lemma isCompl_a1AugRight_a1Compl (d : ℕ) : IsCompl (a1AugRight d) (a1Compl d) :=
  Classical.choose_spec (Submodule.exists_isCompl (a1AugRight d))

/-- `1 ∈ 𝒜_0` lies in the degree-0 complement `a1Compl 0` (since `a1AugRight 0 = ⊥`). -/
lemma a1Compl_zero_one_mem : (⟨1, one_mem_steenrodDeg⟩ : steenrodDeg 0) ∈ a1Compl 0 := by
  have hbot : a1AugRight 0 = ⊥ := by
    rw [a1AugRight, Submodule.span_eq_bot]
    rintro _ ⟨i, hi, p, hp, _, _, _⟩
    have : 0 < basisDeg i := by fin_cases i <;> simp_all [basisDeg]
    omega
  have htop : a1Compl 0 = ⊤ := by
    have h := (isCompl_a1AugRight_a1Compl 0).sup_eq_top; rwa [hbot, bot_sup_eq] at h
  rw [htop]; trivial

private noncomputable def castCompl {a b : ℕ} (h : a = b) (x : a1Compl a) : a1Compl b := h ▸ x

private lemma castCompl_val {a b : ℕ} (h : a = b) (x : a1Compl a) :
    (castCompl h x).1.1 = x.1.1 := by subst h; rfl

private lemma degProj_mul_right_of_mem {k d : ℕ} {b : SteenrodAlgebra} (hb : b ∈ steenrodDeg k)
    (u : SteenrodAlgebra) :
    degProj d (u * b) = if k ≤ d then degProj (d - k) u * b else 0 := by
  have hu : u ∈ ⨆ p : ℕ, steenrodDeg p := by rw [iSup_steenrodDeg_eq_top]; trivial
  induction hu using Submodule.iSup_induction' with
  | mem p a ha =>
    rw [degProj_of_mem_steenrodDeg (mul_mem_steenrodDeg ha hb), degProj_of_mem_steenrodDeg ha]
    split_ifs <;> first | rfl | omega | simp
  | zero => simp
  | add u₁ u₂ _ _ ih₁ ih₂ => rw [add_mul, map_add, map_add, ih₁, ih₂]; split_ifs <;> simp [add_mul]

/-- Key Milnor–Moore / Frobenius-socle lemma: right multiplication by the top class `e₇ = Sq⁵ Sq¹`
of `𝒜(1)` is injective on the homogeneous complement `a1Compl d`. -/
theorem a1Compl_mul_top_injective (d : ℕ) (v : a1Compl d)
    (h0 : v.1.1 * a1BasisImg 7 = 0) : v = 0 := by
  have hcop : steenrodCoprod v.1.1 * steenrodCoprod (a1BasisImg 7) = 0 := by
    rw [← map_mul, h0, map_zero]
  have hcop7_zero : ∀ j : Fin 8, j ≠ 7 → SteenrodA1.coprod (SteenrodA1.basisElem 7) (0, j) = 0 := by
    intro j hj; rw [SteenrodA1.coprod_basisElem]
    exact (show ∀ j : Fin 8, j ≠ 7 → (if SteenrodA1.coprodSupport 7 0 j then (1 : ZMod 2) else 0) = 0
      by decide) j hj
  have hcop7 : steenrodCoprod (a1BasisImg 7) =
      1 ⊗ₜ[ZMod 2] a1BasisImg 7 +
        ∑ p ∈ Finset.univ.filter (fun p : Fin 8 × Fin 8 => p.1 ≠ 0),
          SteenrodA1.coprod (SteenrodA1.basisElem 7) p • (a1BasisImg p.1 ⊗ₜ[ZMod 2] a1BasisImg p.2) := by
    have hc := a1ToSteenrod_coprod (SteenrodA1.basisElem 7); rw [a1ToSteenrod_basisElem] at hc; rw [hc]
    have hsplit : (Finset.univ : Finset (Fin 8 × Fin 8)) =
        Finset.univ.filter (fun p : Fin 8 × Fin 8 => p.1 = 0) ∪
          Finset.univ.filter (fun p : Fin 8 × Fin 8 => p.1 ≠ 0) := by ext p; simp [em]
    have hdisj : Disjoint (Finset.univ.filter (fun p : Fin 8 × Fin 8 => p.1 = 0))
        (Finset.univ.filter (fun p : Fin 8 × Fin 8 => p.1 ≠ 0)) := by
      rw [Finset.disjoint_left]; intro p h1 h2; simp at h1 h2; exact h2 h1
    conv_lhs => rw [hsplit, Finset.sum_union hdisj]
    congr 1; rw [Finset.sum_eq_single ((0 : Fin 8), (7 : Fin 8))]
    · rw [show SteenrodA1.coprod (SteenrodA1.basisElem 7) (0, 7) = 1 by rw [SteenrodA1.coprod_basisElem]; rfl, one_smul]; rfl
    · rintro ⟨i, j⟩ hp hne; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; subst hp
      rw [hcop7_zero j (fun h => hne (Prod.ext rfl h)), zero_smul]
    · exact fun hnot => absurd (by simp) hnot
  let projDeg : SteenrodAlgebra →ₗ[ZMod 2] steenrodDeg d :=
    { toFun := fun x => ⟨degProj d x, degProj_mem_steenrodDeg d x⟩
      map_add' := fun x y => Subtype.ext (map_add (degProj d) x y)
      map_smul' := fun r x => Subtype.ext (map_smul (degProj d) r x) }
  let π : SteenrodAlgebra →ₗ[ZMod 2] (steenrodDeg d ⧸ a1AugRight d) := (a1AugRight d).mkQ.comp projDeg
  let seq51 : AdmissibleSeq := ⟨[5, 1], by decide⟩
  let ψ : SteenrodAlgebra →ₗ[ZMod 2] ZMod 2 := (admissibleGlobalBasis.coord seq51).comp (degProj 6)
  let F : (SteenrodAlgebra ⊗[ZMod 2] SteenrodAlgebra) →ₗ[ZMod 2] (steenrodDeg d ⧸ a1AugRight d) :=
    (TensorProduct.rid (ZMod 2) (steenrodDeg d ⧸ a1AugRight d)).toLinearMap.comp (TensorProduct.map π ψ)
  have hF0 : F (steenrodCoprod v.1.1 * steenrodCoprod (a1BasisImg 7)) = 0 := by rw [hcop, map_zero]
  rw [hcop7, mul_add, map_add] at hF0
  have hterm1 : F (steenrodCoprod v.1.1 * (1 ⊗ₜ[ZMod 2] a1BasisImg 7)) = (a1AugRight d).mkQ v.1 := by
    have hmul1 : ∀ z : SteenrodAlgebra ⊗[ZMod 2] SteenrodAlgebra,
        TensorProduct.map (degProj d) (degProj 6) (z * (1 ⊗ₜ[ZMod 2] a1BasisImg 7)) =
          (TensorProduct.map (degProj d) (degProj 0) z) * (1 ⊗ₜ[ZMod 2] a1BasisImg 7) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, TensorProduct.map_tmul,
          TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          degProj_mul_right_of_mem (a1BasisImg_mem_deg 7), if_pos (by simp [basisDeg])]; rfl
      | add u w ihu ihw => rw [add_mul, map_add, map_add, add_mul, ihu, ihw]
    have hπ_idem : π.comp (degProj d) = π := by
      ext x; simp only [LinearMap.comp_apply, π, projDeg, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1; apply Subtype.ext; dsimp only
      rw [degProj_of_mem_steenrodDeg (degProj_mem_steenrodDeg d x), if_pos rfl]
    have hmap : TensorProduct.map π ψ =
        (TensorProduct.map π (admissibleGlobalBasis.coord seq51)).comp
          (TensorProduct.map (degProj d) (degProj 6)) := by rw [← TensorProduct.map_comp, hπ_idem]
    have hfact : F (steenrodCoprod v.1.1 * (1 ⊗ₜ[ZMod 2] a1BasisImg 7)) =
        (TensorProduct.rid (ZMod 2) (steenrodDeg d ⧸ a1AugRight d)).toLinearMap
          (TensorProduct.map π (admissibleGlobalBasis.coord seq51)
            (TensorProduct.map (degProj d) (degProj 6)
              (steenrodCoprod v.1.1 * (1 ⊗ₜ[ZMod 2] a1BasisImg 7)))) := by
      simp only [F, LinearMap.comp_apply, hmap]
    rw [hfact, hmul1, coprod_proj_top_zero v.1.2, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul, TensorProduct.map_tmul]
    have hcoord51 : admissibleGlobalBasis.coord seq51 (a1BasisImg 7) = 1 := by
      rw [a1BasisImg_admissible_eq.2.2.2.2.2.2.2, ← admissibleGlobalBasis_apply seq51,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
    rw [hcoord51]; simp only [LinearEquiv.coe_coe, TensorProduct.rid_tmul, one_smul, π,
      LinearMap.comp_apply, projDeg, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1; apply Subtype.ext; dsimp only; rw [degProj_of_mem_steenrodDeg v.1.2, if_pos rfl]
  have hterm2 : F (steenrodCoprod v.1.1 *
      ∑ p ∈ Finset.univ.filter (fun p : Fin 8 × Fin 8 => p.1 ≠ 0),
        SteenrodA1.coprod (SteenrodA1.basisElem 7) p • (a1BasisImg p.1 ⊗ₜ[ZMod 2] a1BasisImg p.2)) = 0 := by
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_filter] at hp; rw [mul_smul_comm, map_smul]
    have hkill : ∀ z : SteenrodAlgebra ⊗[ZMod 2] SteenrodAlgebra,
        F (z * (a1BasisImg p.1 ⊗ₜ[ZMod 2] a1BasisImg p.2)) = 0 := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        rw [Algebra.TensorProduct.tmul_mul_tmul]; simp only [F, LinearMap.comp_apply, TensorProduct.map_tmul]
        have hπ0 : π (a * a1BasisImg p.1) = 0 := by
          simp only [π, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          show (⟨degProj d (a * a1BasisImg p.1), _⟩ : steenrodDeg d) ∈ a1AugRight d
          have hdeg := degProj_mul_right_of_mem (a1BasisImg_mem_deg p.1) (d := d) a
          by_cases hle : basisDeg p.1 ≤ d
          · rw [if_pos hle] at hdeg
            exact Submodule.subset_span ⟨p.1, hp.2, d - basisDeg p.1, by omega,
              degProj (d - basisDeg p.1) a, degProj_mem_steenrodDeg _ a, hdeg⟩
          · rw [if_neg hle] at hdeg
            rw [show (⟨degProj d (a * a1BasisImg p.1), degProj_mem_steenrodDeg d _⟩ : steenrodDeg d) = 0 from Subtype.ext hdeg]
            exact zero_mem _
        rw [hπ0, TensorProduct.zero_tmul, map_zero]
      | add u w ihu ihw => rw [add_mul, map_add, ihu, ihw, add_zero]
    rw [hkill, smul_zero]
  rw [hterm1, hterm2, add_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hF0
  have hbot : v.1 ∈ a1AugRight d ⊓ a1Compl d := ⟨hF0, v.2⟩
  rw [(isCompl_a1AugRight_a1Compl d).inf_eq_bot, Submodule.mem_bot] at hbot
  exact Subtype.ext hbot

/-- Frobenius Poincaré-duality pairing on the 8 basis elements of `𝒜(1)`. -/
def a1SocleDual : Fin 8 → Fin 8
  | 0 => 7 | 1 => 6 | 2 => 5 | 3 => 3 | 4 => 4 | 5 => 2 | 6 => 1 | 7 => 0

lemma basisMul_a1SocleDual_self (i : Fin 8) : basisMul i (a1SocleDual i) = some 7 := by
  revert i; decide

lemma basisMul_a1SocleDual_ne (i₀ i : Fin 8) (hne : i ≠ i₀) (hdeg : basisDeg i₀ ≤ basisDeg i) :
    basisMul i (a1SocleDual i₀) = none := by
  revert i₀ i hne hdeg; decide

/-- Graded right `𝒜(1)`-multiplication map `⨁_{deg i ≤ t} V_{t - deg i} →ₗ 𝒜_t`. -/
noncomputable def a1RightMulMap (t : ℕ) :
    (∀ i : { i : Fin 8 // basisDeg i ≤ t }, a1Compl (t - basisDeg i.1)) →ₗ[ZMod 2]
      steenrodDeg t where
  toFun v :=
    ∑ i : { i : Fin 8 // basisDeg i ≤ t },
      ⟨(v i).1.1 * a1BasisImg i.1, by
        have h := mul_mem_steenrodDeg (v i).1.2 (a1BasisImg_mem_deg i.1)
        rwa [Nat.sub_add_cancel i.2] at h⟩
  map_add' u v := by
    apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum, Pi.add_apply, Submodule.coe_add, add_mul,
      Finset.sum_add_distrib]
  map_smul' r v := by
    apply Subtype.ext
    simp only [RingHom.id_apply, AddSubmonoidClass.coe_finsetSum, Pi.smul_apply,
      SetLike.val_smul, Algebra.smul_mul_assoc, Finset.smul_sum]

theorem a1RightMulMap_injective (t : ℕ) : Function.Injective (a1RightMulMap t) := by
  intro u w huw
  let v : ∀ i : { i : Fin 8 // basisDeg i ≤ t }, a1Compl (t - basisDeg i.1) := fun i => u i - w i
  have hv : a1RightMulMap t v = 0 := by
    apply Subtype.ext; have h := congrArg Subtype.val huw
    simp only [a1RightMulMap, LinearMap.coe_mk, AddHom.coe_mk, AddSubmonoidClass.coe_finsetSum,
      ZeroMemClass.coe_zero] at h ⊢
    calc ∑ i : { i : Fin 8 // basisDeg i ≤ t }, (v i).1.1 * a1BasisImg i.1
        = ∑ i : { i : Fin 8 // basisDeg i ≤ t }, ((u i).1.1 * a1BasisImg i.1 - (w i).1.1 * a1BasisImg i.1) :=
          Finset.sum_congr rfl fun i _ => sub_mul _ _ _
      _ = (∑ i, (u i).1.1 * a1BasisImg i.1) - (∑ i, (w i).1.1 * a1BasisImg i.1) := Finset.sum_sub_distrib _ _
      _ = 0 := sub_eq_zero.mpr h
  suffices hv0 : ∀ i, v i = 0 from funext fun i => sub_eq_zero.mp (hv0 i)
  by_contra hne; push Not at hne; classical
  let s := Finset.univ.filter (fun i : { i : Fin 8 // basisDeg i ≤ t } => v i ≠ 0)
  have hs : s.Nonempty := by rcases hne with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨i₀, hi₀_mem, hmin⟩ := Finset.exists_min_image s (fun i => basisDeg i.1) hs
  have hmul0 : (∑ i : { i : Fin 8 // basisDeg i ≤ t }, (v i).1.1 * a1BasisImg i.1) *
      a1BasisImg (a1SocleDual i₀.1) = 0 := by
    have hval := congrArg Subtype.val hv
    simp only [a1RightMulMap, LinearMap.coe_mk, AddHom.coe_mk, AddSubmonoidClass.coe_finsetSum,
      ZeroMemClass.coe_zero] at hval; rw [hval, zero_mul]
  rw [Finset.sum_mul, Finset.sum_eq_single i₀] at hmul0
  · rw [mul_assoc, a1BasisImg_mul, basisMul_a1SocleDual_self] at hmul0
    exact (Finset.mem_filter.mp hi₀_mem).2 (a1Compl_mul_top_injective _ (v i₀) hmul0)
  · intro i _ hnei
    by_cases hvi : v i = 0
    · simp [hvi]
    · rw [mul_assoc, a1BasisImg_mul, basisMul_a1SocleDual_ne i₀.1 i.1 (fun h => hnei (Subtype.ext h))
        (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩)), mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ i₀) hnot

theorem a1RightMulMap_surjective (t : ℕ) : Function.Surjective (a1RightMulMap t) := by
  refine Nat.strongRecOn t fun t ih x => ?_
  have hsup : x ∈ a1AugRight t ⊔ a1Compl t := by rw [(isCompl_a1AugRight_a1Compl t).sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp hsup with ⟨y, hy, z, hz, rfl⟩
  suffices hmem : ∀ u : steenrodDeg t, u ∈ a1AugRight t → u ∈ LinearMap.range (a1RightMulMap t) by
    have hz_mem : z ∈ LinearMap.range (a1RightMulMap t) := by
      refine ⟨fun i => if h : i.1 = 0 then castCompl (by rw [h]; simp [basisDeg]) ⟨z, hz⟩ else 0, ?_⟩
      apply Subtype.ext
      simp only [a1RightMulMap, LinearMap.coe_mk, AddHom.coe_mk, AddSubmonoidClass.coe_finsetSum]
      rw [Finset.sum_eq_single (⟨0, by simp [basisDeg]⟩ : { i : Fin 8 // basisDeg i ≤ t })]
      · simp only [↓reduceDIte, a1BasisImg, mul_one]; exact castCompl_val _ _
      · intro i _ hne; simp [show i.1 ≠ 0 from fun h => hne (Subtype.ext h)]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    exact add_mem (hmem y hy) hz_mem
  intro u hu
  induction hu using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨j, hj0, p, hp, a, ha, hweq⟩
    have hj_pos : 0 < basisDeg j := by fin_cases j <;> simp_all [basisDeg]
    obtain ⟨v, hv⟩ := ih p (by omega) ⟨a, ha⟩
    have hv_val : ∑ i : { i : Fin 8 // basisDeg i ≤ p }, (v i).1.1 * a1BasisImg i.1 = a := by
      have h := congrArg Subtype.val hv
      simp only [a1RightMulMap, LinearMap.coe_mk, AddHom.coe_mk, AddSubmonoidClass.coe_finsetSum] at h
      exact h
    have hdeg_mem : ∀ i : { i : Fin 8 // basisDeg i ≤ p },
        (v i).1.1 * (a1BasisImg i.1 * a1BasisImg j) ∈ steenrodDeg t := fun i => by
      have hm := mul_mem_steenrodDeg (v i).1.2 (mul_mem_steenrodDeg (a1BasisImg_mem_deg i.1) (a1BasisImg_mem_deg j))
      rwa [show p - basisDeg i.1 + (basisDeg i.1 + basisDeg j) = t by omega] at hm
    have hterm : ∀ i : { i : Fin 8 // basisDeg i ≤ p },
        (⟨(v i).1.1 * (a1BasisImg i.1 * a1BasisImg j), hdeg_mem i⟩ : steenrodDeg t) ∈
          LinearMap.range (a1RightMulMap t) := by
      intro i
      cases hmul : basisMul i.1 j with
      | none =>
        have h0 : (⟨(v i).1.1 * (a1BasisImg i.1 * a1BasisImg j), hdeg_mem i⟩ : steenrodDeg t) = 0 := by
          apply Subtype.ext; dsimp only; rw [a1BasisImg_mul, hmul, mul_zero]; rfl
        rw [h0]; exact zero_mem _
      | some k =>
        have hdegk : basisDeg i.1 + basisDeg j = basisDeg k := basisMul_deg i.1 j k hmul
        refine ⟨fun idx => if h : idx.1 = k then castCompl (by rw [h]; omega) (v i) else 0, ?_⟩
        apply Subtype.ext
        simp only [a1RightMulMap, LinearMap.coe_mk, AddHom.coe_mk, AddSubmonoidClass.coe_finsetSum]
        rw [Finset.sum_eq_single (⟨k, by omega⟩ : { i : Fin 8 // basisDeg i ≤ t })]
        · rw [dif_pos rfl, castCompl_val, a1BasisImg_mul, hmul]
        · exact fun idx _ hne => by simp [show idx.1 ≠ k from fun h => hne (Subtype.ext h)]
        · exact fun hnot => absurd (Finset.mem_univ _) hnot
    have hw_sum : w = ∑ i : { i : Fin 8 // basisDeg i ≤ p },
        (⟨(v i).1.1 * (a1BasisImg i.1 * a1BasisImg j), hdeg_mem i⟩ : steenrodDeg t) := by
      apply Subtype.ext; rw [hweq, ← hv_val, Finset.sum_mul, AddSubmonoidClass.coe_finsetSum]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    rw [hw_sum]; exact Submodule.sum_mem _ fun i _ => hterm i
  | zero => exact zero_mem _
  | add _ _ _ _ ih₁ ih₂ => exact add_mem ih₁ ih₂
  | smul r _ _ ih₁ => exact Submodule.smul_mem _ r ih₁

/-- **Freeness of `𝒜` over `𝒜(1)`:** for every degree `t`, right multiplication induces a
linear isomorphism `⨁_{deg i ≤ t} V_{t - deg i} ≃ₗ[ZMod 2] 𝒜_t`, showing `SteenrodAlgebra`
is free as a graded right `𝒜(1)`-module on the homogeneous complement `a1Compl`. -/
noncomputable def steenrodFreeOverA1Equiv (t : ℕ) :
    (∀ i : { i : Fin 8 // basisDeg i ≤ t }, a1Compl (t - basisDeg i.1)) ≃ₗ[ZMod 2]
      steenrodDeg t :=
  LinearEquiv.ofBijective (a1RightMulMap t)
    ⟨a1RightMulMap_injective t, a1RightMulMap_surjective t⟩

/-- Canonical decomposition of `a ∈ 𝒜_t` along `V ⊗ 𝒜(1)`:
`∑_{deg i ≤ t} (steenrodFreeOverA1Equiv t).symm a i * a1BasisImg i = a`. -/
lemma steenrodFreeOverA1Equiv_symm_sum (t : ℕ) (a : steenrodDeg t) :
    ∑ i : { i : Fin 8 // basisDeg i ≤ t },
      ((steenrodFreeOverA1Equiv t).symm a i).1.1 * a1BasisImg i.1 = a.1 := by
  have h := congrArg Subtype.val ((steenrodFreeOverA1Equiv t).apply_symm_apply a)
  simp only [steenrodFreeOverA1Equiv, LinearEquiv.ofBijective_apply, a1RightMulMap,
    LinearMap.coe_mk, AddHom.coe_mk, AddSubmonoidClass.coe_finsetSum] at h
  exact h

/-- Sanity check: `a1ToSteenrod` preserves non-commutativity of `Sq¹` and `Sq²` and maps `e₇` to `Sq⁵ Sq¹`. -/
theorem sanity_a1_inclusion_and_free :
    a1ToSteenrod SteenrodA1.sq1 * a1ToSteenrod SteenrodA1.sq2 ≠
      a1ToSteenrod SteenrodA1.sq2 * a1ToSteenrod SteenrodA1.sq1 ∧
    a1ToSteenrod (SteenrodA1.basisElem 7) = sqMonomial [5, 1] := by
  refine ⟨fun h => ?_, by rw [a1ToSteenrod_basisElem]; exact a1BasisImg_admissible_eq.2.2.2.2.2.2.2⟩
  rw [← map_mul, ← map_mul] at h; exact SteenrodA1.sq1_sq2_ne_sq2_sq1 (a1ToSteenrod_injective h)

end SymmetryPhysics.Topology.GeometricBordism
