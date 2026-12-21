/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Trace
import EverythingIsALie.Lie.Anomalies.HighestWeightAnomalyIndices
import EverythingIsALie.Lie.Representations.WeylDimensionFormula
import EverythingIsALie.Lie.Representations.SUNRepBridge
import EverythingIsALie.Lie.Anomalies.IsKillingChevalleyBridge

/-!
# Complete `SL(3, ℂ)` / `SU(3)` Irreducible Representation Bridge (`V(p, q)` for all `p, q : ℕ`)

Constructs every finite-dimensional irreducible highest-weight representation `V(p, q)` of
`sl₃(ℂ) = SpecialLinear.sl (Fin 3) ℂ` for `(p, q) ∈ ℕ²` as the harmonic bihomogeneous space
`SL3Harmonic p q = ker(Δ : Sym^p(ℂ³) ⊗ Sym^q((ℂ³)*) → Sym^{p-1}(ℂ³) ⊗ Sym^{q-1}((ℂ³)*))`
and proves exact equality with `HighestWeightAnomalyIndices` and `WeylDimensionFormula`:
Weyl dimension, Weyl character, off-Cartan quadratic Dynkin trace, and off-Cartan cubic anomaly.
-/

namespace EverythingIsALie.Lie.SL3AllIrredsBridge
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open scoped Matrix BigOperators
open LieAlgebra EverythingIsALie.Lie EverythingIsALie.Lie.HighestWeightAnomaly EverythingIsALie.Lie.WeylDimension EverythingIsALie.Lie.SUNRepBridge
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

abbrev SL3 := SpecialLinear.sl (Fin 3) ℂ
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ
abbrev Var6 := Fin 3 ⊕ Fin 3
abbrev Poly6 := MvPolynomial Var6 ℂ
private abbrev vX (v : Var6) : Poly6 := MvPolynomial.X v
private abbrev pC (c : ℂ) : Poly6 := MvPolynomial.C c
private abbrev pD (v : Var6) : Derivation ℂ Poly6 Poly6 := MvPolynomial.pderiv v
private abbrev pMon (m : Var6 →₀ ℕ) : Poly6 := MvPolynomial.monomial m 1

/-- Partition highest weight `(p + q, q, 0)` corresponding to `SU(3)` Dynkin labels `(p, q)`. -/
def sl3Weight (p q : ℕ) : Fin 3 → ℕ := ![p + q, q, 0]

/-! ### 1. Monomial Indexing `Mon3 p`, Cardinality, and Power Sums -/
/-- Degree-`p` monomials in three variables, indexed as a finite subtype. -/
abbrev Mon3 (p : ℕ) := {a : Fin 3 → Fin (p + 1) // (a 0 : ℕ) + (a 1 : ℕ) + (a 2 : ℕ) = p}
private def mon3Equiv (p : ℕ) : Mon3 p ≃ Σ k : Fin (p + 1), Fin (p + 1 - k.1) :=
  { toFun := fun a => ⟨a.1 0, ⟨(a.1 1).1, by have := a.2; omega⟩⟩,
    invFun := fun x => ⟨![x.1, ⟨x.2.1, by omega⟩, ⟨p - x.1.1 - x.2.1, by omega⟩], by have := x.1.isLt; have := x.2.isLt; simp; omega⟩,
    left_inv := fun a => Subtype.ext <| funext fun i => by fin_cases i <;> first | rfl | exact Fin.ext (by dsimp; have := a.2; omega),
    right_inv := fun x => by cases x; ext <;> rfl }
private def mon3Perm {p : ℕ} (σ : Equiv.Perm (Fin 3)) : Mon3 p ≃ Mon3 p :=
  { toFun := fun a => ⟨fun i => a.1 (σ i), by have hs := Equiv.sum_comp σ (fun i => (a.1 i : ℕ)); rw [Fin.sum_univ_three, Fin.sum_univ_three] at hs; exact hs.trans a.2⟩,
    invFun := fun a => ⟨fun i => a.1 (σ.symm i), by have hs := Equiv.sum_comp σ.symm (fun i => (a.1 i : ℕ)); rw [Fin.sum_univ_three, Fin.sum_univ_three] at hs; exact hs.trans a.2⟩,
    left_inv := fun _ => Subtype.ext <| funext fun _ => by simp, right_inv := fun _ => Subtype.ext <| funext fun _ => by simp }
private lemma sum_range_pow (n : ℕ) :
    (∑ k ∈ Finset.range n, (k : ℂ) = (n : ℂ) * ((n : ℂ) - 1) / 2) ∧ (∑ k ∈ Finset.range n, (k : ℂ) ^ 2 = (n : ℂ) * ((n : ℂ) - 1) * (2 * (n : ℂ) - 1) / 6) ∧
    (∑ k ∈ Finset.range n, (k : ℂ) ^ 3 = ((n : ℂ) * ((n : ℂ) - 1) / 2) ^ 2) ∧ (∑ k ∈ Finset.range n, (k : ℂ) ^ 4 = (n : ℂ) * ((n : ℂ) - 1) * (2 * (n : ℂ) - 1) * (3 * (n : ℂ) ^ 2 - 3 * (n : ℂ) - 1) / 30) := by
  induction n with | zero => simp | succ n ih => exact ⟨by rw [Finset.sum_range_succ, ih.1]; push_cast; ring, by rw [Finset.sum_range_succ, ih.2.1]; push_cast; ring,
    by rw [Finset.sum_range_succ, ih.2.2.1]; push_cast; ring, by rw [Finset.sum_range_succ, ih.2.2.2]; push_cast; ring⟩
private lemma sum_mon3_a0 (p : ℕ) (f : ℕ → ℂ) : ∑ a : Mon3 p, f (a.1 0).1 = ∑ k ∈ Finset.range (p + 1), (((p : ℂ) + 1) - (k : ℂ)) * f k := by
  rw [← Equiv.sum_comp (mon3Equiv p).symm, Fintype.sum_sigma]
  have h1 (k : Fin (p + 1)) : ∑ j : Fin (p + 1 - k.1), f (((mon3Equiv p).symm ⟨k, j⟩).1 0).1 = (((p : ℂ) + 1) - (k.1 : ℂ)) * f k.1 := by
    simp only [mon3Equiv, Equiv.coe_fn_symm_mk, Matrix.cons_val_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rw [Nat.cast_sub (Nat.le_of_lt k.2)]; push_cast; ring
  simp_rw [h1, Fin.sum_univ_eq_sum_range (fun k => (((p : ℂ) + 1) - (k : ℂ)) * f k)]
private lemma card_mon3_cast (p : ℕ) : (Fintype.card (Mon3 p) : ℂ) = ((p : ℂ) + 1) * ((p : ℂ) + 2) / 2 := by
  have h := sum_mon3_a0 p (fun _ => (1 : ℂ)); simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Finset.sum_sub_distrib, Finset.card_range, (sum_range_pow (p + 1)).1] at h; rw [h]; push_cast; ring
private lemma sum_mon3_coord (p : ℕ) (f : ℕ → ℂ) (i : Fin 3) : ∑ a : Mon3 p, f (a.1 i).1 = ∑ a : Mon3 p, f (a.1 0).1 := by
  simpa [mon3Perm] using Equiv.sum_comp (mon3Perm (p := p) (Equiv.swap 0 i)) (fun a => f (a.1 0).1)
private lemma sum_mon3_pair (p : ℕ) (f : ℕ → ℕ → ℂ) {i j : Fin 3} (hij : i ≠ j) : ∑ a : Mon3 p, f (a.1 i).1 (a.1 j).1 = ∑ a : Mon3 p, f (a.1 0).1 (a.1 1).1 := by
  obtain ⟨σ, h0, h1⟩ : ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j := by
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    exacts [⟨Equiv.refl _, rfl, rfl⟩, ⟨Equiv.swap 1 2, by decide, by decide⟩, ⟨Equiv.swap 0 1, by decide, by decide⟩,
      ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by decide, by decide⟩, ⟨Equiv.swap 0 2 * Equiv.swap 1 2, by decide, by decide⟩, ⟨Equiv.swap 0 2, by decide, by decide⟩]
  simpa [mon3Perm, h0, h1] using Equiv.sum_comp (mon3Perm (p := p) σ) (fun a => f (a.1 0).1 (a.1 1).1)
private lemma sum_mon3_cartan_evals (p : ℕ) {h : Fin 3 → ℂ} (h0 : h 0 + h 1 + h 2 = 0) :
    (∑ a : Mon3 p, (∑ i : Fin 3, h i * ((a.1 i).1 : ℂ)) = 0) ∧
    (∑ a : Mon3 p, (∑ i : Fin 3, h i * ((a.1 i).1 : ℂ)) ^ 2 = (p : ℂ) * ((p : ℂ) + 1) * ((p : ℂ) + 2) * ((p : ℂ) + 3) / 24 * (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2)) ∧
    (∑ a : Mon3 p, (∑ i : Fin 3, h i * ((a.1 i).1 : ℂ)) ^ 3 = (p : ℂ) * ((p : ℂ) + 1) * ((p : ℂ) + 2) * ((p : ℂ) + 3) * (2 * (p : ℂ) + 3) / 120 * (h 0 ^ 3 + h 1 ^ 3 + h 2 ^ 3)) := by
  have ha : ∀ a : Mon3 p, ((a.1 0).1 : ℂ) + ((a.1 1).1 : ℂ) + ((a.1 2).1 : ℂ) = (p : ℂ) := fun a => by exact_mod_cast a.2
  have hp2 : ∑ a : Mon3 p, ((a.1 0).1 : ℂ) ^ 2 = (p : ℂ) * ((p : ℂ) + 1) ^ 2 * ((p : ℂ) + 2) / 12 := by
    rw [sum_mon3_a0 p (fun k => (k : ℂ) ^ 2)]; simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, show ∀ k : ℕ, (k : ℂ) * (k : ℂ) ^ 2 = (k : ℂ) ^ 3 by intro; ring, (sum_range_pow _).2.1, (sum_range_pow _).2.2.1]; push_cast; ring
  have hp3 : ∑ a : Mon3 p, ((a.1 0).1 : ℂ) ^ 3 = (p : ℂ) * ((p : ℂ) + 1) * ((p : ℂ) + 2) * (3 * (p : ℂ) ^ 2 + 6 * (p : ℂ) + 1) / 60 := by
    rw [sum_mon3_a0 p (fun k => (k : ℂ) ^ 3)]; simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, show ∀ k : ℕ, (k : ℂ) * (k : ℂ) ^ 3 = (k : ℂ) ^ 4 by intro; ring, (sum_range_pow _).2.2.1, (sum_range_pow _).2.2.2]; push_cast; ring
  have h11 : ∑ a : Mon3 p, ((a.1 0).1 : ℂ) * ((a.1 1).1 : ℂ) = ((p : ℂ) - 1) * (p : ℂ) * ((p : ℂ) + 1) * ((p : ℂ) + 2) / 24 := by
    have ht : ∑ a : Mon3 p, (((a.1 0).1 : ℂ) + ((a.1 1).1 : ℂ) + ((a.1 2).1 : ℂ)) ^ 2 = (p : ℂ) ^ 2 * (Fintype.card (Mon3 p) : ℂ) := by simp_rw [ha, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    simp_rw [show ∀ x y z : ℂ, (x + y + z) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + 2 * (x * y) + 2 * (x * z) + 2 * (y * z) by intros; ring, Finset.sum_add_distrib, ← Finset.mul_sum, sum_mon3_coord p (fun k => (k : ℂ) ^ 2) 1, sum_mon3_coord p (fun k => (k : ℂ) ^ 2) 2, sum_mon3_pair p (fun x y => (x : ℂ) * (y : ℂ)) (by decide : (0 : Fin 3) ≠ 2), sum_mon3_pair p (fun x y => (x : ℂ) * (y : ℂ)) (by decide : (1 : Fin 3) ≠ 2), hp2, card_mon3_cast] at ht; linear_combination ht / 6
  have h21 : ∑ a : Mon3 p, ((a.1 0).1 : ℂ) ^ 2 * ((a.1 1).1 : ℂ) = (p : ℂ) * ((p : ℂ) - 1) * ((p : ℂ) + 1) * ((p : ℂ) + 2) * (2 * (p : ℂ) + 1) / 120 := by
    have ht : ∑ a : Mon3 p, ((a.1 0).1 : ℂ) ^ 2 * (((a.1 0).1 : ℂ) + ((a.1 1).1 : ℂ) + ((a.1 2).1 : ℂ)) = (p : ℂ) * ∑ a : Mon3 p, ((a.1 0).1 : ℂ) ^ 2 := by simp_rw [ha, mul_comm _ (p : ℂ), ← Finset.mul_sum]
    simp_rw [show ∀ x y z : ℂ, x ^ 2 * (x + y + z) = x ^ 3 + x ^ 2 * y + x ^ 2 * z by intros; ring, Finset.sum_add_distrib, sum_mon3_pair p (fun x y => (x : ℂ) ^ 2 * (y : ℂ)) (by decide : (0 : Fin 3) ≠ 2), hp3, hp2] at ht; linear_combination ht / 2
  have h111 : ∑ a : Mon3 p, ((a.1 0).1 : ℂ) * ((a.1 1).1 : ℂ) * ((a.1 2).1 : ℂ) = ((p : ℂ) - 2) * ((p : ℂ) - 1) * (p : ℂ) * ((p : ℂ) + 1) * ((p : ℂ) + 2) / 120 := by
    have ht : ∑ a : Mon3 p, (((a.1 0).1 : ℂ) + ((a.1 1).1 : ℂ) + ((a.1 2).1 : ℂ)) ^ 3 = (p : ℂ) ^ 3 * (Fintype.card (Mon3 p) : ℂ) := by simp_rw [ha, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    simp_rw [show ∀ x y z : ℂ, (x + y + z) ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 + 3 * (x ^ 2 * y) + 3 * (x ^ 2 * z) + 3 * (y ^ 2 * x) + 3 * (y ^ 2 * z) + 3 * (z ^ 2 * x) + 3 * (z ^ 2 * y) + 6 * (x * y * z) by intros; ring, Finset.sum_add_distrib, ← Finset.mul_sum, sum_mon3_coord p (fun k => (k : ℂ) ^ 3) 1, sum_mon3_coord p (fun k => (k : ℂ) ^ 3) 2, sum_mon3_pair p (fun x y => (x : ℂ) ^ 2 * (y : ℂ)) (by decide : (0 : Fin 3) ≠ 2), sum_mon3_pair p (fun x y => (x : ℂ) ^ 2 * (y : ℂ)) (by decide : (1 : Fin 3) ≠ 0), sum_mon3_pair p (fun x y => (x : ℂ) ^ 2 * (y : ℂ)) (by decide : (1 : Fin 3) ≠ 2), sum_mon3_pair p (fun x y => (x : ℂ) ^ 2 * (y : ℂ)) (by decide : (2 : Fin 3) ≠ 0), sum_mon3_pair p (fun x y => (x : ℂ) ^ 2 * (y : ℂ)) (by decide : (2 : Fin 3) ≠ 1), hp3, h21, card_mon3_cast] at ht; linear_combination ht / 6
  exact ⟨by simp_rw [Fin.sum_univ_three, Finset.sum_add_distrib, ← Finset.mul_sum, sum_mon3_coord p (fun k => (k : ℂ)) 1, sum_mon3_coord p (fun k => (k : ℂ)) 2]; linear_combination (∑ a : Mon3 p, ((a.1 0).1 : ℂ)) * h0,
    by simp_rw [Fin.sum_univ_three, show ∀ x y z : ℂ, (h 0 * x + h 1 * y + h 2 * z) ^ 2 = h 0 ^ 2 * x ^ 2 + h 1 ^ 2 * y ^ 2 + h 2 ^ 2 * z ^ 2 + 2 * (h 0 * h 1) * (x * y) + 2 * (h 0 * h 2) * (x * z) + 2 * (h 1 * h 2) * (y * z) by intros; ring, Finset.sum_add_distrib, ← Finset.mul_sum, sum_mon3_coord p (fun k => (k : ℂ) ^ 2) 1, sum_mon3_coord p (fun k => (k : ℂ) ^ 2) 2, sum_mon3_pair p (fun x y => (x : ℂ) * (y : ℂ)) (by decide : (0 : Fin 3) ≠ 2), sum_mon3_pair p (fun x y => (x : ℂ) * (y : ℂ)) (by decide : (1 : Fin 3) ≠ 2), hp2, h11]; linear_combination ((p : ℂ) - 1) * (p : ℂ) * ((p : ℂ) + 1) * ((p : ℂ) + 2) / 24 * (h 0 + h 1 + h 2) * h0,
    by simp_rw [Fin.sum_univ_three, show ∀ x y z : ℂ, (h 0 * x + h 1 * y + h 2 * z) ^ 3 = h 0 ^ 3 * x ^ 3 + h 1 ^ 3 * y ^ 3 + h 2 ^ 3 * z ^ 3 + 3 * (h 0 ^ 2 * h 1) * (x ^ 2 * y) + 3 * (h 0 ^ 2 * h 2) * (x ^ 2 * z) + 3 * (h 1 ^ 2 * h 0) * (y ^ 2 * x) + 3 * (h 1 ^ 2 * h 2) * (y ^ 2 * z) + 3 * (h 2 ^ 2 * h 0) * (z ^ 2 * x) + 3 * (h 2 ^ 2 * h 1) * (z ^ 2 * y) + 6 * (h 0 * h 1 * h 2) * (x * y * z) by intros; ring, Finset.sum_add_distrib, ← Finset.mul_sum, sum_mon3_coord p (fun k => (k : ℂ) ^ 3) 1, sum_mon3_coord p (fun k => (k : ℂ) ^ 3) 2, sum_mon3_pair p (fun x y => (x : ℂ) ^ 2 * (y : ℂ)) (by decide : (0 : Fin 3) ≠ 2), sum_mon3_pair p (fun x y => (x : ℂ) ^ 2 * (y : ℂ)) (by decide : (1 : Fin 3) ≠ 0), sum_mon3_pair p (fun x y => (x : ℂ) ^ 2 * (y : ℂ)) (by decide : (1 : Fin 3) ≠ 2), sum_mon3_pair p (fun x y => (x : ℂ) ^ 2 * (y : ℂ)) (by decide : (2 : Fin 3) ≠ 0), sum_mon3_pair p (fun x y => (x : ℂ) ^ 2 * (y : ℂ)) (by decide : (2 : Fin 3) ≠ 1), hp3, h21, h111]; linear_combination (3 * ((p : ℂ) * ((p : ℂ) - 1) * ((p : ℂ) + 1) * ((p : ℂ) + 2) * (2 * (p : ℂ) + 1) / 120) * (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2) - 2 * (((p : ℂ) - 2) * ((p : ℂ) - 1) * (p : ℂ) * ((p : ℂ) + 1) * ((p : ℂ) + 2) / 120) * (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2 - h 0 * h 1 - h 0 * h 2 - h 1 * h 2)) * h0⟩

/-! ### 2. Bidegree `(p, q)` Polynomial Subspace `BiPolySub p q` & `sl₃(ℂ)` Action -/
private def isBideg (p q : ℕ) (m : Var6 →₀ ℕ) : Prop := m (Sum.inl 0) + m (Sum.inl 1) + m (Sum.inl 2) = p ∧ m (Sum.inr 0) + m (Sum.inr 1) + m (Sum.inr 2) = q
private def toExp {p q : ℕ} (ab : Mon3 p × Mon3 q) : Var6 →₀ ℕ := Finsupp.equivFunOnFinite.symm (Sum.elim (fun i => (ab.1.1 i).1) (fun i => (ab.2.1 i).1))
@[simp] private lemma toExp_inl {p q : ℕ} (ab : Mon3 p × Mon3 q) (i : Fin 3) : toExp ab (Sum.inl i) = (ab.1.1 i).1 := rfl
@[simp] private lemma toExp_inr {p q : ℕ} (ab : Mon3 p × Mon3 q) (i : Fin 3) : toExp ab (Sum.inr i) = (ab.2.1 i).1 := rfl
private lemma toExp_isBideg {p q : ℕ} (ab : Mon3 p × Mon3 q) : isBideg p q (toExp ab) := ⟨ab.1.2, ab.2.2⟩
private lemma toExp_injective {p q : ℕ} : Function.Injective (toExp (p := p) (q := q)) := fun ⟨_, _⟩ ⟨_, _⟩ h =>
  Prod.ext (Subtype.ext <| funext fun i => Fin.ext (congrFun (congrArg DFunLike.coe h) (Sum.inl i))) (Subtype.ext <| funext fun i => Fin.ext (congrFun (congrArg DFunLike.coe h) (Sum.inr i)))
private lemma exists_toExp_of_isBideg {p q : ℕ} {m : Var6 →₀ ℕ} (hm : isBideg p q m) : ∃ ab : Mon3 p × Mon3 q, toExp ab = m :=
  ⟨(⟨fun i => ⟨m (Sum.inl i), by have := hm.1; fin_cases i <;> dsimp <;> omega⟩, hm.1⟩, ⟨fun i => ⟨m (Sum.inr i), by have := hm.2; fin_cases i <;> dsimp <;> omega⟩, hm.2⟩), by ext v; cases v <;> rfl⟩

/-- Subspace of bihomogeneous polynomials of degree `(p, q)` in `(z₀, z₁, z₂; w₀, w₁, w₂)`. -/
def BiPolySub (p q : ℕ) : Submodule ℂ Poly6 :=
  { carrier := {P | ∀ m ∈ P.support, isBideg p q m}, add_mem' := fun hP hQ m hm => (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (hP m) (hQ m),
    zero_mem' := fun _ hm => (by simp at hm), smul_mem' := fun _ _ hP m hm => hP m (MvPolynomial.support_smul hm) }
private def monSub {p q : ℕ} (ab : Mon3 p × Mon3 q) : BiPolySub p q := ⟨pMon (toExp ab), fun m hm => by rw [MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hm; subst hm; exact toExp_isBideg ab⟩

/-- Coordinate equivalence `BiPolySub p q ≃ₗ[ℂ] ((Mon3 p × Mon3 q) → ℂ)`. -/
def biPolyEquiv (p q : ℕ) : BiPolySub p q ≃ₗ[ℂ] ((Mon3 p × Mon3 q) → ℂ) :=
  { toFun := fun P ab => MvPolynomial.coeff (toExp ab) P.1, invFun := fun f => ∑ ab : Mon3 p × Mon3 q, f ab • monSub ab,
    map_add' := fun P Q => funext fun _ => MvPolynomial.coeff_add _ P.1 Q.1, map_smul' := fun c P => funext fun _ => MvPolynomial.coeff_smul _ c P.1,
    left_inv := fun P => Subtype.ext <| MvPolynomial.ext _ _ fun m => by
      simp only [Submodule.coe_sum, SetLike.val_smul, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
      by_cases hm : isBideg p q m
      · obtain ⟨ab₀, rfl⟩ := exists_toExp_of_isBideg hm
        rw [Finset.sum_eq_single ab₀ (fun ab _ hne => by simp [monSub, MvPolynomial.coeff_monomial, toExp_injective.ne hne]) (fun h => absurd (Finset.mem_univ _) h)]; simp [monSub, MvPolynomial.coeff_monomial]
      · rw [Finset.sum_eq_zero fun ab _ => by simp only [monSub, pMon, MvPolynomial.coeff_monomial, if_neg (fun (heq : toExp ab = m) => hm (heq ▸ toExp_isBideg ab)), mul_zero]]
        exact (MvPolynomial.notMem_support_iff.mp fun hsup => hm (P.2 m hsup)).symm,
    right_inv := fun f => funext fun ab => by
      simp only [Submodule.coe_sum, SetLike.val_smul, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
      rw [Finset.sum_eq_single ab (fun ab' _ hne => by simp [monSub, MvPolynomial.coeff_monomial, toExp_injective.ne hne]) (fun h => absurd (Finset.mem_univ _) h)]; simp [monSub, MvPolynomial.coeff_monomial] }
instance biPolySub_finite (p q : ℕ) : Module.Finite ℂ (BiPolySub p q) := Module.Finite.equiv (biPolyEquiv p q).symm
private lemma biPolySub_eq_sum {p q : ℕ} (P : BiPolySub p q) : P = ∑ ab : Mon3 p × Mon3 q, biPolyEquiv p q P ab • monSub ab := ((biPolyEquiv p q).left_inv P).symm
private lemma biPolyEquiv_monSub {p q : ℕ} (ab cd : Mon3 p × Mon3 q) : biPolyEquiv p q (monSub ab) cd = if ab = cd then 1 else 0 := by
  change MvPolynomial.coeff (toExp cd) (pMon (toExp ab)) = _; simp [MvPolynomial.coeff_monomial, toExp_injective.eq_iff]
private lemma map_mem_biPolySub {p₁ q₁ p₂ q₂ : ℕ} (L : Poly6 →ₗ[ℂ] Poly6) (hmon : ∀ ab : Mon3 p₁ × Mon3 q₁, L (pMon (toExp ab)) ∈ BiPolySub p₂ q₂) {P : Poly6} (hP : P ∈ BiPolySub p₁ q₁) : L P ∈ BiPolySub p₂ q₂ := by
  have heq : P = ∑ ab : Mon3 p₁ × Mon3 q₁, biPolyEquiv p₁ q₁ ⟨P, hP⟩ ab • pMon (toExp ab) := by simpa only [Submodule.coe_sum, SetLike.val_smul, monSub] using congrArg Subtype.val (biPolySub_eq_sum ⟨P, hP⟩)
  rw [heq, map_sum]; exact Submodule.sum_mem _ fun ab _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (hmon ab)
private lemma pMon_mem_biPolySub {p q : ℕ} {m : Var6 →₀ ℕ} (hm : isBideg p q m) : pMon m ∈ BiPolySub p q := fun m' hm' => by rw [MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hm'; subst hm'; exact hm

private lemma isBideg_stepL {p q : ℕ} {m : Var6 →₀ ℕ} (hm : isBideg p q m) {i j : Fin 3} (hj : m (Sum.inl j) ≠ 0) : isBideg p q (m - Finsupp.single (Sum.inl j) 1 + Finsupp.single (Sum.inl i) 1) :=
  ⟨by have := hm.1; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]; fin_cases i <;> fin_cases j <;> simp at hj ⊢ <;> omega, by simpa [Finsupp.single_apply] using hm.2⟩
private lemma isBideg_stepR {p q : ℕ} {m : Var6 →₀ ℕ} (hm : isBideg p q m) {i j : Fin 3} (hi : m (Sum.inr i) ≠ 0) : isBideg p q (m - Finsupp.single (Sum.inr i) 1 + Finsupp.single (Sum.inr j) 1) :=
  ⟨by simpa [Finsupp.single_apply] using hm.1, by have := hm.2; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]; fin_cases i <;> fin_cases j <;> simp at hi ⊢ <;> omega⟩
private lemma isBideg_add2 {p q : ℕ} {m : Var6 →₀ ℕ} (hm : isBideg p q m) (i : Fin 3) : isBideg (p + 1) (q + 1) (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 + m) :=
  ⟨by have := hm.1; simp only [Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte, add_zero]; fin_cases i <;> simp <;> omega, by have := hm.2; simp only [Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte, zero_add]; fin_cases i <;> simp <;> omega⟩
private lemma isBideg_sub2 {p q : ℕ} {m : Var6 →₀ ℕ} (hm : isBideg (p + 1) (q + 1) m) {i : Fin 3} (h1 : m (Sum.inl i) ≠ 0) (h2 : m (Sum.inr i) ≠ 0) : isBideg p q (m - Finsupp.single (Sum.inr i) 1 - Finsupp.single (Sum.inl i) 1) :=
  ⟨by have := hm.1; simp only [Finsupp.tsub_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte, tsub_zero]; fin_cases i <;> simp at h1 ⊢ <;> omega, by have := hm.2; simp only [Finsupp.tsub_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte, tsub_zero]; fin_cases i <;> simp at h2 ⊢ <;> omega⟩
/-- The `gl₃(ℂ)` derivation `∑_{i,j} X_{ij} (z_i ∂_{z_j} - w_j ∂_{w_i})` on `Poly6`. -/
def gl3Deriv (X : Mat3) : Derivation ℂ Poly6 Poly6 := ∑ i : Fin 3, ∑ j : Fin 3, ((pC (X i j) * vX (Sum.inl i)) • pD (Sum.inl j) - (pC (X i j) * vX (Sum.inr j)) • pD (Sum.inr i))
private lemma deriv_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Derivation ℂ Poly6 Poly6) (P : Poly6) : (∑ i ∈ s, f i) P = ∑ i ∈ s, f i P := by classical induction s using Finset.induction with | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]
private lemma gl3Deriv_apply (X : Mat3) (P : Poly6) : gl3Deriv X P = ∑ i : Fin 3, ∑ j : Fin 3, X i j • (vX (Sum.inl i) * pD (Sum.inl j) P - vX (Sum.inr j) * pD (Sum.inr i) P) := by
  unfold gl3Deriv; simp_rw [deriv_sum_apply]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul, MvPolynomial.smul_eq_C_mul]; ring
private lemma gl3Deriv_X_inl (X : Mat3) (k : Fin 3) : gl3Deriv X (vX (Sum.inl k)) = ∑ i : Fin 3, X i k • vX (Sum.inl i) := by
  rw [gl3Deriv_apply]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_eq_single k (fun j _ hjk => by simp [MvPolynomial.pderiv_X, hjk.symm]) (fun h => absurd (Finset.mem_univ _) h)]; simp [MvPolynomial.pderiv_X]
private lemma gl3Deriv_X_inr (X : Mat3) (k : Fin 3) : gl3Deriv X (vX (Sum.inr k)) = -∑ j : Fin 3, X k j • vX (Sum.inr j) := by
  rw [gl3Deriv_apply, ← Finset.sum_neg_distrib, Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_eq_single k (fun i _ hik => by simp [MvPolynomial.pderiv_X, hik.symm]) (fun h => absurd (Finset.mem_univ _) h)]; simp [MvPolynomial.pderiv_X]
private lemma gl3Deriv_lie (X Y : Mat3) (P : Poly6) : gl3Deriv (X * Y - Y * X) P = gl3Deriv X (gl3Deriv Y P) - gl3Deriv Y (gl3Deriv X P) := by
  let Dcomm : Derivation ℂ Poly6 Poly6 := { toLinearMap := (gl3Deriv X).toLinearMap ∘ₗ (gl3Deriv Y).toLinearMap - (gl3Deriv Y).toLinearMap ∘ₗ (gl3Deriv X).toLinearMap, map_one_eq_zero' := (by simp), leibniz' := fun a b => by simp only [LinearMap.sub_apply, LinearMap.comp_apply, Derivation.coeFn_coe, Derivation.leibniz, map_add, smul_eq_mul]; ring }
  suffices h : gl3Deriv (X * Y - Y * X) = Dcomm from congrArg (fun D : Derivation ℂ Poly6 Poly6 => D P) h
  apply MvPolynomial.derivation_ext; intro v; cases v with
  | inl k =>
    change gl3Deriv (X * Y - Y * X) (vX (Sum.inl k)) = (gl3Deriv X).toLinearMap ((gl3Deriv Y).toLinearMap (vX (Sum.inl k))) - (gl3Deriv Y).toLinearMap ((gl3Deriv X).toLinearMap (vX (Sum.inl k)))
    simp only [Derivation.coeFn_coe, gl3Deriv_X_inl, map_sum, LinearMap.map_smul, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm (f := fun j i => (Y j k * X i j) • vX (Sum.inl i)), Finset.sum_comm (f := fun j i => (X j k * Y i j) • vX (Sum.inl i)), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_smul, ← Finset.sum_smul, ← sub_smul]; congr 1; simp only [Matrix.sub_apply, Matrix.mul_apply, mul_comm]
  | inr k =>
    change gl3Deriv (X * Y - Y * X) (vX (Sum.inr k)) = (gl3Deriv X).toLinearMap ((gl3Deriv Y).toLinearMap (vX (Sum.inr k))) - (gl3Deriv Y).toLinearMap ((gl3Deriv X).toLinearMap (vX (Sum.inr k)))
    simp only [Derivation.coeFn_coe, gl3Deriv_X_inr, map_neg, map_sum, LinearMap.map_smul, smul_neg, Finset.smul_sum, smul_smul, neg_neg, Finset.sum_neg_distrib]; rw [Finset.sum_comm (f := fun j l => (Y k j * X j l) • vX (Sum.inr l)), Finset.sum_comm (f := fun j l => (X k j * Y j l) • vX (Sum.inr l)), ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [← Finset.sum_smul, ← Finset.sum_smul, ← sub_smul, ← neg_smul]; congr 1; simp only [Matrix.sub_apply, Matrix.mul_apply, neg_sub]
private lemma X_mul_pderiv_monomial (u v : Var6) (m : Var6 →₀ ℕ) : vX u * pD v (pMon m) = (m v : ℂ) • pMon (m - Finsupp.single v 1 + Finsupp.single u 1) := by
  rw [MvPolynomial.pderiv_monomial, one_mul, vX, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, add_comm (Finsupp.single u 1), MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
private lemma gl3Deriv_mem_biPolySub {p q : ℕ} (X : Mat3) {P : Poly6} (hP : P ∈ BiPolySub p q) : gl3Deriv X P ∈ BiPolySub p q :=
  map_mem_biPolySub (gl3Deriv X).toLinearMap (fun ab => by
    change gl3Deriv X (pMon (toExp ab)) ∈ _; rw [gl3Deriv_apply]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
    · rw [X_mul_pderiv_monomial]; by_cases hj : toExp ab (Sum.inl j) = 0; · simp [hj]
      exact Submodule.smul_mem _ _ (pMon_mem_biPolySub (isBideg_stepL (toExp_isBideg ab) hj))
    · rw [X_mul_pderiv_monomial]; by_cases hi : toExp ab (Sum.inr i) = 0; · simp [hi]
      exact Submodule.smul_mem _ _ (pMon_mem_biPolySub (isBideg_stepR (toExp_isBideg ab) hi))) hP

/-- `gl₃(ℂ)` linear action restricted to `BiPolySub p q`, and its `sl₃(ℂ)` representation `Sym^p(3) ⊗ Sym^q(3̄)`. -/
def gl3BiPolyOp (p q : ℕ) (X : Mat3) : Module.End ℂ (BiPolySub p q) := LinearMap.restrict (gl3Deriv X).toLinearMap fun _ => gl3Deriv_mem_biPolySub X
def sl3BiPolyRep (p q : ℕ) : SL3 →ₗ⁅ℂ⁆ Module.End ℂ (BiPolySub p q) :=
  { toFun := fun X => gl3BiPolyOp p q X.val,
    map_add' := fun X Y => LinearMap.ext fun P => Subtype.ext <| by change gl3Deriv (X.val + Y.val) P.1 = gl3Deriv X.val P.1 + gl3Deriv Y.val P.1; simp [gl3Deriv_apply, add_smul, Finset.sum_add_distrib],
    map_smul' := fun c X => LinearMap.ext fun P => Subtype.ext <| by change gl3Deriv (c • X.val) P.1 = c • gl3Deriv X.val P.1; simp [gl3Deriv_apply, smul_smul, Finset.smul_sum],
    map_lie' := fun {X Y} => LinearMap.ext fun P => Subtype.ext (gl3Deriv_lie X.val Y.val P.1) }

/-! ### 3. Radial Multiplication `rSqMap`, Contraction `laplacianMap`, and Fischer Inner Product -/
/-- The `sl₃`-invariant contraction polynomial `r² = z₀ w₀ + z₁ w₁ + z₂ w₂`. -/
def rSqPoly : Poly6 := ∑ i : Fin 3, vX (Sum.inl i) * vX (Sum.inr i)
private lemma rSqPoly_ne_zero : rSqPoly ≠ 0 := fun h => by
  have hc := congrArg (MvPolynomial.coeff (Finsupp.single (Sum.inl 0) 1 + Finsupp.single (Sum.inr 0) 1)) h
  simp only [rSqPoly, vX, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_zero, Fin.sum_univ_three] at hc
  have hne (k : Fin 3) (hk : k ≠ 0) : Finsupp.single (Sum.inl k) 1 + Finsupp.single (Sum.inr k) 1 ≠ Finsupp.single (Sum.inl (0 : Fin 3)) 1 + Finsupp.single (Sum.inr (0 : Fin 3)) 1 := fun e => by have := congrArg (fun f : Var6 →₀ ℕ => f (Sum.inl 0)) e; simp [hk] at this
  simp [hne 1 (by decide), hne 2 (by decide)] at hc
private lemma gl3Deriv_rSqPoly (X : Mat3) : gl3Deriv X rSqPoly = 0 := by
  simp only [rSqPoly, map_sum, Derivation.leibniz, gl3Deriv_X_inl, gl3Deriv_X_inr, smul_eq_mul, mul_neg, Finset.mul_sum, mul_smul_comm, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f := fun k j => X k j • (vX (Sum.inl k) * vX (Sum.inr j)))]; simp only [mul_comm (vX (Sum.inr _)) (vX (Sum.inl _)), neg_add_cancel]

/-- `sl₃`-equivariant radial multiplication `P ↦ (∑_i z_i w_i) P`. -/
def rSqMap (p q : ℕ) : BiPolySub p q →ₗ[ℂ] BiPolySub (p + 1) (q + 1) :=
  { toFun := fun P => ⟨rSqPoly * P.1, map_mem_biPolySub (LinearMap.mulLeft ℂ rSqPoly) (fun ab => by
      change rSqPoly * pMon (toExp ab) ∈ _; rw [rSqPoly, Finset.sum_mul]; refine Submodule.sum_mem _ fun i _ => ?_
      rw [vX, vX, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, one_mul, one_mul]; exact pMon_mem_biPolySub (isBideg_add2 (toExp_isBideg ab) i)) P.2⟩,
    map_add' := fun _ _ => Subtype.ext (mul_add _ _ _), map_smul' := fun _ _ => Subtype.ext (mul_smul_comm _ _ _) }
private lemma gl3BiPolyOp_rSqMap (p q : ℕ) (X : Mat3) (P : BiPolySub p q) : gl3BiPolyOp (p + 1) (q + 1) X (rSqMap p q P) = rSqMap p q (gl3BiPolyOp p q X P) :=
  Subtype.ext <| by change gl3Deriv X (rSqPoly * P.1) = rSqPoly * gl3Deriv X P.1; rw [Derivation.leibniz, gl3Deriv_rSqPoly, smul_zero, add_zero, smul_eq_mul]
/-- The `sl₃`-equivariant contraction Laplacian `Δ = ∑_i ∂²/(∂z_i ∂w_i)` and its restriction. -/
def laplacianOp : Poly6 →ₗ[ℂ] Poly6 := ∑ i : Fin 3, (pD (Sum.inl i)).toLinearMap ∘ₗ (pD (Sum.inr i)).toLinearMap
private lemma laplacianOp_monomial (m : Var6 →₀ ℕ) : laplacianOp (pMon m) = ∑ i : Fin 3, ((m (Sum.inl i) : ℂ) * (m (Sum.inr i) : ℂ)) • pMon (m - Finsupp.single (Sum.inr i) 1 - Finsupp.single (Sum.inl i) 1) := by
  simp only [laplacianOp, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, Derivation.coeFn_coe]; exact Finset.sum_congr rfl fun i _ => by
    rw [MvPolynomial.pderiv_monomial, one_mul, MvPolynomial.pderiv_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one, show (m - Finsupp.single (Sum.inr i) 1 : Var6 →₀ ℕ) (Sum.inl i) = m (Sum.inl i) by simp, mul_comm]
def laplacianMap (p q : ℕ) : BiPolySub (p + 1) (q + 1) →ₗ[ℂ] BiPolySub p q :=
  { toFun := fun P => ⟨laplacianOp P.1, map_mem_biPolySub laplacianOp (fun ab => by
      rw [laplacianOp_monomial]; refine Submodule.sum_mem _ fun i _ => ?_
      by_cases h0 : toExp ab (Sum.inl i) = 0 ∨ toExp ab (Sum.inr i) = 0; · rcases h0 with h | h <;> simp [h]
      push Not at h0; exact Submodule.smul_mem _ _ (pMon_mem_biPolySub (isBideg_sub2 (toExp_isBideg ab) h0.1 h0.2))) P.2⟩,
    map_add' := fun _ _ => Subtype.ext (map_add laplacianOp _ _), map_smul' := fun _ _ => Subtype.ext (map_smul laplacianOp _ _) }
private def factExp (m : Var6 →₀ ℕ) : ℕ := ∏ v : Var6, (m v).factorial
private lemma factExp_add_single (m : Var6 →₀ ℕ) (v : Var6) : factExp (m + Finsupp.single v 1) = (m v + 1) * factExp m := by
  unfold factExp; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  have hr : ∏ w ∈ Finset.univ.erase v, (((m + Finsupp.single v 1 : Var6 →₀ ℕ) w)).factorial = ∏ w ∈ Finset.univ.erase v, (m w).factorial := Finset.prod_congr rfl fun w hw => by simp [(Finset.mem_erase.mp hw).1.symm]
  rw [hr, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]; ring
private lemma finsupp_step_iff (m₁ m₂ : Var6 →₀ ℕ) (U V : Var6) (hpos : 0 < m₁ V) : m₁ - Finsupp.single V 1 + Finsupp.single U 1 = m₂ ↔ m₁ + Finsupp.single U 1 = m₂ + Finsupp.single V 1 := by
  constructor <;> (intro h; ext w; have hw := congrArg (fun f : Var6 →₀ ℕ => f w) h; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply] at hw ⊢; split_ifs at hw ⊢ <;> simp_all <;> omega)
private lemma finsupp_sub2_iff (m₁ m₂ : Var6 →₀ ℕ) (i : Fin 3) (h1 : m₁ (Sum.inl i) ≠ 0) (h2 : m₁ (Sum.inr i) ≠ 0) :
    m₁ - Finsupp.single (Sum.inr i) 1 - Finsupp.single (Sum.inl i) 1 = m₂ ↔ m₁ = Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 + m₂ := by
  constructor <;> (intro h; ext v; have hv := congrArg (fun f : Var6 →₀ ℕ => f v) h; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply] at hv ⊢; cases v with | inl j => by_cases hji : i = j <;> (simp_all; try omega) | inr j => by_cases hji : i = j <;> (simp_all; try omega))
private def fischerInner {p q : ℕ} (P Q : BiPolySub p q) : ℂ := ∑ ab : Mon3 p × Mon3 q, star (biPolyEquiv p q P ab) * biPolyEquiv p q Q ab * (factExp (toExp ab) : ℂ)
private lemma fischerInner_self_eq_zero {p q : ℕ} (P : BiPolySub p q) : fischerInner P P = 0 ↔ P = 0 := by
  refine ⟨fun h => ?_, fun h => by subst h; simp [fischerInner]⟩
  have hre : ∑ ab : Mon3 p × Mon3 q, ‖biPolyEquiv p q P ab‖ ^ 2 * (factExp (toExp ab) : ℝ) = 0 := by
    have h0 : (fischerInner P P).re = 0 := by rw [h]; rfl
    rw [fischerInner, Complex.re_sum] at h0; exact (Finset.sum_congr rfl fun ab _ => by rw [show star (biPolyEquiv p q P ab) * biPolyEquiv p q P ab = ((‖biPolyEquiv p q P ab‖ ^ 2 : ℝ) : ℂ) by rw [Complex.star_def, Complex.conj_mul']; norm_cast]; norm_cast).trans h0
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun ab _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)).mp hre
  exact (biPolyEquiv p q).injective <| funext fun ab => by rw [map_zero]; exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (hall ab (Finset.mem_univ _))).resolve_right (Nat.cast_ne_zero.mpr (Finset.prod_pos fun _ _ => Nat.factorial_pos _).ne')))
private lemma fischerInner_ext {p q : ℕ} {P₁ P₂ : BiPolySub p q} (h : ∀ Q, fischerInner P₁ Q = fischerInner P₂ Q) : P₁ = P₂ :=
  sub_eq_zero.mp ((fischerInner_self_eq_zero _).mp (by rw [show fischerInner (P₁ - P₂) (P₁ - P₂) = fischerInner P₁ (P₁ - P₂) - fischerInner P₂ (P₁ - P₂) by simp only [fischerInner, map_sub, Pi.sub_apply, star_sub, sub_mul, Finset.sum_sub_distrib], h, sub_self]))
private lemma fischerInner_adjoint_of_monSub {p₁ q₁ p₂ q₂ : ℕ} (F : BiPolySub p₁ q₁ →ₗ[ℂ] BiPolySub p₂ q₂) (G : BiPolySub p₂ q₂ →ₗ[ℂ] BiPolySub p₁ q₁)
    (hmon : ∀ ab cd, star (biPolyEquiv p₂ q₂ (F (monSub ab)) cd) * (factExp (toExp cd) : ℂ) = biPolyEquiv p₁ q₁ (G (monSub cd)) ab * (factExp (toExp ab) : ℂ)) (P : BiPolySub p₁ q₁) (Q : BiPolySub p₂ q₂) : fischerInner (F P) Q = fischerInner P (G Q) := by
  have hL : fischerInner (F P) Q = ∑ ab, ∑ cd, star (biPolyEquiv p₁ q₁ P ab) * biPolyEquiv p₂ q₂ Q cd * (star (biPolyEquiv p₂ q₂ (F (monSub ab)) cd) * (factExp (toExp cd) : ℂ)) := by
    conv_lhs => rw [biPolySub_eq_sum P]
    simp only [fischerInner, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul', Finset.sum_mul]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hR : fischerInner P (G Q) = ∑ ab, ∑ cd, star (biPolyEquiv p₁ q₁ P ab) * biPolyEquiv p₂ q₂ Q cd * (biPolyEquiv p₁ q₁ (G (monSub cd)) ab * (factExp (toExp ab) : ℂ)) := by
    conv_lhs => rw [biPolySub_eq_sum Q]
    simp only [fischerInner, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hL, hR]; exact Finset.sum_congr rfl fun ab _ => Finset.sum_congr rfl fun cd _ => by rw [hmon ab cd]
private lemma fischerInner_laplacian_eq_rSq (p q : ℕ) (P : BiPolySub (p + 1) (q + 1)) (Q : BiPolySub p q) : fischerInner (laplacianMap p q P) Q = fischerInner P (rSqMap p q Q) := by
  refine fischerInner_adjoint_of_monSub (laplacianMap p q) (rSqMap p q) (fun ab cd => ?_) P Q
  change star (MvPolynomial.coeff (toExp cd) (laplacianOp (pMon (toExp ab)))) * (factExp (toExp cd) : ℂ) = MvPolynomial.coeff (toExp ab) (rSqPoly * pMon (toExp cd)) * (factExp (toExp ab) : ℂ)
  rw [laplacianOp_monomial, rSqPoly, Finset.sum_mul, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum, star_sum, Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, vX, vX, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, one_mul, one_mul, MvPolynomial.coeff_monomial]
  by_cases h1 : toExp ab = Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 + toExp cd
  · have hfw : factExp (toExp ab) = toExp ab (Sum.inl i) * toExp ab (Sum.inr i) * factExp (toExp cd) := by
      rw [h1, show Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 + toExp cd = toExp cd + Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 by rw [add_comm _ (toExp cd), add_assoc], factExp_add_single, factExp_add_single]; simp only [Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte, add_zero]; ring
    rw [if_pos ((finsupp_sub2_iff _ _ i (by rw [h1]; simp) (by rw [h1]; simp)).mpr h1), if_pos h1.symm, smul_eq_mul, mul_one, one_mul, star_mul', star_natCast, star_natCast, hfw]; push_cast; ring
  · rw [if_neg (Ne.symm h1), zero_mul]; by_cases h0 : toExp ab (Sum.inl i) = 0 ∨ toExp ab (Sum.inr i) = 0; · rcases h0 with h | h <;> simp [h]
    push Not at h0; rw [if_neg (fun e => h1 ((finsupp_sub2_iff _ _ i h0.1 h0.2).mp e))]; simp
private lemma fischerInner_gl3BiPolyOp (p q : ℕ) (X : Mat3) (P Q : BiPolySub p q) : fischerInner (gl3BiPolyOp p q X P) Q = fischerInner P (gl3BiPolyOp p q Xᴴ Q) := by
  refine fischerInner_adjoint_of_monSub (gl3BiPolyOp p q X) (gl3BiPolyOp p q Xᴴ) (fun ab cd => ?_) P Q
  change star (MvPolynomial.coeff (toExp cd) (gl3Deriv X (pMon (toExp ab)))) * (factExp (toExp cd) : ℂ) = MvPolynomial.coeff (toExp ab) (gl3Deriv Xᴴ (pMon (toExp cd))) * (factExp (toExp ab) : ℂ)
  rw [gl3Deriv_apply, gl3Deriv_apply, Finset.sum_comm (f := fun i j => Xᴴ i j • _)]; simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, X_mul_pderiv_monomial, MvPolynomial.coeff_sub, pMon, MvPolynomial.coeff_monomial, star_sum, Finset.sum_mul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; simp only [star_mul', star_sub, Matrix.conjTranspose_apply, star_natCast, mul_sub, sub_mul]
  have hstep (U V : Var6) : (toExp ab V : ℂ) * (if toExp ab - Finsupp.single V 1 + Finsupp.single U 1 = toExp cd then (1 : ℂ) else 0) * (factExp (toExp cd) : ℂ) =
      (toExp cd U : ℂ) * (if toExp cd - Finsupp.single U 1 + Finsupp.single V 1 = toExp ab then (1 : ℂ) else 0) * (factExp (toExp ab) : ℂ) := by
    by_cases heq : toExp ab + Finsupp.single U 1 = toExp cd + Finsupp.single V 1 ∧ 0 < toExp ab V
    · obtain ⟨hsum, hpos⟩ := heq
      have hpos2 : 0 < toExp cd U := by have := congrArg (fun f : Var6 →₀ ℕ => f U) hsum; simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte] at this; split_ifs at this <;> (simp_all; try omega)
      rw [if_pos ((finsupp_step_iff _ _ U V hpos).mpr hsum), if_pos ((finsupp_step_iff _ _ V U hpos2).mpr hsum.symm), mul_one, mul_one]
      have hfw : toExp ab V * factExp (toExp cd) = toExp cd U * factExp (toExp ab) := by
        by_cases hUV : U = V; · subst hUV; rw [show toExp ab = toExp cd by ext w; have := congrArg (fun f : Var6 →₀ ℕ => f w) hsum; simp at this; omega]
        · have hf := congrArg factExp hsum; rw [factExp_add_single, factExp_add_single, show toExp ab U + 1 = toExp cd U by have := congrArg (fun f : Var6 →₀ ℕ => f U) hsum; simp [Ne.symm hUV] at this; exact this, show toExp cd V + 1 = toExp ab V by have := congrArg (fun f : Var6 →₀ ℕ => f V) hsum; simp [hUV] at this; exact this.symm] at hf; exact hf.symm
      exact_mod_cast hfw
    · have hL0 : (toExp ab V : ℂ) * (if toExp ab - Finsupp.single V 1 + Finsupp.single U 1 = toExp cd then (1 : ℂ) else 0) = 0 := by
        by_cases hp : toExp ab V = 0; · simp [hp]
        rw [if_neg fun hL => heq ⟨(finsupp_step_iff _ _ U V (Nat.pos_of_ne_zero hp)).mp hL, Nat.pos_of_ne_zero hp⟩]; simp
      have hR0 : (toExp cd U : ℂ) * (if toExp cd - Finsupp.single U 1 + Finsupp.single V 1 = toExp ab then (1 : ℂ) else 0) = 0 := by
        by_cases hp : toExp cd U = 0; · simp [hp]
        rw [if_neg fun hR => by have hs := ((finsupp_step_iff _ _ V U (Nat.pos_of_ne_zero hp)).mp hR).symm; have := congrArg (fun f : Var6 →₀ ℕ => f V) hR; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, ↓reduceIte] at this; exact heq ⟨hs, by omega⟩]; simp
      rw [hL0, hR0, zero_mul, zero_mul]
  have hstar : ∀ b : Prop, ∀ [Decidable b], star (if b then (1 : ℂ) else 0) = if b then 1 else 0 := fun b _ => by split_ifs <;> simp
  simp_rw [hstar]; linear_combination star (X i j) * (hstep (Sum.inl i) (Sum.inl j) - hstep (Sum.inr j) (Sum.inr i))

/-- **Surjectivity and `sl₃`-equivariance of `Δ` for all `(p, q) ∈ ℕ²`** via Fischer adjointness. -/
theorem laplacianMap_surjective (p q : ℕ) : Function.Surjective (laplacianMap p q) := by
  have hinj : Function.Injective (laplacianMap p q ∘ₗ rSqMap p q) := by
    rw [injective_iff_map_eq_zero]; intro P hP
    exact (map_eq_zero_iff (rSqMap p q) (fun _ _ h => Subtype.ext (mul_left_cancel₀ rSqPoly_ne_zero (congrArg Subtype.val h)))).mp ((fischerInner_self_eq_zero _).mp (by rw [← fischerInner_laplacian_eq_rSq, show laplacianMap p q (rSqMap p q P) = 0 from hP]; simp [fischerInner]))
  intro Q; obtain ⟨P, hP⟩ := LinearMap.injective_iff_surjective.mp hinj Q; exact ⟨rSqMap p q P, hP⟩
theorem laplacianMap_equivariant (p q : ℕ) (X : SL3) (P : BiPolySub (p + 1) (q + 1)) :
    laplacianMap p q (sl3BiPolyRep (p + 1) (q + 1) X P) = sl3BiPolyRep p q X (laplacianMap p q P) :=
  fischerInner_ext fun Q => by
    change fischerInner (laplacianMap p q (gl3BiPolyOp (p + 1) (q + 1) X.val P)) Q = fischerInner (gl3BiPolyOp p q X.val (laplacianMap p q P)) Q
    rw [fischerInner_laplacian_eq_rSq, fischerInner_gl3BiPolyOp, gl3BiPolyOp_rSqMap, ← fischerInner_laplacian_eq_rSq, ← fischerInner_gl3BiPolyOp]

/-! ### 4. Harmonic Representation `SL3Harmonic p q`, Trace Splitting, & Weyl Dimension Formula -/
/-- Harmonic bihomogeneous space `V(p, q)` realizing every irreducible `sl₃(ℂ)` representation. -/
def SL3Harmonic : (p q : ℕ) → Submodule ℂ Poly6
  | 0, q => BiPolySub 0 q | p + 1, 0 => BiPolySub (p + 1) 0 | p + 1, q + 1 => BiPolySub (p + 1) (q + 1) ⊓ LinearMap.ker laplacianOp
private def sl3HarmonicSuccEquiv (p q : ℕ) : SL3Harmonic (p + 1) (q + 1) ≃ₗ[ℂ] LinearMap.ker (laplacianMap p q) :=
  { toFun := fun P => ⟨⟨P.1, P.2.1⟩, Subtype.ext P.2.2⟩, invFun := fun P => ⟨P.1.1, P.1.2, congrArg Subtype.val P.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
instance sl3Harmonic_finite (p q : ℕ) : Module.Finite ℂ (SL3Harmonic p q) := by
  cases p with | zero => exact biPolySub_finite 0 q | succ p' => cases q with | zero => exact biPolySub_finite (p' + 1) 0 | succ q' => exact Module.Finite.equiv (sl3HarmonicSuccEquiv p' q').symm
private lemma gl3Deriv_mem_harmonic (p q : ℕ) (X : SL3) {P : Poly6} (hP : P ∈ SL3Harmonic p q) : gl3Deriv X.val P ∈ SL3Harmonic p q := by
  cases p with | zero => exact gl3Deriv_mem_biPolySub X.val hP | succ p' => cases q with | zero => exact gl3Deriv_mem_biPolySub X.val hP | succ q' =>
    refine ⟨gl3Deriv_mem_biPolySub X.val hP.1, ?_⟩
    have heq : laplacianOp (gl3Deriv X.val P) = gl3Deriv X.val (laplacianOp P) := congrArg Subtype.val (laplacianMap_equivariant p' q' X ⟨P, hP.1⟩)
    change laplacianOp (gl3Deriv X.val P) = 0; rw [heq, LinearMap.mem_ker.mp hP.2, map_zero]

/-- Concrete Lie-algebra representation `sl₃(ℂ) →ₗ⁅ℂ⁆ End(SL3Harmonic p q)` for all `(p, q) ∈ ℕ²`. -/
def sl3HarmonicRep (p q : ℕ) : SL3 →ₗ⁅ℂ⁆ Module.End ℂ (SL3Harmonic p q) :=
  { toFun := fun X => LinearMap.restrict (gl3Deriv X.val).toLinearMap fun _ => gl3Deriv_mem_harmonic p q X,
    map_add' := fun X Y => LinearMap.ext fun P => Subtype.ext <| by change gl3Deriv (X.val + Y.val) P.1 = gl3Deriv X.val P.1 + gl3Deriv Y.val P.1; simp [gl3Deriv_apply, add_smul, Finset.sum_add_distrib],
    map_smul' := fun c X => LinearMap.ext fun P => Subtype.ext <| by change gl3Deriv (c • X.val) P.1 = c • gl3Deriv X.val P.1; simp [gl3Deriv_apply, smul_smul, Finset.smul_sum],
    map_lie' := fun {X Y} => LinearMap.ext fun P => Subtype.ext (gl3Deriv_lie X.val Y.val P.1) }

private lemma trace_comp_comm' {A B : Type*} [AddCommGroup A] [Module ℂ A] [Module.Finite ℂ A] [AddCommGroup B] [Module ℂ B] [Module.Finite ℂ B] (f : B →ₗ[ℂ] A) (g : A →ₗ[ℂ] B) :
    LinearMap.trace ℂ A (f ∘ₗ g) = LinearMap.trace ℂ B (g ∘ₗ f) := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.trace_comp_comm ℂ A B) f) g
private lemma trace_ker_add_of_surjective_intertwine {U W : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (φ : U →ₗ[ℂ] W) (hφ : Function.Surjective φ) (T : Module.End ℂ U) (S : Module.End ℂ W) (hTS : φ ∘ₗ T = S ∘ₗ φ) (hK : ∀ x ∈ LinearMap.ker φ, T x ∈ LinearMap.ker φ) :
    LinearMap.trace ℂ (LinearMap.ker φ) (T.restrict hK) + LinearMap.trace ℂ W S = LinearMap.trace ℂ U T := by
  obtain ⟨s, hs⟩ := φ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hφ); have hφs : ∀ w, φ (s w) = w := LinearMap.congr_fun hs
  let e : (LinearMap.ker φ × W) ≃ₗ[ℂ] U :=
    { toFun := fun p => p.1.1 + s p.2, invFun := fun u => (⟨u - s (φ u), by simp [hφs]⟩, φ u), map_add' := fun _ _ => (by simp; abel), map_smul' := fun _ _ => (by simp)
      left_inv := fun ⟨⟨k, hk⟩, w⟩ => Prod.ext (Subtype.ext (by simp [LinearMap.mem_ker.mp hk, hφs])) (by simp [LinearMap.mem_ker.mp hk, hφs]), right_inv := fun _ => (by simp) }
  let C : W →ₗ[ℂ] LinearMap.ker φ :=
    { toFun := fun w => ⟨T (s w) - s (S w), by rw [LinearMap.mem_ker, map_sub, hφs, show φ (T (s w)) = S (φ (s w)) from LinearMap.congr_fun hTS (s w), hφs, sub_self]⟩
      map_add' := fun _ _ => Subtype.ext (by simp; abel), map_smul' := fun _ _ => Subtype.ext (by simp [smul_sub]) }
  have hconj : e.symm.conj T = LinearMap.prodMap (T.restrict hK) S + ((LinearMap.inl ℂ (LinearMap.ker φ) W ∘ₗ C) ∘ₗ LinearMap.snd ℂ (LinearMap.ker φ) W) := by
    apply LinearMap.ext; rintro ⟨k, w⟩
    have hφT : φ (T (k.1 + s w)) = S w := by rw [show φ (T (k.1 + s w)) = S (φ (k.1 + s w)) from LinearMap.congr_fun hTS _, map_add, LinearMap.mem_ker.mp k.2, zero_add, hφs]
    have hstep : (e.symm.conj T) (k, w) = (⟨T (k.1 + s w) - s (φ (T (k.1 + s w))), by simp [hφs]⟩, φ (T (k.1 + s w))) := rfl
    rw [hstep]; exact Prod.ext (Subtype.ext (by change T (k.1 + s w) - s (φ (T (k.1 + s w))) = T k.1 + (T (s w) - s (S w)); rw [hφT, map_add]; abel)) (by simpa using hφT)
  have hprod : LinearMap.trace ℂ (LinearMap.ker φ × W) (LinearMap.prodMap (T.restrict hK) S) = LinearMap.trace ℂ (LinearMap.ker φ) (T.restrict hK) + LinearMap.trace ℂ W S := by rw [show LinearMap.prodMap (T.restrict hK) S = (LinearMap.inl ℂ (LinearMap.ker φ) W ∘ₗ T.restrict hK) ∘ₗ LinearMap.fst ℂ (LinearMap.ker φ) W + (LinearMap.inr ℂ (LinearMap.ker φ) W ∘ₗ S) ∘ₗ LinearMap.snd ℂ (LinearMap.ker φ) W from LinearMap.ext fun ⟨_, _⟩ => by simp, map_add, trace_comp_comm' (LinearMap.inl ℂ (LinearMap.ker φ) W ∘ₗ T.restrict hK), trace_comp_comm' (LinearMap.inr ℂ (LinearMap.ker φ) W ∘ₗ S)]; rfl
  have hoff : LinearMap.trace ℂ (LinearMap.ker φ × W) ((LinearMap.inl ℂ (LinearMap.ker φ) W ∘ₗ C) ∘ₗ LinearMap.snd ℂ (LinearMap.ker φ) W) = 0 := by rw [trace_comp_comm', show LinearMap.snd ℂ (LinearMap.ker φ) W ∘ₗ (LinearMap.inl ℂ (LinearMap.ker φ) W ∘ₗ C) = 0 from LinearMap.ext fun _ => rfl, map_zero]
  rw [← LinearMap.trace_conj' T e.symm, hconj, map_add, hprod, hoff, add_zero]
private lemma trace_eq_of_bij {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] (toF : M → N) (invF : N → M) (F : Module.End ℂ M) (G : Module.End ℂ N)
    (hadd : ∀ x y, toF (x + y) = toF x + toF y) (hsmul : ∀ (c : ℂ) x, toF (c • x) = c • toF x) (hl : ∀ x, invF (toF x) = x) (hr : ∀ y, toF (invF y) = y)
    (hFG : ∀ x, toF (F x) = G (toF x)) : LinearMap.trace ℂ M F = LinearMap.trace ℂ N G := by
  let e : M ≃ₗ[ℂ] N := ⟨⟨⟨toF, hadd⟩, hsmul⟩, invF, hl, hr⟩
  rw [← LinearMap.trace_conj' F e, show e.conj F = G from LinearMap.ext fun y => by change toF (F (invF y)) = G y; rw [hFG, hr]]
private lemma trace_harmonic_succ {p q : ℕ} (T : Module.End ℂ (BiPolySub (p + 1) (q + 1))) (S : Module.End ℂ (BiPolySub p q)) (H : Module.End ℂ (SL3Harmonic (p + 1) (q + 1)))
    (hH : ∀ x : SL3Harmonic (p + 1) (q + 1), (H x).1 = (T ⟨x.1, x.2.1⟩).1) (hTS : laplacianMap p q ∘ₗ T = S ∘ₗ laplacianMap p q) :
    LinearMap.trace ℂ (SL3Harmonic (p + 1) (q + 1)) H = LinearMap.trace ℂ (BiPolySub (p + 1) (q + 1)) T - LinearMap.trace ℂ (BiPolySub p q) S := by
  have hK : ∀ x ∈ LinearMap.ker (laplacianMap p q), T x ∈ LinearMap.ker (laplacianMap p q) := fun x hx => by
    rw [LinearMap.mem_ker, show laplacianMap p q (T x) = S (laplacianMap p q x) from LinearMap.congr_fun hTS x, LinearMap.mem_ker.mp hx, map_zero]
  have hFG : ∀ x : SL3Harmonic (p + 1) (q + 1), sl3HarmonicSuccEquiv p q (H x) = (T.restrict hK) (sl3HarmonicSuccEquiv p q x) := fun x => Subtype.ext (Subtype.ext (hH x))
  rw [trace_eq_of_bij (sl3HarmonicSuccEquiv p q) (sl3HarmonicSuccEquiv p q).symm H (T.restrict hK) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) hFG]
  linear_combination trace_ker_add_of_surjective_intertwine (laplacianMap p q) (laplacianMap_surjective p q) T S hTS hK

/-- Closed-form `suWeylDim`, `suDynkinIndex`, and `suCubicAnomaly` for `sl3Weight p q = ![p+q, q, 0]`. -/
theorem sl3Weight_formulas (p q : ℕ) :
    suWeylDim 3 (sl3Weight p q) = ((p : ℚ) + 1) * ((q : ℚ) + 1) * ((p : ℚ) + (q : ℚ) + 2) / 2 ∧
    2 * suDynkinIndex 3 (sl3Weight p q) = ((p : ℚ) + 1) * ((q : ℚ) + 1) * ((p : ℚ) + (q : ℚ) + 2) * ((p : ℚ) ^ 2 + (p : ℚ) * (q : ℚ) + (q : ℚ) ^ 2 + 3 * (p : ℚ) + 3 * (q : ℚ)) / 24 ∧
    suCubicAnomaly 3 (sl3Weight p q) = ((p : ℚ) - (q : ℚ)) * ((p : ℚ) + 2 * (q : ℚ) + 3) * (2 * (p : ℚ) + (q : ℚ) + 3) * ((p : ℚ) + 1) * ((q : ℚ) + 1) * ((p : ℚ) + (q : ℚ) + 2) / 120 := by
  have hpos : suPosPairs 3 = {(0, 1), (0, 2), (1, 2)} := by decide
  have hw0 : sl3Weight p q 0 = p + q := rfl; have hw1 : sl3Weight p q 1 = q := rfl; have hw2 : sl3Weight p q 2 = 0 := rfl
  have hdim : suWeylDim 3 (sl3Weight p q) = ((p : ℚ) + 1) * ((q : ℚ) + 1) * ((p : ℚ) + (q : ℚ) + 2) / 2 := by simp [suWeylDim, hpos, shiftedWeight, hw0, hw1, hw2]; ring
  have hcas : suCasimir 3 (sl3Weight p q) = ((p : ℚ) ^ 2 + (p : ℚ) * (q : ℚ) + (q : ℚ) ^ 2 + 3 * (p : ℚ) + 3 * (q : ℚ)) / 3 := by simp [suCasimir, centeredWeight, shiftedWeight, rhoWeight, Fin.sum_univ_three, hw0, hw1, hw2]; ring
  exact ⟨hdim, by rw [suDynkinIndex, hdim, hcas]; ring, by rw [suCubicAnomaly, hdim]; simp [centeredWeight, shiftedWeight, Fin.sum_univ_three, hw0, hw1, hw2]; ring⟩

/-- **Theorem 1 — Actual Weyl Dimension Formula for ALL `SL(3, ℂ)` Irreducibles `V(p, q)`.** -/
theorem sl3Harmonic_weyl_dimension (p q : ℕ) :
    Module.finrank ℂ (SL3Harmonic p q) = (p + 1) * (q + 1) * (p + q + 2) / 2 ∧
    (Module.finrank ℂ (SL3Harmonic p q) : ℚ) = suWeylDim 3 (sl3Weight p q) ∧
    (Module.finrank ℂ (SL3Harmonic p q) : ℚ) = weylDimFromPosRoots (posRootsA 2) [(2 * (p : ℚ) + q) / 3, (-(p : ℚ) + q) / 3, (-(p : ℚ) - 2 * q) / 3] := by
  have hbi (a b : ℕ) : (Module.finrank ℂ (BiPolySub a b) : ℂ) = ((a : ℂ) + 1) * ((a : ℂ) + 2) * ((b : ℂ) + 1) * ((b : ℂ) + 2) / 4 := by
    rw [(biPolyEquiv a b).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Nat.cast_mul, card_mon3_cast, card_mon3_cast]; ring
  have hC : (Module.finrank ℂ (SL3Harmonic p q) : ℂ) = ((p : ℂ) + 1) * ((q : ℂ) + 1) * ((p : ℂ) + (q : ℂ) + 2) / 2 := by
    cases p with | zero => change (Module.finrank ℂ (BiPolySub 0 q) : ℂ) = _; rw [hbi]; push_cast; ring | succ p' => cases q with | zero => change (Module.finrank ℂ (BiPolySub (p' + 1) 0) : ℂ) = _; rw [hbi]; push_cast; ring | succ q' =>
      have hrk := LinearMap.finrank_range_add_finrank_ker (laplacianMap p' q'); rw [LinearMap.range_eq_top.mpr (laplacianMap_surjective p' q'), finrank_top] at hrk
      have hcast : (Module.finrank ℂ (BiPolySub p' q') : ℂ) + (Module.finrank ℂ (LinearMap.ker (laplacianMap p' q')) : ℂ) = (Module.finrank ℂ (BiPolySub (p' + 1) (q' + 1)) : ℂ) := by exact_mod_cast hrk
      rw [(sl3HarmonicSuccEquiv p' q').finrank_eq]; rw [hbi, hbi] at hcast; push_cast at hcast ⊢; linear_combination hcast
  have hQ : (Module.finrank ℂ (SL3Harmonic p q) : ℚ) = ((p : ℚ) + 1) * ((q : ℚ) + 1) * ((p : ℚ) + (q : ℚ) + 2) / 2 := Rat.cast_injective (α := ℂ) (by push_cast; exact hC)
  have h2n : 2 * Module.finrank ℂ (SL3Harmonic p q) = (p + 1) * (q + 1) * (p + q + 2) := by exact_mod_cast (show (2 * Module.finrank ℂ (SL3Harmonic p q) : ℚ) = ((p + 1) * (q + 1) * (p + q + 2) : ℕ) by push_cast; linarith)
  exact ⟨by omega, by rw [hQ, (sl3Weight_formulas p q).1], by rw [hQ, weylDim_A2]⟩

/-! ### 5. Off-Cartan Chevalley Lifting & Exact Quadratic Dynkin / Cubic Anomaly Trace Bridges -/
/-- The diagonal Cartan subalgebra `𝔥 ⊂ sl₃(ℂ)`. -/
def sl3CartanSub : Submodule ℂ SL3 := { carrier := {H | ∀ i j : Fin 3, i ≠ j → H.val i j = 0}, add_mem' := fun hA hB i j hij => (by simp [hA i j hij, hB i j hij]), zero_mem' := fun _ _ _ => (by simp), smul_mem' := fun _ _ hA i j hij => (by simp [hA i j hij]) }
private def sl3Diag (d : Fin 3 → ℂ) (hd : d 0 + d 1 + d 2 = 0) : SL3 := ⟨Matrix.diagonal d, by change Matrix.trace (Matrix.diagonal d) = 0; simp [Matrix.trace_diagonal, Fin.sum_univ_three, hd]⟩
private def sl3RootMat (i j : Fin 3) (hij : i ≠ j) : SL3 := ⟨Matrix.single i j 1, by change Matrix.trace (Matrix.single i j (1 : ℂ)) = 0; simp [Matrix.trace, Matrix.single, hij.symm]⟩
private lemma sl3RootMat_isRootVec {i j : Fin 3} (hij : i ≠ j) : IsRootVecK sl3CartanSub (fun h => h.1.val i i - h.1.val j j) (sl3RootMat i j hij) := fun h => Subtype.ext <| by
  ext a b; change ((h.1.val * Matrix.single i j 1 - Matrix.single i j 1 * h.1.val : Mat3) a b) = (h.1.val i i - h.1.val j j) * Matrix.single i j 1 a b
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.single, Matrix.of_apply, Fin.sum_univ_three]
  have hd := h.2; fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals fin_cases a <;> fin_cases b <;> simp [hd 0 1 (by decide), hd 0 2 (by decide), hd 1 0 (by decide), hd 1 2 (by decide), hd 2 0 (by decide), hd 2 1 (by decide)]
private lemma sl3_zero_rootVec_mem_cartan (z : SL3) (hz : IsRootVecK sl3CartanSub 0 z) : z ∈ sl3CartanSub := by
  intro i j hij; let d : Fin 3 → ℂ := fun k => (if k = i then (1 : ℂ) else 0) + if k = j then (-1 : ℂ) else 0
  have hd : d 0 + d 1 + d 2 = 0 := by simpa [Fin.sum_univ_three] using (show ∑ k : Fin 3, d k = 0 by simp [d, Finset.sum_add_distrib])
  have hbr := congrArg (fun M : SL3 => M.val i j) (hz ⟨sl3Diag d hd, fun a b hab => by simp [sl3Diag, Matrix.diagonal, hab]⟩)
  simp only [SpecialLinear.sl_bracket, sl3Diag, Pi.zero_apply, zero_smul, ZeroMemClass.coe_zero, Matrix.zero_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at hbr
  have hdd : d i - d j = 2 := by simp [d, hij, hij.symm]; norm_num
  exact (mul_eq_zero.mp (show (2 : ℂ) * z.val i j = 0 by linear_combination hbr - z.val i j * hdd)).resolve_left two_ne_zero
private def sl3WeightSpace (α : sl3CartanSub → ℂ) : Submodule ℂ SL3 :=
  { carrier := {x | IsRootVecK sl3CartanSub α x}, add_mem' := fun hx hy h => (by rw [lie_add, hx h, hy h, smul_add]), zero_mem' := fun h => (by rw [lie_zero, smul_zero]), smul_mem' := fun _ _ hx h => (by rw [lie_smul, hx h, smul_comm]) }
private lemma sl3_weightSpace_iSup_eq_top : (⨆ α : sl3CartanSub → ℂ, sl3WeightSpace α) = ⊤ := by
  rw [eq_top_iff]; intro X _
  have htr : X.val 0 0 + X.val 1 1 + X.val 2 2 = 0 := by simpa [Matrix.traceLinearMap, Matrix.trace, Fin.sum_univ_three] using LinearMap.mem_ker.mp X.2
  have hdec : X = sl3Diag (fun i => X.val i i) htr + X.val 0 1 • sl3RootMat 0 1 (by decide) + X.val 0 2 • sl3RootMat 0 2 (by decide) + X.val 1 0 • sl3RootMat 1 0 (by decide) + X.val 1 2 • sl3RootMat 1 2 (by decide) + X.val 2 0 • sl3RootMat 2 0 (by decide) + X.val 2 1 • sl3RootMat 2 1 (by decide) :=
    Subtype.ext <| by ext a b; fin_cases a <;> fin_cases b <;> simp [sl3Diag, sl3RootMat, Matrix.diagonal, Matrix.single]
  have hH : sl3Diag (fun i => X.val i i) htr ∈ sl3WeightSpace 0 := fun h => Subtype.ext <| by
    ext a b; simp only [SpecialLinear.sl_bracket, sl3Diag, Pi.zero_apply, zero_smul, ZeroMemClass.coe_zero, Matrix.zero_apply, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]; by_cases hab : a = b; · subst hab; ring
    · simp [h.2 a b hab]
  have hR {i j : Fin 3} (hij : i ≠ j) : X.val i j • sl3RootMat i j hij ∈ ⨆ α, sl3WeightSpace α := Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem _ (sl3RootMat_isRootVec hij))
  rw [hdec]; exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_iSup_of_mem 0 hH) (hR (by decide))) (hR (by decide))) (hR (by decide))) (hR (by decide))) (hR (by decide))) (hR (by decide))

/-- **Chevalley Bilinear and Cubic Restriction on `sl₃(ℂ)`.** -/
theorem sl3_invSym2_eq_zero_of_cartan (B : SL3 →ₗ[ℂ] SL3 →ₗ[ℂ] ℂ) (hsym : ∀ X Y : SL3, B X Y = B Y X)
    (hinv : ∀ W X Y : SL3, B ⁅W, X⁆ Y + B X ⁅W, Y⁆ = 0) (hH : ∀ H ∈ sl3CartanSub, B H H = 0) : ∀ X Y : SL3, B X Y = 0 := by
  have hH2 : ∀ H₁ ∈ sl3CartanSub, ∀ H₂ ∈ sl3CartanSub, B H₁ H₂ = 0 := fun H₁ h₁ H₂ h₂ => by
    have hp : B (H₁ + H₂) (H₁ + H₂) = B H₁ H₁ + 2 * B H₁ H₂ + B H₂ H₂ := by simp only [map_add, LinearMap.add_apply, hsym H₂ H₁]; ring
    rw [hH _ (sl3CartanSub.add_mem h₁ h₂), hH H₁ h₁, hH H₂ h₂] at hp; exact (mul_eq_zero.mp (by linear_combination -hp : (2 : ℂ) * B H₁ H₂ = 0)).resolve_left two_ne_zero
  have hwt : ∀ {α β : sl3CartanSub → ℂ} {u v : SL3}, IsRootVecK sl3CartanSub α u → IsRootVecK sl3CartanSub β v → B u v = 0 := fun {α β u v} hu hv => by
    by_cases hab : α + β ≠ 0
    · obtain ⟨h, hh⟩ : ∃ h : sl3CartanSub, (α + β) h ≠ 0 := by by_contra! hall; exact hab (funext hall)
      have hi := hinv h.1 u v; rw [hu h, hv h, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at hi
      exact (mul_eq_zero.mp (show (α + β) h * B u v = 0 by simp only [Pi.add_apply]; linear_combination hi)).resolve_left hh
    · push Not at hab; by_cases hα : α = 0
      · subst hα; rw [show β = 0 by simpa using hab] at hv; exact hH2 u (sl3_zero_rootVec_mem_cartan u hu) v (sl3_zero_rootVec_mem_cartan v hv)
      · obtain ⟨h, hh⟩ : ∃ h : sl3CartanSub, α h ≠ 0 := by by_contra! hall; exact hα (funext hall)
        have hβ : β = -α := eq_neg_of_add_eq_zero_right hab; have hvu : ⁅v, u⁆ ∈ sl3CartanSub := sl3_zero_rootVec_mem_cartan _ (by have hbr := hv.bracket hu; rwa [hβ, neg_add_cancel] at hbr)
        have hi := hinv v h.1 u; rw [show ⁅v, h.1⁆ = α h • v by rw [← lie_skew, hv h, hβ, Pi.neg_apply, neg_smul, neg_neg], map_smul, LinearMap.smul_apply, smul_eq_mul, hH2 h.1 h.2 ⁅v, u⁆ hvu, add_zero, hsym v u] at hi; exact (mul_eq_zero.mp hi).resolve_left hh
  intro X Y; exact LinearMap.mem_ker.mp ((sl3_weightSpace_iSup_eq_top ▸ iSup_le fun _ _ hu => LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp ((sl3_weightSpace_iSup_eq_top ▸ iSup_le fun _ _ hv => LinearMap.mem_ker.mpr (hwt hu hv) : ⊤ ≤ LinearMap.ker (B _)) trivial)) : ⊤ ≤ LinearMap.ker (B.flip Y)) trivial)
theorem sl3_invSym3_eq_zero_of_cartan (T : InvSym3FormK ℂ SL3) (hH : ∀ H ∈ sl3CartanSub, T H H H = 0) : ∀ X Y Z : SL3, T X Y Z = 0 :=
  (chevalley_cubic_restriction_injective_field sl3CartanSub sl3WeightSpace sl3_zero_rootVec_mem_cartan (fun _ _ hx => hx) sl3_weightSpace_iSup_eq_top T).mp hH

private lemma sl3BiPolyRep_cartan_monSub (p q : ℕ) {H : SL3} (hH : H ∈ sl3CartanSub) (ab : Mon3 p × Mon3 q) :
    sl3BiPolyRep p q H (monSub ab) = (∑ i : Fin 3, H.val i i * (((ab.1.1 i).1 : ℂ) - ((ab.2.1 i).1 : ℂ))) • monSub ab := by
  apply Subtype.ext; change gl3Deriv H.val (pMon (toExp ab)) = _; rw [gl3Deriv_apply]
  have hd (i : Fin 3) : ∑ j : Fin 3, H.val i j • (vX (Sum.inl i) * pD (Sum.inl j) (pMon (toExp ab)) - vX (Sum.inr j) * pD (Sum.inr i) (pMon (toExp ab))) = (H.val i i * (((ab.1.1 i).1 : ℂ) - ((ab.2.1 i).1 : ℂ))) • pMon (toExp ab) := by
    rw [Finset.sum_eq_single i (fun j _ hji => by rw [hH i j hji.symm, zero_smul]) (fun h => absurd (Finset.mem_univ _) h), X_mul_pderiv_monomial, X_mul_pderiv_monomial]
    have hsub (v : Var6) : (toExp ab v : ℂ) • pMon (toExp ab - Finsupp.single v 1 + Finsupp.single v 1) = (toExp ab v : ℂ) • pMon (toExp ab) := by
      by_cases h0 : toExp ab v = 0; · simp [h0]
      congr 2; ext w; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]; by_cases hw : v = w <;> (simp_all; try omega)
    rw [hsub (Sum.inl i), hsub (Sum.inr i), toExp_inl, toExp_inr, ← sub_smul, smul_smul]
  simp_rw [hd, ← Finset.sum_smul]; rfl
private lemma trace_biPolySub_diag {p q : ℕ} (F : Module.End ℂ (BiPolySub p q)) (lam : Mon3 p × Mon3 q → ℂ) (hF : ∀ ab, F (monSub ab) = lam ab • monSub ab) :
    LinearMap.trace ℂ (BiPolySub p q) F = ∑ ab : Mon3 p × Mon3 q, lam ab := by
  rw [← LinearMap.trace_conj' F (biPolyEquiv p q), LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Mon3 p × Mon3 q)), Matrix.trace]
  refine Finset.sum_congr rfl fun ab _ => ?_
  have hs : (biPolyEquiv p q).symm (Pi.single ab (1 : ℂ)) = monSub ab := (biPolyEquiv p q).injective <| by rw [LinearEquiv.apply_symm_apply]; ext cd; rw [biPolyEquiv_monSub, Pi.single_apply]; by_cases h : ab = cd <;> simp [h, eq_comm]
  change (biPolyEquiv p q (F ((biPolyEquiv p q).symm (Pi.single ab (1 : ℂ))))) ab = lam ab; rw [hs, hF, map_smul, Pi.smul_apply, biPolyEquiv_monSub, if_pos rfl, smul_eq_mul, mul_one]
private lemma prod_sum_sub_pows {α β : Type*} [Fintype α] [Fintype β] (f : α → ℂ) (g : β → ℂ) (hf : ∑ a, f a = 0) (hg : ∑ b, g b = 0) :
    (∑ ab : α × β, (f ab.1 - g ab.2) ^ 2 = (Fintype.card β : ℂ) * ∑ a, f a ^ 2 + (Fintype.card α : ℂ) * ∑ b, g b ^ 2) ∧
    (∑ ab : α × β, (f ab.1 - g ab.2) ^ 3 = (Fintype.card β : ℂ) * ∑ a, f a ^ 3 - (Fintype.card α : ℂ) * ∑ b, g b ^ 3) :=
  ⟨by simp_rw [show ∀ u v : ℂ, (u - v) ^ 2 = u ^ 2 + (-2) * (u * v) + v ^ 2 by intros; ring, Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, hf, hg]; ring,
   by simp_rw [show ∀ u v : ℂ, (u - v) ^ 3 = u ^ 3 + (-3) * (u ^ 2 * v) + 3 * (u * v ^ 2) + (-1) * v ^ 3 by intros; ring, Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, hf, hg]; ring⟩
private lemma sl3BiPolyRep_cartan_traces (p q : ℕ) {H : SL3} (hH : H ∈ sl3CartanSub) :
    LinearMap.trace ℂ (BiPolySub p q) (sl3BiPolyRep p q H * sl3BiPolyRep p q H) = (((p : ℂ) + 1) * ((p : ℂ) + 2) * ((q : ℂ) + 1) * ((q : ℂ) + 2) * ((p : ℂ) * ((p : ℂ) + 3) + (q : ℂ) * ((q : ℂ) + 3)) / 48) * Matrix.trace (H.val * H.val) ∧
    repSymCubicTraceK ℂ (sl3BiPolyRep p q) H H H = (((p : ℂ) + 1) * ((p : ℂ) + 2) * ((q : ℂ) + 1) * ((q : ℂ) + 2) * ((p : ℂ) * ((p : ℂ) + 3) * (2 * (p : ℂ) + 3) - (q : ℂ) * ((q : ℂ) + 3) * (2 * (q : ℂ) + 3)) / 240) * repSymCubicTraceK ℂ (slFundRep 3) H H H := by
  have htr0 : (fun i => H.val i i) 0 + (fun i => H.val i i) 1 + (fun i => H.val i i) 2 = 0 := by simpa [Matrix.traceLinearMap, Matrix.trace, Fin.sum_univ_three] using LinearMap.mem_ker.mp H.2
  obtain ⟨hlp, hqp, hcp⟩ := sum_mon3_cartan_evals p (h := fun i => H.val i i) htr0; obtain ⟨hlq, hqq, hcq⟩ := sum_mon3_cartan_evals q (h := fun i => H.val i i) htr0
  let f (a : Mon3 p) : ℂ := ∑ i : Fin 3, H.val i i * ((a.1 i).1 : ℂ); let g (b : Mon3 q) : ℂ := ∑ i : Fin 3, H.val i i * ((b.1 i).1 : ℂ)
  have hev (ab : Mon3 p × Mon3 q) : ∑ i : Fin 3, H.val i i * (((ab.1.1 i).1 : ℂ) - ((ab.2.1 i).1 : ℂ)) = f ab.1 - g ab.2 := by simp only [f, g, mul_sub, Finset.sum_sub_distrib]
  obtain ⟨hps, hpc⟩ := prod_sum_sub_pows f g hlp hlq
  exact ⟨by have hsq : Matrix.trace (H.val * H.val) = H.val 0 0 ^ 2 + H.val 1 1 ^ 2 + H.val 2 2 ^ 2 := by simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three, hH 0 1 (by decide), hH 0 2 (by decide), hH 1 0 (by decide), hH 1 2 (by decide), hH 2 0 (by decide), hH 2 1 (by decide)]; ring
            rw [trace_biPolySub_diag _ (fun ab => (f ab.1 - g ab.2) ^ 2) fun ab => by change sl3BiPolyRep p q H (sl3BiPolyRep p q H (monSub ab)) = _; rw [sl3BiPolyRep_cartan_monSub p q hH, hev, map_smul, sl3BiPolyRep_cartan_monSub p q hH, hev, smul_smul, sq], hps, hqp, hqq, card_mon3_cast, card_mon3_cast, hsq]; ring,
    by have hcb : repSymCubicTraceK ℂ (slFundRep 3) H H H = 2 * (H.val 0 0 ^ 3 + H.val 1 1 ^ 3 + H.val 2 2 ^ 3) := by rw [slFundRep_cubicTrace_eq]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three, hH 0 1 (by decide), hH 0 2 (by decide), hH 1 0 (by decide), hH 1 2 (by decide), hH 2 0 (by decide), hH 2 1 (by decide)]; ring
       rw [repSymCubicTraceK_diag, trace_biPolySub_diag _ (fun ab => (f ab.1 - g ab.2) ^ 3) fun ab => by change (sl3BiPolyRep p q H * sl3BiPolyRep p q H * sl3BiPolyRep p q H) (monSub ab) = _; simp only [Module.End.mul_apply, sl3BiPolyRep_cartan_monSub p q hH, hev, map_smul, smul_smul, pow_three, mul_assoc], hpc, hcp, hcq, card_mon3_cast, card_mon3_cast, hcb]; ring⟩

private lemma trace_comm_add {M : Type*} [AddCommGroup M] [Module ℂ M] (w a b : Module.End ℂ M) : LinearMap.trace ℂ M ((w * a - a * w) * b + a * (w * b - b * w)) = 0 := by
  rw [show (w * a - a * w) * b + a * (w * b - b * w) = w * (a * b) - (a * b) * w by simp only [sub_mul, mul_sub, mul_assoc]; abel, map_sub, LinearMap.trace_mul_comm, sub_self]
/-- **Theorem 2 — Exact Off-Cartan Quadratic Dynkin Trace Bridge for ALL `V(p, q)` and ALL `X, Y ∈ sl₃(ℂ)`.** -/
theorem sl3Harmonic_quadTrace_eq_dynkin (p q : ℕ) (X Y : SL3) :
    LinearMap.trace ℂ (SL3Harmonic p q) (sl3HarmonicRep p q X * sl3HarmonicRep p q Y) = 2 * (suDynkinIndex 3 (sl3Weight p q) : ℂ) * Matrix.trace (X.val * Y.val) := by
  let c : ℂ := 2 * (suDynkinIndex 3 (sl3Weight p q) : ℂ); have hca : ∀ A C : SL3, (A + C).val = A.val + C.val := fun _ _ => rfl
  let B : SL3 →ₗ[ℂ] SL3 →ₗ[ℂ] ℂ :=
    { toFun := fun A => { toFun := fun C => LinearMap.trace ℂ (SL3Harmonic p q) (sl3HarmonicRep p q A * sl3HarmonicRep p q C) - c * Matrix.trace (A.val * C.val), map_add' := fun _ _ => (by simp only [map_add, mul_add, hca, Matrix.trace_add]; ring), map_smul' := fun _ _ => (by simp only [map_smul, Algebra.mul_smul_comm, SetLike.val_smul, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply]; ring) },
      map_add' := fun _ _ => LinearMap.ext fun _ => (by simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_mul, hca, Matrix.trace_add]; ring), map_smul' := fun _ _ => LinearMap.ext fun _ => (by simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, Algebra.smul_mul_assoc, SetLike.val_smul, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply]; ring) }
  suffices h0 : B X Y = 0 from sub_eq_zero.mp h0
  refine sl3_invSym2_eq_zero_of_cartan B (fun A C => by change LinearMap.trace ℂ _ (sl3HarmonicRep p q A * sl3HarmonicRep p q C) - c * Matrix.trace (A.val * C.val) = _; rw [LinearMap.trace_mul_comm, Matrix.trace_mul_comm]; rfl)
    (fun W A C => by
      change (LinearMap.trace ℂ _ (sl3HarmonicRep p q ⁅W, A⁆ * sl3HarmonicRep p q C) - c * Matrix.trace (⁅W, A⁆.val * C.val)) + (LinearMap.trace ℂ _ (sl3HarmonicRep p q A * sl3HarmonicRep p q ⁅W, C⁆) - c * Matrix.trace (A.val * ⁅W, C⁆.val)) = 0
      simp only [LieHom.map_lie, LieRing.of_associative_ring_bracket, SpecialLinear.sl_bracket]
      have h1 := trace_comm_add (sl3HarmonicRep p q W) (sl3HarmonicRep p q A) (sl3HarmonicRep p q C)
      have h2 : Matrix.trace ((W.val * A.val - A.val * W.val) * C.val + A.val * (W.val * C.val - C.val * W.val)) = 0 := by rw [show (W.val * A.val - A.val * W.val) * C.val + A.val * (W.val * C.val - C.val * W.val) = W.val * (A.val * C.val) - (A.val * C.val) * W.val by simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
      rw [map_add] at h1; rw [Matrix.trace_add] at h2; linear_combination h1 - c * h2) (fun H hH => ?_) X Y
  change LinearMap.trace ℂ (SL3Harmonic p q) (sl3HarmonicRep p q H * sl3HarmonicRep p q H) - c * Matrix.trace (H.val * H.val) = 0
  rw [show c = ((p : ℂ) + 1) * ((q : ℂ) + 1) * ((p : ℂ) + (q : ℂ) + 2) * ((p : ℂ) ^ 2 + (p : ℂ) * (q : ℂ) + (q : ℂ) ^ 2 + 3 * (p : ℂ) + 3 * (q : ℂ)) / 24 by have hC := congrArg (Rat.cast (K := ℂ)) (sl3Weight_formulas p q).2.1; push_cast at hC; exact hC]
  cases p with | zero => rw [show LinearMap.trace ℂ (SL3Harmonic 0 q) (sl3HarmonicRep 0 q H * sl3HarmonicRep 0 q H) = LinearMap.trace ℂ (BiPolySub 0 q) (sl3BiPolyRep 0 q H * sl3BiPolyRep 0 q H) from rfl, (sl3BiPolyRep_cartan_traces 0 q hH).1]; push_cast; ring | succ p' => cases q with | zero => rw [show LinearMap.trace ℂ (SL3Harmonic (p' + 1) 0) (sl3HarmonicRep (p' + 1) 0 H * sl3HarmonicRep (p' + 1) 0 H) = LinearMap.trace ℂ (BiPolySub (p' + 1) 0) (sl3BiPolyRep (p' + 1) 0 H * sl3BiPolyRep (p' + 1) 0 H) from rfl, (sl3BiPolyRep_cartan_traces (p' + 1) 0 hH).1]; push_cast; ring | succ q' => rw [trace_harmonic_succ (sl3BiPolyRep (p' + 1) (q' + 1) H * sl3BiPolyRep (p' + 1) (q' + 1) H) (sl3BiPolyRep p' q' H * sl3BiPolyRep p' q' H) _ (fun _ => rfl) (LinearMap.ext fun P => by simp [laplacianMap_equivariant]), (sl3BiPolyRep_cartan_traces (p' + 1) (q' + 1) hH).1, (sl3BiPolyRep_cartan_traces p' q' hH).1]; push_cast; ring

/-- **Theorem 3 — Exact Off-Cartan Cubic Anomaly Trace Bridge for ALL `V(p, q)` and ALL `X, Y, Z ∈ sl₃(ℂ)`.** -/
theorem sl3Harmonic_cubicTrace_eq_anomaly (p q : ℕ) (X Y Z : SL3) :
    repSymCubicTraceK ℂ (sl3HarmonicRep p q) X Y Z = (suCubicAnomaly 3 (sl3Weight p q) : ℂ) * repSymCubicTraceK ℂ (slFundRep 3) X Y Z := by
  let c : ℂ := (suCubicAnomaly 3 (sl3Weight p q) : ℂ); let F₁ := repSymCubicFormK ℂ (sl3HarmonicRep p q); let F₂ := repSymCubicFormK ℂ (slFundRep 3)
  let T : InvSym3FormK ℂ SL3 := { toFun := F₁.toFun - c • F₂.toFun, symm12 := fun A B C => (by simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, F₁.symm12, F₂.symm12]), symm23 := fun A B C => (by simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, F₁.symm23, F₂.symm23]), lie_inv := fun W A B C => (by simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; linear_combination F₁.lie_inv W A B C - c * F₂.lie_inv W A B C) }
  suffices h0 : T X Y Z = 0 from sub_eq_zero.mp h0
  refine sl3_invSym3_eq_zero_of_cartan T (fun H hH => ?_) X Y Z
  change repSymCubicTraceK ℂ (sl3HarmonicRep p q) H H H - c * repSymCubicTraceK ℂ (slFundRep 3) H H H = 0
  rw [show c = ((p : ℂ) - (q : ℂ)) * ((p : ℂ) + 2 * (q : ℂ) + 3) * (2 * (p : ℂ) + (q : ℂ) + 3) * ((p : ℂ) + 1) * ((q : ℂ) + 1) * ((p : ℂ) + (q : ℂ) + 2) / 120 by have hC := congrArg (Rat.cast (K := ℂ)) (sl3Weight_formulas p q).2.2; push_cast at hC; exact hC]
  cases p with | zero => rw [show repSymCubicTraceK ℂ (sl3HarmonicRep 0 q) H H H = repSymCubicTraceK ℂ (sl3BiPolyRep 0 q) H H H from rfl, (sl3BiPolyRep_cartan_traces 0 q hH).2]; push_cast; ring | succ p' => cases q with | zero => rw [show repSymCubicTraceK ℂ (sl3HarmonicRep (p' + 1) 0) H H H = repSymCubicTraceK ℂ (sl3BiPolyRep (p' + 1) 0) H H H from rfl, (sl3BiPolyRep_cartan_traces (p' + 1) 0 hH).2]; push_cast; ring | succ q' => rw [show repSymCubicTraceK ℂ (sl3HarmonicRep (p' + 1) (q' + 1)) H H H = repSymCubicTraceK ℂ (sl3BiPolyRep (p' + 1) (q' + 1)) H H H - repSymCubicTraceK ℂ (sl3BiPolyRep p' q') H H H from trace_harmonic_succ _ _ _ (fun _ => rfl) (LinearMap.ext fun P => by simp [laplacianMap_equivariant]), (sl3BiPolyRep_cartan_traces (p' + 1) (q' + 1) hH).2, (sl3BiPolyRep_cartan_traces p' q' hH).2]; push_cast; ring

/-! ### 6. Actual Weyl Character Formula & Unified Master Theorem -/
private def compHomog3 (p : ℕ) (x₀ x₁ x₂ : ℂ) : ℂ := ∑ a : Mon3 p, x₀ ^ (a.1 0).1 * x₁ ^ (a.1 1).1 * x₂ ^ (a.1 2).1
private lemma compHomog3_cyc (k : ℕ) (u v w : ℂ) : compHomog3 k v w u = compHomog3 k u v w := by
  let cyc : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩
  exact (Equiv.sum_comp (mon3Perm (p := k) cyc) (fun a => v ^ (a.1 0).1 * w ^ (a.1 1).1 * u ^ (a.1 2).1)).symm.trans (Finset.sum_congr rfl fun a _ => by simp only [mon3Perm, cyc, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)
private lemma compHomog3_sub_shift (p : ℕ) (x₀ x₁ x₂ : ℂ) : compHomog3 (p + 1) x₀ x₁ x₂ - x₀ * compHomog3 p x₀ x₁ x₂ = ∑ j ∈ Finset.range (p + 2), x₁ ^ j * x₂ ^ (p + 1 - j) := by
  have hsp (k : ℕ) : compHomog3 k x₀ x₁ x₂ = ∑ m ∈ Finset.range (k + 1), x₀ ^ m * ∑ j ∈ Finset.range (k + 1 - m), x₁ ^ j * x₂ ^ (k - m - j) := by
    unfold compHomog3; rw [← Equiv.sum_comp (mon3Equiv k).symm, Fintype.sum_sigma]
    have h1 (m : Fin (k + 1)) : ∑ j : Fin (k + 1 - m.1), x₀ ^ (((mon3Equiv k).symm ⟨m, j⟩).1 0).1 * x₁ ^ (((mon3Equiv k).symm ⟨m, j⟩).1 1).1 * x₂ ^ (((mon3Equiv k).symm ⟨m, j⟩).1 2).1 = x₀ ^ m.1 * ∑ j ∈ Finset.range (k + 1 - m.1), x₁ ^ j * x₂ ^ (k - m.1 - j) := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun j _ => by simp [mon3Equiv]; ring
    simp_rw [h1]; exact Fin.sum_univ_eq_sum_range (fun m => x₀ ^ m * ∑ j ∈ Finset.range (k + 1 - m), x₁ ^ j * x₂ ^ (k - m - j)) (k + 1)
  rw [hsp (p + 1), hsp p, Finset.sum_range_succ', pow_zero, one_mul, Finset.mul_sum]; simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, pow_succ', mul_assoc]; ring
private lemma vandermonde_mul_compHomog3 (p : ℕ) (x₀ x₁ x₂ : ℂ) :
    (x₀ - x₁) * (x₀ - x₂) * (x₁ - x₂) * compHomog3 p x₀ x₁ x₂ = x₀ ^ (p + 2) * (x₁ - x₂) + x₁ ^ (p + 2) * (x₂ - x₀) + x₂ ^ (p + 2) * (x₀ - x₁) := by
  induction p with
  | zero => rw [show compHomog3 0 x₀ x₁ x₂ = 1 by unfold compHomog3; rw [← Equiv.sum_comp (mon3Equiv 0).symm, Fintype.sum_sigma]; simp [mon3Equiv]]; ring
  | succ p ih =>
    have hgeom : (x₁ - x₂) * ∑ j ∈ Finset.range (p + 2), x₁ ^ j * x₂ ^ (p + 1 - j) = x₁ ^ (p + 2) - x₂ ^ (p + 2) := by simpa [mul_comm] using geom_sum₂_mul x₁ x₂ (p + 2)
    rw [show compHomog3 (p + 1) x₀ x₁ x₂ = x₀ * compHomog3 p x₀ x₁ x₂ + ∑ j ∈ Finset.range (p + 2), x₁ ^ j * x₂ ^ (p + 1 - j) by linear_combination compHomog3_sub_shift p x₀ x₁ x₂, mul_add]
    linear_combination x₀ * ih + (x₀ - x₁) * (x₀ - x₂) * hgeom
private def torusEig (x : Fin 3 → ℂ) (m : Var6 →₀ ℕ) : ℂ := (x 0 ^ m (Sum.inl 0) * x 1 ^ m (Sum.inl 1) * x 2 ^ m (Sum.inl 2)) * ((x 1 * x 2) ^ m (Sum.inr 0) * (x 2 * x 0) ^ m (Sum.inr 1) * (x 0 * x 1) ^ m (Sum.inr 2))
private lemma torusEig_step (x : Fin 3 → ℂ) (hx : x 0 * x 1 * x 2 = 1) (m : Var6 →₀ ℕ) (i : Fin 3) :
    torusEig x (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 + m) = torusEig x m := by
  unfold torusEig; fin_cases i <;> simp [pow_add] <;> linear_combination (x 0 ^ m (Sum.inl 0) * x 1 ^ m (Sum.inl 1) * x 2 ^ m (Sum.inl 2) * ((x 1 * x 2) ^ m (Sum.inr 0) * (x 2 * x 0) ^ m (Sum.inr 1) * (x 0 * x 1) ^ m (Sum.inr 2))) * hx

/-- Diagonal torus operator on `BiPolySub p q` and `SL3Harmonic p q` for `diag(x₀, x₁, x₂) ∈ SL(3, ℂ)`. -/
def biPolyTorusOp (p q : ℕ) (x : Fin 3 → ℂ) : Module.End ℂ (BiPolySub p q) :=
  (biPolyEquiv p q).symm.toLinearMap ∘ₗ { toFun := fun f ab => torusEig x (toExp ab) * f ab, map_add' := fun _ _ => funext fun _ => mul_add _ _ _, map_smul' := fun _ _ => funext fun _ => (by simp; ring) } ∘ₗ (biPolyEquiv p q).toLinearMap
private lemma biPolyTorusOp_monSub (p q : ℕ) (x : Fin 3 → ℂ) (ab : Mon3 p × Mon3 q) : biPolyTorusOp p q x (monSub ab) = torusEig x (toExp ab) • monSub ab :=
  (biPolyEquiv p q).injective <| by ext cd; simp only [biPolyTorusOp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, LinearMap.coe_mk, AddHom.coe_mk, map_smul, Pi.smul_apply, smul_eq_mul, biPolyEquiv_monSub]; by_cases h : ab = cd <;> simp [h]
private lemma laplacianMap_biPolyTorusOp (p q : ℕ) (x : Fin 3 → ℂ) (hx : x 0 * x 1 * x 2 = 1) : laplacianMap p q ∘ₗ biPolyTorusOp (p + 1) (q + 1) x = biPolyTorusOp p q x ∘ₗ laplacianMap p q := by
  apply LinearMap.ext; intro P; rw [biPolySub_eq_sum P, map_sum, map_sum]; refine Finset.sum_congr rfl fun ab _ => ?_; rw [map_smul, map_smul]; congr 1
  change laplacianMap p q (biPolyTorusOp (p + 1) (q + 1) x (monSub ab)) = biPolyTorusOp p q x (laplacianMap p q (monSub ab))
  rw [biPolyTorusOp_monSub, map_smul]; apply (biPolyEquiv p q).injective; ext cd
  simp only [biPolyTorusOp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, LinearMap.coe_mk, AddHom.coe_mk, map_smul, Pi.smul_apply, smul_eq_mul]
  change torusEig x (toExp ab) * MvPolynomial.coeff (toExp cd) (laplacianOp (pMon (toExp ab))) = torusEig x (toExp cd) * MvPolynomial.coeff (toExp cd) (laplacianOp (pMon (toExp ab)))
  rw [laplacianOp_monomial, MvPolynomial.coeff_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
  by_cases h0 : toExp ab (Sum.inl i) = 0 ∨ toExp ab (Sum.inr i) = 0; · rcases h0 with h | h <;> simp [h]
  push Not at h0; by_cases heq : toExp ab - Finsupp.single (Sum.inr i) 1 - Finsupp.single (Sum.inl i) 1 = toExp cd
  · rw [if_pos heq, mul_one]; congr 1; rw [(finsupp_sub2_iff _ _ i h0.1 h0.2).mp heq]; exact torusEig_step x hx (toExp cd) i
  · rw [if_neg heq]; simp
def sl3HarmonicTorusOp : (p q : ℕ) → (x : Fin 3 → ℂ) → x 0 * x 1 * x 2 = 1 → Module.End ℂ (SL3Harmonic p q)
  | 0, q, x, _ => biPolyTorusOp 0 q x | p + 1, 0, x, _ => biPolyTorusOp (p + 1) 0 x
  | p + 1, q + 1, x, hx => (sl3HarmonicSuccEquiv p q).symm.conj (LinearMap.restrict (biPolyTorusOp (p + 1) (q + 1) x) fun P hP => by change (laplacianMap p q ∘ₗ biPolyTorusOp (p + 1) (q + 1) x) P = 0; rw [laplacianMap_biPolyTorusOp p q x hx]; simp [LinearMap.mem_ker.mp hP])

/-- **Theorem 4 — Actual Weyl Character Formula for ALL `SL(3, ℂ)` Irreducibles `V(p, q)`.** -/
theorem sl3Harmonic_weyl_character (p q : ℕ) (x : Fin 3 → ℂ) (hx : x 0 * x 1 * x 2 = 1) :
    (x 0 - x 1) * (x 0 - x 2) * (x 1 - x 2) * LinearMap.trace ℂ (SL3Harmonic p q) (sl3HarmonicTorusOp p q x hx) =
      x 0 ^ (p + q + 2) * (x 1 ^ (q + 1) - x 2 ^ (q + 1)) + x 1 ^ (p + q + 2) * (x 2 ^ (q + 1) - x 0 ^ (q + 1)) + x 2 ^ (p + q + 2) * (x 0 ^ (q + 1) - x 1 ^ (q + 1)) := by
  have hbi (a b : ℕ) : LinearMap.trace ℂ (BiPolySub a b) (biPolyTorusOp a b x) = compHomog3 a (x 0) (x 1) (x 2) * compHomog3 b (x 1 * x 2) (x 2 * x 0) (x 0 * x 1) := by
    rw [trace_biPolySub_diag _ (fun ab => torusEig x (toExp ab)) (biPolyTorusOp_monSub a b x), Fintype.sum_prod_type]; simp only [torusEig, toExp_inl, toExp_inr, compHomog3, ← Finset.mul_sum, ← Finset.sum_mul]
  have h0 (u v w : ℂ) : compHomog3 0 u v w = 1 := by unfold compHomog3; rw [← Equiv.sum_comp (mon3Equiv 0).symm, Fintype.sum_sigma]; simp [mon3Equiv]
  cases p with
  | zero =>
    change (x 0 - x 1) * (x 0 - x 2) * (x 1 - x 2) * LinearMap.trace ℂ (BiPolySub 0 q) (biPolyTorusOp 0 q x) = _; rw [hbi, h0, one_mul]
    have hdual := vandermonde_mul_compHomog3 q (x 1 * x 2) (x 2 * x 0) (x 0 * x 1); rw [show (x 1 * x 2 - x 2 * x 0) * (x 1 * x 2 - x 0 * x 1) * (x 2 * x 0 - x 0 * x 1) = -(x 0 - x 1) * (x 0 - x 2) * (x 1 - x 2) by linear_combination -(x 0 - x 1) * (x 0 - x 2) * (x 1 - x 2) * hx] at hdual
    have hp (a b c : ℂ) (habc : a * b * c = 1) : (b * c) ^ (q + 2) * (c * a - a * b) = b ^ (q + 1) * c ^ (q + 2) - b ^ (q + 2) * c ^ (q + 1) := by rw [pow_succ, show (b * c) ^ (q + 1) * (b * c) * (c * a - a * b) = (a * b * c) * ((b * c) ^ (q + 1) * (c - b)) by ring, habc, one_mul, mul_pow]; ring
    rw [hp (x 0) (x 1) (x 2) hx, hp (x 1) (x 2) (x 0) (by linear_combination hx), hp (x 2) (x 0) (x 1) (by linear_combination hx)] at hdual; linear_combination -hdual
  | succ p' => cases q with | zero => change (x 0 - x 1) * (x 0 - x 2) * (x 1 - x 2) * LinearMap.trace ℂ (BiPolySub (p' + 1) 0) (biPolyTorusOp (p' + 1) 0 x) = _; rw [hbi, h0, mul_one, vandermonde_mul_compHomog3]; ring | succ q' =>
    rw [trace_harmonic_succ (biPolyTorusOp (p' + 1) (q' + 1) x) (biPolyTorusOp p' q' x) _ (fun _ => rfl) (laplacianMap_biPolyTorusOp p' q' x hx), hbi, hbi, mul_sub, ← mul_assoc, vandermonde_mul_compHomog3 (p' + 1), ← mul_assoc, vandermonde_mul_compHomog3 p']
    have hdif (a b c : ℂ) : (b - c) * (compHomog3 (q' + 1) (b * c) (c * a) (a * b) - (b * c) * compHomog3 q' (b * c) (c * a) (a * b)) = a ^ (q' + 1) * (b ^ (q' + 2) - c ^ (q' + 2)) := by
      rw [compHomog3_sub_shift, show ∑ j ∈ Finset.range (q' + 2), (c * a) ^ j * (a * b) ^ (q' + 1 - j) = a ^ (q' + 1) * ∑ j ∈ Finset.range (q' + 2), c ^ j * b ^ (q' + 1 - j) by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj => by rw [mul_pow, mul_pow, show c ^ j * a ^ j * (a ^ (q' + 1 - j) * b ^ (q' + 1 - j)) = (a ^ j * a ^ (q' + 1 - j)) * (c ^ j * b ^ (q' + 1 - j)) by ring, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))], ← mul_assoc, mul_comm (b - c), mul_assoc]; congr 1
      have hg : (∑ i ∈ Finset.range (q' + 2), c ^ i * b ^ (q' + 1 - i)) * (c - b) = c ^ (q' + 2) - b ^ (q' + 2) := geom_sum₂_mul c b (q' + 2); linear_combination -hg
    have hd1 : (x 2 - x 0) * (compHomog3 (q' + 1) (x 1 * x 2) (x 2 * x 0) (x 0 * x 1) - x 2 * x 0 * compHomog3 q' (x 1 * x 2) (x 2 * x 0) (x 0 * x 1)) = x 1 ^ (q' + 1) * (x 2 ^ (q' + 2) - x 0 ^ (q' + 2)) := by have h := hdif (x 1) (x 2) (x 0); rwa [compHomog3_cyc (q' + 1) (x 1 * x 2), compHomog3_cyc q' (x 1 * x 2)] at h
    have hd2 : (x 0 - x 1) * (compHomog3 (q' + 1) (x 1 * x 2) (x 2 * x 0) (x 0 * x 1) - x 0 * x 1 * compHomog3 q' (x 1 * x 2) (x 2 * x 0) (x 0 * x 1)) = x 2 ^ (q' + 1) * (x 0 ^ (q' + 2) - x 1 ^ (q' + 2)) := by have h := hdif (x 2) (x 0) (x 1); rwa [compHomog3_cyc (q' + 1) (x 2 * x 0), compHomog3_cyc (q' + 1) (x 1 * x 2), compHomog3_cyc q' (x 2 * x 0), compHomog3_cyc q' (x 1 * x 2)] at h
    linear_combination x 0 ^ (p' + 3) * hdif (x 0) (x 1) (x 2) + x 1 ^ (p' + 3) * hd1 + x 2 ^ (p' + 3) * hd2 + (x 0 ^ (p' + 2) * (x 1 - x 2) + x 1 ^ (p' + 2) * (x 2 - x 0) + x 2 ^ (p' + 2) * (x 0 - x 1)) * compHomog3 q' (x 1 * x 2) (x 2 * x 0) (x 0 * x 1) * hx

/-- **Self-Conjugate `SL(3, ℂ)` Anomaly Freedom (`V(p, p)`):** every `(p, p)` irrep has zero cubic anomaly. -/
theorem sl3Harmonic_selfConj_cubic_vanishes (p : ℕ) (X Y Z : SL3) : repSymCubicTraceK ℂ (sl3HarmonicRep p p) X Y Z = 0 := by
  rw [sl3Harmonic_cubicTrace_eq_anomaly, (sl3Weight_formulas p p).2.2]; simp

/-- **Unified All-`(p, q)` `SL(3, ℂ)` Irreducible Representation Bridge Master Theorem.** -/
theorem sl3_all_irreds_bridge_master (p q : ℕ) (X Y Z : SL3) (x : Fin 3 → ℂ) (hx : x 0 * x 1 * x 2 = 1) :
    (Module.finrank ℂ (SL3Harmonic p q) = (p + 1) * (q + 1) * (p + q + 2) / 2 ∧
     (Module.finrank ℂ (SL3Harmonic p q) : ℚ) = suWeylDim 3 (sl3Weight p q) ∧
     (Module.finrank ℂ (SL3Harmonic p q) : ℚ) = weylDimFromPosRoots (posRootsA 2) [(2 * (p : ℚ) + q) / 3, (-(p : ℚ) + q) / 3, (-(p : ℚ) - 2 * q) / 3]) ∧
    ((x 0 - x 1) * (x 0 - x 2) * (x 1 - x 2) * LinearMap.trace ℂ (SL3Harmonic p q) (sl3HarmonicTorusOp p q x hx) =
      x 0 ^ (p + q + 2) * (x 1 ^ (q + 1) - x 2 ^ (q + 1)) + x 1 ^ (p + q + 2) * (x 2 ^ (q + 1) - x 0 ^ (q + 1)) + x 2 ^ (p + q + 2) * (x 0 ^ (q + 1) - x 1 ^ (q + 1))) ∧
    (LinearMap.trace ℂ (SL3Harmonic p q) (sl3HarmonicRep p q X * sl3HarmonicRep p q Y) = 2 * (suDynkinIndex 3 (sl3Weight p q) : ℂ) * Matrix.trace (X.val * Y.val)) ∧
    (repSymCubicTraceK ℂ (sl3HarmonicRep p q) X Y Z = (suCubicAnomaly 3 (sl3Weight p q) : ℂ) * repSymCubicTraceK ℂ (slFundRep 3) X Y Z) ∧
    (repSymCubicTraceK ℂ (sl3HarmonicRep p p) X Y Z = 0) :=
  ⟨sl3Harmonic_weyl_dimension p q, sl3Harmonic_weyl_character p q x hx, sl3Harmonic_quadTrace_eq_dynkin p q X Y,
   sl3Harmonic_cubicTrace_eq_anomaly p q X Y Z, sl3Harmonic_selfConj_cubic_vanishes p X Y Z⟩

end
end EverythingIsALie.Lie.SL3AllIrredsBridge
