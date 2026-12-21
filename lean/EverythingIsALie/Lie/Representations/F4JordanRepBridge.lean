/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Prod
import Mathlib.LinearAlgebra.Trace
import EverythingIsALie.Lie.Anomalies.IsKillingChevalleyBridge
import EverythingIsALie.Lie.Algebras.SimpleLieData
import EverythingIsALie.Gauge.StandardModel.CertifiedReductiveEnumerator

/-!
# Concrete Exceptional `F₄ = Der(J₃(𝕆))` Jordan Representation-to-Formula Bridge

Constructs the 52-dimensional exceptional Lie algebra `f4Alg : LieSubalgebra ℚ (Module.End ℚ V26)`
as `so(8) ⊕ 𝕆₁ ⊕ 𝕆₂ ⊕ 𝕆₃` acting on `V26 := (ℚ × ℚ) × 𝕆 × 𝕆 × 𝕆 ≅ J₃⁰(𝕆)` over `ℚ`, with faithful
`26×26` matrix rep `f4Mat26`. Proves exact order-3 `so(8)` triality, `finrank = 52`,
`killingForm ℚ f4Alg X Y = 3 · Tr₂₆(X ∘ Y)`, `[LieAlgebra.IsKilling ℚ f4Alg]`, full off-Cartan
cubic anomaly vanishing on `26` and `52`, the exact chain `so(8) ⊂ so(9) ⊂ f₄` (`26 = 1 ⊕ 9 ⊕ 16`,
`52 = 36 ⊕ 16`, `so9Subalg ≃ₗ⁅ℚ⁆ so(9)`), and the bridge to `WeylDimensionFormula`,
`CertifiedReductiveEnumerator`, and `SimpleLieData`.
-/

namespace EverythingIsALie.Lie.F4JordanRepBridge
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open scoped Matrix BigOperators
open LieAlgebra EverythingIsALie.Lie EverythingIsALie.Lie.WeylDimension EverythingIsALie.Gauge.CertifiedReductive
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

abbrev Oct := Fin 8 → ℚ
abbrev Mat8 := Matrix (Fin 8) (Fin 8) ℚ
abbrev SO8 := LieAlgebra.Orthogonal.so (Fin 8) ℚ
abbrev V26 := (ℚ × ℚ) × Oct × Oct × Oct
abbrev F4Param := SO8 × Oct × Oct × Oct

/-! ### 1. Octonion Algebra `Oct := Fin 8 → ℚ` & Exact Order-3 `so(8)` Triality -/

def octIdx (i j : Fin 8) : Fin 8 := if i = 0 then j else if j = 0 then i else if i = j then 0 else
  let a : Fin 7 := ⟨i.1 - 1, by omega⟩; let b : Fin 7 := ⟨j.1 - 1, by omega⟩
  ⟨((match b - a with | 1 => a + 3 | 2 => a + 6 | 4 => a + 5 | 3 => a + 1 | 6 => a + 2 | _ => a + 4 : Fin 7).1 + 1), by omega⟩
def octSgn (i j : Fin 8) : ℤ := if i = 0 ∨ j = 0 then 1 else if i = j then -1 else match (⟨j.1 - 1, by omega⟩ - ⟨i.1 - 1, by omega⟩ : Fin 7) with | 1 | 2 | 4 => 1 | _ => -1
def octSignZ (i : Fin 8) : ℤ := if i = 0 then 1 else -1
def octMulZ (i j k : Fin 8) : ℤ := if octIdx i j = k then octSgn i j else 0
def shift7 (a : Fin 7) (i : Fin 8) : Fin 8 := if i = 0 then 0 else ⟨((⟨i.1 - 1, by omega⟩ + a : Fin 7).1 + 1), by omega⟩
def octMul (x y : Oct) : Oct := fun k => ∑ i : Fin 8, ∑ j : Fin 8, (octMulZ i j k : ℚ) * x i * y j
def octConj (x : Oct) : Oct := fun i => (octSignZ i : ℚ) * x i
def octL (a : Oct) : Mat8 := Matrix.of fun k j => ∑ i : Fin 8, (octMulZ i j k : ℚ) * a i
def octR (a : Oct) : Mat8 := Matrix.of fun k i => ∑ j : Fin 8, (octMulZ i j k : ℚ) * a j
def octLB (p : Fin 8) : Mat8 := Matrix.of fun k j => (octMulZ p j k : ℚ)
def octLCB (p : Fin 8) : Mat8 := Matrix.of fun k j => ((octSignZ p * octMulZ p j k : ℤ) : ℚ)
def octRB (p : Fin 8) : Mat8 := Matrix.of fun k i => (octMulZ i p k : ℚ)
def octRCB (p : Fin 8) : Mat8 := Matrix.of fun k i => ((octSignZ p * octMulZ i p k : ℤ) : ℚ)
private def trialityRHSZ (p q r s a : Fin 8) : ℤ :=
  let b1 := octIdx q r; let b2 := octIdx p b1; let t1 := octIdx b2 s; let c1 := octIdx s q; let c2 := octIdx c1 p; let t2 := octIdx r c2
  (if a = t1 then octSignZ p * octSgn p b1 * octSgn q r * octSgn b2 s * octSignZ t1 else 0) + (if a = t2 then octSignZ p * octSgn c1 p * octSgn s q * octSgn r c2 * octSignZ t2 else 0)
private def trialityLHSZ (p q r s a : Fin 8) : ℤ := (if a = p then 2 * (octMulZ r s q * octSignZ q) else 0) - (if a = q then 2 * (octMulZ r s p * octSignZ p) else 0)
private def tr4SumZ (p q r s : Fin 8) : ℤ := ∑ j : Fin 8, if octIdx p (octIdx q (octIdx r (octIdx s j))) = j then octSignZ p * octSgn p (octIdx q (octIdx r (octIdx s j))) * octSgn q (octIdx r (octIdx s j)) * octSignZ r * octSgn r (octIdx s j) * octSgn s j else 0
private def naB : Fin 7 → Fin 8 := ![2, 1, 1, 1, 1, 1, 1]
private def naC : Fin 7 → Fin 8 := ![3, 3, 2, 3, 2, 2, 2]
private def naOut : Fin 7 → Fin 8 := ![6, 6, 6, 5, 7, 3, 5]
private def naVal : Fin 7 → ℤ := ![2, -2, 2, -2, -2, -2, 2]

private lemma octZ_basic :
    (∀ i j k : Fin 8, octSignZ k * octMulZ i j k = octSignZ i * octSignZ j * octMulZ j i k) ∧
    (∀ i j k : Fin 8, octMulZ i j k = octSignZ i * octMulZ i k j) ∧ (∀ i j k : Fin 8, octMulZ i j k = octSignZ j * octMulZ k j i) ∧
    (∀ i : Fin 8, octSignZ i * octSignZ i = 1) ∧ (∀ i j : Fin 8, (octMulZ 0 i j = if i = j then 1 else 0) ∧ (octMulZ i 0 j = if i = j then 1 else 0)) ∧
    (∀ m : Fin 7, ∀ k : Fin 8, octMulZ (octIdx (naB m) k) (naC m) (naOut m) * octSgn (naB m) k - octMulZ (naB m) (octIdx k (naC m)) (naOut m) * octSgn k (naC m) = if k.1 = m.1 + 1 then naVal m else 0) ∧ (∀ m : Fin 7, naVal m ≠ 0) := by decide
private lemma octZ_shift :
    (∀ a : Fin 7, ∀ i j : Fin 8, octIdx (shift7 a i) (shift7 a j) = shift7 a (octIdx i j) ∧ octSgn (shift7 a i) (shift7 a j) = octSgn i j) ∧
    (∀ a : Fin 7, ∀ i : Fin 8, octSignZ (shift7 a i) = octSignZ i) ∧ (∀ a : Fin 7, ∀ i : Fin 8, shift7 (-a) (shift7 a i) = i ∧ shift7 a (shift7 (-a) i) = i) ∧ (∀ i : Fin 8, i ≠ 0 → ∃ a : Fin 7, shift7 a 1 = i) := by decide
private lemma octZ_alt :
    (∀ p q j : Fin 8, (p = q → octIdx p (octIdx q j) = j ∧ octSignZ p * octSgn p (octIdx q j) * octSgn q j = 1) ∧ (p ≠ q → octIdx p (octIdx q j) = octIdx q (octIdx p j) ∧ octSignZ p * octSgn p (octIdx q j) * octSgn q j = -(octSignZ q * octSgn q (octIdx p j) * octSgn p j))) ∧
    (∀ p q j : Fin 8, (p = q → octIdx (octIdx j q) p = j ∧ octSignZ p * octSgn (octIdx j q) p * octSgn j q = 1) ∧ (p ≠ q → octIdx (octIdx j q) p = octIdx (octIdx j p) q ∧ octSignZ p * octSgn (octIdx j q) p * octSgn j q = -(octSignZ q * octSgn (octIdx j p) q * octSgn j p))) := by decide
private lemma octZ_triality_01 : (∀ q r s a : Fin 8, 0 ≠ q → trialityLHSZ 0 q r s a = trialityRHSZ 0 q r s a) ∧ (∀ q r s a : Fin 8, 1 ≠ q → trialityLHSZ 1 q r s a = trialityRHSZ 1 q r s a) := by decide
private lemma octZ_tr4_01 : (∀ q r s : Fin 8, 0 ≠ q → r ≠ s → tr4SumZ 0 q r s = (if r = q ∧ s = 0 then 8 else 0) - (if r = 0 ∧ s = q then 8 else 0)) ∧ (∀ q r s : Fin 8, 1 ≠ q → r ≠ s → tr4SumZ 1 q r s = (if r = q ∧ s = 1 then 8 else 0) - (if r = 1 ∧ s = q then 8 else 0)) := by decide
private lemma shift7_bij (a : Fin 7) : Function.Bijective (shift7 a) := Function.bijective_iff_has_inverse.mpr ⟨shift7 (-a), fun i => (octZ_shift.2.2.1 a i).1, fun i => (octZ_shift.2.2.1 a i).2⟩
private lemma trialityZ_all {p q : Fin 8} (hpq : p ≠ q) (r s a : Fin 8) : trialityLHSZ p q r s a = trialityRHSZ p q r s a := by
  by_cases hp : p = 0; · subst hp; exact octZ_triality_01.1 q r s a hpq
  · obtain ⟨c, rfl⟩ := octZ_shift.2.2.2 p hp; obtain ⟨q', rfl⟩ := (shift7_bij c).2 q; obtain ⟨r', rfl⟩ := (shift7_bij c).2 r; obtain ⟨s', rfl⟩ := (shift7_bij c).2 s; obtain ⟨a', rfl⟩ := (shift7_bij c).2 a
    have h1 := octZ_shift.1 c; have h2 := octZ_shift.2.1 c; have hi := (shift7_bij c).1
    rw [show trialityLHSZ (shift7 c 1) (shift7 c q') (shift7 c r') (shift7 c s') (shift7 c a') = trialityLHSZ 1 q' r' s' a' by simp only [trialityLHSZ, octMulZ, (h1 _ _).1, (h1 _ _).2, h2, hi.eq_iff], show trialityRHSZ (shift7 c 1) (shift7 c q') (shift7 c r') (shift7 c s') (shift7 c a') = trialityRHSZ 1 q' r' s' a' by simp only [trialityRHSZ, (h1 _ _).1, (h1 _ _).2, h2, hi.eq_iff]]
    exact octZ_triality_01.2 q' r' s' a' fun h => hpq (congrArg (shift7 c) h)
private lemma tr4SumZ_all {p q r s : Fin 8} (hpq : p ≠ q) (hrs : r ≠ s) : tr4SumZ p q r s = (if r = q ∧ s = p then 8 else 0) - (if r = p ∧ s = q then 8 else 0) := by
  by_cases hp : p = 0; · subst hp; exact octZ_tr4_01.1 q r s hpq hrs
  · obtain ⟨c, rfl⟩ := octZ_shift.2.2.2 p hp; obtain ⟨q', rfl⟩ := (shift7_bij c).2 q; obtain ⟨r', rfl⟩ := (shift7_bij c).2 r; obtain ⟨s', rfl⟩ := (shift7_bij c).2 s
    have hbi := shift7_bij c; have h1 := octZ_shift.1 c; have h2 := octZ_shift.2.1 c
    rw [show tr4SumZ (shift7 c 1) (shift7 c q') (shift7 c r') (shift7 c s') = tr4SumZ 1 q' r' s' by unfold tr4SumZ; refine (Fintype.sum_bijective (shift7 c) hbi _ _ fun j => ?_).symm; simp only [(h1 _ _).1, (h1 _ _).2, h2, hbi.1.eq_iff], octZ_tr4_01.2 q' r' s' (fun h => hpq (congrArg (shift7 c) h)) (fun h => hrs (congrArg (shift7 c) h))]; simp only [hbi.1.eq_iff]

lemma octConj_conj (x : Oct) : octConj (octConj x) = x := by funext i; simp only [octConj, ← mul_assoc]; norm_cast; rw [octZ_basic.2.2.2.1 i]; simp
lemma octConj_add (x y : Oct) : octConj (x + y) = octConj x + octConj y := by funext i; simp [octConj, mul_add]
lemma octConj_neg (x : Oct) : octConj (-x) = -octConj x := by funext i; simp [octConj]
lemma octConj_smul (c : ℚ) (x : Oct) : octConj (c • x) = c • octConj x := by funext i; simp [octConj]; ring
@[simp] lemma octConj_zero : octConj 0 = 0 := by funext i; simp [octConj]
lemma octMul_add_left (x₁ x₂ y : Oct) : octMul (x₁ + x₂) y = octMul x₁ y + octMul x₂ y := by funext k; simp only [octMul, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
lemma octMul_add_right (x y₁ y₂ : Oct) : octMul x (y₁ + y₂) = octMul x y₁ + octMul x y₂ := by funext k; simp only [octMul, Pi.add_apply, mul_add, Finset.sum_add_distrib]
lemma octMul_smul_left (c : ℚ) (x y : Oct) : octMul (c • x) y = c • octMul x y := by funext k; simp only [octMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
lemma octMul_smul_right (c : ℚ) (x y : Oct) : octMul x (c • y) = c • octMul x y := by funext k; simp only [octMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
@[simp] lemma octMul_zero_left (y : Oct) : octMul 0 y = 0 := by funext k; simp [octMul]
@[simp] lemma octMul_zero_right (x : Oct) : octMul x 0 = 0 := by funext k; simp [octMul]
lemma octMul_neg_left (x y : Oct) : octMul (-x) y = -octMul x y := by simpa using octMul_smul_left (-1) x y
lemma octMul_neg_right (x y : Oct) : octMul x (-y) = -octMul x y := by simpa using octMul_smul_right (-1) x y
private lemma octMul_single_left (p : Fin 8) (x : Oct) (k : Fin 8) : octMul (Pi.single p 1) x k = ∑ j, (octMulZ p j k : ℚ) * x j := by simp only [octMul, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]; rw [Finset.sum_eq_single p (fun _ _ h => Finset.sum_eq_zero fun _ _ => by simp [h]) (fun h => absurd (Finset.mem_univ _) h)]; simp
private lemma octMul_single_right (x : Oct) (p : Fin 8) (k : Fin 8) : octMul x (Pi.single p 1) k = ∑ i, (octMulZ i p k : ℚ) * x i := by simp only [octMul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
lemma octMul_one_left (x : Oct) : octMul (Pi.single 0 1) x = x := by funext k; simp only [octMul_single_left, (octZ_basic.2.2.2.2.1 _ _).1, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
lemma octMul_one_right (x : Oct) : octMul x (Pi.single 0 1) = x := by funext k; simp only [octMul_single_right, (octZ_basic.2.2.2.2.1 _ _).2, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
lemma octConj_mul (x y : Oct) : octConj (octMul x y) = octMul (octConj y) (octConj x) := by funext k; simp only [octConj, octMul, Finset.mul_sum]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by have h := congrArg (Int.cast (R := ℚ)) (octZ_basic.1 i j k); push_cast at h; linear_combination x i * y j * h
lemma dot_octMul_left (x y z : Oct) : dotProduct (octMul x y) z = dotProduct y (octMul (octConj x) z) := by simp only [dotProduct, octMul, octConj, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]; exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans (Finset.sum_comm.trans <| Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by have h := congrArg (Int.cast (R := ℚ)) (octZ_basic.2.1 i j k); push_cast at h; linear_combination x i * y j * z k * h)
lemma dot_octConj (x y : Oct) : dotProduct (octConj x) (octConj y) = dotProduct x y := by simp only [dotProduct, octConj]; exact Finset.sum_congr rfl fun i _ => by have h := congrArg (Int.cast (R := ℚ)) (octZ_basic.2.2.2.1 i); push_cast at h; linear_combination x i * y i * h
private lemma dot_octConj_mul_cyc (x y z : Oct) : dotProduct x (octConj (octMul y z)) = dotProduct y (octConj (octMul z x)) := by rw [octConj_mul, dotProduct_comm, dot_octMul_left, octConj_conj, ← dot_octConj, octConj_conj]
private lemma so8_dot_skew (E : SO8) (u v : Oct) : dotProduct u (E.1.mulVec v) = -dotProduct (E.1.mulVec u) v := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (Orthogonal.mem_so (Fin 8) ℚ _).mp E.2, Matrix.neg_mulVec, neg_dotProduct]
private lemma octL_mulVec (a x : Oct) : (octL a).mulVec x = octMul a x := by funext k; simp only [Matrix.mulVec, dotProduct, octL, Matrix.of_apply, octMul, Finset.sum_mul]; rw [Finset.sum_comm]
private lemma octR_mulVec (a x : Oct) : (octR a).mulVec x = octMul x a := by funext k; simp only [Matrix.mulVec, dotProduct, octR, Matrix.of_apply, octMul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
private lemma octLB_T (p : Fin 8) : (octLB p)ᵀ = octLCB p ∧ (octLCB p)ᵀ = octLB p := by have h : (octLB p)ᵀ = octLCB p := (by ext j k; simp only [Matrix.transpose_apply, octLB, octLCB, Matrix.of_apply]; exact_mod_cast octZ_basic.2.1 p j k); exact ⟨h, by rw [← h, Matrix.transpose_transpose]⟩
private lemma octRB_T (p : Fin 8) : (octRB p)ᵀ = octRCB p ∧ (octRCB p)ᵀ = octRB p := by have h : (octRB p)ᵀ = octRCB p := (by ext j k; simp only [Matrix.transpose_apply, octRB, octRCB, Matrix.of_apply]; exact_mod_cast octZ_basic.2.2.1 j p k); exact ⟨h, by rw [← h, Matrix.transpose_transpose]⟩
private lemma octLCB_mul_octLB_apply (p q k j : Fin 8) : (octLCB p * octLB q) k j = if octIdx p (octIdx q j) = k then ((octSignZ p * octSgn p (octIdx q j) * octSgn q j : ℤ) : ℚ) else 0 := by simp only [Matrix.mul_apply, octLCB, octLB, Matrix.of_apply, octMulZ, Int.cast_mul]; rw [Finset.sum_eq_single (octIdx q j) (fun _ _ h => by simp [Ne.symm h]) (fun h => absurd (Finset.mem_univ _) h)]; simp only [↓reduceIte]; split_ifs <;> simp [mul_assoc]
private lemma octRCB_mul_octRB_apply (p q k j : Fin 8) : (octRCB p * octRB q) k j = if octIdx (octIdx j q) p = k then ((octSignZ p * octSgn (octIdx j q) p * octSgn j q : ℤ) : ℚ) else 0 := by simp only [Matrix.mul_apply, octRCB, octRB, Matrix.of_apply, octMulZ, Int.cast_mul]; rw [Finset.sum_eq_single (octIdx j q) (fun _ _ h => by simp [Ne.symm h]) (fun h => absurd (Finset.mem_univ _) h)]; simp only [↓reduceIte]; split_ifs <;> simp [mul_assoc]
private lemma octL_eq_sum (a : Oct) : octL a = ∑ p, a p • octLB p ∧ octL (octConj a) = ∑ p, a p • octLCB p := ⟨by ext k j; simp only [octL, octLB, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _, by ext k j; simp only [octL, octConj, octLCB, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]; exact Finset.sum_congr rfl fun _ _ => by ring⟩
private lemma octR_eq_sum (a : Oct) : octR a = ∑ p, a p • octRB p ∧ octR (octConj a) = ∑ p, a p • octRCB p := ⟨by ext k i; simp only [octR, octRB, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _, by ext k i; simp only [octR, octConj, octRCB, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]; exact Finset.sum_congr rfl fun _ _ => by ring⟩

private lemma octOp_alt_trace (op : Oct → Mat8) (B CB : Fin 8 → Mat8) (hsum : ∀ a, op a = ∑ p, a p • B p ∧ op (octConj a) = ∑ p, a p • CB p) (hT : ∀ p, (B p)ᵀ = CB p) (hF : ∀ p q, CB p * B q + CB q * B p = if p = q then (2 : ℚ) • 1 else 0) (u w : Oct) :
    op (octConj u) * op w + op (octConj w) * op u = (2 * dotProduct u w) • 1 ∧ Matrix.trace (op (octConj u) * op w) = 8 * dotProduct u w := by
  have halt : op (octConj u) * op w + op (octConj w) * op u = (2 * dotProduct u w) • 1 := by
    rw [(hsum u).2, (hsum w).1, (hsum w).2, (hsum u).1]; simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; rw [Finset.sum_comm (f := fun q p => (w q * u p) • _), ← Finset.sum_add_distrib]
    have h1 (p : Fin 8) : (∑ q, (w q * u p) • (CB p * B q)) + (∑ q, (u p * w q) • (CB q * B p)) = (2 * (u p * w p)) • (1 : Mat8) := by rw [← Finset.sum_add_distrib]; refine (Finset.sum_congr rfl fun q _ => by rw [mul_comm (w q) (u p), ← smul_add, hF]).trans ?_; rw [Finset.sum_eq_single p (fun _ _ hqp => by simp [Ne.symm hqp]) (fun h => absurd (Finset.mem_univ _) h)]; simp [smul_smul]; ring_nf
    simp_rw [h1, ← Finset.sum_smul, dotProduct, Finset.mul_sum]
  have ht (a : Oct) : (op a)ᵀ = op (octConj a) := by rw [(hsum a).1, (hsum a).2, Matrix.transpose_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [Matrix.transpose_smul, hT]
  have h := congrArg Matrix.trace halt; have htr : Matrix.trace (op (octConj w) * op u) = Matrix.trace (op (octConj u) * op w) := (Matrix.trace_transpose _).symm.trans (by rw [Matrix.transpose_mul, ht, ht, octConj_conj])
  rw [Matrix.trace_add, htr, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at h; norm_num at h; exact ⟨halt, by linarith⟩
private lemma octL_alt_tr (u w : Oct) : octL (octConj u) * octL w + octL (octConj w) * octL u = (2 * dotProduct u w) • 1 ∧ Matrix.trace (octL (octConj u) * octL w) = 8 * dotProduct u w :=
  octOp_alt_trace octL octLB octLCB octL_eq_sum (fun p => (octLB_T p).1) (fun p q => by
    ext k j; simp only [Matrix.add_apply, octLCB_mul_octLB_apply]; by_cases hpq : p = q
    · subst hpq; obtain ⟨hi, hs⟩ := (octZ_alt.1 p p j).1 rfl; simp only [↓reduceIte, hi, hs, Int.cast_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, eq_comm (a := j)]; split_ifs <;> ring
    · obtain ⟨hi, hs⟩ := (octZ_alt.1 p q j).2 hpq; simp only [hpq, ↓reduceIte, Matrix.zero_apply, hi, hs, Int.cast_neg]; split_ifs <;> ring) u w
private lemma octR_alt_tr (u w : Oct) : octR (octConj u) * octR w + octR (octConj w) * octR u = (2 * dotProduct u w) • 1 ∧ Matrix.trace (octR (octConj u) * octR w) = 8 * dotProduct u w :=
  octOp_alt_trace octR octRB octRCB octR_eq_sum (fun p => (octRB_T p).1) (fun p q => by
    ext k j; simp only [Matrix.add_apply, octRCB_mul_octRB_apply]; by_cases hpq : p = q
    · subst hpq; obtain ⟨hi, hs⟩ := (octZ_alt.2 p p j).1 rfl; simp only [↓reduceIte, hi, hs, Int.cast_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, eq_comm (a := j)]; split_ifs <;> ring
    · obtain ⟨hi, hs⟩ := (octZ_alt.2 p q j).2 hpq; simp only [hpq, ↓reduceIte, Matrix.zero_apply, hi, hs, Int.cast_neg]; split_ifs <;> ring) u w

/-- Order-3 triality maps `τ_L(D) = (1/4) ∑ D_{pq} L_{ē_p} L_{e_q}` and `τ_R(D) = (1/4) ∑ D_{pq} R_{ē_p} R_{e_q}`. -/
private def tauLin (F : Fin 8 → Fin 8 → Mat8) (hT : ∀ p q, (F p q)ᵀ = F q p) : SO8 →ₗ[ℚ] SO8 :=
  ⟨⟨fun D => ⟨(4 : ℚ)⁻¹ • ∑ p, ∑ q, D.1 p q • F p q, (Orthogonal.mem_so (Fin 8) ℚ _).mpr <| by
      have hanti : ∀ p q, D.1 q p = -D.1 p q := fun p q => by simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrArg (fun M : Mat8 => M p q) ((Orthogonal.mem_so (Fin 8) ℚ _).mp D.2)
      simp only [Matrix.transpose_smul, Matrix.transpose_sum, hT]; rw [← smul_neg, ← Finset.sum_neg_distrib]; congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ => by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun q _ => by rw [hanti p q, neg_smul]⟩,
    fun D₁ D₂ => Subtype.ext <| by change (4 : ℚ)⁻¹ • ∑ p, ∑ q, (D₁.1 + D₂.1) p q • F p q = _; simp [add_smul, Finset.sum_add_distrib, smul_add]⟩,
    fun c D => Subtype.ext <| by change (4 : ℚ)⁻¹ • ∑ p, ∑ q, (c • D.1) p q • F p q = _; simp only [Matrix.smul_apply, smul_eq_mul, mul_smul]; simp_rw [← Finset.smul_sum]; rw [smul_comm]; rfl⟩
def tauL : SO8 →ₗ[ℚ] SO8 := tauLin (fun p q => octLCB p * octLB q) (fun p q => by rw [Matrix.transpose_mul, (octLB_T q).1, (octLB_T p).2])
def tauR : SO8 →ₗ[ℚ] SO8 := tauLin (fun p q => octRCB p * octRB q) (fun p q => by rw [Matrix.transpose_mul, (octRB_T q).1, (octRB_T p).2])

theorem triality_conj_eq (D : SO8) (b c : Oct) : D.1.mulVec (octConj (octMul b c)) = octConj (octMul ((tauL D).1.mulVec b) c) + octConj (octMul b ((tauR D).1.mulVec c)) := by
  have hanti (p q : Fin 8) : D.1 q p = -D.1 p q := by simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrArg (fun M : Mat8 => M p q) ((Orthogonal.mem_so (Fin 8) ℚ _).mp D.2)
  have hdiag (p : Fin 8) : D.1 p p = 0 := by linarith [hanti p p]
  have hbasis (p q r s a : Fin 8) (hpq : p ≠ q) : (trialityLHSZ p q r s a : ℚ) = (octSignZ a : ℚ) * (∑ m, (octLCB p * octLB q) m r * (octMulZ m s a : ℚ) + ∑ m, (octRCB p * octRB q) m s * (octMulZ r m a : ℚ)) := by
    rw [trialityZ_all hpq r s a, Finset.sum_eq_single (octIdx p (octIdx q r)) (fun _ _ hm => by simp [octLCB_mul_octLB_apply, Ne.symm hm]) (fun h => absurd (Finset.mem_univ _) h), Finset.sum_eq_single (octIdx (octIdx s q) p) (fun _ _ hm => by simp [octRCB_mul_octRB_apply, Ne.symm hm]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [trialityRHSZ, octLCB_mul_octLB_apply, octRCB_mul_octRB_apply, ↓reduceIte, octMulZ]; by_cases h1 : octIdx (octIdx p (octIdx q r)) s = a <;> by_cases h2 : octIdx r (octIdx (octIdx s q) p) = a <;> simp only [h1, h2, eq_comm (a := a), ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_zero, mul_zero, add_zero, zero_add] <;> ring
  have hmv (F : Fin 8 → Fin 8 → Mat8) (hT : ∀ p q, (F p q)ᵀ = F q p) (v : Oct) (m : Fin 8) : (tauLin F hT D).1.mulVec v m = (4 : ℚ)⁻¹ * ∑ p, ∑ q, ∑ r, D.1 p q * F p q m r * v r := by
    change ∑ r, ((4 : ℚ)⁻¹ • ∑ p, ∑ q, D.1 p q • F p q) m r * v r = _; simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  funext a
  have hL : D.1.mulVec (octConj (octMul b c)) a = (4 : ℚ)⁻¹ * ∑ p, ∑ q, ∑ r, ∑ s, D.1 p q * b r * c s * (trialityLHSZ p q r s a : ℚ) := by
    simp only [trialityLHSZ, Int.cast_sub, Int.cast_ite, Int.cast_mul, Int.cast_ofNat, Int.cast_zero, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
    rw [show ∑ p, ∑ q, ∑ r, ∑ s, (if a = p then D.1 p q * b r * c s * (2 * ((octMulZ r s q : ℚ) * (octSignZ q : ℚ))) else 0) = 2 * D.1.mulVec (octConj (octMul b c)) a by rw [Finset.sum_eq_single a (fun _ _ hp => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hp]) (fun h => absurd (Finset.mem_univ _) h)]; simp only [↓reduceIte, Matrix.mulVec, dotProduct, octConj, octMul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring,
      show ∑ p, ∑ q, ∑ r, ∑ s, (if a = q then D.1 p q * b r * c s * (2 * ((octMulZ r s p : ℚ) * (octSignZ p : ℚ))) else 0) = -2 * D.1.mulVec (octConj (octMul b c)) a by rw [Finset.sum_comm, Finset.sum_eq_single a (fun _ _ hq => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hq]) (fun h => absurd (Finset.mem_univ _) h)]; simp only [↓reduceIte, Matrix.mulVec, dotProduct, octConj, octMul, Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [hanti a p]; ring]; ring
  have hR1 : octConj (octMul ((tauL D).1.mulVec b) c) a = (4 : ℚ)⁻¹ * ∑ p, ∑ q, ∑ r, ∑ s, D.1 p q * b r * c s * ((octSignZ a : ℚ) * ∑ m, (octLCB p * octLB q) m r * (octMulZ m s a : ℚ)) := by
    simp only [octConj, octMul, tauL, hmv, Finset.mul_sum, Finset.sum_mul]
    have hsw : ∀ (f : Fin 8 → Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℚ), (∑ m, ∑ s, ∑ p, ∑ q, ∑ r, f m s p q r) = ∑ p, ∑ q, ∑ r, ∑ s, ∑ m, f m s p q r := fun f => by have s1 (m : Fin 8) : (∑ s, ∑ p, ∑ q, ∑ r, f m s p q r) = ∑ p, ∑ q, ∑ r, ∑ s, f m s p q r := (by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ => Finset.sum_comm); simp_rw [s1]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsw]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hR2 : octConj (octMul b ((tauR D).1.mulVec c)) a = (4 : ℚ)⁻¹ * ∑ p, ∑ q, ∑ r, ∑ s, D.1 p q * b r * c s * ((octSignZ a : ℚ) * ∑ m, (octRCB p * octRB q) m s * (octMulZ r m a : ℚ)) := by
    simp only [octConj, octMul, tauR, hmv, Finset.mul_sum]
    have hsw : ∀ (f : Fin 8 → Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℚ), (∑ r, ∑ m, ∑ p, ∑ q, ∑ s, f r m p q s) = ∑ p, ∑ q, ∑ r, ∑ s, ∑ m, f r m p q s := fun f => by have s1 (r : Fin 8) : (∑ m, ∑ p, ∑ q, ∑ s, f r m p q s) = ∑ p, ∑ q, ∑ s, ∑ m, f r m p q s := (by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ => Finset.sum_comm); simp_rw [s1]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsw]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hL, Pi.add_apply, hR1, hR2, ← mul_add, ← Finset.sum_add_distrib]; congr 1
  refine Finset.sum_congr rfl fun p _ => by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun q _ => ?_; by_cases hpq : p = q
    · subst hpq; simp [hdiag p]
    · rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ => by rw [hbasis p q r s a hpq]; ring

private lemma triality_eq_of_conj (D D₂ D₃ : SO8) (h : ∀ b c : Oct, D.1.mulVec (octConj (octMul b c)) = octConj (octMul (D₂.1.mulVec b) c) + octConj (octMul b (D₃.1.mulVec c))) : tauL D = D₂ ∧ tauR D = D₃ := by
  have hunique (E₂ E₃ : SO8) (he : ∀ b c, octMul (E₂.1.mulVec b) c + octMul b (E₃.1.mulVec c) = 0) : E₂ = 0 ∧ E₃ = 0 := by
    let e0 : Oct := Pi.single 0 1; set v : Oct := E₂.1.mulVec e0
    have h0 : v + E₃.1.mulVec e0 = 0 := by have := he e0 e0; rwa [octMul_one_left, octMul_one_right] at this
    have hv0 : v 0 = 0 := by have hd : E₂.1 0 0 = 0 := (by have hsk := congrArg (fun M : Mat8 => M 0 0) ((Orthogonal.mem_so (Fin 8) ℚ _).mp E₂.2); simp only [Matrix.transpose_apply, Matrix.neg_apply] at hsk; linarith); simp [v, e0, hd]
    have hE2 (b : Oct) : E₂.1.mulVec b = octMul b v := eq_of_sub_eq_zero (by have hb := he b e0; rw [octMul_one_right, eq_neg_of_add_eq_zero_right h0, octMul_neg_right] at hb; simpa [sub_eq_add_neg] using hb)
    have hE3 (c : Oct) : E₃.1.mulVec c = -octMul v c := eq_neg_of_add_eq_zero_right (by have hc := he e0 c; rwa [octMul_one_left] at hc)
    have hassoc (b c : Oct) : octMul (octMul b v) c = octMul b (octMul v c) := eq_of_sub_eq_zero (by have hbc := he b c; rw [hE2 b, hE3 c, octMul_neg_right] at hbc; simpa [sub_eq_add_neg] using hbc)
    have hv_zero : v = 0 := by
      funext i; by_cases hi : i = 0; · subst hi; exact hv0
      · let m : Fin 7 := ⟨i.1 - 1, by omega⟩; have hm : m.1 + 1 = i.1 := by dsimp [m]; omega
        have ha := congrFun (hassoc (Pi.single (naB m) 1) (Pi.single (naC m) 1)) (naOut m)
        have hev : octMul (octMul (Pi.single (naB m) 1) v) (Pi.single (naC m) 1) (naOut m) - octMul (Pi.single (naB m) 1) (octMul v (Pi.single (naC m) 1)) (naOut m) = (naVal m : ℚ) * v i := by
          simp only [octMul_single_left, octMul_single_right, Finset.mul_sum]; rw [Finset.sum_comm, Finset.sum_comm (f := fun j k => (octMulZ (naB m) j (naOut m) : ℚ) * _), ← Finset.sum_sub_distrib]
          have hstep (k : Fin 8) : (∑ j, (octMulZ j (naC m) (naOut m) : ℚ) * ((octMulZ (naB m) k j : ℚ) * v k)) - (∑ j, (octMulZ (naB m) j (naOut m) : ℚ) * ((octMulZ k (naC m) j : ℚ) * v k)) = if k = i then (naVal m : ℚ) * v i else 0 := by
            rw [Finset.sum_eq_single (octIdx (naB m) k) (fun _ _ hj => by simp [octMulZ, Ne.symm hj]) (fun h => absurd (Finset.mem_univ _) h), Finset.sum_eq_single (octIdx k (naC m)) (fun _ _ hj => by simp [octMulZ, Ne.symm hj]) (fun h => absurd (Finset.mem_univ _) h)]
            have hk := congrArg (Int.cast (R := ℚ)) (octZ_basic.2.2.2.2.2.1 m k); push_cast at hk; have hki : k.1 = m.1 + 1 ↔ k = i := ⟨fun h => Fin.ext (by omega), fun h => by subst h; omega⟩
            simp only [octMulZ, ↓reduceIte] at hk ⊢; simp only [hki] at hk; by_cases h : k = i; · subst h; simp only [↓reduceIte] at hk ⊢; linear_combination v k * hk
            · simp only [h, ↓reduceIte] at hk ⊢; linear_combination v k * hk
          simp_rw [hstep]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [ha, sub_self] at hev; exact (mul_eq_zero.mp hev.symm).resolve_left (Int.cast_ne_zero.mpr (octZ_basic.2.2.2.2.2.2 m))
    exact ⟨Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by change E₂.1.mulVec (Pi.single j 1) = (0 : Mat8).mulVec (Pi.single j 1); rw [hE2, hv_zero, octMul_zero_right, Matrix.zero_mulVec], Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by change E₃.1.mulVec (Pi.single j 1) = (0 : Mat8).mulVec (Pi.single j 1); rw [hE3, hv_zero, octMul_zero_left, neg_zero, Matrix.zero_mulVec]⟩
  have hu := hunique (tauL D - D₂) (tauR D - D₃) fun b c => by
    have h1 : octConj (octMul ((tauL D - D₂).1.mulVec b) c + octMul b ((tauR D - D₃).1.mulVec c)) = 0 := by change octConj (octMul (((tauL D).1 - D₂.1).mulVec b) c + octMul b (((tauR D).1 - D₃.1).mulVec c)) = 0; rw [Matrix.sub_mulVec, Matrix.sub_mulVec]; simp only [sub_eq_add_neg, octMul_add_left, octMul_add_right, octMul_neg_left, octMul_neg_right, octConj_add, octConj_neg]; rw [add_add_add_comm, (triality_conj_eq D b c).symm.trans (h b c)]; abel
    simpa [octConj_conj, octConj_zero] using congrArg octConj h1
  exact ⟨sub_eq_zero.mp hu.1, sub_eq_zero.mp hu.2⟩

theorem tauL_tauL (D : SO8) : tauL (tauL D) = tauR D ∧ tauR (tauL D) = D :=
  triality_eq_of_conj (tauL D) (tauR D) D fun b c => by
    have hdot (a : Oct) : dotProduct a ((tauL D).1.mulVec (octConj (octMul b c))) = dotProduct a (octConj (octMul ((tauR D).1.mulVec b) c) + octConj (octMul b (D.1.mulVec c))) := by
      have h := congrArg (dotProduct c) (triality_conj_eq D a b); rw [so8_dot_skew D, dotProduct_add] at h
      rw [dot_octConj_mul_cyc (D.1.mulVec c) a b, show dotProduct c (octConj (octMul ((tauL D).1.mulVec a) b)) = -dotProduct a ((tauL D).1.mulVec (octConj (octMul b c))) by rw [dot_octConj_mul_cyc, dotProduct_comm, so8_dot_skew (tauL D), dotProduct_comm], dot_octConj_mul_cyc c a ((tauR D).1.mulVec b)] at h; rw [dotProduct_add]; linarith
    funext i; simpa [dotProduct_single, one_mul] using hdot (Pi.single i 1)
theorem tauL_tauR (D : SO8) : tauL (tauR D) = D ∧ tauR (tauR D) = tauL D := by have h1 := tauL_tauL (tauL D); rwa [(tauL_tauL D).1, (tauL_tauL D).2] at h1
theorem tauL_lie (D₁ D₂ : SO8) : tauL ⁅D₁, D₂⁆ = ⁅tauL D₁, tauL D₂⁆ ∧ tauR ⁅D₁, D₂⁆ = ⁅tauR D₁, tauR D₂⁆ :=
  triality_eq_of_conj ⁅D₁, D₂⁆ ⁅tauL D₁, tauL D₂⁆ ⁅tauR D₁, tauR D₂⁆ fun b c => by
    change (D₁.1 * D₂.1 - D₂.1 * D₁.1).mulVec (octConj (octMul b c)) = octConj (octMul (((tauL D₁).1 * (tauL D₂).1 - (tauL D₂).1 * (tauL D₁).1).mulVec b) c) + octConj (octMul b (((tauR D₁).1 * (tauR D₂).1 - (tauR D₂).1 * (tauR D₁).1).mulVec c))
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    simp only [triality_conj_eq, Matrix.mulVec_add, sub_eq_add_neg, octMul_add_left, octMul_add_right, octMul_neg_left, octMul_neg_right, octConj_add, octConj_neg]; abel

theorem trace_tauL_mul (D₁ D₂ : SO8) : Matrix.trace ((tauL D₁).1 * (tauL D₂).1) = Matrix.trace (D₁.1 * D₂.1) := by
  have hanti (D : SO8) (p q : Fin 8) : D.1 q p = -D.1 p q := by simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrArg (fun M : Mat8 => M p q) ((Orthogonal.mem_so (Fin 8) ℚ _).mp D.2)
  have hdiag (D : SO8) (p : Fin 8) : D.1 p p = 0 := by linarith [hanti D p p]
  have htr4 (p q r s : Fin 8) (hpq : p ≠ q) (hrs : r ≠ s) : Matrix.trace ((octLCB p * octLB q) * (octLCB r * octLB s)) = (if r = q ∧ s = p then (8 : ℚ) else 0) - (if r = p ∧ s = q then 8 else 0) := by
    have h := congrArg (Int.cast (R := ℚ)) (tr4SumZ_all hpq hrs); push_cast at h; rw [← h]; change ∑ j, ∑ m, (octLCB p * octLB q) j m * (octLCB r * octLB s) m j = _; simp only [tr4SumZ, Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ => by
      rw [Finset.sum_eq_single (octIdx r (octIdx s j)) (fun _ _ hm => by rw [octLCB_mul_octLB_apply r s _ j, if_neg (Ne.symm hm), mul_zero]) (fun h => absurd (Finset.mem_univ _) h), octLCB_mul_octLB_apply p q j _, octLCB_mul_octLB_apply r s _ j, if_pos rfl]
      by_cases h1 : octIdx p (octIdx q (octIdx r (octIdx s j))) = j <;> simp only [h1, ↓reduceIte, Int.cast_mul, Int.cast_zero, zero_mul]; ring
  have hsum : ∑ p, ∑ q, ∑ r, ∑ s, D₁.1 p q * D₂.1 r s * Matrix.trace ((octLCB p * octLB q) * (octLCB r * octLB s)) = 16 * Matrix.trace (D₁.1 * D₂.1) := by
    have hi (p q : Fin 8) : ∑ r, ∑ s, D₁.1 p q * D₂.1 r s * Matrix.trace ((octLCB p * octLB q) * (octLCB r * octLB s)) = 16 * (D₁.1 p q * D₂.1 q p) := by
      by_cases hpq : p = q; · subst hpq; simp [hdiag D₁ p]
      · have heq (r s : Fin 8) : D₁.1 p q * D₂.1 r s * Matrix.trace ((octLCB p * octLB q) * (octLCB r * octLB s)) = (if r = q ∧ s = p then 8 * (D₁.1 p q * D₂.1 q p) else 0) - (if r = p ∧ s = q then 8 * (D₁.1 p q * D₂.1 p q) else 0) := by
          by_cases hrs : r = s
          · subst hrs; have h1 : ¬(r = q ∧ r = p) := fun h => hpq (h.2.symm.trans h.1); have h2 : ¬(r = p ∧ r = q) := fun h => hpq (h.1.symm.trans h.2); simp [hdiag D₂ r, h1, h2]
          · rw [htr4 p q r s hpq hrs]; by_cases h1 : r = q ∧ s = p <;> by_cases h2 : r = p ∧ s = q
            · exact absurd (h2.1.symm.trans h1.1) hpq
            · rcases h1 with ⟨rfl, rfl⟩; simp [h2]; ring
            · rcases h2 with ⟨rfl, rfl⟩; simp [h1]; ring
            · simp [h1, h2]
        simp_rw [heq, Finset.sum_sub_distrib]; have sp (a b : Fin 8) (v : ℚ) : ∑ r : Fin 8, ∑ s : Fin 8, (if r = a ∧ s = b then v else 0) = v := (by rw [Finset.sum_eq_single a (fun _ _ h => Finset.sum_eq_zero fun _ _ => by simp [h]) (fun h => absurd (Finset.mem_univ _) h)]; simp); rw [sp q p, sp p q, hanti D₂ p q]; ring
    simp_rw [hi, ← Finset.mul_sum, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have h4 : ∀ (f : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℚ), (∑ r, ∑ s, ∑ p, ∑ q, f r s p q) = ∑ p, ∑ q, ∑ r, ∑ s, f r s p q := fun f => by have s1 (r : Fin 8) : (∑ s, ∑ p, ∑ q, f r s p q) = ∑ p, ∑ q, ∑ s, f r s p q := (by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm); simp_rw [s1]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  change Matrix.trace (((4 : ℚ)⁻¹ • ∑ p, ∑ q, D₁.1 p q • (octLCB p * octLB q)) * ((4 : ℚ)⁻¹ • ∑ r, ∑ s, D₂.1 r s • (octLCB r * octLB s))) = _
  simp only [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  rw [h4, show (∑ p, ∑ q, ∑ r, ∑ s, (4 : ℚ)⁻¹ * (D₂.1 r s * ((4 : ℚ)⁻¹ * (D₁.1 p q * Matrix.trace ((octLCB p * octLB q) * (octLCB r * octLB s)))))) = (16 : ℚ)⁻¹ * ∑ p, ∑ q, ∑ r, ∑ s, D₁.1 p q * D₂.1 r s * Matrix.trace ((octLCB p * octLB q) * (octLCB r * octLB s)) from by simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring, hsum]; ring
theorem trace_tauR_mul (D₁ D₂ : SO8) : Matrix.trace ((tauR D₁).1 * (tauR D₂).1) = Matrix.trace (D₁.1 * D₂.1) := by rw [← (tauL_tauL D₁).1, ← (tauL_tauL D₂).1, trace_tauL_mul, trace_tauL_mul]

/-! ### 2. Concrete 52-Dim `f4Alg` on `V26 = J₃⁰(𝕆)`, `f4Mat26`, & Jordan Metric -/

def pairSO8 (u w : Oct) : SO8 := ⟨Matrix.of fun i j => 4 * (w i * u j - u i * w j), (Orthogonal.mem_so (Fin 8) ℚ _).mpr <| by ext i j; simp; ring⟩
private lemma pairSO8_mulVec (u w x : Oct) : (pairSO8 u w).1.mulVec x = (4 * dotProduct u x) • w - (4 * dotProduct w x) • u := by funext i; simp only [pairSO8, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
private lemma tau_pairSO8 (op : Oct → Mat8) (B CB : Fin 8 → Mat8) (hsum : ∀ a, op a = ∑ p, a p • B p ∧ op (octConj a) = ∑ p, a p • CB p) (u w : Oct) : (4 : ℚ)⁻¹ • ∑ p, ∑ q, (pairSO8 u w).1 p q • (CB p * B q) = op (octConj w) * op u - op (octConj u) * op w := by rw [(hsum w).2, (hsum u).1, (hsum u).2, (hsum w).1]; simp only [pairSO8, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.smul_sum, ← Finset.sum_sub_distrib]; rw [Finset.sum_comm (f := fun p q => _ - _)]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [← sub_smul]; congr 1; ring
def rotV26 : V26 ≃ₗ[ℚ] V26 := ⟨⟨⟨fun v => (((-v.1.1 + 3 * v.1.2) / 2, (-v.1.1 - v.1.2) / 2), v.2.2.1, v.2.2.2, v.2.1), fun _ _ => by ext <;> simp <;> ring⟩, fun _ _ => by ext <;> simp <;> ring⟩, fun v => (((-v.1.1 - 3 * v.1.2) / 2, (v.1.1 - v.1.2) / 2), v.2.2.2, v.2.1, v.2.2.1), fun _ => by ext <;> simp <;> ring, fun _ => by ext <;> simp <;> ring⟩
def dEnd : SO8 →ₗ[ℚ] Module.End ℚ V26 := ⟨⟨fun D => ⟨⟨fun v => ((0, 0), D.1.mulVec v.2.1, (tauL D).1.mulVec v.2.2.1, (tauR D).1.mulVec v.2.2.2), fun _ _ => by simp [Matrix.mulVec_add]⟩, fun _ _ => by simp [Matrix.mulVec_smul]⟩, fun _ _ => LinearMap.ext fun _ => by simp [Matrix.add_mulVec, map_add]⟩, fun _ _ => LinearMap.ext fun _ => by simp [Matrix.smul_mulVec, map_smul]⟩
def s3End : Oct →ₗ[ℚ] Module.End ℚ V26 :=
  ⟨⟨fun u => ⟨⟨fun v => ((2 * dotProduct u v.2.2.2, 0), -octConj (octMul v.2.2.1 u), octConj (octMul u v.2.1), (-2 * v.1.1) • u),
      fun _ _ => Prod.ext (Prod.ext (by simp [dotProduct_add]; ring) (by simp)) (Prod.ext (by funext i; simp [octMul_add_left, octConj_add]; ring) (Prod.ext (by funext i; simp [octMul_add_right, octConj_add]) (by funext i; simp; ring)))⟩,
      fun _ _ => Prod.ext (Prod.ext (by simp [dotProduct_smul]; ring) (by simp)) (Prod.ext (by funext i; simp [octMul_smul_left, octConj_smul]) (Prod.ext (by funext i; simp [octMul_smul_right, octConj_smul]) (by funext i; simp; ring)))⟩,
    fun _ _ => LinearMap.ext fun _ => Prod.ext (Prod.ext (by simp [add_dotProduct]; ring) (by simp)) (Prod.ext (by funext i; simp [octMul_add_right, octConj_add]; ring) (Prod.ext (by funext i; simp [octMul_add_left, octConj_add]) (by funext i; simp)))⟩,
    fun _ _ => LinearMap.ext fun _ => Prod.ext (Prod.ext (by simp [smul_dotProduct]; ring) (by simp)) (Prod.ext (by funext i; simp [octMul_smul_right, octConj_smul]) (Prod.ext (by funext i; simp [octMul_smul_left, octConj_smul]) (by funext i; simp; ring)))⟩
def s2End : Oct →ₗ[ℚ] Module.End ℚ V26 := rotV26.conj.toLinearMap ∘ₗ s3End
def s1End : Oct →ₗ[ℚ] Module.End ℚ V26 := rotV26.conj.toLinearMap ∘ₗ s2End
def f4ToEnd : F4Param →ₗ[ℚ] Module.End ℚ V26 := dEnd ∘ₗ LinearMap.fst ℚ SO8 _ + s1End ∘ₗ (LinearMap.fst ℚ Oct _ ∘ₗ LinearMap.snd ℚ SO8 _) + s2End ∘ₗ (LinearMap.fst ℚ Oct Oct ∘ₗ LinearMap.snd ℚ Oct _ ∘ₗ LinearMap.snd ℚ SO8 _) + s3End ∘ₗ (LinearMap.snd ℚ Oct Oct ∘ₗ LinearMap.snd ℚ Oct _ ∘ₗ LinearMap.snd ℚ SO8 _)
private lemma conj_mul {U V : Type*} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V] (e : U ≃ₗ[ℚ] V) (F G : Module.End ℚ U) : e.conj (F * G) = e.conj F * e.conj G := LinearMap.ext fun _ => by simp [LinearEquiv.conj_apply]
private lemma rotConj_dEnd (D : SO8) : rotV26.conj (dEnd D) = dEnd (tauL D) := LinearMap.ext fun _ => by simp [LinearEquiv.conj_apply, rotV26, dEnd, (tauL_tauL D).1, (tauL_tauL D).2]
private lemma rotConj_s3End (u : Oct) : rotV26.conj (s3End u) = s2End u := rfl
private lemma rotConj_s2End (u : Oct) : rotV26.conj (s2End u) = s1End u := rfl
private lemma rotConj_s1End (u : Oct) : rotV26.conj (s1End u) = s3End u := LinearMap.ext fun v => by have hr (w : V26) : rotV26 (rotV26 (rotV26 w)) = w := (by ext <;> simp [rotV26] <;> ring); have hri (w : V26) : rotV26.symm (rotV26.symm (rotV26.symm w)) = w := (by ext <;> simp [rotV26] <;> ring); change rotV26 (rotV26 (rotV26 (s3End u (rotV26.symm (rotV26.symm (rotV26.symm v)))))) = s3End u v; rw [hr, hri]
private lemma s2End_apply (u : Oct) (v : V26) : s2End u v = ((-dotProduct u v.2.2.1, -dotProduct u v.2.2.1), octConj (octMul u v.2.2.2), (v.1.1 + 3 * v.1.2) • u, -octConj (octMul v.2.1 u)) := Prod.ext (Prod.ext (by simp [s2End, LinearEquiv.conj_apply, rotV26, s3End]; ring) (by simp [s2End, LinearEquiv.conj_apply, rotV26, s3End]; ring)) (Prod.ext (by simp [s2End, LinearEquiv.conj_apply, rotV26, s3End]) (Prod.ext (by funext i; simp only [s2End, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.conj_apply, rotV26, s3End, LinearEquiv.coe_symm_mk, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]; ring) (by simp [s2End, LinearEquiv.conj_apply, rotV26, s3End])))
private lemma s1End_apply (u : Oct) (v : V26) : s1End u v = ((-dotProduct u v.2.1, dotProduct u v.2.1), (v.1.1 - 3 * v.1.2) • u, -octConj (octMul v.2.2.2 u), octConj (octMul u v.2.2.1)) := Prod.ext (Prod.ext (by simp [s1End, LinearEquiv.conj_apply, rotV26, s2End_apply]; ring) (by simp [s1End, LinearEquiv.conj_apply, rotV26, s2End_apply])) (Prod.ext (by funext i; simp only [s1End, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.conj_apply, rotV26, s2End_apply, LinearEquiv.coe_symm_mk, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]; ring) (Prod.ext (by simp [s1End, LinearEquiv.conj_apply, rotV26, s2End_apply]) (by simp [s1End, LinearEquiv.conj_apply, rotV26, s2End_apply])))

private lemma d_d_lie (D₁ D₂ : SO8) : dEnd D₁ * dEnd D₂ - dEnd D₂ * dEnd D₁ = dEnd ⁅D₁, D₂⁆ := LinearMap.ext fun v => by
  have hmv (A B : SO8) (x : Oct) : A.1.mulVec (B.1.mulVec x) - B.1.mulVec (A.1.mulVec x) = ⁅A, B⁆.1.mulVec x := by change _ = (A.1 * B.1 - B.1 * A.1).mulVec x; rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  refine Prod.ext (Prod.ext (by simp [dEnd]) (by simp [dEnd])) (Prod.ext (hmv D₁ D₂ v.2.1) (Prod.ext (by change (tauL D₁).1.mulVec ((tauL D₂).1.mulVec v.2.2.1) - (tauL D₂).1.mulVec ((tauL D₁).1.mulVec v.2.2.1) = (tauL ⁅D₁, D₂⁆).1.mulVec v.2.2.1; rw [(tauL_lie D₁ D₂).1]; exact hmv (tauL D₁) (tauL D₂) v.2.2.1) (by change (tauR D₁).1.mulVec ((tauR D₂).1.mulVec v.2.2.2) - (tauR D₂).1.mulVec ((tauR D₁).1.mulVec v.2.2.2) = (tauR ⁅D₁, D₂⁆).1.mulVec v.2.2.2; rw [(tauL_lie D₁ D₂).2]; exact hmv (tauR D₁) (tauR D₂) v.2.2.2)))
private lemma d_s3_lie (D : SO8) (u : Oct) : dEnd D * s3End u - s3End u * dEnd D = s3End ((tauR D).1.mulVec u) := LinearMap.ext fun v => by
  have h1 := triality_conj_eq D v.2.2.1 u; have h2 := triality_conj_eq (tauL D) u v.2.1; rw [(tauL_tauL D).1, (tauL_tauL D).2] at h2
  refine Prod.ext (Prod.ext (by simp [dEnd, s3End, so8_dot_skew (tauR D)]) (by simp [dEnd, s3End])) (Prod.ext (by simp only [LinearMap.sub_apply, Module.End.mul_apply, dEnd, s3End, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_sub, Prod.fst_sub, Matrix.mulVec_neg, h1]; abel) (Prod.ext (by simp only [LinearMap.sub_apply, Module.End.mul_apply, dEnd, s3End, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_sub, Prod.fst_sub, h2]; abel) (by simp [dEnd, s3End, Matrix.mulVec_neg, Matrix.mulVec_smul])))
private lemma d_s2_lie (D : SO8) (u : Oct) : dEnd D * s2End u - s2End u * dEnd D = s2End ((tauL D).1.mulVec u) := by simpa [map_sub, conj_mul, rotConj_dEnd, rotConj_s3End, (tauL_tauR D).1, (tauL_tauR D).2] using congrArg rotV26.conj (d_s3_lie (tauR D) u)
private lemma d_s1_lie (D : SO8) (u : Oct) : dEnd D * s1End u - s1End u * dEnd D = s1End (D.1.mulVec u) := by simpa [map_sub, conj_mul, rotConj_dEnd, rotConj_s2End, (tauL_tauR D).1, (tauL_tauL _).2] using congrArg rotV26.conj (d_s2_lie (tauR D) u)
private lemma s3_s3_lie (u w : Oct) : s3End u * s3End w - s3End w * s3End u = dEnd (tauL (pairSO8 u w)) := LinearMap.ext fun v => by
  have hL : -octConj (octMul (octConj (octMul w v.2.1)) u) + octConj (octMul (octConj (octMul u v.2.1)) w) = (tauL (pairSO8 u w)).1.mulVec v.2.1 := by rw [octConj_mul, octConj_conj, octConj_mul, octConj_conj, show (tauL (pairSO8 u w)).1 = _ from tau_pairSO8 octL octLB octLCB octL_eq_sum u w, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, octL_mulVec, octL_mulVec, octL_mulVec, octL_mulVec]; abel
  have hR : -octConj (octMul u (octConj (octMul v.2.2.1 w))) + octConj (octMul w (octConj (octMul v.2.2.1 u))) = (tauR (pairSO8 u w)).1.mulVec v.2.2.1 := by rw [octConj_mul, octConj_conj, octConj_mul, octConj_conj, show (tauR (pairSO8 u w)).1 = _ from tau_pairSO8 octR octRB octRCB octR_eq_sum u w, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, octR_mulVec, octR_mulVec, octR_mulVec, octR_mulVec]; abel
  refine Prod.ext (Prod.ext (by simp [s3End, dEnd, dotProduct_smul, dotProduct_comm u w]) (by simp [s3End, dEnd])) (Prod.ext (by change -octConj (octMul (octConj (octMul w v.2.1)) u) - -octConj (octMul (octConj (octMul u v.2.1)) w) = _; rw [sub_neg_eq_add]; exact hL) (Prod.ext (by change octConj (octMul u (-octConj (octMul v.2.2.1 w))) - octConj (octMul w (-octConj (octMul v.2.2.1 u))) = (tauL (tauL (pairSO8 u w))).1.mulVec v.2.2.1; rw [octMul_neg_right, octMul_neg_right, octConj_neg, octConj_neg, sub_neg_eq_add, (tauL_tauL _).1]; exact hR) (by change (-2 * (2 * dotProduct w v.2.2.2)) • u - (-2 * (2 * dotProduct u v.2.2.2)) • w = (tauR (tauL (pairSO8 u w))).1.mulVec v.2.2.2; rw [(tauL_tauL _).2, pairSO8_mulVec]; funext i; simp; ring)))
private lemma s2_s2_lie (u w : Oct) : s2End u * s2End w - s2End w * s2End u = dEnd (tauR (pairSO8 u w)) := by simpa [map_sub, conj_mul, rotConj_s3End, rotConj_dEnd, (tauL_tauL _).1] using congrArg rotV26.conj (s3_s3_lie u w)
private lemma s1_s1_lie (u w : Oct) : s1End u * s1End w - s1End w * s1End u = dEnd (pairSO8 u w) := by simpa [map_sub, conj_mul, rotConj_s2End, rotConj_dEnd, (tauL_tauR _).1] using congrArg rotV26.conj (s2_s2_lie u w)
private lemma s1_s2_lie (u w : Oct) : s1End u * s2End w - s2End w * s1End u = -s3End (octConj (octMul u w)) := LinearMap.ext fun v => by
  have hd1 : dotProduct u (octConj (octMul w v.2.2.2)) = dotProduct (octConj (octMul u w)) v.2.2.2 := by rw [dot_octConj_mul_cyc, dot_octConj_mul_cyc, dotProduct_comm]
  have hd2 : dotProduct w (octConj (octMul v.2.2.2 u)) = dotProduct (octConj (octMul u w)) v.2.2.2 := by rw [dot_octConj_mul_cyc, dotProduct_comm]
  have h1 : (2 * dotProduct w v.2.2.1) • u - octConj (octMul w (octConj (octMul u v.2.2.1))) = octConj (octMul v.2.2.1 (octConj (octMul u w))) := by rw [octConj_mul, octConj_conj, octConj_mul, octConj_conj]; have ha := congrArg (fun M : Mat8 => M.mulVec u) (octR_alt_tr w v.2.2.1).1; simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, octR_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at ha; funext i; have hi := congrFun ha i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hi ⊢; linarith
  have h2 : octConj (octMul (octConj (octMul v.2.1 w)) u) - (2 * dotProduct u v.2.1) • w = -octConj (octMul (octConj (octMul u w)) v.2.1) := by rw [octConj_mul, octConj_conj, octConj_mul, octConj_conj]; have ha := congrArg (fun M : Mat8 => M.mulVec w) (octL_alt_tr u v.2.1).1; simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, octL_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at ha; funext i; have hi := congrFun ha i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.neg_apply] at hi ⊢; linarith
  refine Prod.ext (Prod.ext (by simp [s1End_apply, s2End_apply, s3End, dotProduct_neg, hd1, hd2]; ring) (by simp [s1End_apply, s2End_apply, s3End, dotProduct_neg, hd1, hd2])) (Prod.ext (by simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply, s1End_apply, s2End_apply, s3End, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_sub, Prod.fst_sub, Prod.snd_neg, Prod.fst_neg, neg_neg]; rw [show -dotProduct w v.2.2.1 - 3 * -dotProduct w v.2.2.1 = 2 * dotProduct w v.2.2.1 by ring]; exact h1) (Prod.ext (by simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply, s1End_apply, s2End_apply, s3End, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_sub, Prod.fst_sub, Prod.snd_neg, Prod.fst_neg, octMul_neg_left, octConj_neg, neg_neg]; rw [show -dotProduct u v.2.1 + 3 * dotProduct u v.2.1 = 2 * dotProduct u v.2.1 by ring]; exact h2) (by simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply, s1End_apply, s2End_apply, s3End, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_sub, Prod.snd_neg, octMul_smul_right, octMul_smul_left, octConj_smul]; funext i; simp; ring)))
private lemma s3_s1_lie (u w : Oct) : s3End u * s1End w - s1End w * s3End u = -s2End (octConj (octMul u w)) := by simpa [map_sub, map_neg, conj_mul, rotConj_s1End, rotConj_s2End, rotConj_s3End] using congrArg rotV26.conj (s1_s2_lie u w)
private lemma s2_s3_lie (u w : Oct) : s2End u * s3End w - s3End w * s2End u = -s1End (octConj (octMul u w)) := by simpa [map_sub, map_neg, conj_mul, rotConj_s1End, rotConj_s2End, rotConj_s3End] using congrArg rotV26.conj (s3_s1_lie u w)

private def f4Br (p q : F4Param) : F4Param := (⁅p.1, q.1⁆ + pairSO8 p.2.1 q.2.1 + tauR (pairSO8 p.2.2.1 q.2.2.1) + tauL (pairSO8 p.2.2.2 q.2.2.2), p.1.1.mulVec q.2.1 - q.1.1.mulVec p.2.1 - octConj (octMul p.2.2.1 q.2.2.2) + octConj (octMul q.2.2.1 p.2.2.2), (tauL p.1).1.mulVec q.2.2.1 - (tauL q.1).1.mulVec p.2.2.1 - octConj (octMul p.2.2.2 q.2.1) + octConj (octMul q.2.2.2 p.2.1), (tauR p.1).1.mulVec q.2.2.2 - (tauR q.1).1.mulVec p.2.2.2 - octConj (octMul p.2.1 q.2.2.1) + octConj (octMul q.2.1 p.2.2.1))
private lemma f4ToEnd_lie (p q : F4Param) : f4ToEnd p * f4ToEnd q - f4ToEnd q * f4ToEnd p = f4ToEnd (f4Br p q) := by
  change (dEnd p.1 + s1End p.2.1 + s2End p.2.2.1 + s3End p.2.2.2) * (dEnd q.1 + s1End q.2.1 + s2End q.2.2.1 + s3End q.2.2.2) - (dEnd q.1 + s1End q.2.1 + s2End q.2.2.1 + s3End q.2.2.2) * (dEnd p.1 + s1End p.2.1 + s2End p.2.2.1 + s3End p.2.2.2) = dEnd (f4Br p q).1 + s1End (f4Br p q).2.1 + s2End (f4Br p q).2.2.1 + s3End (f4Br p q).2.2.2
  rw [show (dEnd p.1 + s1End p.2.1 + s2End p.2.2.1 + s3End p.2.2.2) * (dEnd q.1 + s1End q.2.1 + s2End q.2.2.1 + s3End q.2.2.2) - (dEnd q.1 + s1End q.2.1 + s2End q.2.2.1 + s3End q.2.2.2) * (dEnd p.1 + s1End p.2.1 + s2End p.2.2.1 + s3End p.2.2.2) = (dEnd p.1 * dEnd q.1 - dEnd q.1 * dEnd p.1) + (s1End p.2.1 * s1End q.2.1 - s1End q.2.1 * s1End p.2.1) + (s2End p.2.2.1 * s2End q.2.2.1 - s2End q.2.2.1 * s2End p.2.2.1) + (s3End p.2.2.2 * s3End q.2.2.2 - s3End q.2.2.2 * s3End p.2.2.2) + (dEnd p.1 * s1End q.2.1 - s1End q.2.1 * dEnd p.1) - (dEnd q.1 * s1End p.2.1 - s1End p.2.1 * dEnd q.1) + (s2End p.2.2.1 * s3End q.2.2.2 - s3End q.2.2.2 * s2End p.2.2.1) - (s2End q.2.2.1 * s3End p.2.2.2 - s3End p.2.2.2 * s2End q.2.2.1) + (dEnd p.1 * s2End q.2.2.1 - s2End q.2.2.1 * dEnd p.1) - (dEnd q.1 * s2End p.2.2.1 - s2End p.2.2.1 * dEnd q.1) + (s3End p.2.2.2 * s1End q.2.1 - s1End q.2.1 * s3End p.2.2.2) - (s3End q.2.2.2 * s1End p.2.1 - s1End p.2.1 * s3End q.2.2.2) + (dEnd p.1 * s3End q.2.2.2 - s3End q.2.2.2 * dEnd p.1) - (dEnd q.1 * s3End p.2.2.2 - s3End p.2.2.2 * dEnd q.1) + (s1End p.2.1 * s2End q.2.2.1 - s2End q.2.2.1 * s1End p.2.1) - (s1End q.2.1 * s2End p.2.2.1 - s2End p.2.2.1 * s1End q.2.1) by simp only [add_mul, mul_add]; abel, d_d_lie, s1_s1_lie, s2_s2_lie, s3_s3_lie, d_s1_lie, d_s1_lie, s2_s3_lie, s2_s3_lie, d_s2_lie, d_s2_lie, s3_s1_lie, s3_s1_lie, d_s3_lie, d_s3_lie, s1_s2_lie, s1_s2_lie]; simp only [f4Br, map_add, map_sub]; abel
private lemma f4ToEnd_injective : Function.Injective f4ToEnd := fun p₁ p₂ h => by
  suffices ∀ p : F4Param, f4ToEnd p = 0 → p = 0 from sub_eq_zero.mp (this (p₁ - p₂) (by rw [map_sub, h, sub_self]))
  rintro ⟨D, u₁, u₂, u₃⟩ hp; have hv (v : V26) : dEnd D v + s1End u₁ v + s2End u₂ v + s3End u₃ v = 0 := congrArg (fun F : Module.End ℚ V26 => F v) hp
  have hu₁ : u₁ = 0 := by simpa [dEnd, s1End_apply, s2End_apply, s3End] using congrArg (fun v : V26 => v.2.1) (hv ((1, 0), 0, 0, 0))
  have hu₂ : u₂ = 0 := by simpa [dEnd, s1End_apply, s2End_apply, s3End] using congrArg (fun v : V26 => v.2.2.1) (hv ((1, 0), 0, 0, 0))
  have hu₃ : u₃ = 0 := by have h := congrArg (fun v : V26 => v.2.2.2) (hv ((1, 0), 0, 0, 0)); simp [dEnd, s1End_apply, s2End_apply, s3End] at h; funext i; linarith [congrFun h i]
  have hD : D = 0 := Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by have h := congrArg (fun v : V26 => v.2.1) (hv ((0, 0), Pi.single j 1, 0, 0)); simp [dEnd, s3End, hu₁, hu₂, hu₃] at h; change D.1.mulVec (Pi.single j 1) = (0 : Mat8).mulVec (Pi.single j 1); rw [Matrix.mulVec_single_one, Matrix.zero_mulVec]; exact h
  simp [hD, hu₁, hu₂, hu₃]

/-- **Concrete 52-Dimensional Exceptional Lie Algebra `f₄ = Der(J₃(𝕆))`** on `V26 = J₃⁰(𝕆)`. -/
def f4Alg : LieSubalgebra ℚ (Module.End ℚ V26) := { carrier := Set.range f4ToEnd, zero_mem' := ⟨0, map_zero f4ToEnd⟩, add_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p + q, map_add f4ToEnd p q⟩, smul_mem' := by rintro c _ ⟨p, rfl⟩; exact ⟨c • p, map_smul f4ToEnd c p⟩, lie_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨f4Br p q, (f4ToEnd_lie p q).symm⟩ }
def f4Equiv : f4Alg ≃ₗ[ℚ] F4Param := (LinearEquiv.ofBijective ({ toFun := fun p => ⟨f4ToEnd p, ⟨p, rfl⟩⟩, map_add' := fun _ _ => Subtype.ext (map_add f4ToEnd _ _), map_smul' := fun _ _ => Subtype.ext (map_smul f4ToEnd _ _) } : F4Param →ₗ[ℚ] f4Alg) ⟨fun _ _ h => f4ToEnd_injective (congrArg Subtype.val h), fun ⟨_, p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩).symm
def so8EquivUpper : SO8 ≃ₗ[ℚ] ({ p : Fin 8 × Fin 8 // p.1 < p.2 } → ℚ) :=
  ⟨⟨⟨fun D p => D.1 p.1.1 p.1.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun c => ⟨Matrix.of fun i j => if h : i < j then c ⟨(i, j), h⟩ else if h' : j < i then -c ⟨(j, i), h'⟩ else 0, (Orthogonal.mem_so (Fin 8) ℚ _).mpr <| by ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]; split_ifs <;> first | omega | simp⟩,
   fun D => Subtype.ext <| (by
     have hsk := (Orthogonal.mem_so (Fin 8) ℚ _).mp D.2; ext i j; simp only [Matrix.of_apply]; split_ifs with h1 h2
     · rfl
     · simpa [Matrix.transpose_apply, Matrix.neg_apply] using (congrArg (fun M : Mat8 => M j i) hsk).symm
     · have hij : i = j := le_antisymm (not_lt.mp h2) (not_lt.mp h1); subst hij; have h := congrArg (fun M : Mat8 => M i i) hsk; simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; linarith), fun c => by funext ⟨⟨i, j⟩, hij⟩; simp [hij]⟩
instance : Module.Finite ℚ SO8 := Module.Finite.equiv so8EquivUpper.symm
instance : Module.Finite ℚ f4Alg := Module.Finite.equiv f4Equiv.symm
theorem finrank_V26 : Module.finrank ℚ V26 = 26 := by simp [Module.finrank_prod]
theorem finrank_SO8 : Module.finrank ℚ SO8 = 28 := by rw [so8EquivUpper.finrank_eq, Module.finrank_fintype_fun_eq_card]; decide
theorem finrank_f4Alg : Module.finrank ℚ f4Alg = 52 := by rw [f4Equiv.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, finrank_SO8, Module.finrank_fin_fun]
def f4FundRep : f4Alg →ₗ⁅ℚ⁆ Module.End ℚ V26 := f4Alg.incl
def f4AdjRep : f4Alg →ₗ⁅ℚ⁆ Module.End ℚ f4Alg := LieAlgebra.ad ℚ f4Alg
def dOp (D : SO8) : f4Alg := f4Equiv.symm (D, 0, 0, 0)
def s1Op (u : Oct) : f4Alg := f4Equiv.symm (0, u, 0, 0)
def s2Op (u : Oct) : f4Alg := f4Equiv.symm (0, 0, u, 0)
def s3Op (u : Oct) : f4Alg := f4Equiv.symm (0, 0, 0, u)
private lemma f4Equiv_lie (X Y : f4Alg) : f4Equiv ⁅X, Y⁆ = f4Br (f4Equiv X) (f4Equiv Y) := by apply f4Equiv.symm.injective; rw [LinearEquiv.symm_apply_apply]; apply Subtype.ext; have hX := congrArg Subtype.val (f4Equiv.symm_apply_apply X); have hY := congrArg Subtype.val (f4Equiv.symm_apply_apply Y); change X.1 * Y.1 - Y.1 * X.1 = f4ToEnd (f4Br (f4Equiv X) (f4Equiv Y)); rw [← hX, ← hY]; exact f4ToEnd_lie (f4Equiv X) (f4Equiv Y)

/-- Coordinate isomorphism `V26 ≃ₗ[ℚ] (Fin 26 → ℚ)` and faithful `26×26` matrix rep `f4Mat26`. -/
def v26EquivFin26 : V26 ≃ₗ[ℚ] (Fin 26 → ℚ) :=
  ⟨⟨⟨fun v i => if h0 : i.1 = 0 then v.1.1 else if h1 : i.1 = 1 then v.1.2 else if h2 : i.1 < 10 then v.2.1 ⟨i.1 - 2, by omega⟩ else if h3 : i.1 < 18 then v.2.2.1 ⟨i.1 - 10, by omega⟩ else v.2.2.2 ⟨i.1 - 18, by omega⟩, fun _ _ => by funext i; simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; split_ifs <;> rfl⟩, fun _ _ => by funext i; simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]; split_ifs <;> rfl⟩,
   fun f => ((f 0, f 1), fun j => f ⟨j.1 + 2, by omega⟩, fun j => f ⟨j.1 + 10, by omega⟩, fun j => f ⟨j.1 + 18, by omega⟩), fun _ => by ext <;> simp, fun f => by funext i; dsimp only; split_ifs with h0 h1 h2 h3 <;> exact congrArg f (Fin.ext (by simp; omega))⟩
def v26Basis : Module.Basis (Fin 26) ℚ V26 := (Pi.basisFun ℚ (Fin 26)).map v26EquivFin26.symm
def f4Mat26 : f4Alg →ₗ⁅ℚ⁆ Matrix (Fin 26) (Fin 26) ℚ := (LinearMap.toMatrixAlgEquiv v26Basis).toAlgHom.toLieHom.comp f4FundRep
theorem f4Mat26_injective : Function.Injective f4Mat26 := (LinearMap.toMatrixAlgEquiv v26Basis).injective.comp Subtype.val_injective
theorem f4Mat26_trace_mul (X Y : f4Alg) : Matrix.trace (f4Mat26 X * f4Mat26 Y) = LinearMap.trace ℚ V26 (f4FundRep X * f4FundRep Y) := by change Matrix.trace (LinearMap.toMatrixAlgEquiv v26Basis (f4FundRep X) * LinearMap.toMatrixAlgEquiv v26Basis (f4FundRep Y)) = _; rw [← map_mul, LinearMap.trace_eq_matrix_trace ℚ v26Basis]; rfl

/-- Positive-definite invariant Jordan trace bilinear form on `V26 = J₃⁰(𝕆)`. -/
def jordanBilin : LinearMap.BilinForm ℚ V26 := LinearMap.mk₂ ℚ (fun u v => u.1.1 * v.1.1 + 3 * u.1.2 * v.1.2 + dotProduct u.2.1 v.2.1 + dotProduct u.2.2.1 v.2.2.1 + dotProduct u.2.2.2 v.2.2.2) (fun _ _ _ => by simp [add_dotProduct]; ring) (fun _ _ _ => by simp [smul_dotProduct]; ring) (fun _ _ _ => by simp [dotProduct_add]; ring) (fun _ _ _ => by simp [dotProduct_smul]; ring)
private lemma sum_sq_zero {n : ℕ} {x : Fin n → ℚ} (h : dotProduct x x = 0) : x = 0 := by funext i; exact mul_self_eq_zero.mp (le_antisymm (h ▸ Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)) (mul_self_nonneg (x i)))
theorem jordanBilin_nondegenerate : jordanBilin.Nondegenerate := by
  have hsep : ∀ u : V26, (∀ v : V26, jordanBilin u v = 0) → u = 0 := fun u hu => by
    have h0 := hu u; change u.1.1 * u.1.1 + 3 * u.1.2 * u.1.2 + dotProduct u.2.1 u.2.1 + dotProduct u.2.2.1 u.2.2.1 + dotProduct u.2.2.2 u.2.2.2 = 0 at h0
    have hnn (x : Oct) : 0 ≤ dotProduct x x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _; have h1 := mul_self_nonneg u.1.1; have h2 := mul_self_nonneg u.1.2; have h3 := hnn u.2.1; have h4 := hnn u.2.2.1; have h5 := hnn u.2.2.2
    exact Prod.ext (Prod.ext (mul_self_eq_zero.mp (by linarith)) (mul_self_eq_zero.mp (by linarith))) (Prod.ext (sum_sq_zero (by linarith)) (Prod.ext (sum_sq_zero (by linarith)) (sum_sq_zero (by linarith))))
  exact ⟨hsep, fun u hu => hsep u fun v => by rw [show jordanBilin u v = jordanBilin v u by simp only [jordanBilin, LinearMap.mk₂_apply, dotProduct_comm]; ring]; exact hu v⟩
theorem jordanBilin_f4_inv (X : f4Alg) (u v : V26) : jordanBilin (f4FundRep X u) v + jordanBilin u (f4FundRep X v) = 0 := by
  have hrot (a b : V26) : jordanBilin (rotV26 a) (rotV26 b) = jordanBilin a b := by simp only [jordanBilin, rotV26, LinearMap.mk₂_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]; ring
  have hd (D : SO8) (a b : V26) : jordanBilin (dEnd D a) b + jordanBilin a (dEnd D b) = 0 := by simp only [jordanBilin, dEnd, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk, so8_dot_skew]; ring
  have hs3 (w : Oct) (a b : V26) : jordanBilin (s3End w a) b + jordanBilin a (s3End w b) = 0 := by
    have h1 : dotProduct (octConj (octMul a.2.2.1 w)) b.2.1 = dotProduct a.2.2.1 (octConj (octMul w b.2.1)) := (by rw [dotProduct_comm, dot_octConj_mul_cyc]); have h2 : dotProduct (octConj (octMul w a.2.1)) b.2.2.1 = dotProduct a.2.1 (octConj (octMul b.2.2.1 w)) := (by rw [dotProduct_comm, dot_octConj_mul_cyc, dot_octConj_mul_cyc])
    simp only [jordanBilin, s3End, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_neg, neg_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_comm a.2.2.2 w, h1, h2]; ring
  have hconj (F : Module.End ℚ V26) (hF : ∀ a b, jordanBilin (F a) b + jordanBilin a (F b) = 0) (a b : V26) : jordanBilin (rotV26.conj F a) b + jordanBilin a (rotV26.conj F b) = 0 := by have h := hF (rotV26.symm a) (rotV26.symm b); rw [← hrot (F (rotV26.symm a)), ← hrot (rotV26.symm a)] at h; simpa [LinearEquiv.conj_apply] using h
  obtain ⟨⟨D, u₁, u₂, u₃⟩, rfl⟩ := f4Equiv.symm.surjective X; change jordanBilin ((dEnd D + s1End u₁ + s2End u₂ + s3End u₃) u) v + jordanBilin u ((dEnd D + s1End u₁ + s2End u₂ + s3End u₃) v) = 0
  have hL : jordanBilin ((dEnd D + s1End u₁ + s2End u₂ + s3End u₃) u) v = jordanBilin (dEnd D u) v + jordanBilin (s1End u₁ u) v + jordanBilin (s2End u₂ u) v + jordanBilin (s3End u₃ u) v := (by simp [map_add])
  have hR : jordanBilin u ((dEnd D + s1End u₁ + s2End u₂ + s3End u₃) v) = jordanBilin u (dEnd D v) + jordanBilin u (s1End u₁ v) + jordanBilin u (s2End u₂ v) + jordanBilin u (s3End u₃ v) := (by simp [map_add])
  have h1 : jordanBilin (s1End u₁ u) v + jordanBilin u (s1End u₁ v) = 0 := hconj (s2End u₁) (hconj (s3End u₁) (hs3 u₁)) u v
  have h2 : jordanBilin (s2End u₂ u) v + jordanBilin u (s2End u₂ v) = 0 := hconj (s3End u₂) (hs3 u₂) u v; rw [hL, hR]; linarith [hd D u v, h1, h2, hs3 u₃ u v]

/-! ### 3. Exact Killing Form (`3 · Tr₂₆`), `[LieAlgebra.IsKilling ℚ f4Alg]` & Cubic Vanishing -/

private lemma trace_prod_blocks {U V : Type*} [AddCommGroup U] [Module ℚ U] [Module.Finite ℚ U] [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] (F : Module.End ℚ (U × V)) : LinearMap.trace ℚ (U × V) F = LinearMap.trace ℚ U (LinearMap.fst ℚ U V ∘ₗ (F ∘ₗ LinearMap.inl ℚ U V)) + LinearMap.trace ℚ V (LinearMap.snd ℚ U V ∘ₗ (F ∘ₗ LinearMap.inr ℚ U V)) := by
  have h : F = (F ∘ₗ LinearMap.inl ℚ U V) ∘ₗ LinearMap.fst ℚ U V + (F ∘ₗ LinearMap.inr ℚ U V) ∘ₗ LinearMap.snd ℚ U V := LinearMap.ext fun ⟨_, _⟩ => by simp [← map_add]
  have h1 : LinearMap.trace ℚ (U × V) ((F ∘ₗ LinearMap.inl ℚ U V) ∘ₗ LinearMap.fst ℚ U V) = LinearMap.trace ℚ U (LinearMap.fst ℚ U V ∘ₗ (F ∘ₗ LinearMap.inl ℚ U V)) := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.trace_comp_comm ℚ (U × V) U) (F ∘ₗ LinearMap.inl ℚ U V)) (LinearMap.fst ℚ U V)
  have h2 : LinearMap.trace ℚ (U × V) ((F ∘ₗ LinearMap.inr ℚ U V) ∘ₗ LinearMap.snd ℚ U V) = LinearMap.trace ℚ V (LinearMap.snd ℚ U V ∘ₗ (F ∘ₗ LinearMap.inr ℚ U V)) := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.trace_comp_comm ℚ (U × V) V) (F ∘ₗ LinearMap.inr ℚ U V)) (LinearMap.snd ℚ U V)
  conv_lhs => rw [h]
  rw [map_add, h1, h2]
private lemma trace_prodMap {U V : Type*} [AddCommGroup U] [Module ℚ U] [Module.Finite ℚ U] [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] (f : Module.End ℚ U) (g : Module.End ℚ V) : LinearMap.trace ℚ (U × V) (LinearMap.prodMap f g) = LinearMap.trace ℚ U f + LinearMap.trace ℚ V g := by rw [trace_prod_blocks]; rfl
private lemma trace_conj_eq {U V : Type*} [AddCommGroup U] [Module ℚ U] [Module.Finite ℚ U] [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] (e : U ≃ₗ[ℚ] V) (F : Module.End ℚ U) (G : Module.End ℚ V) (h : ∀ x, e (F x) = G (e x)) : LinearMap.trace ℚ U F = LinearMap.trace ℚ V G := by rw [← LinearMap.trace_conj' F e]; congr 1; exact LinearMap.ext fun y => by simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, h, e.apply_symm_apply]
private def b1 {A B C D : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C] [AddCommGroup D] [Module ℚ D] (F : Module.End ℚ (A × B × C × D)) : Module.End ℚ A := LinearMap.fst ℚ A _ ∘ₗ F ∘ₗ LinearMap.inl ℚ A _
private def b2 {A B C D : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C] [AddCommGroup D] [Module ℚ D] (F : Module.End ℚ (A × B × C × D)) : Module.End ℚ B := LinearMap.fst ℚ B _ ∘ₗ LinearMap.snd ℚ A _ ∘ₗ F ∘ₗ LinearMap.inr ℚ A _ ∘ₗ LinearMap.inl ℚ B _
private def b3 {A B C D : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C] [AddCommGroup D] [Module ℚ D] (F : Module.End ℚ (A × B × C × D)) : Module.End ℚ C := LinearMap.fst ℚ C D ∘ₗ LinearMap.snd ℚ B _ ∘ₗ LinearMap.snd ℚ A _ ∘ₗ F ∘ₗ LinearMap.inr ℚ A _ ∘ₗ LinearMap.inr ℚ B _ ∘ₗ LinearMap.inl ℚ C D
private def b4 {A B C D : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C] [AddCommGroup D] [Module ℚ D] (F : Module.End ℚ (A × B × C × D)) : Module.End ℚ D := LinearMap.snd ℚ C D ∘ₗ LinearMap.snd ℚ B _ ∘ₗ LinearMap.snd ℚ A _ ∘ₗ F ∘ₗ LinearMap.inr ℚ A _ ∘ₗ LinearMap.inr ℚ B _ ∘ₗ LinearMap.inr ℚ C D
private lemma trace_prod4 {A B C D : Type*} [AddCommGroup A] [Module ℚ A] [Module.Finite ℚ A] [AddCommGroup B] [Module ℚ B] [Module.Finite ℚ B] [AddCommGroup C] [Module ℚ C] [Module.Finite ℚ C] [AddCommGroup D] [Module ℚ D] [Module.Finite ℚ D] (F : Module.End ℚ (A × B × C × D)) : LinearMap.trace ℚ (A × B × C × D) F = LinearMap.trace ℚ A (b1 F) + LinearMap.trace ℚ B (b2 F) + LinearMap.trace ℚ C (b3 F) + LinearMap.trace ℚ D (b4 F) := by rw [trace_prod_blocks, trace_prod_blocks, trace_prod_blocks, add_assoc, add_assoc]; rfl
private def Sym8 : Submodule ℚ Mat8 := { carrier := { M | Mᵀ = M }, zero_mem' := Matrix.transpose_zero, add_mem' := fun {A B} hA hB => by change (A + B)ᵀ = A + B; rw [Matrix.transpose_add, hA, hB], smul_mem' := fun c {A} hA => by change (c • A)ᵀ = c • A; rw [Matrix.transpose_smul, hA] }
private def mat8SymSOEquiv : Mat8 ≃ₗ[ℚ] Sym8 × SO8 :=
  ⟨⟨⟨fun M => (⟨(2 : ℚ)⁻¹ • (M + Mᵀ), by change ((2 : ℚ)⁻¹ • (M + Mᵀ))ᵀ = _; rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]⟩, ⟨(2 : ℚ)⁻¹ • (M - Mᵀ), (Orthogonal.mem_so (Fin 8) ℚ _).mpr <| by rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose, ← smul_neg, neg_sub]⟩),
    fun _ _ => Prod.ext (Subtype.ext <| by ext i j; simp [Matrix.transpose_add, smul_add]; ring) (Subtype.ext <| by ext i j; simp [Matrix.transpose_add, smul_add]; ring)⟩, fun _ _ => Prod.ext (Subtype.ext <| by ext i j; simp [Matrix.transpose_smul, smul_smul, mul_comm]; ring) (Subtype.ext <| by ext i j; simp [Matrix.transpose_smul, smul_smul, mul_comm]; ring)⟩,
   fun p => p.1.1 + p.2.1, fun M => by ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring, fun ⟨⟨S, hS⟩, ⟨A, hA⟩⟩ => by have hS' : Sᵀ = S := hS; have hA' : Aᵀ = -A := (Orthogonal.mem_so (Fin 8) ℚ A).mp hA; refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> (ext i j; simp only [Matrix.transpose_add, hS', hA', Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]; ring)⟩
private def lrMap8 (A B : Mat8) : Module.End ℚ Mat8 := ⟨⟨fun M => A * M * B, fun _ _ => by simp [mul_add, add_mul]⟩, fun _ _ => by simp⟩
private def transMap8 : Module.End ℚ Mat8 := ⟨⟨fun M => Mᵀ, fun _ _ => Matrix.transpose_add _ _⟩, fun _ _ => Matrix.transpose_smul _ _⟩
private lemma trace_mat8_eq_sum (F : Module.End ℚ Mat8) : LinearMap.trace ℚ Mat8 F = ∑ i : Fin 8, ∑ j : Fin 8, F (Matrix.single i j 1) i j := by
  let e : Mat8 ≃ₗ[ℚ] (Fin 8 × Fin 8 → ℚ) := ⟨⟨⟨fun M p => M p.1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun f i j => f (i, j), fun _ => rfl, fun _ => rfl⟩
  rw [← LinearMap.trace_conj' F e, LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ (Fin 8 × Fin 8)), Matrix.trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hs : e.symm (Pi.single (i, j) (1 : ℚ)) = Matrix.single i j (1 : ℚ) := (by ext a b; change (Pi.single (M := fun _ => ℚ) (i, j) (1 : ℚ)) (a, b) = _; by_cases ha : i = a <;> by_cases hb : j = b <;> simp [Matrix.single, ha, hb, eq_comm, Prod.ext_iff]); change (e (F (e.symm (Pi.single (i, j) (1 : ℚ))))) (i, j) = _; rw [hs]; rfl
private lemma lrMap8_single (A B : Mat8) (i j a b : Fin 8) : lrMap8 A B (Matrix.single i j (1 : ℚ)) a b = A a i * B j b := by change ((A * Matrix.single i j (1 : ℚ)) * B) a b = _; simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply]; rw [Finset.sum_eq_single j (fun _ _ h => by rw [Finset.sum_eq_zero fun _ _ => by simp [h.symm], zero_mul]) (fun h => absurd (Finset.mem_univ _) h), Finset.sum_eq_single i (fun _ _ h => by simp [h.symm]) (fun h => absurd (Finset.mem_univ _) h)]; simp
private lemma trace_lrMap8 (A B : Mat8) : LinearMap.trace ℚ Mat8 (lrMap8 A B) = Matrix.trace A * Matrix.trace B := by rw [trace_mat8_eq_sum]; simp_rw [lrMap8_single, ← Finset.mul_sum, ← Finset.sum_mul]; rfl
private lemma trace_trans_lrMap8 (A B : Mat8) : LinearMap.trace ℚ Mat8 (transMap8 * lrMap8 A B) = Matrix.trace (A * Bᵀ) := by rw [trace_mat8_eq_sum]; simp_rw [show ∀ i j : Fin 8, (transMap8 * lrMap8 A B) (Matrix.single i j 1) i j = A j i * Bᵀ i j from fun i j => lrMap8_single A B i j j i]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by simp [Matrix.mul_apply]
private lemma trace_so8_of_mat8 (F : Module.End ℚ Mat8) (FA : Module.End ℚ SO8) (hS : ∀ M ∈ Sym8, F M ∈ Sym8) (hA : ∀ A : SO8, F A.1 = (FA A).1) : LinearMap.trace ℚ SO8 FA = (LinearMap.trace ℚ Mat8 F - LinearMap.trace ℚ Mat8 (transMap8 * F)) / 2 := by
  let FS : Module.End ℚ Sym8 := LinearMap.restrict F fun _ hM => hS _ hM
  have ht1 : LinearMap.trace ℚ Mat8 F = LinearMap.trace ℚ Sym8 FS + LinearMap.trace ℚ SO8 FA := by rw [← LinearMap.trace_conj' F mat8SymSOEquiv, show mat8SymSOEquiv.conj F = LinearMap.prodMap FS FA from LinearMap.ext fun ⟨s, a⟩ => by change mat8SymSOEquiv (F (s.1 + a.1)) = (FS s, FA a); rw [map_add, show F s.1 = (FS s).1 from rfl, hA a]; exact mat8SymSOEquiv.right_inv (FS s, FA a), trace_prodMap]
  have ht2 : LinearMap.trace ℚ Mat8 (transMap8 * F) = LinearMap.trace ℚ Sym8 FS - LinearMap.trace ℚ SO8 FA := by rw [← LinearMap.trace_conj' (transMap8 * F) mat8SymSOEquiv, show mat8SymSOEquiv.conj (transMap8 * F) = LinearMap.prodMap FS (-FA) from LinearMap.ext fun ⟨s, a⟩ => by have hfs : (FS s).1ᵀ = (FS s).1 := (FS s).2; change mat8SymSOEquiv ((F (s.1 + a.1))ᵀ) = (FS s, -FA a); rw [map_add, show F s.1 = (FS s).1 from rfl, hA a, Matrix.transpose_add, hfs, (Orthogonal.mem_so (Fin 8) ℚ _).mp (FA a).2]; exact mat8SymSOEquiv.right_inv (FS s, -FA a), trace_prodMap, map_neg, sub_eq_add_neg]
  linarith
private lemma so8_ad_quadTrace (X Y : SO8) : LinearMap.trace ℚ SO8 (LieAlgebra.ad ℚ SO8 X * LieAlgebra.ad ℚ SO8 Y) = 6 * Matrix.trace (X.1 * Y.1) := by
  have hX := (Orthogonal.mem_so (Fin 8) ℚ _).mp X.2; have hY := (Orthogonal.mem_so (Fin 8) ℚ _).mp Y.2; have htr0 (Z : SO8) : Matrix.trace Z.1 = 0 := by linarith [(Matrix.trace_transpose Z.1).symm.trans (by rw [(Orthogonal.mem_so (Fin 8) ℚ _).mp Z.2, Matrix.trace_neg])]
  let F : Module.End ℚ Mat8 := lrMap8 (X.1 * Y.1) 1 - lrMap8 X.1 Y.1 - lrMap8 Y.1 X.1 + lrMap8 1 (Y.1 * X.1)
  have hF (M : Mat8) : F M = X.1 * (Y.1 * M - M * Y.1) - (Y.1 * M - M * Y.1) * X.1 := by simp only [F, lrMap8, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_one, Matrix.one_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  rw [trace_so8_of_mat8 F _ (fun M hM => by have hM' : Mᵀ = M := hM; change (F M)ᵀ = F M; rw [hF]; simp only [Matrix.transpose_sub, Matrix.transpose_mul, hX, hY, hM']; noncomm_ring) (fun A => hF A.1)]
  simp only [F, mul_add, mul_sub, map_add, map_sub, trace_lrMap8, trace_trans_lrMap8, Matrix.trace_one, Fintype.card_fin, htr0 X, htr0 Y, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul, Matrix.transpose_mul, hX, hY, Matrix.mul_neg, neg_mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm Y.1 X.1]; norm_num; ring

private lemma f4FundRep_quadTrace_s3 (u w : Oct) : LinearMap.trace ℚ V26 (s3End u * s3End w) = -24 * dotProduct u w := by
  rw [trace_prod4]
  have h0 : LinearMap.trace ℚ (ℚ × ℚ) (b1 (s3End u * s3End w)) = -4 * dotProduct u w := by rw [trace_prod_blocks, show LinearMap.fst ℚ ℚ ℚ ∘ₗ b1 (s3End u * s3End w) ∘ₗ LinearMap.inl ℚ ℚ ℚ = (-4 * dotProduct u w) • LinearMap.id from LinearMap.ext fun a => by simp [b1, s3End, dotProduct_smul]; ring, show LinearMap.snd ℚ ℚ ℚ ∘ₗ b1 (s3End u * s3End w) ∘ₗ LinearMap.inr ℚ ℚ ℚ = 0 from LinearMap.ext fun _ => by simp [b1, s3End], map_smul, map_zero, LinearMap.trace_id, Module.finrank_self]; simp
  have h1 : LinearMap.trace ℚ Oct (b2 (s3End u * s3End w)) = -8 * dotProduct u w := by rw [show b2 (s3End u * s3End w) = Matrix.toLin' (-(octL (octConj u) * octL w)) from LinearMap.ext fun x => by change -octConj (octMul (octConj (octMul w x)) u) = _; rw [octConj_mul, octConj_conj, Matrix.toLin'_apply, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, octL_mulVec, octL_mulVec], Matrix.trace_toLin'_eq, Matrix.trace_neg, (octL_alt_tr u w).2]; ring
  have h2 : LinearMap.trace ℚ Oct (b3 (s3End u * s3End w)) = -8 * dotProduct u w := by rw [show b3 (s3End u * s3End w) = Matrix.toLin' (-(octR (octConj u) * octR w)) from LinearMap.ext fun x => by change octConj (octMul u (-octConj (octMul x w))) = _; rw [octMul_neg_right, octConj_neg, octConj_mul, octConj_conj, Matrix.toLin'_apply, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, octR_mulVec, octR_mulVec], Matrix.trace_toLin'_eq, Matrix.trace_neg, (octR_alt_tr u w).2]; ring
  have h3 : LinearMap.trace ℚ Oct (b4 (s3End u * s3End w)) = -4 * dotProduct u w := by rw [show b4 (s3End u * s3End w) = Matrix.toLin' (Matrix.of fun i j => -4 * u i * w j) from LinearMap.ext fun x => by funext i; change (-2 * (2 * dotProduct w x)) * u i = ∑ j, (-4 * u i * w j) * x j; simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring, Matrix.trace_toLin'_eq]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h0, h1, h2, h3]; ring

/-- **Explicit Quadratic Trace Formula on `V26 = J₃⁰(𝕆)`:** `Tr₂₆(X ∘ Y) = 3 Tr₈(D_X D_Y) - 24 ∑ u_i · v_i`. -/
theorem f4FundRep_quadTrace (X Y : f4Alg) : let p := f4Equiv X; let q := f4Equiv Y
    LinearMap.trace ℚ V26 (f4FundRep X * f4FundRep Y) = 3 * Matrix.trace (p.1.1 * q.1.1) - 24 * (dotProduct p.2.1 q.2.1 + dotProduct p.2.2.1 q.2.2.1 + dotProduct p.2.2.2 q.2.2.2) := by
  obtain ⟨⟨D₁, u₁, u₂, u₃⟩, rfl⟩ := f4Equiv.symm.surjective X; obtain ⟨⟨D₂, w₁, w₂, w₃⟩, rfl⟩ := f4Equiv.symm.surjective Y; simp only [LinearEquiv.apply_symm_apply]
  have hd : LinearMap.trace ℚ V26 (dEnd D₁ * dEnd D₂) = 3 * Matrix.trace (D₁.1 * D₂.1) := by rw [trace_prod4, show b1 (dEnd D₁ * dEnd D₂) = 0 from LinearMap.ext fun _ => rfl, show b2 (dEnd D₁ * dEnd D₂) = Matrix.toLin' (D₁.1 * D₂.1) from LinearMap.ext fun x => Matrix.mulVec_mulVec x D₁.1 D₂.1, show b3 (dEnd D₁ * dEnd D₂) = Matrix.toLin' ((tauL D₁).1 * (tauL D₂).1) from LinearMap.ext fun x => Matrix.mulVec_mulVec x (tauL D₁).1 (tauL D₂).1, show b4 (dEnd D₁ * dEnd D₂) = Matrix.toLin' ((tauR D₁).1 * (tauR D₂).1) from LinearMap.ext fun x => Matrix.mulVec_mulVec x (tauR D₁).1 (tauR D₂).1, map_zero, Matrix.trace_toLin'_eq, Matrix.trace_toLin'_eq, Matrix.trace_toLin'_eq, trace_tauL_mul, trace_tauR_mul]; ring
  have hs2 : LinearMap.trace ℚ V26 (s2End u₂ * s2End w₂) = -24 * dotProduct u₂ w₂ := by rw [← rotConj_s3End, ← rotConj_s3End, ← conj_mul rotV26, LinearMap.trace_conj']; exact f4FundRep_quadTrace_s3 u₂ w₂
  have hs1 : LinearMap.trace ℚ V26 (s1End u₁ * s1End w₁) = -24 * dotProduct u₁ w₁ := by rw [← rotConj_s2End, ← rotConj_s2End, ← conj_mul rotV26, LinearMap.trace_conj', ← rotConj_s3End, ← rotConj_s3End, ← conj_mul rotV26, LinearMap.trace_conj']; exact f4FundRep_quadTrace_s3 u₁ w₁
  have hz (F : Module.End ℚ V26) (h0 : ∀ a, (F (a, 0, 0, 0)).1 = 0) (h1 : ∀ x, (F (0, x, 0, 0)).2.1 = 0) (h2 : ∀ x, (F (0, 0, x, 0)).2.2.1 = 0) (h3 : ∀ x, (F (0, 0, 0, x)).2.2.2 = 0) : LinearMap.trace ℚ V26 F = 0 := by rw [trace_prod4, show b1 F = 0 from LinearMap.ext h0, show b2 F = 0 from LinearMap.ext h1, show b3 F = 0 from LinearMap.ext h2, show b4 F = 0 from LinearMap.ext h3]; simp
  have hcm (A B : Module.End ℚ V26) (h : LinearMap.trace ℚ V26 (A * B) = 0) : LinearMap.trace ℚ V26 (B * A) = 0 := by rw [LinearMap.trace_mul_comm]; exact h
  have z01 (D : SO8) (u : Oct) : LinearMap.trace ℚ V26 (dEnd D * s1End u) = 0 := hz _ (by simp [dEnd, s1End_apply]) (by simp [dEnd, s1End_apply]) (by simp [dEnd, s1End_apply]) (by simp [dEnd, s1End_apply])
  have z02 (D : SO8) (u : Oct) : LinearMap.trace ℚ V26 (dEnd D * s2End u) = 0 := hz _ (by simp [dEnd, s2End_apply]) (by simp [dEnd, s2End_apply]) (by simp [dEnd, s2End_apply]) (by simp [dEnd, s2End_apply])
  have z03 (D : SO8) (u : Oct) : LinearMap.trace ℚ V26 (dEnd D * s3End u) = 0 := hz _ (by simp [dEnd, s3End]) (by simp [dEnd, s3End]) (by simp [dEnd, s3End]) (by simp [dEnd, s3End])
  have z12 (u w : Oct) : LinearMap.trace ℚ V26 (s1End u * s2End w) = 0 := hz _ (by simp [s1End_apply, s2End_apply]) (by simp [s1End_apply, s2End_apply]) (by simp [s1End_apply, s2End_apply]) (by simp [s1End_apply, s2End_apply])
  have z13 (u w : Oct) : LinearMap.trace ℚ V26 (s1End u * s3End w) = 0 := hz _ (by simp [s1End_apply, s3End]) (by simp [s1End_apply, s3End]) (by simp [s1End_apply, s3End]) (by simp [s1End_apply, s3End])
  have z23 (u w : Oct) : LinearMap.trace ℚ V26 (s2End u * s3End w) = 0 := hz _ (by simp [s2End_apply, s3End]) (by simp [s2End_apply, s3End]) (by simp [s2End_apply, s3End]) (by simp [s2End_apply, s3End])
  change LinearMap.trace ℚ V26 ((dEnd D₁ + s1End u₁ + s2End u₂ + s3End u₃) * (dEnd D₂ + s1End w₁ + s2End w₂ + s3End w₃)) = _; simp only [add_mul, mul_add, map_add, hd, hs1, hs2, f4FundRep_quadTrace_s3, z01, z02, z03, z12, z13, z23, hcm _ _ (z01 _ _), hcm _ _ (z02 _ _), hcm _ _ (z03 _ _), hcm _ _ (z12 _ _), hcm _ _ (z13 _ _), hcm _ _ (z23 _ _)]; ring

private def adP (p : F4Param) : Module.End ℚ F4Param := f4Equiv.conj (f4AdjRep (f4Equiv.symm p))
private lemma adP_apply (p q : F4Param) : adP p q = f4Br p q := by have h := f4Equiv_lie (f4Equiv.symm p) (f4Equiv.symm q); simpa [adP, LinearEquiv.conj_apply, f4AdjRep] using h
private def rotParam : F4Param ≃ₗ[ℚ] F4Param := ⟨⟨⟨fun p => (tauL p.1, p.2.2.1, p.2.2.2, p.2.1), fun _ _ => by simp [map_add]⟩, fun _ _ => by simp [map_smul]⟩, fun p => (tauR p.1, p.2.2.2, p.2.1, p.2.2.1), fun p => by simp [(tauL_tauL p.1).2], fun p => by simp [(tauL_tauR p.1).1]⟩
private lemma pairSO8_zero (u : Oct) : pairSO8 0 u = 0 ∧ pairSO8 u 0 = 0 := ⟨Subtype.ext <| by ext i j; simp [pairSO8], Subtype.ext <| by ext i j; simp [pairSO8]⟩
private lemma rotParam_f4Br_s1 (u : Oct) (q : F4Param) : rotParam (f4Br (0, u, 0, 0) q) = f4Br (0, 0, 0, u) (rotParam q) := by simp [rotParam, f4Br, (tauL_tauL q.1).1, (tauL_tauL q.1).2, pairSO8_zero]
private lemma rotParam_f4Br_s3 (u : Oct) (q : F4Param) : rotParam (f4Br (0, 0, 0, u) q) = f4Br (0, 0, u, 0) (rotParam q) := by simp [rotParam, f4Br, (tauL_tauL q.1).1, (tauL_tauL q.1).2, (tauL_tauL _).1, pairSO8_zero]
private lemma f4AdjRep_quadTrace_s1P (u w : Oct) : LinearMap.trace ℚ F4Param (adP (0, u, 0, 0) * adP (0, w, 0, 0)) = -72 * dotProduct u w := by
  generalize hF : adP (0, u, 0, 0) * adP (0, w, 0, 0) = F
  have hFeval (q : F4Param) : F q = f4Br (0, u, 0, 0) (f4Br (0, w, 0, 0) q) := by rw [← hF, Module.End.mul_apply, adP_apply, adP_apply]
  rw [trace_prod4]
  have h0 : LinearMap.trace ℚ SO8 (b1 F) = -28 * dotProduct u w := by
    let M₁ : Mat8 := Matrix.of fun i j => u i * w j; let M₂ : Mat8 := Matrix.of fun i j => w i * u j; have hMT : M₁ᵀ = M₂ := (by ext i j; simp [M₁, M₂, mul_comm])
    let G : Module.End ℚ Mat8 := (-4 : ℚ) • (lrMap8 M₁ 1 + lrMap8 1 M₂)
    have hGS : ∀ S ∈ Sym8, G S ∈ Sym8 := fun S hS => by have hS' : Sᵀ = S := hS; change ((-4 : ℚ) • (M₁ * S * 1 + 1 * S * M₂))ᵀ = (-4 : ℚ) • (M₁ * S * 1 + 1 * S * M₂); rw [Matrix.mul_one, Matrix.one_mul, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hMT, ← hMT, Matrix.transpose_transpose, hS', add_comm]
    have hGA (D : SO8) : G D.1 = (b1 F D).1 := by
      have hsk (i j : Fin 8) : D.1 j i = -D.1 i j := by simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrArg (fun M : Mat8 => M i j) ((Orthogonal.mem_so (Fin 8) ℚ _).mp D.2)
      have hb : b1 F D = pairSO8 u (-D.1.mulVec w) := (by simp [b1, hFeval, f4Br, pairSO8_zero]); rw [hb]; change ((-4 : ℚ) • (M₁ * D.1 * 1 + 1 * D.1 * M₂)) = (pairSO8 u (-D.1.mulVec w)).1
      ext i j; simp only [M₁, M₂, pairSO8, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct, Pi.neg_apply, smul_eq_mul, mul_sub, neg_mul, mul_neg, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ => by rw [hsk k j]; ring
    rw [trace_so8_of_mat8 G _ hGS hGA]; have htM : Matrix.trace M₁ = dotProduct u w ∧ Matrix.trace M₂ = dotProduct u w ∧ Matrix.trace M₂ᵀ = dotProduct u w := ⟨rfl, by simp [M₂, Matrix.trace, dotProduct, mul_comm], by rw [Matrix.trace_transpose]; simp [M₂, Matrix.trace, dotProduct, mul_comm]⟩
    simp only [G, mul_smul_comm, mul_add, map_smul, map_add, trace_lrMap8, trace_trans_lrMap8, Matrix.trace_one, Fintype.card_fin, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul, htM.1, htM.2.1, htM.2.2, smul_eq_mul]; norm_num; ring
  have h1 : LinearMap.trace ℚ Oct (b2 F) = -28 * dotProduct u w := by
    rw [show b2 F = Matrix.toLin' (Matrix.of fun i j => (if i = j then -4 * dotProduct u w else 0) + 4 * w i * u j) from LinearMap.ext fun x => by
      have hb : b2 F x = -(pairSO8 w x).1.mulVec u := (by simp [b2, hFeval, f4Br, pairSO8_zero]); rw [hb, pairSO8_mulVec]; funext i; simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [show ∑ j, 4 * w i * u j * x j = 4 * (∑ j, x j * u j) * w i by simp only [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring, show ∑ j, w j * u j = ∑ j, u j * w j from Finset.sum_congr rfl fun _ _ => mul_comm _ _]; ring, Matrix.trace_toLin'_eq]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, dotProduct]; rw [show ∑ i : Fin 8, 4 * w i * u i = 4 * ∑ i : Fin 8, u i * w i by simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]; norm_num; ring
  have h2 : LinearMap.trace ℚ Oct (b3 F) = -8 * dotProduct u w := by rw [show b3 F = Matrix.toLin' (-(octL (octConj u) * octL w)) from LinearMap.ext fun x => by have hb : b3 F x = octConj (octMul (-octConj (octMul w x)) u) := (by simp [b3, hFeval, f4Br, pairSO8_zero]); rw [hb, octMul_neg_left, octConj_neg, octConj_mul, octConj_conj, Matrix.toLin'_apply, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, octL_mulVec, octL_mulVec], Matrix.trace_toLin'_eq, Matrix.trace_neg, (octL_alt_tr u w).2]; ring
  have h3 : LinearMap.trace ℚ Oct (b4 F) = -8 * dotProduct u w := by rw [show b4 F = Matrix.toLin' (-(octR (octConj u) * octR w)) from LinearMap.ext fun x => by have hb : b4 F x = -octConj (octMul u (octConj (octMul x w))) := (by simp [b4, hFeval, f4Br, pairSO8_zero]); rw [hb, octConj_mul, octConj_conj, Matrix.toLin'_apply, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, octR_mulVec, octR_mulVec], Matrix.trace_toLin'_eq, Matrix.trace_neg, (octR_alt_tr u w).2]; ring
  rw [h0, h1, h2, h3]; ring

private lemma f4AdjRep_quadTrace_dd (D₁ D₂ : SO8) : LinearMap.trace ℚ F4Param (adP (D₁, 0, 0, 0) * adP (D₂, 0, 0, 0)) = 9 * Matrix.trace (D₁.1 * D₂.1) := by
  generalize hF : adP (D₁, 0, 0, 0) * adP (D₂, 0, 0, 0) = F; have hFeval (q : F4Param) : F q = f4Br (D₁, 0, 0, 0) (f4Br (D₂, 0, 0, 0) q) := (by rw [← hF, Module.End.mul_apply, adP_apply, adP_apply])
  rw [trace_prod4, show b1 F = LieAlgebra.ad ℚ SO8 D₁ * LieAlgebra.ad ℚ SO8 D₂ from LinearMap.ext fun _ => by simp [b1, hFeval, f4Br, pairSO8_zero], show b2 F = Matrix.toLin' (D₁.1 * D₂.1) from LinearMap.ext fun x => by simp [b2, hFeval, f4Br, Matrix.mulVec_mulVec], show b3 F = Matrix.toLin' ((tauL D₁).1 * (tauL D₂).1) from LinearMap.ext fun x => by simp [b3, hFeval, f4Br, Matrix.mulVec_mulVec], show b4 F = Matrix.toLin' ((tauR D₁).1 * (tauR D₂).1) from LinearMap.ext fun x => by simp [b4, hFeval, f4Br, Matrix.mulVec_mulVec], so8_ad_quadTrace, Matrix.trace_toLin'_eq, Matrix.trace_toLin'_eq, Matrix.trace_toLin'_eq, trace_tauL_mul, trace_tauR_mul]; ring
private lemma f4AdjRep_trace_eq_adP (p₁ p₂ : F4Param) : LinearMap.trace ℚ f4Alg (f4AdjRep (f4Equiv.symm p₁) * f4AdjRep (f4Equiv.symm p₂)) = LinearMap.trace ℚ F4Param (adP p₁ * adP p₂) := (LinearMap.trace_conj' _ f4Equiv).symm.trans (congrArg _ (conj_mul f4Equiv _ _))
/-- **Exceptional `F₄` Quadratic Dynkin Trace Ratio (`h^∨ / T(26) = 9 / 3 = 3`):** `Tr₅₂(ad_X ∘ ad_Y) = 3 · Tr₂₆(X ∘ Y)`. -/
theorem f4AdjRep_quadTrace (X Y : f4Alg) : LinearMap.trace ℚ f4Alg (f4AdjRep X * f4AdjRep Y) = 3 * LinearMap.trace ℚ V26 (f4FundRep X * f4FundRep Y) := by
  rw [f4FundRep_quadTrace]; obtain ⟨⟨D₁, u₁, u₂, u₃⟩, rfl⟩ := f4Equiv.symm.surjective X; obtain ⟨⟨D₂, w₁, w₂, w₃⟩, rfl⟩ := f4Equiv.symm.surjective Y; simp only [LinearEquiv.apply_symm_apply]
  have hsp (D : SO8) (a b c : Oct) : f4Equiv.symm (D, a, b, c) = dOp D + s1Op a + s2Op b + s3Op c := f4Equiv.injective (by simp [dOp, s1Op, s2Op, s3Op, map_add])
  have hrotTr (p₁ p₂ p₁' p₂' : F4Param) (h1 : ∀ q, rotParam (f4Br p₁ q) = f4Br p₁' (rotParam q)) (h2 : ∀ q, rotParam (f4Br p₂ q) = f4Br p₂' (rotParam q)) : LinearMap.trace ℚ F4Param (adP p₁' * adP p₂') = LinearMap.trace ℚ F4Param (adP p₁ * adP p₂) := (trace_conj_eq rotParam (adP p₁ * adP p₂) (adP p₁' * adP p₂') fun q => by simp only [Module.End.mul_apply, adP_apply, h1, h2]).symm
  have hdd : LinearMap.trace ℚ f4Alg (f4AdjRep (dOp D₁) * f4AdjRep (dOp D₂)) = 9 * Matrix.trace (D₁.1 * D₂.1) := (f4AdjRep_trace_eq_adP _ _).trans (f4AdjRep_quadTrace_dd D₁ D₂)
  have hs1 : LinearMap.trace ℚ f4Alg (f4AdjRep (s1Op u₁) * f4AdjRep (s1Op w₁)) = -72 * dotProduct u₁ w₁ := (f4AdjRep_trace_eq_adP _ _).trans (f4AdjRep_quadTrace_s1P u₁ w₁)
  have hs3 : LinearMap.trace ℚ f4Alg (f4AdjRep (s3Op u₃) * f4AdjRep (s3Op w₃)) = -72 * dotProduct u₃ w₃ := (f4AdjRep_trace_eq_adP _ _).trans ((hrotTr (0, u₃, 0, 0) (0, w₃, 0, 0) _ _ (rotParam_f4Br_s1 u₃) (rotParam_f4Br_s1 w₃)).trans (f4AdjRep_quadTrace_s1P u₃ w₃))
  have hs2 : LinearMap.trace ℚ f4Alg (f4AdjRep (s2Op u₂) * f4AdjRep (s2Op w₂)) = -72 * dotProduct u₂ w₂ := (f4AdjRep_trace_eq_adP _ _).trans ((hrotTr (0, 0, 0, u₂) (0, 0, 0, w₂) _ _ (rotParam_f4Br_s3 u₂) (rotParam_f4Br_s3 w₂)).trans ((hrotTr (0, u₂, 0, 0) (0, w₂, 0, 0) _ _ (rotParam_f4Br_s1 u₂) (rotParam_f4Br_s1 w₂)).trans (f4AdjRep_quadTrace_s1P u₂ w₂)))
  have hcz (p q : F4Param) (h0 : ∀ D, (f4Br p (f4Br q (D, 0, 0, 0))).1 = 0) (h1 : ∀ x, (f4Br p (f4Br q (0, x, 0, 0))).2.1 = 0) (h2 : ∀ x, (f4Br p (f4Br q (0, 0, x, 0))).2.2.1 = 0) (h3 : ∀ x, (f4Br p (f4Br q (0, 0, 0, x))).2.2.2 = 0) : LinearMap.trace ℚ f4Alg (f4AdjRep (f4Equiv.symm p) * f4AdjRep (f4Equiv.symm q)) = 0 := by
    rw [f4AdjRep_trace_eq_adP]; generalize hF : adP p * adP q = F; have hFeval (r : F4Param) : F r = f4Br p (f4Br q r) := (by rw [← hF, Module.End.mul_apply, adP_apply, adP_apply])
    rw [trace_prod4, show b1 F = 0 from LinearMap.ext fun D => by change (F (D, 0, 0, 0)).1 = 0; rw [hFeval]; exact h0 D, show b2 F = 0 from LinearMap.ext fun x => by change (F (0, x, 0, 0)).2.1 = 0; rw [hFeval]; exact h1 x, show b3 F = 0 from LinearMap.ext fun x => by change (F (0, 0, x, 0)).2.2.1 = 0; rw [hFeval]; exact h2 x, show b4 F = 0 from LinearMap.ext fun x => by change (F (0, 0, 0, x)).2.2.2 = 0; rw [hFeval]; exact h3 x]; simp
  have hcm (A B : f4Alg) (h : LinearMap.trace ℚ f4Alg (f4AdjRep A * f4AdjRep B) = 0) : LinearMap.trace ℚ f4Alg (f4AdjRep B * f4AdjRep A) = 0 := by rw [LinearMap.trace_mul_comm]; exact h
  have z01 (D : SO8) (u : Oct) : LinearMap.trace ℚ f4Alg (f4AdjRep (dOp D) * f4AdjRep (s1Op u)) = 0 := hcz _ _ (fun _ => by simp [f4Br, pairSO8_zero]) (fun _ => by simp [f4Br, pairSO8_zero]) (fun _ => by simp [f4Br, pairSO8_zero]) (fun _ => by simp [f4Br, pairSO8_zero])
  have z02 (D : SO8) (u : Oct) : LinearMap.trace ℚ f4Alg (f4AdjRep (dOp D) * f4AdjRep (s2Op u)) = 0 := hcz _ _ (fun _ => by simp [f4Br, pairSO8_zero]) (fun _ => by simp [f4Br, pairSO8_zero]) (fun _ => by simp [f4Br, pairSO8_zero]) (fun _ => by simp [f4Br, pairSO8_zero])
  have z03 (D : SO8) (u : Oct) : LinearMap.trace ℚ f4Alg (f4AdjRep (dOp D) * f4AdjRep (s3Op u)) = 0 := hcz _ _ (fun _ => by simp [f4Br, pairSO8_zero]) (fun _ => by simp [f4Br, pairSO8_zero]) (fun _ => by simp [f4Br, pairSO8_zero]) (fun _ => by simp [f4Br, pairSO8_zero])
  have z12 (u w : Oct) : LinearMap.trace ℚ f4Alg (f4AdjRep (s1Op u) * f4AdjRep (s2Op w)) = 0 := hcz _ _ (fun _ => by simp [f4Br, pairSO8_zero]) (fun _ => by simp [f4Br, pairSO8_zero]) (fun _ => by simp [f4Br, pairSO8_zero]) (fun _ => by simp [f4Br, pairSO8_zero])
  have z13 (u w : Oct) : LinearMap.trace ℚ f4Alg (f4AdjRep (s1Op u) * f4AdjRep (s3Op w)) = 0 := hcz _ _ (fun _ => by simp [f4Br, pairSO8_zero]) (fun _ => by simp [f4Br, pairSO8_zero]) (fun _ => by simp [f4Br, pairSO8_zero]) (fun _ => by simp [f4Br, pairSO8_zero])
  have z23 (u w : Oct) : LinearMap.trace ℚ f4Alg (f4AdjRep (s2Op u) * f4AdjRep (s3Op w)) = 0 := hcz _ _ (fun _ => by simp [f4Br, pairSO8_zero]) (fun _ => by simp [f4Br, pairSO8_zero]) (fun _ => by simp [f4Br, pairSO8_zero]) (fun _ => by simp [f4Br, pairSO8_zero])
  rw [hsp D₁ u₁ u₂ u₃, hsp D₂ w₁ w₂ w₃]; simp only [map_add, add_mul, mul_add, hdd, hs1, hs2, hs3, z01, z02, z03, z12, z13, z23, hcm _ _ (z01 _ _), hcm _ _ (z02 _ _), hcm _ _ (z03 _ _), hcm _ _ (z12 _ _), hcm _ _ (z13 _ _), hcm _ _ (z23 _ _)]; ring
theorem f4Alg_killingForm_eq (X Y : f4Alg) : killingForm ℚ f4Alg X Y = 3 * LinearMap.trace ℚ V26 (f4FundRep X * f4FundRep Y) := by rw [killingForm_apply_apply]; exact f4AdjRep_quadTrace X Y
theorem f4Alg_killingForm_eq_mat26 (X Y : f4Alg) : killingForm ℚ f4Alg X Y = 3 * Matrix.trace (f4Mat26 X * f4Mat26 Y) := by rw [f4Alg_killingForm_eq, f4Mat26_trace_mul]
/-- Negative-definiteness of `Tr₂₆(X ∘ Y)` over `ℚ` implies `[LieAlgebra.IsKilling ℚ f4Alg]`. -/
theorem f4TraceBilin_nondegenerate : ∀ X : f4Alg, (∀ Y : f4Alg, LinearMap.trace ℚ V26 (f4FundRep X * f4FundRep Y) = 0) → X = 0 := fun X hX => by
  have h0 := hX X; rw [f4FundRep_quadTrace] at h0; set p := f4Equiv X
  have hDneg : Matrix.trace (p.1.1 * p.1.1) = -∑ i : Fin 8, ∑ j : Fin 8, p.1.1 i j * p.1.1 i j := by have hsk := (Orthogonal.mem_so (Fin 8) ℚ _).mp p.1.2; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by have h := congrArg (fun M : Mat8 => M i j) hsk; simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; rw [h]; ring
  have hDnn : 0 ≤ ∑ i : Fin 8, ∑ j : Fin 8, p.1.1 i j * p.1.1 i j := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hnn (x : Oct) : 0 ≤ dotProduct x x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _; rw [hDneg] at h0
  have hD0 : p.1 = 0 := Subtype.ext <| by have hs0 : ∑ i : Fin 8, ∑ j : Fin 8, p.1.1 i j * p.1.1 i j = 0 := (by linarith [hDnn, hnn p.2.1, hnn p.2.2.1, hnn p.2.2.2]); ext i j; have hi : ∑ k : Fin 8, p.1.1 i k * p.1.1 i k ≤ 0 := hs0 ▸ Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun c _ => mul_self_nonneg (p.1.1 r c)) (Finset.mem_univ i); exact mul_self_eq_zero.mp (le_antisymm ((Finset.single_le_sum (fun c _ => mul_self_nonneg (p.1.1 i c)) (Finset.mem_univ j)).trans hi) (mul_self_nonneg _))
  exact f4Equiv.injective (by simp only [map_zero]; exact Prod.ext hD0 (Prod.ext (sum_sq_zero (by linarith [hDnn, hnn p.2.1, hnn p.2.2.1, hnn p.2.2.2])) (Prod.ext (sum_sq_zero (by linarith [hDnn, hnn p.2.1, hnn p.2.2.1, hnn p.2.2.2])) (sum_sq_zero (by linarith [hDnn, hnn p.2.1, hnn p.2.2.1, hnn p.2.2.2])))))
instance f4Alg_isKilling : LieAlgebra.IsKilling ℚ f4Alg := ⟨by ext A; simp only [LieIdeal.mem_killingCompl, LieSubmodule.mem_top, forall_true_left, LieSubmodule.mem_bot]; exact ⟨fun hA => f4TraceBilin_nondegenerate A fun B => (mul_eq_zero.mp (by have h := hA B; rw [f4Alg_killingForm_eq, LinearMap.trace_mul_comm] at h; exact h)).resolve_left (by norm_num), fun h0 B => by rw [h0, map_zero]⟩⟩
/-- **Full Off-Cartan Cubic Anomaly Vanishing on `26` and `52` of `F₄`.** -/
theorem f4_fund_symCubicTrace_eq_zero (X Y Z : f4Alg) : repSymCubicTraceK ℚ f4FundRep X Y Z = 0 := (repSymCubicTraceK_eq_zero_of_invariant_bilin f4FundRep jordanBilin jordanBilin_nondegenerate jordanBilin_f4_inv).1 X Y Z
theorem f4_adj_symCubicTrace_eq_zero (X Y Z : f4Alg) : repSymCubicTraceK ℚ f4AdjRep X Y Z = 0 := (isKilling_adjoint_rep_full_off_cartan_cubic_vanishes (K := ℚ) (L := f4Alg)).1 X Y Z

/-! ### 4. Subalgebra Chain `so(8) ⊂ so(9) ⊂ f₄` (`26 = 1 + 9 + 16`, `52 = 36 + 16`) & Master Bridge -/

def so8Subalg : LieSubalgebra ℚ f4Alg := { carrier := { X | (f4Equiv X).2.1 = 0 ∧ (f4Equiv X).2.2.1 = 0 ∧ (f4Equiv X).2.2.2 = 0 }, zero_mem' := by simp, add_mem' := fun {X Y} hX hY => by change (f4Equiv (X + Y)).2.1 = 0 ∧ (f4Equiv (X + Y)).2.2.1 = 0 ∧ (f4Equiv (X + Y)).2.2.2 = 0; simp [map_add, hX.1, hX.2.1, hX.2.2, hY.1, hY.2.1, hY.2.2], smul_mem' := fun c {X} hX => by change (f4Equiv (c • X)).2.1 = 0 ∧ (f4Equiv (c • X)).2.2.1 = 0 ∧ (f4Equiv (c • X)).2.2.2 = 0; simp [map_smul, hX.1, hX.2.1, hX.2.2], lie_mem' := fun {X Y} hX hY => by change (f4Equiv ⁅X, Y⁆).2.1 = 0 ∧ (f4Equiv ⁅X, Y⁆).2.2.1 = 0 ∧ (f4Equiv ⁅X, Y⁆).2.2.2 = 0; rw [f4Equiv_lie]; simp [f4Br, hX.1, hX.2.1, hX.2.2, hY.1, hY.2.1, hY.2.2] }
def so9Subalg : LieSubalgebra ℚ f4Alg := { carrier := { X | (f4Equiv X).2.1 = 0 ∧ (f4Equiv X).2.2.1 = 0 }, zero_mem' := by simp, add_mem' := fun {X Y} hX hY => by change (f4Equiv (X + Y)).2.1 = 0 ∧ (f4Equiv (X + Y)).2.2.1 = 0; simp [map_add, hX.1, hX.2, hY.1, hY.2], smul_mem' := fun c {X} hX => by change (f4Equiv (c • X)).2.1 = 0 ∧ (f4Equiv (c • X)).2.2.1 = 0; simp [map_smul, hX.1, hX.2], lie_mem' := fun {X Y} hX hY => by change (f4Equiv ⁅X, Y⁆).2.1 = 0 ∧ (f4Equiv ⁅X, Y⁆).2.2.1 = 0; rw [f4Equiv_lie]; simp [f4Br, hX.1, hX.2, hY.1, hY.2] }
theorem so8Subalg_le_so9Subalg : so8Subalg ≤ so9Subalg := fun _ hX => ⟨hX.1, hX.2.1⟩
def so8SubalgEquiv : so8Subalg ≃ₗ[ℚ] SO8 := ⟨⟨⟨fun X => (f4Equiv X.1).1, fun _ _ => by simp [map_add]⟩, fun _ _ => by simp [map_smul]⟩, fun D => ⟨dOp D, by simp [so8Subalg, dOp]⟩, fun X => Subtype.ext <| f4Equiv.injective <| Prod.ext (by simp [dOp]) (Prod.ext (by simp [dOp, X.2.1]) (Prod.ext (by simp [dOp, X.2.2.1]) (by simp [dOp, X.2.2.2]))), fun _ => by simp [dOp]⟩
def so9SubalgEquiv : so9Subalg ≃ₗ[ℚ] SO8 × Oct := ⟨⟨⟨fun X => ((f4Equiv X.1).1, (f4Equiv X.1).2.2.2), fun _ _ => by simp [map_add]⟩, fun _ _ => by simp [map_smul]⟩, fun p => ⟨dOp p.1 + s3Op p.2, by simp [so9Subalg, dOp, s3Op, map_add]⟩, fun X => Subtype.ext <| f4Equiv.injective <| Prod.ext (by simp [dOp, s3Op, map_add]) (Prod.ext (by simp [dOp, s3Op, map_add, X.2.1]) (Prod.ext (by simp [dOp, s3Op, map_add, X.2.2]) (by simp [dOp, s3Op, map_add]))), fun _ => by simp [dOp, s3Op, map_add]⟩
theorem finrank_so8Subalg : Module.finrank ℚ so8Subalg = 28 := by rw [so8SubalgEquiv.finrank_eq, finrank_SO8]
theorem finrank_so9Subalg : Module.finrank ℚ so9Subalg = 36 := by rw [so9SubalgEquiv.finrank_eq, Module.finrank_prod, finrank_SO8, Module.finrank_fin_fun]

private def so9Mat (D : SO8) (w : Oct) : Matrix (Fin 9) (Fin 9) ℚ := Matrix.of fun i j => i.cases (j.cases 0 fun j' => 2 * w j') fun i' => j.cases (-2 * w i') fun j' => D.1 i' j'
private lemma so9Mat_lie (D₁ D₂ : SO8) (w₁ w₂ : Oct) : so9Mat (⁅D₁, D₂⁆ + pairSO8 w₁ w₂) (D₁.1.mulVec w₂ - D₂.1.mulVec w₁) = so9Mat D₁ w₁ * so9Mat D₂ w₂ - so9Mat D₂ w₂ * so9Mat D₁ w₁ := by
  have ha (E : SO8) (u : Oct) (k : Fin 8) : ∑ m : Fin 8, u m * E.1 m k = -E.1.mulVec u k := by simp only [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun m _ => by have h := congrArg (fun M : Mat8 => M k m) ((Orthogonal.mem_so (Fin 8) ℚ _).mp E.2); simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; rw [h]; ring
  ext i j; refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> (simp only [so9Mat, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply]; rw [Fin.sum_univ_succ (n := 8), Fin.sum_univ_succ (n := 8)]; simp only [Fin.cases_zero, Fin.cases_succ, mul_zero, zero_mul, zero_add])
  · exact (sub_eq_zero.mpr (Finset.sum_congr rfl fun _ _ => by ring)).symm
  · simp only [Pi.sub_apply, Matrix.mulVec, dotProduct]; have s1 := ha D₂ w₁ j; have s2 := ha D₁ w₂ j; simp only [Matrix.mulVec, dotProduct] at s1 s2; rw [show ∑ x, 2 * w₁ x * D₂.1 x j = 2 * ∑ x, w₁ x * D₂.1 x j by simp only [Finset.mul_sum, mul_assoc], show ∑ x, 2 * w₂ x * D₁.1 x j = 2 * ∑ x, w₂ x * D₁.1 x j by simp only [Finset.mul_sum, mul_assoc]]; linear_combination -2 * s1 + 2 * s2
  · simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]; exact (Finset.sum_congr rfl fun _ _ => by ring).symm
  · change (D₁.1 * D₂.1 - D₂.1 * D₁.1 + (pairSO8 w₁ w₂).1) i j = _; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, pairSO8, Matrix.of_apply]; ring
/-- Exact Lie algebra isomorphism `so9Subalg ≃ₗ⁅ℚ⁆ so(9, ℚ)` via the 9-dim vector action on `(d₁, x₃)`. -/
def so9SubalgEquivSO9 : so9Subalg ≃ₗ⁅ℚ⁆ LieAlgebra.Orthogonal.so (Fin 9) ℚ where
  toFun X := ⟨so9Mat (tauR (f4Equiv X.1).1) (f4Equiv X.1).2.2.2, (Orthogonal.mem_so (Fin 9) ℚ _).mpr <| by ext i j; refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp [so9Mat]; simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrArg (fun M : Mat8 => M i j) ((Orthogonal.mem_so (Fin 8) ℚ _).mp (tauR (f4Equiv X.1).1).2)⟩
  invFun M := so9SubalgEquiv.symm (tauL ⟨Matrix.of fun i j => M.1 i.succ j.succ, (Orthogonal.mem_so (Fin 8) ℚ _).mpr <| by ext i j; simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrArg (fun A : Matrix (Fin 9) (Fin 9) ℚ => A i.succ j.succ) ((Orthogonal.mem_so (Fin 9) ℚ _).mp M.2)⟩, fun j => (2 : ℚ)⁻¹ * M.1 0 j.succ)
  map_add' X Y := Subtype.ext <| by ext i j; refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp [so9Mat, map_add] <;> ring
  map_smul' c X := Subtype.ext <| by ext i j; refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp [so9Mat, map_smul] <;> ring
  map_lie' {X Y} := Subtype.ext <| by
    have h1 : tauR (f4Equiv ⁅X.1, Y.1⁆).1 = ⁅tauR (f4Equiv X.1).1, tauR (f4Equiv Y.1).1⁆ + pairSO8 (f4Equiv X.1).2.2.2 (f4Equiv Y.1).2.2.2 := by rw [f4Equiv_lie]; simp only [f4Br, X.2.1, X.2.2, Y.2.1, Y.2.2, (pairSO8_zero 0).1, add_zero, map_zero, map_add, (tauL_tauL _).2, (tauL_lie _ _).2]
    have h2 : (f4Equiv ⁅X.1, Y.1⁆).2.2.2 = (tauR (f4Equiv X.1).1).1.mulVec (f4Equiv Y.1).2.2.2 - (tauR (f4Equiv Y.1).1).1.mulVec (f4Equiv X.1).2.2.2 := by rw [f4Equiv_lie]; simp [f4Br, X.2.1, X.2.2, Y.2.1, Y.2.2]
    change so9Mat (tauR (f4Equiv ⁅X.1, Y.1⁆).1) (f4Equiv ⁅X.1, Y.1⁆).2.2.2 = so9Mat (tauR (f4Equiv X.1).1) (f4Equiv X.1).2.2.2 * so9Mat (tauR (f4Equiv Y.1).1) (f4Equiv Y.1).2.2.2 - so9Mat (tauR (f4Equiv Y.1).1) (f4Equiv Y.1).2.2.2 * so9Mat (tauR (f4Equiv X.1).1) (f4Equiv X.1).2.2.2
    rw [h1, h2]; exact so9Mat_lie (tauR (f4Equiv X.1).1) (tauR (f4Equiv Y.1).1) (f4Equiv X.1).2.2.2 (f4Equiv Y.1).2.2.2
  left_inv X := so9SubalgEquiv.injective <| by
    rw [LinearEquiv.apply_symm_apply]; refine Prod.ext ?_ (by funext j; change (2 : ℚ)⁻¹ * so9Mat (tauR (f4Equiv X.1).1) (f4Equiv X.1).2.2.2 0 j.succ = (f4Equiv X.1).2.2.2 j; simp [so9Mat])
    have hD : (⟨Matrix.of fun i j => (tauR (f4Equiv X.1).1).1 i j, (Orthogonal.mem_so (Fin 8) ℚ _).mpr <| by ext i j; simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrArg (fun M : Mat8 => M i j) ((Orthogonal.mem_so (Fin 8) ℚ _).mp (tauR (f4Equiv X.1).1).2)⟩ : SO8) = tauR (f4Equiv X.1).1 := Subtype.ext (by ext i j; rfl)
    change tauL _ = (f4Equiv X.1).1; simp only [so9Mat, Matrix.of_apply, Fin.cases_succ]; rw [hD, (tauL_tauR _).1]
  right_inv M := Subtype.ext <| by
    have hsk := (Orthogonal.mem_so (Fin 9) ℚ _).mp M.2; have h00 : M.1 0 0 = 0 := (by have h := congrArg (fun A : Matrix (Fin 9) (Fin 9) ℚ => A 0 0) hsk; simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; linarith)
    have hev (p : SO8 × Oct) : f4Equiv (so9SubalgEquiv.symm p).1 = (p.1, 0, 0, p.2) := by change f4Equiv (dOp p.1 + s3Op p.2) = _; simp [dOp, s3Op, map_add]
    ext i j; refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp only [so9Mat, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, hev, (tauL_tauL _).2]
    · exact h00.symm
    · ring
    · have h := congrArg (fun A : Matrix (Fin 9) (Fin 9) ℚ => A 0 i.succ) hsk; simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; rw [h]; ring

/-- Exact `so(9)`-invariant subspaces of `V26`: `26 = 1 ⊕ 9 ⊕ 16` (`V1_so9`, `V9_so9`, `V16_so9`). -/
def V1_so9 : Submodule ℚ V26 := { carrier := { v | v.1.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2.1 = 0 ∧ v.2.2.2 = 0 }, zero_mem' := by simp, add_mem' := fun h1 h2 => by simp [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2], smul_mem' := fun c _ h => by simp [h.1, h.2.1, h.2.2.1, h.2.2.2] }
def V9_so9 : Submodule ℚ V26 := { carrier := { v | v.1.2 = 0 ∧ v.2.1 = 0 ∧ v.2.2.1 = 0 }, zero_mem' := by simp, add_mem' := fun h1 h2 => by simp [h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2], smul_mem' := fun c _ h => by simp [h.1, h.2.1, h.2.2] }
def V16_so9 : Submodule ℚ V26 := { carrier := { v | v.1.1 = 0 ∧ v.1.2 = 0 ∧ v.2.2.2 = 0 }, zero_mem' := by simp, add_mem' := fun h1 h2 => by simp [h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2], smul_mem' := fun c _ h => by simp [h.1, h.2.1, h.2.2] }
def f4Spin16Sub : Submodule ℚ f4Alg := { carrier := { X | (f4Equiv X).1 = 0 ∧ (f4Equiv X).2.2.2 = 0 }, zero_mem' := by simp, add_mem' := fun {X Y} h1 h2 => by change (f4Equiv (X + Y)).1 = 0 ∧ (f4Equiv (X + Y)).2.2.2 = 0; simp [map_add, h1.1, h1.2, h2.1, h2.2], smul_mem' := fun c {X} h => by change (f4Equiv (c • X)).1 = 0 ∧ (f4Equiv (c • X)).2.2.2 = 0; simp [map_smul, h.1, h.2] }
/-- **Exact `so(9) ⊂ f₄` Branchings (`26 = 1 ⊕ 9 ⊕ 16` and `52 = 36 ⊕ 16`).** -/
theorem f4_so9_branching :
    (∀ X : so9Subalg, ∀ v ∈ V1_so9, X.1.1 v = 0) ∧ (∀ X : so9Subalg, ∀ v ∈ V9_so9, X.1.1 v ∈ V9_so9) ∧ (∀ X : so9Subalg, ∀ v ∈ V16_so9, X.1.1 v ∈ V16_so9) ∧
    (∀ X : so9Subalg, ∀ Y ∈ f4Spin16Sub, ⁅X.1, Y⁆ ∈ f4Spin16Sub) ∧ IsCompl so9Subalg.toSubmodule f4Spin16Sub ∧
    Module.finrank ℚ V1_so9 = 1 ∧ Module.finrank ℚ V9_so9 = 9 ∧ Module.finrank ℚ V16_so9 = 16 ∧ Module.finrank ℚ f4Spin16Sub = 16 ∧ Nonempty (V26 ≃ₗ[ℚ] V1_so9 × V9_so9 × V16_so9) := by
  have hXeq (X : so9Subalg) : X.1.1 = dEnd (f4Equiv X.1).1 + s3End (f4Equiv X.1).2.2.2 := by have h := congrArg Subtype.val (f4Equiv.symm_apply_apply X.1); change f4ToEnd (f4Equiv X.1) = X.1.1 at h; rw [← h]; change dEnd _ + s1End _ + s2End _ + s3End _ = _; simp [X.2.1, X.2.2]
  let e1 : V1_so9 ≃ₗ[ℚ] ℚ := ⟨⟨⟨fun v => v.1.1.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun a => ⟨((0, a), 0, 0, 0), by simp [V1_so9]⟩, fun ⟨v, hv⟩ => Subtype.ext <| Prod.ext (Prod.ext hv.1.symm rfl) (Prod.ext hv.2.1.symm (Prod.ext hv.2.2.1.symm hv.2.2.2.symm)), fun _ => rfl⟩
  let e9 : V9_so9 ≃ₗ[ℚ] ℚ × Oct := ⟨⟨⟨fun v => (v.1.1.1, v.1.2.2.2), fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun p => ⟨((p.1, 0), 0, 0, p.2), by simp [V9_so9]⟩, fun ⟨v, hv⟩ => Subtype.ext <| Prod.ext (Prod.ext rfl hv.1.symm) (Prod.ext hv.2.1.symm (Prod.ext hv.2.2.symm rfl)), fun _ => rfl⟩
  let e16 : V16_so9 ≃ₗ[ℚ] Oct × Oct := ⟨⟨⟨fun v => (v.1.2.1, v.1.2.2.1), fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun p => ⟨((0, 0), p.1, p.2, 0), by simp [V16_so9]⟩, fun ⟨v, hv⟩ => Subtype.ext <| Prod.ext (Prod.ext hv.1.symm hv.2.1.symm) (Prod.ext rfl (Prod.ext rfl hv.2.2.symm)), fun _ => rfl⟩
  let es16 : f4Spin16Sub ≃ₗ[ℚ] Oct × Oct := ⟨⟨⟨fun X => ((f4Equiv X.1).2.1, (f4Equiv X.1).2.2.1), fun _ _ => by simp [map_add]⟩, fun _ _ => by simp [map_smul]⟩, fun p => ⟨s1Op p.1 + s2Op p.2, by simp [f4Spin16Sub, s1Op, s2Op, map_add]⟩, fun ⟨X, hX⟩ => Subtype.ext <| f4Equiv.injective <| Prod.ext (by simp [s1Op, s2Op, map_add, hX.1]) (Prod.ext (by simp [s1Op, s2Op, map_add]) (Prod.ext (by simp [s1Op, s2Op, map_add]) (by simp [s1Op, s2Op, map_add, hX.2]))), fun _ => by simp [s1Op, s2Op, map_add]⟩
  refine ⟨fun X v hv => by rw [hXeq X]; ext <;> simp [dEnd, s3End, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2],
    fun X v hv => by rw [hXeq X]; exact ⟨by simp [dEnd, s3End, hv.2.1, hv.2.2], by simp [dEnd, s3End, hv.2.1, hv.2.2], by simp [dEnd, s3End, hv.2.1, hv.2.2]⟩,
    fun X v hv => by rw [hXeq X]; exact ⟨by simp [dEnd, s3End, hv.1, hv.2.2], by simp [dEnd, s3End, hv.1, hv.2.2], by simp [dEnd, s3End, hv.1, hv.2.2]⟩,
    fun X Y hY => by change (f4Equiv ⁅X.1, Y⁆).1 = 0 ∧ (f4Equiv ⁅X.1, Y⁆).2.2.2 = 0; rw [f4Equiv_lie]; simp [f4Br, X.2.1, X.2.2, hY.1, hY.2, pairSO8_zero],
    ⟨by rw [Submodule.disjoint_def]; intro X h1 h2; exact f4Equiv.injective (by rw [map_zero]; exact Prod.ext h2.1 (Prod.ext h1.1 (Prod.ext h1.2 h2.2))),
     by rw [codisjoint_iff, eq_top_iff]; intro X _; have h : X = (dOp (f4Equiv X).1 + s3Op (f4Equiv X).2.2.2) + (s1Op (f4Equiv X).2.1 + s2Op (f4Equiv X).2.2.1) := f4Equiv.injective (by simp [dOp, s1Op, s2Op, s3Op, map_add]); rw [h]; exact Submodule.add_mem_sup (by change (f4Equiv _).2.1 = 0 ∧ (f4Equiv _).2.2.1 = 0; simp [dOp, s3Op, map_add]) (by change (f4Equiv _).1 = 0 ∧ (f4Equiv _).2.2.2 = 0; simp [s1Op, s2Op, map_add])⟩,
    by rw [e1.finrank_eq, Module.finrank_self], by rw [e9.finrank_eq, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun], by rw [e16.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun], by rw [es16.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun],
    ⟨⟨⟨⟨fun v => (⟨((0, v.1.2), 0, 0, 0), by simp [V1_so9]⟩, ⟨((v.1.1, 0), 0, 0, v.2.2.2), by simp [V9_so9]⟩, ⟨((0, 0), v.2.1, v.2.2.1, 0), by simp [V16_so9]⟩), fun _ _ => by ext <;> simp⟩, fun _ _ => by ext <;> simp⟩, fun p => p.1.1 + p.2.1.1 + p.2.2.1, fun v => by ext <;> simp, fun ⟨a, b, c⟩ => Prod.ext (Subtype.ext <| by ext <;> simp [a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2, b.2.1, c.2.2.1]) (Prod.ext (Subtype.ext <| by ext <;> simp [a.2.1, a.2.2.2.2, b.2.1, b.2.2.1, b.2.2.2, c.2.1, c.2.2.2]) (Subtype.ext <| by ext <;> simp [a.2.2.1, a.2.2.2.1, b.2.2.1, b.2.2.2, c.2.1, c.2.2.1, c.2.2.2]))⟩⟩⟩

/-- Non-vacuity witness `f4Witness := s3Op e₀` (`Tr₂₆(W²) = -24 ≠ 0`, `Tr₅₂(ad_W²) = -72 ≠ 0`). -/
def f4Witness : f4Alg := s3Op (Pi.single 0 1)
theorem exists_f4_quadTrace_ne_zero : ∃ W : f4Alg, LinearMap.trace ℚ V26 (f4FundRep W * f4FundRep W) = -24 ∧ LinearMap.trace ℚ V26 (f4FundRep W * f4FundRep W) ≠ 0 ∧ killingForm ℚ f4Alg W W = -72 := by have htr : LinearMap.trace ℚ V26 (f4FundRep f4Witness * f4FundRep f4Witness) = -24 := (by rw [f4FundRep_quadTrace]; simp [f4Witness, s3Op, dotProduct_single]); exact ⟨f4Witness, htr, by rw [htr]; norm_num, by rw [f4Alg_killingForm_eq, htr]; norm_num⟩
abbrev hwF4Fund : HighestWeight := toRatVec 1 [1, 0, 0, 0]
abbrev hwF4Adj : HighestWeight := toRatVec 1 [1, 1, 0, 0]
theorem f4_dynkin_invariants : repDynkinIndex .f4 hwF4Fund = 3 ∧ repDynkinIndex .f4 hwF4Adj = 9 ∧ 2 * repDynkinIndex .f4 hwF4Fund = 6 ∧ 2 * repDynkinIndex .f4 hwF4Adj = 18 ∧ repDynkinIndex .f4 hwF4Adj / repDynkinIndex .f4 hwF4Fund = 3 ∧ repDynkinIndex .f4 hwF4Adj = (SimpleLieType.F4.dualCoxeter : ℚ) := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Unified Exceptional `F₄ = Der(J₃(𝕆))` Representation-to-Formula Bridge Master Theorem.** -/
theorem f4_jordan_rep_bridge_master (X Y Z : f4Alg) :
    ((Module.finrank ℚ V26 : ℚ) = weylDimFromPosRoots posRootsF4 hwF4Fund ∧ (Module.finrank ℚ V26 : ℚ) = repDim .f4 hwF4Fund ∧ Module.finrank ℚ V26 = SimpleLieType.F4.minIrrepDim ∧ repSymCubicTraceK ℚ f4FundRep X Y Z = (repCubicAnomaly .f4 hwF4Fund : ℚ)) ∧
    ((Module.finrank ℚ f4Alg : ℚ) = weylDimFromPosRoots posRootsF4 hwF4Adj ∧ (Module.finrank ℚ f4Alg : ℚ) = repDim .f4 hwF4Adj ∧ (Module.finrank ℚ f4Alg : ℚ) = dimAlgOf .f4 ∧ Module.finrank ℚ f4Alg = SimpleLieType.F4.dim ∧ killingForm ℚ f4Alg X Y = (repDynkinIndex .f4 hwF4Adj / repDynkinIndex .f4 hwF4Fund) * LinearMap.trace ℚ V26 (f4FundRep X * f4FundRep Y) ∧ killingForm ℚ f4Alg X Y = 3 * Matrix.trace (f4Mat26 X * f4Mat26 Y) ∧ repSymCubicTraceK ℚ f4AdjRep X Y Z = (repCubicAnomaly .f4 hwF4Adj : ℚ)) ∧
    (Module.finrank ℚ so8Subalg = 28 ∧ Module.finrank ℚ so9Subalg = 36 ∧ Module.finrank ℚ V1_so9 + Module.finrank ℚ V9_so9 + Module.finrank ℚ V16_so9 = Module.finrank ℚ V26 ∧ Module.finrank ℚ so9Subalg + Module.finrank ℚ f4Spin16Sub = Module.finrank ℚ f4Alg) ∧
    (∃ W : f4Alg, LinearMap.trace ℚ V26 (f4FundRep W * f4FundRep W) = -24 ∧ LinearMap.trace ℚ V26 (f4FundRep W * f4FundRep W) ≠ 0) := by
  have hd := exceptional_and_so10_dims; have ht := f4_dynkin_invariants; have hb := f4_so9_branching
  have hdim : dimAlgOf .f4 = 52 := (by have hlen : posRootsF4Z.length = 24 := (by decide); simp [dimAlgOf, posRootsF4, hlen]; norm_num)
  obtain ⟨W, hW, hWne, _⟩ := exists_f4_quadTrace_ne_zero
  refine ⟨⟨by rw [finrank_V26, weylDim_F4_fund]; norm_num, by rw [finrank_V26, hd.2.2.2.2.2.1]; norm_num, by rw [finrank_V26]; rfl, by rw [f4_fund_symCubicTrace_eq_zero]; rfl⟩,
    ⟨by rw [finrank_f4Alg, weylDim_F4_adj]; norm_num, by rw [finrank_f4Alg, hd.2.2.2.2.2.2.1]; norm_num, by rw [finrank_f4Alg, hdim]; norm_num, by rw [finrank_f4Alg]; rfl, by rw [ht.2.2.2.2.1]; exact f4Alg_killingForm_eq X Y, f4Alg_killingForm_eq_mat26 X Y, by rw [f4_adj_symCubicTrace_eq_zero]; rfl⟩,
    ⟨finrank_so8Subalg, finrank_so9Subalg, by rw [hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, finrank_V26], by rw [finrank_so9Subalg, hb.2.2.2.2.2.2.2.2.1, finrank_f4Alg]⟩, ⟨W, hW, hWne⟩⟩

end
end EverythingIsALie.Lie.F4JordanRepBridge
