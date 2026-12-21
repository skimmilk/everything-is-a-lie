/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.F4.Spin9CayleyPlane
import Mathlib.Algebra.Lie.Classical

/-!
# Real Octonion Structure Tensor & Infinitesimal `so(8)` Triality

Provides the concrete real octonion algebra identities and infinitesimal `so(8)` triality
automorphisms matching `CompactF4JordanBase.octMulR`:
1. Integer structure tensor `octMulRZ` matching `octMulR`, bilinear rules, left/right alternativity
   (`octMulR_left_alt`, `octMulR_right_alt`), and trace formulas (`octL_R_alt_tr`, `octR_R_alt_tr`).
2. Order-3 infinitesimal `so(8)` triality maps `tauLR`, `tauRR : SO8R →ₗ[ℝ] SO8R`, the derivation
   identity `triality_conj_eq_R`, uniqueness `triality_eq_of_conj_R` via the octonion middle
   nucleus, `tauLR_tauLR`, `tauLR_tauRR`, and trace invariance `trace_tauLR_mul`, `trace_tauRR_mul`.
-/

namespace EverythingIsALie.CompactLie.F4Group
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group EverythingIsALie.CompactLie.F4Weyl
noncomputable section

abbrev SO8R := LieAlgebra.Orthogonal.so (Fin 8) ℝ

private def octSignRZ (i : Fin 8) : ℤ := if i = 0 then 1 else -1
private def octIdxR (i j : Fin 8) : Fin 8 :=
  if i = 0 then j else if j = 0 then i else if i = j then 0 else
  let a : Fin 7 := fanoPerm.symm ⟨i.1 - 1, by omega⟩; let b : Fin 7 := fanoPerm.symm ⟨j.1 - 1, by omega⟩
  (fanoPerm (match b - a with | 1 => a + 3 | 2 => a + 6 | 4 => a + 5 | 3 => a + 1 | 6 => a + 2 | _ => a + 4)).succ
private def octSgnR (i j : Fin 8) : ℤ :=
  if i = 0 ∨ j = 0 then 1 else if i = j then -1 else
  match fanoPerm.symm ⟨j.1 - 1, by omega⟩ - fanoPerm.symm ⟨i.1 - 1, by omega⟩ with | 1 | 2 | 4 => 1 | _ => -1
private def octMulRZ (i j k : Fin 8) : ℤ := if octIdxR i j = k then octSgnR i j else 0
private def shift7R (a : Fin 7) (i : Fin 8) : Fin 8 :=
  if i = 0 then 0 else (fanoPerm (fanoPerm.symm ⟨i.1 - 1, by omega⟩ + a)).succ
private def trialityRLHSZ (p q r s a : Fin 8) : ℤ :=
  (if a = p then 2 * (octMulRZ r s q * octSignRZ q) else 0) - (if a = q then 2 * (octMulRZ r s p * octSignRZ p) else 0)
private def trialityRRHSZ (p q r s a : Fin 8) : ℤ :=
  let b1 := octIdxR q r; let b2 := octIdxR p b1; let t1 := octIdxR b2 s
  let c1 := octIdxR s q; let c2 := octIdxR c1 p; let t2 := octIdxR r c2
  (if a = t1 then octSignRZ p * octSgnR p b1 * octSgnR q r * octSgnR b2 s * octSignRZ t1 else 0) +
  (if a = t2 then octSignRZ p * octSgnR c1 p * octSgnR s q * octSgnR r c2 * octSignRZ t2 else 0)
private def tr4SumRZ (p q r s : Fin 8) : ℤ :=
  ∑ j : Fin 8, if octIdxR p (octIdxR q (octIdxR r (octIdxR s j))) = j then
    octSignRZ p * octSgnR p (octIdxR q (octIdxR r (octIdxR s j))) * octSgnR q (octIdxR r (octIdxR s j)) *
    octSignRZ r * octSgnR r (octIdxR s j) * octSgnR s j else 0

private lemma octRZ_match :
    (∀ i j k : Fin 8, octMulRZ i j k = if i = 0 then (if j = k then 1 else 0) else if j = 0 then (if i = k then 1 else 0)
      else if k = 0 then (if i = j then -1 else 0) else octEpsZ ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ ⟨k.1 - 1, by omega⟩) ∧
    (∀ i j k : Fin 8, octMulRZ i j k = octSignRZ i * octMulRZ i k j) ∧ (∀ i j k : Fin 8, octMulRZ i j k = octSignRZ j * octMulRZ k j i) := by decide
private lemma octRZ_shift :
    (∀ a : Fin 7, ∀ i j : Fin 8, octIdxR (shift7R a i) (shift7R a j) = shift7R a (octIdxR i j) ∧ octSgnR (shift7R a i) (shift7R a j) = octSgnR i j) ∧
    (∀ a : Fin 7, ∀ i : Fin 8, octSignRZ (shift7R a i) = octSignRZ i) ∧
    (∀ a : Fin 7, ∀ i : Fin 8, shift7R (-a) (shift7R a i) = i ∧ shift7R a (shift7R (-a) i) = i) ∧
    (∀ i : Fin 8, i ≠ 0 → ∃ a : Fin 7, shift7R a 1 = i) := by decide
private lemma octRZ_alt :
    (∀ p q j : Fin 8, (p = q → octIdxR p (octIdxR q j) = j ∧ octSignRZ p * octSgnR p (octIdxR q j) * octSgnR q j = 1) ∧
      (p ≠ q → octIdxR p (octIdxR q j) = octIdxR q (octIdxR p j) ∧ octSignRZ p * octSgnR p (octIdxR q j) * octSgnR q j = -(octSignRZ q * octSgnR q (octIdxR p j) * octSgnR p j))) ∧
    (∀ p q j : Fin 8, (p = q → octIdxR (octIdxR j q) p = j ∧ octSignRZ p * octSgnR (octIdxR j q) p * octSgnR j q = 1) ∧
      (p ≠ q → octIdxR (octIdxR j q) p = octIdxR (octIdxR j p) q ∧ octSignRZ p * octSgnR (octIdxR j q) p * octSgnR j q = -(octSignRZ q * octSgnR (octIdxR j p) q * octSgnR j p))) := by decide
private lemma octRZ_triality_01 :
    (∀ q r s a : Fin 8, 0 ≠ q → trialityRLHSZ 0 q r s a = trialityRRHSZ 0 q r s a) ∧
    (∀ q r s a : Fin 8, 1 ≠ q → trialityRLHSZ 1 q r s a = trialityRRHSZ 1 q r s a) := by decide
private lemma octRZ_tr4_01 :
    (∀ q r s : Fin 8, 0 ≠ q → r ≠ s → tr4SumRZ 0 q r s = (if r = q ∧ s = 0 then 8 else 0) - (if r = 0 ∧ s = q then 8 else 0)) ∧
    (∀ q r s : Fin 8, 1 ≠ q → r ≠ s → tr4SumRZ 1 q r s = (if r = q ∧ s = 1 then 8 else 0) - (if r = 1 ∧ s = q then 8 else 0)) := by decide
private lemma shift7R_bij (a : Fin 7) : Function.Bijective (shift7R a) :=
  Function.bijective_iff_has_inverse.mpr ⟨shift7R (-a), fun i => (octRZ_shift.2.2.1 a i).1, fun i => (octRZ_shift.2.2.1 a i).2⟩

private lemma trialityRZ_all {p q : Fin 8} (hpq : p ≠ q) (r s a : Fin 8) : trialityRLHSZ p q r s a = trialityRRHSZ p q r s a := by
  by_cases hp : p = 0; · subst hp; exact octRZ_triality_01.1 q r s a hpq
  · obtain ⟨c, rfl⟩ := octRZ_shift.2.2.2 p hp
    obtain ⟨q', rfl⟩ := (shift7R_bij c).2 q; obtain ⟨r', rfl⟩ := (shift7R_bij c).2 r; obtain ⟨s', rfl⟩ := (shift7R_bij c).2 s; obtain ⟨a', rfl⟩ := (shift7R_bij c).2 a
    have h1 := octRZ_shift.1 c; have h2 := octRZ_shift.2.1 c; have hi := (shift7R_bij c).1
    rw [show trialityRLHSZ (shift7R c 1) (shift7R c q') (shift7R c r') (shift7R c s') (shift7R c a') = trialityRLHSZ 1 q' r' s' a' by simp only [trialityRLHSZ, octMulRZ, (h1 _ _).1, (h1 _ _).2, h2, hi.eq_iff],
      show trialityRRHSZ (shift7R c 1) (shift7R c q') (shift7R c r') (shift7R c s') (shift7R c a') = trialityRRHSZ 1 q' r' s' a' by simp only [trialityRRHSZ, (h1 _ _).1, (h1 _ _).2, h2, hi.eq_iff]]
    exact octRZ_triality_01.2 q' r' s' a' fun h => hpq (congrArg (shift7R c) h)

private lemma tr4SumRZ_all {p q r s : Fin 8} (hpq : p ≠ q) (hrs : r ≠ s) :
    tr4SumRZ p q r s = (if r = q ∧ s = p then 8 else 0) - (if r = p ∧ s = q then 8 else 0) := by
  by_cases hp : p = 0; · subst hp; exact octRZ_tr4_01.1 q r s hpq hrs
  · obtain ⟨c, rfl⟩ := octRZ_shift.2.2.2 p hp; obtain ⟨q', rfl⟩ := (shift7R_bij c).2 q; obtain ⟨r', rfl⟩ := (shift7R_bij c).2 r; obtain ⟨s', rfl⟩ := (shift7R_bij c).2 s
    have hbi := shift7R_bij c; have h1 := octRZ_shift.1 c; have h2 := octRZ_shift.2.1 c
    rw [show tr4SumRZ (shift7R c 1) (shift7R c q') (shift7R c r') (shift7R c s') = tr4SumRZ 1 q' r' s' by
        unfold tr4SumRZ; refine (Fintype.sum_bijective (shift7R c) hbi _ _ fun j => ?_).symm; simp only [(h1 _ _).1, (h1 _ _).2, h2, hbi.1.eq_iff],
      octRZ_tr4_01.2 q' r' s' (fun h => hpq (congrArg (shift7R c) h)) (fun h => hrs (congrArg (shift7R c) h))]; simp only [hbi.1.eq_iff]

lemma octConjR_apply (x : OctR) (i : Fin 8) : octConjR x i = (octSignRZ i : ℝ) * x i :=
  Fin.cases (by simp [octConjR, mkOct, octRe, octSignRZ]) (fun a => by simp [octConjR, mkOct, octIm, octSignRZ]) i

lemma octMulR_eq_sum (x y : OctR) (k : Fin 8) :
    octMulR x y k = ∑ i : Fin 8, ∑ j : Fin 8, (octMulRZ i j k : ℝ) * x i * y j := by
  have hsum8 (f : Fin 8 → ℝ) : ∑ i : Fin 8, f i = f 0 + ∑ a : Fin 7, f a.succ := Fin.sum_univ_succ f
  simp_rw [octRZ_match.1]; rw [hsum8]; simp_rw [hsum8]
  refine Fin.cases ?_ (fun c => ?_) k
  · simp only [↓reduceIte, Fin.succ_ne_zero, Int.cast_one, Int.cast_zero, Int.cast_ite, Int.cast_neg,
      one_mul, zero_mul, ite_mul, neg_mul, Finset.sum_const_zero, add_zero, zero_add, Fin.succ_inj,
      Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_neg_distrib,
      octMulR, mkOct, octRe, octIm, dotProduct, Fin.cons_zero]; ring
  · simp only [↓reduceIte, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero c), Fin.succ_inj, Int.cast_ite, Int.cast_one, Int.cast_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_add_distrib,
      octMulR, mkOct, octRe, octIm, octCross, octEps, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_succ]
    have hsub (a b : Fin 7) : octEpsZ ⟨a.succ.1 - 1, by omega⟩ ⟨b.succ.1 - 1, by omega⟩ ⟨c.succ.1 - 1, by omega⟩ = octEpsZ a b c := rfl
    simp_rw [hsub]; ring

lemma octMulR_add_left (x₁ x₂ y : OctR) : octMulR (x₁ + x₂) y = octMulR x₁ y + octMulR x₂ y :=
  funext fun k => by simp only [octMulR_eq_sum, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
lemma octMulR_add_right (x y₁ y₂ : OctR) : octMulR x (y₁ + y₂) = octMulR x y₁ + octMulR x y₂ :=
  funext fun k => by simp only [octMulR_eq_sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]
lemma octMulR_neg_left (x y : OctR) : octMulR (-x) y = -octMulR x y := by simpa using octMulR_smul_left (-1) x y
lemma octMulR_neg_right (x y : OctR) : octMulR x (-y) = -octMulR x y := by simpa using octMulR_smul_right (-1) x y
lemma octConjR_neg (x : OctR) : octConjR (-x) = -octConjR x := by simpa using octConjR_smul (-1) x
lemma octMulR_one_right (x : OctR) : octMulR x octOne = x := by
  have h1c : octConjR octOne = octOne := octExt rfl (funext fun i => by simp [octConjR, mkOct, octIm, octOne])
  rw [← octConjR_conj (octMulR x octOne), octConjR_mul, h1c, octMulR_one_left, octConjR_conj]

def octL_R (a : OctR) : Mat8R := Matrix.of fun k j => ∑ i : Fin 8, (octMulRZ i j k : ℝ) * a i
def octR_R (a : OctR) : Mat8R := Matrix.of fun k i => ∑ j : Fin 8, (octMulRZ i j k : ℝ) * a j
private def octLB_R (p : Fin 8) : Mat8R := Matrix.of fun k j => (octMulRZ p j k : ℝ)
private def octLCB_R (p : Fin 8) : Mat8R := Matrix.of fun k j => ((octSignRZ p * octMulRZ p j k : ℤ) : ℝ)
private def octRB_R (p : Fin 8) : Mat8R := Matrix.of fun k i => (octMulRZ i p k : ℝ)
private def octRCB_R (p : Fin 8) : Mat8R := Matrix.of fun k i => ((octSignRZ p * octMulRZ i p k : ℤ) : ℝ)

lemma octL_R_mulVec (a x : OctR) : octL_R a *ᵥ x = octMulR a x := funext fun k => by
  simp only [Matrix.mulVec, dotProduct, octL_R, Matrix.of_apply, octMulR_eq_sum, Finset.sum_mul]; rw [Finset.sum_comm]
lemma octR_R_mulVec (a x : OctR) : octR_R a *ᵥ x = octMulR x a := funext fun k => by
  simp only [Matrix.mulVec, dotProduct, octR_R, Matrix.of_apply, octMulR_eq_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
private lemma octLB_R_T (p : Fin 8) : (octLB_R p)ᵀ = octLCB_R p ∧ (octLCB_R p)ᵀ = octLB_R p := by
  have h : (octLB_R p)ᵀ = octLCB_R p := by ext j k; simp only [Matrix.transpose_apply, octLB_R, octLCB_R, Matrix.of_apply]; exact_mod_cast octRZ_match.2.1 p j k
  exact ⟨h, by rw [← h, Matrix.transpose_transpose]⟩
private lemma octRB_R_T (p : Fin 8) : (octRB_R p)ᵀ = octRCB_R p ∧ (octRCB_R p)ᵀ = octRB_R p := by
  have h : (octRB_R p)ᵀ = octRCB_R p := by ext j k; simp only [Matrix.transpose_apply, octRB_R, octRCB_R, Matrix.of_apply]; exact_mod_cast octRZ_match.2.2 j p k
  exact ⟨h, by rw [← h, Matrix.transpose_transpose]⟩
private lemma octLCB_R_mul_octLB_R (p q k j : Fin 8) :
    (octLCB_R p * octLB_R q) k j = if octIdxR p (octIdxR q j) = k then ((octSignRZ p * octSgnR p (octIdxR q j) * octSgnR q j : ℤ) : ℝ) else 0 := by
  simp only [Matrix.mul_apply, octLCB_R, octLB_R, Matrix.of_apply, octMulRZ, Int.cast_mul]
  rw [Finset.sum_eq_single (octIdxR q j) (fun _ _ h => by simp [Ne.symm h]) (fun h => absurd (Finset.mem_univ _) h)]; simp only [↓reduceIte]; split_ifs <;> simp [mul_assoc]
private lemma octRCB_R_mul_octRB_R (p q k j : Fin 8) :
    (octRCB_R p * octRB_R q) k j = if octIdxR (octIdxR j q) p = k then ((octSignRZ p * octSgnR (octIdxR j q) p * octSgnR j q : ℤ) : ℝ) else 0 := by
  simp only [Matrix.mul_apply, octRCB_R, octRB_R, Matrix.of_apply, octMulRZ, Int.cast_mul]
  rw [Finset.sum_eq_single (octIdxR j q) (fun _ _ h => by simp [Ne.symm h]) (fun h => absurd (Finset.mem_univ _) h)]; simp only [↓reduceIte]; split_ifs <;> simp [mul_assoc]
private lemma octL_R_eq_sum (a : OctR) : octL_R a = ∑ p, a p • octLB_R p ∧ octL_R (octConjR a) = ∑ p, a p • octLCB_R p :=
  ⟨by ext k j; simp only [octL_R, octLB_R, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _,
   by ext k j; simp only [octL_R, octConjR_apply, octLCB_R, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]; exact Finset.sum_congr rfl fun _ _ => by ring⟩
private lemma octR_R_eq_sum (a : OctR) : octR_R a = ∑ p, a p • octRB_R p ∧ octR_R (octConjR a) = ∑ p, a p • octRCB_R p :=
  ⟨by ext k i; simp only [octR_R, octRB_R, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _,
   by ext k i; simp only [octR_R, octConjR_apply, octRCB_R, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]; exact Finset.sum_congr rfl fun _ _ => by ring⟩

private lemma octOp_R_alt_trace (op : OctR → Mat8R) (B CB : Fin 8 → Mat8R)
    (hsum : ∀ a, op a = ∑ p, a p • B p ∧ op (octConjR a) = ∑ p, a p • CB p) (hT : ∀ p, (B p)ᵀ = CB p)
    (hF : ∀ p q, CB p * B q + CB q * B p = if p = q then (2 : ℝ) • 1 else 0) (u w : OctR) :
    op (octConjR u) * op w + op (octConjR w) * op u = (2 * dotProduct u w) • 1 ∧ Matrix.trace (op (octConjR u) * op w) = 8 * dotProduct u w := by
  have halt : op (octConjR u) * op w + op (octConjR w) * op u = (2 * dotProduct u w) • 1 := by
    rw [(hsum u).2, (hsum w).1, (hsum w).2, (hsum u).1]; simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [Finset.sum_comm (f := fun q p => (w q * u p) • _), ← Finset.sum_add_distrib]
    have h1 (p : Fin 8) : (∑ q, (w q * u p) • (CB p * B q)) + (∑ q, (u p * w q) • (CB q * B p)) = (2 * (u p * w p)) • (1 : Mat8R) := by
      rw [← Finset.sum_add_distrib]; refine (Finset.sum_congr rfl fun q _ => by rw [mul_comm (w q) (u p), ← smul_add, hF]).trans ?_
      rw [Finset.sum_eq_single p (fun _ _ hqp => by simp [Ne.symm hqp]) (fun h => absurd (Finset.mem_univ _) h)]; simp [smul_smul]; ring_nf
    simp_rw [h1, ← Finset.sum_smul, dotProduct, Finset.mul_sum]
  have ht (a : OctR) : (op a)ᵀ = op (octConjR a) := by rw [(hsum a).1, (hsum a).2, Matrix.transpose_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [Matrix.transpose_smul, hT]
  have h := congrArg Matrix.trace halt
  have htr : Matrix.trace (op (octConjR w) * op u) = Matrix.trace (op (octConjR u) * op w) :=
    (Matrix.trace_transpose _).symm.trans (by rw [Matrix.transpose_mul, ht, ht, octConjR_conj])
  rw [Matrix.trace_add, htr, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at h; norm_num at h; exact ⟨halt, by linarith⟩

theorem octL_R_alt_tr (u w : OctR) :
    octL_R (octConjR u) * octL_R w + octL_R (octConjR w) * octL_R u = (2 * dotProduct u w) • 1 ∧ Matrix.trace (octL_R (octConjR u) * octL_R w) = 8 * dotProduct u w :=
  octOp_R_alt_trace octL_R octLB_R octLCB_R octL_R_eq_sum (fun p => (octLB_R_T p).1) (fun p q => by
    ext k j; simp only [Matrix.add_apply, octLCB_R_mul_octLB_R]; by_cases hpq : p = q
    · subst hpq; obtain ⟨hi, hs⟩ := (octRZ_alt.1 p p j).1 rfl; simp only [↓reduceIte, hi, hs, Int.cast_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, eq_comm (a := j)]; split_ifs <;> ring
    · obtain ⟨hi, hs⟩ := (octRZ_alt.1 p q j).2 hpq; simp only [hpq, ↓reduceIte, Matrix.zero_apply, hi, hs, Int.cast_neg]; split_ifs <;> ring) u w

theorem octR_R_alt_tr (u w : OctR) :
    octR_R (octConjR u) * octR_R w + octR_R (octConjR w) * octR_R u = (2 * dotProduct u w) • 1 ∧ Matrix.trace (octR_R (octConjR u) * octR_R w) = 8 * dotProduct u w :=
  octOp_R_alt_trace octR_R octRB_R octRCB_R octR_R_eq_sum (fun p => (octRB_R_T p).1) (fun p q => by
    ext k j; simp only [Matrix.add_apply, octRCB_R_mul_octRB_R]; by_cases hpq : p = q
    · subst hpq; obtain ⟨hi, hs⟩ := (octRZ_alt.2 p p j).1 rfl; simp only [↓reduceIte, hi, hs, Int.cast_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, eq_comm (a := j)]; split_ifs <;> ring
    · obtain ⟨hi, hs⟩ := (octRZ_alt.2 p q j).2 hpq; simp only [hpq, ↓reduceIte, Matrix.zero_apply, hi, hs, Int.cast_neg]; split_ifs <;> ring) u w

lemma octMulR_left_alt (u w x : OctR) : octMulR (octConjR u) (octMulR w x) + octMulR (octConjR w) (octMulR u x) = (2 * dotProduct u w) • x := by
  simpa [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, octL_R_mulVec, Matrix.smul_mulVec] using congrArg (fun M : Mat8R => M *ᵥ x) (octL_R_alt_tr u w).1
lemma octMulR_right_alt (u w x : OctR) : octMulR (octMulR x w) (octConjR u) + octMulR (octMulR x u) (octConjR w) = (2 * dotProduct u w) • x := by
  simpa [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, octR_R_mulVec, Matrix.smul_mulVec] using congrArg (fun M : Mat8R => M *ᵥ x) (octR_R_alt_tr u w).1

/-- Real order-3 infinitesimal `so(8)` triality automorphisms `tauLR`, `tauRR`. -/
private def tauLinR (F : Fin 8 → Fin 8 → Mat8R) (hT : ∀ p q, (F p q)ᵀ = F q p) : SO8R →ₗ[ℝ] SO8R :=
  ⟨⟨fun D => ⟨(4 : ℝ)⁻¹ • ∑ p, ∑ q, D.1 p q • F p q, (LieAlgebra.Orthogonal.mem_so (Fin 8) ℝ _).mpr <| by
      have hanti : ∀ p q, D.1 q p = -D.1 p q := fun p q => by simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrArg (fun M : Mat8R => M p q) ((LieAlgebra.Orthogonal.mem_so (Fin 8) ℝ _).mp D.2)
      simp only [Matrix.transpose_smul, Matrix.transpose_sum, hT]; rw [← smul_neg, ← Finset.sum_neg_distrib]; congr 1
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ => by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun q _ => by rw [hanti p q, neg_smul]⟩,
    fun D₁ D₂ => Subtype.ext <| by change (4 : ℝ)⁻¹ • ∑ p, ∑ q, (D₁.1 + D₂.1) p q • F p q = _; simp [add_smul, Finset.sum_add_distrib, smul_add]⟩,
   fun c D => Subtype.ext <| by change (4 : ℝ)⁻¹ • ∑ p, ∑ q, (c • D.1) p q • F p q = _; simp only [Matrix.smul_apply, smul_eq_mul, mul_smul]; simp_rw [← Finset.smul_sum]; rw [smul_comm]; rfl⟩

def tauLR : SO8R →ₗ[ℝ] SO8R := tauLinR (fun p q => octLCB_R p * octLB_R q) (fun p q => by rw [Matrix.transpose_mul, (octLB_R_T q).1, (octLB_R_T p).2])
def tauRR : SO8R →ₗ[ℝ] SO8R := tauLinR (fun p q => octRCB_R p * octRB_R q) (fun p q => by rw [Matrix.transpose_mul, (octRB_R_T q).1, (octRB_R_T p).2])
lemma so8R_dot_skew (D : SO8R) (u v : OctR) : dotProduct u (D.1 *ᵥ v) = -dotProduct (D.1 *ᵥ u) v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (LieAlgebra.Orthogonal.mem_so (Fin 8) ℝ _).mp D.2, Matrix.neg_mulVec, neg_dotProduct]

theorem triality_conj_eq_R (D : SO8R) (b c : OctR) :
    D.1 *ᵥ octConjR (octMulR b c) = octConjR (octMulR ((tauLR D).1 *ᵥ b) c) + octConjR (octMulR b ((tauRR D).1 *ᵥ c)) := by
  have hanti (p q : Fin 8) : D.1 q p = -D.1 p q := by simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrArg (fun M : Mat8R => M p q) ((LieAlgebra.Orthogonal.mem_so (Fin 8) ℝ _).mp D.2)
  have hdiag (p : Fin 8) : D.1 p p = 0 := by linarith [hanti p p]
  have hbasis (p q r s a : Fin 8) (hpq : p ≠ q) :
      (trialityRLHSZ p q r s a : ℝ) = (octSignRZ a : ℝ) * (∑ m, (octLCB_R p * octLB_R q) m r * (octMulRZ m s a : ℝ) + ∑ m, (octRCB_R p * octRB_R q) m s * (octMulRZ r m a : ℝ)) := by
    rw [trialityRZ_all hpq r s a,
      Finset.sum_eq_single (octIdxR p (octIdxR q r)) (fun _ _ hm => by simp [octLCB_R_mul_octLB_R, Ne.symm hm]) (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single (octIdxR (octIdxR s q) p) (fun _ _ hm => by simp [octRCB_R_mul_octRB_R, Ne.symm hm]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [trialityRRHSZ, octLCB_R_mul_octLB_R, octRCB_R_mul_octRB_R, ↓reduceIte, octMulRZ]
    by_cases h1 : octIdxR (octIdxR p (octIdxR q r)) s = a <;> by_cases h2 : octIdxR r (octIdxR (octIdxR s q) p) = a <;>
      simp only [h1, h2, eq_comm (a := a), ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_zero, mul_zero, add_zero, zero_add] <;> ring
  have hmv (F : Fin 8 → Fin 8 → Mat8R) (hT : ∀ p q, (F p q)ᵀ = F q p) (v : OctR) (m : Fin 8) :
      (tauLinR F hT D).1.mulVec v m = (4 : ℝ)⁻¹ * ∑ p, ∑ q, ∑ r, D.1 p q * F p q m r * v r := by
    change ∑ r, ((4 : ℝ)⁻¹ • ∑ p, ∑ q, D.1 p q • F p q) m r * v r = _; simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  funext a
  have hL : (D.1 *ᵥ octConjR (octMulR b c)) a = (4 : ℝ)⁻¹ * ∑ p, ∑ q, ∑ r, ∑ s, D.1 p q * b r * c s * (trialityRLHSZ p q r s a : ℝ) := by
    simp only [trialityRLHSZ, Int.cast_sub, Int.cast_ite, Int.cast_mul, Int.cast_ofNat, Int.cast_zero, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
    rw [show ∑ p, ∑ q, ∑ r, ∑ s, (if a = p then D.1 p q * b r * c s * (2 * ((octMulRZ r s q : ℝ) * (octSignRZ q : ℝ))) else 0) = 2 * (D.1 *ᵥ octConjR (octMulR b c)) a by
          rw [Finset.sum_eq_single a (fun _ _ hp => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hp]) (fun h => absurd (Finset.mem_univ _) h)]
          simp only [↓reduceIte, Matrix.mulVec, dotProduct, octConjR_apply, octMulR_eq_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring,
      show ∑ p, ∑ q, ∑ r, ∑ s, (if a = q then D.1 p q * b r * c s * (2 * ((octMulRZ r s p : ℝ) * (octSignRZ p : ℝ))) else 0) = -2 * (D.1 *ᵥ octConjR (octMulR b c)) a by
          rw [Finset.sum_comm, Finset.sum_eq_single a (fun _ _ hq => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hq]) (fun h => absurd (Finset.mem_univ _) h)]
          simp only [↓reduceIte, Matrix.mulVec, dotProduct, octConjR_apply, octMulR_eq_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [hanti a p]; ring]; ring
  have hR1 : octConjR (octMulR ((tauLR D).1 *ᵥ b) c) a =
      (4 : ℝ)⁻¹ * ∑ p, ∑ q, ∑ r, ∑ s, D.1 p q * b r * c s * ((octSignRZ a : ℝ) * ∑ m, (octLCB_R p * octLB_R q) m r * (octMulRZ m s a : ℝ)) := by
    simp only [octConjR_apply, octMulR_eq_sum, tauLR, hmv, Finset.mul_sum, Finset.sum_mul]
    have hsw : ∀ (f : Fin 8 → Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ), (∑ m, ∑ s, ∑ p, ∑ q, ∑ r, f m s p q r) = ∑ p, ∑ q, ∑ r, ∑ s, ∑ m, f m s p q r := fun f => by
      have s1 (m : Fin 8) : (∑ s, ∑ p, ∑ q, ∑ r, f m s p q r) = ∑ p, ∑ q, ∑ r, ∑ s, f m s p q r := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      simp_rw [s1]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsw]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hR2 : octConjR (octMulR b ((tauRR D).1 *ᵥ c)) a =
      (4 : ℝ)⁻¹ * ∑ p, ∑ q, ∑ r, ∑ s, D.1 p q * b r * c s * ((octSignRZ a : ℝ) * ∑ m, (octRCB_R p * octRB_R q) m s * (octMulRZ r m a : ℝ)) := by
    simp only [octConjR_apply, octMulR_eq_sum, tauRR, hmv, Finset.mul_sum]
    have hsw : ∀ (f : Fin 8 → Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ), (∑ r, ∑ m, ∑ p, ∑ q, ∑ s, f r m p q s) = ∑ p, ∑ q, ∑ r, ∑ s, ∑ m, f r m p q s := fun f => by
      have s1 (r : Fin 8) : (∑ m, ∑ p, ∑ q, ∑ s, f r m p q s) = ∑ p, ∑ q, ∑ s, ∑ m, f r m p q s := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      simp_rw [s1]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsw]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hL, Pi.add_apply, hR1, hR2, ← mul_add, ← Finset.sum_add_distrib]; congr 1
  refine Finset.sum_congr rfl fun p _ => by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hpq : p = q; · subst hpq; simp [hdiag p]
    · rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ => by rw [hbasis p q r s a hpq]; ring

private lemma octMulR_mid_nucleus {v : OctR} (h : ∀ b c : OctR, octMulR (octMulR b v) c = octMulR b (octMulR v c)) : v = (v 0) • octOne := by
  have hc (b c : OctR) : toC4 (octMulR (octMulR b v) c) = toC4 (octMulR b (octMulR v c)) := congrArg toC4 (h b c)
  have h01 := hc (ofC4 ![Complex.I, 0, 0, 0]) (ofC4 ![0, 1, 0, 0]); have h02 := hc (ofC4 ![Complex.I, 0, 0, 0]) (ofC4 ![0, 0, 1, 0]); have h12 := hc (ofC4 ![0, 1, 0, 0]) (ofC4 ![0, 0, 1, 0])
  simp only [toC4_octMulR, toC4_ofC4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, mul_zero, star_zero, star_one, Complex.star_def, sub_zero, zero_sub, zero_add, add_zero, one_mul, mul_one] at h01 h02 h12
  have hv2 : toC4 v 2 = 0 := by have h3 := congrFun h01 3; simp only [Matrix.cons_val] at h3; have hr := congrArg Complex.re h3; have hi := congrArg Complex.im h3; simp at hr hi; exact Complex.ext (by simp; linarith) (by simp; linarith)
  have hv3 : toC4 v 3 = 0 := by have h2 := congrFun h01 2; simp only [Matrix.cons_val] at h2; have hr := congrArg Complex.re h2; have hi := congrArg Complex.im h2; simp at hr hi; exact Complex.ext (by simp; linarith) (by simp; linarith)
  have hv1 : toC4 v 1 = 0 := by have h3 := congrFun h02 3; simp only [Matrix.cons_val] at h3; have hr := congrArg Complex.re h3; have hi := congrArg Complex.im h3; simp at hr hi; exact Complex.ext (by simp; linarith) (by simp; linarith)
  have hv0i : (toC4 v 0).im = 0 := by have h3 := congrFun h12 3; simp only [Matrix.cons_val] at h3; have hi := congrArg Complex.im h3; simp at hi; linarith
  apply toC4_injective; funext k; fin_cases k
  · exact Complex.ext (by simp [toC4, octOne]) (by simpa [toC4, octOne] using hv0i)
  · exact hv1.trans (Complex.ext (by simp [toC4, octOne]) (by simp [toC4, octOne]))
  · exact hv2.trans (Complex.ext (by simp [toC4, octOne]) (by simp [toC4, octOne]))
  · exact hv3.trans (Complex.ext (by simp [toC4, octOne]) (by simp [toC4, octOne]))

theorem triality_eq_of_conj_R (D D₂ D₃ : SO8R)
    (h : ∀ b c : OctR, D.1 *ᵥ octConjR (octMulR b c) = octConjR (octMulR (D₂.1 *ᵥ b) c) + octConjR (octMulR b (D₃.1 *ᵥ c))) :
    tauLR D = D₂ ∧ tauRR D = D₃ := by
  have hunique (E₂ E₃ : SO8R) (he : ∀ b c, octMulR (E₂.1 *ᵥ b) c + octMulR b (E₃.1 *ᵥ c) = 0) : E₂ = 0 ∧ E₃ = 0 := by
    set v : OctR := E₂.1 *ᵥ octOne
    have h0 : v + E₃.1 *ᵥ octOne = 0 := by have := he octOne octOne; rwa [octMulR_one_left, octMulR_one_right] at this
    have hv0 : v 0 = 0 := by
      have hsk := congrArg (fun M : Mat8R => M 0 0) ((LieAlgebra.Orthogonal.mem_so (Fin 8) ℝ _).mp E₂.2); simp only [Matrix.transpose_apply, Matrix.neg_apply] at hsk
      have hd : E₂.1 0 0 = 0 := by linarith
      simp [v, octOne, hd]
    have hE2 (b : OctR) : E₂.1 *ᵥ b = octMulR b v := eq_of_sub_eq_zero (by have hb := he b octOne; rw [octMulR_one_right, eq_neg_of_add_eq_zero_right h0, octMulR_neg_right] at hb; simpa [sub_eq_add_neg] using hb)
    have hE3 (c : OctR) : E₃.1 *ᵥ c = -octMulR v c := eq_neg_of_add_eq_zero_right (by have hc := he octOne c; rwa [octMulR_one_left] at hc)
    have hassoc (b c : OctR) : octMulR (octMulR b v) c = octMulR b (octMulR v c) := eq_of_sub_eq_zero (by have hbc := he b c; rw [hE2 b, hE3 c, octMulR_neg_right] at hbc; simpa [sub_eq_add_neg] using hbc)
    have hvz : v = 0 := by rw [octMulR_mid_nucleus hassoc, hv0, zero_smul]
    exact ⟨Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by change E₂.1 *ᵥ Pi.single j 1 = (0 : Mat8R) *ᵥ Pi.single j 1; rw [hE2, hvz, octMulR_zero_right, Matrix.zero_mulVec],
      Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by change E₃.1 *ᵥ Pi.single j 1 = (0 : Mat8R) *ᵥ Pi.single j 1; rw [hE3, hvz, octMulR_zero_left, neg_zero, Matrix.zero_mulVec]⟩
  have hu := hunique (tauLR D - D₂) (tauRR D - D₃) fun b c => by
    have h1 : octConjR (octMulR ((tauLR D - D₂).1 *ᵥ b) c + octMulR b ((tauRR D - D₃).1 *ᵥ c)) = 0 := by
      change octConjR (octMulR (((tauLR D).1 - D₂.1) *ᵥ b) c + octMulR b (((tauRR D).1 - D₃.1) *ᵥ c)) = 0
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec]; simp only [sub_eq_add_neg, octMulR_add_left, octMulR_add_right, octMulR_neg_left, octMulR_neg_right, octConjR_add, octConjR_neg]
      rw [add_add_add_comm, (triality_conj_eq_R D b c).symm.trans (h b c)]; abel
    simpa [octConjR_conj, octConjR_zero] using congrArg octConjR h1
  exact ⟨sub_eq_zero.mp hu.1, sub_eq_zero.mp hu.2⟩

theorem tauLR_tauLR (D : SO8R) : tauLR (tauLR D) = tauRR D ∧ tauRR (tauLR D) = D :=
  triality_eq_of_conj_R (tauLR D) (tauRR D) D fun b c => by
    have hdot (a : OctR) : dotProduct a ((tauLR D).1 *ᵥ octConjR (octMulR b c)) = dotProduct a (octConjR (octMulR ((tauRR D).1 *ᵥ b) c) + octConjR (octMulR b (D.1 *ᵥ c))) := by
      have h := congrArg (dotProduct c) (triality_conj_eq_R D a b); rw [so8R_dot_skew D, dotProduct_add] at h
      rw [dot_octConjR_mul_cyc (D.1 *ᵥ c) a b,
        show dotProduct c (octConjR (octMulR ((tauLR D).1 *ᵥ a) b)) = -dotProduct a ((tauLR D).1 *ᵥ octConjR (octMulR b c)) by rw [dot_octConjR_mul_cyc, dotProduct_comm, so8R_dot_skew (tauLR D), dotProduct_comm],
        dot_octConjR_mul_cyc c a ((tauRR D).1 *ᵥ b)] at h; rw [dotProduct_add]; linarith
    funext i; simpa [dotProduct_single, one_mul] using hdot (Pi.single i 1)
theorem tauLR_tauRR (D : SO8R) : tauLR (tauRR D) = D ∧ tauRR (tauRR D) = tauLR D := by have h := tauLR_tauLR (tauLR D); rwa [(tauLR_tauLR D).1, (tauLR_tauLR D).2] at h

theorem trace_tauLR_mul (D₁ D₂ : SO8R) : Matrix.trace ((tauLR D₁).1 * (tauLR D₂).1) = Matrix.trace (D₁.1 * D₂.1) := by
  have hanti (D : SO8R) (p q : Fin 8) : D.1 q p = -D.1 p q := by simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrArg (fun M : Mat8R => M p q) ((LieAlgebra.Orthogonal.mem_so (Fin 8) ℝ _).mp D.2)
  have hdiag (D : SO8R) (p : Fin 8) : D.1 p p = 0 := by linarith [hanti D p p]
  have htr4 (p q r s : Fin 8) (hpq : p ≠ q) (hrs : r ≠ s) : Matrix.trace ((octLCB_R p * octLB_R q) * (octLCB_R r * octLB_R s)) = (if r = q ∧ s = p then (8 : ℝ) else 0) - (if r = p ∧ s = q then 8 else 0) := by
    have h := congrArg (Int.cast (R := ℝ)) (tr4SumRZ_all hpq hrs); push_cast at h; rw [← h]
    change ∑ j, ∑ m, (octLCB_R p * octLB_R q) j m * (octLCB_R r * octLB_R s) m j = _; simp only [tr4SumRZ, Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ => by
      rw [Finset.sum_eq_single (octIdxR r (octIdxR s j)) (fun _ _ hm => by rw [octLCB_R_mul_octLB_R r s _ j, if_neg (Ne.symm hm), mul_zero]) (fun h => absurd (Finset.mem_univ _) h),
        octLCB_R_mul_octLB_R p q j _, octLCB_R_mul_octLB_R r s _ j, if_pos rfl]
      by_cases h1 : octIdxR p (octIdxR q (octIdxR r (octIdxR s j))) = j <;> simp only [h1, ↓reduceIte, Int.cast_mul, Int.cast_zero, zero_mul]; ring
  have hsum : ∑ p, ∑ q, ∑ r, ∑ s, D₁.1 p q * D₂.1 r s * Matrix.trace ((octLCB_R p * octLB_R q) * (octLCB_R r * octLB_R s)) = 16 * Matrix.trace (D₁.1 * D₂.1) := by
    have hi (p q : Fin 8) : ∑ r, ∑ s, D₁.1 p q * D₂.1 r s * Matrix.trace ((octLCB_R p * octLB_R q) * (octLCB_R r * octLB_R s)) = 16 * (D₁.1 p q * D₂.1 q p) := by
      by_cases hpq : p = q; · subst hpq; simp [hdiag D₁ p]
      · have heq (r s : Fin 8) : D₁.1 p q * D₂.1 r s * Matrix.trace ((octLCB_R p * octLB_R q) * (octLCB_R r * octLB_R s)) = (if r = q ∧ s = p then 8 * (D₁.1 p q * D₂.1 q p) else 0) - (if r = p ∧ s = q then 8 * (D₁.1 p q * D₂.1 p q) else 0) := by
          by_cases hrs : r = s
          · subst hrs; have h1 : ¬(r = q ∧ r = p) := fun h => hpq (h.2.symm.trans h.1); have h2 : ¬(r = p ∧ r = q) := fun h => hpq (h.1.symm.trans h.2); simp [hdiag D₂ r, h1, h2]
          · rw [htr4 p q r s hpq hrs]; by_cases h1 : r = q ∧ s = p <;> by_cases h2 : r = p ∧ s = q
            · exact absurd (h2.1.symm.trans h1.1) hpq
            · rcases h1 with ⟨rfl, rfl⟩; simp [h2]; ring
            · rcases h2 with ⟨rfl, rfl⟩; simp [h1]; ring
            · simp [h1, h2]
        simp_rw [heq, Finset.sum_sub_distrib]; have sp (a b : Fin 8) (v : ℝ) : ∑ r : Fin 8, ∑ s : Fin 8, (if r = a ∧ s = b then v else 0) = v := by rw [Finset.sum_eq_single a (fun _ _ h => Finset.sum_eq_zero fun _ _ => by simp [h]) (fun h => absurd (Finset.mem_univ _) h)]; simp
        rw [sp q p, sp p q, hanti D₂ p q]; ring
    simp_rw [hi, ← Finset.mul_sum, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have h4 : ∀ (f : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ), (∑ r, ∑ s, ∑ p, ∑ q, f r s p q) = ∑ p, ∑ q, ∑ r, ∑ s, f r s p q := fun f => by
    have s1 (r : Fin 8) : (∑ s, ∑ p, ∑ q, f r s p q) = ∑ p, ∑ q, ∑ s, f r s p q := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    simp_rw [s1]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  change Matrix.trace (((4 : ℝ)⁻¹ • ∑ p, ∑ q, D₁.1 p q • (octLCB_R p * octLB_R q)) * ((4 : ℝ)⁻¹ • ∑ r, ∑ s, D₂.1 r s • (octLCB_R r * octLB_R s))) = _
  simp only [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  rw [h4, show (∑ p, ∑ q, ∑ r, ∑ s, (4 : ℝ)⁻¹ * (D₂.1 r s * ((4 : ℝ)⁻¹ * (D₁.1 p q * Matrix.trace ((octLCB_R p * octLB_R q) * (octLCB_R r * octLB_R s)))))) =
      (16 : ℝ)⁻¹ * ∑ p, ∑ q, ∑ r, ∑ s, D₁.1 p q * D₂.1 r s * Matrix.trace ((octLCB_R p * octLB_R q) * (octLCB_R r * octLB_R s)) from by
        simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring, hsum]; ring
theorem trace_tauRR_mul (D₁ D₂ : SO8R) : Matrix.trace ((tauRR D₁).1 * (tauRR D₂).1) = Matrix.trace (D₁.1 * D₂.1) := by
  rw [← (tauLR_tauLR D₁).1, ← (tauLR_tauLR D₂).1, trace_tauLR_mul, trace_tauLR_mul]

end
end EverythingIsALie.CompactLie.F4Group
