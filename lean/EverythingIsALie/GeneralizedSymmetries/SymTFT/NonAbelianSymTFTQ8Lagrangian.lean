/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.GeneralizedSymmetries.SymTFT.NonAbelianSymTFTQ8
import EverythingIsALie.GeneralizedSymmetries.SymTFT.NonAbelianSymTFTD8Lagrangian

/-!
# All 6 Bosonic Lagrangian Boundaries of `Z(Vec_{Q₈}) = 𝒟(Q₈)` and Bulk Separation from `𝒟(D₈)`

Completes the non-Abelian quaternion SymTFT classification and comparison with `𝒟(D₈)`:
1. Defines `IsLagrangianVector` for `𝒟(Q₈)` and the 6 canonical bosonic Lagrangian boundary
   vectors `lagrangianFamily : Fin 6 → (Q8Anyon → ℕ)` corresponding to the 6 subgroups
   `{1}, {±1}, ⟨i⟩, ⟨j⟩, ⟨k⟩, Q₈` with trivial Schur multiplier `H²(H, U(1)) = 1`.
2. Derives all 6 boundary vectors from the Davydov subgroup formula `(H, 1)`
   (`davydov_matches_lagrangian`).
3. Proves complete classification and rigidity (`bosonic_sInv_iff`, `isLagrangianVector_iff`,
   `bosonic_sInv_implies_lagrangian`, `lagrangian_total_qDim`).
4. Proves the bulk SymTFT separation theorem (`symtft_d8_q8_separation`): `𝒟(D₈)` and `𝒟(Q₈)`
   are not braided-equivalent (`(14, 6, 1, 1) ≠ (12, 4, 3, 3)` spin census and `11 ≠ 6`
   Lagrangian boundaries), separating `Vec_{D₈}` and `Vec_{Q₈}` up to Morita equivalence
   despite `Rep(D₈)` and `Rep(Q₈)` sharing an identical `TY(ℤ₂ × ℤ₂)` fusion ring.
5. Unites all `Rep(Q₈)` and `𝒟(Q₈)` results in `rep_q8_and_symtft_q8_master`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.RepQ8

open scoped Matrix
open EverythingIsALie.Gauge EverythingIsALie.GeneralizedSymmetries.RepD8
open EverythingIsALie.GeneralizedSymmetries.SymTFTD8 (ZGauss)

/-! ### 1. Bosonic Lagrangian Boundary Vectors and the 6 Canonical Solutions -/

/-- A bosonic modular-invariant Lagrangian boundary vector of `Z(Vec_{Q₈}) = 𝒟(Q₈)`. -/
def IsLagrangianVector (n : Q8Anyon → ℕ) : Prop :=
  n .c1_00 = 1 ∧ (∀ x : Q8Anyon, 0 < n x → tTwist x = 1) ∧
  (∀ x : Q8Anyon, ∑ y : Q8Anyon, sMatrix x y * (n y : ℂ) = (n x : ℂ)) ∧
  (∀ a b : Q8Anyon, n a * n b ≤ ∑ c : Q8Anyon, verlindeCoeff a b c * n c)

/-- The 6 canonical bosonic Lagrangian boundary vectors of `𝒟(Q₈)`, corresponding to the 6
subgroups `{1}, {±1}, ⟨i⟩, ⟨j⟩, ⟨k⟩, Q₈` with trivial Schur multiplier `H²(H, U(1)) = 1`. -/
def L_triv : Q8Anyon → ℕ | .c1_00 | .c1_01 | .c1_10 | .c1_11 => 1 | .c1_rho => 2 | _ => 0
def L_Z2   : Q8Anyon → ℕ | .c1_00 | .c1_01 | .c1_10 | .c1_11 | .cz_00 | .cz_01 | .cz_10 | .cz_11 => 1 | _ => 0
def L_Z4i  : Q8Anyon → ℕ | .c1_00 | .c1_01 | .cz_00 | .cz_01 => 1 | .ci_0 => 2 | _ => 0
def L_Z4j  : Q8Anyon → ℕ | .c1_00 | .c1_10 | .cz_00 | .cz_10 => 1 | .cj_0 => 2 | _ => 0
def L_Z4k  : Q8Anyon → ℕ | .c1_00 | .c1_11 | .cz_00 | .cz_11 => 1 | .ck_0 => 2 | _ => 0
def L_Q8   : Q8Anyon → ℕ | .c1_00 | .cz_00 | .ci_0 | .cj_0 | .ck_0 => 1 | _ => 0

/-- Indexed family of all 6 bosonic Lagrangian boundary vectors of `𝒟(Q₈)`. -/
def lagrangianFamily : Fin 6 → (Q8Anyon → ℕ)
  | 0 => L_triv | 1 => L_Z2 | 2 => L_Z4i | 3 => L_Z4j | 4 => L_Z4k | 5 => L_Q8

/-- The 6 Lagrangian boundary vectors are pairwise distinct. -/
theorem lagrangian_six_distinct : Function.Injective lagrangianFamily := by
  intro i j hij
  have hpoint : ∀ x : Q8Anyon, lagrangianFamily i x = lagrangianFamily j x := fun x => congrFun hij x
  revert i j hpoint; decide

/-! ### 2. Davydov Subgroup Derivation `(H, 1)` of All 6 Lagrangian Boundaries -/

/-- All 6 subgroups of `Q₈`: `{1}, {±1}, ⟨i⟩, ⟨j⟩, ⟨k⟩, Q₈`. -/
def davydovSubgroup : Fin 6 → Finset Q8
  | 0 => {.one} | 1 => {.one, .negOne}
  | 2 => {.one, .negOne, .i, .negI} | 3 => {.one, .negOne, .j, .negJ}
  | 4 => {.one, .negOne, .k, .negK} | 5 => Finset.univ

/-- Every `davydovSubgroup i` is a genuine subgroup of `Q₈`. -/
theorem davydovSubgroup_is_subgroup (i : Fin 6) :
    (1 : Q8) ∈ davydovSubgroup i ∧
    (∀ a ∈ davydovSubgroup i, ∀ b ∈ davydovSubgroup i, a * b ∈ davydovSubgroup i) ∧
    (∀ a ∈ davydovSubgroup i, a⁻¹ ∈ davydovSubgroup i) := by fin_cases i <;> decide

/-- Davydov subgroup multiplicity formula `(H, 1)` on `𝒟(Q₈)` (trivial 2-cocycle `β = 1`). -/
noncomputable def davydovVec (H : Finset Q8) (x : Q8Anyon) : ℂ :=
  (1 / (H.card : ℂ)) * ∑ h ∈ H, ∑ q ∈ H, if h * q = q * h then star (anyonChar x h q) else 0

private def davydovSumZ (H : Finset Q8) (x : Q8Anyon) : ZGauss :=
  ∑ h ∈ H, ∑ q ∈ H, if h * q = q * h then (anyonCharZ x h q).conj else 0

/-- All 6 Davydov `(H, 1)` formulas match `lagrangianFamily` entry-for-entry across all 22 anyons. -/
theorem davydov_matches_lagrangian (i : Fin 6) (x : Q8Anyon) :
    davydovVec (davydovSubgroup i) x = (lagrangianFamily i x : ℂ) := by
  have hz : davydovSumZ (davydovSubgroup i) x =
      ZGauss.ofInt ((davydovSubgroup i).card * lagrangianFamily i x) := by fin_cases i <;> (revert x; decide)
  have hsum : (∑ h ∈ davydovSubgroup i, ∑ q ∈ davydovSubgroup i,
        if h * q = q * h then star (anyonChar x h q) else 0) = (davydovSumZ (davydovSubgroup i) x).eval := by
    unfold davydovSumZ; simp only [ZGauss.eval_sum]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun q _ => ?_
    split_ifs
    · simp only [anyonChar, ZGauss.eval_conj]
    · simp [ZGauss.eval_zero]
  have hcard : ((davydovSubgroup i).card : ℂ) ≠ 0 := by
    exact_mod_cast (by fin_cases i <;> decide : 0 < (davydovSubgroup i).card).ne'
  unfold davydovVec
  rw [hsum, hz, ZGauss.eval_ofInt, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]; field_simp [hcard]

/-! ### 3. Complete Classification and Rigidity Theorem -/

private lemma sInv_iff_int (n : Q8Anyon → ℕ) (x : Q8Anyon) :
    (∑ y : Q8Anyon, sMatrix x y * (n y : ℂ) = (n x : ℂ)) ↔
      (∑ y : Q8Anyon, sMatrixTable x y * (n y : ℤ) = 8 * (n x : ℤ)) := by
  have hlhs : ∑ y : Q8Anyon, sMatrix x y * (n y : ℂ) =
      ((∑ y : Q8Anyon, sMatrixTable x y * (n y : ℤ) : ℤ) : ℂ) / 8 := by
    simp only [sMatrix_eq_int_div_eight, sMatrixInt_values, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast, Finset.sum_div]; exact Finset.sum_congr rfl fun y _ => by ring
  rw [hlhs]; refine ⟨fun h => ?_, fun h => by rw [h]; push_cast; ring⟩
  exact_mod_cast (show ((∑ y : Q8Anyon, sMatrixTable x y * (n y : ℤ) : ℤ) : ℂ) = ((8 * (n x : ℤ) : ℤ) : ℂ) by
    rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]; linear_combination 8 * h)

private lemma verlinde_check_family (i : Fin 6) (a b : Q8Anyon) :
    lagrangianFamily i a * lagrangianFamily i b ≤ ∑ c : Q8Anyon, verlindeCoeff a b c * lagrangianFamily i c := by
  by_cases ha : lagrangianFamily i a = 0
  · simp [ha]
  · by_cases hb : lagrangianFamily i b = 0
    · simp [hb]
    · simp only [verlindeCoeff_eq_fast]; fin_cases i <;> (revert a b ha hb; decide)

/-- Every `lagrangianFamily i` is a valid bosonic Lagrangian boundary vector. -/
theorem lagrangianFamily_isLagrangian (i : Fin 6) : IsLagrangianVector (lagrangianFamily i) := by
  refine ⟨by fin_cases i <;> rfl, fun x hx => ?_, fun x => ?_, verlinde_check_family i⟩
  · rw [tTwist_eq_one_iff]; fin_cases i <;> (revert x hx; decide)
  · rw [sInv_iff_int]; fin_cases i <;> (revert x; decide)

private lemma rref_solutions_q8 (A Z I J K : ℕ)
    (h0 : A + 2 * Z + I + J = 2) (h1 : K ≤ A + 2 * Z + I) (h2 : K ≤ A + 2 * Z + J)
    (h3 : K ≤ 2 * Z + I) (h4 : K ≤ 2 * Z + J)
    (p1 : (A + I + K) % 2 = 0) (p2 : (A + J + K) % 2 = 0) (p3 : A % 2 = 0) (p4 : (I + J) % 2 = 0) :
    (A, Z, I, J, K) = (2, 0, 0, 0, 0) ∨ (A, Z, I, J, K) = (0, 1, 0, 0, 0) ∨
    (A, Z, I, J, K) = (0, 0, 2, 0, 0) ∨ (A, Z, I, J, K) = (0, 0, 0, 2, 0) ∨
    (A, Z, I, J, K) = (0, 1, 0, 0, 2) ∨ (A, Z, I, J, K) = (0, 0, 1, 1, 1) := by
  have hZ : Z = 0 ∨ Z = 1 := by omega
  rcases hZ with rfl | rfl
  · have hA : A = 0 ∨ A = 2 := by omega
    rcases hA with rfl | rfl
    · have hI : I = 0 ∨ I = 1 ∨ I = 2 := by omega
      rcases hI with rfl | rfl | rfl
      · have hJK : J = 2 ∧ K = 0 := by omega
        rcases hJK with ⟨rfl, rfl⟩; simp
      · have hJK : J = 1 ∧ K = 1 := by omega
        rcases hJK with ⟨rfl, rfl⟩; simp
      · have hJK : J = 0 ∧ K = 0 := by omega
        rcases hJK with ⟨rfl, rfl⟩; simp
    · have hIJK : I = 0 ∧ J = 0 ∧ K = 0 := by omega
      rcases hIJK with ⟨rfl, rfl, rfl⟩; simp
  · have hrest : A = 0 ∧ I = 0 ∧ J = 0 ∧ (K = 0 ∨ K = 2) := by omega
    rcases hrest with ⟨rfl, rfl, rfl, rfl | rfl⟩ <;> simp

private lemma lagrangianFamily_rref (i : Fin 6) :
    2 * (lagrangianFamily i .c1_01 : ℤ) = lagrangianFamily i .c1_rho + 2 * lagrangianFamily i .cz_11 + lagrangianFamily i .ci_0 - lagrangianFamily i .ck_0 ∧
    2 * (lagrangianFamily i .c1_10 : ℤ) = lagrangianFamily i .c1_rho + 2 * lagrangianFamily i .cz_11 + lagrangianFamily i .cj_0 - lagrangianFamily i .ck_0 ∧
    2 * (lagrangianFamily i .c1_11 : ℤ) = lagrangianFamily i .c1_rho + 2 * lagrangianFamily i .cz_11 ∧
    2 * (lagrangianFamily i .cz_00 : ℤ) = 2 * lagrangianFamily i .cz_11 + lagrangianFamily i .ci_0 + lagrangianFamily i .cj_0 ∧
    2 * (lagrangianFamily i .cz_01 : ℤ) = 2 * lagrangianFamily i .cz_11 + lagrangianFamily i .ci_0 - lagrangianFamily i .ck_0 ∧
    2 * (lagrangianFamily i .cz_10 : ℤ) = 2 * lagrangianFamily i .cz_11 + lagrangianFamily i .cj_0 - lagrangianFamily i .ck_0 := by
  revert i; decide

private lemma eq_lagrangian_of_rref (n : Q8Anyon → ℕ) (i : Fin 6)
    (hvac : n .c1_00 = 1) (hnb : ∀ x : Q8Anyon, isBoson x = false → n x = 0)
    (r1 : 2 * (n .c1_01 : ℤ) = n .c1_rho + 2 * n .cz_11 + n .ci_0 - n .ck_0)
    (r2 : 2 * (n .c1_10 : ℤ) = n .c1_rho + 2 * n .cz_11 + n .cj_0 - n .ck_0)
    (r3 : 2 * (n .c1_11 : ℤ) = n .c1_rho + 2 * n .cz_11)
    (r4 : 2 * (n .cz_00 : ℤ) = 2 * n .cz_11 + n .ci_0 + n .cj_0)
    (r5 : 2 * (n .cz_01 : ℤ) = 2 * n .cz_11 + n .ci_0 - n .ck_0)
    (r6 : 2 * (n .cz_10 : ℤ) = 2 * n .cz_11 + n .cj_0 - n .ck_0)
    (fA : n .c1_rho = lagrangianFamily i .c1_rho) (fZ : n .cz_11 = lagrangianFamily i .cz_11)
    (fI : n .ci_0 = lagrangianFamily i .ci_0) (fJ : n .cj_0 = lagrangianFamily i .cj_0)
    (fK : n .ck_0 = lagrangianFamily i .ck_0) : n = lagrangianFamily i := by
  have lvac : lagrangianFamily i .c1_00 = 1 := (lagrangianFamily_isLagrangian i).1
  have lnb : ∀ x : Q8Anyon, isBoson x = false → lagrangianFamily i x = 0 := fun x hx => by
    by_contra hne
    have ht := (tTwist_eq_one_iff x).mp ((lagrangianFamily_isLagrangian i).2.1 x (Nat.pos_of_ne_zero hne))
    rw [hx] at ht; exact Bool.noConfusion ht
  rcases lagrangianFamily_rref i with ⟨l1, l2, l3, l4, l5, l6⟩
  rw [fA, fZ, fI, fK] at r1; rw [fA, fZ, fJ, fK] at r2; rw [fA, fZ] at r3
  rw [fZ, fI, fJ] at r4; rw [fZ, fI, fK] at r5; rw [fZ, fJ, fK] at r6
  funext x; cases x
  · exact hvac.trans lvac.symm
  · exact_mod_cast (show (n .c1_01 : ℤ) = lagrangianFamily i .c1_01 by linarith [r1, l1])
  · exact_mod_cast (show (n .c1_10 : ℤ) = lagrangianFamily i .c1_10 by linarith [r2, l2])
  · exact_mod_cast (show (n .c1_11 : ℤ) = lagrangianFamily i .c1_11 by linarith [r3, l3])
  · exact fA
  · exact_mod_cast (show (n .cz_00 : ℤ) = lagrangianFamily i .cz_00 by linarith [r4, l4])
  · exact_mod_cast (show (n .cz_01 : ℤ) = lagrangianFamily i .cz_01 by linarith [r5, l5])
  · exact_mod_cast (show (n .cz_10 : ℤ) = lagrangianFamily i .cz_10 by linarith [r6, l6])
  · exact fZ
  · exact (hnb _ rfl).trans (lnb _ rfl).symm
  · exact fI
  · exact (hnb _ rfl).trans (lnb _ rfl).symm
  · exact (hnb _ rfl).trans (lnb _ rfl).symm
  · exact (hnb _ rfl).trans (lnb _ rfl).symm
  · exact fJ
  · exact (hnb _ rfl).trans (lnb _ rfl).symm
  · exact (hnb _ rfl).trans (lnb _ rfl).symm
  · exact (hnb _ rfl).trans (lnb _ rfl).symm
  · exact fK
  · exact (hnb _ rfl).trans (lnb _ rfl).symm
  · exact (hnb _ rfl).trans (lnb _ rfl).symm
  · exact (hnb _ rfl).trans (lnb _ rfl).symm

/-- Complete classification and rigidity of bosonic `S`-invariant vectors (`n vac = 1`) in `𝒟(Q₈)`. -/
theorem bosonic_sInv_iff (n : Q8Anyon → ℕ) :
    (n .c1_00 = 1 ∧ (∀ x : Q8Anyon, 0 < n x → tTwist x = 1) ∧
      (∀ x : Q8Anyon, ∑ y : Q8Anyon, sMatrix x y * (n y : ℂ) = (n x : ℂ))) ↔
      ∃ i : Fin 6, n = lagrangianFamily i := by
  constructor
  · rintro ⟨hvac, hbos, hS⟩
    have hzero : ∀ x : Q8Anyon, isBoson x = false → n x = 0 := fun x hx => by
      by_contra hne
      have ht := (tTwist_eq_one_iff x).mp (hbos x (Nat.pos_of_ne_zero hne))
      rw [hx] at ht; exact Bool.noConfusion ht
    have hzr := hzero .cz_rho rfl
    have hi1 := hzero .ci_1 rfl; have hi2 := hzero .ci_2 rfl; have hi3 := hzero .ci_3 rfl
    have hj1 := hzero .cj_1 rfl; have hj2 := hzero .cj_2 rfl; have hj3 := hzero .cj_3 rfl
    have hk1 := hzero .ck_1 rfl; have hk2 := hzero .ck_2 rfl; have hk3 := hzero .ck_3 rfl
    have e0 := (sInv_iff_int n .c1_00).mp (hS .c1_00)
    have e1 := (sInv_iff_int n .c1_01).mp (hS .c1_01)
    have e2 := (sInv_iff_int n .c1_10).mp (hS .c1_10)
    have e3 := (sInv_iff_int n .c1_11).mp (hS .c1_11)
    have e4 := (sInv_iff_int n .c1_rho).mp (hS .c1_rho)
    have e5 := (sInv_iff_int n .cz_00).mp (hS .cz_00)
    have e6 := (sInv_iff_int n .cz_01).mp (hS .cz_01)
    have e7 := (sInv_iff_int n .cz_10).mp (hS .cz_10)
    rw [sum_q8Anyon] at e0 e1 e2 e3 e4 e5 e6 e7
    simp only [sMatrixTable, hvac, hzr, hi1, hi2, hi3, hj1, hj2, hj3, hk1, hk2, hk3,
      Nat.cast_one, Nat.cast_zero, mul_zero, add_zero, zero_mul, one_mul, mul_one] at e0 e1 e2 e3 e4 e5 e6 e7
    have r0 : (n .c1_rho : ℤ) + 2 * n .cz_11 + n .ci_0 + n .cj_0 = 2 := by linarith
    have r1 : 2 * (n .c1_01 : ℤ) = n .c1_rho + 2 * n .cz_11 + n .ci_0 - n .ck_0 := by linarith
    have r2 : 2 * (n .c1_10 : ℤ) = n .c1_rho + 2 * n .cz_11 + n .cj_0 - n .ck_0 := by linarith
    have r3 : 2 * (n .c1_11 : ℤ) = n .c1_rho + 2 * n .cz_11 := by linarith
    have r4 : 2 * (n .cz_00 : ℤ) = 2 * n .cz_11 + n .ci_0 + n .cj_0 := by linarith
    have r5 : 2 * (n .cz_01 : ℤ) = 2 * n .cz_11 + n .ci_0 - n .ck_0 := by linarith
    have r6 : 2 * (n .cz_10 : ℤ) = 2 * n .cz_11 + n .cj_0 - n .ck_0 := by linarith
    clear e0 e1 e2 e3 e4 e5 e6 e7
    have hsol := rref_solutions_q8 (n .c1_rho) (n .cz_11) (n .ci_0) (n .cj_0) (n .ck_0)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rcases hsol with h | h | h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
      rcases h with ⟨fA, fZ, fI, fJ, fK⟩
    · exact ⟨0, eq_lagrangian_of_rref n 0 hvac hzero r1 r2 r3 r4 r5 r6 fA fZ fI fJ fK⟩
    · exact ⟨1, eq_lagrangian_of_rref n 1 hvac hzero r1 r2 r3 r4 r5 r6 fA fZ fI fJ fK⟩
    · exact ⟨2, eq_lagrangian_of_rref n 2 hvac hzero r1 r2 r3 r4 r5 r6 fA fZ fI fJ fK⟩
    · exact ⟨3, eq_lagrangian_of_rref n 3 hvac hzero r1 r2 r3 r4 r5 r6 fA fZ fI fJ fK⟩
    · exact ⟨4, eq_lagrangian_of_rref n 4 hvac hzero r1 r2 r3 r4 r5 r6 fA fZ fI fJ fK⟩
    · exact ⟨5, eq_lagrangian_of_rref n 5 hvac hzero r1 r2 r3 r4 r5 r6 fA fZ fI fJ fK⟩
  · rintro ⟨i, rfl⟩; have hL := lagrangianFamily_isLagrangian i; exact ⟨hL.1, hL.2.1, hL.2.2.1⟩

/-- Complete classification of all 6 bosonic Lagrangian boundary vectors of `Z(Vec_{Q₈}) = 𝒟(Q₈)`. -/
theorem isLagrangianVector_iff (n : Q8Anyon → ℕ) :
    IsLagrangianVector n ↔ ∃ i : Fin 6, n = lagrangianFamily i := by
  refine ⟨fun h => (bosonic_sInv_iff n).mp ⟨h.1, h.2.1, h.2.2.1⟩, ?_⟩
  rintro ⟨i, rfl⟩; exact lagrangianFamily_isLagrangian i

/-- Rigidity of `𝒟(Q₈)`: unique vacuum, bosonic support, and `S`-invariance imply the Verlinde inequality. -/
theorem bosonic_sInv_implies_lagrangian (n : Q8Anyon → ℕ)
    (hvac : n .c1_00 = 1) (hbos : ∀ x : Q8Anyon, 0 < n x → tTwist x = 1)
    (hS : ∀ x : Q8Anyon, ∑ y : Q8Anyon, sMatrix x y * (n y : ℂ) = (n x : ℂ)) :
    IsLagrangianVector n := (isLagrangianVector_iff n).mpr ((bosonic_sInv_iff n).mp ⟨hvac, hbos, hS⟩)

/-- Every Lagrangian boundary vector of `𝒟(Q₈)` has total quantum dimension `∑_y n_y d_y = |Q₈| = 8`. -/
theorem lagrangian_total_qDim {n : Q8Anyon → ℕ} (hn : IsLagrangianVector n) :
    ∑ y : Q8Anyon, n y * qDim y = Fintype.card Q8 := by
  rcases (isLagrangianVector_iff n).mp hn with ⟨i, rfl⟩
  rw [q8_card]; simp only [qDim_eval]; fin_cases i <;> decide

/-! ### 4. Bulk SymTFT Separation Theorem (`𝒟(D₈) ≄ 𝒟(Q₈)`) & Master Theorem -/

/-- **Bulk SymTFT Separation Theorem:** Despite `Rep(D₈)` and `Rep(Q₈)` sharing an identical
`TY(ℤ₂ × ℤ₂)` fusion ring and both `𝒟(D₈)` and `𝒟(Q₈)` having `22` simple anyons with
identical quantum-dimension spectrum `(8, 14)` and `∑ d² = 64`:
1. Their topological spin censuses strictly differ: `(14, 6, 1, 1) ≠ (12, 4, 3, 3)`.
2. No bijection `Φ : D8Anyon ≃ Q8Anyon` preserves the modular `T`-twists (so `𝒟(D₈)` and
   `𝒟(Q₈)` cannot be braided-equivalent).
3. Their sets of bosonic Lagrangian boundary vectors have unequal cardinalities (`11 ≠ 6`),
   proving `Vec_{D₈}` and `Vec_{Q₈}` are non-Morita-equivalent. -/
theorem symtft_d8_q8_separation :
    (Fintype.card SymTFTD8.D8Anyon = 22 ∧ Fintype.card Q8Anyon = 22) ∧
    ((Finset.univ.filter (fun x : SymTFTD8.D8Anyon => SymTFTD8.tTwistZ x = 1)).card = 14 ∧
      (Finset.univ.filter (fun x : Q8Anyon => tTwistZ x = 1)).card = 12) ∧
    ((Finset.univ.filter (fun x : SymTFTD8.D8Anyon => SymTFTD8.tTwistZ x = ZGauss.negOne)).card = 6 ∧
      (Finset.univ.filter (fun x : Q8Anyon => tTwistZ x = ZGauss.negOne)).card = 4) ∧
    ((Finset.univ.filter (fun x : SymTFTD8.D8Anyon => SymTFTD8.tTwistZ x = ZGauss.imUnit)).card = 1 ∧
      (Finset.univ.filter (fun x : Q8Anyon => tTwistZ x = ZGauss.imUnit)).card = 3) ∧
    (¬ ∃ Φ : SymTFTD8.D8Anyon ≃ Q8Anyon, ∀ x : SymTFTD8.D8Anyon, tTwist (Φ x) = SymTFTD8.tTwist x) ∧
    (¬ Nonempty ({n : SymTFTD8.D8Anyon → ℕ // SymTFTD8.IsLagrangianVector n} ≃
      {n : Q8Anyon → ℕ // IsLagrangianVector n})) := by
  refine ⟨⟨SymTFTD8.card_d8Anyon, card_q8Anyon⟩,
    ⟨SymTFTD8.tTwist_spectrum.1, tTwist_spectrum.1⟩,
    ⟨SymTFTD8.tTwist_spectrum.2.1, tTwist_spectrum.2.1⟩,
    ⟨SymTFTD8.tTwist_spectrum.2.2.1, tTwist_spectrum.2.2.1⟩, ?_, ?_⟩
  · rintro ⟨Φ, hΦ⟩
    have hbij : (Finset.univ.filter (fun x : SymTFTD8.D8Anyon => SymTFTD8.tTwistZ x = 1)).card =
        (Finset.univ.filter (fun y : Q8Anyon => tTwistZ y = 1)).card := by
      refine Finset.card_bij (fun x _ => Φ x) (fun x hx => ?_) (fun _ _ _ _ h => Φ.injective h) (fun y hy => ?_)
      · rw [Finset.mem_filter] at hx ⊢
        refine ⟨Finset.mem_univ _, (ZGauss.eval_eq_one_iff _).mp ?_⟩
        rw [← tTwist_eq_eval, hΦ x, SymTFTD8.tTwist_eq_eval, hx.2, ZGauss.eval_one]
      · refine ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
        rw [Finset.mem_filter] at hy ⊢
        refine ⟨Finset.mem_univ _, (ZGauss.eval_eq_one_iff _).mp ?_⟩
        rw [← SymTFTD8.tTwist_eq_eval, ← hΦ (Φ.symm y), Φ.apply_symm_apply, tTwist_eq_eval, hy.2, ZGauss.eval_one]
    rw [SymTFTD8.tTwist_spectrum.1, tTwist_spectrum.1] at hbij; omega
  · rintro ⟨e⟩
    let eD : Fin 11 ≃ {n : SymTFTD8.D8Anyon → ℕ // SymTFTD8.IsLagrangianVector n} :=
      Equiv.ofBijective (fun i => ⟨SymTFTD8.lagrangianFamily i, SymTFTD8.lagrangianFamily_isLagrangian i⟩)
        ⟨fun i j h => SymTFTD8.lagrangian_eleven_distinct (congrArg Subtype.val h),
         fun ⟨n, hn⟩ => by rcases (SymTFTD8.isLagrangianVector_iff n).mp hn with ⟨i, rfl⟩; exact ⟨i, rfl⟩⟩
    let eQ : Fin 6 ≃ {n : Q8Anyon → ℕ // IsLagrangianVector n} :=
      Equiv.ofBijective (fun i => ⟨lagrangianFamily i, lagrangianFamily_isLagrangian i⟩)
        ⟨fun i j h => lagrangian_six_distinct (congrArg Subtype.val h),
         fun ⟨n, hn⟩ => by rcases (isLagrangianVector_iff n).mp hn with ⟨i, rfl⟩; exact ⟨i, rfl⟩⟩
    have hcard : Fintype.card (Fin 11) = Fintype.card (Fin 6) := Fintype.card_congr ((eD.trans e).trans eQ.symm)
    simp at hcard

/-- Master summary theorem uniting `Rep(Q₈) ≃ TY(ℤ₂ × ℤ₂, χ_off, -1)`, its 22-anyon SymTFT
`Z(Vec_{Q₈}) = 𝒟(Q₈)` with all 6 Lagrangian boundaries, and exact categorical + bulk separation
from `Rep(D₈)` and `𝒟(D₈)`. -/
theorem rep_q8_and_symtft_q8_master :
    (Fintype.card Q8 = 8 ∧ ((Q8.i : Q8) * Q8.j ≠ Q8.j * Q8.i) ∧
      fsIndicator (q8Char none) = -1 ∧
      fsIndicator (fun g : DihedralGroup 4 => (d8Char none g : ℂ)) = 1) ∧
    (∀ u x y z, q8CgBilin u x y • (q8CgMat u).mulVec z =
      ∑ v : ZMod 2 × ZMod 2,
        ((-1 / 2 : ℂ) * chiOff u v) • (q8CgBilin v y z • (q8CgMatR v).mulVec x)) ∧
    (∀ u v, (-1 / 2 : ℂ) * chiOff u v =
      tyFSymbol chiOff (-1) none none none none (some u) (some v)) ∧
    (Fintype.card Q8Anyon = 22 ∧ ∑ x : Q8Anyon, qDim x ^ 2 = (Fintype.card Q8) ^ 2) ∧
    ((Finset.univ.filter (fun x : Q8Anyon => tTwistZ x = 1)).card = 12 ∧
      (Finset.univ.filter (fun x : Q8Anyon => tTwistZ x = ZGauss.negOne)).card = 4 ∧
      (Finset.univ.filter (fun x : Q8Anyon => tTwistZ x = ZGauss.imUnit)).card = 3 ∧
      (Finset.univ.filter (fun x : Q8Anyon => tTwistZ x = ZGauss.negImUnit)).card = 3) ∧
    ((∀ x y : Q8Anyon, sMatrix x y = sMatrix y x) ∧ sMatrixᴴ * sMatrix = 1 ∧
      sMatrix * sMatrix = 1 ∧ (sMatrix * Matrix.diagonal tTwist) ^ 3 = sMatrix * sMatrix) ∧
    (∀ a b c : Q8Anyon,
      ∑ x : Q8Anyon, sMatrix a x * sMatrix b x * star (sMatrix c x) / sMatrix .c1_00 x =
        (verlindeCoeff a b c : ℂ)) ∧
    (∀ u v w : TYObj (ZMod 2 × ZMod 2),
      verlindeCoeff (electricOfTY u) (electricOfTY v) (electricOfTY w) = tyFusionCoeff u v w) ∧
    (Function.Injective lagrangianFamily ∧
      (∀ i : Fin 6, ∀ x : Q8Anyon, davydovVec (davydovSubgroup i) x = (lagrangianFamily i x : ℂ)) ∧
      (∀ n : Q8Anyon → ℕ, IsLagrangianVector n ↔ ∃ i : Fin 6, n = lagrangianFamily i)) ∧
    ((¬ ∃ Φ : SymTFTD8.D8Anyon ≃ Q8Anyon, ∀ x : SymTFTD8.D8Anyon, tTwist (Φ x) = SymTFTD8.tTwist x) ∧
      (¬ Nonempty ({n : SymTFTD8.D8Anyon → ℕ // SymTFTD8.IsLagrangianVector n} ≃
        {n : Q8Anyon → ℕ // IsLagrangianVector n}))) :=
  ⟨⟨q8_card, q8_nonabelian, fsIndicator_q8_rho, fsIndicator_d8_rho⟩,
   q8Cg_recoupling_6j, q8Cg_recoupling_coeff_eq_tyFSymbol,
   ⟨card_q8Anyon, qDim_spectrum_and_total.2.2⟩,
   ⟨tTwist_spectrum.1, tTwist_spectrum.2.1, tTwist_spectrum.2.2.1, tTwist_spectrum.2.2.2.1⟩,
   ⟨sMatrix_symm, sMatrix_unitary, sMatrix_sq, modular_ST_cube⟩,
   verlinde_integrality, verlindeCoeff_RepQ8.1,
   ⟨lagrangian_six_distinct, davydov_matches_lagrangian, isLagrangianVector_iff⟩,
   ⟨symtft_d8_q8_separation.2.2.2.2.1, symtft_d8_q8_separation.2.2.2.2.2⟩⟩

end EverythingIsALie.GeneralizedSymmetries.RepQ8
