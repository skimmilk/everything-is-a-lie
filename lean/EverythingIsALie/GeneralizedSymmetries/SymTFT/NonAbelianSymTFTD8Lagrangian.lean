/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.GeneralizedSymmetries.SymTFT.NonAbelianSymTFTD8

/-!
# Complete Classification of All 11 Bosonic Lagrangian Boundary Vectors of `Z(Vec_{D₈}) = 𝒟(D₈)`

Establishes the full boundary classification and symmetry structure of the 22-anyon quantum double
`𝒟(D₈)` constructed in `NonAbelianSymTFTD8.lean`:
1. Defines `IsLagrangianVector` (unique vacuum, bosonic support `θ_x = 1`, `S`-invariance `S n = n`,
   and Verlinde algebra-multiplication positivity `n_a n_b ≤ ∑_c N_{a,b}^c n_c`) and the 11
   canonical boundary vectors `lagrangianFamily : Fin 11 → (D8Anyon → ℕ)`.
2. Derives all 11 vectors directly from the concrete subgroups `H ≤ D₈` and alternating 2-cocycle
   slant products `β_ψ` via Davydov's subgroup–cocycle formula (`davydov_matches_lagrangian`).
3. Proves the **complete classification and rigidity theorem** (`bosonic_sInv_iff`,
   `isLagrangianVector_iff`, `bosonic_sInv_implies_lagrangian`): in `𝒟(D₈)`, unique vacuum,
   bosonic support, and `S`-invariance already uniquely force `n` to be one of the 11 Lagrangian
   boundary vectors (all 11 automatically satisfying the Verlinde inequality and having total
   quantum dimension `∑_y n_y d_y = |D₈| = 8`), and all 11 are pairwise distinct.
4. Proves three sharp axiom-independence counterexamples (dropping bosonic support, dropping
   unique vacuum `n vac = 1`, or dropping `S`-invariance).
5. Constructs bulk `(S, T, N)`-preserving autoequivalences (`outerSwap` for `s ↔ rs` and
   electric–magnetic `emSwap` for `1_rho ↔ r_0`) and proves their induced boundary dualities.
6. Bundles the complete `𝒟(D₈)` SymTFT results in `nonabelian_symtft_d8_master`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.SymTFTD8

open scoped Matrix
open EverythingIsALie.Gauge EverythingIsALie.GeneralizedSymmetries.RepD8

/-! ### 1. Bosonic Lagrangian Boundary Vectors and the 11 Canonical Solutions -/

/-- A bosonic modular-invariant Lagrangian boundary vector of `Z(Vec_{D₈})`:
unique vacuum, bosonic support (`θ_x = 1`), `S`-invariance (`S n = n`), and
Verlinde algebra-multiplication positivity (`n_a n_b ≤ ∑_c N_{a,b}^c n_c`). -/
def IsLagrangianVector (n : D8Anyon → ℕ) : Prop :=
  n .c1_00 = 1 ∧
  (∀ x : D8Anyon, 0 < n x → tTwist x = 1) ∧
  (∀ x : D8Anyon, ∑ y : D8Anyon, sMatrix x y * (n y : ℂ) = (n x : ℂ)) ∧
  (∀ a b : D8Anyon, n a * n b ≤ ∑ c : D8Anyon, verlindeCoeff a b c * n c)

/-- The 11 canonical bosonic Lagrangian boundary vectors of `𝒟(D₈)`, corresponding to the 11
conjugacy classes of pairs `(H, ψ)` with `H ≤ D₈` and `ψ ∈ H²(H, U(1))`. -/
def L_triv : D8Anyon → ℕ
  | .c1_00 | .c1_01 | .c1_10 | .c1_11 => 1 | .c1_rho => 2 | _ => 0
def L_Z2_center : D8Anyon → ℕ
  | .c1_00 | .c1_01 | .c1_10 | .c1_11 | .cz_00 | .cz_01 | .cz_10 | .cz_11 => 1 | _ => 0
def L_Z2_s : D8Anyon → ℕ
  | .c1_00 | .c1_10 | .c1_rho | .cs_00 | .cs_10 => 1 | _ => 0
def L_Z2_rs : D8Anyon → ℕ
  | .c1_00 | .c1_11 | .c1_rho | .crs_00 | .crs_10 => 1 | _ => 0
def L_Z4 : D8Anyon → ℕ
  | .c1_00 | .c1_01 | .cz_00 | .cz_01 => 1 | .cr_0 => 2 | _ => 0
def L_V4s_triv : D8Anyon → ℕ
  | .c1_00 | .c1_10 | .cz_00 | .cz_10 => 1 | .cs_00 => 2 | _ => 0
def L_V4s_twist : D8Anyon → ℕ
  | .c1_00 | .c1_10 | .cz_01 | .cz_11 => 1 | .cs_10 => 2 | _ => 0
def L_V4rs_triv : D8Anyon → ℕ
  | .c1_00 | .c1_11 | .cz_00 | .cz_11 => 1 | .crs_00 => 2 | _ => 0
def L_V4rs_twist : D8Anyon → ℕ
  | .c1_00 | .c1_11 | .cz_01 | .cz_10 => 1 | .crs_10 => 2 | _ => 0
def L_D8_triv : D8Anyon → ℕ
  | .c1_00 | .cz_00 | .cr_0 | .cs_00 | .crs_00 => 1 | _ => 0
def L_D8_twist : D8Anyon → ℕ
  | .c1_00 | .cz_01 | .cr_0 | .cs_10 | .crs_10 => 1 | _ => 0

/-- Indexed family of all 11 bosonic Lagrangian boundary vectors of `𝒟(D₈)`. -/
def lagrangianFamily : Fin 11 → (D8Anyon → ℕ)
  | 0 => L_triv | 1 => L_Z2_center | 2 => L_Z2_s | 3 => L_Z2_rs | 4 => L_Z4
  | 5 => L_V4s_triv | 6 => L_V4s_twist | 7 => L_V4rs_triv | 8 => L_V4rs_twist
  | 9 => L_D8_triv | 10 => L_D8_twist

/-- The 11 Lagrangian boundary vectors are pairwise distinct. -/
theorem lagrangian_eleven_distinct : Function.Injective lagrangianFamily := by
  intro i j hij
  have hpoint : ∀ x : D8Anyon, lagrangianFamily i x = lagrangianFamily j x := fun x => congrFun hij x
  revert i j hpoint; decide

/-! ### 2. Davydov Subgroup–Cocycle Derivation of All 11 Lagrangian Boundary Vectors -/

/-- Concrete subgroup representatives for the 8 conjugacy classes of subgroups of `D₈`. -/
def sub1 : Finset D8 := {DihedralGroup.r 0}
def subZ : Finset D8 := {DihedralGroup.r 0, DihedralGroup.r 2}
def subS : Finset D8 := {DihedralGroup.r 0, DihedralGroup.sr 0}
def subRS : Finset D8 := {DihedralGroup.r 0, DihedralGroup.sr 1}
def subR : Finset D8 := {DihedralGroup.r 0, DihedralGroup.r 1, DihedralGroup.r 2, DihedralGroup.r 3}
def subV4S : Finset D8 := {DihedralGroup.r 0, DihedralGroup.r 2, DihedralGroup.sr 0, DihedralGroup.sr 2}
def subV4RS : Finset D8 := {DihedralGroup.r 0, DihedralGroup.r 2, DihedralGroup.sr 1, DihedralGroup.sr 3}
def subD8 : Finset D8 := Finset.univ

/-- Alternating 2-cocycle slant products `β_ψ(h, k) = ψ(h, k) / ψ(k, h) ∈ {±1}` on commuting pairs. -/
def betaTriv (_ _ : D8) : ℤ := 1
def betaV4 (h k : D8) : ℤ := if h = 1 ∨ k = 1 ∨ h = k then 1 else -1
def betaD8 (h k : D8) : ℤ :=
  if h = 1 ∨ k = 1 ∨ h = k then 1
  else match h, k with | DihedralGroup.r _, DihedralGroup.r _ => 1 | _, _ => -1

/-- The 11 subgroup–cocycle pairs `(H, β_ψ)` of `D₈`. -/
def davydovSubgroup : Fin 11 → Finset D8
  | 0 => sub1 | 1 => subZ | 2 => subS | 3 => subRS | 4 => subR
  | 5 => subV4S | 6 => subV4S | 7 => subV4RS | 8 => subV4RS | 9 => subD8 | 10 => subD8

def davydovBeta : Fin 11 → (D8 → D8 → ℤ)
  | 6 => betaV4 | 8 => betaV4 | 10 => betaD8 | _ => betaTriv

/-- Every `davydovSubgroup i` is a genuine subgroup of `D₈` (contains `1`, closed under `*` and `⁻¹`). -/
theorem davydovSubgroup_is_subgroup (i : Fin 11) :
    (1 : D8) ∈ davydovSubgroup i ∧
    (∀ a ∈ davydovSubgroup i, ∀ b ∈ davydovSubgroup i, a * b ∈ davydovSubgroup i) ∧
    (∀ a ∈ davydovSubgroup i, a⁻¹ ∈ davydovSubgroup i) := by
  fin_cases i <;> decide

/-- Davydov subgroup–cocycle multiplicity formula on `𝒟(D₈)`. -/
noncomputable def davydovVec (H : Finset D8) (beta : D8 → D8 → ℤ) (x : D8Anyon) : ℂ :=
  (1 / (H.card : ℂ)) * ∑ h ∈ H, ∑ k ∈ H,
    if h * k = k * h then star (anyonChar x h k) * (beta h k : ℂ) else 0

private def davydovSumZ (H : Finset D8) (beta : D8 → D8 → ℤ) (x : D8Anyon) : ZGauss :=
  ∑ h ∈ H, ∑ k ∈ H,
    if h * k = k * h then (anyonCharZ x h k).conj * ZGauss.ofInt (beta h k) else 0

/-- All 11 Davydov `(H, ψ)` formulas match `lagrangianFamily` entry-for-entry across all 22 anyons. -/
theorem davydov_matches_lagrangian (i : Fin 11) (x : D8Anyon) :
    davydovVec (davydovSubgroup i) (davydovBeta i) x = (lagrangianFamily i x : ℂ) := by
  have hz : davydovSumZ (davydovSubgroup i) (davydovBeta i) x =
      ZGauss.ofInt ((davydovSubgroup i).card * lagrangianFamily i x) := by
    fin_cases i <;> (revert x; decide)
  have hsum :
      (∑ h ∈ davydovSubgroup i, ∑ k ∈ davydovSubgroup i,
        if h * k = k * h then star (anyonChar x h k) * (davydovBeta i h k : ℂ) else 0) =
      (davydovSumZ (davydovSubgroup i) (davydovBeta i) x).eval := by
    unfold davydovSumZ; simp only [ZGauss.eval_sum]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · simp only [anyonChar, ZGauss.eval_mul, ZGauss.eval_conj, ZGauss.eval_ofInt]
    · simp [ZGauss.eval_zero]
  have hcard : ((davydovSubgroup i).card : ℂ) ≠ 0 := by
    exact_mod_cast (by fin_cases i <;> decide : 0 < (davydovSubgroup i).card).ne'
  unfold davydovVec
  rw [hsum, hz, ZGauss.eval_ofInt, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
  field_simp [hcard]

/-! ### 3. Complete Classification and Rigidity Theorem -/

private lemma sInv_iff_int (n : D8Anyon → ℕ) (x : D8Anyon) :
    (∑ y : D8Anyon, sMatrix x y * (n y : ℂ) = (n x : ℂ)) ↔
      (∑ y : D8Anyon, sMatrixTable x y * (n y : ℤ) = 8 * (n x : ℤ)) := by
  have hlhs : ∑ y : D8Anyon, sMatrix x y * (n y : ℂ) =
      ((∑ y : D8Anyon, sMatrixTable x y * (n y : ℤ) : ℤ) : ℂ) / 8 := by
    simp only [sMatrix_eq_int_div_eight, sMatrixInt_values, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast, Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hlhs]
  refine ⟨fun h => ?_, fun h => by rw [h]; push_cast; ring⟩
  exact_mod_cast (show ((∑ y : D8Anyon, sMatrixTable x y * (n y : ℤ) : ℤ) : ℂ) = ((8 * (n x : ℤ) : ℤ) : ℂ) by
    rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]; linear_combination 8 * h)

private lemma rref_solutions (A Z R S0 S1 T0 T1 : ℕ)
    (h0 : A + 2 * Z + R + S0 + T1 = 2)
    (h1 : S1 + T0 ≤ A + 2 * Z + R) (h2 : T0 ≤ A + 2 * Z + S0) (h3 : S1 ≤ A + 2 * Z + T1)
    (h4 : S1 ≤ 2 * Z + R + S0) (h5 : T0 ≤ 2 * Z + R + T1) (h6 : S1 + T0 ≤ 2 * Z + S0 + T1)
    (p1 : (A + R + S1 + T0) % 2 = 0) (p2 : (A + S0 + T0) % 2 = 0) (p3 : (A + S1 + T1) % 2 = 0)
    (p4 : (R + S0 + S1) % 2 = 0) (p5 : (R + T0 + T1) % 2 = 0) :
    (A, Z, R, S0, S1, T0, T1) = (2, 0, 0, 0, 0, 0, 0) ∨
    (A, Z, R, S0, S1, T0, T1) = (0, 1, 0, 0, 0, 0, 0) ∨
    (A, Z, R, S0, S1, T0, T1) = (1, 0, 0, 1, 1, 0, 0) ∨
    (A, Z, R, S0, S1, T0, T1) = (1, 0, 0, 0, 0, 1, 1) ∨
    (A, Z, R, S0, S1, T0, T1) = (0, 0, 2, 0, 0, 0, 0) ∨
    (A, Z, R, S0, S1, T0, T1) = (0, 0, 0, 2, 0, 0, 0) ∨
    (A, Z, R, S0, S1, T0, T1) = (0, 1, 0, 0, 2, 0, 0) ∨
    (A, Z, R, S0, S1, T0, T1) = (0, 1, 0, 0, 0, 2, 0) ∨
    (A, Z, R, S0, S1, T0, T1) = (0, 0, 0, 0, 0, 0, 2) ∨
    (A, Z, R, S0, S1, T0, T1) = (0, 0, 1, 1, 0, 1, 0) ∨
    (A, Z, R, S0, S1, T0, T1) = (0, 0, 1, 0, 1, 0, 1) := by
  have hZ : Z = 0 ∨ Z = 1 := by omega
  rcases hZ with rfl | rfl
  · have hA : A = 0 ∨ A = 1 ∨ A = 2 := by omega
    rcases hA with rfl | rfl | rfl
    · have hR : R = 0 ∨ R = 1 ∨ R = 2 := by omega
      rcases hR with rfl | rfl | rfl
      · have hS0 : S0 = 0 ∨ S0 = 1 ∨ S0 = 2 := by omega
        rcases hS0 with rfl | rfl | rfl
        · have : T1 = 2 ∧ S1 = 0 ∧ T0 = 0 := by omega
          rcases this with ⟨rfl, rfl, rfl⟩; simp
        · omega
        · have : T1 = 0 ∧ S1 = 0 ∧ T0 = 0 := by omega
          rcases this with ⟨rfl, rfl, rfl⟩; simp
      · have hS0 : S0 = 0 ∨ S0 = 1 := by omega
        rcases hS0 with rfl | rfl
        · have : T1 = 1 ∧ S1 = 1 ∧ T0 = 0 := by omega
          rcases this with ⟨rfl, rfl, rfl⟩; simp
        · have : T1 = 0 ∧ S1 = 0 ∧ T0 = 1 := by omega
          rcases this with ⟨rfl, rfl, rfl⟩; simp
      · have : S0 = 0 ∧ T1 = 0 ∧ S1 = 0 ∧ T0 = 0 := by omega
        rcases this with ⟨rfl, rfl, rfl, rfl⟩; simp
    · have hS0 : S0 = 0 ∨ S0 = 1 := by omega
      rcases hS0 with rfl | rfl
      · have hT1 : T1 = 0 ∨ T1 = 1 := by omega
        rcases hT1 with rfl | rfl
        · omega
        · have : R = 0 ∧ S1 = 0 ∧ T0 = 1 := by omega
          rcases this with ⟨rfl, rfl, rfl⟩; simp
      · have : R = 0 ∧ T1 = 0 ∧ S1 = 1 ∧ T0 = 0 := by omega
        rcases this with ⟨rfl, rfl, rfl, rfl⟩; simp
    · have : R = 0 ∧ S0 = 0 ∧ T1 = 0 ∧ S1 = 0 ∧ T0 = 0 := by omega
      rcases this with ⟨rfl, rfl, rfl, rfl, rfl⟩; simp
  · have : A = 0 ∧ R = 0 ∧ S0 = 0 ∧ T1 = 0 := by omega
    rcases this with ⟨rfl, rfl, rfl, rfl⟩
    have hST : (S1 = 0 ∧ T0 = 0) ∨ (S1 = 2 ∧ T0 = 0) ∨ (S1 = 0 ∧ T0 = 2) := by omega
    rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private lemma verlinde_check_family (i : Fin 11) (a b : D8Anyon) :
    lagrangianFamily i a * lagrangianFamily i b ≤
      ∑ c : D8Anyon, verlindeCoeff a b c * lagrangianFamily i c := by
  by_cases ha : lagrangianFamily i a = 0
  · simp [ha]
  · by_cases hb : lagrangianFamily i b = 0
    · simp [hb]
    · simp only [verlindeCoeff_eq_fast]
      fin_cases i <;> (revert a b ha hb; decide)

/-- Every `lagrangianFamily i` is a valid bosonic Lagrangian boundary vector. -/
theorem lagrangianFamily_isLagrangian (i : Fin 11) : IsLagrangianVector (lagrangianFamily i) := by
  refine ⟨by fin_cases i <;> rfl, fun x hx => ?_, fun x => ?_, verlinde_check_family i⟩
  · rw [tTwist_eq_one_iff]; fin_cases i <;> (revert x hx; decide)
  · rw [sInv_iff_int]; fin_cases i <;> (revert x; decide)

private lemma lagrangianFamily_rref (i : Fin 11) :
    2 * (lagrangianFamily i .c1_01 : ℤ) = lagrangianFamily i .c1_rho + 2 * lagrangianFamily i .cz_11 + lagrangianFamily i .cr_0 - lagrangianFamily i .cs_10 - lagrangianFamily i .crs_00 ∧
    2 * (lagrangianFamily i .c1_10 : ℤ) = lagrangianFamily i .c1_rho + 2 * lagrangianFamily i .cz_11 + lagrangianFamily i .cs_00 - lagrangianFamily i .crs_00 ∧
    2 * (lagrangianFamily i .c1_11 : ℤ) = lagrangianFamily i .c1_rho + 2 * lagrangianFamily i .cz_11 - lagrangianFamily i .cs_10 + lagrangianFamily i .crs_10 ∧
    2 * (lagrangianFamily i .cz_00 : ℤ) = 2 * lagrangianFamily i .cz_11 + lagrangianFamily i .cr_0 + lagrangianFamily i .cs_00 - lagrangianFamily i .cs_10 ∧
    2 * (lagrangianFamily i .cz_01 : ℤ) = 2 * lagrangianFamily i .cz_11 + lagrangianFamily i .cr_0 - lagrangianFamily i .crs_00 + lagrangianFamily i .crs_10 ∧
    2 * (lagrangianFamily i .cz_10 : ℤ) = 2 * lagrangianFamily i .cz_11 + lagrangianFamily i .cs_00 - lagrangianFamily i .cs_10 - lagrangianFamily i .crs_00 + lagrangianFamily i .crs_10 := by
  revert i; decide

private lemma eq_lagrangian_of_rref (n : D8Anyon → ℕ) (i : Fin 11)
    (hvac : n .c1_00 = 1) (hnb : ∀ x : D8Anyon, isBoson x = false → n x = 0)
    (r1 : 2 * (n .c1_01 : ℤ) = n .c1_rho + 2 * n .cz_11 + n .cr_0 - n .cs_10 - n .crs_00)
    (r2 : 2 * (n .c1_10 : ℤ) = n .c1_rho + 2 * n .cz_11 + n .cs_00 - n .crs_00)
    (r3 : 2 * (n .c1_11 : ℤ) = n .c1_rho + 2 * n .cz_11 - n .cs_10 + n .crs_10)
    (r4 : 2 * (n .cz_00 : ℤ) = 2 * n .cz_11 + n .cr_0 + n .cs_00 - n .cs_10)
    (r5 : 2 * (n .cz_01 : ℤ) = 2 * n .cz_11 + n .cr_0 - n .crs_00 + n .crs_10)
    (r6 : 2 * (n .cz_10 : ℤ) = 2 * n .cz_11 + n .cs_00 - n .cs_10 - n .crs_00 + n .crs_10)
    (fA : n .c1_rho = lagrangianFamily i .c1_rho) (fZ : n .cz_11 = lagrangianFamily i .cz_11)
    (fR : n .cr_0 = lagrangianFamily i .cr_0) (fS0 : n .cs_00 = lagrangianFamily i .cs_00)
    (fS1 : n .cs_10 = lagrangianFamily i .cs_10) (fT0 : n .crs_00 = lagrangianFamily i .crs_00)
    (fT1 : n .crs_10 = lagrangianFamily i .crs_10) : n = lagrangianFamily i := by
  have lvac : lagrangianFamily i .c1_00 = 1 := (lagrangianFamily_isLagrangian i).1
  have lnb : ∀ x : D8Anyon, isBoson x = false → lagrangianFamily i x = 0 := fun x hx => by
    by_contra hne
    have ht := (tTwist_eq_one_iff x).mp ((lagrangianFamily_isLagrangian i).2.1 x (Nat.pos_of_ne_zero hne))
    rw [hx] at ht; exact Bool.noConfusion ht
  rcases lagrangianFamily_rref i with ⟨l1, l2, l3, l4, l5, l6⟩
  rw [fA, fZ, fR, fS1, fT0] at r1
  rw [fA, fZ, fS0, fT0] at r2
  rw [fA, fZ, fS1, fT1] at r3
  rw [fZ, fR, fS0, fS1] at r4
  rw [fZ, fR, fT0, fT1] at r5
  rw [fZ, fS0, fS1, fT0, fT1] at r6
  funext x
  cases x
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
  · exact fR
  · exact (hnb _ rfl).trans (lnb _ rfl).symm
  · exact (hnb _ rfl).trans (lnb _ rfl).symm
  · exact (hnb _ rfl).trans (lnb _ rfl).symm
  · exact fS0
  · exact (hnb _ rfl).trans (lnb _ rfl).symm
  · exact fS1
  · exact (hnb _ rfl).trans (lnb _ rfl).symm
  · exact fT0
  · exact (hnb _ rfl).trans (lnb _ rfl).symm
  · exact fT1
  · exact (hnb _ rfl).trans (lnb _ rfl).symm

/-- **Complete Classification of Bosonic `S`-Invariant Vectors (`n vac = 1`):**
Unique vacuum, bosonic support, and `S`-invariance alone already uniquely select the 11
canonical Lagrangian boundary vectors `lagrangianFamily 0..10`. -/
theorem bosonic_sInv_iff (n : D8Anyon → ℕ) :
    (n .c1_00 = 1 ∧ (∀ x : D8Anyon, 0 < n x → tTwist x = 1) ∧
      (∀ x : D8Anyon, ∑ y : D8Anyon, sMatrix x y * (n y : ℂ) = (n x : ℂ))) ↔
      ∃ i : Fin 11, n = lagrangianFamily i := by
  constructor
  · rintro ⟨hvac, hbos, hS⟩
    have hzero : ∀ x : D8Anyon, isBoson x = false → n x = 0 := fun x hx => by
      by_contra hne
      have ht := (tTwist_eq_one_iff x).mp (hbos x (Nat.pos_of_ne_zero hne))
      rw [hx] at ht; exact Bool.noConfusion ht
    have hzr : n .cz_rho = 0 := hzero .cz_rho rfl
    have hr1 : n .cr_1 = 0 := hzero .cr_1 rfl
    have hr2 : n .cr_2 = 0 := hzero .cr_2 rfl
    have hr3 : n .cr_3 = 0 := hzero .cr_3 rfl
    have hs01 : n .cs_01 = 0 := hzero .cs_01 rfl
    have hs11 : n .cs_11 = 0 := hzero .cs_11 rfl
    have hrs01 : n .crs_01 = 0 := hzero .crs_01 rfl
    have hrs11 : n .crs_11 = 0 := hzero .crs_11 rfl
    have e0 := (sInv_iff_int n .c1_00).mp (hS .c1_00)
    have e1 := (sInv_iff_int n .c1_rho).mp (hS .c1_rho)
    have e2 := (sInv_iff_int n .cr_0).mp (hS .cr_0)
    have e3 := (sInv_iff_int n .cs_00).mp (hS .cs_00)
    have e4 := (sInv_iff_int n .cs_10).mp (hS .cs_10)
    have e5 := (sInv_iff_int n .crs_00).mp (hS .crs_00)
    have e6 := (sInv_iff_int n .crs_10).mp (hS .crs_10)
    rw [sum_d8Anyon] at e0 e1 e2 e3 e4 e5 e6
    simp only [sMatrixTable, hvac, hzr, hr1, hr2, hr3, hs01, hs11, hrs01, hrs11,
      Nat.cast_one, Nat.cast_zero, mul_zero, add_zero, zero_mul, one_mul, mul_one] at e0 e1 e2 e3 e4 e5 e6
    have r0 : (n .c1_rho : ℤ) + 2 * n .cz_11 + n .cr_0 + n .cs_00 + n .crs_10 = 2 := by linarith
    have r1 : 2 * (n .c1_01 : ℤ) = n .c1_rho + 2 * n .cz_11 + n .cr_0 - n .cs_10 - n .crs_00 := by linarith
    have r2 : 2 * (n .c1_10 : ℤ) = n .c1_rho + 2 * n .cz_11 + n .cs_00 - n .crs_00 := by linarith
    have r3 : 2 * (n .c1_11 : ℤ) = n .c1_rho + 2 * n .cz_11 - n .cs_10 + n .crs_10 := by linarith
    have r4 : 2 * (n .cz_00 : ℤ) = 2 * n .cz_11 + n .cr_0 + n .cs_00 - n .cs_10 := by linarith
    have r5 : 2 * (n .cz_01 : ℤ) = 2 * n .cz_11 + n .cr_0 - n .crs_00 + n .crs_10 := by linarith
    have r6 : 2 * (n .cz_10 : ℤ) = 2 * n .cz_11 + n .cs_00 - n .cs_10 - n .crs_00 + n .crs_10 := by linarith
    clear e0 e1 e2 e3 e4 e5 e6
    have hsol := rref_solutions (n .c1_rho) (n .cz_11) (n .cr_0) (n .cs_00) (n .cs_10) (n .crs_00) (n .crs_10)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rcases hsol with h | h | h | h | h | h | h | h | h | h | h <;>
      simp only [Prod.mk.injEq] at h <;>
      rcases h with ⟨fA, fZ, fR, fS0, fS1, fT0, fT1⟩
    · exact ⟨0, eq_lagrangian_of_rref n 0 hvac hzero r1 r2 r3 r4 r5 r6 fA fZ fR fS0 fS1 fT0 fT1⟩
    · exact ⟨1, eq_lagrangian_of_rref n 1 hvac hzero r1 r2 r3 r4 r5 r6 fA fZ fR fS0 fS1 fT0 fT1⟩
    · exact ⟨2, eq_lagrangian_of_rref n 2 hvac hzero r1 r2 r3 r4 r5 r6 fA fZ fR fS0 fS1 fT0 fT1⟩
    · exact ⟨3, eq_lagrangian_of_rref n 3 hvac hzero r1 r2 r3 r4 r5 r6 fA fZ fR fS0 fS1 fT0 fT1⟩
    · exact ⟨4, eq_lagrangian_of_rref n 4 hvac hzero r1 r2 r3 r4 r5 r6 fA fZ fR fS0 fS1 fT0 fT1⟩
    · exact ⟨5, eq_lagrangian_of_rref n 5 hvac hzero r1 r2 r3 r4 r5 r6 fA fZ fR fS0 fS1 fT0 fT1⟩
    · exact ⟨6, eq_lagrangian_of_rref n 6 hvac hzero r1 r2 r3 r4 r5 r6 fA fZ fR fS0 fS1 fT0 fT1⟩
    · exact ⟨7, eq_lagrangian_of_rref n 7 hvac hzero r1 r2 r3 r4 r5 r6 fA fZ fR fS0 fS1 fT0 fT1⟩
    · exact ⟨8, eq_lagrangian_of_rref n 8 hvac hzero r1 r2 r3 r4 r5 r6 fA fZ fR fS0 fS1 fT0 fT1⟩
    · exact ⟨9, eq_lagrangian_of_rref n 9 hvac hzero r1 r2 r3 r4 r5 r6 fA fZ fR fS0 fS1 fT0 fT1⟩
    · exact ⟨10, eq_lagrangian_of_rref n 10 hvac hzero r1 r2 r3 r4 r5 r6 fA fZ fR fS0 fS1 fT0 fT1⟩
  · rintro ⟨i, rfl⟩
    have hL := lagrangianFamily_isLagrangian i
    exact ⟨hL.1, hL.2.1, hL.2.2.1⟩

/-- **Complete Classification of All 11 Bosonic Lagrangian Boundary Vectors of `Z(Vec_{D₈})`:**
There are exactly 11 solutions, indexed by `lagrangianFamily : Fin 11 → (D8Anyon → ℕ)`. -/
theorem isLagrangianVector_iff (n : D8Anyon → ℕ) :
    IsLagrangianVector n ↔ ∃ i : Fin 11, n = lagrangianFamily i := by
  refine ⟨fun h => (bosonic_sInv_iff n).mp ⟨h.1, h.2.1, h.2.2.1⟩, ?_⟩
  rintro ⟨i, rfl⟩; exact lagrangianFamily_isLagrangian i

/-- **Rigidity of `𝒟(D₈)` (contrast with `𝒟(S₃)`):** Every bosonic `S`-invariant vector with
unique vacuum `n(1) = 1` automatically satisfies the Verlinde algebra-multiplication inequality. -/
theorem bosonic_sInv_implies_lagrangian (n : D8Anyon → ℕ)
    (hvac : n .c1_00 = 1) (hbos : ∀ x : D8Anyon, 0 < n x → tTwist x = 1)
    (hS : ∀ x : D8Anyon, ∑ y : D8Anyon, sMatrix x y * (n y : ℂ) = (n x : ℂ)) :
    IsLagrangianVector n :=
  (isLagrangianVector_iff n).mpr ((bosonic_sInv_iff n).mp ⟨hvac, hbos, hS⟩)

/-- Every Lagrangian boundary vector has total quantum dimension `∑_y n_y d_y = |D₈| = 8`. -/
theorem lagrangian_total_qDim {n : D8Anyon → ℕ} (hn : IsLagrangianVector n) :
    ∑ y : D8Anyon, n y * qDim y = Fintype.card D8 := by
  rcases (isLagrangianVector_iff n).mp hn with ⟨i, rfl⟩
  rw [d8_card]; simp only [qDim_eval]; fin_cases i <;> decide

/-! ### 4. Sharp Axiom-Independence Counterexamples -/

/-- Non-bosonic `S`-invariant vector with unique vacuum (`1_00 + 1_01 + 1_10 + 1_11 + 1_rho + z_rho`). -/
def L_nonboson_fail : D8Anyon → ℕ
  | .c1_00 | .c1_01 | .c1_10 | .c1_11 | .c1_rho | .cz_rho => 1 | _ => 0

/-- Bosonic `S`-invariant vector with non-unique vacuum `n(1) = 2` (`L_triv + L_Z4`). -/
def L_vac2_fail (x : D8Anyon) : ℕ := L_triv x + L_Z4 x

/-- Non-Lagrangian bosonic condensable subalgebra (`1_00 + 1_01`, total dim `2 ≠ 8`). -/
def L_nonSinv_fail : D8Anyon → ℕ | .c1_00 | .c1_01 => 1 | _ => 0

/-- Dropping bosonic support admits an `S`-invariant `n(1) = 1` vector that violates both
bosonicity (`θ(z_rho) = -1`) and the Verlinde inequality at `(1_rho, z_rho)`. -/
theorem counterexample_nonboson :
    L_nonboson_fail .c1_00 = 1 ∧
    (∀ x : D8Anyon, ∑ y : D8Anyon, sMatrix x y * (L_nonboson_fail y : ℂ) = (L_nonboson_fail x : ℂ)) ∧
    ¬ (∀ a b : D8Anyon, L_nonboson_fail a * L_nonboson_fail b ≤
        ∑ c : D8Anyon, verlindeCoeff a b c * L_nonboson_fail c) ∧
    ¬ IsLagrangianVector L_nonboson_fail := by
  have hS : ∀ x : D8Anyon, ∑ y : D8Anyon, sMatrix x y * (L_nonboson_fail y : ℂ) = (L_nonboson_fail x : ℂ) :=
    fun x => (sInv_iff_int L_nonboson_fail x).mpr (by revert x; decide)
  have hV : ¬ (∀ a b : D8Anyon, L_nonboson_fail a * L_nonboson_fail b ≤
      ∑ c : D8Anyon, verlindeCoeff a b c * L_nonboson_fail c) := by
    intro h; have h1 := h .c1_rho .cz_rho
    have h0 : ∑ c : D8Anyon, verlindeCoeff .c1_rho .cz_rho c * L_nonboson_fail c = 0 := by
      simp only [verlindeCoeff_eq_fast]; decide
    rw [h0] at h1; simp [L_nonboson_fail] at h1
  exact ⟨rfl, hS, hV, fun hL => hV hL.2.2.2⟩

/-- Key non-Abelian fusion channel `1_rho ⊗ r_0 = r_1 ⊕ r_3` (purely non-bosonic outputs). -/
theorem verlindeCoeff_c1rho_cr0 :
    verlindeCoeff .c1_rho .cr_0 .cr_1 = 1 ∧ verlindeCoeff .c1_rho .cr_0 .cr_3 = 1 ∧
    (∀ c : D8Anyon, c ≠ .cr_1 → c ≠ .cr_3 → verlindeCoeff .c1_rho .cr_0 c = 0) := by
  simp only [verlindeCoeff_eq_fast]; decide

/-- Dropping `n(1) = 1` admits a bosonic `S`-invariant vector (`L_triv + L_Z4`) that violates
the Verlinde inequality at `(1_rho, r_0)` since `1_rho ⊗ r_0 = r_1 ⊕ r_3` has no bosonic summands. -/
theorem counterexample_vac2 :
    L_vac2_fail .c1_00 = 2 ∧
    (∀ x : D8Anyon, 0 < L_vac2_fail x → tTwist x = 1) ∧
    (∀ x : D8Anyon, ∑ y : D8Anyon, sMatrix x y * (L_vac2_fail y : ℂ) = (L_vac2_fail x : ℂ)) ∧
    ¬ (∀ a b : D8Anyon, L_vac2_fail a * L_vac2_fail b ≤
        ∑ c : D8Anyon, verlindeCoeff a b c * L_vac2_fail c) ∧
    ¬ IsLagrangianVector L_vac2_fail := by
  have hbos : ∀ x : D8Anyon, 0 < L_vac2_fail x → tTwist x = 1 := fun x hx => by
    rw [tTwist_eq_one_iff]; revert x hx; decide
  have hS : ∀ x : D8Anyon, ∑ y : D8Anyon, sMatrix x y * (L_vac2_fail y : ℂ) = (L_vac2_fail x : ℂ) :=
    fun x => (sInv_iff_int L_vac2_fail x).mpr (by revert x; decide)
  have hV : ¬ (∀ a b : D8Anyon, L_vac2_fail a * L_vac2_fail b ≤
      ∑ c : D8Anyon, verlindeCoeff a b c * L_vac2_fail c) := by
    intro h; have h1 := h .c1_rho .cr_0
    have h0 : ∑ c : D8Anyon, verlindeCoeff .c1_rho .cr_0 c * L_vac2_fail c = 0 := by
      simp only [verlindeCoeff_eq_fast]; decide
    rw [h0] at h1; simp [L_vac2_fail, L_triv, L_Z4] at h1
  exact ⟨rfl, hbos, hS, hV, fun hL => hV hL.2.2.2⟩

/-- Dropping `S`-invariance admits a bosonic `n(1) = 1` Verlinde-positive subalgebra (`1_00 + 1_01`)
that fails `S`-invariance and is non-Lagrangian. -/
theorem counterexample_nonSinv :
    L_nonSinv_fail .c1_00 = 1 ∧
    (∀ x : D8Anyon, 0 < L_nonSinv_fail x → tTwist x = 1) ∧
    (∀ a b : D8Anyon, L_nonSinv_fail a * L_nonSinv_fail b ≤
      ∑ c : D8Anyon, verlindeCoeff a b c * L_nonSinv_fail c) ∧
    ¬ IsLagrangianVector L_nonSinv_fail := by
  refine ⟨rfl, fun x hx => by rw [tTwist_eq_one_iff]; revert x hx; decide, ?_, ?_⟩
  · intro a b; by_cases ha : L_nonSinv_fail a = 0
    · simp [ha]
    · by_cases hb : L_nonSinv_fail b = 0
      · simp [hb]
      · simp only [verlindeCoeff_eq_fast]; revert a b ha hb; decide
  · intro hL
    have h0 := (sInv_iff_int L_nonSinv_fail .c1_00).mp (hL.2.2.1 .c1_00)
    exact absurd h0 (by decide)

/-! ### 5. Bulk Autoequivalences (`s ↔ rs` Outer Automorphism and `1_rho ↔ r_0` EM Duality) -/

/-- Outer bulk autoequivalence of `𝒟(D₈)` induced by `s ↔ rs` in `Out(D₈)`. -/
def outerSwap : D8Anyon ≃ D8Anyon where
  toFun
    | .c1_10 => .c1_11 | .c1_11 => .c1_10 | .cz_10 => .cz_11 | .cz_11 => .cz_10
    | .cs_00 => .crs_00 | .cs_01 => .crs_01 | .cs_10 => .crs_10 | .cs_11 => .crs_11
    | .crs_00 => .cs_00 | .crs_01 => .cs_01 | .crs_10 => .cs_10 | .crs_11 => .cs_11
    | x => x
  invFun
    | .c1_10 => .c1_11 | .c1_11 => .c1_10 | .cz_10 => .cz_11 | .cz_11 => .cz_10
    | .cs_00 => .crs_00 | .cs_01 => .crs_01 | .cs_10 => .crs_10 | .cs_11 => .crs_11
    | .crs_00 => .cs_00 | .crs_01 => .cs_01 | .crs_10 => .cs_10 | .crs_11 => .cs_11
    | x => x
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- Electric–magnetic bulk autoequivalence of `𝒟(D₈)` exchanging `1_rho ↔ r_0` and `z_rho ↔ r_2`. -/
def emSwap : D8Anyon ≃ D8Anyon where
  toFun
    | .c1_10 => .cz_00 | .cz_00 => .c1_10 | .c1_11 => .cz_01 | .cz_01 => .c1_11
    | .c1_rho => .cr_0 | .cr_0 => .c1_rho | .cz_rho => .cr_2 | .cr_2 => .cz_rho
    | .cs_10 => .crs_00 | .crs_00 => .cs_10 | .cs_11 => .crs_01 | .crs_01 => .cs_11
    | x => x
  invFun
    | .c1_10 => .cz_00 | .cz_00 => .c1_10 | .c1_11 => .cz_01 | .cz_01 => .c1_11
    | .c1_rho => .cr_0 | .cr_0 => .c1_rho | .cz_rho => .cr_2 | .cr_2 => .cz_rho
    | .cs_10 => .crs_00 | .crs_00 => .cs_10 | .cs_11 => .crs_01 | .crs_01 => .cs_11
    | x => x
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

private lemma verlinde_preserved_of_S_preserved (σ : D8Anyon ≃ D8Anyon)
    (hS : ∀ x y : D8Anyon, sMatrix (σ x) (σ y) = sMatrix x y)
    (h0 : σ .c1_00 = .c1_00) (a b c : D8Anyon) :
    verlindeCoeff (σ a) (σ b) (σ c) = verlindeCoeff a b c := by
  have hC : (verlindeCoeff (σ a) (σ b) (σ c) : ℂ) = (verlindeCoeff a b c : ℂ) := by
    rw [← verlinde_nonneg_int, ← verlinde_nonneg_int]
    rw [← Fintype.sum_equiv σ (fun x => sMatrix a x * sMatrix b x * star (sMatrix c x) / sMatrix .c1_00 x)
      (fun y => sMatrix (σ a) y * sMatrix (σ b) y * star (sMatrix (σ c) y) / sMatrix .c1_00 y)]
    intro x
    have h0x : sMatrix .c1_00 (σ x) = sMatrix .c1_00 x :=
      calc sMatrix .c1_00 (σ x) = sMatrix (σ .c1_00) (σ x) := by rw [h0]
        _ = sMatrix .c1_00 x := hS .c1_00 x
    rw [hS a x, hS b x, hS c x, h0x]
  exact_mod_cast hC

theorem outerSwap_preserves_modular_and_fusion :
    (∀ x y : D8Anyon, sMatrix (outerSwap x) (outerSwap y) = sMatrix x y) ∧
    (∀ x : D8Anyon, tTwist (outerSwap x) = tTwist x) ∧
    (∀ a b c : D8Anyon, verlindeCoeff (outerSwap a) (outerSwap b) (outerSwap c) = verlindeCoeff a b c) := by
  have hS : ∀ x y : D8Anyon, sMatrix (outerSwap x) (outerSwap y) = sMatrix x y := fun x y => by
    rw [sMatrix_eq_int_div_eight, sMatrix_eq_int_div_eight, sMatrixInt_values, sMatrixInt_values]
    congr 1; exact_mod_cast (by revert x y; decide : sMatrixTable (outerSwap x) (outerSwap y) = sMatrixTable x y)
  have hT : ∀ x : D8Anyon, tTwist (outerSwap x) = tTwist x := fun x => by
    rw [tTwist_eq_eval, tTwist_eq_eval]; congr 1; revert x; decide
  exact ⟨hS, hT, verlinde_preserved_of_S_preserved outerSwap hS rfl⟩

theorem emSwap_preserves_modular_and_fusion :
    (∀ x y : D8Anyon, sMatrix (emSwap x) (emSwap y) = sMatrix x y) ∧
    (∀ x : D8Anyon, tTwist (emSwap x) = tTwist x) ∧
    (∀ a b c : D8Anyon, verlindeCoeff (emSwap a) (emSwap b) (emSwap c) = verlindeCoeff a b c) := by
  have hS : ∀ x y : D8Anyon, sMatrix (emSwap x) (emSwap y) = sMatrix x y := fun x y => by
    rw [sMatrix_eq_int_div_eight, sMatrix_eq_int_div_eight, sMatrixInt_values, sMatrixInt_values]
    congr 1; exact_mod_cast (by revert x y; decide : sMatrixTable (emSwap x) (emSwap y) = sMatrixTable x y)
  have hT : ∀ x : D8Anyon, tTwist (emSwap x) = tTwist x := fun x => by
    rw [tTwist_eq_eval, tTwist_eq_eval]; congr 1; revert x; decide
  exact ⟨hS, hT, verlinde_preserved_of_S_preserved emSwap hS rfl⟩

/-- Induced Lagrangian boundary dualities under `outerSwap` and `emSwap`. -/
theorem bulk_automorphism_lagrangian_dualities :
    (fun x => L_Z2_s (outerSwap x)) = L_Z2_rs ∧
    (fun x => L_V4s_triv (outerSwap x)) = L_V4rs_triv ∧
    (fun x => L_V4s_twist (outerSwap x)) = L_V4rs_twist ∧
    (fun x => L_triv (emSwap x)) = L_Z4 :=
  ⟨funext fun x => by cases x <;> rfl, funext fun x => by cases x <;> rfl,
   funext fun x => by cases x <;> rfl, funext fun x => by cases x <;> rfl⟩

/-! ### 6. Master Summary Theorem -/

/-- Master summary theorem for the 22-anyon non-Abelian SymTFT `Z(Vec_{D₈}) = 𝒟(D₈)` and
the complete classification of all 11 bosonic Lagrangian boundary vectors. -/
theorem nonabelian_symtft_d8_master :
    (Fintype.card D8Anyon = 22) ∧
    (∑ x : D8Anyon, qDim x ^ 2 = (Fintype.card D8) ^ 2) ∧
    (∀ x y : D8Anyon, sMatrix x y = sMatrix y x) ∧
    (∀ x y : D8Anyon, star (sMatrix x y) = sMatrix x y) ∧
    (sMatrixᴴ * sMatrix = 1) ∧
    (sMatrix * sMatrix = 1) ∧
    ((sMatrix * Matrix.diagonal tTwist) ^ 3 = sMatrix * sMatrix) ∧
    (∀ a b c : D8Anyon,
      ∑ x : D8Anyon, sMatrix a x * sMatrix b x * star (sMatrix c x) / sMatrix .c1_00 x =
        (verlindeCoeff a b c : ℂ)) ∧
    (∀ u v w : TYObj (ZMod 2 × ZMod 2),
      verlindeCoeff (electricOfTY u) (electricOfTY v) (electricOfTY w) = tyFusionCoeff u v w) ∧
    (Function.Injective lagrangianFamily) ∧
    (∀ i : Fin 11, ∀ x : D8Anyon,
      davydovVec (davydovSubgroup i) (davydovBeta i) x = (lagrangianFamily i x : ℂ)) ∧
    (∀ n : D8Anyon → ℕ, IsLagrangianVector n ↔ ∃ i : Fin 11, n = lagrangianFamily i) ∧
    (∀ n : D8Anyon → ℕ, IsLagrangianVector n → ∑ y : D8Anyon, n y * qDim y = Fintype.card D8) :=
  ⟨card_d8Anyon, qDim_spectrum_and_total.2.2, sMatrix_symm, sMatrix_real, sMatrix_unitary,
   sMatrix_sq, modular_ST_cube, verlinde_nonneg_int, verlindeCoeff_RepD8.1,
   lagrangian_eleven_distinct, davydov_matches_lagrangian, isLagrangianVector_iff,
   fun _ hn => lagrangian_total_qDim hn⟩

end EverythingIsALie.GeneralizedSymmetries.SymTFTD8
