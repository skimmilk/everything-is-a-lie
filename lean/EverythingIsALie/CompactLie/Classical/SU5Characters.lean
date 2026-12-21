/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.CompactLie.Classical.SUNGeneralWeyl

/-!
# Compact `SU(5)` (Georgi–Glashow GUT) Characters, `ℤ₅` Center Quintality, 4D Weyl Orthogonality, and Yukawa Selection Rules

Maximal torus `T⁴ ⊂ SU(5)` and center `Z(SU(5)) ≅ ℤ₅`, Weyl group `W(A₄) = S₅` of order `120`,
exact 10-positive-root Vandermonde factorization of the `SU(5)` Weyl denominator, continuous
all-weight Jacobi–Trudi characters `su5Char lam` with exact Weyl character and dimension formulas,
`ℤ₅` center quintality and `PSU(5)` descent, bridges to concrete compact `SU(5)` representations
(`1, 5, 5̄, 10, 15, 24`), exact 4D Weyl-measure `intervalIntegral` orthogonality on `T⁴ = [0, 2π]⁴`
with normalization `1 / (120 (2π)⁴)`, and Georgi–Glashow GUT tensor decompositions and Yukawa
singlet selection rules.
-/

namespace EverythingIsALie.CompactLie
open scoped Matrix BigOperators
noncomputable section

private abbrev Mat5 := Matrix (Fin 5) (Fin 5) ℂ
private abbrev S5 := Equiv.Perm (Fin 5)
private abbrev eI (k : ℤ) (θ : ℝ) : ℂ := Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)
private lemma star_eI (k : ℤ) (t : ℝ) : star (eI k t) = eI (-k) t := by unfold eI; rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
private lemma eI_mul (a b : ℤ) (t : ℝ) : eI a t * eI b t = eI (a + b) t := by unfold eI; rw [← Complex.exp_add]; congr 1; push_cast; ring
private lemma eI_add (k : ℤ) (s t : ℝ) : eI k (s + t) = eI k s * eI k t := by unfold eI; rw [← Complex.exp_add]; congr 1; push_cast; ring
private lemma eI_zero (k : ℤ) : eI k 0 = 1 := by simp [eI]
private lemma eI_zero_left (θ : ℝ) : eI 0 θ = 1 := by simp [eI]
private lemma eI_pow (k : ℤ) (n : ℕ) (t : ℝ) : (eI k t) ^ n = eI (k * n) t := by unfold eI; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
private lemma eI_one_int_two_pi (m : ℤ) : eI 1 ((m : ℝ) * (2 * Real.pi)) = 1 := by
  unfold eI; rw [Int.cast_one, one_mul, show (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I = (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

/-! ### 1. Maximal Torus `T⁴ ⊂ SU(5)` and Center `Z(SU(5)) ≅ ℤ₅` -/

/-- Torus angles `(θ₀, θ₁, θ₂, θ₃, -(θ₀ + θ₁ + θ₂ + θ₃))`, eigenvalues, and embedding `T⁴ ⊂ SU(5)`. -/
def su5Angle (θ : Fin 4 → ℝ) : Fin 5 → ℝ := ![θ 0, θ 1, θ 2, θ 3, -(θ 0 + θ 1 + θ 2 + θ 3)]
def su5TorusDiag (θ : Fin 4 → ℝ) (i : Fin 5) : ℂ := eI 1 (su5Angle θ i)
theorem su5TorusDiag_prod (θ : Fin 4 → ℝ) : ∏ i : Fin 5, su5TorusDiag θ i = 1 := by
  simp only [Fin.prod_univ_five, su5TorusDiag, su5Angle, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← eI_add]
  rw [show θ 0 + θ 1 + θ 2 + θ 3 + -(θ 0 + θ 1 + θ 2 + θ 3) = 0 by ring, eI_zero]
private lemma su5TorusDiag_mul_star (θ : Fin 4 → ℝ) (i : Fin 5) : su5TorusDiag θ i * star (su5TorusDiag θ i) = 1 := by simp only [su5TorusDiag, star_eI, eI_mul, add_neg_cancel, eI_zero_left]
def su5Torus (θ : Fin 4 → ℝ) : CompactSU 5 := ⟨Matrix.diagonal (su5TorusDiag θ), by
  rw [Matrix.mem_specialUnitaryGroup_iff]; refine ⟨?_, by rw [Matrix.det_diagonal]; exact su5TorusDiag_prod θ⟩
  rw [Matrix.mem_unitaryGroup_iff]
  have hst : star (Matrix.diagonal (su5TorusDiag θ)) = Matrix.diagonal fun i => star (su5TorusDiag θ i) := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij, Ne.symm]
  rw [hst, Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
  · subst hij; simpa [Matrix.diagonal] using su5TorusDiag_mul_star θ i
  · rw [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]⟩
theorem su5Torus_zero : su5Torus 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [su5Torus, su5TorusDiag, su5Angle, eI_zero]
theorem su5Torus_add (θ φ : Fin 4 → ℝ) : su5Torus (θ + φ) = su5Torus θ * su5Torus φ := Subtype.ext <| by
  change Matrix.diagonal (su5TorusDiag (θ + φ)) = Matrix.diagonal (su5TorusDiag θ) * Matrix.diagonal (su5TorusDiag φ)
  rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq, su5TorusDiag, ← eI_add]; fin_cases i; all_goals (simp [su5Angle]; try (congr 1; ring))
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- Primitive fifth root of unity `ζ₅ = e^{2πi/5}` and generator of `Z(SU(5)) ≅ ℤ₅`. -/
def su5Zeta : ℂ := eI 1 (2 * Real.pi / 5)
def su5CenterZeta : CompactSU 5 := su5Torus (fun _ => 2 * Real.pi / 5)
theorem su5Zeta_pow_five : su5Zeta ^ 5 = 1 := by rw [su5Zeta, eI_pow]; unfold eI; rw [show (((1 : ℤ) * (5 : ℕ) : ℤ) : ℂ) * ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring]; exact Complex.exp_two_pi_mul_I
theorem su5Zeta_ne_one : su5Zeta ≠ 1 := fun h => by
  have hpos : 0 < Real.sin (2 * Real.pi / 5) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hval : su5Zeta.im = Real.sin (2 * Real.pi / 5) := by unfold su5Zeta eI; rw [Int.cast_one, one_mul, Complex.exp_ofReal_mul_I_im]
  have him : su5Zeta.im = (1 : ℂ).im := congrArg Complex.im h; rw [hval, Complex.one_im] at him; linarith
theorem su5Zeta_pow_eq_one_iff (n : ℕ) : su5Zeta ^ n = 1 ↔ 5 ∣ n := by
  rw [show n = 5 * (n / 5) + n % 5 from (Nat.div_add_mod n 5).symm, pow_add, pow_mul, su5Zeta_pow_five, one_pow, one_mul, Nat.dvd_iff_mod_eq_zero]
  have hlt := Nat.mod_lt n (by norm_num : 0 < 5); interval_cases (n % 5)
  · simp
  · exact ⟨fun h => absurd (by simpa using h) su5Zeta_ne_one, fun h => by norm_num at h⟩
  · exact ⟨fun h => absurd (by linear_combination (su5Zeta ^ 4 + su5Zeta ^ 2 + 1) * h - su5Zeta * su5Zeta_pow_five) su5Zeta_ne_one, fun h => by norm_num at h⟩
  · exact ⟨fun h => absurd (by linear_combination (su5Zeta ^ 3 + 1) * h - su5Zeta * su5Zeta_pow_five) su5Zeta_ne_one, fun h => by norm_num at h⟩
  · exact ⟨fun h => absurd (by linear_combination su5Zeta_pow_five - su5Zeta * h) su5Zeta_ne_one, fun h => by norm_num at h⟩
theorem su5CenterZeta_val : su5CenterZeta.1 = su5Zeta • (1 : Mat5) := by
  have h4 : su5TorusDiag (fun _ => 2 * Real.pi / 5) 4 = su5Zeta := by
    change eI 1 (-(2 * Real.pi / 5 + 2 * Real.pi / 5 + 2 * Real.pi / 5 + 2 * Real.pi / 5)) = eI 1 (2 * Real.pi / 5)
    rw [show -(2 * Real.pi / 5 + 2 * Real.pi / 5 + 2 * Real.pi / 5 + 2 * Real.pi / 5) = 2 * Real.pi / 5 + ((-1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, eI_add, eI_one_int_two_pi, mul_one]
  have hd (i : Fin 5) : su5TorusDiag (fun _ => 2 * Real.pi / 5) i = su5Zeta := by fin_cases i; all_goals first | rfl | exact h4
  ext i j; by_cases hij : i = j <;> simp [su5CenterZeta, su5Torus, hd, hij]
theorem su5CenterZeta_central (U : CompactSU 5) : su5CenterZeta * U = U * su5CenterZeta := Subtype.ext <| by change su5CenterZeta.1 * U.1 = U.1 * su5CenterZeta.1; rw [su5CenterZeta_val]; simp
theorem su5CenterZeta_pow_five : su5CenterZeta ^ 5 = 1 := Subtype.ext <| by
  have hp (n : ℕ) : (su5CenterZeta ^ n).1 = su5Zeta ^ n • (1 : Mat5) := by induction n with | zero => simp | succ k ih => change (su5CenterZeta ^ k).1 * su5CenterZeta.1 = _; rw [ih, su5CenterZeta_val]; simp [pow_succ, smul_smul, mul_comm]
  rw [hp 5, su5Zeta_pow_five, one_smul]; rfl
theorem su5CenterZeta_ne_one : su5CenterZeta ≠ 1 := fun h => su5Zeta_ne_one <| by have h0 := congrFun (congrFun (congrArg Subtype.val h) 0) 0; rw [su5CenterZeta_val] at h0; simpa using h0

/-! ### 2. Weyl Group `W(A₄) = S₅`, Vandermonde Denominator, Jacobi–Trudi Character, and `ℤ₅` Quintality -/

theorem card_weylA4 : Fintype.card (Equiv.Perm (Fin 5)) = 120 := by rw [Fintype.card_perm, Fintype.card_fin]; decide
/-- Shifted weight `λ + ρ = (a+b+c+d+4, b+c+d+3, c+d+2, d+1, 0)`, alternant matrix, `A_λ`, and `Δ = A_0`. -/
def su5ShiftedWeight (lam : Fin 4 → ℕ) : Fin 5 → ℕ := ![lam 0 + lam 1 + lam 2 + lam 3 + 4, lam 1 + lam 2 + lam 3 + 3, lam 2 + lam 3 + 2, lam 3 + 1, 0]
def su5AltMat (m : Fin 5 → ℕ) (x : Fin 5 → ℂ) : Mat5 := Matrix.of fun i j => x i ^ m j
def su5WeylAlt (lam : Fin 4 → ℕ) (θ : Fin 4 → ℝ) : ℂ := ∑ σ : S5, ((Equiv.Perm.sign σ : ℤ) : ℂ) * Complex.exp ((∑ i : Fin 5, (su5ShiftedWeight lam (σ i) : ℂ) * (su5Angle θ i : ℂ)) * Complex.I)
def su5WeylDenom (θ : Fin 4 → ℝ) : ℂ := su5WeylAlt 0 θ
private lemma su5AltMat_det (m : Fin 5 → ℕ) (x : Fin 5 → ℂ) : (su5AltMat m x).det = ∑ σ : S5, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin 5, x i ^ m (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]; exact Finset.sum_congr rfl fun σ _ => by simp [su5AltMat, Units.smul_def, zsmul_eq_mul]
private lemma su5WeylAlt_eq_det (lam : Fin 4 → ℕ) (θ : Fin 4 → ℝ) : su5WeylAlt lam θ = (su5AltMat (su5ShiftedWeight lam) (su5TorusDiag θ)).det := by
  rw [su5AltMat_det]; unfold su5WeylAlt; refine Finset.sum_congr rfl fun σ _ => congrArg _ ?_
  simp only [Fin.sum_univ_five, Fin.prod_univ_five, su5TorusDiag, eI, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; ring
private lemma det_submatrix_rev5 (M : Mat5) : (M.submatrix id Fin.revPerm).det = M.det := by
  have hs : Equiv.Perm.sign (Fin.revPerm (n := 5)) = 1 := by decide
  rw [← Matrix.det_transpose, show (M.submatrix id Fin.revPerm)ᵀ = Mᵀ.submatrix Fin.revPerm id from rfl, Matrix.det_permute, hs, Units.val_one, Int.cast_one, one_mul, Matrix.det_transpose]
private lemma prod_Ioi5 (f : Fin 5 → Fin 5 → ℂ) : (∏ i : Fin 5, ∏ j ∈ Finset.Ioi i, f i j) = f 0 1 * f 0 2 * f 0 3 * f 0 4 * f 1 2 * f 1 3 * f 1 4 * f 2 3 * f 2 4 * f 3 4 := by
  have hI : Finset.Ioi (0 : Fin 5) = {1, 2, 3, 4} ∧ Finset.Ioi (1 : Fin 5) = {2, 3, 4} ∧ Finset.Ioi (2 : Fin 5) = {3, 4} ∧ Finset.Ioi (3 : Fin 5) = {4} ∧ Finset.Ioi (4 : Fin 5) = ∅ := by decide
  simp only [Fin.prod_univ_five, hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton, Finset.prod_empty, Fin.reduceEq, or_self, not_false_eq_true]; ring
private lemma vandermonde5_prod_rev (v : Fin 5 → ℂ) : (Matrix.vandermonde v).det = ∏ i : Fin 5, ∏ j ∈ Finset.Ioi i, (v i - v j) := by
  rw [Matrix.det_vandermonde, prod_Ioi5 (fun i j => v j - v i), prod_Ioi5 (fun i j => v i - v j)]; ring

/-- **Exact 10-Positive-Root Vandermonde Factorization** of the `SU(5)` Weyl denominator on `T⁴`. -/
theorem su5WeylDenom_eq_vandermonde (θ : Fin 4 → ℝ) : su5WeylDenom θ = ∏ i : Fin 5, ∏ j ∈ Finset.Ioi i, (su5TorusDiag θ i - su5TorusDiag θ j) := by
  rw [su5WeylDenom, su5WeylAlt_eq_det, ← det_submatrix_rev5, ← vandermonde5_prod_rev]; congr 1; ext i j; fin_cases j <;> simp [su5AltMat, su5ShiftedWeight, Matrix.vandermonde, Fin.revPerm]
private def stepL (c : ℂ) (f : ℤ → ℂ) (n : ℤ) : ℂ := f n - c * f (n - 1)
private def convH (f : ℤ → ℂ) (c : ℂ) (n : ℤ) : ℂ := if 0 ≤ n then ∑ k ∈ Finset.range (n.toNat + 1), f (n - (k : ℤ)) * c ^ k else 0
private def delta0 (n : ℤ) : ℂ := if n = 0 then 1 else 0
private lemma convH_neg (f : ℤ → ℂ) (c : ℂ) {n : ℤ} (hn : n < 0) : convH f c n = 0 := if_neg (not_le.mpr hn)
private lemma convH_delta0 (a : ℂ) (n : ℤ) : convH delta0 a n = if 0 ≤ n then a ^ n.toNat else 0 := by
  unfold convH delta0; split_ifs with hn
  · rw [Finset.sum_eq_single n.toNat (fun k _ hne => by rw [if_neg (by omega), zero_mul]) (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h), if_pos (by omega), one_mul]
  · rfl
private lemma stepL_convH_self {f : ℤ → ℂ} (hf : ∀ n < 0, f n = 0) (c : ℂ) (n : ℤ) : stepL c (convH f c) n = f n := by
  unfold stepL convH; by_cases hn : 0 ≤ n
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    cases m with | zero => simp | succ k =>
      rw [if_pos (Int.natCast_nonneg _), if_pos (by omega : (0 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) - 1), Int.toNat_natCast, show (((k + 1 : ℕ) : ℤ) - 1).toNat = k by omega, Finset.sum_range_succ', Finset.mul_sum]
      simp only [Nat.cast_zero, sub_zero, pow_zero, mul_one, pow_succ']
      rw [Finset.sum_congr rfl fun i _ => show f (((k + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ)) * (c * c ^ i) = c * (f ((((k + 1 : ℕ) : ℤ) - 1) - (i : ℤ)) * c ^ i) by rw [show ((k + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) = (((k + 1 : ℕ) : ℤ) - 1) - (i : ℤ) by push_cast; ring]; ring]; ring
  · rw [if_neg hn, if_neg (by omega), hf n (not_le.mp hn)]; ring
private lemma stepL_convH_comm {f : ℤ → ℂ} (hf : ∀ n < 0, f n = 0) (a b : ℂ) (n : ℤ) : stepL a (convH f b) n = convH (stepL a f) b n := by
  unfold stepL convH; by_cases hn : 0 ≤ n
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    cases m with | zero => simp [hf (-1) (by omega)] | succ k =>
      rw [if_pos (Int.natCast_nonneg _), if_pos (by omega : (0 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) - 1), Int.toNat_natCast, show (((k + 1 : ℕ) : ℤ) - 1).toNat = k by omega, Finset.mul_sum]
      have hadd : ∑ i ∈ Finset.range (k + 2), a * (f (((k + 1 : ℕ) : ℤ) - (i : ℤ) - 1) * b ^ i) = ∑ i ∈ Finset.range (k + 1), a * (f ((((k + 1 : ℕ) : ℤ) - 1) - (i : ℤ)) * b ^ i) := by
        rw [Finset.sum_range_succ, show ((k + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) - 1 = -1 by ring, hf (-1) (by omega), zero_mul, mul_zero, add_zero]
        exact Finset.sum_congr rfl fun i _ => by rw [show (((k + 1 : ℕ) : ℤ) - 1) - (i : ℤ) = ((k + 1 : ℕ) : ℤ) - (i : ℤ) - 1 by ring]
      rw [← hadd, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [if_neg hn, if_neg hn, if_neg (by omega)]; ring
private lemma convH_scale (f : ℤ → ℂ) (c s : ℂ) (n : ℤ) : convH (fun k => s ^ k.toNat * f k) (s * c) n = s ^ n.toNat * convH f c n := by
  unfold convH; split_ifs with hn
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
    dsimp only; rw [show (n - (k : ℤ)).toNat = n.toNat - k by omega, mul_pow, show s ^ (n.toNat - k) * f (n - (k : ℤ)) * (s ^ k * c ^ k) = (s ^ (n.toNat - k) * s ^ k) * (f (n - (k : ℤ)) * c ^ k) by ring, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  · ring
private lemma convH_continuous {α : Type*} [TopologicalSpace α] {f : α → ℤ → ℂ} {c : α → ℂ} (hf : ∀ k : ℤ, Continuous (fun a => f a k)) (hc : Continuous c) (n : ℤ) : Continuous (fun a => convH (f a) (c a) n) := by
  unfold convH; split_ifs; · exact continuous_finsetSum _ fun k _ => (hf (n - k)).mul (hc.pow k)
  · exact continuous_const
/-- Complete homogeneous symmetric polynomial `h_n(x₀, x₁, x₂, x₃, x₄)` (zero for `n < 0`). -/
def su5HomogH (x : Fin 5 → ℂ) (n : ℤ) : ℂ := convH (convH (convH (convH (convH delta0 (x 0)) (x 1)) (x 2)) (x 3)) (x 4) n
private lemma su5HomogH_neg (x : Fin 5 → ℂ) {n : ℤ} (hn : n < 0) : su5HomogH x n = 0 := convH_neg _ _ hn
private lemma su5HomogH_zero (x : Fin 5 → ℂ) : su5HomogH x 0 = 1 := by simp [su5HomogH, convH, delta0]
private lemma su5HomogH_scale (x : Fin 5 → ℂ) (s : ℂ) (n : ℤ) : su5HomogH (fun i => s * x i) n = s ^ n.toNat * su5HomogH x n := by
  have hst (f : ℤ → ℂ) (c : ℂ) : convH (fun k => s ^ k.toNat * f k) (s * c) = fun k => s ^ k.toNat * convH f c k := funext (convH_scale f c s)
  have hd : delta0 = fun k => s ^ k.toNat * delta0 k := funext fun k => by unfold delta0; split_ifs with hk <;> simp [hk]
  unfold su5HomogH; dsimp only; conv_lhs => rw [hd]; rw [hst, hst, hst, hst, convH_scale]
private def elimRow4 (a b c d : ℂ) : Fin 5 → ℂ := ![1, -(a + b + c + d), a * b + a * c + a * d + b * c + b * d + c * d, -(a * b * c + a * b * d + a * c * d + b * c * d), a * b * c * d]
private def su5ElimRow (x : Fin 5 → ℂ) : Fin 5 → Fin 5 → ℂ
  | ⟨0, _⟩ => elimRow4 (x 1) (x 2) (x 3) (x 4) | ⟨1, _⟩ => elimRow4 (x 0) (x 2) (x 3) (x 4)
  | ⟨2, _⟩ => elimRow4 (x 0) (x 1) (x 3) (x 4) | ⟨3, _⟩ => elimRow4 (x 0) (x 1) (x 2) (x 4) | ⟨4, _⟩ => elimRow4 (x 0) (x 1) (x 2) (x 3)
private lemma su5HomogH_elim (x : Fin 5 → ℂ) (i : Fin 5) (n : ℤ) : ∑ r : Fin 5, su5ElimRow x i r * su5HomogH x (n - (r : ℤ)) = if 0 ≤ n then x i ^ n.toNat else 0 := by
  have hd : ∀ k < 0, delta0 k = 0 := fun _ hk => if_neg (ne_of_lt hk)
  have hL {f : ℤ → ℂ} (hf : ∀ k < 0, f k = 0) (c : ℂ) : stepL c (convH f c) = f := funext (stepL_convH_self hf c)
  have hc {f : ℤ → ℂ} (hf : ∀ k < 0, f k = 0) (a b : ℂ) : stepL a (convH f b) = convH (stepL a f) b := funext (stepL_convH_comm hf a b)
  have hfin (a b c d e : ℂ) (heq : stepL a (stepL b (stepL c (stepL d (su5HomogH x)))) n = convH delta0 e n) : ∑ r : Fin 5, elimRow4 a b c d r * su5HomogH x (n - (r : ℤ)) = if 0 ≤ n then e ^ n.toNat else 0 := by
    rw [← convH_delta0, ← heq]; simp only [Fin.sum_univ_five, elimRow4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 by rfl, show (4 : Fin 5).val = 4 by rfl, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero, one_mul, stepL, show n - 1 - 1 = n - 2 by ring, show n - 2 - 1 = n - 3 by ring, show n - 3 - 1 = n - 4 by ring]; ring
  fin_cases i
  · exact hfin (x 1) (x 2) (x 3) (x 4) (x 0) (by unfold su5HomogH; rw [hL (fun _ => convH_neg _ _), hL (fun _ => convH_neg _ _), hL (fun _ => convH_neg _ _), hL (fun _ => convH_neg _ _)])
  · exact hfin (x 0) (x 2) (x 3) (x 4) (x 1) (by unfold su5HomogH; rw [hL (fun _ => convH_neg _ _), hL (fun _ => convH_neg _ _), hL (fun _ => convH_neg _ _), hc (fun _ => convH_neg _ _), hL hd])
  · exact hfin (x 0) (x 1) (x 3) (x 4) (x 2) (by unfold su5HomogH; rw [hL (fun _ => convH_neg _ _), hL (fun _ => convH_neg _ _), hc (fun _ => convH_neg _ _), hL (fun _ => convH_neg _ _), hc (fun _ => convH_neg _ _), hL hd])
  · exact hfin (x 0) (x 1) (x 2) (x 4) (x 3) (by unfold su5HomogH; rw [hL (fun _ => convH_neg _ _), hc (fun _ => convH_neg _ _), hL (fun _ => convH_neg _ _), hc (fun _ => convH_neg _ _), hL (fun _ => convH_neg _ _), hc (fun _ => convH_neg _ _), hL hd])
  · exact hfin (x 0) (x 1) (x 2) (x 3) (x 4) (by unfold su5HomogH; rw [hc (fun _ => convH_neg _ _), hL (fun _ => convH_neg _ _), hc (fun _ => convH_neg _ _), hL (fun _ => convH_neg _ _), hc (fun _ => convH_neg _ _), hL (fun _ => convH_neg _ _), hc (fun _ => convH_neg _ _), hL hd])

/-- Jacobi–Trudi `5 × 5` matrix, all-weight character `su5Char lam`, and Weyl dimension `su5WeylDim lam`. -/
def su5JTMat (lam : Fin 4 → ℕ) (x : Fin 5 → ℂ) : Mat5 := Matrix.of fun r j => su5HomogH x ((su5ShiftedWeight lam j : ℤ) - (r : ℤ))
def su5Char (lam : Fin 4 → ℕ) (θ : Fin 4 → ℝ) : ℂ := (su5JTMat lam (su5TorusDiag θ)).det
def su5WeylDimNum (lam : Fin 4 → ℕ) : ℕ := (lam 0 + 1) * (lam 1 + 1) * (lam 2 + 1) * (lam 3 + 1) * (lam 0 + lam 1 + 2) * (lam 1 + lam 2 + 2) * (lam 2 + lam 3 + 2) * (lam 0 + lam 1 + lam 2 + 3) * (lam 1 + lam 2 + lam 3 + 3) * (lam 0 + lam 1 + lam 2 + lam 3 + 4)
def su5WeylDim (lam : Fin 4 → ℕ) : ℕ := su5WeylDimNum lam / 288
theorem su5WeylDim_gut :
    su5WeylDim ![0, 0, 0, 0] = 1 ∧ su5WeylDim ![1, 0, 0, 0] = 5 ∧ su5WeylDim ![0, 0, 0, 1] = 5 ∧ su5WeylDim ![0, 1, 0, 0] = 10 ∧ su5WeylDim ![0, 0, 1, 0] = 10 ∧
    su5WeylDim ![2, 0, 0, 0] = 15 ∧ su5WeylDim ![1, 0, 0, 1] = 24 ∧ su5WeylDim ![1, 1, 0, 0] = 40 ∧ su5WeylDim ![0, 1, 0, 1] = 45 ∧ su5WeylDim ![1, 0, 1, 0] = 45 ∧ su5WeylDim ![0, 2, 0, 0] = 50 := by decide
theorem su5Char_continuous (lam : Fin 4 → ℕ) : Continuous (su5Char lam) := by
  have hang (i : Fin 5) : Continuous (fun θ : Fin 4 → ℝ => su5Angle θ i) := by
    fin_cases i <;> [exact continuous_apply 0; exact continuous_apply 1; exact continuous_apply 2; exact continuous_apply 3; exact ((((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2)).add (continuous_apply 3)).neg]
  have hdiag (i : Fin 5) : Continuous (fun θ : Fin 4 → ℝ => su5TorusDiag θ i) := Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp (hang i))).mul continuous_const)
  have h0 (k : ℤ) := convH_continuous (f := fun _ => delta0) (fun _ => continuous_const) (hdiag 0) k; have h1 (k : ℤ) := convH_continuous h0 (hdiag 1) k
  have h2 (k : ℤ) := convH_continuous h1 (hdiag 2) k; have h3 (k : ℤ) := convH_continuous h2 (hdiag 3) k
  exact Continuous.matrix_det (continuous_pi fun r => continuous_pi fun j => convH_continuous h3 (hdiag 4) _)
private lemma su5JTMat_zero_det (x : Fin 5 → ℂ) : (su5JTMat 0 x).det = 1 := by
  rw [← det_submatrix_rev5]
  have htri : ((su5JTMat 0 x).submatrix id Fin.revPerm).BlockTriangular id := fun r j hlt => by
    simp only [id_eq] at hlt; have hv : su5ShiftedWeight 0 (Fin.rev j) = j.1 := by fin_cases j <;> decide
    change su5HomogH x ((su5ShiftedWeight 0 (Fin.rev j) : ℤ) - (r : ℤ)) = 0; rw [hv]; exact su5HomogH_neg x (by omega)
  rw [Matrix.det_of_isUpperTriangular htri]; refine Finset.prod_eq_one fun i _ => ?_
  have hv : su5ShiftedWeight 0 (Fin.rev i) = i.1 := by fin_cases i <;> decide
  change su5HomogH x ((su5ShiftedWeight 0 (Fin.rev i) : ℤ) - (i : ℤ)) = 1; rw [hv, sub_self, su5HomogH_zero]
/-- **Exact All-Weight Compact `SU(5)` Weyl Character Formula on `T⁴`:** `Δ · χ_λ = A_λ`. -/
theorem su5_weyl_character_formula (lam : Fin 4 → ℕ) (θ : Fin 4 → ℝ) : su5WeylDenom θ * su5Char lam θ = su5WeylAlt lam θ := by
  let x := su5TorusDiag θ; let E : Mat5 := Matrix.of (su5ElimRow x)
  have hmul (μ : Fin 4 → ℕ) : E * su5JTMat μ x = su5AltMat (su5ShiftedWeight μ) x := by
    ext i j; rw [Matrix.mul_apply]; have h := su5HomogH_elim x i (su5ShiftedWeight μ j : ℤ); simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] at h; exact h
  have hE : E.det = su5WeylDenom θ := by rw [su5WeylDenom, su5WeylAlt_eq_det, ← hmul 0, Matrix.det_mul, su5JTMat_zero_det, mul_one]
  rw [su5WeylAlt_eq_det, ← hmul lam, Matrix.det_mul, hE]; rfl
private def convHInt (f : ℤ → ℤ) (n : ℤ) : ℤ := if 0 ≤ n then ∑ k ∈ Finset.range (n.toNat + 1), f (n - (k : ℤ)) else 0
private lemma convHInt_cast (f : ℤ → ℤ) (n : ℤ) : (convHInt f n : ℂ) = convH (fun k => (f k : ℂ)) 1 n := by unfold convHInt convH; split_ifs <;> simp
private lemma su5WeylDim_eq_and_dvd (lam : Fin 4 → ℕ) : 288 ∣ su5WeylDimNum lam ∧ su5Char lam 0 = (su5WeylDim lam : ℂ) := by
  have hones : su5TorusDiag 0 = fun _ => (1 : ℂ) := funext fun i => by fin_cases i <;> simp [su5TorusDiag, su5Angle, eI_zero]
  have hstep {f : ℤ → ℂ} (hf : ∀ z < 0, f z = 0) (p : ℕ → ℂ) (h0 : f 0 = p 0) (hs : ∀ r : ℕ, p (r + 1) - p r = f ((r + 1 : ℕ) : ℤ)) : ∀ k : ℕ, convH f 1 (k : ℤ) = p k := fun k => by
    induction k with | zero => simp [convH, h0] | succ r ih => have h := stepL_convH_self hf 1 ((r + 1 : ℕ) : ℤ); unfold stepL at h; rw [show ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) by omega] at h; linear_combination h + ih - hs r
  have hc1 (k : ℕ) : convH delta0 1 (k : ℤ) = 1 := by rw [convH_delta0]; simp
  have hc2 := hstep (fun _ => convH_neg _ _) (fun k => (k : ℂ) + 1) (by simpa using hc1 0) (fun r => by rw [hc1]; push_cast; ring)
  have hc3 := hstep (fun _ => convH_neg _ _) (fun k => ((k : ℂ) + 1) * ((k : ℂ) + 2) / 2) (by simpa using hc2 0) (fun r => by rw [hc2]; push_cast; ring)
  have hc4 := hstep (fun _ => convH_neg _ _) (fun k => ((k : ℂ) + 1) * ((k : ℂ) + 2) * ((k : ℂ) + 3) / 6) (by rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, hc3 0]; norm_num) (fun r => by rw [hc3]; push_cast; ring)
  have hc5 := hstep (fun _ => convH_neg _ _) (fun k => ((k : ℂ) + 1) * ((k : ℂ) + 2) * ((k : ℂ) + 3) * ((k : ℂ) + 4) / 24) (by rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, hc4 0]; norm_num) (fun r => by rw [hc4]; push_cast; ring)
  have hH1 (n : ℤ) (hn : -4 ≤ n) : su5HomogH (fun _ => 1) n = ((n + 1 : ℂ) * (n + 2) * (n + 3) * (n + 4)) / 24 := by
    by_cases h0 : 0 ≤ n; · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0; simpa [su5HomogH] using hc5 m
    · rw [su5HomogH_neg _ (not_le.mp h0)]; rcases (by omega : n = -1 ∨ n = -2 ∨ n = -3 ∨ n = -4) with rfl | rfl | rfl | rfl <;> norm_num
  let C : Mat5 := Matrix.of ![![(24 : ℂ) / 24, 50 / 24, 35 / 24, 10 / 24, 1 / 24], ![0, 6 / 24, 11 / 24, 6 / 24, 1 / 24], ![0, -2 / 24, -1 / 24, 2 / 24, 1 / 24], ![0, 2 / 24, -1 / 24, -2 / 24, 1 / 24], ![0, -6 / 24, 11 / 24, -6 / 24, 1 / 24]]
  have hfac (μ : Fin 4 → ℕ) : su5JTMat μ (fun _ => 1) = C * (Matrix.vandermonde fun j => (su5ShiftedWeight μ j : ℂ))ᵀ := by ext r j; rw [Matrix.mul_apply, su5JTMat, Matrix.of_apply, hH1 _ (by omega)]; fin_cases r <;> (simp [C, Fin.sum_univ_five]; ring)
  have hvdet (μ : Fin 4 → ℕ) : (Matrix.vandermonde fun j => (su5ShiftedWeight μ j : ℂ)).det = (su5WeylDimNum μ : ℂ) := by rw [vandermonde5_prod_rev, prod_Ioi5]; simp only [su5ShiftedWeight, su5WeylDimNum, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
  have hCdet : C.det * 288 = 1 := by have h0 := congrArg Matrix.det (hfac 0); rw [su5JTMat_zero_det, Matrix.det_mul, Matrix.det_transpose, hvdet 0, show su5WeylDimNum 0 = 288 by decide] at h0; norm_num at h0; exact h0.symm
  have h288 : (288 : ℂ) * su5Char lam 0 = (su5WeylDimNum lam : ℂ) := by rw [su5Char, hones, hfac lam, Matrix.det_mul, Matrix.det_transpose, hvdet lam]; linear_combination (su5WeylDimNum lam : ℂ) * hCdet
  let dInt : ℤ → ℤ := fun k => if k = 0 then 1 else 0; let hInt : ℤ → ℤ := convHInt (convHInt (convHInt (convHInt (convHInt dInt))))
  have hInt_cast (n : ℤ) : (hInt n : ℂ) = su5HomogH (fun _ => 1) n := by
    have hd : (fun k => (dInt k : ℂ)) = delta0 := funext fun k => by unfold dInt delta0; split_ifs <;> simp
    simp only [hInt, su5HomogH, convHInt_cast, hd]
  let MInt : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun r j => hInt ((su5ShiftedWeight lam j : ℤ) - (r : ℤ))
  have hMcast : su5Char lam 0 = (MInt.det : ℂ) := by rw [su5Char, hones, show su5JTMat lam (fun _ => 1) = MInt.map (Int.castRingHom ℂ) from by ext r j; simp [su5JTMat, MInt, hInt_cast]]; exact (RingHom.map_det (Int.castRingHom ℂ) MInt).symm
  have hdvd : 288 ∣ su5WeylDimNum lam := by rw [hMcast] at h288; have hz : (288 : ℤ) * MInt.det = (su5WeylDimNum lam : ℤ) := (by exact_mod_cast h288); exact Int.natCast_dvd_natCast.mp ⟨MInt.det, hz.symm⟩
  exact ⟨hdvd, mul_left_cancel₀ (by norm_num : (288 : ℂ) ≠ 0) (h288.trans (by exact_mod_cast (Nat.mul_div_cancel' hdvd).symm))⟩
theorem su5WeylDim_dvd (lam : Fin 4 → ℕ) : 288 ∣ su5WeylDimNum lam := (su5WeylDim_eq_and_dvd lam).1
theorem su5Char_zero (lam : Fin 4 → ℕ) : su5Char lam 0 = (su5WeylDim lam : ℂ) := (su5WeylDim_eq_and_dvd lam).2

/-- Exact `ℤ₅` center shift on `T⁴`, center values, and `PSU(5)` descent criterion for all `lam : Fin 4 → ℕ`. -/
theorem su5Char_shift_center (lam : Fin 4 → ℕ) (θ : Fin 4 → ℝ) : su5Char lam (θ + fun _ => 2 * Real.pi / 5) = su5Zeta ^ (lam 0 + 2 * lam 1 + 3 * lam 2 + 4 * lam 3) * su5Char lam θ := by
  have hx : su5TorusDiag (θ + fun _ => 2 * Real.pi / 5) = fun i => su5Zeta * su5TorusDiag θ i := funext fun i => by
    have hmul := congrFun (congrFun (congrArg Subtype.val ((su5Torus_add θ (fun _ => 2 * Real.pi / 5)).trans (by rw [← su5CenterZeta, ← su5CenterZeta_central]))) i) i
    rw [show (su5CenterZeta * su5Torus θ).1 = su5CenterZeta.1 * (su5Torus θ).1 from rfl, su5CenterZeta_val] at hmul; simpa [su5Torus] using hmul
  have hz : su5Zeta ≠ 0 := Complex.exp_ne_zero _
  have hfac : su5JTMat lam (fun i => su5Zeta * su5TorusDiag θ i) = Matrix.diagonal (fun r : Fin 5 => su5Zeta ^ (-(r : ℤ))) * su5JTMat lam (su5TorusDiag θ) * Matrix.diagonal (fun j : Fin 5 => su5Zeta ^ (su5ShiftedWeight lam j : ℤ)) := by
    ext r j; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, su5JTMat, Matrix.of_apply]
    by_cases h0 : 0 ≤ (su5ShiftedWeight lam j : ℤ) - (r : ℤ)
    · rw [su5HomogH_scale, ← zpow_natCast, Int.toNat_of_nonneg h0, show su5Zeta ^ (-(r : ℤ)) * su5HomogH (su5TorusDiag θ) ((su5ShiftedWeight lam j : ℤ) - (r : ℤ)) * su5Zeta ^ (su5ShiftedWeight lam j : ℤ) = (su5Zeta ^ (su5ShiftedWeight lam j : ℤ) * su5Zeta ^ (-(r : ℤ))) * su5HomogH (su5TorusDiag θ) ((su5ShiftedWeight lam j : ℤ) - (r : ℤ)) by ring, ← zpow_add₀ hz, ← sub_eq_add_neg]
    · rw [su5HomogH_neg _ (not_le.mp h0), su5HomogH_neg _ (not_le.mp h0), mul_zero, zero_mul]
  rw [su5Char, su5Char, hx, hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, Fin.prod_univ_five, Fin.prod_univ_five]
  simp only [su5ShiftedWeight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 by rfl, show (4 : Fin 5).val = 4 by rfl]
  rw [mul_right_comm, ← zpow_add₀ hz, ← zpow_add₀ hz, ← zpow_add₀ hz, ← zpow_add₀ hz, ← zpow_add₀ hz, ← zpow_add₀ hz, ← zpow_add₀ hz, ← zpow_add₀ hz, ← zpow_add₀ hz]; congr 1; rw [← zpow_natCast]; congr 1; push_cast; ring
theorem su5Char_center (lam : Fin 4 → ℕ) : su5Char lam (fun _ => 2 * Real.pi / 5) = su5Zeta ^ (lam 0 + 2 * lam 1 + 3 * lam 2 + 4 * lam 3) * (su5WeylDim lam : ℂ) := by simpa [su5Char_zero] using su5Char_shift_center lam 0
theorem su5_psu5_descent_criterion (lam : Fin 4 → ℕ) : su5Char lam (fun _ => 2 * Real.pi / 5) = (su5WeylDim lam : ℂ) ↔ 5 ∣ (lam 0 + 2 * lam 1 + 3 * lam 2 + 4 * lam 3) := by
  have hdim : (su5WeylDim lam : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr <| by
    have h1 : 1 ≤ (lam 0 + 1) * (lam 1 + 1) * (lam 2 + 1) * (lam 3 + 1) := Nat.succ_le_of_lt (by positivity)
    have h2 : 288 ≤ (lam 0 + lam 1 + 2) * (lam 1 + lam 2 + 2) * (lam 2 + lam 3 + 2) * (lam 0 + lam 1 + lam 2 + 3) * (lam 1 + lam 2 + lam 3 + 3) * (lam 0 + lam 1 + lam 2 + lam 3 + 4) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 2 ≤ lam 0 + lam 1 + 2) (by omega : 2 ≤ lam 1 + lam 2 + 2)) (by omega : 2 ≤ lam 2 + lam 3 + 2)) (by omega : 3 ≤ lam 0 + lam 1 + lam 2 + 3)) (by omega : 3 ≤ lam 1 + lam 2 + lam 3 + 3)) (by omega : 4 ≤ lam 0 + lam 1 + lam 2 + lam 3 + 4)
    have h3 : 288 ≤ su5WeylDimNum lam := by have hmul := Nat.mul_le_mul h1 h2; rw [one_mul] at hmul; convert hmul using 1; unfold su5WeylDimNum; ring
    unfold su5WeylDim; omega
  rw [su5Char_center, ← su5Zeta_pow_eq_one_iff]; exact ⟨fun h => mul_right_cancel₀ hdim (by simpa using h), fun h => by rw [h, one_mul]⟩
/-- `1` and `24` descend to `PSU(5)`, whereas `5, 5̄, 10, 10̄, 15, 45` carry nontrivial `ℤ₅` quintality. -/
theorem su5_gut_psu5_descent_separation :
    (su5Char ![0, 0, 0, 0] (fun _ => 2 * Real.pi / 5) = 1 ∧ su5Char ![1, 0, 0, 1] (fun _ => 2 * Real.pi / 5) = 24) ∧
    (su5Char ![1, 0, 0, 0] (fun _ => 2 * Real.pi / 5) ≠ 5 ∧ su5Char ![0, 0, 0, 1] (fun _ => 2 * Real.pi / 5) ≠ 5 ∧ su5Char ![0, 1, 0, 0] (fun _ => 2 * Real.pi / 5) ≠ 10 ∧
     su5Char ![0, 0, 1, 0] (fun _ => 2 * Real.pi / 5) ≠ 10 ∧ su5Char ![2, 0, 0, 0] (fun _ => 2 * Real.pi / 5) ≠ 15 ∧ su5Char ![0, 1, 0, 1] (fun _ => 2 * Real.pi / 5) ≠ 45) := by
  have hyes (lam : Fin 4 → ℕ) (d : ℕ) (hd : su5WeylDim lam = d) (h5 : 5 ∣ (lam 0 + 2 * lam 1 + 3 * lam 2 + 4 * lam 3)) : su5Char lam (fun _ => 2 * Real.pi / 5) = (d : ℂ) := by rw [← hd]; exact (su5_psu5_descent_criterion lam).mpr h5
  have hno (lam : Fin 4 → ℕ) (d : ℕ) (hd : su5WeylDim lam = d) (h5 : ¬ 5 ∣ (lam 0 + 2 * lam 1 + 3 * lam 2 + 4 * lam 3)) : su5Char lam (fun _ => 2 * Real.pi / 5) ≠ (d : ℂ) := by rw [← hd]; exact mt (su5_psu5_descent_criterion lam).mp h5
  exact ⟨⟨by simpa using hyes ![0, 0, 0, 0] 1 (by decide) (by decide), by simpa using hyes ![1, 0, 0, 1] 24 (by decide) (by decide)⟩,
    ⟨by simpa using hno ![1, 0, 0, 0] 5 (by decide) (by decide), by simpa using hno ![0, 0, 0, 1] 5 (by decide) (by decide), by simpa using hno ![0, 1, 0, 0] 10 (by decide) (by decide),
     by simpa using hno ![0, 0, 1, 0] 10 (by decide) (by decide), by simpa using hno ![2, 0, 0, 0] 15 (by decide) (by decide), by simpa using hno ![0, 1, 0, 1] 45 (by decide) (by decide)⟩⟩

/-! ### 3. Concrete Compact `SU(5)` Representation Bridges (`1, 5, 5̄, 10, 15, 24`) and Center Action -/

/-- Trivial 1-dimensional complex representation of `CompactSU 5`. -/
def su5TrivRep : CompactSU 5 →* Module.End ℂ ℂ where toFun _ := LinearMap.id; map_one' := rfl; map_mul' _ _ := rfl
private def elem1 (x : Fin 5 → ℂ) : ℂ := x 0 + x 1 + x 2 + x 3 + x 4
private def elem2 (x : Fin 5 → ℂ) : ℂ := x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 0 * x 4 + x 1 * x 2 + x 1 * x 3 + x 1 * x 4 + x 2 * x 3 + x 2 * x 4 + x 3 * x 4
private def elem3 (x : Fin 5 → ℂ) : ℂ := x 0 * x 1 * x 2 + x 0 * x 1 * x 3 + x 0 * x 1 * x 4 + x 0 * x 2 * x 3 + x 0 * x 2 * x 4 + x 0 * x 3 * x 4 + x 1 * x 2 * x 3 + x 1 * x 2 * x 4 + x 1 * x 3 * x 4 + x 2 * x 3 * x 4
private def elem4 (x : Fin 5 → ℂ) : ℂ := x 0 * x 1 * x 2 * x 3 + x 0 * x 1 * x 2 * x 4 + x 0 * x 1 * x 3 * x 4 + x 0 * x 2 * x 3 * x 4 + x 1 * x 2 * x 3 * x 4
private lemma su5HomogH_newton (x : Fin 5 → ℂ) (n : ℤ) :
    su5HomogH x n - elem1 x * su5HomogH x (n - 1) + elem2 x * su5HomogH x (n - 2) - elem3 x * su5HomogH x (n - 3) + elem4 x * su5HomogH x (n - 4) - (x 0 * x 1 * x 2 * x 3 * x 4) * su5HomogH x (n - 5) = delta0 n := by
  have h1 := su5HomogH_elim x 0 n; have h2 := su5HomogH_elim x 0 (n - 1)
  have hL : (if 0 ≤ n then x 0 ^ n.toNat else 0) - x 0 * (if 0 ≤ n - 1 then x 0 ^ (n - 1).toNat else 0) = delta0 n := by
    rw [← convH_delta0, ← convH_delta0]; exact stepL_convH_self (fun _ hk => if_neg (ne_of_lt hk)) (x 0) n
  simp only [Fin.sum_univ_five, su5ElimRow, elimRow4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 by rfl, show (4 : Fin 5).val = 4 by rfl, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero, one_mul, show n - 1 - 1 = n - 2 by ring, show n - 1 - 2 = n - 3 by ring, show n - 1 - 3 = n - 4 by ring, show n - 1 - 4 = n - 5 by ring] at h1 h2
  simp only [elem1, elem2, elem3, elem4]
  linear_combination h1 - x 0 * h2 + hL
private lemma su5JTMat_det_eq_det4 (lam : Fin 4 → ℕ) (x : Fin 5 → ℂ) : (su5JTMat lam x).det = (Matrix.of fun (r j : Fin 4) => su5HomogH x ((su5ShiftedWeight lam j.castSucc : ℤ) - (r.succ : ℤ))).det := by
  rw [← Matrix.det_transpose, Matrix.det_succ_row _ (4 : Fin 5), Fin.sum_univ_five]
  have h4 (k : Fin 5) : (su5JTMat lam x)ᵀ 4 k = if k = 0 then 1 else 0 := by
    fin_cases k <;> simp [su5JTMat, su5ShiftedWeight, su5HomogH_zero, su5HomogH_neg x (by omega : (-1 : ℤ) < 0), su5HomogH_neg x (by omega : (-2 : ℤ) < 0), su5HomogH_neg x (by omega : (-3 : ℤ) < 0), su5HomogH_neg x (by omega : (-4 : ℤ) < 0)]
  simp only [h4, ↓reduceIte, Fin.reduceEq, zero_mul, mul_zero, add_zero, Fin.val_zero, show (4 : Fin 5).val = 4 by rfl]
  rw [show (-1 : ℂ) ^ (4 + 0) = 1 by norm_num, one_mul, one_mul, ← Matrix.det_transpose]; congr 1; ext r j; simp [su5JTMat, show Fin.succAbove (4 : Fin 5) j = j.castSucc from congrFun Fin.succAbove_last j]
private lemma su5Char_gut_elem (θ : Fin 4 → ℝ) : let x := su5TorusDiag θ
    su5Char ![0, 0, 0, 0] θ = 1 ∧ su5Char ![1, 0, 0, 0] θ = elem1 x ∧ su5Char ![0, 0, 0, 1] θ = elem4 x ∧ su5Char ![0, 1, 0, 0] θ = elem2 x ∧ su5Char ![0, 0, 1, 0] θ = elem3 x ∧
    su5Char ![2, 0, 0, 0] θ = elem1 x ^ 2 - elem2 x ∧ su5Char ![1, 0, 0, 1] θ = elem1 x * elem4 x - 1 ∧ su5Char ![0, 1, 0, 1] θ = elem2 x * elem4 x - elem1 x ∧ su5Char ![1, 0, 1, 0] θ = elem1 x * elem3 x - elem4 x ∧ su5Char ![0, 2, 0, 0] θ = elem2 x ^ 2 - elem1 x * elem3 x := by
  let x := su5TorusDiag θ; have hprod : x 0 * x 1 * x 2 * x 3 * x 4 = 1 := by simpa [Fin.prod_univ_five] using su5TorusDiag_prod θ
  have h0 : su5HomogH x 0 = 1 := su5HomogH_zero x; have hm1 : su5HomogH x (-1) = 0 := su5HomogH_neg x (by omega)
  have hm2 : su5HomogH x (-2) = 0 := su5HomogH_neg x (by omega); have hm3 : su5HomogH x (-3) = 0 := su5HomogH_neg x (by omega); have hm4 : su5HomogH x (-4) = 0 := su5HomogH_neg x (by omega)
  have hnewt (n : ℤ) (hn : n ≠ 0) : su5HomogH x n = elem1 x * su5HomogH x (n - 1) - elem2 x * su5HomogH x (n - 2) + elem3 x * su5HomogH x (n - 3) - elem4 x * su5HomogH x (n - 4) + su5HomogH x (n - 5) := by
    have h := su5HomogH_newton x n; simp only [delta0, if_neg hn, hprod, one_mul] at h; linear_combination h
  have h1 : su5HomogH x 1 = elem1 x := by rw [hnewt 1 (by omega)]; norm_num [h0, hm1, hm2, hm3, hm4]
  have h2 : su5HomogH x 2 = elem1 x ^ 2 - elem2 x := by rw [hnewt 2 (by omega)]; norm_num [h0, hm1, hm2, hm3, h1]; ring
  have h3 : su5HomogH x 3 = elem1 x ^ 3 - 2 * elem1 x * elem2 x + elem3 x := by rw [hnewt 3 (by omega)]; norm_num [h0, hm1, hm2, h1, h2]; ring
  have h4 : su5HomogH x 4 = elem1 x ^ 4 - 3 * elem1 x ^ 2 * elem2 x + elem2 x ^ 2 + 2 * elem1 x * elem3 x - elem4 x := by rw [hnewt 4 (by omega)]; norm_num [h0, hm1, h1, h2, h3]; ring
  have h5 : su5HomogH x 5 = elem1 x ^ 5 - 4 * elem1 x ^ 3 * elem2 x + 3 * elem1 x * elem2 x ^ 2 + 3 * elem1 x ^ 2 * elem3 x - 2 * elem2 x * elem3 x - 2 * elem1 x * elem4 x + 1 := by rw [hnewt 5 (by omega)]; norm_num [h0, h1, h2, h3, h4]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (change (su5JTMat _ x).det = _; rw [su5JTMat_det_eq_det4, Matrix.det_succ_row_zero]; simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove, su5ShiftedWeight, h0, hm1, hm2, hm3, h1, h2, h3, h4, h5]; try ring)
private lemma su5Torus_traces_and_stars (θ : Fin 4 → ℝ) : let x := su5TorusDiag θ
    (su5Torus θ).1.trace = elem1 x ∧ star (su5Torus θ).1.trace = elem4 x ∧ ((su5Torus θ).1 * (su5Torus θ).1).trace = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 ∧ star (elem2 x) = elem3 x := by
  let x := su5TorusDiag θ; have hprod : x 0 * x 1 * x 2 * x 3 * x 4 = 1 := by simpa [Fin.prod_univ_five] using su5TorusDiag_prod θ
  have htr : (su5Torus θ).1.trace = elem1 x := by simp [su5Torus, Matrix.trace, Fin.sum_univ_five, elem1, x]
  have hs1 (i : Fin 5) (p : ℂ) (hp : x i * p = 1) : star (x i) = p := mul_left_cancel₀ (show x i ≠ 0 from Complex.exp_ne_zero _) (by rw [su5TorusDiag_mul_star, hp])
  have hs2 (i j : Fin 5) (p : ℂ) (hp : x i * x j * p = 1) : star (su5TorusDiag θ i) * star (su5TorusDiag θ j) = p :=
    mul_left_cancel₀ (mul_ne_zero (show x i ≠ 0 from Complex.exp_ne_zero _) (show x j ≠ 0 from Complex.exp_ne_zero _))
      (by rw [show x i * x j * (star (su5TorusDiag θ i) * star (su5TorusDiag θ j)) = (x i * star (x i)) * (x j * star (x j)) by ring, su5TorusDiag_mul_star, su5TorusDiag_mul_star, one_mul, hp])
  refine ⟨htr, by rw [htr]; simp only [elem1, elem4, star_add]; rw [hs1 0 (x 1 * x 2 * x 3 * x 4) (by linear_combination hprod), hs1 1 (x 0 * x 2 * x 3 * x 4) (by linear_combination hprod), hs1 2 (x 0 * x 1 * x 3 * x 4) (by linear_combination hprod), hs1 3 (x 0 * x 1 * x 2 * x 4) (by linear_combination hprod), hs1 4 (x 0 * x 1 * x 2 * x 3) (by linear_combination hprod)]; ring,
    by change (Matrix.diagonal x * Matrix.diagonal x).trace = _; rw [Matrix.diagonal_mul_diagonal]; simp [Matrix.trace, Fin.sum_univ_five, sq, x],
    by simp only [elem2, elem3, star_add, star_mul']; rw [hs2 0 1 (x 2 * x 3 * x 4) (by linear_combination hprod), hs2 0 2 (x 1 * x 3 * x 4) (by linear_combination hprod), hs2 0 3 (x 1 * x 2 * x 4) (by linear_combination hprod), hs2 0 4 (x 1 * x 2 * x 3) (by linear_combination hprod), hs2 1 2 (x 0 * x 3 * x 4) (by linear_combination hprod), hs2 1 3 (x 0 * x 2 * x 4) (by linear_combination hprod), hs2 1 4 (x 0 * x 2 * x 3) (by linear_combination hprod), hs2 2 3 (x 0 * x 1 * x 4) (by linear_combination hprod), hs2 2 4 (x 0 * x 1 * x 3) (by linear_combination hprod), hs2 3 4 (x 0 * x 1 * x 2) (by linear_combination hprod)]; ring⟩

/-- Exact character and Weyl-numerator bridges on `T⁴` for all six concrete compact `SU(5)` representations `1, 5, 5̄, 10, 15, 24`. -/
theorem su5_concrete_groupChar_eq (θ : Fin 4 → ℝ) :
    groupChar su5TrivRep (su5Torus θ) = su5Char ![0, 0, 0, 0] θ ∧ groupChar (suFundGroupRep 5) (su5Torus θ) = su5Char ![1, 0, 0, 0] θ ∧
    groupChar (suAntifundGroupRep 5) (su5Torus θ) = su5Char ![0, 0, 0, 1] θ ∧ groupChar (suAntisym2GroupRep 5) (su5Torus θ) = su5Char ![0, 1, 0, 0] θ ∧
    groupChar (suSym2GroupRep 5) (su5Torus θ) = su5Char ![2, 0, 0, 0] θ ∧ groupChar (suAdjGroupRep 5) (su5Torus θ) = su5Char ![1, 0, 0, 1] θ := by
  have he := su5Char_gut_elem θ; have ht := su5Torus_traces_and_stars θ
  exact ⟨by simp [groupChar, su5TrivRep, he.1], by rw [char_suFundGroupRep, ht.1, he.2.1], by rw [char_suAntifundGroupRep, ht.2.1, he.2.2.1],
    by rw [char_suAntisym2GroupRep, ht.1, ht.2.2.1, he.2.2.2.1]; simp only [elem1, elem2]; ring, by rw [char_suSym2GroupRep, ht.1, ht.2.2.1, he.2.2.2.2.2.1]; simp only [elem1, elem2]; ring, by rw [char_suAdjGroupRep (by norm_num), ht.2.1, ht.1, he.2.2.2.2.2.2.1]⟩
theorem su5_concrete_groupChar_weylAlt (θ : Fin 4 → ℝ) :
    su5WeylDenom θ * groupChar su5TrivRep (su5Torus θ) = su5WeylAlt ![0, 0, 0, 0] θ ∧ su5WeylDenom θ * groupChar (suFundGroupRep 5) (su5Torus θ) = su5WeylAlt ![1, 0, 0, 0] θ ∧
    su5WeylDenom θ * groupChar (suAntifundGroupRep 5) (su5Torus θ) = su5WeylAlt ![0, 0, 0, 1] θ ∧ su5WeylDenom θ * groupChar (suAntisym2GroupRep 5) (su5Torus θ) = su5WeylAlt ![0, 1, 0, 0] θ ∧
    su5WeylDenom θ * groupChar (suSym2GroupRep 5) (su5Torus θ) = su5WeylAlt ![2, 0, 0, 0] θ ∧ su5WeylDenom θ * groupChar (suAdjGroupRep 5) (su5Torus θ) = su5WeylAlt ![1, 0, 0, 1] θ := by
  have h := su5_concrete_groupChar_eq θ
  exact ⟨by rw [h.1, su5_weyl_character_formula], by rw [h.2.1, su5_weyl_character_formula], by rw [h.2.2.1, su5_weyl_character_formula],
    by rw [h.2.2.2.1, su5_weyl_character_formula], by rw [h.2.2.2.2.1, su5_weyl_character_formula], by rw [h.2.2.2.2.2, su5_weyl_character_formula]⟩
/-- Concrete `ℤ₅` center action on `5, 5̄, 10, 15, 24`: `24` descends to `PSU(5)`, while `5, 5̄, 10, 15` act faithfully. -/
theorem su5_concrete_center_action :
    suFundGroupRep 5 su5CenterZeta = su5Zeta • LinearMap.id ∧ suAntifundGroupRep 5 su5CenterZeta = star su5Zeta • LinearMap.id ∧
    suAntisym2GroupRep 5 su5CenterZeta = (su5Zeta ^ 2) • LinearMap.id ∧ suSym2GroupRep 5 su5CenterZeta = (su5Zeta ^ 2) • LinearMap.id ∧
    suAdjGroupRep 5 su5CenterZeta = LinearMap.id ∧ suFundGroupRep 5 su5CenterZeta ≠ LinearMap.id ∧ suAntisym2GroupRep 5 su5CenterZeta ≠ LinearMap.id := by
  have hmv (c : ℂ) (v : Fin 5 → ℂ) : (c • (1 : Mat5)) *ᵥ v = c • v := by rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  have hst (c : ℂ) : (c • (1 : Mat5)).map star = star c • (1 : Mat5) := by ext i j; by_cases hij : i = j <;> simp [hij]
  have hzs : star su5Zeta * su5Zeta = 1 := by rw [mul_comm]; simpa [su5Zeta, su5TorusDiag, su5Angle] using su5TorusDiag_mul_star (fun _ => 2 * Real.pi / 5) 0
  have hz2 : su5Zeta ^ 2 ≠ 1 := fun h => by rw [su5Zeta_pow_eq_one_iff] at h; omega
  exact ⟨LinearMap.ext fun v => by change su5CenterZeta.1 *ᵥ v = _; rw [su5CenterZeta_val, hmv]; rfl,
    LinearMap.ext fun v => by change (su5CenterZeta.1.map star) *ᵥ v = _; rw [su5CenterZeta_val, hst, hmv]; rfl,
    LinearMap.ext fun X => Subtype.ext <| by change su5CenterZeta.1 * X.1 * su5CenterZeta.1ᵀ = _; rw [su5CenterZeta_val]; simp [smul_smul, sq],
    LinearMap.ext fun X => Subtype.ext <| by change su5CenterZeta.1 * X.1 * su5CenterZeta.1ᵀ = _; rw [su5CenterZeta_val]; simp [smul_smul, sq],
    LinearMap.ext fun X => Subtype.ext <| by change su5CenterZeta.1 * X.1 * star su5CenterZeta.1 = _; rw [su5CenterZeta_val]; simp [smul_smul]; change (star su5Zeta * su5Zeta) • X.1 = X.1; rw [hzs, one_smul],
    fun h => su5Zeta_ne_one <| by have hv := congrFun (LinearMap.congr_fun h (Pi.single 0 (1 : ℂ))) 0; change (su5CenterZeta.1 *ᵥ Pi.single 0 (1 : ℂ)) 0 = 1 at hv; rw [su5CenterZeta_val, hmv] at hv; simpa using hv,
    fun h => hz2 <| by let A : Mat5 := Matrix.single 0 1 1 - Matrix.single 1 0 1; let E01 : skewMat 5 := ⟨A, by change Aᵀ + A = 0; ext i j; fin_cases i <;> fin_cases j <;> simp [A]⟩
                       have hv := congrFun (congrFun (congrArg Subtype.val (LinearMap.congr_fun h E01)) 0) 1; change (su5CenterZeta.1 * A * su5CenterZeta.1ᵀ) 0 1 = A 0 1 at hv; rw [su5CenterZeta_val] at hv; rw [sq]; simpa [A] using hv⟩

/-! ### 4. Exact 4D Weyl-Measure `intervalIntegral` Orthogonality on `T⁴ = [0, 2π]⁴` -/

private def su5ShiftVec (lam : Fin 4 → ℕ) : Fin 4 → ℤ := fun j => (su5ShiftedWeight lam ⟨j.1, by omega⟩ : ℤ)
private lemma su5ShiftVec_dom (lam : Fin 4 → ℕ) : (suNCompactWeylData 5 (by omega)).IsStrictDom (su5ShiftVec lam) :=
  suNCompactWeylData_isStrictDom (N := 5) (by omega) (fun i j hij => by fin_cases i <;> fin_cases j <;> (simp [su5ShiftedWeight] at hij ⊢; try omega)) rfl
private lemma su5ShiftVec_eq_iff {lam₁ lam₂ : Fin 4 → ℕ} : su5ShiftVec lam₁ = su5ShiftVec lam₂ ↔ lam₁ = lam₂ :=
  ⟨fun h => funext fun k => by have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3; simp [su5ShiftVec, su5ShiftedWeight] at h0 h1 h2 h3; fin_cases k <;> (dsimp; omega),
   fun h => by subst h; rfl⟩
private lemma su5WeylAlt_eq_weylAlt (lam : Fin 4 → ℕ) (θ : Fin 4 → ℝ) :
    su5WeylAlt lam θ = weylAlt (suNCompactWeylData 5 (by omega)) (su5ShiftVec lam) θ := by
  have hang : su5Angle θ = suNAngle 5 θ := funext fun i => by fin_cases i <;> simp [su5Angle, suNAngle, Fin.sum_univ_four, add_assoc]
  rw [show su5WeylAlt lam θ = suNWeylAlt 5 (su5ShiftedWeight lam) θ by
        unfold su5WeylAlt suNWeylAlt; rw [hang]; simp only [← Complex.exp_sum, ← Finset.sum_mul, Int.cast_natCast]]
  exact suNWeylAlt_eq_weylAlt (N := 5) (by omega) rfl θ
private lemma card_su5CompactWeylData : (Fintype.card (suNCompactWeylData 5 (by omega)).W : ℂ) = 120 := by
  change (Fintype.card (Equiv.Perm (Fin 5)) : ℂ) = 120; rw [card_weylA4]; norm_num

/-- **Exact 4D `SU(5)` Weyl-Alternating Orthogonality on `T⁴ = [0, 2π]⁴` for all `lam₁, lam₂ : Fin 4 → ℕ`.** -/
theorem su5_weylAlt_orthogonality (lam₁ lam₂ : Fin 4 → ℕ) :
    ((1 : ℂ) / (120 * (2 * Real.pi : ℂ) ^ 4)) * ∫ θ₀ in (0 : ℝ)..(2 * Real.pi), ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), ∫ θ₃ in (0 : ℝ)..(2 * Real.pi),
        su5WeylAlt lam₁ ![θ₀, θ₁, θ₂, θ₃] * star (su5WeylAlt lam₂ ![θ₀, θ₁, θ₂, θ₃]) = if lam₁ = lam₂ then 1 else 0 := by
  simp_rw [su5WeylAlt_eq_weylAlt]
  rw [← torusIntegral_four (fun θ => weylAlt (suNCompactWeylData 5 (by omega)) (su5ShiftVec lam₁) θ * star (weylAlt (suNCompactWeylData 5 (by omega)) (su5ShiftVec lam₂) θ)),
    ← card_su5CompactWeylData, compact_weylAlt_orthogonality (suNCompactWeylData 5 (by omega)) (su5ShiftVec_dom lam₁) (su5ShiftVec_dom lam₂)]
  simp [su5ShiftVec_eq_iff]

/-- 4D Weyl-measure multiplicity inner product `⟨f, χ_λ⟩_{SU(5)}` on `T⁴`, all-weight orthogonality, and 36-pair concrete orthonormality. -/
def su5WeylInner (f : (Fin 4 → ℝ) → ℂ) (lam : Fin 4 → ℕ) : ℂ :=
  ((1 : ℂ) / (120 * (2 * Real.pi : ℂ) ^ 4)) * ∫ θ₀ in (0 : ℝ)..(2 * Real.pi), ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), ∫ θ₃ in (0 : ℝ)..(2 * Real.pi),
    f ![θ₀, θ₁, θ₂, θ₃] * star (su5Char lam ![θ₀, θ₁, θ₂, θ₃]) * ((‖su5WeylDenom ![θ₀, θ₁, θ₂, θ₃]‖ ^ 2 : ℝ) : ℂ)
private lemma su5WeylInner_eq_weylAlt (f : (Fin 4 → ℝ) → ℂ) (lam : Fin 4 → ℕ) :
    su5WeylInner f lam = ((1 : ℂ) / (120 * (2 * Real.pi : ℂ) ^ 4)) * ∫ θ₀ in (0 : ℝ)..(2 * Real.pi), ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), ∫ θ₃ in (0 : ℝ)..(2 * Real.pi),
      (su5WeylDenom ![θ₀, θ₁, θ₂, θ₃] * f ![θ₀, θ₁, θ₂, θ₃]) * star (su5WeylAlt lam ![θ₀, θ₁, θ₂, θ₃]) := by
  unfold su5WeylInner; congr 1; apply intervalIntegral.integral_congr; intro θ₀ _; apply intervalIntegral.integral_congr; intro θ₁ _; apply intervalIntegral.integral_congr; intro θ₂ _; apply intervalIntegral.integral_congr; intro θ₃ _; dsimp only
  rw [show ((‖su5WeylDenom ![θ₀, θ₁, θ₂, θ₃]‖ ^ 2 : ℝ) : ℂ) = su5WeylDenom ![θ₀, θ₁, θ₂, θ₃] * star (su5WeylDenom ![θ₀, θ₁, θ₂, θ₃]) by rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow], ← su5_weyl_character_formula lam ![θ₀, θ₁, θ₂, θ₃], star_mul']; ring
theorem su5_weyl_character_orthogonality (lam₁ lam₂ : Fin 4 → ℕ) : su5WeylInner (su5Char lam₁) lam₂ = if lam₁ = lam₂ then 1 else 0 := by rw [su5WeylInner_eq_weylAlt]; simp_rw [su5_weyl_character_formula]; exact su5_weylAlt_orthogonality lam₁ lam₂
def su5ConcreteGroupChar : Fin 6 → CompactSU 5 → ℂ
  | ⟨0, _⟩ => groupChar su5TrivRep | ⟨1, _⟩ => groupChar (suFundGroupRep 5) | ⟨2, _⟩ => groupChar (suAntifundGroupRep 5) | ⟨3, _⟩ => groupChar (suAntisym2GroupRep 5) | ⟨4, _⟩ => groupChar (suSym2GroupRep 5) | ⟨5, _⟩ => groupChar (suAdjGroupRep 5)
private def su5ConcreteWeight : Fin 6 → Fin 4 → ℕ
  | ⟨0, _⟩ => ![0, 0, 0, 0] | ⟨1, _⟩ => ![1, 0, 0, 0] | ⟨2, _⟩ => ![0, 0, 0, 1] | ⟨3, _⟩ => ![0, 1, 0, 0] | ⟨4, _⟩ => ![2, 0, 0, 0] | ⟨5, _⟩ => ![1, 0, 0, 1]
theorem su5_concrete_groupChar_orthonormal (i j : Fin 6) :
    ((1 : ℂ) / (120 * (2 * Real.pi : ℂ) ^ 4)) * ∫ θ₀ in (0 : ℝ)..(2 * Real.pi), ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), ∫ θ₃ in (0 : ℝ)..(2 * Real.pi),
        su5ConcreteGroupChar i (su5Torus ![θ₀, θ₁, θ₂, θ₃]) * star (su5ConcreteGroupChar j (su5Torus ![θ₀, θ₁, θ₂, θ₃])) * ((‖su5WeylDenom ![θ₀, θ₁, θ₂, θ₃]‖ ^ 2 : ℝ) : ℂ) = if i = j then 1 else 0 := by
  have hchar (k : Fin 6) (θ : Fin 4 → ℝ) : su5ConcreteGroupChar k (su5Torus θ) = su5Char (su5ConcreteWeight k) θ := by
    have h := su5_concrete_groupChar_eq θ; fin_cases k <;> first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2.1 | exact h.2.2.2.2.1 | exact h.2.2.2.2.2
  have hinj_aux : ∀ a b : Fin 6, (∀ k : Fin 4, su5ConcreteWeight a k = su5ConcreteWeight b k) → a = b := by decide
  have hinj : Function.Injective su5ConcreteWeight := fun a b hab => hinj_aux a b (congrFun hab)
  simp_rw [hchar]; change su5WeylInner (su5Char (su5ConcreteWeight i)) (su5ConcreteWeight j) = _; simp [su5_weyl_character_orthogonality, hinj.eq_iff]

/-! ### 5. Georgi–Glashow `SU(5)` GUT Tensor Decompositions and Yukawa Singlet Selection Rules -/

/-- Exact Georgi–Glashow `SU(5)` GUT character decompositions on `T⁴`: `5⊗5 = 15⊕10`, `5⊗5̄ = 24⊕1`, `5̄⊗10 = 45⊕5`, `10⊗10 = 50⊕45̄⊕5̄`. -/
theorem su5_gut_tensor_char_decomps (θ : Fin 4 → ℝ) :
    (su5Char ![1, 0, 0, 0] θ * su5Char ![1, 0, 0, 0] θ = su5Char ![2, 0, 0, 0] θ + su5Char ![0, 1, 0, 0] θ) ∧ (su5Char ![1, 0, 0, 0] θ * su5Char ![0, 0, 0, 1] θ = su5Char ![1, 0, 0, 1] θ + su5Char ![0, 0, 0, 0] θ) ∧
    (su5Char ![0, 0, 0, 1] θ * su5Char ![0, 1, 0, 0] θ = su5Char ![0, 1, 0, 1] θ + su5Char ![1, 0, 0, 0] θ) ∧ (su5Char ![0, 1, 0, 0] θ * su5Char ![0, 1, 0, 0] θ = su5Char ![0, 2, 0, 0] θ + su5Char ![1, 0, 1, 0] θ + su5Char ![0, 0, 0, 1] θ) := by
  have he := su5Char_gut_elem θ
  exact ⟨by rw [he.2.1, he.2.2.2.2.2.1, he.2.2.2.1]; ring, by rw [he.2.1, he.2.2.1, he.2.2.2.2.2.2.1, he.1]; ring, by rw [he.2.2.1, he.2.2.2.1, he.2.2.2.2.2.2.2.1, he.2.1]; ring, by rw [he.2.2.2.1, he.2.2.2.2.2.2.2.2.2, he.2.2.2.2.2.2.2.2.1, he.2.2.1]; ring⟩
private lemma su5WeylInner_of_list (l : List (Fin 4 → ℕ)) {f : (Fin 4 → ℝ) → ℂ} (hf : ∀ θ : Fin 4 → ℝ, f θ = (l.map fun μ => su5Char μ θ).sum) (lam : Fin 4 → ℕ) :
    su5WeylInner f lam = (l.map fun μ => if μ = lam then (1 : ℂ) else 0).sum := by
  have hmul (m : List (Fin 4 → ℕ)) (θ : Fin 4 → ℝ) : su5WeylDenom θ * (m.map fun μ => su5Char μ θ).sum =
      ((m.map su5ShiftVec).map fun s => weylAlt (suNCompactWeylData 5 (by omega)) s θ).sum := by
    induction m with | nil => simp | cons p t ih => simp [mul_add, su5_weyl_character_formula, su5WeylAlt_eq_weylAlt, ih]
  rw [su5WeylInner_eq_weylAlt]; simp_rw [hf, hmul, su5WeylAlt_eq_weylAlt]
  rw [← torusIntegral_four (fun θ => ((l.map su5ShiftVec).map fun s => weylAlt (suNCompactWeylData 5 (by omega)) s θ).sum * star (weylAlt (suNCompactWeylData 5 (by omega)) (su5ShiftVec lam) θ)),
    ← card_su5CompactWeylData, compact_weylAlt_listSum_orthogonality (suNCompactWeylData 5 (by omega)) (l.map su5ShiftVec)
    (fun s hs => by obtain ⟨p, _, rfl⟩ := List.mem_map.mp hs; exact su5ShiftVec_dom p) (su5ShiftVec_dom lam), List.map_map]
  congr 1; exact List.map_congr_left fun p _ => by simp [su5ShiftVec_eq_iff]

/-- **4D Weyl-Integral Multiplicity Extraction** for `5⊗5 = 15⊕10`, `5⊗5̄ = 24⊕1`, `5̄⊗10 = 45⊕5`, `10⊗10 = 50⊕45̄⊕5̄`. -/
theorem su5_gut_tensor_weyl_multiplicities (lam : Fin 4 → ℕ) :
    su5WeylInner (fun θ => groupChar (suFundGroupRep 5) (su5Torus θ) * groupChar (suFundGroupRep 5) (su5Torus θ)) lam = (if ![2, 0, 0, 0] = lam then 1 else 0) + (if ![0, 1, 0, 0] = lam then 1 else 0) ∧
    su5WeylInner (fun θ => groupChar (suFundGroupRep 5) (su5Torus θ) * groupChar (suAntifundGroupRep 5) (su5Torus θ)) lam = (if ![1, 0, 0, 1] = lam then 1 else 0) + (if ![0, 0, 0, 0] = lam then 1 else 0) ∧
    su5WeylInner (fun θ => groupChar (suAntifundGroupRep 5) (su5Torus θ) * groupChar (suAntisym2GroupRep 5) (su5Torus θ)) lam = (if ![0, 1, 0, 1] = lam then 1 else 0) + (if ![1, 0, 0, 0] = lam then 1 else 0) ∧
    su5WeylInner (fun θ => groupChar (suAntisym2GroupRep 5) (su5Torus θ) * groupChar (suAntisym2GroupRep 5) (su5Torus θ)) lam = (if ![0, 2, 0, 0] = lam then 1 else 0) + (if ![1, 0, 1, 0] = lam then 1 else 0) + (if ![0, 0, 0, 1] = lam then 1 else 0) :=
  ⟨by simpa using su5WeylInner_of_list [![2, 0, 0, 0], ![0, 1, 0, 0]] (fun θ => by simp [(su5_concrete_groupChar_eq θ).2.1, (su5_gut_tensor_char_decomps θ).1]) lam,
   by simpa using su5WeylInner_of_list [![1, 0, 0, 1], ![0, 0, 0, 0]] (fun θ => by simp [(su5_concrete_groupChar_eq θ).2.1, (su5_concrete_groupChar_eq θ).2.2.1, (su5_gut_tensor_char_decomps θ).2.1]) lam,
   by simpa using su5WeylInner_of_list [![0, 1, 0, 1], ![1, 0, 0, 0]] (fun θ => by simp [(su5_concrete_groupChar_eq θ).2.2.1, (su5_concrete_groupChar_eq θ).2.2.2.1, (su5_gut_tensor_char_decomps θ).2.2.1]) lam,
   by simpa [add_assoc] using su5WeylInner_of_list [![0, 2, 0, 0], ![1, 0, 1, 0], ![0, 0, 0, 1]] (fun θ => by simp [(su5_concrete_groupChar_eq θ).2.2.2.1, (su5_gut_tensor_char_decomps θ).2.2.2, add_assoc]) lam⟩
private lemma su5Char_star_dual (θ : Fin 4 → ℝ) :
    star (su5Char ![1, 0, 0, 0] θ) = su5Char ![0, 0, 0, 1] θ ∧ star (su5Char ![0, 0, 0, 1] θ) = su5Char ![1, 0, 0, 0] θ ∧ star (su5Char ![0, 1, 0, 1] θ) = su5Char ![1, 0, 1, 0] θ := by
  have he := su5Char_gut_elem θ; have ht := su5Torus_traces_and_stars θ
  have hs1 : star (su5Char ![1, 0, 0, 0] θ) = su5Char ![0, 0, 0, 1] θ := by rw [he.2.1, he.2.2.1, ← ht.1, ht.2.1]
  have hs4 : star (su5Char ![0, 0, 0, 1] θ) = su5Char ![1, 0, 0, 0] θ := by rw [← hs1, star_star]
  exact ⟨hs1, hs4, by rw [he.2.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.2.1, star_sub, star_mul', ht.2.2.2, ← he.2.2.1, ← he.2.1, hs4, hs1, mul_comm]⟩

/-- **Exact Georgi–Glashow `SU(5)` GUT Yukawa Singlet Selection Rules (via 4D Weyl Integration):**
`⟨5̄ · 10 · 5̄, 1⟩ = 1` (down/lepton), `⟨5̄ · 10 · 45̄, 1⟩ = 1` (Georgi–Jarlskog `45_H`),
`⟨10 · 10 · 5, 1⟩ = 1` (up-quark), and `⟨5̄ · 5̄ · 5, 1⟩ = 0` (forbidden by `ℤ₅` quintality). -/
theorem su5_gut_yukawa_singlets :
    su5WeylInner (fun θ => groupChar (suAntifundGroupRep 5) (su5Torus θ) * groupChar (suAntisym2GroupRep 5) (su5Torus θ) * groupChar (suAntifundGroupRep 5) (su5Torus θ)) 0 = 1 ∧
    su5WeylInner (fun θ => groupChar (suAntifundGroupRep 5) (su5Torus θ) * groupChar (suAntisym2GroupRep 5) (su5Torus θ) * su5Char ![1, 0, 1, 0] θ) 0 = 1 ∧
    su5WeylInner (fun θ => groupChar (suAntisym2GroupRep 5) (su5Torus θ) * groupChar (suAntisym2GroupRep 5) (su5Torus θ) * groupChar (suFundGroupRep 5) (su5Torus θ)) 0 = 1 ∧
    su5WeylInner (fun θ => groupChar (suAntifundGroupRep 5) (su5Torus θ) * groupChar (suAntifundGroupRep 5) (su5Torus θ) * groupChar (suFundGroupRep 5) (su5Torus θ)) 0 = 0 := by
  have htriv (θ : Fin 4 → ℝ) : su5Char 0 θ = 1 := by rw [show (0 : Fin 4 → ℕ) = ![0, 0, 0, 0] from funext fun i => by fin_cases i <;> rfl]; exact (su5Char_gut_elem θ).1
  have hadj (f g : (Fin 4 → ℝ) → ℂ) (μ : Fin 4 → ℕ) (hdual : ∀ θ, g θ = star (su5Char μ θ)) : su5WeylInner (fun θ => f θ * g θ) 0 = su5WeylInner f μ := by
    unfold su5WeylInner; congr 1; apply intervalIntegral.integral_congr; intro θ₀ _; apply intervalIntegral.integral_congr; intro θ₁ _; apply intervalIntegral.integral_congr; intro θ₂ _; apply intervalIntegral.integral_congr; intro θ₃ _; simp only [htriv, star_one, mul_one, hdual]
  have hneq {u v : Fin 4 → ℕ} (k : Fin 4) (h : u k ≠ v k) : u ≠ v := fun heq => h (congrFun heq k)
  refine ⟨by rw [hadj _ _ ![1, 0, 0, 0] fun θ => by rw [(su5_concrete_groupChar_eq θ).2.2.1, (su5Char_star_dual θ).1], (su5_gut_tensor_weyl_multiplicities ![1, 0, 0, 0]).2.2.1, if_neg (hneq 0 (by decide)), if_pos rfl, zero_add],
    by rw [hadj _ _ ![0, 1, 0, 1] fun θ => (su5Char_star_dual θ).2.2.symm, (su5_gut_tensor_weyl_multiplicities ![0, 1, 0, 1]).2.2.1, if_pos rfl, if_neg (hneq 0 (by decide)), add_zero],
    by rw [hadj _ _ ![0, 0, 0, 1] fun θ => by rw [(su5_concrete_groupChar_eq θ).2.1, (su5Char_star_dual θ).2.1], (su5_gut_tensor_weyl_multiplicities ![0, 0, 0, 1]).2.2.2, if_neg (hneq 1 (by decide)), if_neg (hneq 0 (by decide)), if_pos rfl]; norm_num, ?_⟩
  have hcomm : (fun θ => groupChar (suAntifundGroupRep 5) (su5Torus θ) * groupChar (suAntifundGroupRep 5) (su5Torus θ) * groupChar (suFundGroupRep 5) (su5Torus θ)) = (fun θ => (groupChar (suFundGroupRep 5) (su5Torus θ) * groupChar (suAntifundGroupRep 5) (su5Torus θ)) * groupChar (suAntifundGroupRep 5) (su5Torus θ)) := funext fun θ => by ring
  rw [hcomm, hadj _ _ ![1, 0, 0, 0] fun θ => by rw [(su5_concrete_groupChar_eq θ).2.2.1, (su5Char_star_dual θ).1], (su5_gut_tensor_weyl_multiplicities ![1, 0, 0, 0]).2.1, if_neg (hneq 3 (by decide)), if_neg (hneq 0 (by decide)), add_zero]

/-! ### 6. Master Summary Theorem -/

/-- Master summary of compact `SU(5)` (Georgi–Glashow GUT) characters on `T⁴`, Vandermonde Weyl
denominator, all-weight Weyl character and dimension formulas, `ℤ₅` center quintality and `PSU(5)`
descent, concrete representation bridges, 4D Weyl-measure orthogonality, and GUT tensor
decompositions and Yukawa singlet selection rules. -/
theorem compact_su5_characters_master :
    (∀ θ φ : Fin 4 → ℝ, su5Torus (θ + φ) = su5Torus θ * su5Torus φ) ∧ (su5CenterZeta ^ 5 = 1 ∧ su5CenterZeta ≠ 1 ∧ ∀ U : CompactSU 5, su5CenterZeta * U = U * su5CenterZeta) ∧
    (Fintype.card (Equiv.Perm (Fin 5)) = 120) ∧ (∀ (lam : Fin 4 → ℕ) (θ : Fin 4 → ℝ), su5WeylDenom θ * su5Char lam θ = su5WeylAlt lam θ) ∧
    (∀ lam : Fin 4 → ℕ, su5Char lam 0 = (su5WeylDim lam : ℂ) ∧ (su5Char lam (fun _ => 2 * Real.pi / 5) = (su5WeylDim lam : ℂ) ↔ 5 ∣ (lam 0 + 2 * lam 1 + 3 * lam 2 + 4 * lam 3))) ∧
    (∀ lam₁ lam₂ : Fin 4 → ℕ, su5WeylInner (su5Char lam₁) lam₂ = if lam₁ = lam₂ then 1 else 0) ∧
    (∀ i j : Fin 6, ((1 : ℂ) / (120 * (2 * Real.pi : ℂ) ^ 4)) * ∫ θ₀ in (0 : ℝ)..(2 * Real.pi), ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), ∫ θ₃ in (0 : ℝ)..(2 * Real.pi),
        su5ConcreteGroupChar i (su5Torus ![θ₀, θ₁, θ₂, θ₃]) * star (su5ConcreteGroupChar j (su5Torus ![θ₀, θ₁, θ₂, θ₃])) * ((‖su5WeylDenom ![θ₀, θ₁, θ₂, θ₃]‖ ^ 2 : ℝ) : ℂ) = if i = j then 1 else 0) ∧
    (∀ lam : Fin 4 → ℕ,
      su5WeylInner (fun θ => groupChar (suFundGroupRep 5) (su5Torus θ) * groupChar (suFundGroupRep 5) (su5Torus θ)) lam = (if ![2, 0, 0, 0] = lam then 1 else 0) + (if ![0, 1, 0, 0] = lam then 1 else 0) ∧
      su5WeylInner (fun θ => groupChar (suFundGroupRep 5) (su5Torus θ) * groupChar (suAntifundGroupRep 5) (su5Torus θ)) lam = (if ![1, 0, 0, 1] = lam then 1 else 0) + (if ![0, 0, 0, 0] = lam then 1 else 0) ∧
      su5WeylInner (fun θ => groupChar (suAntifundGroupRep 5) (su5Torus θ) * groupChar (suAntisym2GroupRep 5) (su5Torus θ)) lam = (if ![0, 1, 0, 1] = lam then 1 else 0) + (if ![1, 0, 0, 0] = lam then 1 else 0) ∧
      su5WeylInner (fun θ => groupChar (suAntisym2GroupRep 5) (su5Torus θ) * groupChar (suAntisym2GroupRep 5) (su5Torus θ)) lam = (if ![0, 2, 0, 0] = lam then 1 else 0) + (if ![1, 0, 1, 0] = lam then 1 else 0) + (if ![0, 0, 0, 1] = lam then 1 else 0)) ∧
    (su5WeylInner (fun θ => groupChar (suAntifundGroupRep 5) (su5Torus θ) * groupChar (suAntisym2GroupRep 5) (su5Torus θ) * groupChar (suAntifundGroupRep 5) (su5Torus θ)) 0 = 1 ∧
     su5WeylInner (fun θ => groupChar (suAntifundGroupRep 5) (su5Torus θ) * groupChar (suAntisym2GroupRep 5) (su5Torus θ) * su5Char ![1, 0, 1, 0] θ) 0 = 1 ∧
     su5WeylInner (fun θ => groupChar (suAntisym2GroupRep 5) (su5Torus θ) * groupChar (suAntisym2GroupRep 5) (su5Torus θ) * groupChar (suFundGroupRep 5) (su5Torus θ)) 0 = 1 ∧
     su5WeylInner (fun θ => groupChar (suAntifundGroupRep 5) (su5Torus θ) * groupChar (suAntifundGroupRep 5) (su5Torus θ) * groupChar (suFundGroupRep 5) (su5Torus θ)) 0 = 0) :=
  ⟨su5Torus_add, ⟨su5CenterZeta_pow_five, su5CenterZeta_ne_one, su5CenterZeta_central⟩, card_weylA4, su5_weyl_character_formula, fun lam => ⟨su5Char_zero lam, su5_psu5_descent_criterion lam⟩,
   su5_weyl_character_orthogonality, su5_concrete_groupChar_orthonormal, su5_gut_tensor_weyl_multiplicities, su5_gut_yukawa_singlets⟩

end
end EverythingIsALie.CompactLie