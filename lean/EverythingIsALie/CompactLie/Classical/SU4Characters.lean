/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.CompactLie.Classical.Spin6SU4
import EverythingIsALie.CompactLie.Classical.SpAndSOCharacters
import EverythingIsALie.CompactLie.Classical.SUNGeneralWeyl

/-!
# Compact `SU(4) ≅ Spin(6)` Characters, `ℤ₄` Center Descent, 3D Weyl Orthogonality, and Pati–Salam Clebsch–Gordan

Maximal torus `T³ ⊂ SU(4)` and center `Z(SU(4)) ≅ ℤ₄`, Weyl group `W(A₃) = S₄` of order `24`,
exact 6-positive-root Vandermonde factorization of the `SU(4)` Weyl denominator, all-weight
Jacobi–Trudi characters `su4Char a b c` with exact Weyl character and dimension formulas,
bridges to concrete compact `SU(4)` and `SO(6)` representations (`1, 4, 4̄, 6, 10, 15, 20'`) with
exact `ℤ₄` center quadrality and `SO(6)` / `PSU(4)` descent, exact 3D Weyl-measure
`intervalIntegral` orthogonality on `T³ = [0, 2π]³`, general all-`(a, b, c)` `4`-Pieri rule, and
Pati–Salam / `SO(6)` tensor decompositions `4 ⊗ 4 = 10 ⊕ 6`, `4 ⊗ 4̄ = 15 ⊕ 1`,
`6 ⊗ 6 = 20' ⊕ 15 ⊕ 1`, and `4 ⊗ 6 = 20 ⊕ 4̄` with 3D Weyl-integral multiplicity extraction.
-/

namespace EverythingIsALie.CompactLie
open scoped Matrix BigOperators
noncomputable section

private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℂ
private abbrev S4 := Equiv.Perm (Fin 4)
private abbrev eI (k : ℤ) (θ : ℝ) : ℂ := Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)

private lemma star_eI (k : ℤ) (t : ℝ) : star (eI k t) = eI (-k) t := by unfold eI; rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
private lemma eI_mul (a b : ℤ) (t : ℝ) : eI a t * eI b t = eI (a + b) t := by unfold eI; rw [← Complex.exp_add]; congr 1; push_cast; ring
private lemma eI_add (k : ℤ) (s t : ℝ) : eI k (s + t) = eI k s * eI k t := by unfold eI; rw [← Complex.exp_add]; congr 1; push_cast; ring
private lemma eI_zero (k : ℤ) : eI k 0 = 1 := by simp [eI]
private lemma eI_zero_left (θ : ℝ) : eI 0 θ = 1 := by simp [eI]
private lemma eI_one_pi_div_two : eI 1 (Real.pi / 2) = Complex.I := by
  unfold eI; rw [Int.cast_one, one_mul, Complex.ofReal_div, Complex.ofReal_ofNat]; exact Complex.exp_pi_div_two_mul_I
private lemma eI_one_pi : eI 1 Real.pi = -1 := by unfold eI; rw [Int.cast_one, one_mul]; exact Complex.exp_pi_mul_I
private lemma eI_one_int_two_pi (m : ℤ) : eI 1 ((m : ℝ) * (2 * Real.pi)) = 1 := by
  unfold eI; rw [Int.cast_one, one_mul, show (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I = (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

/-! ### 1. Maximal Torus `T³ ⊂ SU(4)` and Center `Z(SU(4)) ≅ ℤ₄` -/

/-- Torus angles `(θ₁, θ₂, θ₃, -(θ₁ + θ₂ + θ₃))`, diagonal eigenvalues, and embedding `T³ ⊂ SU(4)`. -/
def su4Angle (θ₁ θ₂ θ₃ : ℝ) : Fin 4 → ℝ := ![θ₁, θ₂, θ₃, -(θ₁ + θ₂ + θ₃)]
def su4TorusDiag (θ₁ θ₂ θ₃ : ℝ) (i : Fin 4) : ℂ := eI 1 (su4Angle θ₁ θ₂ θ₃ i)
theorem su4TorusDiag_prod (θ₁ θ₂ θ₃ : ℝ) :
    su4TorusDiag θ₁ θ₂ θ₃ 0 * su4TorusDiag θ₁ θ₂ θ₃ 1 * su4TorusDiag θ₁ θ₂ θ₃ 2 * su4TorusDiag θ₁ θ₂ θ₃ 3 = 1 := by
  simp only [su4TorusDiag, su4Angle, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← eI_add]
  rw [show θ₁ + θ₂ + θ₃ + -(θ₁ + θ₂ + θ₃) = 0 by ring, eI_zero]
private lemma su4TorusDiag_mul_star (θ₁ θ₂ θ₃ : ℝ) (i : Fin 4) : su4TorusDiag θ₁ θ₂ θ₃ i * star (su4TorusDiag θ₁ θ₂ θ₃ i) = 1 := by
  simp only [su4TorusDiag, star_eI, eI_mul, add_neg_cancel, eI_zero_left]
def su4Torus (θ₁ θ₂ θ₃ : ℝ) : CompactSU 4 :=
  ⟨Matrix.diagonal (su4TorusDiag θ₁ θ₂ θ₃), by
    rw [Matrix.mem_specialUnitaryGroup_iff]; refine ⟨?_, by rw [Matrix.det_diagonal, Fin.prod_univ_four]; exact su4TorusDiag_prod θ₁ θ₂ θ₃⟩
    rw [Matrix.mem_unitaryGroup_iff]
    have hst : star (Matrix.diagonal (su4TorusDiag θ₁ θ₂ θ₃)) = Matrix.diagonal fun i => star (su4TorusDiag θ₁ θ₂ θ₃ i) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
    rw [hst, Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; simpa [Matrix.diagonal] using su4TorusDiag_mul_star θ₁ θ₂ θ₃ i
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]⟩
theorem su4Torus_zero : su4Torus 0 0 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [su4Torus, su4TorusDiag, su4Angle, eI_zero]
theorem su4Torus_add (θ₁ θ₂ θ₃ φ₁ φ₂ φ₃ : ℝ) : su4Torus (θ₁ + φ₁) (θ₂ + φ₂) (θ₃ + φ₃) = su4Torus θ₁ θ₂ θ₃ * su4Torus φ₁ φ₂ φ₃ :=
  Subtype.ext <| by
    change Matrix.diagonal (su4TorusDiag (θ₁ + φ₁) (θ₂ + φ₂) (θ₃ + φ₃)) = Matrix.diagonal (su4TorusDiag θ₁ θ₂ θ₃) * Matrix.diagonal (su4TorusDiag φ₁ φ₂ φ₃)
    rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, su4TorusDiag, ← eI_add]; fin_cases i; all_goals (simp [su4Angle]; try (congr 1; ring))
    · simp [Matrix.diagonal_apply_ne _ hij]
theorem su4Torus_pi_div_two : su4Torus (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) = su4CenterI := by
  have h3 : su4TorusDiag (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) 3 = Complex.I := by
    change eI 1 (-(Real.pi / 2 + Real.pi / 2 + Real.pi / 2)) = Complex.I
    rw [show -(Real.pi / 2 + Real.pi / 2 + Real.pi / 2) = Real.pi / 2 + ((-1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, eI_add, eI_one_pi_div_two, eI_one_int_two_pi, mul_one]
  have hd (i : Fin 4) : su4TorusDiag (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) i = Complex.I := by fin_cases i <;> first | exact eI_one_pi_div_two | exact h3
  ext i j; fin_cases i <;> fin_cases j <;> simp [su4Torus, su4CenterI, hd]
theorem su4Torus_pi : su4Torus Real.pi Real.pi Real.pi = su4NegOne := by
  have h3 : su4TorusDiag Real.pi Real.pi Real.pi 3 = -1 := by
    change eI 1 (-(Real.pi + Real.pi + Real.pi)) = -1
    rw [show -(Real.pi + Real.pi + Real.pi) = Real.pi + ((-2 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, eI_add, eI_one_pi, eI_one_int_two_pi, mul_one]
  have hd (i : Fin 4) : su4TorusDiag Real.pi Real.pi Real.pi i = -1 := by fin_cases i <;> first | exact eI_one_pi | exact h3
  ext i j; fin_cases i <;> fin_cases j <;> simp [su4Torus, su4NegOne, hd]
theorem su4CenterI_ne_one : su4CenterI ≠ 1 := fun h => su4NegOne_ne_one (by rw [← su4CenterI_sq, h, one_pow])

/-! ### 2. Weyl Group `W(A₃) = S₄`, Vandermonde Denominator, Jacobi–Trudi Character, and Weyl Dimension -/

theorem card_weylA3 : Fintype.card S4 = 24 := by rw [Fintype.card_perm, Fintype.card_fin]; decide
/-- Shifted weight `λ + ρ = (a + b + c + 3, b + c + 2, c + 1, 0)`, alternant matrix, `A_{a,b,c}`, and `Δ = A_{0,0,0}`. -/
def su4ShiftedWeight (a b c : ℕ) : Fin 4 → ℕ := ![a + b + c + 3, b + c + 2, c + 1, 0]
def su4AltMat (m : Fin 4 → ℕ) (x : Fin 4 → ℂ) : Mat4 := Matrix.of fun i j => x i ^ m j
def su4WeylAlt (a b c : ℕ) (θ₁ θ₂ θ₃ : ℝ) : ℂ :=
  ∑ σ : S4, ((Equiv.Perm.sign σ : ℤ) : ℂ) * Complex.exp ((∑ i : Fin 4, (su4ShiftedWeight a b c (σ i) : ℂ) * (su4Angle θ₁ θ₂ θ₃ i : ℂ)) * Complex.I)
def su4WeylDenom (θ₁ θ₂ θ₃ : ℝ) : ℂ := su4WeylAlt 0 0 0 θ₁ θ₂ θ₃
private lemma su4AltMat_det (m : Fin 4 → ℕ) (x : Fin 4 → ℂ) :
    (su4AltMat m x).det = ∑ σ : S4, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin 4, x i ^ m (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]; exact Finset.sum_congr rfl fun σ _ => by simp [su4AltMat, Units.smul_def, zsmul_eq_mul]
private lemma su4WeylAlt_eq_det (a b c : ℕ) (θ₁ θ₂ θ₃ : ℝ) : su4WeylAlt a b c θ₁ θ₂ θ₃ = (su4AltMat (su4ShiftedWeight a b c) (su4TorusDiag θ₁ θ₂ θ₃)).det := by
  rw [su4AltMat_det]; unfold su4WeylAlt; refine Finset.sum_congr rfl fun σ _ => congrArg _ ?_
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, su4TorusDiag, eI, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; ring

/-- **Exact 6-Positive-Root Vandermonde Factorization** of the `SU(4)` Weyl denominator on `T³`. -/
theorem su4WeylDenom_eq_vandermonde (θ₁ θ₂ θ₃ : ℝ) :
    su4WeylDenom θ₁ θ₂ θ₃ = (su4TorusDiag θ₁ θ₂ θ₃ 0 - su4TorusDiag θ₁ θ₂ θ₃ 1) * (su4TorusDiag θ₁ θ₂ θ₃ 0 - su4TorusDiag θ₁ θ₂ θ₃ 2) *
      (su4TorusDiag θ₁ θ₂ θ₃ 0 - su4TorusDiag θ₁ θ₂ θ₃ 3) * (su4TorusDiag θ₁ θ₂ θ₃ 1 - su4TorusDiag θ₁ θ₂ θ₃ 2) *
      (su4TorusDiag θ₁ θ₂ θ₃ 1 - su4TorusDiag θ₁ θ₂ θ₃ 3) * (su4TorusDiag θ₁ θ₂ θ₃ 2 - su4TorusDiag θ₁ θ₂ θ₃ 3) := by
  rw [su4WeylDenom, su4WeylAlt_eq_det, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove, su4AltMat, su4ShiftedWeight]; ring

private def stepL (c : ℂ) (f : ℤ → ℂ) (n : ℤ) : ℂ := f n - c * f (n - 1)
private def convH (f : ℤ → ℂ) (c : ℂ) (n : ℤ) : ℂ := if 0 ≤ n then ∑ k ∈ Finset.range (n.toNat + 1), f (n - (k : ℤ)) * c ^ k else 0
private def delta0 (n : ℤ) : ℂ := if n = 0 then 1 else 0
private lemma convH_neg (f : ℤ → ℂ) (c : ℂ) {n : ℤ} (hn : n < 0) : convH f c n = 0 := if_neg (not_le.mpr hn)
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

/-- Complete homogeneous symmetric polynomial `h_n(x₀, x₁, x₂, x₃)` (zero for `n < 0`). -/
def su4HomogH (x : Fin 4 → ℂ) (n : ℤ) : ℂ := convH (convH (convH (convH delta0 (x 0)) (x 1)) (x 2)) (x 3) n
private lemma convH_delta0 (a : ℂ) (n : ℤ) : convH delta0 a n = if 0 ≤ n then a ^ n.toNat else 0 := by
  unfold convH delta0; split_ifs with hn
  · rw [Finset.sum_eq_single n.toNat (fun k _ hne => by rw [if_neg (by omega), zero_mul]) (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h), if_pos (by omega), one_mul]
  · rfl
private lemma su4HomogH_neg (x : Fin 4 → ℂ) {n : ℤ} (hn : n < 0) : su4HomogH x n = 0 := convH_neg _ _ hn
private lemma su4HomogH_scale (x : Fin 4 → ℂ) (s : ℂ) (n : ℤ) : su4HomogH (fun i => s * x i) n = s ^ n.toNat * su4HomogH x n := by
  have hst (f : ℤ → ℂ) (c : ℂ) : convH (fun k => s ^ k.toNat * f k) (s * c) = fun k => s ^ k.toNat * convH f c k := funext (convH_scale f c s)
  have hd : delta0 = fun k => s ^ k.toNat * delta0 k := funext fun k => by unfold delta0; split_ifs with hk <;> simp [hk]
  unfold su4HomogH; dsimp only; conv_lhs => rw [hd]; rw [hst, hst, hst, convH_scale]
private def su4ElimRow (x : Fin 4 → ℂ) : Fin 4 → Fin 4 → ℂ
  | ⟨0, _⟩ => ![1, -(x 1 + x 2 + x 3), x 1 * x 2 + x 1 * x 3 + x 2 * x 3, -(x 1 * x 2 * x 3)]
  | ⟨1, _⟩ => ![1, -(x 0 + x 2 + x 3), x 0 * x 2 + x 0 * x 3 + x 2 * x 3, -(x 0 * x 2 * x 3)]
  | ⟨2, _⟩ => ![1, -(x 0 + x 1 + x 3), x 0 * x 1 + x 0 * x 3 + x 1 * x 3, -(x 0 * x 1 * x 3)]
  | ⟨3, _⟩ => ![1, -(x 0 + x 1 + x 2), x 0 * x 1 + x 0 * x 2 + x 1 * x 2, -(x 0 * x 1 * x 2)]
private lemma su4HomogH_elim (x : Fin 4 → ℂ) (i : Fin 4) (n : ℤ) : ∑ r : Fin 4, su4ElimRow x i r * su4HomogH x (n - (r : ℤ)) = if 0 ≤ n then x i ^ n.toNat else 0 := by
  have hd : ∀ k < 0, delta0 k = 0 := fun _ hk => if_neg (ne_of_lt hk)
  have hL {f : ℤ → ℂ} (hf : ∀ k < 0, f k = 0) (c : ℂ) : stepL c (convH f c) = f := funext (stepL_convH_self hf c)
  have hc {f : ℤ → ℂ} (hf : ∀ k < 0, f k = 0) (a b : ℂ) : stepL a (convH f b) = convH (stepL a f) b := funext (stepL_convH_comm hf a b)
  have hfin (a b c d : ℂ) (heq : stepL a (stepL b (stepL c (su4HomogH x))) n = convH delta0 d n) :
      su4HomogH x n + -(a + b + c) * su4HomogH x (n - 1) + (a * b + a * c + b * c) * su4HomogH x (n - 2) + -(a * b * c) * su4HomogH x (n - 3) = if 0 ≤ n then d ^ n.toNat else 0 := by
    rw [← convH_delta0, ← heq]; simp only [stepL, show n - 1 - 1 = n - 2 by ring, show n - 2 - 1 = n - 3 by ring]; ring
  fin_cases i <;> simp only [Fin.sum_univ_four, su4ElimRow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 by rfl, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero, one_mul]
  · exact hfin (x 1) (x 2) (x 3) (x 0) (by unfold su4HomogH; rw [hL (fun _ => convH_neg _ _), hL (fun _ => convH_neg _ _), hL (fun _ => convH_neg _ _)])
  · exact hfin (x 0) (x 2) (x 3) (x 1) (by unfold su4HomogH; rw [hL (fun _ => convH_neg _ _), hL (fun _ => convH_neg _ _), hc (fun _ => convH_neg _ _), hL hd])
  · exact hfin (x 0) (x 1) (x 3) (x 2) (by unfold su4HomogH; rw [hL (fun _ => convH_neg _ _), hc (fun _ => convH_neg _ _), hL (fun _ => convH_neg _ _), hc (fun _ => convH_neg _ _), hL hd])
  · exact hfin (x 0) (x 1) (x 2) (x 3) (by unfold su4HomogH; rw [hc (fun _ => convH_neg _ _), hL (fun _ => convH_neg _ _), hc (fun _ => convH_neg _ _), hL (fun _ => convH_neg _ _), hc (fun _ => convH_neg _ _), hL hd])
private lemma su4HomogH_newton (x : Fin 4 → ℂ) (n : ℤ) :
    su4HomogH x n - (x 0 + x 1 + x 2 + x 3) * su4HomogH x (n - 1) + (x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3) * su4HomogH x (n - 2) -
      (x 0 * x 1 * x 2 + x 0 * x 1 * x 3 + x 0 * x 2 * x 3 + x 1 * x 2 * x 3) * su4HomogH x (n - 3) + (x 0 * x 1 * x 2 * x 3) * su4HomogH x (n - 4) = delta0 n := by
  have h1 := su4HomogH_elim x 0 n; have h2 := su4HomogH_elim x 0 (n - 1)
  have hL : (if 0 ≤ n then x 0 ^ n.toNat else 0) - x 0 * (if 0 ≤ n - 1 then x 0 ^ (n - 1).toNat else 0) = delta0 n := by
    rw [← convH_delta0, ← convH_delta0]; exact stepL_convH_self (fun _ hk => if_neg (ne_of_lt hk)) (x 0) n
  simp only [Fin.sum_univ_four, su4ElimRow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 by rfl, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero, one_mul,
    show n - 1 - 1 = n - 2 by ring, show n - 1 - 2 = n - 3 by ring, show n - 1 - 3 = n - 4 by ring] at h1 h2
  linear_combination h1 - x 0 * h2 + hL

/-- Jacobi–Trudi `4 × 4` matrix, all-weight character `su4Char a b c`, and Weyl dimension `su4WeylDim a b c`. -/
def su4JTMat (a b c : ℕ) (x : Fin 4 → ℂ) : Mat4 := Matrix.of fun r j => su4HomogH x ((su4ShiftedWeight a b c j : ℤ) - (r : ℤ))
def su4Char (a b c : ℕ) (θ₁ θ₂ θ₃ : ℝ) : ℂ := (su4JTMat a b c (su4TorusDiag θ₁ θ₂ θ₃)).det
def su4WeylDim (a b c : ℕ) : ℕ := (a + 1) * (b + 1) * (c + 1) * (a + b + 2) * (b + c + 2) * (a + b + c + 3) / 12
theorem su4WeylDim_dvd (a b c : ℕ) : 12 ∣ (a + 1) * (b + 1) * (c + 1) * (a + b + 2) * (b + c + 2) * (a + b + c + 3) := by
  have h3 : ∀ x y z : Fin 3, ((x.1 + 1) * (y.1 + 1) * (z.1 + 1) * (x.1 + y.1 + 2) * (y.1 + z.1 + 2) * (x.1 + y.1 + z.1 + 3)) % 3 = 0 := by decide
  have h4 : ∀ x y z : Fin 4, ((x.1 + 1) * (y.1 + 1) * (z.1 + 1) * (x.1 + y.1 + 2) * (y.1 + z.1 + 2) * (x.1 + y.1 + z.1 + 3)) % 4 = 0 := by decide
  exact (by decide : Nat.Coprime 3 4).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mod_eq_zero <| by simpa only [Nat.mul_mod, Nat.add_mod, Nat.mod_mod] using h3 ⟨a % 3, Nat.mod_lt a (by norm_num)⟩ ⟨b % 3, Nat.mod_lt b (by norm_num)⟩ ⟨c % 3, Nat.mod_lt c (by norm_num)⟩)
    (Nat.dvd_of_mod_eq_zero <| by simpa only [Nat.mul_mod, Nat.add_mod, Nat.mod_mod] using h4 ⟨a % 4, Nat.mod_lt a (by norm_num)⟩ ⟨b % 4, Nat.mod_lt b (by norm_num)⟩ ⟨c % 4, Nat.mod_lt c (by norm_num)⟩)
theorem su4WeylDim_low : su4WeylDim 0 0 0 = 1 ∧ su4WeylDim 1 0 0 = 4 ∧ su4WeylDim 0 0 1 = 4 ∧ su4WeylDim 0 1 0 = 6 ∧
    su4WeylDim 2 0 0 = 10 ∧ su4WeylDim 1 0 1 = 15 ∧ su4WeylDim 0 2 0 = 20 ∧ su4WeylDim 1 1 0 = 20 := by decide
private lemma su4JTMat_det_eq_det3 (a b c : ℕ) (x : Fin 4 → ℂ) :
    (su4JTMat a b c x).det = -((su4HomogH x ((a : ℤ) + b + c + 2) * (su4HomogH x ((b : ℤ) + c) * su4HomogH x ((c : ℤ) - 2) - su4HomogH x ((c : ℤ) - 1) * su4HomogH x ((b : ℤ) + c - 1))) -
      su4HomogH x ((b : ℤ) + c + 1) * (su4HomogH x ((a : ℤ) + b + c + 1) * su4HomogH x ((c : ℤ) - 2) - su4HomogH x ((c : ℤ) - 1) * su4HomogH x ((a : ℤ) + b + c)) +
      su4HomogH x (c : ℤ) * (su4HomogH x ((a : ℤ) + b + c + 1) * su4HomogH x ((b : ℤ) + c - 1) - su4HomogH x ((b : ℤ) + c) * su4HomogH x ((a : ℤ) + b + c))) := by
  have h0 : su4HomogH x 0 = 1 := by simp [su4HomogH, convH, delta0]
  rw [Matrix.det_succ_row_zero]; simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove, su4JTMat, su4ShiftedWeight, h0,
    su4HomogH_neg x (by omega : (-1 : ℤ) < 0), su4HomogH_neg x (by omega : (-2 : ℤ) < 0), su4HomogH_neg x (by omega : (-3 : ℤ) < 0)]
  rw [show ((a : ℤ) + b + c + 3) - 1 = (a : ℤ) + b + c + 2 by ring, show ((a : ℤ) + b + c + 3) - 2 = (a : ℤ) + b + c + 1 by ring, show ((b : ℤ) + c + 2) - 1 = (b : ℤ) + c + 1 by ring,
    show ((b : ℤ) + c + 2) - 3 = (b : ℤ) + c - 1 by ring, show ((c : ℤ) + 1) - 2 = (c : ℤ) - 1 by ring, show ((c : ℤ) + 1) - 3 = (c : ℤ) - 2 by ring]; ring

/-- **Exact All-Weight Compact `SU(4)` Weyl Character Formula on `T³`:** `Δ · χ_{a,b,c} = A_{a,b,c}`. -/
theorem su4_weyl_character_formula (a b c : ℕ) (θ₁ θ₂ θ₃ : ℝ) : su4WeylDenom θ₁ θ₂ θ₃ * su4Char a b c θ₁ θ₂ θ₃ = su4WeylAlt a b c θ₁ θ₂ θ₃ := by
  let x := su4TorusDiag θ₁ θ₂ θ₃; let E : Mat4 := Matrix.of (su4ElimRow x)
  have hmul (p q s : ℕ) : E * su4JTMat p q s x = su4AltMat (su4ShiftedWeight p q s) x := by
    ext i j; rw [Matrix.mul_apply]; have h := su4HomogH_elim x i (su4ShiftedWeight p q s j : ℤ); simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] at h; exact h
  have hJT0 : (su4JTMat 0 0 0 x).det = 1 := by
    rw [su4JTMat_det_eq_det3]; simp [show su4HomogH x 0 = 1 by simp [su4HomogH, convH, delta0], su4HomogH_neg x (by omega : (-1 : ℤ) < 0), su4HomogH_neg x (by omega : (-2 : ℤ) < 0)]
  have hE : E.det = su4WeylDenom θ₁ θ₂ θ₃ := by rw [su4WeylDenom, su4WeylAlt_eq_det, ← hmul 0 0 0, Matrix.det_mul, hJT0, mul_one]
  rw [su4WeylAlt_eq_det, ← hmul a b c, Matrix.det_mul, hE]; rfl

/-- Exact evaluation at `(0, 0, 0)` equals the Weyl dimension `su4WeylDim a b c` for all `(a, b, c) ∈ ℕ³`. -/
theorem su4Char_zero (a b c : ℕ) : su4Char a b c 0 0 0 = (su4WeylDim a b c : ℂ) := by
  have hones : su4TorusDiag 0 0 0 = fun _ => (1 : ℂ) := funext fun i => by fin_cases i <;> simp [su4TorusDiag, su4Angle, eI_zero]
  have hstep {f : ℤ → ℂ} (hf : ∀ z < 0, f z = 0) (p : ℕ → ℂ) (h0 : f 0 = p 0) (hs : ∀ r : ℕ, p (r + 1) - p r = f ((r + 1 : ℕ) : ℤ)) : ∀ k : ℕ, convH f 1 (k : ℤ) = p k := fun k => by
    induction k with | zero => simp [convH, h0] | succ r ih => have h := stepL_convH_self hf 1 ((r + 1 : ℕ) : ℤ); unfold stepL at h; rw [show ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) by omega] at h; linear_combination h + ih - hs r
  have hc1 (k : ℕ) : convH delta0 1 (k : ℤ) = 1 := by rw [convH_delta0]; simp
  have hc2 := hstep (fun _ => convH_neg _ _) (fun k => (k : ℂ) + 1) (by simpa using hc1 0) (fun r => by rw [hc1]; push_cast; ring)
  have hc3 := hstep (fun _ => convH_neg _ _) (fun k => ((k : ℂ) + 1) * ((k : ℂ) + 2) / 2) (by simpa using hc2 0) (fun r => by rw [hc2]; push_cast; ring)
  have hc4 := hstep (fun _ => convH_neg _ _) (fun k => ((k : ℂ) + 1) * ((k : ℂ) + 2) * ((k : ℂ) + 3) / 6) (by rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, hc3 0]; norm_num) (fun r => by rw [hc3]; push_cast; ring)
  have hH1 (n : ℤ) (hn : -3 ≤ n) : su4HomogH (fun _ => 1) n = ((n + 1 : ℂ) * (n + 2) * (n + 3)) / 6 := by
    by_cases h0 : 0 ≤ n
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0; simpa [su4HomogH] using hc4 m
    · rw [su4HomogH_neg _ (not_le.mp h0)]; rcases (by omega : n = -1 ∨ n = -2 ∨ n = -3) with rfl | rfl | rfl <;> norm_num
  rw [su4Char, hones, su4JTMat_det_eq_det3, hH1 _ (by omega), hH1 _ (by omega), hH1 _ (by omega), hH1 _ (by omega), hH1 _ (by omega), hH1 _ (by omega), hH1 _ (by omega), hH1 _ (by omega), hH1 _ (by omega)]
  have hcast : (12 : ℂ) * (su4WeylDim a b c : ℂ) = ((a : ℂ) + 1) * ((b : ℂ) + 1) * ((c : ℂ) + 1) * ((a : ℂ) + (b : ℂ) + 2) * ((b : ℂ) + (c : ℂ) + 2) * ((a : ℂ) + (b : ℂ) + (c : ℂ) + 3) := by exact_mod_cast Nat.mul_div_cancel' (su4WeylDim_dvd a b c)
  push_cast; linear_combination -hcast / 12

/-- Exact `ℤ₄` center shift on `T³`, center values, and `SO(6)` / `PSU(4)` descent criteria for all `(a, b, c) ∈ ℕ³`. -/
theorem su4Char_shift_pi_div_two (a b c : ℕ) (θ₁ θ₂ θ₃ : ℝ) :
    su4Char a b c (θ₁ + Real.pi / 2) (θ₂ + Real.pi / 2) (θ₃ + Real.pi / 2) = Complex.I ^ (a + 2 * b + 3 * c) * su4Char a b c θ₁ θ₂ θ₃ := by
  have hx : su4TorusDiag (θ₁ + Real.pi / 2) (θ₂ + Real.pi / 2) (θ₃ + Real.pi / 2) = fun i => Complex.I * su4TorusDiag θ₁ θ₂ θ₃ i := funext fun i => by
    have hmul := congrFun (congrFun (congrArg Subtype.val ((su4Torus_add θ₁ θ₂ θ₃ (Real.pi / 2) (Real.pi / 2) (Real.pi / 2)).trans (by rw [su4Torus_pi_div_two, ← su4CenterI_center]))) i) i
    simpa [su4Torus, su4CenterI, Matrix.diagonal_mul_diagonal] using hmul
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hfac : su4JTMat a b c (fun i => Complex.I * su4TorusDiag θ₁ θ₂ θ₃ i) = Matrix.diagonal (fun r : Fin 4 => Complex.I ^ (-(r : ℤ))) * su4JTMat a b c (su4TorusDiag θ₁ θ₂ θ₃) * Matrix.diagonal (fun j : Fin 4 => Complex.I ^ (su4ShiftedWeight a b c j : ℤ)) := by
    ext r j; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, su4JTMat, Matrix.of_apply]
    by_cases h0 : 0 ≤ (su4ShiftedWeight a b c j : ℤ) - (r : ℤ)
    · rw [su4HomogH_scale, ← zpow_natCast, Int.toNat_of_nonneg h0, show Complex.I ^ (-(r : ℤ)) * su4HomogH (su4TorusDiag θ₁ θ₂ θ₃) ((su4ShiftedWeight a b c j : ℤ) - (r : ℤ)) * Complex.I ^ (su4ShiftedWeight a b c j : ℤ) = (Complex.I ^ (su4ShiftedWeight a b c j : ℤ) * Complex.I ^ (-(r : ℤ))) * su4HomogH (su4TorusDiag θ₁ θ₂ θ₃) ((su4ShiftedWeight a b c j : ℤ) - (r : ℤ)) by ring, ← zpow_add₀ hI, ← sub_eq_add_neg]
    · rw [su4HomogH_neg _ (not_le.mp h0), su4HomogH_neg _ (not_le.mp h0), mul_zero, zero_mul]
  rw [su4Char, su4Char, hx, hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, Fin.prod_univ_four, Fin.prod_univ_four]
  simp only [su4ShiftedWeight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 by rfl]
  rw [mul_right_comm, ← zpow_add₀ hI, ← zpow_add₀ hI, ← zpow_add₀ hI, ← zpow_add₀ hI, ← zpow_add₀ hI, ← zpow_add₀ hI, ← zpow_add₀ hI]; congr 1; rw [← zpow_natCast]; congr 1; push_cast; ring
theorem su4Char_center_i (a b c : ℕ) : su4Char a b c (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) = Complex.I ^ (a + 2 * b + 3 * c) * (su4WeylDim a b c : ℂ) := by simpa [su4Char_zero] using su4Char_shift_pi_div_two a b c 0 0 0
theorem su4Char_center_negOne (a b c : ℕ) : su4Char a b c Real.pi Real.pi Real.pi = (-1 : ℂ) ^ (a + c) * (su4WeylDim a b c : ℂ) := by
  have h := su4Char_shift_pi_div_two a b c (Real.pi / 2) (Real.pi / 2) (Real.pi / 2)
  rw [add_halves, su4Char_center_i, ← mul_assoc, ← pow_add, show (a + 2 * b + 3 * c) + (a + 2 * b + 3 * c) = 2 * (a + 2 * b + 3 * c) by ring, pow_mul, Complex.I_sq] at h
  rw [h, show a + 2 * b + 3 * c = (a + c) + 2 * (b + c) by ring, pow_add, pow_mul]; norm_num
theorem su4_center_descent_criteria (a b c : ℕ) :
    (su4Char a b c Real.pi Real.pi Real.pi = (su4WeylDim a b c : ℂ) ↔ Even (a + c)) ∧ (su4Char a b c (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) = (su4WeylDim a b c : ℂ) ↔ 4 ∣ (a + 2 * b + 3 * c)) := by
  have hdim : (su4WeylDim a b c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr <| by
    have h1 : 1 ≤ (a + 1) * (b + 1) * (c + 1) := Nat.succ_le_of_lt (by positivity)
    have h2 : 12 ≤ (a + b + 2) * (b + c + 2) * (a + b + c + 3) := Nat.mul_le_mul (Nat.mul_le_mul (by omega : 2 ≤ a + b + 2) (by omega : 2 ≤ b + c + 2)) (by omega : 3 ≤ a + b + c + 3)
    unfold su4WeylDim; have h3 : 12 ≤ (a + 1) * (b + 1) * (c + 1) * (a + b + 2) * (b + c + 2) * (a + b + c + 3) := by nlinarith
    omega
  have hI4 (n : ℕ) : Complex.I ^ n = 1 ↔ 4 ∣ n := by
    rw [show n = 4 * (n / 4) + n % 4 from (Nat.div_add_mod n 4).symm, pow_add, pow_mul, show Complex.I ^ 4 = 1 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num, one_pow, one_mul, Nat.dvd_iff_mod_eq_zero]
    have hlt := Nat.mod_lt n (by norm_num : 0 < 4); interval_cases (n % 4) <;> (simp [pow_succ, Complex.ext_iff]; try norm_num)
  refine ⟨by rw [su4Char_center_negOne]; exact ⟨fun h => by
      have heq : (-1 : ℂ) ^ (a + c) = 1 := mul_right_cancel₀ hdim (by simpa using h)
      rcases Nat.even_or_odd (a + c) with he | ⟨k, hk⟩; · exact he
      · rw [hk, pow_add, pow_mul] at heq; norm_num at heq,
    fun ⟨k, hk⟩ => by rw [hk, ← two_mul, pow_mul]; norm_num⟩,
    by rw [su4Char_center_i, ← hI4]; exact ⟨fun h => mul_right_cancel₀ hdim (by simpa using h), fun h => by rw [h, one_mul]⟩⟩

/-! ### 3. Concrete Compact `SU(4)` and `SO(6)` Representation Bridges and `ℤ₄` Center Action -/

/-- Trivial 1-dimensional complex representation of `CompactSU 4`. -/
def su4TrivRep : CompactSU 4 →* Module.End ℂ ℂ where toFun _ := LinearMap.id; map_one' := rfl; map_mul' _ _ := rfl
private lemma su4Char_low_elem (θ₁ θ₂ θ₃ : ℝ) :
    let x := su4TorusDiag θ₁ θ₂ θ₃; let e1 := x 0 + x 1 + x 2 + x 3
    let e2 := x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3; let e3 := x 0 * x 1 * x 2 + x 0 * x 1 * x 3 + x 0 * x 2 * x 3 + x 1 * x 2 * x 3
    su4Char 0 0 0 θ₁ θ₂ θ₃ = 1 ∧ su4Char 1 0 0 θ₁ θ₂ θ₃ = e1 ∧ su4Char 0 0 1 θ₁ θ₂ θ₃ = e3 ∧ su4Char 0 1 0 θ₁ θ₂ θ₃ = e2 ∧
    su4Char 2 0 0 θ₁ θ₂ θ₃ = e1 ^ 2 - e2 ∧ su4Char 1 0 1 θ₁ θ₂ θ₃ = e1 * e3 - 1 ∧ su4Char 0 2 0 θ₁ θ₂ θ₃ = e2 ^ 2 - e1 * e3 ∧ su4Char 1 1 0 θ₁ θ₂ θ₃ = e1 * e2 - e3 := by
  let x := su4TorusDiag θ₁ θ₂ θ₃; let e1 := x 0 + x 1 + x 2 + x 3; let e2 := x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3; let e3 := x 0 * x 1 * x 2 + x 0 * x 1 * x 3 + x 0 * x 2 * x 3 + x 1 * x 2 * x 3
  have hprod : x 0 * x 1 * x 2 * x 3 = 1 := su4TorusDiag_prod θ₁ θ₂ θ₃; have h0 : su4HomogH x 0 = 1 := by simp [su4HomogH, convH, delta0]
  have hm1 : su4HomogH x (-1) = 0 := su4HomogH_neg x (by omega); have hm2 : su4HomogH x (-2) = 0 := su4HomogH_neg x (by omega); have hm3 : su4HomogH x (-3) = 0 := su4HomogH_neg x (by omega)
  have hnewt (n : ℤ) (hn : n ≠ 0) : su4HomogH x n = e1 * su4HomogH x (n - 1) - e2 * su4HomogH x (n - 2) + e3 * su4HomogH x (n - 3) - su4HomogH x (n - 4) := by
    have h := su4HomogH_newton x n; simp only [delta0, if_neg hn, hprod, one_mul] at h; linear_combination h
  have h1 : su4HomogH x 1 = e1 := by rw [hnewt 1 (by omega)]; norm_num [h0, hm1, hm2, hm3]
  have h2 : su4HomogH x 2 = e1 ^ 2 - e2 := by rw [hnewt 2 (by omega)]; norm_num [h0, hm1, hm2, h1]; ring
  have h3 : su4HomogH x 3 = e1 ^ 3 - 2 * e1 * e2 + e3 := by rw [hnewt 3 (by omega)]; norm_num [h0, hm1, h1, h2]; ring
  have h4 : su4HomogH x 4 = e1 ^ 4 - 3 * e1 ^ 2 * e2 + e2 ^ 2 + 2 * e1 * e3 - 1 := by rw [hnewt 4 (by omega)]; norm_num [h0, h1, h2, h3]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (change (su4JTMat _ _ _ x).det = _; rw [su4JTMat_det_eq_det3]; norm_num [h0, hm1, hm2, h1, h2, h3, h4]; try ring)
private lemma su4Torus_traces (θ₁ θ₂ θ₃ : ℝ) :
    let x := su4TorusDiag θ₁ θ₂ θ₃
    (su4Torus θ₁ θ₂ θ₃).1.trace = x 0 + x 1 + x 2 + x 3 ∧ star (su4Torus θ₁ θ₂ θ₃).1.trace = x 0 * x 1 * x 2 + x 0 * x 1 * x 3 + x 0 * x 2 * x 3 + x 1 * x 2 * x 3 ∧
    ((su4Torus θ₁ θ₂ θ₃).1 * (su4Torus θ₁ θ₂ θ₃).1).trace = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  let x := su4TorusDiag θ₁ θ₂ θ₃; have htr : (su4Torus θ₁ θ₂ θ₃).1.trace = x 0 + x 1 + x 2 + x 3 := by simp [su4Torus, Matrix.trace, Fin.sum_univ_four, x]
  have hst (i : Fin 4) : star (x i) = ∏ j ∈ Finset.univ.erase i, x j := by
    have hp : x i * ∏ j ∈ Finset.univ.erase i, x j = 1 := by rw [Finset.mul_prod_erase _ _ (Finset.mem_univ i), Fin.prod_univ_four]; exact su4TorusDiag_prod θ₁ θ₂ θ₃
    exact mul_left_cancel₀ (show x i ≠ 0 from Complex.exp_ne_zero _) (by rw [su4TorusDiag_mul_star, hp])
  refine ⟨htr, ?_, ?_⟩
  · rw [htr, star_add, star_add, star_add, hst 0, hst 1, hst 2, hst 3, show (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} by decide,
      show (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} by decide, show (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} by decide, show (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} by decide]; simp; ring
  · change (Matrix.diagonal x * Matrix.diagonal x).trace = _; rw [Matrix.diagonal_mul_diagonal]; simp [Matrix.trace, Fin.sum_univ_four, sq, x]

/-- Exact character and Weyl-numerator bridges on `T³` for all six concrete compact `SU(4)` representations `1, 4, 4̄, 6, 10, 15`. -/
theorem su4_concrete_groupChar_eq (θ₁ θ₂ θ₃ : ℝ) :
    groupChar su4TrivRep (su4Torus θ₁ θ₂ θ₃) = su4Char 0 0 0 θ₁ θ₂ θ₃ ∧ groupChar (suFundGroupRep 4) (su4Torus θ₁ θ₂ θ₃) = su4Char 1 0 0 θ₁ θ₂ θ₃ ∧
    groupChar (suAntifundGroupRep 4) (su4Torus θ₁ θ₂ θ₃) = su4Char 0 0 1 θ₁ θ₂ θ₃ ∧ groupChar (suAntisym2GroupRep 4) (su4Torus θ₁ θ₂ θ₃) = su4Char 0 1 0 θ₁ θ₂ θ₃ ∧
    groupChar (suSym2GroupRep 4) (su4Torus θ₁ θ₂ θ₃) = su4Char 2 0 0 θ₁ θ₂ θ₃ ∧ groupChar (suAdjGroupRep 4) (su4Torus θ₁ θ₂ θ₃) = su4Char 1 0 1 θ₁ θ₂ θ₃ := by
  have he := su4Char_low_elem θ₁ θ₂ θ₃; have ht := su4Torus_traces θ₁ θ₂ θ₃
  exact ⟨by simp [groupChar, su4TrivRep, he.1], by rw [char_suFundGroupRep, ht.1, he.2.1], by rw [char_suAntifundGroupRep, ht.2.1, he.2.2.1],
    by rw [char_suAntisym2GroupRep, ht.1, ht.2.2, he.2.2.2.1]; ring, by rw [char_suSym2GroupRep, ht.1, ht.2.2, he.2.2.2.2.1]; ring, by rw [char_suAdjGroupRep (by norm_num), ht.2.1, ht.1, he.2.2.2.2.2.1]⟩
theorem su4_concrete_groupChar_weylAlt (θ₁ θ₂ θ₃ : ℝ) :
    su4WeylDenom θ₁ θ₂ θ₃ * groupChar su4TrivRep (su4Torus θ₁ θ₂ θ₃) = su4WeylAlt 0 0 0 θ₁ θ₂ θ₃ ∧ su4WeylDenom θ₁ θ₂ θ₃ * groupChar (suFundGroupRep 4) (su4Torus θ₁ θ₂ θ₃) = su4WeylAlt 1 0 0 θ₁ θ₂ θ₃ ∧
    su4WeylDenom θ₁ θ₂ θ₃ * groupChar (suAntifundGroupRep 4) (su4Torus θ₁ θ₂ θ₃) = su4WeylAlt 0 0 1 θ₁ θ₂ θ₃ ∧ su4WeylDenom θ₁ θ₂ θ₃ * groupChar (suAntisym2GroupRep 4) (su4Torus θ₁ θ₂ θ₃) = su4WeylAlt 0 1 0 θ₁ θ₂ θ₃ ∧
    su4WeylDenom θ₁ θ₂ θ₃ * groupChar (suSym2GroupRep 4) (su4Torus θ₁ θ₂ θ₃) = su4WeylAlt 2 0 0 θ₁ θ₂ θ₃ ∧ su4WeylDenom θ₁ θ₂ θ₃ * groupChar (suAdjGroupRep 4) (su4Torus θ₁ θ₂ θ₃) = su4WeylAlt 1 0 1 θ₁ θ₂ θ₃ := by
  have h := su4_concrete_groupChar_eq θ₁ θ₂ θ₃
  exact ⟨by rw [h.1, su4_weyl_character_formula], by rw [h.2.1, su4_weyl_character_formula], by rw [h.2.2.1, su4_weyl_character_formula],
    by rw [h.2.2.2.1, su4_weyl_character_formula], by rw [h.2.2.2.2.1, su4_weyl_character_formula], by rw [h.2.2.2.2.2, su4_weyl_character_formula]⟩

/-- Direct bridge to the concrete `SO(6)` representations `6`, `15 = Λ²(6)`, and `20' = Sym²₀(6)` via `spin6ToSO6`. -/
theorem su4_spin6_so6_rep_chars (θ₁ θ₂ θ₃ : ℝ) :
    ((LinearMap.trace ℝ (Fin 6 → ℝ) (soVecGroupRep 6 (spin6ToSO6 (su4Torus θ₁ θ₂ θ₃))) : ℝ) : ℂ) = su4Char 0 1 0 θ₁ θ₂ θ₃ ∧
    ((LinearMap.trace ℝ (soAdjSpace 6) (soAdjGroupRep 6 (spin6ToSO6 (su4Torus θ₁ θ₂ θ₃))) : ℝ) : ℂ) = su4Char 1 0 1 θ₁ θ₂ θ₃ ∧
    ((LinearMap.trace ℝ (soSym2TracelessSpace 6) (soSym2TracelessGroupRep 6 (spin6ToSO6 (su4Torus θ₁ θ₂ θ₃))) : ℝ) : ℂ) = su4Char 0 2 0 θ₁ θ₂ θ₃ := by
  have h6 (φ₁ φ₂ φ₃ : ℝ) : ((spin6ToSO6 (su4Torus φ₁ φ₂ φ₃)).1.1.trace : ℂ) = su4Char 0 1 0 φ₁ φ₂ φ₃ := by rw [spin6ToSO6_trace_eq_antisym2_char]; exact (su4_concrete_groupChar_eq φ₁ φ₂ φ₃).2.2.2.1
  have hvec : ((LinearMap.trace ℝ (Fin 6 → ℝ) (soVecGroupRep 6 (spin6ToSO6 (su4Torus θ₁ θ₂ θ₃))) : ℝ) : ℂ) = su4Char 0 1 0 θ₁ θ₂ θ₃ := by rw [char_soVecGroupRep, h6]
  have hadj : ((LinearMap.trace ℝ (soAdjSpace 6) (soAdjGroupRep 6 (spin6ToSO6 (su4Torus θ₁ θ₂ θ₃))) : ℝ) : ℂ) = su4Char 1 0 1 θ₁ θ₂ θ₃ := by
    have hsq : ((spin6ToSO6 (su4Torus θ₁ θ₂ θ₃)).1.1 * (spin6ToSO6 (su4Torus θ₁ θ₂ θ₃)).1.1).trace = (spin6ToSO6 (su4Torus (θ₁ + θ₁) (θ₂ + θ₂) (θ₃ + θ₃))).1.1.trace :=
      congrArg Matrix.trace <| congrArg (fun O : CompactSO6 => O.1.1) <| (map_mul spin6ToSO6 _ _).symm.trans (congrArg spin6ToSO6 (su4Torus_add θ₁ θ₂ θ₃ θ₁ θ₂ θ₃).symm)
    have hdbl (i : Fin 4) : su4TorusDiag (θ₁ + θ₁) (θ₂ + θ₂) (θ₃ + θ₃) i = (su4TorusDiag θ₁ θ₂ θ₃ i) ^ 2 := by
      simp only [su4TorusDiag, sq, ← eI_add]; fin_cases i; all_goals (simp [su4Angle]; try (congr 1; ring))
    have he1 := su4Char_low_elem θ₁ θ₂ θ₃; have he2 := su4Char_low_elem (θ₁ + θ₁) (θ₂ + θ₂) (θ₃ + θ₃)
    rw [char_soAdjGroupRep, hsq]; push_cast; rw [h6, h6, he1.2.2.2.1, he2.2.2.2.1, he1.2.2.2.2.2.1, hdbl 0, hdbl 1, hdbl 2, hdbl 3]; linear_combination -su4TorusDiag_prod θ₁ θ₂ θ₃
  refine ⟨hvec, hadj, ?_⟩
  have hdec := congrArg Complex.ofReal (char_soVec_sq_decomp 6 (by norm_num) (spin6ToSO6 (su4Torus θ₁ θ₂ θ₃)))
  push_cast at hdec; rw [hvec, hadj] at hdec; have he := su4Char_low_elem θ₁ θ₂ θ₃; rw [he.2.2.2.1, he.2.2.2.2.2.1] at hdec; rw [he.2.2.2.2.2.2.1]; linear_combination -hdec

/-- Concrete `ℤ₄` center action on `4, 4̄, 6, 10, 15`: exact quadrality and `SO(6)` vs `PSU(4)` descent. -/
theorem su4_concrete_center_action :
    suFundGroupRep 4 su4CenterI = Complex.I • LinearMap.id ∧ suAntifundGroupRep 4 su4CenterI = (-Complex.I) • LinearMap.id ∧
    suAntisym2GroupRep 4 su4CenterI = (-1 : ℂ) • LinearMap.id ∧ suSym2GroupRep 4 su4CenterI = (-1 : ℂ) • LinearMap.id ∧
    suAdjGroupRep 4 su4CenterI = LinearMap.id ∧ suFundGroupRep 4 su4NegOne = (-1 : ℂ) • LinearMap.id ∧
    suAntifundGroupRep 4 su4NegOne = (-1 : ℂ) • LinearMap.id ∧ suAntisym2GroupRep 4 su4NegOne = LinearMap.id ∧
    suSym2GroupRep 4 su4NegOne = LinearMap.id ∧ suAdjGroupRep 4 su4NegOne = LinearMap.id ∧
    suFundGroupRep 4 su4NegOne ≠ LinearMap.id ∧ suAntisym2GroupRep 4 su4CenterI ≠ LinearMap.id := by
  have hmv (c : ℂ) (v : Fin 4 → ℂ) : (c • (1 : Mat4)) *ᵥ v = c • v := by rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  have hst (c : ℂ) : (c • (1 : Mat4)).map star = star c • (1 : Mat4) := by ext i j; by_cases hij : i = j <;> simp [hij]
  have hN : (-1 : Mat4) = (-1 : ℂ) • (1 : Mat4) := by ext i j; by_cases hij : i = j <;> simp [hij]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  exact ⟨LinearMap.ext fun v => hmv Complex.I v, LinearMap.ext fun v => by change ((Complex.I • (1 : Mat4)).map star) *ᵥ v = _; rw [hst, hmv]; simp,
    LinearMap.ext fun X => Subtype.ext <| by change (Complex.I • (1 : Mat4)) * X.1 * (Complex.I • (1 : Mat4))ᵀ = _; simp [smul_smul, hI2],
    LinearMap.ext fun X => Subtype.ext <| by change (Complex.I • (1 : Mat4)) * X.1 * (Complex.I • (1 : Mat4))ᵀ = _; simp [smul_smul, hI2],
    LinearMap.ext fun X => Subtype.ext <| by change (Complex.I • (1 : Mat4)) * X.1 * star (Complex.I • (1 : Mat4)) = _; simp [smul_smul, hI2],
    LinearMap.ext fun v => by change (-1 : Mat4) *ᵥ v = _; rw [hN, hmv]; rfl, LinearMap.ext fun v => by change ((-1 : Mat4).map star) *ᵥ v = _; rw [hN, hst, hmv]; simp,
    LinearMap.ext fun X => Subtype.ext <| by change (-1 : Mat4) * X.1 * (-1 : Mat4)ᵀ = _; simp, LinearMap.ext fun X => Subtype.ext <| by change (-1 : Mat4) * X.1 * (-1 : Mat4)ᵀ = _; simp,
    LinearMap.ext fun X => Subtype.ext <| by change (-1 : Mat4) * X.1 * star (-1 : Mat4) = _; simp,
    fun h => by have hv := congrFun (LinearMap.congr_fun h (Pi.single 0 (1 : ℂ))) 0; change ((-1 : Mat4) *ᵥ Pi.single 0 (1 : ℂ)) 0 = 1 at hv; rw [hN, hmv] at hv; simp at hv; norm_num at hv,
    fun h => by
      let A : Mat4 := Matrix.single 0 1 1 - Matrix.single 1 0 1; let E01 : skewMat 4 := ⟨A, by change Aᵀ + A = 0; ext i j; fin_cases i <;> fin_cases j <;> simp [A]⟩
      have hv := congrFun (congrFun (congrArg Subtype.val (LinearMap.congr_fun h E01)) 0) 1; change ((Complex.I • (1 : Mat4)) * A * (Complex.I • (1 : Mat4))ᵀ) 0 1 = A 0 1 at hv; simp [A, hI2] at hv; norm_num at hv⟩

/-! ### 4. Exact 3D Weyl-Measure `intervalIntegral` Orthogonality on `T³ = [0, 2π]³` -/

private def su4ShiftVec (a b c : ℕ) : Fin 3 → ℤ := fun j => (su4ShiftedWeight a b c ⟨j.1, by omega⟩ : ℤ)
private lemma su4ShiftVec_dom (a b c : ℕ) : (suNCompactWeylData 4 (by omega)).IsStrictDom (su4ShiftVec a b c) :=
  suNCompactWeylData_isStrictDom (N := 4) (by omega) (fun i j hij => by fin_cases i <;> fin_cases j <;> (simp [su4ShiftedWeight] at hij ⊢; try omega)) rfl
private lemma su4ShiftVec_eq_iff {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ} : su4ShiftVec a₁ b₁ c₁ = su4ShiftVec a₂ b₂ c₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ :=
  ⟨fun h => by have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2; simp [su4ShiftVec, su4ShiftedWeight] at h0 h1 h2; exact ⟨by omega, by omega, by omega⟩,
   fun ⟨h1, h2, h3⟩ => by subst h1 h2 h3; rfl⟩
private lemma su4WeylAlt_eq_weylAlt (a b c : ℕ) (θ₁ θ₂ θ₃ : ℝ) :
    su4WeylAlt a b c θ₁ θ₂ θ₃ = weylAlt (suNCompactWeylData 4 (by omega)) (su4ShiftVec a b c) ![θ₁, θ₂, θ₃] := by
  have hang : su4Angle θ₁ θ₂ θ₃ = suNAngle 4 ![θ₁, θ₂, θ₃] := funext fun i => by fin_cases i <;> simp [su4Angle, suNAngle, Fin.sum_univ_three, add_assoc]
  rw [show su4WeylAlt a b c θ₁ θ₂ θ₃ = suNWeylAlt 4 (su4ShiftedWeight a b c) ![θ₁, θ₂, θ₃] by
        unfold su4WeylAlt suNWeylAlt; rw [hang]; simp only [← Complex.exp_sum, ← Finset.sum_mul, Int.cast_natCast]]
  exact suNWeylAlt_eq_weylAlt (N := 4) (by omega) rfl ![θ₁, θ₂, θ₃]
private lemma card_su4CompactWeylData : (Fintype.card (suNCompactWeylData 4 (by omega)).W : ℂ) = 24 := by
  change (Fintype.card S4 : ℂ) = 24; rw [card_weylA3]; norm_num

/-- **Exact 3D `SU(4)` Weyl-Alternating Orthogonality on `T³ = [0, 2π]³` for all `(a₁,b₁,c₁), (a₂,b₂,c₂) ∈ ℕ³`.** -/
theorem su4_weylAlt_orthogonality (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) :
    ((1 : ℂ) / (24 * (2 * Real.pi : ℂ) ^ 3)) * ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), ∫ θ₃ in (0 : ℝ)..(2 * Real.pi),
        su4WeylAlt a₁ b₁ c₁ θ₁ θ₂ θ₃ * star (su4WeylAlt a₂ b₂ c₂ θ₁ θ₂ θ₃) = if a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ then 1 else 0 := by
  simp_rw [su4WeylAlt_eq_weylAlt]
  rw [← torusIntegral_three (fun θ => weylAlt (suNCompactWeylData 4 (by omega)) (su4ShiftVec a₁ b₁ c₁) θ * star (weylAlt (suNCompactWeylData 4 (by omega)) (su4ShiftVec a₂ b₂ c₂) θ)),
    ← card_su4CompactWeylData, compact_weylAlt_orthogonality (suNCompactWeylData 4 (by omega)) (su4ShiftVec_dom a₁ b₁ c₁) (su4ShiftVec_dom a₂ b₂ c₂)]
  simp [su4ShiftVec_eq_iff]

/-- 3D Weyl-measure multiplicity inner product `⟨f, χ_{a,b,c}⟩_{SU(4)}` on `T³`, all-weight orthogonality, and 36-pair concrete orthonormality. -/
def su4WeylInner (f : ℝ → ℝ → ℝ → ℂ) (a b c : ℕ) : ℂ :=
  ((1 : ℂ) / (24 * (2 * Real.pi : ℂ) ^ 3)) * ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), ∫ θ₃ in (0 : ℝ)..(2 * Real.pi), f θ₁ θ₂ θ₃ * star (su4Char a b c θ₁ θ₂ θ₃) * ((‖su4WeylDenom θ₁ θ₂ θ₃‖ ^ 2 : ℝ) : ℂ)
private lemma su4WeylInner_eq_weylAlt (f : ℝ → ℝ → ℝ → ℂ) (a b c : ℕ) :
    su4WeylInner f a b c = ((1 : ℂ) / (24 * (2 * Real.pi : ℂ) ^ 3)) * ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), ∫ θ₃ in (0 : ℝ)..(2 * Real.pi), (su4WeylDenom θ₁ θ₂ θ₃ * f θ₁ θ₂ θ₃) * star (su4WeylAlt a b c θ₁ θ₂ θ₃) := by
  unfold su4WeylInner; congr 1; apply intervalIntegral.integral_congr; intro θ₁ _; apply intervalIntegral.integral_congr; intro θ₂ _; apply intervalIntegral.integral_congr; intro θ₃ _; dsimp only
  rw [show ((‖su4WeylDenom θ₁ θ₂ θ₃‖ ^ 2 : ℝ) : ℂ) = su4WeylDenom θ₁ θ₂ θ₃ * star (su4WeylDenom θ₁ θ₂ θ₃) by rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow], ← su4_weyl_character_formula a b c θ₁ θ₂ θ₃, star_mul']; ring
theorem su4_weyl_character_orthogonality (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) : su4WeylInner (su4Char a₁ b₁ c₁) a₂ b₂ c₂ = if a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ then 1 else 0 := by
  rw [su4WeylInner_eq_weylAlt]; simp_rw [su4_weyl_character_formula]; exact su4_weylAlt_orthogonality a₁ b₁ c₁ a₂ b₂ c₂
def su4ConcreteGroupChar : Fin 6 → CompactSU 4 → ℂ
  | ⟨0, _⟩ => groupChar su4TrivRep | ⟨1, _⟩ => groupChar (suFundGroupRep 4) | ⟨2, _⟩ => groupChar (suAntifundGroupRep 4)
  | ⟨3, _⟩ => groupChar (suAntisym2GroupRep 4) | ⟨4, _⟩ => groupChar (suSym2GroupRep 4) | ⟨5, _⟩ => groupChar (suAdjGroupRep 4)
theorem su4_concrete_groupChar_orthonormal (i j : Fin 6) :
    ((1 : ℂ) / (24 * (2 * Real.pi : ℂ) ^ 3)) * ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), ∫ θ₃ in (0 : ℝ)..(2 * Real.pi),
        su4ConcreteGroupChar i (su4Torus θ₁ θ₂ θ₃) * star (su4ConcreteGroupChar j (su4Torus θ₁ θ₂ θ₃)) * ((‖su4WeylDenom θ₁ θ₂ θ₃‖ ^ 2 : ℝ) : ℂ) = if i = j then 1 else 0 := by
  have h0 (θ₁ θ₂ θ₃ : ℝ) := (su4_concrete_groupChar_eq θ₁ θ₂ θ₃).1; have h1 (θ₁ θ₂ θ₃ : ℝ) := (su4_concrete_groupChar_eq θ₁ θ₂ θ₃).2.1; have h2 (θ₁ θ₂ θ₃ : ℝ) := (su4_concrete_groupChar_eq θ₁ θ₂ θ₃).2.2.1
  have h3 (θ₁ θ₂ θ₃ : ℝ) := (su4_concrete_groupChar_eq θ₁ θ₂ θ₃).2.2.2.1; have h4 (θ₁ θ₂ θ₃ : ℝ) := (su4_concrete_groupChar_eq θ₁ θ₂ θ₃).2.2.2.2.1; have h5 (θ₁ θ₂ θ₃ : ℝ) := (su4_concrete_groupChar_eq θ₁ θ₂ θ₃).2.2.2.2.2
  fin_cases i <;> fin_cases j <;> simp only [su4ConcreteGroupChar, h0, h1, h2, h3, h4, h5] <;> (change su4WeylInner (su4Char _ _ _) _ _ _ = _; rw [su4_weyl_character_orthogonality]; simp)

/-! ### 5. General `4`-Pieri Rule, Pati–Salam / `SO(6)` Decompositions, and 3D Integral Multiplicities -/

private lemma su4AltMat_det_mul_sum (m : Fin 4 → ℕ) (x : Fin 4 → ℂ) : (su4AltMat m x).det * (∑ k : Fin 4, x k) = ∑ j : Fin 4, (su4AltMat (Function.update m j (m j + 1)) x).det := by
  simp_rw [su4AltMat_det]; rw [Finset.sum_mul, Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_assoc, Finset.mul_sum, ← Fintype.sum_equiv σ.symm _ _ fun _ => rfl, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun i => x i ^ m (σ i)) (Finset.mem_univ (σ.symm j)), ← Finset.mul_prod_erase Finset.univ (fun i => x i ^ Function.update m j (m j + 1) (σ i)) (Finset.mem_univ (σ.symm j))]
  have hprod : ∏ i ∈ Finset.univ.erase (σ.symm j), x i ^ m (σ i) = ∏ i ∈ Finset.univ.erase (σ.symm j), x i ^ Function.update m j (m j + 1) (σ i) :=
    Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne fun heq => (Finset.mem_erase.mp hi).1 (by rw [← heq, Equiv.symm_apply_apply])]
  rw [Equiv.apply_symm_apply, Function.update_self, hprod, pow_succ]; ring

/-- **General All-`(a, b, c)` `4`-Pieri Rule for Compact `SU(4) ≅ Spin(6)`:** exact multiplication of `A_{a,b,c}` by `χ₄`. -/
theorem su4_fund_pieri_weylAlt (a b c : ℕ) (θ₁ θ₂ θ₃ : ℝ) :
    su4WeylAlt a b c θ₁ θ₂ θ₃ * groupChar (suFundGroupRep 4) (su4Torus θ₁ θ₂ θ₃) =
      su4WeylAlt (a + 1) b c θ₁ θ₂ θ₃ + (if a = 0 then 0 else su4WeylAlt (a - 1) (b + 1) c θ₁ θ₂ θ₃) +
      (if b = 0 then 0 else su4WeylAlt a (b - 1) (c + 1) θ₁ θ₂ θ₃) + (if c = 0 then 0 else su4WeylAlt a b (c - 1) θ₁ θ₂ θ₃) := by
  let x := su4TorusDiag θ₁ θ₂ θ₃; have htr : groupChar (suFundGroupRep 4) (su4Torus θ₁ θ₂ θ₃) = ∑ k : Fin 4, x k := by rw [char_suFundGroupRep, (su4Torus_traces θ₁ θ₂ θ₃).1, Fin.sum_univ_four]
  rw [htr, su4WeylAlt_eq_det, su4AltMat_det_mul_sum, Fin.sum_univ_four]
  have h0 : (su4AltMat (Function.update (su4ShiftedWeight a b c) 0 (su4ShiftedWeight a b c 0 + 1)) x).det = su4WeylAlt (a + 1) b c θ₁ θ₂ θ₃ := by rw [su4WeylAlt_eq_det]; congr 2; ext j; fin_cases j <;> (simp [su4ShiftedWeight]; try omega)
  have h1 : (su4AltMat (Function.update (su4ShiftedWeight a b c) 1 (su4ShiftedWeight a b c 1 + 1)) x).det = if a = 0 then 0 else su4WeylAlt (a - 1) (b + 1) c θ₁ θ₂ θ₃ := by
    cases a with | zero => exact (if_pos rfl).symm ▸ Matrix.det_zero_of_column_eq (by decide : (0 : Fin 4) ≠ 1) (fun _ => by simp [su4AltMat, su4ShiftedWeight]) | succ _ => simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]; rw [su4WeylAlt_eq_det]; congr 2; ext j; fin_cases j <;> (simp [su4ShiftedWeight]; try omega)
  have h2 : (su4AltMat (Function.update (su4ShiftedWeight a b c) 2 (su4ShiftedWeight a b c 2 + 1)) x).det = if b = 0 then 0 else su4WeylAlt a (b - 1) (c + 1) θ₁ θ₂ θ₃ := by
    cases b with | zero => exact (if_pos rfl).symm ▸ Matrix.det_zero_of_column_eq (by decide : (1 : Fin 4) ≠ 2) (fun _ => by simp [su4AltMat, su4ShiftedWeight]) | succ _ => simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]; rw [su4WeylAlt_eq_det]; congr 2; ext j; fin_cases j <;> (simp [su4ShiftedWeight]; try omega)
  have h3 : (su4AltMat (Function.update (su4ShiftedWeight a b c) 3 (su4ShiftedWeight a b c 3 + 1)) x).det = if c = 0 then 0 else su4WeylAlt a b (c - 1) θ₁ θ₂ θ₃ := by
    cases c with | zero => exact (if_pos rfl).symm ▸ Matrix.det_zero_of_column_eq (by decide : (2 : Fin 4) ≠ 3) (fun _ => by simp [su4AltMat, su4ShiftedWeight]) | succ c' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]; rw [su4WeylAlt_eq_det]
      have hfac : su4AltMat (Function.update (su4ShiftedWeight a b (c' + 1)) 3 (su4ShiftedWeight a b (c' + 1) 3 + 1)) x = Matrix.diagonal x * su4AltMat (su4ShiftedWeight a b c') x := by
        ext i j; simp only [Matrix.diagonal_mul, su4AltMat, Matrix.of_apply]; fin_cases j <;> simp [su4ShiftedWeight, pow_succ', show a + b + (c' + 1) + 3 = a + b + c' + 3 + 1 by omega, show b + (c' + 1) + 2 = b + c' + 2 + 1 by omega]
      rw [hfac, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_four, su4TorusDiag_prod, one_mul]
  rw [h0, h1, h2, h3]

/-- Exact Pati–Salam / `SO(6)` character decompositions on `T³`: `4⊗4 = 10⊕6`, `4⊗4̄ = 15⊕1`, `6⊗6 = 20'⊕15⊕1`, `4⊗6 = 20⊕4̄`. -/
theorem su4_tensor_char_decomps (θ₁ θ₂ θ₃ : ℝ) :
    (su4Char 1 0 0 θ₁ θ₂ θ₃ * su4Char 1 0 0 θ₁ θ₂ θ₃ = su4Char 2 0 0 θ₁ θ₂ θ₃ + su4Char 0 1 0 θ₁ θ₂ θ₃) ∧ (su4Char 1 0 0 θ₁ θ₂ θ₃ * su4Char 0 0 1 θ₁ θ₂ θ₃ = su4Char 1 0 1 θ₁ θ₂ θ₃ + su4Char 0 0 0 θ₁ θ₂ θ₃) ∧
    (su4Char 0 1 0 θ₁ θ₂ θ₃ * su4Char 0 1 0 θ₁ θ₂ θ₃ = su4Char 0 2 0 θ₁ θ₂ θ₃ + su4Char 1 0 1 θ₁ θ₂ θ₃ + su4Char 0 0 0 θ₁ θ₂ θ₃) ∧ (su4Char 1 0 0 θ₁ θ₂ θ₃ * su4Char 0 1 0 θ₁ θ₂ θ₃ = su4Char 1 1 0 θ₁ θ₂ θ₃ + su4Char 0 0 1 θ₁ θ₂ θ₃) := by
  have he := su4Char_low_elem θ₁ θ₂ θ₃
  exact ⟨by rw [he.2.1, he.2.2.2.2.1, he.2.2.2.1]; ring, by rw [he.2.1, he.2.2.1, he.2.2.2.2.2.1, he.1]; ring, by rw [he.2.2.2.1, he.2.2.2.2.2.2.1, he.2.2.2.2.2.1, he.1]; ring, by rw [he.2.1, he.2.2.2.1, he.2.2.2.2.2.2.2, he.2.2.1]; ring⟩

private lemma su4WeylInner_of_list (l : List (ℕ × ℕ × ℕ)) {f : ℝ → ℝ → ℝ → ℂ} (hf : ∀ θ₁ θ₂ θ₃ : ℝ, f θ₁ θ₂ θ₃ = (l.map fun p => su4Char p.1 p.2.1 p.2.2 θ₁ θ₂ θ₃).sum) (a b c : ℕ) :
    su4WeylInner f a b c = (l.map fun p => if p.1 = a ∧ p.2.1 = b ∧ p.2.2 = c then (1 : ℂ) else 0).sum := by
  have hmul (m : List (ℕ × ℕ × ℕ)) (θ₁ θ₂ θ₃ : ℝ) : su4WeylDenom θ₁ θ₂ θ₃ * (m.map fun p => su4Char p.1 p.2.1 p.2.2 θ₁ θ₂ θ₃).sum =
      ((m.map fun p => su4ShiftVec p.1 p.2.1 p.2.2).map fun s => weylAlt (suNCompactWeylData 4 (by omega)) s ![θ₁, θ₂, θ₃]).sum := by
    induction m with | nil => simp | cons p t ih => simp [mul_add, su4_weyl_character_formula, su4WeylAlt_eq_weylAlt, ih]
  rw [su4WeylInner_eq_weylAlt]; simp_rw [hf, hmul, su4WeylAlt_eq_weylAlt]
  rw [← torusIntegral_three (fun θ => ((l.map fun p => su4ShiftVec p.1 p.2.1 p.2.2).map fun s => weylAlt (suNCompactWeylData 4 (by omega)) s θ).sum * star (weylAlt (suNCompactWeylData 4 (by omega)) (su4ShiftVec a b c) θ)),
    ← card_su4CompactWeylData, compact_weylAlt_listSum_orthogonality (suNCompactWeylData 4 (by omega)) (l.map fun p => su4ShiftVec p.1 p.2.1 p.2.2)
    (fun s hs => by obtain ⟨p, _, rfl⟩ := List.mem_map.mp hs; exact su4ShiftVec_dom p.1 p.2.1 p.2.2) (su4ShiftVec_dom a b c), List.map_map]
  congr 1; exact List.map_congr_left fun p _ => by simp [su4ShiftVec_eq_iff]

/-- **3D Weyl-Integral Multiplicity Extraction** for `4⊗4 = 10⊕6`, `4⊗4̄ = 15⊕1`, `6⊗6 = 20'⊕15⊕1`, and `4⊗6 = 20⊕4̄`. -/
theorem su4_tensor_weyl_multiplicities (a b c : ℕ) :
    su4WeylInner (fun θ₁ θ₂ θ₃ => groupChar (suFundGroupRep 4) (su4Torus θ₁ θ₂ θ₃) * groupChar (suFundGroupRep 4) (su4Torus θ₁ θ₂ θ₃)) a b c = (if 2 = a ∧ 0 = b ∧ 0 = c then 1 else 0) + (if 0 = a ∧ 1 = b ∧ 0 = c then 1 else 0) ∧
    su4WeylInner (fun θ₁ θ₂ θ₃ => groupChar (suFundGroupRep 4) (su4Torus θ₁ θ₂ θ₃) * groupChar (suAntifundGroupRep 4) (su4Torus θ₁ θ₂ θ₃)) a b c = (if 1 = a ∧ 0 = b ∧ 1 = c then 1 else 0) + (if 0 = a ∧ 0 = b ∧ 0 = c then 1 else 0) ∧
    su4WeylInner (fun θ₁ θ₂ θ₃ => groupChar (suAntisym2GroupRep 4) (su4Torus θ₁ θ₂ θ₃) * groupChar (suAntisym2GroupRep 4) (su4Torus θ₁ θ₂ θ₃)) a b c = (if 0 = a ∧ 2 = b ∧ 0 = c then 1 else 0) + (if 1 = a ∧ 0 = b ∧ 1 = c then 1 else 0) + (if 0 = a ∧ 0 = b ∧ 0 = c then 1 else 0) ∧
    su4WeylInner (fun θ₁ θ₂ θ₃ => groupChar (suFundGroupRep 4) (su4Torus θ₁ θ₂ θ₃) * groupChar (suAntisym2GroupRep 4) (su4Torus θ₁ θ₂ θ₃)) a b c = (if 1 = a ∧ 1 = b ∧ 0 = c then 1 else 0) + (if 0 = a ∧ 0 = b ∧ 1 = c then 1 else 0) :=
  ⟨by simpa using su4WeylInner_of_list [(2, 0, 0), (0, 1, 0)] (fun θ₁ θ₂ θ₃ => by simp [(su4_concrete_groupChar_eq θ₁ θ₂ θ₃).2.1, (su4_tensor_char_decomps θ₁ θ₂ θ₃).1]) a b c,
   by simpa using su4WeylInner_of_list [(1, 0, 1), (0, 0, 0)] (fun θ₁ θ₂ θ₃ => by simp [(su4_concrete_groupChar_eq θ₁ θ₂ θ₃).2.1, (su4_concrete_groupChar_eq θ₁ θ₂ θ₃).2.2.1, (su4_tensor_char_decomps θ₁ θ₂ θ₃).2.1]) a b c,
   by simpa [add_assoc] using su4WeylInner_of_list [(0, 2, 0), (1, 0, 1), (0, 0, 0)] (fun θ₁ θ₂ θ₃ => by simp [(su4_concrete_groupChar_eq θ₁ θ₂ θ₃).2.2.2.1, (su4_tensor_char_decomps θ₁ θ₂ θ₃).2.2.1, add_assoc]) a b c,
   by simpa using su4WeylInner_of_list [(1, 1, 0), (0, 0, 1)] (fun θ₁ θ₂ θ₃ => by simp [(su4_concrete_groupChar_eq θ₁ θ₂ θ₃).2.1, (su4_concrete_groupChar_eq θ₁ θ₂ θ₃).2.2.2.1, (su4_tensor_char_decomps θ₁ θ₂ θ₃).2.2.2]) a b c⟩

/-! ### 6. Master Summary Theorem -/

/-- Master summary of compact `SU(4) ≅ Spin(6)` characters on `T³`, Vandermonde Weyl denominator,
all-weight Weyl character and dimension formulas, `ℤ₄` center / `SO(6)` / `PSU(4)` descent,
concrete `SU(4)` and `SO(6)` representation bridges, 3D Weyl-measure orthogonality, general
`4`-Pieri rule, and Pati–Salam / `SO(6)` tensor decompositions with 3D integral multiplicities. -/
theorem compact_su4_characters_master :
    (∀ θ₁ θ₂ θ₃ φ₁ φ₂ φ₃ : ℝ, su4Torus (θ₁ + φ₁) (θ₂ + φ₂) (θ₃ + φ₃) = su4Torus θ₁ θ₂ θ₃ * su4Torus φ₁ φ₂ φ₃) ∧
    (su4Torus (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) = su4CenterI ∧ su4CenterI ^ 4 = 1 ∧ su4CenterI ^ 2 = su4NegOne ∧ su4CenterI ≠ 1) ∧ (Fintype.card S4 = 24) ∧
    (∀ (a b c : ℕ) (θ₁ θ₂ θ₃ : ℝ), su4WeylDenom θ₁ θ₂ θ₃ * su4Char a b c θ₁ θ₂ θ₃ = su4WeylAlt a b c θ₁ θ₂ θ₃) ∧
    (∀ a b c : ℕ, su4Char a b c 0 0 0 = (su4WeylDim a b c : ℂ) ∧ (su4Char a b c Real.pi Real.pi Real.pi = (su4WeylDim a b c : ℂ) ↔ Even (a + c)) ∧ (su4Char a b c (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) = (su4WeylDim a b c : ℂ) ↔ 4 ∣ (a + 2 * b + 3 * c))) ∧
    (∀ a₁ b₁ c₁ a₂ b₂ c₂ : ℕ, su4WeylInner (su4Char a₁ b₁ c₁) a₂ b₂ c₂ = if a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ then 1 else 0) ∧
    (∀ i j : Fin 6, ((1 : ℂ) / (24 * (2 * Real.pi : ℂ) ^ 3)) * ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), ∫ θ₃ in (0 : ℝ)..(2 * Real.pi), su4ConcreteGroupChar i (su4Torus θ₁ θ₂ θ₃) * star (su4ConcreteGroupChar j (su4Torus θ₁ θ₂ θ₃)) * ((‖su4WeylDenom θ₁ θ₂ θ₃‖ ^ 2 : ℝ) : ℂ) = if i = j then 1 else 0) ∧
    (∀ (a b c : ℕ) (θ₁ θ₂ θ₃ : ℝ), su4WeylAlt a b c θ₁ θ₂ θ₃ * groupChar (suFundGroupRep 4) (su4Torus θ₁ θ₂ θ₃) = su4WeylAlt (a + 1) b c θ₁ θ₂ θ₃ + (if a = 0 then 0 else su4WeylAlt (a - 1) (b + 1) c θ₁ θ₂ θ₃) + (if b = 0 then 0 else su4WeylAlt a (b - 1) (c + 1) θ₁ θ₂ θ₃) + (if c = 0 then 0 else su4WeylAlt a b (c - 1) θ₁ θ₂ θ₃)) ∧
    (∀ a b c : ℕ,
      su4WeylInner (fun θ₁ θ₂ θ₃ => groupChar (suFundGroupRep 4) (su4Torus θ₁ θ₂ θ₃) * groupChar (suFundGroupRep 4) (su4Torus θ₁ θ₂ θ₃)) a b c = (if 2 = a ∧ 0 = b ∧ 0 = c then 1 else 0) + (if 0 = a ∧ 1 = b ∧ 0 = c then 1 else 0) ∧
      su4WeylInner (fun θ₁ θ₂ θ₃ => groupChar (suFundGroupRep 4) (su4Torus θ₁ θ₂ θ₃) * groupChar (suAntifundGroupRep 4) (su4Torus θ₁ θ₂ θ₃)) a b c = (if 1 = a ∧ 0 = b ∧ 1 = c then 1 else 0) + (if 0 = a ∧ 0 = b ∧ 0 = c then 1 else 0) ∧
      su4WeylInner (fun θ₁ θ₂ θ₃ => groupChar (suAntisym2GroupRep 4) (su4Torus θ₁ θ₂ θ₃) * groupChar (suAntisym2GroupRep 4) (su4Torus θ₁ θ₂ θ₃)) a b c = (if 0 = a ∧ 2 = b ∧ 0 = c then 1 else 0) + (if 1 = a ∧ 0 = b ∧ 1 = c then 1 else 0) + (if 0 = a ∧ 0 = b ∧ 0 = c then 1 else 0) ∧
      su4WeylInner (fun θ₁ θ₂ θ₃ => groupChar (suFundGroupRep 4) (su4Torus θ₁ θ₂ θ₃) * groupChar (suAntisym2GroupRep 4) (su4Torus θ₁ θ₂ θ₃)) a b c = (if 1 = a ∧ 1 = b ∧ 0 = c then 1 else 0) + (if 0 = a ∧ 0 = b ∧ 1 = c then 1 else 0)) :=
  ⟨su4Torus_add, ⟨su4Torus_pi_div_two, su4CenterI_pow_four, su4CenterI_sq, su4CenterI_ne_one⟩, card_weylA3, su4_weyl_character_formula,
   fun a b c => ⟨su4Char_zero a b c, (su4_center_descent_criteria a b c).1, (su4_center_descent_criteria a b c).2⟩,
   su4_weyl_character_orthogonality, su4_concrete_groupChar_orthonormal, su4_fund_pieri_weylAlt, su4_tensor_weyl_multiplicities⟩

end
end EverythingIsALie.CompactLie