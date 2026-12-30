/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Nat.Choose.Central

/-!
# Complex Hadamard Inequality, `p ≤ 1` Subadditivity, and Factorial Bounds

Provides the algebraic inequalities underlying the subcritical (`0 ≤ β² < 4π`) sine-Gordon
neutral-gas moment bounds:

1. **Complex Hadamard inequality (`norm_det_sq_le_prod_row_sum_sq`):** for every `n : ℕ` and
   `M : Matrix (Fin n) (Fin n) ℂ`, `‖M.det‖² ≤ ∏ i, ∑ j, ‖M i j‖²`, proved by induction on `n`
   via complex Householder reflection.
2. **Subadditivity for `0 ≤ γ ≤ 1` (`rpow_add_le_add_rpow`, `rpow_finset_sum_le`):**
   `(∑ j ∈ s, a j)^γ ≤ ∑ j ∈ s, (a j)^γ` for nonnegative `a j`, yielding
   `(‖M.det‖²)^γ ≤ ∏ i, ∑ j, (‖M i j‖²)^γ` (`norm_det_sq_rpow_le`).
3. **Factorial ratio bound (`pow_div_two_mul_factorial_le`):**
   `n^n / (2n)! ≤ exp(n) / n!` for all `n : ℕ`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D

open scoped Real BigOperators Matrix ComplexConjugate

noncomputable section

/-! ### 1. Complex Hadamard Inequality via Householder Reflection -/

private lemma norm_sq_eq_re_mul_conj (z : ℂ) : (‖z‖ ^ 2 : ℝ) = (z * conj z).re := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private lemma sum_norm_sq_mul_unitary {n : ℕ} (v : Fin n → ℂ) (W : Matrix (Fin n) (Fin n) ℂ)
    (hW : W * Wᴴ = 1) :
    ∑ k : Fin n, ‖∑ j : Fin n, v j * W j k‖ ^ 2 = ∑ j : Fin n, ‖v j‖ ^ 2 := by
  have h1 : ∀ k : Fin n, ((‖∑ j : Fin n, v j * W j k‖ ^ 2 : ℝ) : ℂ) =
      (∑ j : Fin n, v j * W j k) * (∑ l : Fin n, conj (v l) * conj (W l k)) := fun k => by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum]
    congr 1; refine Finset.sum_congr rfl fun l _ => map_mul _ _ _
  have hsum : ((∑ k : Fin n, ‖∑ j : Fin n, v j * W j k‖ ^ 2 : ℝ) : ℂ) =
      ((∑ j : Fin n, ‖v j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_sum]
    simp_rw [h1, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    have hinner : ∀ l : Fin n,
        (∑ k : Fin n, v j * W j k * (conj (v l) * conj (W l k))) =
          v j * conj (v l) * (W * Wᴴ) j l := fun l => by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      change v j * W j k * (conj (v l) * conj (W l k)) = v j * conj (v l) * (W j k * conj (W l k))
      ring
    simp_rw [hinner, hW, Matrix.one_apply]
    rw [Finset.sum_eq_single j (fun l _ hlj => by rw [if_neg (Ne.symm hlj), mul_zero])
      (fun h => absurd (Finset.mem_univ j) h), if_pos rfl, mul_one,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact Complex.ofReal_injective hsum

private lemma exists_unitary_clear_row {n : ℕ} (r : Fin (n + 1) → ℂ)
    (hr : 0 < ∑ j : Fin (n + 1), ‖r j‖ ^ 2) :
    ∃ W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      W * Wᴴ = 1 ∧ ‖W.det‖ = 1 ∧
      ∀ k : Fin (n + 1), ∑ j : Fin (n + 1), r j * W j k =
        if k = 0 then (Real.sqrt (∑ j : Fin (n + 1), ‖r j‖ ^ 2) : ℂ) else 0 := by
  set N0 : ℝ := ∑ j : Fin (n + 1), ‖r j‖ ^ 2
  set s : ℝ := Real.sqrt N0
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hr
  let u : Fin (n + 1) → ℂ := fun j => r j / (s : ℂ)
  have hu_norm : ∑ j : Fin (n + 1), ‖u j‖ ^ 2 = 1 := by
    have hterm : ∀ j, ‖u j‖ ^ 2 = ‖r j‖ ^ 2 / N0 := fun j => by
      dsimp [u]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, div_pow,
        Real.sq_sqrt hr.le]
    simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul]; exact mul_inv_cancel₀ hr.ne'
  let ω : ℂ := if r 0 = 0 then 1 else -conj (r 0) / (‖r 0‖ : ℂ)
  have hω_norm : ‖ω‖ = 1 := by
    dsimp [ω]; split_ifs with h0
    · simp
    · rw [norm_div, norm_neg, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0)]
  have hω_conj : ω * conj ω = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm]; norm_num
  let u' : Fin (n + 1) → ℂ := fun j => ω * u j
  have hu'_norm : ∑ j : Fin (n + 1), ‖u' j‖ ^ 2 = 1 := by
    have : ∀ j, ‖u' j‖ ^ 2 = ‖u j‖ ^ 2 := fun j => by dsimp [u']; rw [norm_mul, hω_norm, one_mul]
    simp_rw [this]; exact hu_norm
  have hu'_zero : u' 0 = (-(‖r 0‖ / s) : ℝ) := by
    dsimp [u', u, ω]; split_ifs with h0
    · simp [h0]
    · have hne : (‖r 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      have hconj : conj (r 0) * r 0 = ((‖r 0‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; field_simp [hne, hsne]
      rw [show -(conj (r 0) * r 0) = -((‖r 0‖ ^ 2 : ℝ) : ℂ) by rw [hconj]]; push_cast; ring
  let e0 : Fin (n + 1) → ℂ := fun j => if j = 0 then 1 else 0
  let v : Fin (n + 1) → ℂ := fun j => u' j - e0 j
  set a : ℝ := 1 + ‖r 0‖ / s
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hv_norm_c : ∑ k : Fin (n + 1), conj (v k) * v k = ((2 * a : ℝ) : ℂ) := by
    have hsplit : ∀ k : Fin (n + 1), conj (v k) * v k =
        ((‖u' k‖ ^ 2 : ℝ) : ℂ) - conj (u' k) * e0 k - conj (e0 k) * u' k + conj (e0 k) * e0 k := fun k => by
      dsimp [v]; rw [map_sub]
      have h1 : conj (u' k) * u' k = ((‖u' k‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      linear_combination h1
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hs1 : ∑ k : Fin (n + 1), ((‖u' k‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_sum, hu'_norm, Complex.ofReal_one]
    have hs2 : ∑ k : Fin (n + 1), conj (u' k) * e0 k = conj (u' 0) := by
      rw [Finset.sum_eq_single 0 (fun k _ hk => by simp [e0, hk]) (fun h => absurd (Finset.mem_univ 0) h)]
      simp [e0]
    have hs3 : ∑ k : Fin (n + 1), conj (e0 k) * u' k = u' 0 := by
      rw [Finset.sum_eq_single 0 (fun k _ hk => by simp [e0, hk]) (fun h => absurd (Finset.mem_univ 0) h)]
      simp [e0]
    have hs4 : ∑ k : Fin (n + 1), conj (e0 k) * e0 k = 1 := by
      rw [Finset.sum_eq_single 0 (fun k _ hk => by simp [e0, hk]) (fun h => absurd (Finset.mem_univ 0) h)]
      simp [e0]
    rw [hs1, hs2, hs3, hs4, hu'_zero, Complex.conj_ofReal]; dsimp [a]; push_cast; ring
  have hv_inner_u' : ∑ k : Fin (n + 1), conj (v k) * u' k = (a : ℂ) := by
    have hsplit : ∀ k : Fin (n + 1), conj (v k) * u' k =
        ((‖u' k‖ ^ 2 : ℝ) : ℂ) - conj (e0 k) * u' k := fun k => by
      dsimp [v]; rw [map_sub]
      have h1 : conj (u' k) * u' k = ((‖u' k‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      linear_combination h1
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hs1 : ∑ k : Fin (n + 1), ((‖u' k‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_sum, hu'_norm, Complex.ofReal_one]
    have hs3 : ∑ k : Fin (n + 1), conj (e0 k) * u' k = u' 0 := by
      rw [Finset.sum_eq_single 0 (fun k _ hk => by simp [e0, hk]) (fun h => absurd (Finset.mem_univ 0) h)]
      simp [e0]
    rw [hs1, hs3, hu'_zero]; dsimp [a]; push_cast; ring
  let H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun k j => (if k = j then 1 else 0) - (1 / (a : ℂ)) * v k * conj (v j)
  have hH_herm : Hᴴ = H := by
    ext k j
    change conj (H j k) = H k j
    simp only [H, Matrix.of_apply, map_sub, map_mul, map_div₀, map_one, Complex.conj_ofReal,
      Complex.conj_conj]
    have hite : conj (if j = k then (1 : ℂ) else 0) = if k = j then 1 else 0 := by
      by_cases hjk : j = k
      · subst hjk; simp
      · rw [if_neg hjk, if_neg (Ne.symm hjk), map_zero]
    rw [hite]; ring
  have hH_sq : H * H = 1 := by
    ext k l
    rw [Matrix.mul_apply, Matrix.one_apply]
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
    have hterm : ∀ j : Fin (n + 1), H k j * H j l =
        (if k = j then (if j = l then (1 : ℂ) else 0) else 0) -
        (if k = j then (1 / (a : ℂ)) * v j * conj (v l) else 0) -
        (if j = l then (1 / (a : ℂ)) * v k * conj (v j) else 0) +
        (1 / (a : ℂ)) ^ 2 * v k * conj (v l) * (conj (v j) * v j) := fun j => by
      simp only [H, Matrix.of_apply]
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hs1 : ∑ j : Fin (n + 1), (if k = j then (if j = l then (1 : ℂ) else 0) else 0) =
        if k = l then 1 else 0 := by
      rw [Finset.sum_eq_single k (fun j _ hjk => if_neg (Ne.symm hjk)) (fun h => absurd (Finset.mem_univ k) h),
        if_pos rfl]
    have hs2 : ∑ j : Fin (n + 1), (if k = j then (1 / (a : ℂ)) * v j * conj (v l) else 0) =
        (1 / (a : ℂ)) * v k * conj (v l) := by
      rw [Finset.sum_eq_single k (fun j _ hjk => if_neg (Ne.symm hjk)) (fun h => absurd (Finset.mem_univ k) h),
        if_pos rfl]
    have hs3 : ∑ j : Fin (n + 1), (if j = l then (1 / (a : ℂ)) * v k * conj (v j) else 0) =
        (1 / (a : ℂ)) * v k * conj (v l) := by
      rw [Finset.sum_eq_single l (fun j _ hjl => if_neg hjl) (fun h => absurd (Finset.mem_univ l) h),
        if_pos rfl]
    rw [hs1, hs2, hs3, hv_norm_c]
    field_simp [ha_ne]; push_cast; ring
  let W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := ω • Hᵀ
  have hW_unit : W * Wᴴ = 1 := by
    have hWh : Wᴴ = conj ω • Hᵀ := by
      ext k j
      change conj (ω * H k j) = conj ω * H j k
      have hHkj : conj (H k j) = H j k := by
        simpa [Matrix.conjTranspose_apply, Complex.star_def] using congrFun (congrFun hH_herm j) k
      rw [map_mul, hHkj]
    rw [hWh, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.transpose_mul, hH_sq,
      Matrix.transpose_one, hω_conj, one_smul]
  have hW_det : ‖W.det‖ = 1 := by
    have h1 : W.det * conj W.det = 1 := by
      have := congrArg Matrix.det hW_unit
      rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at this
      simpa [Complex.star_def] using this
    have hsq : ‖W.det‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re h1
      rw [← norm_sq_eq_re_mul_conj] at hre; simpa using hre
    nlinarith [norm_nonneg W.det]
  refine ⟨W, hW_unit, hW_det, fun k => ?_⟩
  have hsum_eq : ∑ j : Fin (n + 1), r j * W j k = (s : ℂ) * ∑ j : Fin (n + 1), H k j * u' j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    simp only [W, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, u', u]
    have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    field_simp [hsne]
  have hHu' : ∑ j : Fin (n + 1), H k j * u' j = e0 k := by
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
    have hterm : ∀ j : Fin (n + 1), H k j * u' j =
        (if k = j then u' j else 0) - (1 / (a : ℂ)) * v k * (conj (v j) * u' j) := fun j => by
      simp only [H, Matrix.of_apply]; split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [Finset.sum_eq_single k (fun j _ hjk => if_neg (Ne.symm hjk)) (fun h => absurd (Finset.mem_univ k) h),
      if_pos rfl, hv_inner_u']
    dsimp [v]; field_simp [ha_ne]; ring
  rw [hsum_eq, hHu']; dsimp [e0]; split_ifs <;> simp

/-- **Complex Hadamard Inequality:** for every `n : ℕ` and `M : Matrix (Fin n) (Fin n) ℂ`,
`‖M.det‖² ≤ ∏ i, ∑ j, ‖M i j‖²`. -/
theorem norm_det_sq_le_prod_row_sum_sq :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ),
      ‖M.det‖ ^ 2 ≤ ∏ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2
  | 0, M => by simp
  | n + 1, M => by
    by_cases h0 : ∑ j : Fin (n + 1), ‖M 0 j‖ ^ 2 = 0
    · have hrow0 : ∀ j : Fin (n + 1), M 0 j = 0 := fun j => by
        have hle : ‖M 0 j‖ ^ 2 ≤ 0 := h0 ▸ Finset.single_le_sum (f := fun j => ‖M 0 j‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
      have hdet0 : M.det = 0 := Matrix.det_eq_zero_of_row_eq_zero 0 hrow0
      rw [hdet0, norm_zero, zero_pow two_ne_zero]
      exact Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    · have h0_pos : 0 < ∑ j : Fin (n + 1), ‖M 0 j‖ ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h0)
      obtain ⟨W, hW_unit, hW_det, hW_row0⟩ := exists_unitary_clear_row (M 0) h0_pos
      let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := M * W
      have hdet_eq : ‖M.det‖ = ‖M'.det‖ := by
        dsimp [M']; rw [Matrix.det_mul, norm_mul, hW_det, mul_one]
      have hM'_row0 : ∀ k : Fin (n + 1), M' 0 k =
          if k = 0 then (Real.sqrt (∑ j : Fin (n + 1), ‖M 0 j‖ ^ 2) : ℂ) else 0 := fun k => by
        dsimp [M']; rw [Matrix.mul_apply]; exact hW_row0 k
      let B : Matrix (Fin n) (Fin n) ℂ := M'.submatrix Fin.succ Fin.succ
      have hM'_det : M'.det = (Real.sqrt (∑ j : Fin (n + 1), ‖M 0 j‖ ^ 2) : ℂ) * B.det := by
        rw [Matrix.det_succ_row_zero M']
        rw [Finset.sum_eq_single (0 : Fin (n + 1))
          (fun k _ hk => by rw [hM'_row0 k, if_neg hk, mul_zero, zero_mul])
          (fun h => absurd (Finset.mem_univ 0) h)]
        rw [hM'_row0 0, if_pos rfl]
        simp only [Fin.val_zero, pow_zero, one_mul]
        rfl
      have hIH : ‖B.det‖ ^ 2 ≤ ∏ i : Fin n, ∑ j : Fin n, ‖B i j‖ ^ 2 :=
        norm_det_sq_le_prod_row_sum_sq B
      have hB_le : ∏ i : Fin n, ∑ j : Fin n, ‖B i j‖ ^ 2 ≤
          ∏ i : Fin n, ∑ j : Fin (n + 1), ‖M i.succ j‖ ^ 2 := by
        refine Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) fun i _ => ?_
        have hrow_eq : ∑ j : Fin (n + 1), ‖M' i.succ j‖ ^ 2 = ∑ j : Fin (n + 1), ‖M i.succ j‖ ^ 2 :=
          sum_norm_sq_mul_unitary (M i.succ) W hW_unit
        rw [← hrow_eq, Fin.sum_univ_succ]
        exact le_add_of_nonneg_left (sq_nonneg _)
      rw [hdet_eq, hM'_det, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h0_pos.le, Fin.prod_univ_succ]
      exact mul_le_mul_of_nonneg_left (hIH.trans hB_le) h0_pos.le

/-! ### 2. Subadditivity for `0 ≤ γ ≤ 1` and Factorial Ratio Bound -/

/-- Elementary subadditivity `(a + b)^γ ≤ a^γ + b^γ` for `a, b ≥ 0` and `0 ≤ γ ≤ 1`. -/
theorem rpow_add_le_add_rpow {a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (a + b) ^ γ ≤ a ^ γ + b ^ γ := by
  by_cases hγ : γ = 0
  · subst hγ; simp
  have hγ_pos : 0 < γ := lt_of_le_of_ne hγ0 (Ne.symm hγ)
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0; simp [Real.zero_rpow hγ_pos.ne']
  have hab_pos : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hab)
  have h1 : a / (a + b) ≤ (a / (a + b)) ^ γ := by
    by_cases ha0 : a = 0
    · subst ha0; simp [Real.zero_rpow hγ_pos.ne']
    have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hle1 : a / (a + b) ≤ 1 := (div_le_one hab_pos).mpr (by linarith)
    calc a / (a + b) = (a / (a + b)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (a / (a + b)) ^ γ := Real.rpow_le_rpow_of_exponent_ge (div_pos ha_pos hab_pos) hle1 hγ1
  have h2 : b / (a + b) ≤ (b / (a + b)) ^ γ := by
    by_cases hb0 : b = 0
    · subst hb0; simp [Real.zero_rpow hγ_pos.ne']
    have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have hle1 : b / (a + b) ≤ 1 := (div_le_one hab_pos).mpr (by linarith)
    calc b / (a + b) = (b / (a + b)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (b / (a + b)) ^ γ := Real.rpow_le_rpow_of_exponent_ge (div_pos hb_pos hab_pos) hle1 hγ1
  have hsum : (1 : ℝ) ≤ (a / (a + b)) ^ γ + (b / (a + b)) ^ γ := by
    have : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab_pos.ne']
    linarith
  have hmul := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hab_pos.le γ)
  rw [one_mul, add_mul, Real.div_rpow ha hab_pos.le, Real.div_rpow hb hab_pos.le,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hab_pos γ).ne',
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hab_pos γ).ne'] at hmul
  exact hmul

/-- Finite-sum subadditivity `(∑ j ∈ s, a j)^γ ≤ ∑ j ∈ s, (a j)^γ` for `0 < γ ≤ 1` and `a j ≥ 0`. -/
theorem rpow_finset_sum_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (ha : ∀ j ∈ s, 0 ≤ a j) :
    (∑ j ∈ s, a j) ^ γ ≤ ∑ j ∈ s, (a j) ^ γ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Real.zero_rpow hγ0.ne']
  | insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    have hx_nn : 0 ≤ a x := ha x (Finset.mem_insert_self x t)
    have ht_nn : ∀ j ∈ t, 0 ≤ a j := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hsum_nn : 0 ≤ ∑ j ∈ t, a j := Finset.sum_nonneg ht_nn
    exact (rpow_add_le_add_rpow hx_nn hsum_nn hγ0.le hγ1).trans (by gcongr; exact ih ht_nn)

private lemma finset_prod_rpow_eq {ι : Type*} (s : Finset ι) (a : ι → ℝ) (γ : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∏ i ∈ s, a i) ^ γ = ∏ i ∈ s, (a i) ^ γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx,
      Real.mul_rpow (ha x (Finset.mem_insert_self x t))
        (Finset.prod_nonneg fun i hi => ha i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => ha i (Finset.mem_insert_of_mem hi)]

/-- Combined Hadamard + `γ ≤ 1` subadditivity bound:
`(‖M.det‖²)^γ ≤ ∏ i, ∑ j, (‖M i j‖²)^γ` for every `0 ≤ γ ≤ 1`. -/
theorem norm_det_sq_rpow_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (‖M.det‖ ^ 2) ^ γ ≤ ∏ i : Fin n, ∑ j : Fin n, (‖M i j‖ ^ 2) ^ γ := by
  by_cases hγ : γ = 0
  · subst hγ
    simp only [Real.rpow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Finset.prod_const]
    cases n with
    | zero => simp
    | succ k => exact one_le_pow₀ (by norm_cast; omega)
  have hγ_pos : 0 < γ := lt_of_le_of_ne hγ0 (Ne.symm hγ)
  have hhad := norm_det_sq_le_prod_row_sum_sq M
  have hpow := Real.rpow_le_rpow (sq_nonneg _) hhad hγ0
  rw [finset_prod_rpow_eq Finset.univ (fun i => ∑ j : Fin n, ‖M i j‖ ^ 2) γ
    (fun i _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hpow
  refine hpow.trans (Finset.prod_le_prod (fun _ _ => Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _)
    fun i _ => ?_)
  exact rpow_finset_sum_le Finset.univ (fun j => ‖M i j‖ ^ 2) hγ_pos hγ1 (fun _ _ => sq_nonneg _)

/-- Factorial ratio bound `n^n / (2n)! ≤ exp(n) / n!` for every `n : ℕ`. -/
theorem pow_div_two_mul_factorial_le (n : ℕ) :
    (n : ℝ) ^ n / ((2 * n).factorial : ℝ) ≤ Real.exp (n : ℝ) / (n.factorial : ℝ) := by
  have hfac_sq : (n.factorial : ℝ) * (n.factorial : ℝ) ≤ ((2 * n).factorial : ℝ) := by
    have hcb : n.factorial * n.factorial * n.centralBinom = (2 * n).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      rw [show 2 * n - n = n by omega] at h
      unfold Nat.centralBinom; linarith
    have hpos : 1 ≤ n.centralBinom := Nat.centralBinom_pos n
    have hnat : n.factorial * n.factorial ≤ (2 * n).factorial := by nlinarith
    exact_mod_cast hnat
  have hpow_exp : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) (n + 1)
    have hsingle : (n : ℝ) ^ n / (n.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (n + 1), (n : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => (n : ℝ) ^ i / (i.factorial : ℝ))
        (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    exact hsingle.trans h
  have hfn_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h2fn_pos : (0 : ℝ) < ((2 * n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  calc (n : ℝ) ^ n / ((2 * n).factorial : ℝ)
      ≤ (n : ℝ) ^ n / ((n.factorial : ℝ) * (n.factorial : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hfn_pos hfn_pos) hfac_sq
    _ = ((n : ℝ) ^ n / (n.factorial : ℝ)) / (n.factorial : ℝ) := by rw [div_div]
    _ ≤ Real.exp (n : ℝ) / (n.factorial : ℝ) := div_le_div_of_nonneg_right hpow_exp hfn_pos.le

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D
