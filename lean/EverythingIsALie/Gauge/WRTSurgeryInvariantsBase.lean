/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.Gauge.SU2LevelKMTC

/-!
# Witten–Reshetikhin–Turaev 3-Manifold Surgery Calculus & Verlinde Dimension Formula

Develops the projective `SL(2, ℤ)` surgery calculus and 3-manifold benchmarks for `SU(2)_k`
Chern–Simons theory at every integer level `k ≥ 1`:

1. **Integer Powers of `T_k`, Linear Plumbing Surgery Matrices, & Orientation Reversal:**
   Defines `su2kTPow k n = diag(θ_a^n)`, the continued-fraction surgery matrix
   `su2kSurgeryMatrix k [a₁, …, a_r] = S_k * T_k^{a₁} * S_k * … * T_k^{a_r} * S_k`, and the WRT
   invariant `wrtSU2 k a = (su2kSurgeryMatrix k a) 0 0`. Proves exact orientation-reversal complex
   conjugation `wrtSU2 k (a.map (-·)) = star (wrtSU2 k a)`.
2. **Exact Kirby I Stabilization & 2+1D Gravitational Framing Anomaly:**
   Proves `S_k T_k S_k = τ_k • (T_k⁻¹ S_k T_k⁻¹)` and `S_k T_k⁻¹ S_k = star τ_k • (T_k S_k T_k)`
   with `τ_k = exp(2π i c_-(k) / 8)` and `c_-(k) = 3k / (k + 2)`, deducing exact `±1` Kirby
   blow-up invariance up to the framing phase for arbitrary linear plumbing chains (interior,
   endpoint, and `L(±1; 1) ≅ S³`), together with framing-independent modulus invariance.
3. **Exact 3-Manifold Benchmarks (`S³`, `S¹ × S²`, & `Σ_g × S¹` Verlinde Dimensions):**
   Proves `Z(S³) = √(2/(k+2)) sin(π/(k+2)) > 0`, `Z(S¹ × S²) = 1`, and the Verlinde
   conformal-block dimension formula `∑_j S_{0,j}^{2 - 2g}` at `g = 0` (`= 1`), `g = 1` (`= k + 1`),
   and `g = 2` (`= (k + 1)(k + 2)(k + 3) / 6`) for every `k ≥ 1`.
-/

namespace EverythingIsALie.Gauge.WRTSurgery

open scoped Matrix BigOperators
open EverythingIsALie.Gauge.SU2LevelK

/-! ### 1. Integer Powers of `T_k`, Surgery Matrices, & Orientation Reversal -/

/-- Integer power `T_k^n = diag(θ_0^n, …, θ_k^n)` of the `SU(2)_k` modular `T`-matrix. -/
noncomputable def su2kTPow (k : ℕ) (n : ℤ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  Matrix.diagonal fun a => (su2kTwist k a) ^ n

/-- Tail factor `T_k^{a₁} * S_k * … * T_k^{a_r} * S_k` of a linear plumbing surgery chain. -/
noncomputable def su2kSurgeryTail (k : ℕ) : List ℤ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ
  | [] => 1
  | n :: ns => su2kTPow k n * su2kS k * su2kSurgeryTail k ns

/-- Continued-fraction surgery matrix `M_k [a₁, …, a_r] = S_k * T_k^{a₁} * S_k * … * T_k^{a_r} * S_k`. -/
noncomputable def su2kSurgeryMatrix (k : ℕ) (a : List ℤ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  su2kS k * su2kSurgeryTail k a

/-- Witten–Reshetikhin–Turaev 3-manifold invariant `Z_{SU(2)_k}(M(a)) = (M_k a)_{0,0}`. -/
noncomputable def wrtSU2 (k : ℕ) (a : List ℤ) : ℂ := su2kSurgeryMatrix k a 0 0

theorem su2kTwist_ne_zero (k : ℕ) (a : Fin (k + 1)) : su2kTwist k a ≠ 0 := Complex.exp_ne_zero _
theorem su2kTwist_inv (k : ℕ) (a : Fin (k + 1)) : (su2kTwist k a)⁻¹ = star (su2kTwist k a) :=
  inv_eq_of_mul_eq_one_right (su2kTwist_mul_star k a)
theorem su2kTwist_zpow_star (k : ℕ) (a : Fin (k + 1)) (n : ℤ) :
    star ((su2kTwist k a) ^ n) = (su2kTwist k a) ^ (-n) := by
  rw [star_zpow₀, ← su2kTwist_inv, inv_zpow, zpow_neg]
theorem su2kTPow_zero (k : ℕ) : su2kTPow k 0 = 1 := by
  ext a b; simp [su2kTPow, Matrix.diagonal_apply, Matrix.one_apply]
theorem su2kTPow_one (k : ℕ) : su2kTPow k 1 = su2kT k := by
  ext a b; simp [su2kTPow, su2kT, Matrix.diagonal_apply]
theorem su2kTPow_neg_one (k : ℕ) : su2kTPow k (-1) = (su2kT k)ᴴ := by
  ext a b; simp only [su2kTPow, su2kT, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab; simp [su2kTwist_inv]
  · simp [hab, Ne.symm hab]
theorem su2kTPow_add (k : ℕ) (m n : ℤ) : su2kTPow k (m + n) = su2kTPow k m * su2kTPow k n := by
  ext a b; simp only [su2kTPow, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab; simp [zpow_add₀ (su2kTwist_ne_zero k a)]
  · simp [hab]
theorem su2kTPow_mul_neg (k : ℕ) (n : ℤ) : su2kTPow k n * su2kTPow k (-n) = 1 := by
  rw [← su2kTPow_add, add_neg_cancel, su2kTPow_zero]
theorem su2kTPow_conjTranspose (k : ℕ) (n : ℤ) : (su2kTPow k n)ᴴ = su2kTPow k (-n) := by
  ext a b; simp only [su2kTPow, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab; rw [if_pos rfl, if_pos rfl]; exact su2kTwist_zpow_star k a n
  · simp [hab, Ne.symm hab]
theorem su2kTPow_star_entry (k : ℕ) (n : ℤ) (a b : Fin (k + 1)) :
    star (su2kTPow k n a b) = su2kTPow k (-n) a b := by
  simp only [su2kTPow, Matrix.diagonal_apply]
  split_ifs with h
  · exact su2kTwist_zpow_star k a n
  · simp
theorem su2kTPow_mul_zero_row (k : ℕ) (n : ℤ)
    (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (j : Fin (k + 1)) :
    (su2kTPow k n * M) 0 j = M 0 j := by simp [su2kTPow, Matrix.diagonal_mul, su2kTwist_zero]
theorem mul_su2kTPow_zero_col (k : ℕ) (n : ℤ)
    (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (i : Fin (k + 1)) :
    (M * su2kTPow k n) i 0 = M i 0 := by simp [su2kTPow, Matrix.mul_diagonal, su2kTwist_zero]
theorem su2kSurgeryTail_nil (k : ℕ) : su2kSurgeryTail k [] = 1 := rfl
theorem su2kSurgeryTail_cons (k : ℕ) (n : ℤ) (ns : List ℤ) :
    su2kSurgeryTail k (n :: ns) = su2kTPow k n * su2kS k * su2kSurgeryTail k ns := rfl
theorem su2kSurgeryTail_append (k : ℕ) (u v : List ℤ) :
    su2kSurgeryTail k (u ++ v) = su2kSurgeryTail k u * su2kSurgeryTail k v := by
  induction u with
  | nil => simp [su2kSurgeryTail]
  | cons n ns ih => simp [su2kSurgeryTail, ih, Matrix.mul_assoc]
theorem su2kSurgeryMatrix_nil (k : ℕ) : su2kSurgeryMatrix k [] = su2kS k := by
  simp [su2kSurgeryMatrix, su2kSurgeryTail]
theorem su2kSurgeryMatrix_singleton (k : ℕ) (p : ℤ) :
    su2kSurgeryMatrix k [p] = su2kS k * su2kTPow k p * su2kS k := by
  simp [su2kSurgeryMatrix, su2kSurgeryTail, Matrix.mul_assoc]
theorem su2kSurgeryMatrix_append (k : ℕ) (u v : List ℤ) :
    su2kSurgeryMatrix k (u ++ v) = su2kSurgeryMatrix k u * su2kSurgeryTail k v := by
  simp [su2kSurgeryMatrix, su2kSurgeryTail_append, Matrix.mul_assoc]

private lemma star_matrix_mul {n : Type*} [Fintype n] (A B : Matrix n n ℂ) (i j : n) :
    star ((A * B) i j) = ∑ m : n, star (A i m) * star (B m j) := by
  simp [Matrix.mul_apply, star_sum, star_mul']

/-- Entrywise conjugation of `su2kSurgeryTail` corresponds to negating all surgery framings. -/
theorem su2kSurgeryTail_map_neg (k : ℕ) (a : List ℤ) (i j : Fin (k + 1)) :
    su2kSurgeryTail k (a.map (-·)) i j = star (su2kSurgeryTail k a i j) := by
  induction a generalizing i j with
  | nil =>
    simp only [List.map_nil, su2kSurgeryTail, Matrix.one_apply]
    split_ifs <;> simp
  | cons n ns ih =>
    simp only [List.map_cons, su2kSurgeryTail]
    rw [star_matrix_mul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ih m j, star_matrix_mul, Matrix.mul_apply]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [su2kTPow_star_entry, su2kS_star_eq]

/-- **Exact Orientation-Reversal Conjugation:** Reversing all surgery framings conjugates the
`SU(2)_k` WRT invariant: `wrtSU2 k (a.map (-·)) = star (wrtSU2 k a)`. -/
theorem wrtSU2_orientation_reversal (k : ℕ) (a : List ℤ) :
    wrtSU2 k (a.map (-·)) = star (wrtSU2 k a) := by
  unfold wrtSU2 su2kSurgeryMatrix
  rw [star_matrix_mul, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [su2kS_star_eq, su2kSurgeryTail_map_neg]

theorem wrtSU2_orientation_reversal_norm (k : ℕ) (a : List ℤ) :
    ‖wrtSU2 k (a.map (-·))‖ = ‖wrtSU2 k a‖ := by
  rw [wrtSU2_orientation_reversal, norm_star]

/-! ### 2. Exact Kirby I Stabilization & 2+1D Gravitational Framing Anomaly -/

theorem su2kChiralPhase_star (k : ℕ) :
    star (su2kChiralPhase k) =
      Complex.exp (-2 * Real.pi * Complex.I * ((su2kCentralCharge k : ℂ) / 8)) := by
  unfold su2kChiralPhase
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring

theorem su2kChiralPhase_mul_star (k : ℕ) :
    su2kChiralPhase k * star (su2kChiralPhase k) = 1 := by
  rw [su2kChiralPhase_star, su2kChiralPhase, ← Complex.exp_add]
  rw [show 2 * Real.pi * Complex.I * ((su2kCentralCharge k : ℂ) / 8) +
      -2 * Real.pi * Complex.I * ((su2kCentralCharge k : ℂ) / 8) = 0 by ring, Complex.exp_zero]

theorem su2kChiralPhase_norm (k : ℕ) : ‖su2kChiralPhase k‖ = 1 := by
  unfold su2kChiralPhase
  rw [show 2 * Real.pi * Complex.I * ((su2kCentralCharge k : ℂ) / 8) =
      (((2 * Real.pi * (su2kCentralCharge k / 8) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- **Positive Kirby I Relation:** `S_k T_k S_k = exp(2π i c_-(k) / 8) • (T_k⁻¹ S_k T_k⁻¹)`. -/
theorem su2k_ST_pos_S {k : ℕ} (hk : 1 ≤ k) :
    su2kS k * su2kTPow k 1 * su2kS k =
      su2kChiralPhase k • (su2kTPow k (-1) * su2kS k * su2kTPow k (-1)) := by
  rw [su2kTPow_one, su2kTPow_neg_one]; exact su2k_STS_eq hk

/-- **Negative Kirby I Relation:** `S_k T_k⁻¹ S_k = exp(-2π i c_-(k) / 8) • (T_k S_k T_k)`. -/
theorem su2k_ST_neg_S {k : ℕ} (hk : 1 ≤ k) :
    su2kS k * su2kTPow k (-1) * su2kS k =
      star (su2kChiralPhase k) • (su2kTPow k 1 * su2kS k * su2kTPow k 1) := by
  have h := congrArg Matrix.conjTranspose (su2k_ST_pos_S hk)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, su2kS_conjTranspose,
    su2kTPow_conjTranspose, neg_neg, Matrix.mul_assoc] at h
  simpa [Matrix.mul_assoc] using h

/-- **Interior `+1` Kirby Blow-Up (Full Matrix Level):** Inserting `+1` between adjacent framings
with `(a + 1, 1, b + 1)` multiplies the surgery matrix by `exp(2π i c_-(k) / 8)`. -/
theorem su2kSurgeryMatrix_kirby_pos {k : ℕ} (hk : 1 ≤ k) (w₁ w₂ : List ℤ) (a b : ℤ) :
    su2kSurgeryMatrix k (w₁ ++ [a + 1, 1, b + 1] ++ w₂) =
      su2kChiralPhase k • su2kSurgeryMatrix k (w₁ ++ [a, b] ++ w₂) := by
  simp only [su2kSurgeryMatrix_append, su2kSurgeryTail_cons, su2kSurgeryTail_nil, Matrix.mul_one]
  have hmid :
      su2kTPow k (a + 1) * su2kS k * (su2kTPow k 1 * su2kS k * (su2kTPow k (b + 1) * su2kS k)) =
      su2kChiralPhase k • (su2kTPow k a * su2kS k * (su2kTPow k b * su2kS k)) := by
    calc su2kTPow k (a + 1) * su2kS k * (su2kTPow k 1 * su2kS k * (su2kTPow k (b + 1) * su2kS k))
        = su2kTPow k (a + 1) * (su2kS k * su2kTPow k 1 * su2kS k) * su2kTPow k (b + 1) * su2kS k := by
            simp [Matrix.mul_assoc]
      _ = su2kTPow k (a + 1) * (su2kChiralPhase k • (su2kTPow k (-1) * su2kS k * su2kTPow k (-1))) *
            su2kTPow k (b + 1) * su2kS k := by rw [su2k_ST_pos_S hk]
      _ = su2kChiralPhase k •
            ((su2kTPow k (a + 1) * su2kTPow k (-1)) * su2kS k *
              (su2kTPow k (-1) * su2kTPow k (b + 1)) * su2kS k) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = su2kChiralPhase k • (su2kTPow k a * su2kS k * (su2kTPow k b * su2kS k)) := by
            rw [← su2kTPow_add, ← su2kTPow_add, show a + 1 + -1 = a by ring,
              show -1 + (b + 1) = b by ring]; simp [Matrix.mul_assoc]
  rw [hmid]; simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- **Interior `-1` Kirby Blow-Up (Full Matrix Level):** Inserting `-1` between adjacent framings
with `(a - 1, -1, b - 1)` multiplies the surgery matrix by `exp(-2π i c_-(k) / 8)`. -/
theorem su2kSurgeryMatrix_kirby_neg {k : ℕ} (hk : 1 ≤ k) (w₁ w₂ : List ℤ) (a b : ℤ) :
    su2kSurgeryMatrix k (w₁ ++ [a - 1, -1, b - 1] ++ w₂) =
      star (su2kChiralPhase k) • su2kSurgeryMatrix k (w₁ ++ [a, b] ++ w₂) := by
  have hpos := su2kSurgeryMatrix_kirby_pos hk (w₁.map (-·)) (w₂.map (-·)) (-a) (-b)
  ext i j
  have hL : su2kSurgeryMatrix k (w₁ ++ [a - 1, -1, b - 1] ++ w₂) i j =
      star (su2kSurgeryMatrix k ((w₁.map (-·)) ++ [-a + 1, 1, -b + 1] ++ (w₂.map (-·))) i j) := by
    have hmap : ((w₁.map (-·)) ++ [-a + 1, 1, -b + 1] ++ (w₂.map (-·))).map (-·) =
        w₁ ++ [a - 1, -1, b - 1] ++ w₂ := by
      simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def,
        neg_neg, neg_add, sub_eq_add_neg]; simp
    rw [← hmap]; unfold su2kSurgeryMatrix
    rw [star_matrix_mul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ => by rw [su2kS_star_eq, su2kSurgeryTail_map_neg]
  have hR : su2kSurgeryMatrix k (w₁ ++ [a, b] ++ w₂) i j =
      star (su2kSurgeryMatrix k ((w₁.map (-·)) ++ [-a, -b] ++ (w₂.map (-·))) i j) := by
    have hmap : ((w₁.map (-·)) ++ [-a, -b] ++ (w₂.map (-·))).map (-·) = w₁ ++ [a, b] ++ w₂ := by
      simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def,
        neg_neg]; simp
    rw [← hmap]; unfold su2kSurgeryMatrix
    rw [star_matrix_mul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ => by rw [su2kS_star_eq, su2kSurgeryTail_map_neg]
  rw [hL, hpos, Matrix.smul_apply, smul_eq_mul, star_mul', ← hR, Matrix.smul_apply, smul_eq_mul]

/-- **Interior `±1` Kirby Blow-Up Invariance for `wrtSU2`:** Framing phase `exp(±2π i c_-(k) / 8)`
and exact framing-independent modulus invariance. -/
theorem wrtSU2_kirby_pos {k : ℕ} (hk : 1 ≤ k) (w₁ w₂ : List ℤ) (a b : ℤ) :
    wrtSU2 k (w₁ ++ [a + 1, 1, b + 1] ++ w₂) = su2kChiralPhase k * wrtSU2 k (w₁ ++ [a, b] ++ w₂) := by
  unfold wrtSU2; rw [su2kSurgeryMatrix_kirby_pos hk]; simp
theorem wrtSU2_kirby_neg {k : ℕ} (hk : 1 ≤ k) (w₁ w₂ : List ℤ) (a b : ℤ) :
    wrtSU2 k (w₁ ++ [a - 1, -1, b - 1] ++ w₂) =
      star (su2kChiralPhase k) * wrtSU2 k (w₁ ++ [a, b] ++ w₂) := by
  unfold wrtSU2; rw [su2kSurgeryMatrix_kirby_neg hk]; simp
theorem wrtSU2_kirby_pos_norm {k : ℕ} (hk : 1 ≤ k) (w₁ w₂ : List ℤ) (a b : ℤ) :
    ‖wrtSU2 k (w₁ ++ [a + 1, 1, b + 1] ++ w₂)‖ = ‖wrtSU2 k (w₁ ++ [a, b] ++ w₂)‖ := by
  rw [wrtSU2_kirby_pos hk, norm_mul, su2kChiralPhase_norm, one_mul]
theorem wrtSU2_kirby_neg_norm {k : ℕ} (hk : 1 ≤ k) (w₁ w₂ : List ℤ) (a b : ℤ) :
    ‖wrtSU2 k (w₁ ++ [a - 1, -1, b - 1] ++ w₂)‖ = ‖wrtSU2 k (w₁ ++ [a, b] ++ w₂)‖ := by
  rw [wrtSU2_kirby_neg hk, norm_mul, norm_star, su2kChiralPhase_norm, one_mul]

/-- **Left-Endpoint `±1` Kirby Blow-Up:** Blowing up at the start of a plumbing chain. -/
theorem wrtSU2_kirby_left_pos {k : ℕ} (hk : 1 ≤ k) (b : ℤ) (w : List ℤ) :
    wrtSU2 k (1 :: (b + 1) :: w) = su2kChiralPhase k * wrtSU2 k (b :: w) := by
  unfold wrtSU2 su2kSurgeryMatrix; simp only [su2kSurgeryTail_cons]
  have hM : su2kS k * (su2kTPow k 1 * su2kS k * (su2kTPow k (b + 1) * su2kS k * su2kSurgeryTail k w)) =
      su2kChiralPhase k • (su2kTPow k (-1) * (su2kS k * (su2kTPow k b * su2kS k * su2kSurgeryTail k w))) := by
    calc _ = (su2kS k * su2kTPow k 1 * su2kS k) * su2kTPow k (b + 1) * su2kS k * su2kSurgeryTail k w := by
            simp [Matrix.mul_assoc]
      _ = (su2kChiralPhase k • (su2kTPow k (-1) * su2kS k * su2kTPow k (-1))) *
            su2kTPow k (b + 1) * su2kS k * su2kSurgeryTail k w := by rw [su2k_ST_pos_S hk]
      _ = su2kChiralPhase k •
            (su2kTPow k (-1) * (su2kS k * ((su2kTPow k (-1) * su2kTPow k (b + 1)) * su2kS k * su2kSurgeryTail k w))) := by
            simp only [Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by rw [← su2kTPow_add, show -1 + (b + 1) = b by ring]
  rw [hM, Matrix.smul_apply, smul_eq_mul, su2kTPow_mul_zero_row]

theorem wrtSU2_kirby_left_neg {k : ℕ} (hk : 1 ≤ k) (b : ℤ) (w : List ℤ) :
    wrtSU2 k ((-1) :: (b - 1) :: w) = star (su2kChiralPhase k) * wrtSU2 k (b :: w) := by
  have hmap1 : (1 :: (-b + 1) :: w.map (-·)).map (-·) = (-1) :: (b - 1) :: w := by
    simp only [List.map_cons, List.map_map, Function.comp_def, neg_neg, List.map_id']; congr 2; ring
  have hmap2 : ((-b) :: w.map (-·)).map (-·) = b :: w := by
    simp only [List.map_cons, List.map_map, Function.comp_def, neg_neg, List.map_id']
  rw [← hmap1, ← hmap2, wrtSU2_orientation_reversal, wrtSU2_orientation_reversal,
    wrtSU2_kirby_left_pos hk (-b) (w.map (-·)), star_mul']

/-- **Right-Endpoint `±1` Kirby Blow-Up:** Blowing up at the end of a plumbing chain. -/
theorem wrtSU2_kirby_right_pos {k : ℕ} (hk : 1 ≤ k) (w : List ℤ) (a : ℤ) :
    wrtSU2 k (w ++ [a + 1, 1]) = su2kChiralPhase k * wrtSU2 k (w ++ [a]) := by
  unfold wrtSU2
  simp only [su2kSurgeryMatrix_append, su2kSurgeryTail_cons, su2kSurgeryTail_nil, Matrix.mul_one]
  have hM : su2kSurgeryMatrix k w * (su2kTPow k (a + 1) * su2kS k * (su2kTPow k 1 * su2kS k)) =
      su2kChiralPhase k • ((su2kSurgeryMatrix k w * (su2kTPow k a * su2kS k)) * su2kTPow k (-1)) := by
    calc _ = su2kSurgeryMatrix k w * su2kTPow k (a + 1) * (su2kS k * su2kTPow k 1 * su2kS k) := by
            simp [Matrix.mul_assoc]
      _ = su2kSurgeryMatrix k w * su2kTPow k (a + 1) *
            (su2kChiralPhase k • (su2kTPow k (-1) * su2kS k * su2kTPow k (-1))) := by rw [su2k_ST_pos_S hk]
      _ = su2kChiralPhase k •
            ((su2kSurgeryMatrix k w * ((su2kTPow k (a + 1) * su2kTPow k (-1)) * su2kS k)) * su2kTPow k (-1)) := by
            simp only [Matrix.mul_smul, Matrix.mul_assoc]
      _ = _ := by rw [← su2kTPow_add, show a + 1 + -1 = a by ring]
  rw [hM, Matrix.smul_apply, smul_eq_mul, mul_su2kTPow_zero_col]

theorem wrtSU2_kirby_right_neg {k : ℕ} (hk : 1 ≤ k) (w : List ℤ) (a : ℤ) :
    wrtSU2 k (w ++ [a - 1, -1]) = star (su2kChiralPhase k) * wrtSU2 k (w ++ [a]) := by
  have hmap1 : (w.map (-·) ++ [-a + 1, 1]).map (-·) = w ++ [a - 1, -1] := by
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def,
      neg_neg, List.map_id']; congr 2; ring
  have hmap2 : (w.map (-·) ++ [-a]).map (-·) = w ++ [a] := by
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def,
      neg_neg, List.map_id']
  rw [← hmap1, ← hmap2, wrtSU2_orientation_reversal, wrtSU2_orientation_reversal,
    wrtSU2_kirby_right_pos hk (w.map (-·)) (-a), star_mul']

/-! ### 3. Exact 3-Manifold Benchmarks (`S³`, `S¹ × S²`, & `Σ_g × S¹` Verlinde Dimensions) -/

/-- `SU(2)_k` WRT invariant of the 3-sphere `S³` (canonical framing `a = []`). -/
noncomputable def wrtSU2_S3 (k : ℕ) : ℂ := wrtSU2 k []

/-- `SU(2)_k` WRT invariant of `S¹ × S²` (`0`-surgery on the unknot, `a = [0]`). -/
noncomputable def wrtSU2_S1xS2 (k : ℕ) : ℂ := wrtSU2 k [0]

theorem wrtSU2_S3_eq (k : ℕ) : wrtSU2_S3 k = su2kS k 0 0 := by
  simp [wrtSU2_S3, wrtSU2, su2kSurgeryMatrix_nil]

theorem wrtSU2_S3_formula (k : ℕ) :
    wrtSU2_S3 k =
      ((Real.sqrt (2 / ((k : ℝ) + 2)) * Real.sin (Real.pi / ((k : ℝ) + 2)) : ℝ) : ℂ) := by
  rw [wrtSU2_S3_eq]
  simp [su2kS, Matrix.of_apply]

theorem wrtSU2_S3_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < Real.sqrt (2 / ((k : ℝ) + 2)) * Real.sin (Real.pi / ((k : ℝ) + 2)) ∧
    0 < (wrtSU2_S3 k).re ∧ (wrtSU2_S3 k).im = 0 := by
  have hpos : 0 < Real.sqrt (2 / ((k : ℝ) + 2)) * Real.sin (Real.pi / ((k : ℝ) + 2)) :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (sin_su2k_zero_pos hk)
  refine ⟨hpos, ?_, ?_⟩
  · rw [wrtSU2_S3_formula, Complex.ofReal_re]; exact hpos
  · rw [wrtSU2_S3_formula, Complex.ofReal_im]

/-- **Special Case `L(±1; 1) ≅ S³`:** `±1`-surgery on the unknot gives `S³` up to the exact
2+1D gravitational framing anomaly `exp(±2π i c_-(k) / 8)`. -/
theorem wrtSU2_lens_one_pos {k : ℕ} (hk : 1 ≤ k) :
    wrtSU2 k [1] = su2kChiralPhase k * wrtSU2_S3 k := by
  unfold wrtSU2
  rw [su2kSurgeryMatrix_singleton, su2k_ST_pos_S hk, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_assoc, su2kTPow_mul_zero_row, mul_su2kTPow_zero_col, wrtSU2_S3_eq]

theorem wrtSU2_lens_one_neg {k : ℕ} (hk : 1 ≤ k) :
    wrtSU2 k [-1] = star (su2kChiralPhase k) * wrtSU2_S3 k := by
  unfold wrtSU2
  rw [su2kSurgeryMatrix_singleton, su2k_ST_neg_S hk, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_assoc, su2kTPow_mul_zero_row, mul_su2kTPow_zero_col, wrtSU2_S3_eq]

theorem wrtSU2_lens_one_pos_norm {k : ℕ} (hk : 1 ≤ k) : ‖wrtSU2 k [1]‖ = ‖wrtSU2_S3 k‖ := by
  rw [wrtSU2_lens_one_pos hk, norm_mul, su2kChiralPhase_norm, one_mul]

theorem wrtSU2_lens_one_neg_norm {k : ℕ} (hk : 1 ≤ k) : ‖wrtSU2 k [-1]‖ = ‖wrtSU2_S3 k‖ := by
  rw [wrtSU2_lens_one_neg hk, norm_mul, norm_star, su2kChiralPhase_norm, one_mul]

/-- **Exact `S¹ × S²` Benchmark:** `wrtSU2_S1xS2 k = (S_k * S_k)_{0,0} = 1` for every `k ≥ 1`. -/
theorem wrtSU2_S1xS2_eq {k : ℕ} (hk : 1 ≤ k) : wrtSU2_S1xS2 k = 1 := by
  unfold wrtSU2_S1xS2 wrtSU2
  rw [su2kSurgeryMatrix_singleton, su2kTPow_zero, Matrix.mul_one, su2kS_sq hk]
  simp

/-- Verlinde conformal-block dimension `Z_{SU(2)_k}(Σ_g × S¹) = ∑_j S_{0,j}^{2 - 2g}` on a
genus-`g` surface `Σ_g`. -/
noncomputable def verlindeDimSU2 (k g : ℕ) : ℂ :=
  ∑ j : Fin (k + 1), (su2kS k 0 j) ^ (2 - 2 * (g : ℤ))

/-- **Genus `g = 0` (`S² × S¹`):** `verlindeDimSU2 k 0 = 1` for all `k ≥ 1`. -/
theorem verlindeDimSU2_zero {k : ℕ} (hk : 1 ≤ k) : verlindeDimSU2 k 0 = 1 := by
  unfold verlindeDimSU2
  have hsq := congrFun (congrFun (su2kS_sq hk) 0) 0
  simp only [Matrix.mul_apply, Matrix.one_apply_eq] at hsq
  calc ∑ j : Fin (k + 1), (su2kS k 0 j) ^ (2 - 2 * ((0 : ℕ) : ℤ))
      = ∑ j : Fin (k + 1), su2kS k 0 j * su2kS k j 0 :=
        Finset.sum_congr rfl fun j _ => by
          have hsym : su2kS k j 0 = su2kS k 0 j := by
            simpa [Matrix.transpose_apply] using congrFun (congrFun (su2kS_symm k) 0) j
          rw [hsym]; norm_num; ring
    _ = 1 := hsq

/-- **Genus `g = 1` (`T³`):** `verlindeDimSU2 k 1 = k + 1` (number of integrable primaries). -/
theorem verlindeDimSU2_one (k : ℕ) : verlindeDimSU2 k 1 = ((k + 1 : ℕ) : ℂ) := by
  unfold verlindeDimSU2; simp

private lemma card_simplex3 (k : ℕ) :
    ((Finset.range (k + 1) ×ˢ (Finset.range (k + 1) ×ˢ Finset.range (k + 1))).filter
      fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2 ≤ k).card * 6 =
    (k + 1) * (k + 2) * (k + 3) := by
  let S : ℕ → Finset (ℕ × ℕ × ℕ) := fun n =>
    (Finset.range (n + 1) ×ˢ (Finset.range (n + 1) ×ˢ Finset.range (n + 1))).filter
      fun p => p.1 + p.2.1 + p.2.2 ≤ n
  change (S k).card * 6 = (k + 1) * (k + 2) * (k + 3)
  have hpair : ∀ n : ℕ,
      ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
        fun q : ℕ × ℕ => q.1 + q.2 ≤ n).card * 2 = (n + 1) * (n + 2) := by
    intro n
    induction n with
    | zero => decide
    | succ m ihm =>
      let A := (Finset.range (m + 2) ×ˢ Finset.range (m + 2)).filter fun q : ℕ × ℕ => q.1 + q.2 ≤ m + 1
      let B := (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter fun q : ℕ × ℕ => q.1 + q.2 ≤ m
      let C := (Finset.range (m + 2) ×ˢ Finset.range (m + 2)).filter fun q : ℕ × ℕ => q.1 + q.2 = m + 1
      have hdisj : Disjoint B C := Finset.disjoint_left.mpr fun q h1 h2 => by
        simp only [B, C, Finset.mem_filter] at h1 h2; omega
      have hunion : A = B ∪ C := by
        ext ⟨x, y⟩; simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range]; omega
      have hCcard : C.card = m + 2 := by
        have heq : C.card = (Finset.range (m + 2)).card := by
          refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
          · intro q hq; simp only [C, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq; exact Finset.mem_range.mpr hq.1.1
          · intro q₁ h₁ q₂ h₂ h
            simp only [C, Finset.mem_filter] at h₁ h₂
            exact Prod.ext h (by omega)
          · intro x hx; simp only [Finset.mem_range] at hx
            exact ⟨(x, m + 1 - x), by simp only [C, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega, rfl⟩
        simpa using heq
      have hA : A.card = B.card + C.card := by rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hB : B.card * 2 = (m + 1) * (m + 2) := ihm
      change A.card * 2 = (m + 1 + 1) * (m + 1 + 2)
      nlinarith [hB, hA, hCcard]
  induction k with
  | zero => decide
  | succ m ih =>
    let E := (Finset.range (m + 2) ×ˢ (Finset.range (m + 2) ×ˢ Finset.range (m + 2))).filter
      fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2 = m + 1
    have hdisj : Disjoint (S m) E := Finset.disjoint_left.mpr fun p h1 h2 => by
      simp only [S, E, Finset.mem_filter] at h1 h2; omega
    have hunion : S (m + 1) = S m ∪ E := by
      ext ⟨x, y, z⟩
      simp only [S, E, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    have hEcard : E.card =
        ((Finset.range (m + 2) ×ˢ Finset.range (m + 2)).filter fun q : ℕ × ℕ => q.1 + q.2 ≤ m + 1).card := by
      refine Finset.card_bij (fun p _ => (p.1, p.2.1)) ?_ ?_ ?_
      · intro p hp
        simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢; omega
      · intro ⟨x₁, y₁, z₁⟩ h₁ ⟨x₂, y₂, z₂⟩ h₂ h
        simp only [E, Finset.mem_filter] at h₁ h₂
        simp only [Prod.mk.injEq] at h ⊢; omega
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        refine ⟨(q.1, q.2, m + 1 - q.1 - q.2), ?_, rfl⟩
        simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    have hScard : (S (m + 1)).card = (S m).card + E.card := by
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hp := hpair (m + 1)
    nlinarith [ih, hScard, hEcard, hp]

/-- **Genus `g = 2` Verlinde Trace Identity:** `verlindeDimSU2 k 2` equals the number of admissible
`SU(2)_k` fusion triples `∑_{a,b,c} N^{(k)}_{a,b,c}`. -/
theorem verlindeDimSU2_two_eq_sum_fusion {k : ℕ} (hk : 1 ≤ k) :
    verlindeDimSU2 k 2 =
      ((∑ a : Fin (k + 1), ∑ b : Fin (k + 1), ∑ c : Fin (k + 1), su2kFusion k a b c : ℕ) : ℂ) := by
  have hsq_sum : ∀ m n : Fin (k + 1),
      ∑ a : Fin (k + 1), su2kS k a m * su2kS k a n = if m = n then 1 else 0 := fun m n => by
    have h := congrFun (congrFun (su2kS_sq hk) m) n
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hsym : su2kS k a m = su2kS k m a := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun (su2kS_symm k) m) a
    rw [hsym]
  have hNsq : ∀ a b c : Fin (k + 1),
      (su2kFusion k a b c : ℂ) = (su2kFusion k a b c : ℂ) * (su2kFusion k a b c : ℂ) := fun a b c => by
    unfold su2kFusion; split_ifs <;> simp
  have hRHS :
      ((∑ a : Fin (k + 1), ∑ b : Fin (k + 1), ∑ c : Fin (k + 1), su2kFusion k a b c : ℕ) : ℂ) =
      ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), ∑ c : Fin (k + 1),
        (∑ m : Fin (k + 1), su2kS k a m * su2kS k b m * su2kS k c m / su2kS k 0 m) *
        (∑ n : Fin (k + 1), su2kS k a n * su2kS k b n * su2kS k c n / su2kS k 0 n) := by
    push_cast
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    rw [hNsq a b c, su2k_verlinde_eq_fusion hk a b c]
  rw [hRHS]
  have hexpand : ∀ a b c : Fin (k + 1),
      (∑ m : Fin (k + 1), su2kS k a m * su2kS k b m * su2kS k c m / su2kS k 0 m) *
      (∑ n : Fin (k + 1), su2kS k a n * su2kS k b n * su2kS k c n / su2kS k 0 n) =
      ∑ m : Fin (k + 1), ∑ n : Fin (k + 1),
        (su2kS k 0 m * su2kS k 0 n)⁻¹ *
        ((su2kS k a m * su2kS k a n) * (su2kS k b m * su2kS k b n) * (su2kS k c m * su2kS k c n)) := by
    intro a b c
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring
  simp_rw [hexpand]
  calc verlindeDimSU2 k 2
      = ∑ m : Fin (k + 1), (su2kS k 0 m * su2kS k 0 m)⁻¹ := by
          unfold verlindeDimSU2
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [show (2 - 2 * ((2 : ℕ) : ℤ)) = (-2 : ℤ) by norm_num, zpow_neg, zpow_two]
    _ = ∑ m : Fin (k + 1), ∑ n : Fin (k + 1),
          (su2kS k 0 m * su2kS k 0 n)⁻¹ *
          ((if m = n then (1 : ℂ) else 0) * (if m = n then 1 else 0) * (if m = n then 1 else 0)) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_eq_single m (fun n _ hne => by simp [Ne.symm hne]) (by simp)]
          simp
    _ = ∑ m : Fin (k + 1), ∑ n : Fin (k + 1),
          (su2kS k 0 m * su2kS k 0 n)⁻¹ *
          ((∑ a : Fin (k + 1), su2kS k a m * su2kS k a n) *
           (∑ b : Fin (k + 1), su2kS k b m * su2kS k b n) *
           (∑ c : Fin (k + 1), su2kS k c m * su2kS k c n)) := by
          simp_rw [hsq_sum]
    _ = ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), ∑ c : Fin (k + 1),
          ∑ m : Fin (k + 1), ∑ n : Fin (k + 1),
            (su2kS k 0 m * su2kS k 0 n)⁻¹ *
            ((su2kS k a m * su2kS k a n) * (su2kS k b m * su2kS k b n) * (su2kS k c m * su2kS k c n)) := by
          have h1 : ∀ m n : Fin (k + 1),
              (su2kS k 0 m * su2kS k 0 n)⁻¹ *
              ((∑ a : Fin (k + 1), su2kS k a m * su2kS k a n) *
               (∑ b : Fin (k + 1), su2kS k b m * su2kS k b n) *
               (∑ c : Fin (k + 1), su2kS k c m * su2kS k c n)) =
              ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), ∑ c : Fin (k + 1),
                (su2kS k 0 m * su2kS k 0 n)⁻¹ *
                ((su2kS k a m * su2kS k a n) * (su2kS k b m * su2kS k b n) * (su2kS k c m * su2kS k c n)) := by
            intro m n
            rw [Finset.sum_mul_sum]
            simp_rw [Finset.sum_mul, Finset.mul_sum]
          simp_rw [h1]
          let F : Fin (k + 1) → Fin (k + 1) → Fin (k + 1) → Fin (k + 1) → Fin (k + 1) → ℂ :=
            fun m n a b c => (su2kS k 0 m * su2kS k 0 n)⁻¹ *
              ((su2kS k a m * su2kS k a n) * (su2kS k b m * su2kS k b n) * (su2kS k c m * su2kS k c n))
          change ∑ m, ∑ n, ∑ a, ∑ b, ∑ c, F m n a b c = ∑ a, ∑ b, ∑ c, ∑ m, ∑ n, F m n a b c
          have hswap1 : ∀ f : Fin (k + 1) → Fin (k + 1) → Fin (k + 1) → Fin (k + 1) → ℂ,
              ∑ n, ∑ a, ∑ b, ∑ c, f n a b c = ∑ a, ∑ b, ∑ c, ∑ n, f n a b c := fun f => by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
          calc ∑ m, ∑ n, ∑ a, ∑ b, ∑ c, F m n a b c
              = ∑ m, ∑ a, ∑ b, ∑ c, ∑ n, F m n a b c :=
                Finset.sum_congr rfl fun m _ => hswap1 (F m)
            _ = ∑ a, ∑ b, ∑ c, ∑ m, ∑ n, F m n a b c :=
                hswap1 (fun m a b c => ∑ n, F m n a b c)

/-- **Exact All-`k` Genus-2 Verlinde Dimension Formula:**
`verlindeDimSU2 k 2 = (k + 1)(k + 2)(k + 3) / 6` for every level `k ≥ 1`. -/
theorem verlindeDimSU2_two {k : ℕ} (hk : 1 ≤ k) :
    verlindeDimSU2 k 2 = (((k + 1) * (k + 2) * (k + 3) : ℕ) : ℂ) / 6 := by
  rw [verlindeDimSU2_two_eq_sum_fusion hk]
  let T : Finset (Fin (k + 1) × Fin (k + 1) × Fin (k + 1)) :=
    Finset.univ.filter fun p =>
      p.1.1 + p.2.1.1 ≥ p.2.2.1 ∧ p.2.1.1 + p.2.2.1 ≥ p.1.1 ∧ p.2.2.1 + p.1.1 ≥ p.2.1.1 ∧
      p.1.1 + p.2.1.1 + p.2.2.1 ≤ 2 * k ∧ Even (p.1.1 + p.2.1.1 + p.2.2.1)
  let S : Finset (ℕ × ℕ × ℕ) :=
    (Finset.range (k + 1) ×ˢ (Finset.range (k + 1) ×ˢ Finset.range (k + 1))).filter
      fun p => p.1 + p.2.1 + p.2.2 ≤ k
  have hsum_card : (∑ a : Fin (k + 1), ∑ b : Fin (k + 1), ∑ c : Fin (k + 1), su2kFusion k a b c) = T.card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [show ∑ p : Fin (k + 1) × Fin (k + 1) × Fin (k + 1),
          (if p.1.1 + p.2.1.1 ≥ p.2.2.1 ∧ p.2.1.1 + p.2.2.1 ≥ p.1.1 ∧ p.2.2.1 + p.1.1 ≥ p.2.1.1 ∧
              p.1.1 + p.2.1.1 + p.2.2.1 ≤ 2 * k ∧ Even (p.1.1 + p.2.1.1 + p.2.2.1)
            then (1 : ℕ) else 0) =
        ∑ a : Fin (k + 1), ∑ q : Fin (k + 1) × Fin (k + 1), su2kFusion k a q.1 q.2 from
      Fintype.sum_prod_type _]
    refine Finset.sum_congr rfl fun a _ => (Fintype.sum_prod_type (fun q : Fin (k + 1) × Fin (k + 1) => su2kFusion k a q.1 q.2)).symm
  have hbij : T.card = S.card := by
    refine Finset.card_bij
      (fun p _ => ((p.1.1 + p.2.1.1 - p.2.2.1) / 2,
                   (p.2.1.1 + p.2.2.1 - p.1.1) / 2,
                   (p.2.2.1 + p.1.1 - p.2.1.1) / 2)) ?_ ?_ ?_
    · intro ⟨a, b, c⟩ hp
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨h1, h2, h3, h4, ⟨u, hu⟩⟩
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    · intro ⟨a₁, b₁, c₁⟩ h₁ ⟨a₂, b₂, c₂⟩ h₂ h
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      rcases h₁ with ⟨_, _, _, _, ⟨u₁, hu₁⟩⟩; rcases h₂ with ⟨_, _, _, _, ⟨u₂, hu₂⟩⟩
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩
    · intro ⟨x, y, z⟩ hs
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hs
      refine ⟨(⟨x + z, by omega⟩, ⟨x + y, by omega⟩, ⟨y + z, by omega⟩), ?_, ?_⟩
      · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, by omega, by omega, by omega, ⟨x + y + z, by omega⟩⟩
      · simp only [Prod.mk.injEq]; omega
  have hnat : T.card * 6 = (k + 1) * (k + 2) * (k + 3) := by rw [hbij]; exact card_simplex3 k
  rw [hsum_card]
  have hC : ((T.card : ℕ) : ℂ) * 6 = (((k + 1) * (k + 2) * (k + 3) : ℕ) : ℂ) := by exact_mod_cast hnat
  linear_combination hC / 6

/-- Explicit genus-2 sanity checks: `Z_{SU(2)_k}(Σ_2 × S¹) = 4, 10, 20` at `k = 1, 2, 3`. -/
theorem verlindeDimSU2_two_benchmarks :
    verlindeDimSU2 1 2 = 4 ∧ verlindeDimSU2 2 2 = 10 ∧ verlindeDimSU2 3 2 = 20 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [verlindeDimSU2_two (by omega)] <;> norm_num

end EverythingIsALie.Gauge.WRTSurgery
