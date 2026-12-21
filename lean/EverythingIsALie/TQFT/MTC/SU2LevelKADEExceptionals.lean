/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.TQFT.MTC.SU2LevelKADEInvariants

/-!
# Cappelli–Itzykson–Zuber Exceptional Modular Invariants (`E₆`, `E₇`, `E₈`)

Proves physical modular invariance and pairwise distinctness from the `A` and `D` series for all
three exceptional Cappelli–Itzykson–Zuber (1987) invariants of `SU(2)_k`:

1. **`E₆` (`k = 10`, `h∨ = 12`):** `Z_{E₆} = |χ₀ + χ₆|² + |χ₃ + χ₇|² + |χ₄ + χ₁₀|²`,
   proved via its rank-3 symmetric outer-product action under `su2kSin 10`, and distinct from
   `cizA 10` (`A₁₁`) and `cizDOdd 2` (`D₇`).
2. **`E₇` (`k = 16`, `h∨ = 18`):**
   `Z_{E₇} = |χ₀ + χ₁₆|² + |χ₄ + χ₁₂|² + |χ₆ + χ₁₀|² + |χ₈|² + (χ₂ + χ₁₄) χ̄₈ + χ₈ (χ̄₂ + χ̄₁₄)`,
   proved via the rank-1 eigenvector relation `cizE7 = cizDEven 4 - w wᵀ` with
   `su2kSin 16 *ᵥ w = 3 • w`, and distinct from `cizA 16` (`A₁₇`) and `cizDEven 4` (`D₁₀`).
3. **`E₈` (`k = 28`, `h∨ = 30`):**
   `Z_{E₈} = |χ₀ + χ₁₀ + χ₁₈ + χ₂₈|² + |χ₆ + χ₁₂ + χ₁₆ + χ₂₂|²`,
   proved via its rank-2 symmetric outer-product action under `su2kSin 28`, and distinct from
   `cizA 28` (`A₂₉`) and `cizDEven 7` (`D₁₆`).
-/

namespace EverythingIsALie.TQFT.SU2LevelK

open scoped Matrix BigOperators

/-! ### 1. Trigonometric Reduction Helpers -/

private lemma sin_add_sin_eq (x y : ℝ) :
    Real.sin x + Real.sin y = 2 * Real.sin ((x + y) / 2) * Real.cos ((y - x) / 2) := by
  have h1 : Real.sin x = Real.sin ((x + y) / 2 - (y - x) / 2) := by congr 1; ring
  have h2 : Real.sin y = Real.sin ((x + y) / 2 + (y - x) / 2) := by congr 1; ring
  rw [h1, h2, Real.sin_sub, Real.sin_add]; ring

private lemma sin_div_two_of_even {n : ℕ} (hn : Even n) :
    Real.sin (Real.pi * (n : ℝ) / 2) = 0 := by
  rcases hn with ⟨m, rfl⟩
  rw [show Real.pi * ((m + m : ℕ) : ℝ) / 2 = (m : ℕ) * Real.pi by push_cast; ring]
  exact Real.sin_nat_mul_pi m

private lemma cos_div_six_of_odd_three_dvd {n : ℕ} (hodd : Odd n) (h3 : 3 ∣ n) :
    Real.cos (Real.pi * (n : ℝ) / 6) = 0 := by
  rcases hodd with ⟨u, hu⟩
  rcases h3 with ⟨v, hv⟩
  have hv_odd : Odd v := by
    by_contra h
    rcases Nat.not_odd_iff_even.mp h with ⟨w, hw⟩
    omega
  rcases hv_odd with ⟨m, hm⟩
  have hn : n = 6 * m + 3 := by omega
  rw [hn, show Real.pi * ((6 * m + 3 : ℕ) : ℝ) / 6 = Real.pi / 2 + (m : ℕ) * Real.pi by
    push_cast; ring, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]

/-! ### 2. Exceptional `E₆` Modular Invariant at Level `k = 10` -/

/-- The exceptional `E₆` modular invariant at level `k = 10`:
`Z_{E₆} = |χ₀ + χ₆|² + |χ₃ + χ₇|² + |χ₄ + χ₁₀|²`. -/
def cizE6 : Matrix (Fin 11) (Fin 11) ℕ :=
  Matrix.of fun a b =>
    (if (a.1 = 0 ∨ a.1 = 6) ∧ (b.1 = 0 ∨ b.1 = 6) then 1 else 0) +
    (if (a.1 = 3 ∨ a.1 = 7) ∧ (b.1 = 3 ∨ b.1 = 7) then 1 else 0) +
    (if (a.1 = 4 ∨ a.1 = 10) ∧ (b.1 = 4 ∨ b.1 = 10) then 1 else 0)

private def e6Vec (i : Fin 3) (a : Fin 11) : ℝ :=
  match i with
  | ⟨0, _⟩ => if a.1 = 0 ∨ a.1 = 6 then 1 else 0
  | ⟨1, _⟩ => if a.1 = 3 ∨ a.1 = 7 then 1 else 0
  | ⟨2, _⟩ => if a.1 = 4 ∨ a.1 = 10 then 1 else 0

private noncomputable def e6Mat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 | 0, 2 | 2, 0 | 2, 2 => Real.sqrt 3 * Real.sqrt 2 / 2
    | 0, 1 | 1, 0 => Real.sqrt 3
    | 1, 2 | 2, 1 => -Real.sqrt 3
    | _, _ => 0

theorem cizE6_ne_A : cizE6 ≠ cizA 10 := by
  intro h; have h0 := congrFun (congrFun h 0) ⟨6, by omega⟩; norm_num [cizE6, cizA] at h0

theorem cizE6_ne_DOdd : cizE6 ≠ cizDOdd 2 := by
  intro h; have h0 := congrFun (congrFun h 0) ⟨6, by omega⟩; norm_num [cizE6, cizDOdd] at h0

private lemma e6_sum_pair (a p q : Fin 11) (hpq : p ≠ q)
    (v : Fin 11 → ℝ) (hv : ∀ c : Fin 11, v c = if c = p ∨ c = q then 1 else 0) :
    ∑ c : Fin 11, su2kSin 10 a c * v c = su2kSin 10 a p + su2kSin 10 a q := by
  have hsupp : ∀ c : Fin 11,
      su2kSin 10 a c * v c =
        (if c = p then su2kSin 10 a c else 0) + (if c = q then su2kSin 10 a c else 0) := by
    intro c; rw [hv c]
    by_cases h1 : c = p
    · subst h1; simp [hpq]
    · by_cases h2 : c = q
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp_rw [hsupp]; rw [Finset.sum_add_distrib]; simp

private lemma e6_act0 (a : Fin 11) :
    ∑ c : Fin 11, su2kSin 10 a c * e6Vec 0 c = ∑ j : Fin 3, e6Mat 0 j * e6Vec j a := by
  have hsum : ∑ c : Fin 11, su2kSin 10 a c * e6Vec 0 c =
      2 * Real.sin (Real.pi * ((a.1 : ℝ) + 1) / 3) * Real.cos (Real.pi * ((a.1 : ℝ) + 1) / 4) := by
    rw [e6_sum_pair a 0 6 (by decide) (e6Vec 0) (fun c => by simp only [e6Vec, Fin.ext_iff]; rfl)]
    simp only [su2kSin, Matrix.of_apply, Nat.cast_ofNat]; rw [sin_add_sin_eq]
    rw [show (Real.pi * (((a.1 : ℝ) + 1) * (((0 : Fin 11).1 : ℝ) + 1)) / (10 + 2) +
        Real.pi * (((a.1 : ℝ) + 1) * (((6 : Fin 11).1 : ℝ) + 1)) / (10 + 2)) / 2 =
        Real.pi * ((a.1 : ℝ) + 1) / 3 by norm_num; ring,
      show (Real.pi * (((a.1 : ℝ) + 1) * (((6 : Fin 11).1 : ℝ) + 1)) / (10 + 2) -
        Real.pi * (((a.1 : ℝ) + 1) * (((0 : Fin 11).1 : ℝ) + 1)) / (10 + 2)) / 2 =
        Real.pi * ((a.1 : ℝ) + 1) / 4 by norm_num; ring]
  rw [hsum, Fin.sum_univ_three]
  fin_cases a <;>
    simp only [e6Mat, e6Vec, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  · norm_num [Real.sin_pi_div_three, Real.cos_pi_div_four]; ring
  · rw [show Real.pi * (1 + 1) / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two]; norm_num
  · rw [show Real.pi * (2 + 1) / 3 = Real.pi by ring, Real.sin_pi]; norm_num
  · rw [show Real.pi * (3 + 1) / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three, show Real.pi * (3 + 1) / 4 = Real.pi by ring, Real.cos_pi]
    norm_num; ring
  · rw [show Real.pi * (4 + 1) / 3 = -(Real.pi / 3) + 2 * Real.pi by ring, Real.sin_add_two_pi,
      Real.sin_neg, Real.sin_pi_div_three,
      show Real.pi * (4 + 1) / 4 = Real.pi / 4 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_four]; norm_num; ring
  · rw [show Real.pi * (5 + 1) / 3 = 2 * Real.pi by ring, Real.sin_two_pi]; norm_num
  · rw [show Real.pi * (6 + 1) / 3 = Real.pi / 3 + 2 * Real.pi by ring, Real.sin_add_two_pi,
      Real.sin_pi_div_three,
      show Real.pi * (6 + 1) / 4 = -(Real.pi / 4) + 2 * Real.pi by ring, Real.cos_add_two_pi,
      Real.cos_neg, Real.cos_pi_div_four]; norm_num; ring
  · rw [show Real.pi * (7 + 1) / 3 = (Real.pi - Real.pi / 3) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_pi_sub, Real.sin_pi_div_three,
      show Real.pi * (7 + 1) / 4 = 2 * Real.pi by ring, Real.cos_two_pi]; norm_num; ring
  · rw [show Real.pi * (8 + 1) / 3 = (3 : ℕ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]; norm_num
  · rw [show Real.pi * (9 + 1) / 4 = Real.pi / 2 + 2 * Real.pi by ring, Real.cos_add_two_pi,
      Real.cos_pi_div_two]; norm_num
  · rw [show Real.pi * (10 + 1) / 3 = -(Real.pi / 3) + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_three,
      show Real.pi * (10 + 1) / 4 = (Real.pi - Real.pi / 4) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_pi_sub, Real.cos_pi_div_four]; norm_num; ring

private lemma e6_act1 (a : Fin 11) :
    ∑ c : Fin 11, su2kSin 10 a c * e6Vec 1 c = ∑ j : Fin 3, e6Mat 1 j * e6Vec j a := by
  have hsum : ∑ c : Fin 11, su2kSin 10 a c * e6Vec 1 c =
      2 * Real.sin (Real.pi * ((a.1 : ℝ) + 1) / 2) * Real.cos (Real.pi * ((a.1 : ℝ) + 1) / 6) := by
    rw [e6_sum_pair a 3 7 (by decide) (e6Vec 1) (fun c => by simp only [e6Vec, Fin.ext_iff]; rfl)]
    simp only [su2kSin, Matrix.of_apply, Nat.cast_ofNat]; rw [sin_add_sin_eq]
    rw [show (Real.pi * (((a.1 : ℝ) + 1) * (((3 : Fin 11).1 : ℝ) + 1)) / (10 + 2) +
        Real.pi * (((a.1 : ℝ) + 1) * (((7 : Fin 11).1 : ℝ) + 1)) / (10 + 2)) / 2 =
        Real.pi * ((a.1 : ℝ) + 1) / 2 by norm_num; ring,
      show (Real.pi * (((a.1 : ℝ) + 1) * (((7 : Fin 11).1 : ℝ) + 1)) / (10 + 2) -
        Real.pi * (((a.1 : ℝ) + 1) * (((3 : Fin 11).1 : ℝ) + 1)) / (10 + 2)) / 2 =
        Real.pi * ((a.1 : ℝ) + 1) / 6 by norm_num; ring]
  rw [hsum, Fin.sum_univ_three]
  fin_cases a <;>
    simp only [e6Mat, e6Vec, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  · norm_num [Real.sin_pi_div_two, Real.cos_pi_div_six]; ring
  · rw [show Real.pi * (1 + 1) / 2 = Real.pi by ring, Real.sin_pi]; norm_num
  · rw [show Real.pi * (2 + 1) / 6 = Real.pi / 2 by ring, Real.cos_pi_div_two]; norm_num
  · rw [show Real.pi * (3 + 1) / 2 = 2 * Real.pi by ring, Real.sin_two_pi]; norm_num
  · rw [show Real.pi * (4 + 1) / 2 = Real.pi / 2 + 2 * Real.pi by ring, Real.sin_add_two_pi,
      Real.sin_pi_div_two, show Real.pi * (4 + 1) / 6 = Real.pi - Real.pi / 6 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_six]; norm_num; ring
  · rw [show Real.pi * (5 + 1) / 2 = (3 : ℕ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]; norm_num
  · rw [show Real.pi * (6 + 1) / 2 = -(Real.pi / 2) + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two,
      show Real.pi * (6 + 1) / 6 = Real.pi / 6 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_six]; norm_num; ring
  · rw [show Real.pi * (7 + 1) / 2 = (4 : ℕ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]; norm_num
  · rw [show Real.pi * (8 + 1) / 6 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two]; norm_num
  · rw [show Real.pi * (9 + 1) / 2 = (5 : ℕ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]; norm_num
  · rw [show Real.pi * (10 + 1) / 2 = -(Real.pi / 2) + (3 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two,
      show Real.pi * (10 + 1) / 6 = -(Real.pi / 6) + 2 * Real.pi by ring, Real.cos_add_two_pi,
      Real.cos_neg, Real.cos_pi_div_six]; norm_num; ring

/-- **Exceptional `E₆` Modular Invariant (`k = 10`):** `cizE6` is a physical CIZ modular invariant. -/
theorem isCIZModularInvariant_E6 : IsCIZModularInvariant 10 cizE6 := by
  refine ⟨by decide, ?_, ?_⟩
  · refine comm_su2kS_of_outer_symm cizE6 e6Vec e6Mat ?_ ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [e6Mat]
    · intro a b
      rw [Fin.sum_univ_three]
      simp only [cizE6, Matrix.of_apply, e6Vec, Nat.cast_add]
      split_ifs <;> simp_all
    · intro i a; fin_cases i <;> dsimp
      · exact e6_act0 a
      · exact e6_act1 a
      · have hflip_sum : ∑ c : Fin 11, su2kSin 10 a c * e6Vec 2 c =
            (-1 : ℝ) ^ a.1 * ∑ c : Fin 11, su2kSin 10 a c * e6Vec 0 c := by
          have hbij : ∑ c : Fin 11, su2kSin 10 a c * e6Vec 2 c =
              ∑ c : Fin 11, su2kSin 10 a (su2kFlip 10 c) * e6Vec 2 (su2kFlip 10 c) := by
            refine Finset.sum_bij (fun c _ => su2kFlip 10 c) (fun _ _ => Finset.mem_univ _)
              (fun c₁ _ c₂ _ h => by
                have := congrArg (su2kFlip 10) h; simpa [su2kFlip_involutive] using this)
              (fun c _ => ⟨su2kFlip 10 c, Finset.mem_univ _, su2kFlip_involutive 10 c⟩)
              (fun c _ => by simp [su2kFlip_involutive])
          rw [hbij, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          have hsym1 : su2kSin 10 a (su2kFlip 10 c) = su2kSin 10 (su2kFlip 10 c) a := by
            simpa [Matrix.transpose_apply] using
              congrFun (congrFun (su2kSin_symm 10) (su2kFlip 10 c)) a
          have hsym2 : su2kSin 10 c a = su2kSin 10 a c := by
            simpa [Matrix.transpose_apply] using congrFun (congrFun (su2kSin_symm 10) a) c
          have hv : e6Vec 2 (su2kFlip 10 c) = e6Vec 0 c := by
            simp only [e6Vec, su2kFlip_val]
            have hiff : (10 - c.1 = 4 ∨ 10 - c.1 = 10) ↔ (c.1 = 0 ∨ c.1 = 6) := by omega
            simp [hiff]
          rw [hsym1, su2kSin_flip_left, hsym2, hv]; ring
        have hp0 : (-1 : ℝ) ^ a.1 * e6Vec 0 a = e6Vec 0 a := by
          dsimp [e6Vec]; split_ifs with h
          · rcases h with h | h <;> rw [h] <;> norm_num
          · ring
        have hp1 : (-1 : ℝ) ^ a.1 * e6Vec 1 a = -e6Vec 1 a := by
          dsimp [e6Vec]; split_ifs with h
          · rcases h with h | h <;> rw [h] <;> norm_num
          · ring
        have hp2 : (-1 : ℝ) ^ a.1 * e6Vec 2 a = e6Vec 2 a := by
          dsimp [e6Vec]; split_ifs with h
          · rcases h with h | h <;> rw [h] <;> norm_num
          · ring
        change ∑ c : Fin 11, su2kSin 10 a c * e6Vec 2 c = ∑ j : Fin 3, e6Mat 2 j * e6Vec j a
        rw [hflip_sum, e6_act0 a, Fin.sum_univ_three, Fin.sum_univ_three]
        have hm0 : e6Mat 2 0 = e6Mat 0 0 := rfl
        have hm1 : e6Mat 2 1 = -e6Mat 0 1 := rfl
        have hm2 : e6Mat 2 2 = e6Mat 0 2 := rfl
        rw [hm0, hm1, hm2]
        linear_combination e6Mat 0 0 * hp0 + e6Mat 0 1 * hp1 + e6Mat 0 2 * hp2
  · rw [comm_su2kT_iff_dvd]
    intro a b hne
    simp only [cizE6, Matrix.of_apply] at hne
    by_cases h1 : (a.1 = 0 ∨ a.1 = 6) ∧ (b.1 = 0 ∨ b.1 = 6)
    · rcases h1.1 with ha | ha <;> rcases h1.2 with hb | hb <;> (rw [ha, hb]; omega)
    · by_cases h2 : (a.1 = 3 ∨ a.1 = 7) ∧ (b.1 = 3 ∨ b.1 = 7)
      · rcases h2.1 with ha | ha <;> rcases h2.2 with hb | hb <;> (rw [ha, hb]; omega)
      · by_cases h3 : (a.1 = 4 ∨ a.1 = 10) ∧ (b.1 = 4 ∨ b.1 = 10)
        · rcases h3.1 with ha | ha <;> rcases h3.2 with hb | hb <;> (rw [ha, hb]; omega)
        · rw [if_neg h1, if_neg h2, if_neg h3] at hne; exact absurd rfl hne

/-! ### 3. Exceptional `E₇` Modular Invariant at Level `k = 16` -/

/-- The exceptional `E₇` modular invariant at level `k = 16`:
`Z_{E₇} = |χ₀ + χ₁₆|² + |χ₄ + χ₁₂|² + |χ₆ + χ₁₀|² + |χ₈|² + (χ₂ + χ₁₄) χ̄₈ + χ₈ (χ̄₂ + χ̄₁₄)`. -/
def cizE7 : Matrix (Fin 17) (Fin 17) ℕ :=
  Matrix.of fun a b =>
    (if (a.1 = 0 ∨ a.1 = 16) ∧ (b.1 = 0 ∨ b.1 = 16) then 1 else 0) +
    (if (a.1 = 4 ∨ a.1 = 12) ∧ (b.1 = 4 ∨ b.1 = 12) then 1 else 0) +
    (if (a.1 = 6 ∨ a.1 = 10) ∧ (b.1 = 6 ∨ b.1 = 10) then 1 else 0) +
    (if a.1 = 8 ∧ b.1 = 8 then 1 else 0) +
    (if (a.1 = 2 ∨ a.1 = 14) ∧ b.1 = 8 then 1 else 0) +
    (if a.1 = 8 ∧ (b.1 = 2 ∨ b.1 = 14) then 1 else 0)

private def e7VecZ (a : Fin 17) : ℤ :=
  if a.1 = 2 ∨ a.1 = 14 then 1 else if a.1 = 8 then -1 else 0

private def e7Vec (a : Fin 17) : ℝ := (e7VecZ a : ℝ)

theorem cizE7_ne_A : cizE7 ≠ cizA 16 := by
  intro h; have h0 := congrFun (congrFun h 0) ⟨16, by omega⟩; norm_num [cizE7, cizA] at h0

theorem cizE7_ne_DEven : cizE7 ≠ cizDEven 4 := by
  intro h; have h0 := congrFun (congrFun h ⟨2, by omega⟩) ⟨8, by omega⟩
  norm_num [cizE7, cizDEven] at h0

/-- **Exceptional `E₇` Modular Invariant (`k = 16`):** `cizE7` is a physical CIZ modular invariant,
proved via the rank-1 eigenvector relation `cizE7 = cizDEven 4 - w wᵀ` with `su2kSin 16 *ᵥ w = 3 • w`. -/
theorem isCIZModularInvariant_E7 : IsCIZModularInvariant 16 cizE7 := by
  refine ⟨by decide, ?_, ?_⟩
  · refine comm_su2kS_of_sub_rankOne_eigenvector cizE7 (cizDEven 4) e7Vec 3
      (isCIZModularInvariant_DEven (r := 4) (by omega)).2.1 ?_ ?_
    · intro a b
      have hZ : ∀ x y : Fin 17,
          (cizE7 x y : ℤ) = (cizDEven 4 x y : ℤ) - e7VecZ x * e7VecZ y := by decide
      simpa [e7Vec] using congrArg ((↑) : ℤ → ℝ) (hZ a b)
    · intro a
      have hsum : ∑ c : Fin 17, su2kSin 16 a c * e7Vec c =
          Real.sin (Real.pi * ((a.1 : ℝ) + 1) / 2) *
            (2 * Real.cos (Real.pi * ((a.1 : ℝ) + 1) / 3) - 1) := by
        have h3 : ∑ c : Fin 17, su2kSin 16 a c * e7Vec c =
            su2kSin 16 a 2 + su2kSin 16 a 14 - su2kSin 16 a 8 := by
          have hsupp : ∀ c : Fin 17,
              su2kSin 16 a c * e7Vec c =
                (if c = (2 : Fin 17) then su2kSin 16 a c else 0) +
                (if c = (14 : Fin 17) then su2kSin 16 a c else 0) -
                (if c = (8 : Fin 17) then su2kSin 16 a c else 0) := by
            intro c; unfold e7Vec e7VecZ
            by_cases h2 : c = 2
            · subst h2; simp [show (2 : Fin 17) ≠ 14 by decide, show (2 : Fin 17) ≠ 8 by decide]
            · by_cases h14 : c = 14
              · subst h14; simp [h2, show (14 : Fin 17) ≠ 8 by decide]
              · by_cases h8 : c = 8
                · subst h8; simp [h2, h14]
                · have hn2 : c.1 ≠ 2 := fun h => h2 (Fin.ext h)
                  have hn14 : c.1 ≠ 14 := fun h => h14 (Fin.ext h)
                  have hn8 : c.1 ≠ 8 := fun h => h8 (Fin.ext h)
                  simp [h2, h14, h8, hn2, hn14, hn8]
          simp_rw [hsupp]; rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]; simp
        rw [h3]; simp only [su2kSin, Matrix.of_apply, Nat.cast_ofNat]; rw [sin_add_sin_eq]
        have h1 : (Real.pi * (((a.1 : ℝ) + 1) * (((2 : Fin 17).1 : ℝ) + 1)) / (16 + 2) +
            Real.pi * (((a.1 : ℝ) + 1) * (((14 : Fin 17).1 : ℝ) + 1)) / (16 + 2)) / 2 =
            Real.pi * ((a.1 : ℝ) + 1) / 2 := by norm_num; ring
        have h2 : (Real.pi * (((a.1 : ℝ) + 1) * (((14 : Fin 17).1 : ℝ) + 1)) / (16 + 2) -
            Real.pi * (((a.1 : ℝ) + 1) * (((2 : Fin 17).1 : ℝ) + 1)) / (16 + 2)) / 2 =
            Real.pi * ((a.1 : ℝ) + 1) / 3 := by norm_num; ring
        have h3' : Real.pi * (((a.1 : ℝ) + 1) * (((8 : Fin 17).1 : ℝ) + 1)) / (16 + 2) =
            Real.pi * ((a.1 : ℝ) + 1) / 2 := by norm_num; ring
        rw [h1, h2, h3']; ring
      rw [hsum]
      set n : ℕ := a.1 + 1
      rw [show ((a.1 : ℝ) + 1) = (n : ℝ) by simp [n]]
      have hzero7 : (a.1 ≠ 2 ∧ a.1 ≠ 14 ∧ a.1 ≠ 8) → e7Vec a = 0 := fun hne => by
        unfold e7Vec e7VecZ; simp [hne.1, hne.2.1, hne.2.2]
      by_cases hev : Even n
      · rw [sin_div_two_of_even hev, zero_mul, hzero7 (by rcases hev with ⟨m, hm⟩; omega), mul_zero]
      · by_cases hmod1 : n % 6 = 1
        · have hcos : Real.cos (Real.pi * (n : ℝ) / 3) = 1 / 2 := by
            have hn : n = 6 * (n / 6) + 1 := by omega
            rw [hn, show Real.pi * ((6 * (n / 6) + 1 : ℕ) : ℝ) / 3 =
                Real.pi / 3 + (n / 6 : ℕ) * (2 * Real.pi) by push_cast; ring,
              Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_three]
          rw [hcos, hzero7 (by omega)]; ring
        · by_cases hmod5 : n % 6 = 5
          · have hcos : Real.cos (Real.pi * (n : ℝ) / 3) = 1 / 2 := by
              have hn : n = 6 * (n / 6) + 5 := by omega
              rw [hn, show Real.pi * ((6 * (n / 6) + 5 : ℕ) : ℝ) / 3 =
                  -(Real.pi / 3) + ((n / 6 + 1 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
                Real.cos_add_nat_mul_two_pi, Real.cos_neg, Real.cos_pi_div_three]
            rw [hcos, hzero7 (by omega)]; ring
          · have hcases : a.1 = 2 ∨ a.1 = 8 ∨ a.1 = 14 := by
              have hlt : a.1 < 17 := a.2
              rcases Nat.not_even_iff_odd.mp hev with ⟨u, hu⟩; omega
            rcases hcases with ha | ha | ha
            · have hn : (n : ℝ) = 3 := by exact_mod_cast (show n = 3 by omega)
              rw [hn, show Real.pi * 3 / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
                Real.sin_pi_div_two, show Real.pi * 3 / 3 = Real.pi by ring, Real.cos_pi]
              simp [e7Vec, e7VecZ, ha]; ring
            · have hn : (n : ℝ) = 9 := by exact_mod_cast (show n = 9 by omega)
              rw [hn, show Real.pi * 9 / 2 = Real.pi / 2 + (2 : ℕ) * (2 * Real.pi) by
                  push_cast; ring,
                Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two,
                show Real.pi * 9 / 3 = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi,
                Real.cos_pi]
              simp [e7Vec, e7VecZ, ha]; ring
            · have hn : (n : ℝ) = 15 := by exact_mod_cast (show n = 15 by omega)
              rw [hn, show Real.pi * 15 / 2 = -(Real.pi / 2) + (4 : ℕ) * (2 * Real.pi) by
                  push_cast; ring,
                Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two,
                show Real.pi * 15 / 3 = Real.pi + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
                Real.cos_add_nat_mul_two_pi, Real.cos_pi]
              simp [e7Vec, e7VecZ, ha]; ring
  · rw [comm_su2kT_iff_dvd]
    intro a b hne
    simp only [cizE7, Matrix.of_apply] at hne
    by_cases h1 : (a.1 = 0 ∨ a.1 = 16) ∧ (b.1 = 0 ∨ b.1 = 16)
    · rcases h1.1 with ha | ha <;> rcases h1.2 with hb | hb <;> (rw [ha, hb]; omega)
    · by_cases h2 : (a.1 = 4 ∨ a.1 = 12) ∧ (b.1 = 4 ∨ b.1 = 12)
      · rcases h2.1 with ha | ha <;> rcases h2.2 with hb | hb <;> (rw [ha, hb]; omega)
      · by_cases h3 : (a.1 = 6 ∨ a.1 = 10) ∧ (b.1 = 6 ∨ b.1 = 10)
        · rcases h3.1 with ha | ha <;> rcases h3.2 with hb | hb <;> (rw [ha, hb]; omega)
        · by_cases h4 : a.1 = 8 ∧ b.1 = 8
          · rw [h4.1, h4.2]; omega
          · by_cases h5 : (a.1 = 2 ∨ a.1 = 14) ∧ b.1 = 8
            · rcases h5.1 with ha | ha <;> (rw [ha, h5.2]; omega)
            · by_cases h6 : a.1 = 8 ∧ (b.1 = 2 ∨ b.1 = 14)
              · rcases h6.2 with hb | hb <;> (rw [h6.1, hb]; omega)
              · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6] at hne
                exact absurd rfl hne

/-! ### 4. Exceptional `E₈` Modular Invariant at Level `k = 28` -/

/-- The exceptional `E₈` modular invariant at level `k = 28`:
`Z_{E₈} = |χ₀ + χ₁₀ + χ₁₈ + χ₂₈|² + |χ₆ + χ₁₂ + χ₁₆ + χ₂₂|²`. -/
def cizE8 : Matrix (Fin 29) (Fin 29) ℕ :=
  Matrix.of fun a b =>
    (if (a.1 = 0 ∨ a.1 = 10 ∨ a.1 = 18 ∨ a.1 = 28) ∧
        (b.1 = 0 ∨ b.1 = 10 ∨ b.1 = 18 ∨ b.1 = 28) then 1 else 0) +
    (if (a.1 = 6 ∨ a.1 = 12 ∨ a.1 = 16 ∨ a.1 = 22) ∧
        (b.1 = 6 ∨ b.1 = 12 ∨ b.1 = 16 ∨ b.1 = 22) then 1 else 0)

private def e8Vec (i : Fin 2) (a : Fin 29) : ℝ :=
  match i with
  | ⟨0, _⟩ => if a.1 = 0 ∨ a.1 = 10 ∨ a.1 = 18 ∨ a.1 = 28 then 1 else 0
  | ⟨1, _⟩ => if a.1 = 6 ∨ a.1 = 12 ∨ a.1 = 16 ∨ a.1 = 22 then 1 else 0

private noncomputable def e8Mat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => 2 * Real.sqrt 3 * Real.sin (Real.pi / 5)
    | 1, 1 => -(2 * Real.sqrt 3 * Real.sin (Real.pi / 5))
    | _, _ => 2 * Real.sqrt 3 * Real.sin (2 * Real.pi / 5)

theorem cizE8_ne_A : cizE8 ≠ cizA 28 := by
  intro h; have h0 := congrFun (congrFun h 0) ⟨10, by omega⟩; norm_num [cizE8, cizA] at h0

theorem cizE8_ne_DEven : cizE8 ≠ cizDEven 7 := by
  intro h; have h0 := congrFun (congrFun h 0) ⟨10, by omega⟩; norm_num [cizE8, cizDEven] at h0

private lemma su2kSin28_pair_sum (a c : Fin 29) :
    su2kSin 28 a c + su2kSin 28 a (su2kFlip 28 c) =
      if Even a.1 then 2 * su2kSin 28 a c else 0 := by
  have hsym1 : su2kSin 28 a (su2kFlip 28 c) = su2kSin 28 (su2kFlip 28 c) a := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (su2kSin_symm 28) (su2kFlip 28 c)) a
  have hsym2 : su2kSin 28 c a = su2kSin 28 a c := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (su2kSin_symm 28) a) c
  rw [hsym1, su2kSin_flip_left, hsym2]
  by_cases ha : Even a.1
  · rcases ha with ⟨u, hu⟩
    have hpow : (-1 : ℝ) ^ a.1 = 1 := by rw [hu, ← two_mul, pow_mul]; norm_num
    simp [show Even a.1 from ⟨u, hu⟩, hpow]; ring
  · rcases Nat.not_even_iff_odd.mp ha with ⟨u, hu⟩
    have hpow : (-1 : ℝ) ^ a.1 = -1 := by rw [hu, pow_succ, pow_mul]; norm_num
    simp [ha, hpow]

private lemma e8_sum_quad (a p q : Fin 29)
    (hp1 : p ≠ su2kFlip 28 p) (hp2 : p ≠ q) (hp3 : p ≠ su2kFlip 28 q)
    (hq1 : su2kFlip 28 p ≠ q) (hq2 : su2kFlip 28 p ≠ su2kFlip 28 q) (hq3 : q ≠ su2kFlip 28 q)
    (v : Fin 29 → ℝ)
    (hv : ∀ c : Fin 29,
      v c = if c = p ∨ c = q ∨ c = su2kFlip 28 q ∨ c = su2kFlip 28 p then 1 else 0) :
    ∑ c : Fin 29, su2kSin 28 a c * v c =
      if Even a.1 then 2 * (su2kSin 28 a p + su2kSin 28 a q) else 0 := by
  have hsupp : ∀ c : Fin 29,
      su2kSin 28 a c * v c =
        (if c = p then su2kSin 28 a c else 0) +
        (if c = su2kFlip 28 p then su2kSin 28 a c else 0) +
        (if c = q then su2kSin 28 a c else 0) +
        (if c = su2kFlip 28 q then su2kSin 28 a c else 0) := by
    intro c; rw [hv c]
    by_cases h1 : c = p
    · subst h1; simp [hp1, hp2, hp3]
    · by_cases h2 : c = su2kFlip 28 p
      · subst h2; simp [h1, hq1, hq2]
      · by_cases h3 : c = q
        · subst h3; simp [h1, h2, hq3]
        · by_cases h4 : c = su2kFlip 28 q
          · subst h4; simp [h1, h2, h3]
          · simp [h1, h2, h3, h4]
  simp_rw [hsupp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [add_assoc (su2kSin 28 a p + su2kSin 28 a (su2kFlip 28 p)),
    su2kSin28_pair_sum a p, su2kSin28_pair_sum a q]
  by_cases ha : Even a.1
  · simp [ha]; ring
  · simp [ha]

private lemma e8_coprime_eval (n : ℕ) (i : Fin 2)
    (hn : n = 1 ∨ n = 7 ∨ n = 11 ∨ n = 13 ∨ n = 17 ∨ n = 19 ∨ n = 23 ∨ n = 29) :
    4 * Real.sin (Real.pi * (((i.1 : ℝ) + 1) * (n : ℝ)) / 5) *
      Real.cos (Real.pi * (n : ℝ) / 6) =
      if n = 1 ∨ n = 11 ∨ n = 19 ∨ n = 29 then e8Mat i 0 else e8Mat i 1 := by
  have hc7 : Real.cos (Real.pi * 7 / 6) = -(Real.sqrt 3 / 2) := by
    rw [show Real.pi * 7 / 6 = Real.pi / 6 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_six]
  have hc11 : Real.cos (Real.pi * 11 / 6) = Real.sqrt 3 / 2 := by
    rw [show Real.pi * 11 / 6 = -(Real.pi / 6) + 2 * Real.pi by ring, Real.cos_add_two_pi,
      Real.cos_neg, Real.cos_pi_div_six]
  have hc13 : Real.cos (Real.pi * 13 / 6) = Real.sqrt 3 / 2 := by
    rw [show Real.pi * 13 / 6 = Real.pi / 6 + 2 * Real.pi by ring, Real.cos_add_two_pi,
      Real.cos_pi_div_six]
  have hc17 : Real.cos (Real.pi * 17 / 6) = -(Real.sqrt 3 / 2) := by
    rw [show Real.pi * 17 / 6 = (Real.pi - Real.pi / 6) + 2 * Real.pi by ring, Real.cos_add_two_pi,
      Real.cos_pi_sub, Real.cos_pi_div_six]
  have hc19 : Real.cos (Real.pi * 19 / 6) = -(Real.sqrt 3 / 2) := by
    rw [show Real.pi * 19 / 6 = (Real.pi / 6 + Real.pi) + 2 * Real.pi by ring, Real.cos_add_two_pi,
      Real.cos_add_pi, Real.cos_pi_div_six]
  have hc23 : Real.cos (Real.pi * 23 / 6) = Real.sqrt 3 / 2 := by
    rw [show Real.pi * 23 / 6 = -(Real.pi / 6) + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_neg, Real.cos_pi_div_six]
  have hc29 : Real.cos (Real.pi * 29 / 6) = -(Real.sqrt 3 / 2) := by
    rw [show Real.pi * 29 / 6 = (Real.pi - Real.pi / 6) + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub, Real.cos_pi_div_six]
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases i <;> dsimp [e8Mat] <;> norm_num
  · ring
  · rw [show Real.pi * 2 / 5 = 2 * Real.pi / 5 by ring]; ring
  · rw [show Real.pi * 7 / 5 = 2 * Real.pi / 5 + Real.pi by ring, Real.sin_add_pi, hc7]; ring
  · rw [show Real.pi * 14 / 5 = (Real.pi - Real.pi / 5) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_pi_sub, hc7]; ring
  · rw [show Real.pi * 11 / 5 = Real.pi / 5 + 2 * Real.pi by ring, Real.sin_add_two_pi, hc11]; ring
  · rw [show Real.pi * 22 / 5 = 2 * Real.pi / 5 + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi, hc11]; ring
  · rw [show Real.pi * 13 / 5 = (Real.pi - 2 * Real.pi / 5) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_pi_sub, hc13]; ring
  · rw [show Real.pi * 26 / 5 = (Real.pi / 5 + Real.pi) + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, hc13]; ring
  · rw [show Real.pi * 17 / 5 = (2 * Real.pi / 5 + Real.pi) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_pi, hc17]; ring
  · rw [show Real.pi * 34 / 5 = (Real.pi - Real.pi / 5) + (3 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_pi_sub, hc17]; ring
  · rw [show Real.pi * 19 / 5 = -(Real.pi / 5) + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_neg, hc19]; ring
  · rw [show Real.pi * 38 / 5 = -(2 * Real.pi / 5) + (4 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_neg, hc19]; ring
  · rw [show Real.pi * 23 / 5 = (Real.pi - 2 * Real.pi / 5) + (2 : ℕ) * (2 * Real.pi) by
        push_cast; ring, Real.sin_add_nat_mul_two_pi, Real.sin_pi_sub, hc23]; ring
  · rw [show Real.pi * 46 / 5 = (Real.pi / 5 + Real.pi) + (4 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, hc23]; ring
  · rw [show Real.pi * 29 / 5 = -(Real.pi / 5) + (3 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_neg, hc29]; ring
  · rw [show Real.pi * 58 / 5 = -(2 * Real.pi / 5) + (6 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_neg, hc29]; ring

/-- **Exceptional `E₈` Modular Invariant (`k = 28`):** `cizE8` is a physical CIZ modular invariant. -/
theorem isCIZModularInvariant_E8 : IsCIZModularInvariant 28 cizE8 := by
  refine ⟨by decide, ?_, ?_⟩
  · refine comm_su2kS_of_outer_symm cizE8 e8Vec e8Mat ?_ ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [e8Mat]
    · intro a b
      rw [Fin.sum_univ_two]
      simp only [cizE8, Matrix.of_apply, e8Vec, Nat.cast_add]
      split_ifs <;> simp_all
    · have hact_general : ∀ i : Fin 2, ∀ a : Fin 29,
          ∑ c : Fin 29, su2kSin 28 a c * e8Vec i c =
            if Even a.1 then
              4 * Real.sin (Real.pi * (((i.1 : ℝ) + 1) * ((a.1 : ℝ) + 1)) / 5) *
                Real.cos (Real.pi * ((a.1 : ℝ) + 1) / 6)
            else 0 := by
        intro i a; fin_cases i <;> dsimp
        · rw [e8_sum_quad a 0 10 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (e8Vec 0) (fun c => by simp only [e8Vec, Fin.ext_iff, su2kFlip_val]; rfl)]
          by_cases ha : Even a.1
          · simp only [ha, if_true, su2kSin, Matrix.of_apply, Nat.cast_ofNat]; rw [sin_add_sin_eq]
            have h1 : (Real.pi * (((a.1 : ℝ) + 1) * (((0 : Fin 29).1 : ℝ) + 1)) / (28 + 2) +
                Real.pi * (((a.1 : ℝ) + 1) * (((10 : Fin 29).1 : ℝ) + 1)) / (28 + 2)) / 2 =
                Real.pi * (((0 : ℝ) + 1) * ((a.1 : ℝ) + 1)) / 5 := by norm_num; ring
            have h2 : (Real.pi * (((a.1 : ℝ) + 1) * (((10 : Fin 29).1 : ℝ) + 1)) / (28 + 2) -
                Real.pi * (((a.1 : ℝ) + 1) * (((0 : Fin 29).1 : ℝ) + 1)) / (28 + 2)) / 2 =
                Real.pi * ((a.1 : ℝ) + 1) / 6 := by norm_num; ring
            rw [h1, h2]; norm_num; ring
          · simp [ha]
        · rw [e8_sum_quad a 6 16 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (e8Vec 1) (fun c => by
              simp only [e8Vec, Fin.ext_iff, su2kFlip_val]
              have : (c.1 = 6 ∨ c.1 = 12 ∨ c.1 = 16 ∨ c.1 = 22) ↔
                  (c.1 = 6 ∨ c.1 = 16 ∨ c.1 = 12 ∨ c.1 = 22) := by tauto
              simp [this])]
          by_cases ha : Even a.1
          · simp only [ha, if_true, su2kSin, Matrix.of_apply, Nat.cast_ofNat]; rw [sin_add_sin_eq]
            have h1 : (Real.pi * (((a.1 : ℝ) + 1) * (((6 : Fin 29).1 : ℝ) + 1)) / (28 + 2) +
                Real.pi * (((a.1 : ℝ) + 1) * (((16 : Fin 29).1 : ℝ) + 1)) / (28 + 2)) / 2 =
                Real.pi * (((1 : ℝ) + 1) * ((a.1 : ℝ) + 1)) / 5 := by norm_num; ring
            have h2 : (Real.pi * (((a.1 : ℝ) + 1) * (((16 : Fin 29).1 : ℝ) + 1)) / (28 + 2) -
                Real.pi * (((a.1 : ℝ) + 1) * (((6 : Fin 29).1 : ℝ) + 1)) / (28 + 2)) / 2 =
                Real.pi * ((a.1 : ℝ) + 1) / 6 := by norm_num; ring
            rw [h1, h2]; norm_num; ring
          · simp [ha]
      intro i a
      rw [hact_general i a, Fin.sum_univ_two]
      have hzero_vec : (a.1 ≠ 0 ∧ a.1 ≠ 10 ∧ a.1 ≠ 18 ∧ a.1 ≠ 28 ∧
          a.1 ≠ 6 ∧ a.1 ≠ 12 ∧ a.1 ≠ 16 ∧ a.1 ≠ 22) → e8Vec 0 a = 0 ∧ e8Vec 1 a = 0 := fun hne => by
        unfold e8Vec; simp [hne]
      by_cases ha : Even a.1
      · simp only [ha, if_true]
        set n : ℕ := a.1 + 1 with hn_def
        have hodd : Odd n := by rcases ha with ⟨u, hu⟩; exact ⟨u, by omega⟩
        rw [show ((a.1 : ℝ) + 1) = (n : ℝ) by simp [hn_def]]
        by_cases h3 : 3 ∣ n
        · have hv0 := hzero_vec (by rcases h3 with ⟨m, hm⟩; omega)
          rw [cos_div_six_of_odd_three_dvd hodd h3, mul_zero, hv0.1, hv0.2]; ring
        · by_cases h5 : 5 ∣ n
          · have hv0 := hzero_vec (by rcases h5 with ⟨m, hm⟩; omega)
            have hsin0 : Real.sin (Real.pi * (((i.1 : ℝ) + 1) * (n : ℝ)) / 5) = 0 := by
              rcases h5 with ⟨m, hm⟩
              rw [hm, show Real.pi * (((i.1 : ℝ) + 1) * ((5 * m : ℕ) : ℝ)) / 5 =
                  (((i.1 + 1) * m : ℕ) : ℝ) * Real.pi by push_cast; ring]
              exact Real.sin_nat_mul_pi _
            rw [hsin0, mul_zero, zero_mul, hv0.1, hv0.2]; ring
          · have hcop_chk : ∀ m : Fin 29, m.1 % 2 = 0 → (m.1 + 1) % 3 ≠ 0 → (m.1 + 1) % 5 ≠ 0 →
                m.1 + 1 = 1 ∨ m.1 + 1 = 7 ∨ m.1 + 1 = 11 ∨ m.1 + 1 = 13 ∨
                m.1 + 1 = 17 ∨ m.1 + 1 = 19 ∨ m.1 + 1 = 23 ∨ m.1 + 1 = 29 := by decide
            have hcop : n = 1 ∨ n = 7 ∨ n = 11 ∨ n = 13 ∨ n = 17 ∨ n = 19 ∨ n = 23 ∨ n = 29 := by
              rcases ha with ⟨u, hu⟩
              exact hcop_chk a (by omega) (fun h => h3 (Nat.dvd_of_mod_eq_zero h))
                (fun h => h5 (Nat.dvd_of_mod_eq_zero h))
            rw [e8_coprime_eval n i hcop]
            have ha_sub : a.1 = n - 1 := by omega
            unfold e8Vec; rw [ha_sub]
            rcases hcop with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
      · simp only [ha, if_false]
        have hv0 := hzero_vec (by rcases Nat.not_even_iff_odd.mp ha with ⟨u, hu⟩; omega)
        rw [hv0.1, hv0.2]; ring
  · rw [comm_su2kT_iff_dvd]
    intro a b hne
    simp only [cizE8, Matrix.of_apply] at hne
    by_cases h1 : (a.1 = 0 ∨ a.1 = 10 ∨ a.1 = 18 ∨ a.1 = 28) ∧
        (b.1 = 0 ∨ b.1 = 10 ∨ b.1 = 18 ∨ b.1 = 28)
    · rcases h1.1 with ha | ha | ha | ha <;> rcases h1.2 with hb | hb | hb | hb <;>
        (rw [ha, hb]; omega)
    · by_cases h2 : (a.1 = 6 ∨ a.1 = 12 ∨ a.1 = 16 ∨ a.1 = 22) ∧
          (b.1 = 6 ∨ b.1 = 12 ∨ b.1 = 16 ∨ b.1 = 22)
      · rcases h2.1 with ha | ha | ha | ha <;> rcases h2.2 with hb | hb | hb | hb <;>
          (rw [ha, hb]; omega)
      · rw [if_neg h1, if_neg h2] at hne; exact absurd rfl hne

end EverythingIsALie.TQFT.SU2LevelK
