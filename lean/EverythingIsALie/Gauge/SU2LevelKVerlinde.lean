/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# `SU(2)_k` Kac–Peterson Modular `S`-Matrix, Quantum Dimensions, & All-`k` Verlinde Theorem

Develops the fusion and `S`-matrix layer of the `SU(2)_k` Chern–Simons / WZW modular tensor
category for every integer level `k ≥ 1` (with `K = k + 2` and simple objects `a = 2j ∈ Fin (k+1)`):

1. **Discrete Sine Orthogonality (`discrete_sine_orthogonality`):** Exact orthogonality
   `∑_{m=1}^{K-1} sin(π r m / K) sin(π s m / K) = (K / 2) δ_{r,s}` for all `K ≥ 3` and
   `1 ≤ r, s < K`, proved via exponential geometric sums on `Finset.range (2 * K)`.
2. **Kac–Peterson `S`-Matrix & Quantum Dimensions (`su2kS`, `su2kDim`):** Symmetry `Sᵀ = S`,
   involution `S² = 1`, unitarity `Sᴴ S = 1`, positivity `0 < d_a`, ratio `S_{0,a} / S_{0,0} = d_a`,
   and total dimension sum `∑_a d_a² = (k + 2) / (2 sin²(π / (k + 2)))`.
3. **Unconditional All-`k` Verlinde Theorem (`su2k_verlinde_eq_fusion`):** Proves the Chebyshev /
   Weyl character product identity by cosine telescoping and cancels the `a + b + c > 2k` overflow
   tail via the reflection involution `c ↦ 2k + 2 - c`, yielding
   `∑_m S_{a,m} S_{b,m} S_{c,m} / S_{0,m} = N^{(k)}_{a,b,c}` for all `k ≥ 1`, together with
   quantum-dimension multiplicativity and associativity/commutativity of the truncated fusion ring.
-/

namespace EverythingIsALie.Gauge.SU2LevelK

open scoped Matrix BigOperators

/-! ### 1. Discrete Exponential & Sine Orthogonality -/

lemma exp_sum_range_eq (N : ℕ) (hN : 1 ≤ N) (t : ℤ) :
    ∑ m ∈ Finset.range N,
        Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (m : ℂ) / (N : ℂ)) =
      if (N : ℤ) ∣ t then (N : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / (N : ℂ))
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ m : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (m : ℂ) / (N : ℂ)) = ζ ^ m := fun m => by
    simp only [ζ, ← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hterm]
  by_cases hdvd : (N : ℤ) ∣ t
  · rcases hdvd with ⟨q, rfl⟩
    have hζ : ζ = 1 := by
      simp only [ζ]
      rw [show 2 * Real.pi * Complex.I * (((N : ℤ) * q : ℤ) : ℂ) / (N : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hN0]]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [hζ]
  · simp only [hdvd, ↓reduceIte]
    have hζne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨q, hq⟩
      have hmul : (t : ℂ) = (q : ℂ) * (N : ℂ) := by
        have hq' := congrArg (· * (N : ℂ)) hq
        field_simp [hN0] at hq'
        linear_combination hq'
      have htq : t = (N : ℤ) * q := by
        have : (t : ℂ) = (((N : ℤ) * q : ℤ) : ℂ) := by push_cast; linear_combination hmul
        exact_mod_cast this
      exact hdvd ⟨q, htq⟩
    rw [geom_sum_eq hζne]
    have hpow : ζ ^ N = 1 := by
      simp only [ζ, ← Complex.exp_nat_mul]
      rw [show (N : ℂ) * (2 * Real.pi * Complex.I * (t : ℂ) / (N : ℂ)) =
          (t : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hN0]]
      exact Complex.exp_int_mul_two_pi_mul_I t
    rw [hpow, sub_self, zero_div]

lemma two_mul_sin_mul_sin (x y : ℝ) :
    2 * (Real.sin x * Real.sin y) = Real.cos (x - y) - Real.cos (x + y) := by
  rw [Real.cos_sub, Real.cos_add]; ring

lemma sin_mul_sin_eq_exp (x y : ℝ) :
    ((Real.sin x * Real.sin y : ℝ) : ℂ) =
      (Complex.exp ((x - y : ℝ) * Complex.I) + Complex.exp ((y - x : ℝ) * Complex.I) -
        Complex.exp ((x + y : ℝ) * Complex.I) - Complex.exp (-(x + y : ℝ) * Complex.I)) / 4 := by
  have hreal : Real.sin x * Real.sin y = (Real.cos (x - y) - Real.cos (x + y)) / 2 := by
    linarith [two_mul_sin_mul_sin x y]
  rw [hreal]
  push_cast
  rw [Complex.cos, Complex.cos]
  have h1 : Complex.exp (-((x : ℂ) - (y : ℂ)) * Complex.I) = Complex.exp (((y : ℂ) - (x : ℂ)) * Complex.I) := by
    congr 1; ring
  rw [h1]
  ring

/-- For any `f : ℕ → α` vanishing at `0` and `K` and symmetric under `m ↦ 2K - m`,
`∑_{m=0}^{2K-1} f(m) = 2 ∑_{m=1}^{K-1} f(m)`. -/
lemma sum_range_two_mul_eq_two_mul_Ico {α : Type*} [Ring α] {K : ℕ} (hK : 1 ≤ K) (f : ℕ → α)
    (hf0 : f 0 = 0) (hfK : f K = 0) (hrefl : ∀ m : ℕ, m < K → f (2 * K - m) = f m) :
    ∑ m ∈ Finset.range (2 * K), f m = 2 * ∑ m ∈ Finset.Ico 1 K, f m := by
  have hsplit1 : ∑ m ∈ Finset.range (2 * K), f m =
      (∑ m ∈ Finset.range K, f m) + ∑ m ∈ Finset.Ico K (2 * K), f m := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega)]
    congr 1; ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hpart1 : ∑ m ∈ Finset.range K, f m = ∑ m ∈ Finset.Ico 1 K, f m := by
    have h0 : Finset.range K = insert 0 (Finset.Ico 1 K) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [h0, Finset.sum_insert (by simp), hf0, zero_add]
  have hpart2 : ∑ m ∈ Finset.Ico K (2 * K), f m = ∑ m ∈ Finset.Ico 1 K, f m := by
    have hKins : Finset.Ico K (2 * K) = insert K (Finset.Ico (K + 1) (2 * K)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hKins, Finset.sum_insert (by simp), hfK, zero_add]
    refine Finset.sum_bij (fun m _ => 2 * K - m) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Ico] at hm ⊢; omega
    · intro m₁ hm₁ m₂ hm₂ h; simp only [Finset.mem_Ico] at hm₁ hm₂; omega
    · intro m hm; refine ⟨2 * K - m, ?_, by simp only [Finset.mem_Ico] at hm; omega⟩
      simp only [Finset.mem_Ico] at hm ⊢; omega
    · intro m hm; simp only [Finset.mem_Ico] at hm
      have hlt : 2 * K - m < K := by omega
      have hback : 2 * K - (2 * K - m) = m := by omega
      rw [← hrefl (2 * K - m) hlt, hback]
  rw [hsplit1, hpart1, hpart2, two_mul]

/-- **Discrete Sine Orthogonality:** For all `K ≥ 3` and `1 ≤ r, s < K`,
`∑_{m=1}^{K-1} sin(π r m / K) sin(π s m / K) = (K / 2) δ_{r,s}`. -/
theorem discrete_sine_orthogonality {K : ℕ} (hK : 3 ≤ K) {r s : ℕ}
    (hr1 : 1 ≤ r) (hrK : r < K) (hs1 : 1 ≤ s) (hsK : s < K) :
    ∑ m ∈ Finset.Ico 1 K,
        Real.sin (Real.pi * (r : ℝ) * (m : ℝ) / (K : ℝ)) *
        Real.sin (Real.pi * (s : ℝ) * (m : ℝ) / (K : ℝ)) =
      if r = s then (K : ℝ) / 2 else 0 := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let f : ℕ → ℝ := fun m =>
    Real.sin (Real.pi * (r : ℝ) * (m : ℝ) / (K : ℝ)) *
    Real.sin (Real.pi * (s : ℝ) * (m : ℝ) / (K : ℝ))
  change ∑ m ∈ Finset.Ico 1 K, f m = _
  have hf0 : f 0 = 0 := by simp [f]
  have hfK : f K = 0 := by
    simp only [f]
    rw [show Real.pi * (r : ℝ) * (K : ℝ) / (K : ℝ) = (r : ℝ) * Real.pi by field_simp [hK0]]
    rw [Real.sin_nat_mul_pi, zero_mul]
  have hf_refl : ∀ m : ℕ, m < K → f (2 * K - m) = f m := fun m hm => by
    simp only [f]
    have hcast : ((2 * K - m : ℕ) : ℝ) = 2 * (K : ℝ) - (m : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hsin : ∀ u : ℕ,
        Real.sin (Real.pi * (u : ℝ) * ((2 * K - m : ℕ) : ℝ) / (K : ℝ)) =
          -Real.sin (Real.pi * (u : ℝ) * (m : ℝ) / (K : ℝ)) := fun u => by
      rw [hcast, show Real.pi * (u : ℝ) * (2 * (K : ℝ) - (m : ℝ)) / (K : ℝ) =
          -(Real.pi * (u : ℝ) * (m : ℝ) / (K : ℝ)) + (u : ℕ) * (2 * Real.pi) by
        field_simp [hK0]; ring]
      rw [Real.sin_add_nat_mul_two_pi, Real.sin_neg]
    rw [hsin r, hsin s, neg_mul_neg]
  have hsum_range : ∑ m ∈ Finset.range (2 * K), f m = 2 * ∑ m ∈ Finset.Ico 1 K, f m :=
    sum_range_two_mul_eq_two_mul_Ico (by omega) f hf0 hfK hf_refl
  have hsum_C : ∑ m ∈ Finset.range (2 * K), (f m : ℂ) = if r = s then (K : ℂ) else 0 := by
    have h2K0 : ((2 * K : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hterm : ∀ m : ℕ, (f m : ℂ) =
        (Complex.exp (2 * Real.pi * Complex.I * (((r : ℤ) - (s : ℤ) : ℤ) : ℂ) * (m : ℂ) / ((2 * K : ℕ) : ℂ)) +
         Complex.exp (2 * Real.pi * Complex.I * (((s : ℤ) - (r : ℤ) : ℤ) : ℂ) * (m : ℂ) / ((2 * K : ℕ) : ℂ)) -
         Complex.exp (2 * Real.pi * Complex.I * (((r : ℤ) + (s : ℤ) : ℤ) : ℂ) * (m : ℂ) / ((2 * K : ℕ) : ℂ)) -
         Complex.exp (2 * Real.pi * Complex.I * ((-((r : ℤ) + (s : ℤ)) : ℤ) : ℂ) * (m : ℂ) / ((2 * K : ℕ) : ℂ))) / 4 := by
      intro m
      dsimp only [f]
      rw [sin_mul_sin_eq_exp]
      congr 1; congr 1; congr 1
      · congr 1
        · congr 1; push_cast; field_simp [h2K0]
        · congr 1; push_cast; field_simp [h2K0]
      · congr 1; push_cast; field_simp [h2K0]
      · congr 1; push_cast; field_simp [h2K0]
    simp_rw [hterm]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      exp_sum_range_eq (2 * K) (by omega), exp_sum_range_eq (2 * K) (by omega),
      exp_sum_range_eq (2 * K) (by omega), exp_sum_range_eq (2 * K) (by omega)]
    have hsub1 : ((2 * K : ℕ) : ℤ) ∣ ((r : ℤ) - (s : ℤ)) ↔ r = s := by
      constructor
      · rintro ⟨q, hq⟩
        have hq0 : q = 0 := by
          have hrZ : (r : ℤ) < (K : ℤ) := by omega
          have hsZ : (s : ℤ) < (K : ℤ) := by omega
          push_cast at hq; nlinarith
        subst hq0; omega
      · rintro rfl; simp
    have hsub2 : ((2 * K : ℕ) : ℤ) ∣ ((s : ℤ) - (r : ℤ)) ↔ r = s := by
      constructor
      · rintro ⟨q, hq⟩
        have hq0 : q = 0 := by
          have hrZ : (r : ℤ) < (K : ℤ) := by omega
          have hsZ : (s : ℤ) < (K : ℤ) := by omega
          push_cast at hq; nlinarith
        subst hq0; omega
      · rintro rfl; simp
    have hadd1 : ¬ ((2 * K : ℕ) : ℤ) ∣ ((r : ℤ) + (s : ℤ)) := by
      rintro ⟨q, hq⟩
      have hrZ1 : (1 : ℤ) ≤ (r : ℤ) := by omega
      have hsZ1 : (1 : ℤ) ≤ (s : ℤ) := by omega
      have hrZ : (r : ℤ) < (K : ℤ) := by omega
      have hsZ : (s : ℤ) < (K : ℤ) := by omega
      push_cast at hq
      have hq1 : 1 ≤ q := by nlinarith
      nlinarith
    have hadd2 : ¬ ((2 * K : ℕ) : ℤ) ∣ (-((r : ℤ) + (s : ℤ))) := by
      rintro ⟨q, hq⟩
      exact hadd1 ⟨-q, by linarith⟩
    simp only [hsub1, hsub2, hadd1, hadd2, ↓reduceIte, sub_zero]
    split_ifs <;> push_cast <;> ring
  have hsum_R : ∑ m ∈ Finset.range (2 * K), f m = if r = s then (K : ℝ) else 0 := by
    have hC' : ((∑ m ∈ Finset.range (2 * K), f m : ℝ) : ℂ) =
        ((if r = s then (K : ℝ) else 0 : ℝ) : ℂ) := by
      push_cast; rw [hsum_C]; split_ifs <;> simp
    exact_mod_cast hC'
  rw [hsum_range] at hsum_R
  split_ifs at hsum_R ⊢ <;> linarith

/-! ### 2. Kac–Peterson Modular `S`-Matrix & Quantum Dimensions -/

/-- Kac–Peterson modular `S`-matrix of `SU(2)_k` on simple objects `a = 2j ∈ Fin (k + 1)`. -/
noncomputable def su2kS (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  Matrix.of fun a b =>
    ((Real.sqrt (2 / ((k : ℝ) + 2)) : ℝ) : ℂ) *
      ((Real.sin (Real.pi * (((a.1 : ℝ) + 1) * ((b.1 : ℝ) + 1)) / ((k : ℝ) + 2)) : ℝ) : ℂ)

/-- Quantum dimension `d_a = sin(π (a + 1) / (k + 2)) / sin(π / (k + 2))` of spin `j = a / 2`. -/
noncomputable def su2kDim (k : ℕ) (a : Fin (k + 1)) : ℝ :=
  Real.sin (Real.pi * ((a.1 : ℝ) + 1) / ((k : ℝ) + 2)) / Real.sin (Real.pi / ((k : ℝ) + 2))

theorem su2kS_symm (k : ℕ) : (su2kS k)ᵀ = su2kS k := by
  ext a b; simp only [Matrix.transpose_apply, su2kS, Matrix.of_apply]; ring_nf

theorem su2kS_star_eq (k : ℕ) (a b : Fin (k + 1)) : star (su2kS k a b) = su2kS k a b := by
  simp only [su2kS, Matrix.of_apply, star_mul', Complex.star_def, Complex.conj_ofReal]

theorem su2kS_conjTranspose (k : ℕ) : (su2kS k)ᴴ = su2kS k := by
  ext a b
  rw [Matrix.conjTranspose_apply, su2kS_star_eq]
  simpa [Matrix.transpose_apply] using congrFun (congrFun (su2kS_symm k) a) b

/-- **Involution `S² = 1` for All Levels `k ≥ 1`.** -/
theorem su2kS_sq {k : ℕ} (hk : 1 ≤ k) : su2kS k * su2kS k = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hKpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hsq : Real.sqrt (2 / ((k : ℝ) + 2)) * Real.sqrt (2 / ((k : ℝ) + 2)) = 2 / ((k : ℝ) + 2) :=
    Real.mul_self_sqrt (by positivity)
  have hterm : ∀ m : Fin (k + 1), su2kS k a m * su2kS k m b =
      ((2 / ((k : ℝ) + 2) *
        (Real.sin (Real.pi * ((a.1 : ℝ) + 1) * ((m.1 : ℝ) + 1) / ((k : ℝ) + 2)) *
         Real.sin (Real.pi * ((b.1 : ℝ) + 1) * ((m.1 : ℝ) + 1) / ((k : ℝ) + 2))) : ℝ) : ℂ) := by
    intro m
    simp only [su2kS, Matrix.of_apply]
    have hsqC : (Real.sqrt (2 / ((k : ℝ) + 2)) : ℂ) * (Real.sqrt (2 / ((k : ℝ) + 2)) : ℂ) =
        ((2 / ((k : ℝ) + 2) : ℝ) : ℂ) := by exact_mod_cast hsq
    have h1 : Real.pi * (((a.1 : ℝ) + 1) * ((m.1 : ℝ) + 1)) / ((k : ℝ) + 2) =
        Real.pi * ((a.1 : ℝ) + 1) * ((m.1 : ℝ) + 1) / ((k : ℝ) + 2) := by ring
    have h2 : Real.pi * (((m.1 : ℝ) + 1) * ((b.1 : ℝ) + 1)) / ((k : ℝ) + 2) =
        Real.pi * ((b.1 : ℝ) + 1) * ((m.1 : ℝ) + 1) / ((k : ℝ) + 2) := by ring
    rw [h1, h2]
    calc _ = ((Real.sqrt (2 / ((k : ℝ) + 2)) : ℂ) * (Real.sqrt (2 / ((k : ℝ) + 2)) : ℂ)) *
            (((Real.sin (Real.pi * ((a.1 : ℝ) + 1) * ((m.1 : ℝ) + 1) / ((k : ℝ) + 2)) : ℝ) : ℂ) *
             ((Real.sin (Real.pi * ((b.1 : ℝ) + 1) * ((m.1 : ℝ) + 1) / ((k : ℝ) + 2)) : ℝ) : ℂ)) := by ring
      _ = _ := by rw [hsqC]; simp only [Complex.ofReal_mul]
  simp_rw [hterm, ← Complex.ofReal_sum, ← Finset.mul_sum]
  have hsum_eq : ∑ m : Fin (k + 1),
      Real.sin (Real.pi * ((a.1 : ℝ) + 1) * ((m.1 : ℝ) + 1) / ((k : ℝ) + 2)) *
      Real.sin (Real.pi * ((b.1 : ℝ) + 1) * ((m.1 : ℝ) + 1) / ((k : ℝ) + 2)) =
      ∑ m ∈ Finset.Ico 1 (k + 2),
        Real.sin (Real.pi * ((a.1 + 1 : ℕ) : ℝ) * (m : ℝ) / ((k + 2 : ℕ) : ℝ)) *
        Real.sin (Real.pi * ((b.1 + 1 : ℕ) : ℝ) * (m : ℝ) / ((k + 2 : ℕ) : ℝ)) := by
    refine Finset.sum_bij (fun m _ => m.1 + 1) ?_ ?_ ?_ ?_
    · intro m _; simp only [Finset.mem_Ico]; omega
    · intro m₁ _ m₂ _ h; exact Fin.ext (by omega)
    · intro n hn; simp only [Finset.mem_Ico] at hn
      exact ⟨⟨n - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro m _; push_cast; rfl
  rw [hsum_eq, discrete_sine_orthogonality (by omega : 3 ≤ k + 2)
    (by omega : 1 ≤ a.1 + 1) (by omega : a.1 + 1 < k + 2)
    (by omega : 1 ≤ b.1 + 1) (by omega : b.1 + 1 < k + 2)]
  have hab : (a.1 + 1 = b.1 + 1) ↔ a = b := ⟨fun h => Fin.ext (by omega), fun h => by rw [h]⟩
  have hK0C : ((k : ℂ) + 2) ≠ 0 := by exact_mod_cast hKpos.ne'
  simp only [hab]
  split_ifs
  · push_cast; field_simp [hK0C]
  · simp

/-- **Unitarity `Sᴴ S = 1` for All Levels `k ≥ 1`.** -/
theorem su2kS_unitary {k : ℕ} (hk : 1 ≤ k) : (su2kS k)ᴴ * su2kS k = 1 := by
  rw [su2kS_conjTranspose, su2kS_sq hk]

lemma sin_su2k_pos {k : ℕ} (hk : 1 ≤ k) (a : Fin (k + 1)) :
    0 < Real.sin (Real.pi * ((a.1 : ℝ) + 1) / ((k : ℝ) + 2)) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · have ha : ((a.1 : ℝ) + 1) < (k : ℝ) + 2 := by exact_mod_cast (by omega : a.1 + 1 < k + 2)
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
    nlinarith [Real.pi_pos]

lemma sin_su2k_zero_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < Real.sin (Real.pi / ((k : ℝ) + 2)) := by
  simpa using sin_su2k_pos hk (0 : Fin (k + 1))

theorem su2kDim_pos {k : ℕ} (hk : 1 ≤ k) (a : Fin (k + 1)) : 0 < su2kDim k a :=
  div_pos (sin_su2k_pos hk a) (sin_su2k_zero_pos hk)

theorem su2kDim_zero {k : ℕ} (hk : 1 ≤ k) : su2kDim k 0 = 1 := by
  unfold su2kDim; simp [div_self (sin_su2k_zero_pos hk).ne']

theorem su2kS_zero_ne_zero {k : ℕ} (hk : 1 ≤ k) (a : Fin (k + 1)) : su2kS k 0 a ≠ 0 := by
  simp only [su2kS, Matrix.of_apply, Fin.val_zero, Nat.cast_zero, zero_add, one_mul]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne') ?_
  exact Complex.ofReal_ne_zero.mpr (sin_su2k_pos hk a).ne'

theorem su2kS_ratio_eq_dim {k : ℕ} (hk : 1 ≤ k) (a : Fin (k + 1)) :
    su2kS k 0 a / su2kS k 0 0 = (su2kDim k a : ℂ) := by
  have hsqrt : (Real.sqrt (2 / ((k : ℝ) + 2)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [su2kS, Matrix.of_apply, su2kDim, Fin.val_zero, Nat.cast_zero, zero_add, one_mul,
    mul_one, Complex.ofReal_div]
  exact mul_div_mul_left _ _ hsqrt

/-- **Total Quantum Dimension Sum:** `∑_a d_a² = (k + 2) / (2 sin²(π / (k + 2)))` for all `k ≥ 1`. -/
theorem sum_su2kDim_sq {k : ℕ} (hk : 1 ≤ k) :
    ∑ a : Fin (k + 1), su2kDim k a ^ 2 =
      ((k : ℝ) + 2) / (2 * Real.sin (Real.pi / ((k : ℝ) + 2)) ^ 2) := by
  have hs0 : Real.sin (Real.pi / ((k : ℝ) + 2)) ≠ 0 := (sin_su2k_zero_pos hk).ne'
  have hsum : ∑ a : Fin (k + 1), Real.sin (Real.pi * ((a.1 : ℝ) + 1) / ((k : ℝ) + 2)) ^ 2 =
      ((k : ℝ) + 2) / 2 := by
    have hbij : ∑ a : Fin (k + 1), Real.sin (Real.pi * ((a.1 : ℝ) + 1) / ((k : ℝ) + 2)) ^ 2 =
        ∑ m ∈ Finset.Ico 1 (k + 2),
          Real.sin (Real.pi * ((1 : ℕ) : ℝ) * (m : ℝ) / ((k + 2 : ℕ) : ℝ)) *
          Real.sin (Real.pi * ((1 : ℕ) : ℝ) * (m : ℝ) / ((k + 2 : ℕ) : ℝ)) := by
      refine Finset.sum_bij (fun a _ => a.1 + 1) ?_ ?_ ?_ ?_
      · intro a _; simp only [Finset.mem_Ico]; omega
      · intro a₁ _ a₂ _ h; exact Fin.ext (by omega)
      · intro n hn; simp only [Finset.mem_Ico] at hn
        exact ⟨⟨n - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro a _; push_cast; rw [sq]; ring_nf
    rw [hbij, discrete_sine_orthogonality (by omega : 3 ≤ k + 2) (by omega) (by omega) (by omega) (by omega)]
    simp
  simp only [su2kDim, div_pow, ← Finset.sum_div, hsum]
  field_simp [hs0]

/-! ### 3. Truncated Clebsch–Gordan Fusion & Unconditional All-`k` Verlinde Theorem -/

/-- Truncated `SU(2)_k` Clebsch–Gordan fusion coefficient `N^{(k)}_{a,b,c} ∈ {0, 1}`. -/
def su2kFusion (k : ℕ) (a b c : Fin (k + 1)) : ℕ :=
  if a.1 + b.1 ≥ c.1 ∧ b.1 + c.1 ≥ a.1 ∧ c.1 + a.1 ≥ b.1 ∧
      a.1 + b.1 + c.1 ≤ 2 * k ∧ Even (a.1 + b.1 + c.1)
  then 1 else 0

theorem su2kFusion_le_one (k : ℕ) (a b c : Fin (k + 1)) : su2kFusion k a b c ≤ 1 := by
  unfold su2kFusion; split_ifs <;> omega

theorem su2kFusion_comm (k : ℕ) (a b c : Fin (k + 1)) : su2kFusion k a b c = su2kFusion k b a c := by
  unfold su2kFusion; congr 1; apply propext
  refine ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨by omega, by omega, by omega, by omega, by rwa [add_comm b.1 a.1]⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ => ⟨by omega, by omega, by omega, by omega, by rwa [add_comm a.1 b.1]⟩⟩

theorem su2kFusion_zero_left (k : ℕ) (b c : Fin (k + 1)) :
    su2kFusion k 0 b c = if b = c then 1 else 0 := by
  unfold su2kFusion
  by_cases hbc : b = c
  · subst hbc; simp only [Fin.val_zero, zero_add, add_zero, le_refl, ge_iff_le, true_and, ↓reduceIte]
    rw [if_pos ⟨by omega, by omega, ⟨b.1, by omega⟩⟩]
  · have hne : b.1 ≠ c.1 := fun h => hbc (Fin.ext h)
    simp only [hbc, ↓reduceIte, Fin.val_zero, zero_add, add_zero]
    rw [if_neg]; omega

/-- **Chebyshev / Weyl Character Product Identity:**
`sin((a + 1) θ) sin((b + 1) θ) = sin θ ∑_{t=0}^{min(a,b)} sin((a + b - 2t + 1) θ)`. -/
theorem sin_chebyshev_mul (a b : ℕ) (θ : ℝ) :
    Real.sin (((a : ℝ) + 1) * θ) * Real.sin (((b : ℝ) + 1) * θ) =
      Real.sin θ * ∑ t ∈ Finset.range (min a b + 1),
        Real.sin ((((a + b - 2 * t : ℕ) : ℝ) + 1) * θ) := by
  let g : ℕ → ℝ := fun t => Real.cos ((((a + b + 2 : ℝ) - 2 * (t : ℝ)) * θ))
  have hstep : ∀ t ∈ Finset.range (min a b + 1),
      2 * (Real.sin θ * Real.sin ((((a + b - 2 * t : ℕ) : ℝ) + 1) * θ)) = g (t + 1) - g t := by
    intro t ht
    simp only [Finset.mem_range] at ht
    have hle : 2 * t ≤ a + b := by omega
    have hcast : ((a + b - 2 * t : ℕ) : ℝ) = (a : ℝ) + (b : ℝ) - 2 * (t : ℝ) := by
      rw [Nat.cast_sub hle]; push_cast; ring
    rw [hcast, two_mul_sin_mul_sin]
    simp only [g, Nat.cast_add, Nat.cast_one]
    have h1 : θ - ((a : ℝ) + (b : ℝ) - 2 * (t : ℝ) + 1) * θ =
        -(((a : ℝ) + (b : ℝ) + 2 - 2 * ((t : ℝ) + 1)) * θ) := by ring
    have h2 : θ + ((a : ℝ) + (b : ℝ) - 2 * (t : ℝ) + 1) * θ =
        ((a : ℝ) + (b : ℝ) + 2 - 2 * (t : ℝ)) * θ := by ring
    rw [h1, h2, Real.cos_neg]
  have htel : 2 * (Real.sin θ * ∑ t ∈ Finset.range (min a b + 1),
      Real.sin ((((a + b - 2 * t : ℕ) : ℝ) + 1) * θ)) = g (min a b + 1) - g 0 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    calc ∑ t ∈ Finset.range (min a b + 1),
            2 * (Real.sin θ * Real.sin ((((a + b - 2 * t : ℕ) : ℝ) + 1) * θ))
        = ∑ t ∈ Finset.range (min a b + 1), (g (t + 1) - g t) := Finset.sum_congr rfl hstep
      _ = g (min a b + 1) - g 0 := Finset.sum_range_sub g (min a b + 1)
  have hcos_min : g (min a b + 1) = Real.cos ((((a : ℝ) + 1) - ((b : ℝ) + 1)) * θ) := by
    simp only [g, Nat.cast_add, Nat.cast_one]
    by_cases hab : a ≤ b
    · rw [min_eq_left hab]
      have harg : ((a : ℝ) + (b : ℝ) + 2 - 2 * ((a : ℝ) + 1)) * θ = -((((a : ℝ) + 1) - ((b : ℝ) + 1)) * θ) := by ring
      rw [harg, Real.cos_neg]
    · rw [min_eq_right (le_of_not_ge hab)]
      congr 1; ring
  have hcos_zero : g 0 = Real.cos ((((a : ℝ) + 1) + ((b : ℝ) + 1)) * θ) := by
    simp only [g, Nat.cast_zero]; congr 1; ring
  have hlhs : 2 * (Real.sin (((a : ℝ) + 1) * θ) * Real.sin (((b : ℝ) + 1) * θ)) =
      g (min a b + 1) - g 0 := by
    rw [two_mul_sin_mul_sin, hcos_min, hcos_zero]
    have h1 : ((a : ℝ) + 1) * θ - ((b : ℝ) + 1) * θ = (((a : ℝ) + 1) - ((b : ℝ) + 1)) * θ := by ring
    have h2 : ((a : ℝ) + 1) * θ + ((b : ℝ) + 1) * θ = (((a : ℝ) + 1) + ((b : ℝ) + 1)) * θ := by ring
    rw [h1, h2]
  linarith

/-- **Truncated Character Multiplication at `SU(2)_k`:** The overflow tail `a + b + c > 2k`
cancels identically via the reflection involution `c ↦ 2k + 2 - c`. -/
theorem su2k_char_mul {k : ℕ} (hk : 1 ≤ k) (a b m : Fin (k + 1)) :
    su2kS k a m * su2kS k b m / su2kS k 0 m =
      ∑ c : Fin (k + 1), (su2kFusion k a b c : ℂ) * su2kS k c m := by
  let θ : ℝ := Real.pi * ((m.1 : ℝ) + 1) / ((k : ℝ) + 2)
  have hsin_pos : 0 < Real.sin θ := sin_su2k_pos hk m
  let CG : Finset ℕ :=
    (Finset.range (a.1 + b.1 + 1)).filter fun c => b.1 + c ≥ a.1 ∧ c + a.1 ≥ b.1 ∧ Even (a.1 + b.1 + c)
  have hCG_eq : ∑ t ∈ Finset.range (min a.1 b.1 + 1),
      Real.sin ((((a.1 + b.1 - 2 * t : ℕ) : ℝ) + 1) * θ) =
      ∑ c ∈ CG, Real.sin (((c : ℝ) + 1) * θ) := by
    refine Finset.sum_bij (fun t _ => a.1 + b.1 - 2 * t) ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_range] at ht
      simp only [CG, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, by omega, by omega, ⟨a.1 + b.1 - t, by omega⟩⟩
    · intro t₁ ht₁ t₂ ht₂ h; simp only [Finset.mem_range] at ht₁ ht₂; omega
    · intro c hc; simp only [CG, Finset.mem_filter, Finset.mem_range] at hc
      rcases hc.2.2.2 with ⟨u, hu⟩
      refine ⟨(a.1 + b.1 - c) / 2, ?_, by omega⟩
      simp only [Finset.mem_range]; omega
    · intro _ _; rfl
  let O : Finset ℕ := CG.filter fun c => ¬ (a.1 + b.1 + c ≤ 2 * k)
  let T : Finset ℕ := CG.filter fun c => a.1 + b.1 + c ≤ 2 * k
  have hO_zero : ∑ c ∈ O, Real.sin (((c : ℝ) + 1) * θ) = 0 := by
    have hrefl_sin : ∀ c : ℕ, c ≤ 2 * k + 2 →
        Real.sin ((((2 * k + 2 - c : ℕ) : ℝ) + 1) * θ) = -Real.sin (((c : ℝ) + 1) * θ) := fun c hc => by
      have hcast : ((2 * k + 2 - c : ℕ) : ℝ) = 2 * (k : ℝ) + 2 - (c : ℝ) := by
        rw [Nat.cast_sub hc]; push_cast; ring
      have hK0 : ((k : ℝ) + 2) ≠ 0 := by positivity
      rw [hcast, show (2 * (k : ℝ) + 2 - (c : ℝ) + 1) * θ =
          -(((c : ℝ) + 1) * θ) + ((m.1 + 1 : ℕ) : ℝ) * (2 * Real.pi) by
        dsimp only [θ]; push_cast; field_simp [hK0]; ring]
      rw [Real.sin_add_nat_mul_two_pi, Real.sin_neg]
    have hneg : ∑ c ∈ O, Real.sin (((c : ℝ) + 1) * θ) =
        -(∑ c ∈ O, Real.sin (((c : ℝ) + 1) * θ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun c _ => 2 * k + 2 - c) ?_ ?_ ?_ ?_
      · intro c hc
        simp only [O, CG, Finset.mem_filter, Finset.mem_range] at hc ⊢
        rcases hc with ⟨⟨h1, h2, h3, ⟨u, hu⟩⟩, h4⟩
        exact ⟨⟨by omega, by omega, by omega, ⟨a.1 + b.1 + k + 1 - u, by omega⟩⟩, by omega⟩
      · intro c₁ hc₁ c₂ hc₂ h
        simp only [O, CG, Finset.mem_filter, Finset.mem_range] at hc₁ hc₂; omega
      · intro c hc
        simp only [O, CG, Finset.mem_filter, Finset.mem_range] at hc
        rcases hc with ⟨⟨h1, h2, h3, ⟨u, hu⟩⟩, h4⟩
        refine ⟨2 * k + 2 - c, ?_, by omega⟩
        simp only [O, CG, Finset.mem_filter, Finset.mem_range]
        exact ⟨⟨by omega, by omega, by omega, ⟨a.1 + b.1 + k + 1 - u, by omega⟩⟩, by omega⟩
      · intro c hc
        simp only [O, CG, Finset.mem_filter, Finset.mem_range] at hc
        rw [hrefl_sin c (by omega), neg_neg]
    linarith
  have hT_eq : ∑ c ∈ T, Real.sin (((c : ℝ) + 1) * θ) =
      ∑ c : Fin (k + 1), (su2kFusion k a b c : ℝ) * Real.sin (((c.1 : ℝ) + 1) * θ) := by
    have hfilter : ∑ c : Fin (k + 1), (su2kFusion k a b c : ℝ) * Real.sin (((c.1 : ℝ) + 1) * θ) =
        ∑ c ∈ Finset.univ.filter (fun c : Fin (k + 1) =>
          a.1 + b.1 ≥ c.1 ∧ b.1 + c.1 ≥ a.1 ∧ c.1 + a.1 ≥ b.1 ∧
            a.1 + b.1 + c.1 ≤ 2 * k ∧ Even (a.1 + b.1 + c.1)),
          Real.sin (((c.1 : ℝ) + 1) * θ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ => by unfold su2kFusion; split_ifs <;> simp
    rw [hfilter]
    refine Finset.sum_bij (fun c hc => ⟨c, by
      simp only [T, CG, Finset.mem_filter, Finset.mem_range] at hc; omega⟩) ?_ ?_ ?_ ?_
    · intro c hc
      simp only [T, CG, Finset.mem_filter, Finset.mem_range] at hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, hc.1.2.1, hc.1.2.2.1, hc.2, hc.1.2.2.2⟩
    · intro c₁ _ c₂ _ h; exact congrArg Fin.val h
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      refine ⟨c.1, ?_, Fin.ext rfl⟩
      simp only [T, CG, Finset.mem_filter, Finset.mem_range]
      exact ⟨⟨by omega, hc.2.1, hc.2.2.1, hc.2.2.2.2⟩, hc.2.2.2.1⟩
    · intro _ _; rfl
  have hreal : Real.sin (((a.1 : ℝ) + 1) * θ) * Real.sin (((b.1 : ℝ) + 1) * θ) / Real.sin θ =
      ∑ c : Fin (k + 1), (su2kFusion k a b c : ℝ) * Real.sin (((c.1 : ℝ) + 1) * θ) := by
    rw [sin_chebyshev_mul a.1 b.1 θ, mul_div_cancel_left₀ _ hsin_pos.ne', hCG_eq,
      ← Finset.sum_filter_add_sum_filter_not CG (fun c => a.1 + b.1 + c ≤ 2 * k)]
    change (∑ c ∈ T, _) + (∑ c ∈ O, _) = _
    rw [hO_zero, add_zero, hT_eq]
  have hsqrt : (Real.sqrt (2 / ((k : ℝ) + 2)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have harg : ∀ x : Fin (k + 1),
      Real.pi * (((x.1 : ℝ) + 1) * ((m.1 : ℝ) + 1)) / ((k : ℝ) + 2) = (((x.1 : ℝ) + 1) * θ) := by
    intro x; dsimp only [θ]; ring
  have harg0 : Real.pi * ((m.1 : ℝ) + 1) / ((k : ℝ) + 2) = θ := rfl
  simp only [su2kS, Matrix.of_apply, Fin.val_zero, Nat.cast_zero, zero_add, one_mul, harg, harg0]
  have hrealC : ((Real.sin (((a.1 : ℝ) + 1) * θ) * Real.sin (((b.1 : ℝ) + 1) * θ) / Real.sin θ : ℝ) : ℂ) =
      ∑ c : Fin (k + 1), (su2kFusion k a b c : ℂ) * ((Real.sin (((c.1 : ℝ) + 1) * θ) : ℝ) : ℂ) := by
    exact_mod_cast hreal
  calc ((Real.sqrt (2 / ((k : ℝ) + 2)) : ℝ) : ℂ) * ((Real.sin (((a.1 : ℝ) + 1) * θ) : ℝ) : ℂ) *
        (((Real.sqrt (2 / ((k : ℝ) + 2)) : ℝ) : ℂ) * ((Real.sin (((b.1 : ℝ) + 1) * θ) : ℝ) : ℂ)) /
        (((Real.sqrt (2 / ((k : ℝ) + 2)) : ℝ) : ℂ) * ((Real.sin θ : ℝ) : ℂ))
      = ((Real.sqrt (2 / ((k : ℝ) + 2)) : ℝ) : ℂ) *
        (((Real.sin (((a.1 : ℝ) + 1) * θ) * Real.sin (((b.1 : ℝ) + 1) * θ) / Real.sin θ : ℝ) : ℂ)) := by
          push_cast; field_simp [hsqrt, Complex.ofReal_ne_zero.mpr hsin_pos.ne']
    _ = ((Real.sqrt (2 / ((k : ℝ) + 2)) : ℝ) : ℂ) *
        ∑ c : Fin (k + 1), (su2kFusion k a b c : ℂ) * ((Real.sin (((c.1 : ℝ) + 1) * θ) : ℝ) : ℂ) := by
          rw [hrealC]
    _ = ∑ c : Fin (k + 1), (su2kFusion k a b c : ℂ) *
          (((Real.sqrt (2 / ((k : ℝ) + 2)) : ℝ) : ℂ) * ((Real.sin (((c.1 : ℝ) + 1) * θ) : ℝ) : ℂ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring

/-- **Unconditional All-`k` Verlinde Theorem:** For every level `k ≥ 1` and all `a, b, c : Fin (k+1)`,
`∑_m S_{a,m} S_{b,m} S_{c,m} / S_{0,m} = N^{(k)}_{a,b,c}`. -/
theorem su2k_verlinde_eq_fusion {k : ℕ} (hk : 1 ≤ k) (a b c : Fin (k + 1)) :
    ∑ m : Fin (k + 1), su2kS k a m * su2kS k b m * su2kS k c m / su2kS k 0 m =
      (su2kFusion k a b c : ℂ) := by
  have hterm : ∀ m : Fin (k + 1),
      su2kS k a m * su2kS k b m * su2kS k c m / su2kS k 0 m =
        (∑ d : Fin (k + 1), (su2kFusion k a b d : ℂ) * su2kS k d m) * su2kS k m c := fun m => by
    rw [mul_div_right_comm, su2k_char_mul hk a b m]
    have hsym : su2kS k c m = su2kS k m c := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun (su2kS_symm k) m) c
    rw [hsym]
  simp_rw [hterm, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ d : Fin (k + 1),
      ∑ m : Fin (k + 1), (su2kFusion k a b d : ℂ) * su2kS k d m * su2kS k m c =
        (su2kFusion k a b d : ℂ) * (if d = c then 1 else 0) := fun d => by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    have hsq := congrFun (congrFun (su2kS_sq hk) d) c
    simpa [Matrix.mul_apply, Matrix.one_apply] using hsq
  simp_rw [hinner]
  simp

theorem su2k_verlinde_star_eq_fusion {k : ℕ} (hk : 1 ≤ k) (a b c : Fin (k + 1)) :
    ∑ m : Fin (k + 1), su2kS k a m * su2kS k b m * star (su2kS k c m) / su2kS k 0 m =
      (su2kFusion k a b c : ℂ) := by
  simp_rw [su2kS_star_eq]; exact su2k_verlinde_eq_fusion hk a b c

/-- **Quantum-Dimension Multiplicativity:** `d_a d_b = ∑_c N^{(k)}_{a,b,c} d_c` for all `k ≥ 1`. -/
theorem su2kDim_mul {k : ℕ} (hk : 1 ≤ k) (a b : Fin (k + 1)) :
    su2kDim k a * su2kDim k b = ∑ c : Fin (k + 1), (su2kFusion k a b c : ℝ) * su2kDim k c := by
  have hS00 : su2kS k 0 0 ≠ 0 := su2kS_zero_ne_zero hk 0
  have hC : ((su2kDim k a * su2kDim k b : ℝ) : ℂ) =
      ((∑ c : Fin (k + 1), (su2kFusion k a b c : ℝ) * su2kDim k c : ℝ) : ℂ) := by
    push_cast
    simp_rw [← su2kS_ratio_eq_dim hk]
    have hchar := congrArg (· / su2kS k 0 0) (su2k_char_mul hk a b 0)
    have hsym : ∀ x : Fin (k + 1), su2kS k x 0 = su2kS k 0 x := fun x => by
      simpa [Matrix.transpose_apply] using congrFun (congrFun (su2kS_symm k) 0) x
    simp_rw [hsym] at hchar
    rw [Finset.sum_div] at hchar
    calc su2kS k 0 a / su2kS k 0 0 * (su2kS k 0 b / su2kS k 0 0)
        = su2kS k 0 a * su2kS k 0 b / su2kS k 0 0 / su2kS k 0 0 := by ring
      _ = ∑ c : Fin (k + 1), (su2kFusion k a b c : ℂ) * su2kS k 0 c / su2kS k 0 0 := hchar
      _ = ∑ c : Fin (k + 1), (su2kFusion k a b c : ℂ) * (su2kS k 0 c / su2kS k 0 0) :=
          Finset.sum_congr rfl fun c _ => by ring
  exact_mod_cast hC

/-- **Associativity of the Truncated `SU(2)_k` Fusion Ring** for all `k ≥ 1`. -/
theorem su2kFusion_assoc {k : ℕ} (hk : 1 ≤ k) (a b c d : Fin (k + 1)) :
    ∑ e : Fin (k + 1), su2kFusion k a b e * su2kFusion k e c d =
      ∑ f : Fin (k + 1), su2kFusion k b c f * su2kFusion k a f d := by
  have hC : ((∑ e : Fin (k + 1), su2kFusion k a b e * su2kFusion k e c d : ℕ) : ℂ) =
      ((∑ f : Fin (k + 1), su2kFusion k b c f * su2kFusion k a f d : ℕ) : ℂ) := by
    have hside : ∀ x y z w : Fin (k + 1),
        ((∑ e : Fin (k + 1), su2kFusion k x y e * su2kFusion k e z w : ℕ) : ℂ) =
          ∑ m : Fin (k + 1), su2kS k x m * su2kS k y m * su2kS k z m * su2kS k w m /
            (su2kS k 0 m * su2kS k 0 m) := fun x y z w => by
      push_cast
      simp_rw [← su2k_verlinde_eq_fusion hk _ z w, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hsum : ∑ e : Fin (k + 1), (su2kFusion k x y e : ℂ) *
            (su2kS k e m * su2kS k z m * su2kS k w m / su2kS k 0 m) =
          (∑ e : Fin (k + 1), (su2kFusion k x y e : ℂ) * su2kS k e m) *
            (su2kS k z m * su2kS k w m / su2kS k 0 m) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun e _ => by ring
      rw [hsum, ← su2k_char_mul hk x y m]; ring
    have hcomm : ∑ f : Fin (k + 1), su2kFusion k b c f * su2kFusion k a f d =
        ∑ f : Fin (k + 1), su2kFusion k b c f * su2kFusion k f a d :=
      Finset.sum_congr rfl fun f _ => by rw [su2kFusion_comm k a f d]
    rw [hcomm, hside a b c d, hside b c a d]
    exact Finset.sum_congr rfl fun m _ => by ring
  exact_mod_cast hC

end EverythingIsALie.Gauge.SU2LevelK
