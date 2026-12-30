/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.SUNGivensParam

/-!
# Explicit Haar-Measure Lower Bound for Hilbert–Schmidt Balls on `CompactSU N`

Combines the bounded-domain `(N² - 1)`-parameter surjective Givens map `givensMap`
(`SUNGivensParam.lean`) with exact Hilbert–Schmidt Lipschitz bounds and uniform grid covering to
prove the all-`N` (`N ≥ 2`) Haar probability lower bound for small Hilbert–Schmidt balls:

- `hsDist_givensMap_le`: global Lipschitz bound on `givensMap`.
- `suNHaar_ball_ge`: for all `N ≥ 2` and `0 < r ≤ 1`,
  `(suNHaarMeasure N { U | hsDist N U 1 < r }).toReal ≥ suNHaarBallLowerConst N * r ^ (N * N - 1)`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D

open SymmetryPhysics.CompactLie
open MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

/-! ### 1. Exact Hilbert–Schmidt Lipschitz Bounds on `suNGivens2`, `suNTorus`, and `givensMap` -/

private lemma norm_exp_I_sub_le (α β : ℝ) :
    ‖Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((β : ℂ) * Complex.I)‖ ≤ |α - β| := by
  have hfac : Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((β : ℂ) * Complex.I) =
      Complex.exp ((β : ℂ) * Complex.I) * (Complex.exp (((α - β : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; rw [Complex.ofReal_sub]; ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsq : ‖Complex.exp (((α - β : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 =
      (Real.cos (α - β) - 1) ^ 2 + Real.sin (α - β) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_zero, sq, sq]
  have hsin : (Real.cos (α - β) - 1) ^ 2 + Real.sin (α - β) ^ 2 =
      4 * Real.sin ((α - β) / 2) ^ 2 := by
    have h1 := Real.cos_two_mul ((α - β) / 2)
    have h2 := Real.sin_two_mul ((α - β) / 2)
    have h3 := Real.sin_sq_add_cos_sq ((α - β) / 2)
    rw [show 2 * ((α - β) / 2) = α - β by ring] at h1 h2
    have h4 : Real.cos ((α - β) / 2) ^ 2 = 1 - Real.sin ((α - β) / 2) ^ 2 := by linarith
    rw [h1, h2]
    have h5 : (2 * Real.cos ((α - β) / 2) ^ 2 - 1 - 1) ^ 2 +
        (2 * Real.sin ((α - β) / 2) * Real.cos ((α - β) / 2)) ^ 2 =
        4 * (Real.cos ((α - β) / 2) ^ 2 - 1) ^ 2 +
        4 * Real.sin ((α - β) / 2) ^ 2 * Real.cos ((α - β) / 2) ^ 2 := by ring
    rw [h5, h4]; ring
  have hle : 4 * Real.sin ((α - β) / 2) ^ 2 ≤ (α - β) ^ 2 := by
    have hs : |Real.sin ((α - β) / 2)| ≤ |(α - β) / 2| := Real.abs_sin_le_abs
    have hs2 : Real.sin ((α - β) / 2) ^ 2 ≤ ((α - β) / 2) ^ 2 := by
      rw [← sq_abs (Real.sin _), ← sq_abs ((α - β) / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    linarith
  have hfin : ‖Complex.exp (((α - β : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |α - β| ^ 2 := by
    rw [hsq, hsin, sq_abs]; exact hle
  nlinarith [norm_nonneg (Complex.exp (((α - β : ℝ) : ℂ) * Complex.I) - 1), abs_nonneg (α - β)]

private lemma hsDistSq_suNBlock {N : ℕ} (i j : Fin N) (hij : i ≠ j)
    (a₁ b₁ a₂ b₂ : ℂ) (h₁ : a₁ * star a₁ + b₁ * star b₁ = 1) (h₂ : a₂ * star a₂ + b₂ * star b₂ = 1) :
    hsDistSq N (suNBlock i j hij a₁ b₁ h₁) (suNBlock i j hij a₂ b₂ h₂) =
      2 * ‖a₁ - a₂‖ ^ 2 + 2 * ‖b₁ - b₂‖ ^ 2 := by
  unfold hsDistSq
  have hrow : ∀ r : Fin N, r ≠ i → r ≠ j →
      ∑ c : Fin N, ‖(suNBlock i j hij a₁ b₁ h₁).1 r c - (suNBlock i j hij a₂ b₂ h₂).1 r c‖ ^ 2 = 0 :=
    fun r hri hrj => Finset.sum_eq_zero fun c _ => by simp [suNBlock, hri, hrj]
  rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin N))) (fun r _ hr => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr; exact hrow r hr.1 hr.2),
    Finset.sum_pair hij]
  have hcolI : ∑ c : Fin N, ‖(suNBlock i j hij a₁ b₁ h₁).1 i c - (suNBlock i j hij a₂ b₂ h₂).1 i c‖ ^ 2 =
      ‖a₁ - a₂‖ ^ 2 + ‖b₁ - b₂‖ ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin N))) (fun c _ hc => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc; simp [suNBlock, hc.1, hc.2]),
      Finset.sum_pair hij]; simp [suNBlock, hij.symm]
  have hcolJ : ∑ c : Fin N, ‖(suNBlock i j hij a₁ b₁ h₁).1 j c - (suNBlock i j hij a₂ b₂ h₂).1 j c‖ ^ 2 =
      ‖b₁ - b₂‖ ^ 2 + ‖a₁ - a₂‖ ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin N))) (fun c _ hc => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc; simp [suNBlock, hc.1, hc.2]),
      Finset.sum_pair hij]
    simp only [suNBlock, Matrix.of_apply, hij, hij.symm, and_self, and_false, false_and, ↓reduceIte]
    have hb : ‖-star b₁ - -star b₂‖ = ‖b₁ - b₂‖ := by
      rw [show -star b₁ - -star b₂ = -star (b₁ - b₂) by rw [star_sub]; ring, norm_neg, norm_star]
    have ha : ‖star a₁ - star a₂‖ = ‖a₁ - a₂‖ := by rw [← star_sub, norm_star]
    rw [hb, ha]
  rw [hcolI, hcolJ]; ring

lemma hsDist_suNGivens2_le {N : ℕ} (i j : Fin N) (hij : i ≠ j) (t₁ φ₁ t₂ φ₂ : ℝ) :
    hsDist N (suNGivens2 i j hij t₁ φ₁) (suNGivens2 i j hij t₂ φ₂) ≤
      2 * (|t₁ - t₂| + |φ₁ - φ₂|) := by
  have hcos : ‖(Real.cos t₁ : ℂ) - (Real.cos t₂ : ℂ)‖ ≤ |t₁ - t₂| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_sub_cos_le t₁ t₂
  have hsin : ‖(Real.sin t₁ : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I) -
      (Real.sin t₂ : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I)‖ ≤ |t₁ - t₂| + |φ₁ - φ₂| := by
    have hsp : (Real.sin t₁ : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I) -
        (Real.sin t₂ : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I) =
        ((Real.sin t₁ : ℂ) - (Real.sin t₂ : ℂ)) * Complex.exp ((φ₁ : ℂ) * Complex.I) +
        (Real.sin t₂ : ℂ) * (Complex.exp ((φ₁ : ℂ) * Complex.I) - Complex.exp ((φ₂ : ℂ) * Complex.I)) := by ring
    rw [hsp]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_sin_sub_sin_le t₁ t₂
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one t₂)).trans (norm_exp_I_sub_le φ₁ φ₂)
  unfold hsDist suNGivens2; rw [hsDistSq_suNBlock]
  have h1 : ‖(Real.cos t₁ : ℂ) - (Real.cos t₂ : ℂ)‖ ^ 2 ≤ |t₁ - t₂| ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hcos 2
  have h2 : ‖(Real.sin t₁ : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I) -
      (Real.sin t₂ : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I)‖ ^ 2 ≤ (|t₁ - t₂| + |φ₁ - φ₂|) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hsin 2
  have hsq : 2 * ‖(Real.cos t₁ : ℂ) - (Real.cos t₂ : ℂ)‖ ^ 2 +
      2 * ‖(Real.sin t₁ : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I) -
        (Real.sin t₂ : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I)‖ ^ 2 ≤
      (2 * (|t₁ - t₂| + |φ₁ - φ₂|)) ^ 2 := by
    nlinarith [abs_nonneg (t₁ - t₂), abs_nonneg (φ₁ - φ₂)]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

lemma hsDist_suNTorus_le (N : ℕ) (θ₁ θ₂ : Fin (N - 1) → ℝ) :
    hsDist N (suNTorus N θ₁) (suNTorus N θ₂) ≤ 2 * ∑ k : Fin (N - 1), |θ₁ k - θ₂ k| := by
  have hsq : hsDistSq N (suNTorus N θ₁) (suNTorus N θ₂) ≤ (2 * ∑ k : Fin (N - 1), |θ₁ k - θ₂ k|) ^ 2 := by
    unfold hsDistSq
    have hdiag : ∀ i : Fin N,
        ∑ j : Fin N, ‖(suNTorus N θ₁).1 i j - (suNTorus N θ₂).1 i j‖ ^ 2 =
          ‖suNTorusDiag N θ₁ i - suNTorusDiag N θ₂ i‖ ^ 2 := fun i => by
      rw [Finset.sum_eq_single i (fun j _ hji => by simp [suNTorus, Ne.symm hji]) (fun h => absurd (Finset.mem_univ _) h)]
      simp [suNTorus]
    simp_rw [hdiag]
    have hterm : ∀ i : Fin N, ‖suNTorusDiag N θ₁ i - suNTorusDiag N θ₂ i‖ ^ 2 ≤
        |suNAngle N θ₁ i - suNAngle N θ₂ i| ^ 2 := fun i => by
      rw [suNTorusDiag_eq, suNTorusDiag_eq]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_exp_I_sub_le _ _) 2
    refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
    cases N with
    | zero => simp
    | succ m =>
      rw [Fin.sum_univ_castSucc]
      have hcast : ∀ k : Fin m, |suNAngle (m + 1) θ₁ k.castSucc - suNAngle (m + 1) θ₂ k.castSucc| = |θ₁ k - θ₂ k| :=
        fun k => by simp [suNAngle, k.2]
      have hlast : |suNAngle (m + 1) θ₁ (Fin.last m) - suNAngle (m + 1) θ₂ (Fin.last m)| ≤
          ∑ k : Fin m, |θ₁ k - θ₂ k| := by
        have hEq : suNAngle (m + 1) θ₁ (Fin.last m) - suNAngle (m + 1) θ₂ (Fin.last m) =
            -(∑ k : Fin m, (θ₁ k - θ₂ k)) := by
          simp [suNAngle, Finset.sum_sub_distrib]; ring
        rw [hEq, abs_neg]; exact Finset.abs_sum_le_sum_abs _ _
      simp_rw [hcast]
      set S : ℝ := ∑ k : Fin m, |θ₁ k - θ₂ k|
      have hSnn : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hsumSq : ∑ k : Fin m, |θ₁ k - θ₂ k| ^ 2 ≤ S ^ 2 := by
        have hle : ∀ k : Fin m, |θ₁ k - θ₂ k| ^ 2 ≤ |θ₁ k - θ₂ k| * S := fun k => by
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun j : Fin m => |θ₁ j - θ₂ j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k))
            (abs_nonneg _)
        calc ∑ k : Fin m, |θ₁ k - θ₂ k| ^ 2
            ≤ ∑ k : Fin m, |θ₁ k - θ₂ k| * S := Finset.sum_le_sum fun k _ => hle k
          _ = S * S := (Finset.sum_mul _ _ _).symm
          _ = S ^ 2 := (sq S).symm
      have hlastSq : |suNAngle (m + 1) θ₁ (Fin.last m) - suNAngle (m + 1) θ₂ (Fin.last m)| ^ 2 ≤ S ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hlast 2
      have hR : (2 * ∑ k : Fin (m + 1 - 1), |θ₁ k - θ₂ k|) ^ 2 = 4 * S ^ 2 := by dsimp [S]; ring
      rw [hR]; nlinarith
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

lemma hsDist_givensMap_le {N : ℕ}
    (t₁ φ₁ t₂ φ₂ : { p : Fin N × Fin N // p.1.1 < p.2.1 } → ℝ) (θ₁ θ₂ : Fin (N - 1) → ℝ) :
    hsDist N (givensMap t₁ φ₁ θ₁) (givensMap t₂ φ₂ θ₂) ≤
      2 * (∑ p : { p : Fin N × Fin N // p.1.1 < p.2.1 }, (|t₁ p - t₂ p| + |φ₁ p - φ₂ p|)) +
      2 * ∑ k : Fin (N - 1), |θ₁ k - θ₂ k| := by
  have hmul : ∀ A₁ B₁ A₂ B₂ : CompactSU N,
      hsDist N (A₁ * B₁) (A₂ * B₂) ≤ hsDist N A₁ A₂ + hsDist N B₁ B₂ := fun A₁ B₁ A₂ B₂ => by
    refine (hsDist_triangle N (A₁ * B₁) (A₂ * B₁) (A₂ * B₂)).trans_eq ?_
    rw [hsDist_mul_right, hsDist_mul_left]
  have hinv : ∀ A B : CompactSU N, hsDist N A⁻¹ B⁻¹ = hsDist N A B := fun A B => by
    have h1 := hsDist_mul_right N A A⁻¹ B⁻¹
    rw [inv_mul_cancel] at h1; rw [← h1]
    have h3 := hsDist_mul_left N B 1 (B⁻¹ * A)
    rw [mul_one, ← mul_assoc, mul_inv_cancel, one_mul] at h3
    rw [← h3, hsDist_symm]
  have hfold : ∀ (l : List { p : Fin N × Fin N // p.1.1 < p.2.1 }) (A₁ A₂ : CompactSU N),
      hsDist N
        (l.foldr (fun p acc => (suNGivens2 p.1.1 p.1.2 (ne_of_lt p.2) (t₁ p) (φ₁ p))⁻¹ * acc) A₁)
        (l.foldr (fun p acc => (suNGivens2 p.1.1 p.1.2 (ne_of_lt p.2) (t₂ p) (φ₂ p))⁻¹ * acc) A₂) ≤
      (l.map fun p => 2 * (|t₁ p - t₂ p| + |φ₁ p - φ₂ p|)).sum + hsDist N A₁ A₂ := by
    intro l A₁ A₂; induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      refine (hmul _ _ _ _).trans ?_
      rw [hinv]
      linarith [hsDist_suNGivens2_le p.1.1 p.1.2 (ne_of_lt p.2) (t₁ p) (φ₁ p) (t₂ p) (φ₂ p), ih]
  refine (hfold (orderedUpperPairs N) (suNTorus N θ₁) (suNTorus N θ₂)).trans ?_
  have hsumL : ((orderedUpperPairs N).map fun p => 2 * (|t₁ p - t₂ p| + |φ₁ p - φ₂ p|)).sum =
      2 * ∑ p : { p : Fin N × Fin N // p.1.1 < p.2.1 }, (|t₁ p - t₂ p| + |φ₁ p - φ₂ p|) := by
    rw [Finset.mul_sum, ← List.sum_toFinset _ (orderedUpperPairs_nodup N)]
    congr 1; ext p; simp [mem_orderedUpperPairs]
  rw [hsumL]
  exact add_le_add le_rfl (hsDist_suNTorus_le N θ₁ θ₂)

/-! ### 2. Explicit Haar-Measure Lower Bound on Hilbert–Schmidt Balls -/

/-- Explicit strictly positive constant for the Haar ball lower bound on `CompactSU N`. -/
def suNHaarBallLowerConst (N : ℕ) : ℝ :=
  ((8 * Real.pi * ((N * N - 1 : ℕ) : ℝ) + 2)⁻¹) ^ (N * N - 1)

lemma suNHaarBallLowerConst_pos (N : ℕ) : 0 < suNHaarBallLowerConst N := by
  unfold suNHaarBallLowerConst; positivity

/-- **All-`N` Haar-Measure Lower Bound for Hilbert–Schmidt Balls (`N ≥ 2`):**
for every `N ≥ 2` and `0 < r ≤ 1`,
`(suNHaarMeasure N { U | hsDist N U 1 < r }).toReal ≥ suNHaarBallLowerConst N * r ^ (N² - 1)`. -/
theorem suNHaar_ball_ge {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    suNHaarBallLowerConst N * r ^ (N * N - 1) ≤
      (suNHaarMeasure N { U : CompactSU N | hsDist N U 1 < r }).toReal := by
  set d : ℕ := N * N - 1
  have hd_pos : 0 < d := Nat.sub_pos_of_lt (by nlinarith : 1 < N * N)
  have hd_eq : Fintype.card ({ p : Fin N × Fin N // p.1.1 < p.2.1 } ⊕
      { p : Fin N × Fin N // p.1.1 < p.2.1 } ⊕ Fin (N - 1)) = d := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    have := card_upperPairs N; omega
  let eIdx : ({ p : Fin N × Fin N // p.1.1 < p.2.1 } ⊕
      { p : Fin N × Fin N // p.1.1 < p.2.1 } ⊕ Fin (N - 1)) ≃ Fin d :=
    Fintype.equivFinOfCardEq hd_eq
  let Φ : (Fin d → ℝ) → CompactSU N := fun u =>
    givensMap (fun p => u (eIdx (Sum.inl p))) (fun p => u (eIdx (Sum.inr (Sum.inl p))))
      (fun k => u (eIdx (Sum.inr (Sum.inr k))))
  have hΦ_lip : ∀ u v : Fin d → ℝ, hsDist N (Φ u) (Φ v) ≤ 2 * ∑ α : Fin d, |u α - v α| := fun u v => by
    refine (hsDist_givensMap_le _ _ _ _ _ _).trans_eq ?_
    rw [← mul_add, ← Equiv.sum_comp eIdx (fun α => |u α - v α|), Fintype.sum_sum_type,
      Fintype.sum_sum_type, Finset.sum_add_distrib, add_assoc]
  let M_grid : ℕ := Nat.ceil (8 * Real.pi * (d : ℝ) / r) + 1
  have hM_pos : 0 < M_grid := Nat.succ_pos _
  have hM_gt : 8 * Real.pi * (d : ℝ) / r < (M_grid : ℝ) := by
    have := Nat.le_ceil (8 * Real.pi * (d : ℝ) / r); push_cast [M_grid]; linarith
  let center : (Fin d → Fin M_grid) → Fin d → ℝ := fun m α =>
    -2 * Real.pi + (4 * Real.pi / (M_grid : ℝ)) * ((m α).1 + 1 / 2)
  have hCov : (Set.univ : Set (CompactSU N)) ⊆
      ⋃ m : Fin d → Fin M_grid, { U : CompactSU N | hsDist N U (Φ (center m)) < r } := by
    intro U _
    obtain ⟨t, φ, θ, hbd, hθbd, hU⟩ := exists_givens_param hN U
    let u : Fin d → ℝ := fun α => match eIdx.symm α with
      | Sum.inl p => t p
      | Sum.inr (Sum.inl p) => φ p
      | Sum.inr (Sum.inr k) => θ k
    have hu_bd : ∀ α : Fin d, |u α| ≤ 2 * Real.pi := fun α => by
      dsimp only [u]; cases h : eIdx.symm α with
      | inl p => exact (hbd p).1
      | inr x => cases x with | inl p => exact (hbd p).2 | inr k => exact hθbd k
    have hΦu : Φ u = U := by
      rw [← hU]; dsimp only [Φ, u]
      congr 1 <;> (funext x; simp)
    have hGrid : ∀ α : Fin d, ∃ j : Fin M_grid,
        |u α - (-2 * Real.pi + (4 * Real.pi / (M_grid : ℝ)) * ((j.1 : ℝ) + 1 / 2))| ≤
          2 * Real.pi / (M_grid : ℝ) := fun α => by
      have hM0 : (0 : ℝ) < (M_grid : ℝ) := Nat.cast_pos.mpr hM_pos
      have hstep : 0 < 4 * Real.pi / (M_grid : ℝ) := by positivity
      have hu1 : -2 * Real.pi ≤ u α := by linarith [(abs_le.mp (hu_bd α)).1]
      have hu2 : u α ≤ 2 * Real.pi := (abs_le.mp (hu_bd α)).2
      let q : ℝ := (u α + 2 * Real.pi) / (4 * Real.pi / (M_grid : ℝ))
      have hq0 : 0 ≤ q := div_nonneg (by linarith) hstep.le
      have hqM : q ≤ (M_grid : ℝ) := by
        rw [div_le_iff₀ hstep]; field_simp [hM0.ne']; linarith
      let jNat : ℕ := min (Nat.floor q) (M_grid - 1)
      have hjLt : jNat < M_grid := by omega
      refine ⟨⟨jNat, hjLt⟩, ?_⟩
      have hj_lo : (jNat : ℝ) ≤ q := by
        by_cases hfl : Nat.floor q ≤ M_grid - 1
        · simp only [jNat, min_eq_left hfl]; exact Nat.floor_le hq0
        · simp only [jNat, min_eq_right (by omega : M_grid - 1 ≤ Nat.floor q)]
          have : (M_grid - 1 : ℕ) ≤ Nat.floor q := by omega
          exact (Nat.cast_le.mpr this).trans (Nat.floor_le hq0)
      have hj_hi : q ≤ (jNat : ℝ) + 1 := by
        by_cases hfl : Nat.floor q ≤ M_grid - 1
        · simp only [jNat, min_eq_left hfl]; exact (Nat.lt_floor_add_one q).le
        · simp only [jNat, min_eq_right (by omega : M_grid - 1 ≤ Nat.floor q)]
          have : ((M_grid - 1 : ℕ) : ℝ) + 1 = (M_grid : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM_pos
          linarith
      have hq_diff : |q - ((jNat : ℝ) + 1 / 2)| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
      have hEq : u α - (-2 * Real.pi + (4 * Real.pi / (M_grid : ℝ)) * ((jNat : ℝ) + 1 / 2)) =
          (4 * Real.pi / (M_grid : ℝ)) * (q - ((jNat : ℝ) + 1 / 2)) := by
        dsimp only [q]; field_simp [hstep.ne', hM0.ne']; ring
      rw [hEq, abs_mul, abs_of_pos hstep]
      calc (4 * Real.pi / (M_grid : ℝ)) * |q - ((jNat : ℝ) + 1 / 2)|
          ≤ (4 * Real.pi / (M_grid : ℝ)) * (1 / 2) := mul_le_mul_of_nonneg_left hq_diff hstep.le
        _ = 2 * Real.pi / (M_grid : ℝ) := by ring
    choose m hm using hGrid
    refine Set.mem_iUnion.mpr ⟨m, ?_⟩
    show hsDist N U (Φ (center m)) < r
    rw [← hΦu]
    refine (hΦ_lip u (center m)).trans_lt ?_
    have hsum : ∑ α : Fin d, |u α - center m α| ≤ (d : ℝ) * (2 * Real.pi / (M_grid : ℝ)) :=
      (Finset.sum_le_sum fun α _ => hm α).trans_eq (by simp)
    have hM0 : (0 : ℝ) < (M_grid : ℝ) := Nat.cast_pos.mpr hM_pos
    have hlt1 : 4 * Real.pi * (d : ℝ) / (M_grid : ℝ) < r / 2 := by
      rw [div_lt_iff₀ hM0]
      have := (div_lt_iff₀ hr0).mp hM_gt
      linarith
    have h2 : 2 * ((d : ℝ) * (2 * Real.pi / (M_grid : ℝ))) = 4 * Real.pi * (d : ℝ) / (M_grid : ℝ) := by ring
    linarith
  have hBallEq : ∀ g : CompactSU N,
      suNHaarMeasure N { U : CompactSU N | hsDist N U g < r } =
        suNHaarMeasure N { U : CompactSU N | hsDist N U 1 < r } := fun g => by
    have hmp := measurePreserving_mul_right (suNHaarMeasure N) g
    have hopen : IsOpen { U : CompactSU N | hsDist N U g < r } :=
      isOpen_lt (continuous_hsDist_right N g) continuous_const
    have hpre : (fun U => U * g) ⁻¹' { U : CompactSU N | hsDist N U g < r } =
        { U : CompactSU N | hsDist N U 1 < r } := by
      ext U; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      have := hsDist_mul_right N g U 1; rw [one_mul] at this; rw [this]
    rw [← hmp.measure_preimage hopen.measurableSet.nullMeasurableSet, hpre]
  have hle_enn : (1 : ENNReal) ≤ ((M_grid ^ d : ℕ) : ENNReal) *
      suNHaarMeasure N { U : CompactSU N | hsDist N U 1 < r } := by
    calc (1 : ENNReal) = suNHaarMeasure N Set.univ := measure_univ.symm
      _ ≤ suNHaarMeasure N (⋃ m : Fin d → Fin M_grid, { U | hsDist N U (Φ (center m)) < r }) := measure_mono hCov
      _ ≤ ∑' m : Fin d → Fin M_grid, suNHaarMeasure N { U | hsDist N U (Φ (center m)) < r } := measure_iUnion_le _
      _ = ∑ _m : Fin d → Fin M_grid, suNHaarMeasure N { U | hsDist N U 1 < r } := by
          rw [tsum_fintype]; exact Finset.sum_congr rfl fun m _ => hBallEq _
      _ = ((M_grid ^ d : ℕ) : ENNReal) * suNHaarMeasure N { U | hsDist N U 1 < r } := by
          simp [Finset.card_univ, Fintype.card_fin]
  have hle_real : (1 : ℝ) ≤ (M_grid : ℝ) ^ d * (suNHaarMeasure N { U | hsDist N U 1 < r }).toReal := by
    have hfin : ((M_grid ^ d : ℕ) : ENNReal) * suNHaarMeasure N { U | hsDist N U 1 < r } ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)
    have htr := ENNReal.toReal_mono hfin hle_enn
    rwa [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_pow] at htr
  have hM_le : (M_grid : ℝ) ≤ (8 * Real.pi * (d : ℝ) + 2) / r := by
    have hc : (Nat.ceil (8 * Real.pi * (d : ℝ) / r) : ℝ) < 8 * Real.pi * (d : ℝ) / r + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h1 : (M_grid : ℝ) ≤ 8 * Real.pi * (d : ℝ) / r + 2 := by push_cast [M_grid]; linarith
    have h2 : (2 : ℝ) ≤ 2 / r := by rw [le_div_iff₀ hr0]; linarith
    calc (M_grid : ℝ) ≤ 8 * Real.pi * (d : ℝ) / r + 2 := h1
      _ ≤ 8 * Real.pi * (d : ℝ) / r + 2 / r := by linarith
      _ = (8 * Real.pi * (d : ℝ) + 2) / r := (add_div _ _ _).symm
  have hMpow_pos : 0 < (M_grid : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr hM_pos) d
  have hInv : ((M_grid : ℝ) ^ d)⁻¹ ≤ (suNHaarMeasure N { U | hsDist N U 1 < r }).toReal := by
    rw [inv_le_iff_one_le_mul₀' hMpow_pos]; exact hle_real
  refine le_trans ?_ hInv
  unfold suNHaarBallLowerConst
  rw [show ((8 * Real.pi * (d : ℝ) + 2)⁻¹) ^ d * r ^ d = (((8 * Real.pi * (d : ℝ) + 2) / r) ^ d)⁻¹ by
      rw [div_pow, inv_div, ← mul_pow, inv_mul_eq_div, div_pow, div_eq_mul_inv, mul_comm]]
  exact inv_anti₀ hMpow_pos (pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le d)

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
