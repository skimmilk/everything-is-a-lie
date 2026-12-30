/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.SUNEigenvalueGap

/-!
# All-`N` Off-Central Commutator Haar Packing and Gaussian Integral Bounds on `CompactSU N`

Establishes the uniform-in-`W` commutator suppression bound for every non-central holonomy
`W ∈ badRegion N (sectorRadius2 N)` (`N ≥ 2`):

1. **Off-Diagonal Lie Directions (`commLieElem`):** `2 (N - 1)` real Lie directions supported on
   the eigenvalue-gap root pairs `P ⊆ S₁ × S₁ᶜ` from `exists_eigenvalue_gap_partition`.
2. **Three-Line Commutator Packing Identity (`hsDist_comm_suNExp_ge`):**
   `(δ / 2) * matHSNorm (X - Y) ≤ hsDist N (D * (A * B⁻¹)) ((A * B⁻¹) * D)`.
3. **Commutator Ball Upper Bound (`suN_commutator_ball_le`):**
   `μ_Haar({ V | hsDist N (W * V) (V * W) < r }) ≤ (512 N / (commGap N)²)^{2(N - 1)} * r^{2(N - 1)}`.
4. **Commutator Gaussian Integral Bound (`suN_commutator_integral_le`):**
   `∫ V, exp(-(γ / (2 N)) hsDistSq N (W * V) (V * W)) dV ≤ suNCommIntegralConst N * γ^{-(N - 1)}`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D

open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
open MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

/-- Skew-Hermitian traceless matrix supported strictly on the off-diagonal block pairs `P ⊆ S₁ × S₁ᶜ`. -/
def commLieElem {N : ℕ} (P : Finset (Fin N × Fin N))
    (a b : { p // p ∈ P } → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j =>
    if h : (i, j) ∈ P then (a ⟨(i, j), h⟩ : ℂ) + Complex.I * (b ⟨(i, j), h⟩ : ℂ)
    else if h' : (j, i) ∈ P then -(a ⟨(j, i), h'⟩ : ℂ) + Complex.I * (b ⟨(j, i), h'⟩ : ℂ)
    else 0

private lemma commLieElem_disj {N : ℕ} {S₁ : Finset (Fin N)} {P : Finset (Fin N × Fin N)}
    (hSep : ∀ p ∈ P, p.1 ∈ S₁ ∧ p.2 ∉ S₁) {i j : Fin N} (h : (i, j) ∈ P) : (j, i) ∉ P := fun h' =>
  (hSep _ h).2 (hSep _ h').1

private lemma commLieElem_diag_zero {N : ℕ} {S₁ : Finset (Fin N)} {P : Finset (Fin N × Fin N)}
    (hSep : ∀ p ∈ P, p.1 ∈ S₁ ∧ p.2 ∉ S₁) (a b : { p // p ∈ P } → ℝ) (i : Fin N) :
    commLieElem P a b i i = 0 := by
  have hni : (i, i) ∉ P := fun h => (hSep _ h).2 (hSep _ h).1
  simp [commLieElem, hni]

private lemma commLieElem_skew {N : ℕ} {S₁ : Finset (Fin N)} {P : Finset (Fin N × Fin N)}
    (hSep : ∀ p ∈ P, p.1 ∈ S₁ ∧ p.2 ∉ S₁) (a b : { p // p ∈ P } → ℝ) :
    (commLieElem P a b)ᴴ = -commLieElem P a b := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def]
  unfold commLieElem
  by_cases h1 : (i, j) ∈ P
  · have h2 := commLieElem_disj hSep h1
    simp [h1, h2, Complex.conj_I]; ring
  · by_cases h2 : (j, i) ∈ P
    · simp [h1, h2, Complex.conj_I]; ring
    · simp [h1, h2]

private lemma commLieElem_trace {N : ℕ} {S₁ : Finset (Fin N)} {P : Finset (Fin N × Fin N)}
    (hSep : ∀ p ∈ P, p.1 ∈ S₁ ∧ p.2 ∉ S₁) (a b : { p // p ∈ P } → ℝ) :
    (commLieElem P a b).trace = 0 := by
  simp [Matrix.trace, Matrix.diag, commLieElem_diag_zero hSep]

private lemma commLieElem_sub {N : ℕ} {P : Finset (Fin N × Fin N)}
    (a₁ b₁ a₂ b₂ : { p // p ∈ P } → ℝ) :
    commLieElem P a₁ b₁ - commLieElem P a₂ b₂ =
      commLieElem P (fun p => a₁ p - a₂ p) (fun p => b₁ p - b₂ p) := by
  ext i j; simp only [Matrix.sub_apply]; unfold commLieElem
  by_cases h1 : (i, j) ∈ P
  · simp [h1]; ring
  · by_cases h2 : (j, i) ∈ P
    · simp [h1, h2]; ring
    · simp [h1, h2]

private lemma commLieElem_hsNorm_bounds {N : ℕ} {S₁ : Finset (Fin N)} {P : Finset (Fin N × Fin N)}
    (hSep : ∀ p ∈ P, p.1 ∈ S₁ ∧ p.2 ∉ S₁) (a b : { p // p ∈ P } → ℝ) :
    (∀ p, |a p| ≤ matHSNorm (commLieElem P a b) ∧ |b p| ≤ matHSNorm (commLieElem P a b)) ∧
    (∀ M : ℝ, 0 ≤ M → (∀ p, |a p| ≤ M ∧ |b p| ≤ M) → P.card ≤ N →
      matHSNorm (commLieElem P a b) ≤ 2 * (N : ℝ) * M) := by
  have hent : ∀ (x y : ℝ), ‖(x : ℂ) + Complex.I * (y : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  refine ⟨fun p => ?_, fun M hM hab hPcard => ?_⟩
  · have hp := norm_entry_le_matHSNorm (commLieElem P a b) p.1.1 p.1.2
    have hval : commLieElem P a b p.1.1 p.1.2 = (a p : ℂ) + Complex.I * (b p : ℂ) := by
      unfold commLieElem; simp [p.2]
    rw [hval] at hp
    have hre : |a p| ≤ ‖(a p : ℂ) + Complex.I * (b p : ℂ)‖ := by
      simpa using Complex.abs_re_le_norm ((a p : ℂ) + Complex.I * (b p : ℂ))
    have him : |b p| ≤ ‖(a p : ℂ) + Complex.I * (b p : ℂ)‖ := by
      simpa using Complex.abs_im_le_norm ((a p : ℂ) + Complex.I * (b p : ℂ))
    exact ⟨hre.trans hp, him.trans hp⟩
  · have hsq : matHSNormSq (commLieElem P a b) ≤ (2 * (N : ℝ) * M) ^ 2 := by
      have hterm : ∀ i j : Fin N, ‖commLieElem P a b i j‖ ^ 2 ≤
          (if (i, j) ∈ P then 2 * M ^ 2 else 0) + (if (j, i) ∈ P then 2 * M ^ 2 else 0) := fun i j => by
        unfold commLieElem
        by_cases h1 : (i, j) ∈ P
        · have h2 := commLieElem_disj hSep h1
          simp only [h1, h2, ↓reduceDIte, ↓reduceIte, add_zero, hent]
          have hA : a ⟨(i, j), h1⟩ ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hab ⟨(i, j), h1⟩).1 2
          have hB : b ⟨(i, j), h1⟩ ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hab ⟨(i, j), h1⟩).2 2
          linarith
        · by_cases h2 : (j, i) ∈ P
          · simp only [h1, h2, ↓reduceDIte, ↓reduceIte, zero_add]
            have hnorm : ‖-(a ⟨(j, i), h2⟩ : ℂ) + Complex.I * (b ⟨(j, i), h2⟩ : ℂ)‖ ^ 2 =
                (-a ⟨(j, i), h2⟩) ^ 2 + (b ⟨(j, i), h2⟩) ^ 2 := by
              rw [show -(a ⟨(j, i), h2⟩ : ℂ) = ((-a ⟨(j, i), h2⟩ : ℝ) : ℂ) by push_cast; rfl]; exact hent _ _
            rw [hnorm, neg_sq]
            have hA : a ⟨(j, i), h2⟩ ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hab ⟨(j, i), h2⟩).1 2
            have hB : b ⟨(j, i), h2⟩ ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hab ⟨(j, i), h2⟩).2 2
            linarith
          · simp [h1, h2]
      unfold matHSNormSq
      refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j).trans ?_
      simp_rw [Finset.sum_add_distrib]
      have h1 : ∑ i : Fin N, ∑ j : Fin N, (if (i, j) ∈ P then (2 * M ^ 2 : ℝ) else 0) =
          (P.card : ℝ) * (2 * M ^ 2) := by
        rw [← Fintype.sum_prod_type', Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ i : Fin N, ∑ j : Fin N, (if (j, i) ∈ P then (2 * M ^ 2 : ℝ) else 0) =
          (P.card : ℝ) * (2 * M ^ 2) := by
        rw [Finset.sum_comm, ← Fintype.sum_prod_type', Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      rw [h1, h2]
      have hPN : (P.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hPcard
      have hN1 : (P.card : ℝ) ≤ (N : ℝ) ^ 2 := hPN.trans (by
        rcases Nat.eq_zero_or_pos N with rfl | hpos
        · simp
        · have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hpos
          nlinarith)
      nlinarith [sq_nonneg M]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

private lemma matHSNorm_comm_diag_ge {N : ℕ} {S₁ : Finset (Fin N)} {P : Finset (Fin N × Fin N)}
    (hSep : ∀ p ∈ P, p.1 ∈ S₁ ∧ p.2 ∉ S₁) {θ : Fin (N - 1) → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hGap : ∀ i ∈ S₁, ∀ j ∉ S₁, δ ≤ ‖suNTorusDiag N θ i - suNTorusDiag N θ j‖)
    (a b : { p // p ∈ P } → ℝ) :
    δ * matHSNorm (commLieElem P a b) ≤
      matHSNorm ((suNTorus N θ).1 * commLieElem P a b - commLieElem P a b * (suNTorus N θ).1) := by
  let X := commLieElem P a b
  have hsq : δ ^ 2 * matHSNormSq X ≤ matHSNormSq ((suNTorus N θ).1 * X - X * (suNTorus N θ).1) := by
    unfold matHSNormSq; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hent : ((suNTorus N θ).1 * X - X * (suNTorus N θ).1) i j =
        (suNTorusDiag N θ i - suNTorusDiag N θ j) * X i j := by
      change (Matrix.diagonal (suNTorusDiag N θ) * X - X * Matrix.diagonal (suNTorusDiag N θ)) i j = _
      simp [Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
    rw [hent, norm_mul, mul_pow]
    by_cases h1 : (i, j) ∈ P
    · have hg := hGap i (hSep _ h1).1 j (hSep _ h1).2
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ hg 2) (sq_nonneg _)
    · by_cases h2 : (j, i) ∈ P
      · have hg := hGap j (hSep _ h2).1 i (hSep _ h2).2
        rw [norm_sub_rev] at hg
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ hg 2) (sq_nonneg _)
      · have hx0 : X i j = 0 := by simp [X, commLieElem, h1, h2]
        simp [hx0]
  unfold matHSNorm
  rw [← Real.sqrt_sq hδ, ← Real.sqrt_mul (sq_nonneg δ)]
  exact Real.sqrt_le_sqrt hsq

private lemma group_conj_mul_left {G : Type*} [Group G] (V W U : G) :
    V * W * V⁻¹ * (V * U * V⁻¹) = V * (W * U) * V⁻¹ := by group

private lemma group_conj_mul_right {G : Type*} [Group G] (V W U : G) :
    V * U * V⁻¹ * (V * W * V⁻¹) = V * (U * W) * V⁻¹ := by group

private lemma group_comm_left_step {G : Type*} [Group G] (A D U : G) :
    A⁻¹ * (D * (A * U)) * U⁻¹ = A⁻¹ * D * A ∧ A⁻¹ * ((A * U) * D) * U⁻¹ = U * D * U⁻¹ :=
  ⟨by group, by group⟩

private lemma group_comm_diff_step {G : Type*} [Group G] (A B D : G) :
    A * (A⁻¹ * D * A) * B⁻¹ = D * (A * B⁻¹) ∧ A * (B⁻¹ * D * B) * B⁻¹ = (A * B⁻¹) * D :=
  ⟨by group, by group⟩

private lemma group_mul_cancel_r {G : Type*} [Group G] (D A B : G) :
    D * (A * B⁻¹) * B = D * A := by group

private lemma matHSNorm_suNExp_sub_one_le {N : ℕ} {Y : Matrix (Fin N) (Fin N) ℂ}
    (hYs : Yᴴ = -Y) (hYt : Y.trace = 0) {R : ℝ} (hR0 : 0 ≤ R) (hR2 : R ≤ 1 / 2)
    (hY : matHSNorm Y ≤ R) :
    matHSNorm ((suNExp Y hYs hYt).1 - 1) ≤ 2 * R := by
  have h0s : (0 : Matrix (Fin N) (Fin N) ℂ)ᴴ = -0 := by simp
  have h0t : (0 : Matrix (Fin N) (Fin N) ℂ).trace = 0 := by simp
  have h0exp : (suNExp (0 : Matrix (Fin N) (Fin N) ℂ) h0s h0t).1 = 1 := by
    change matExpSeries (0 : Matrix (Fin N) (Fin N) ℂ) = 1
    ext i j; unfold matExpSeries
    rw [tsum_eq_single 0]
    · simp
    · intro k hk; simp [zero_pow hk]
  have hdiff := matHSNorm_suNExp_sub_sub_le hYs hYt h0s h0t hR0 hR2 hY (by rw [matHSNorm_zero]; exact hR0)
  rw [h0exp, sub_zero] at hdiff
  have htri : matHSNorm ((suNExp Y hYs hYt).1 - 1) ≤
      matHSNorm ((suNExp Y hYs hYt).1 - 1 - Y) + matHSNorm Y := by
    have hEq : (suNExp Y hYs hYt).1 - 1 = ((suNExp Y hYs hYt).1 - 1 - Y) + Y := by abel
    conv_lhs => rw [hEq]
    exact matHSNorm_add_le _ _
  nlinarith [matHSNorm_nonneg Y]

/-- Three-line commutator packing lower bound:
`D * A - A * B⁻¹ * D * B = [D, A - B] - (A - B) * (B⁻¹ * D * B - D)` gives
`(δ / 2) * matHSNorm (X - Y) ≤ hsDist N (D * (A * B⁻¹)) ((A * B⁻¹) * D)`. -/
private lemma hsDist_comm_suNExp_ge {N : ℕ} (D : CompactSU N) {δ R : ℝ}
    (hR_nn : 0 ≤ R) (hR4 : R ≤ 1 / 4) (h12R : 12 * R ≤ δ / 2)
    {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hXs : Xᴴ = -X) (hXt : X.trace = 0) (hYs : Yᴴ = -Y) (hYt : Y.trace = 0)
    (hX : matHSNorm X ≤ R) (hY : matHSNorm Y ≤ R)
    (hComm : δ * matHSNorm (X - Y) ≤ matHSNorm (D.1 * (X - Y) - (X - Y) * D.1)) :
    (δ / 2) * matHSNorm (X - Y) ≤
      hsDist N (D * (suNExp X hXs hXt * (suNExp Y hYs hYt)⁻¹))
        ((suNExp X hXs hXt * (suNExp Y hYs hYt)⁻¹) * D) := by
  let A : CompactSU N := suNExp X hXs hXt
  let B : CompactSU N := suNExp Y hYs hYt
  have hDist : hsDist N (D * (A * B⁻¹)) ((A * B⁻¹) * D) =
      matHSNorm (D.1 * A.1 - A.1 * B⁻¹.1 * D.1 * B.1) := by
    rw [← hsDist_mul_right N B (D * (A * B⁻¹)) ((A * B⁻¹) * D)]
    have hL : D * (A * B⁻¹) * B = D * A := group_mul_cancel_r D A B
    rw [hL]; unfold hsDist hsDistSq matHSNorm matHSNormSq; rfl
  rw [hDist]
  let E : Matrix (Fin N) (Fin N) ℂ := (A.1 - B.1) - (X - Y)
  have hBB : B.1 * B⁻¹.1 = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp B.2).1.2
  have hId : D.1 * A.1 - A.1 * B⁻¹.1 * D.1 * B.1 =
      (D.1 * (X - Y) - (X - Y) * D.1) +
        (D.1 * E - E * D.1) - (A.1 - B.1) * (B⁻¹.1 * D.1 * B.1 - D.1) := by
    have hAB : A.1 - B.1 = (X - Y) + E := by dsimp only [E]; abel
    have h1 : (D.1 * (A.1 - B.1) - (A.1 - B.1) * D.1) - (A.1 - B.1) * (B⁻¹.1 * D.1 * B.1 - D.1) =
        D.1 * A.1 - A.1 * B⁻¹.1 * D.1 * B.1 := by
      calc (D.1 * (A.1 - B.1) - (A.1 - B.1) * D.1) - (A.1 - B.1) * (B⁻¹.1 * D.1 * B.1 - D.1)
          = D.1 * A.1 - D.1 * B.1 - A.1 * D.1 + B.1 * D.1 -
              A.1 * (B⁻¹.1 * D.1 * B.1) + B.1 * (B⁻¹.1 * D.1 * B.1) + A.1 * D.1 - B.1 * D.1 := by
            noncomm_ring
        _ = D.1 * A.1 - D.1 * B.1 - A.1 * B⁻¹.1 * D.1 * B.1 + (B.1 * B⁻¹.1) * D.1 * B.1 := by
            simp only [Matrix.mul_assoc]; abel
        _ = D.1 * A.1 - A.1 * B⁻¹.1 * D.1 * B.1 := by rw [hBB, Matrix.one_mul]; abel
    rw [← h1, hAB]; noncomm_ring
  have hE : matHSNorm E ≤ 2 * R * matHSNorm (X - Y) :=
    matHSNorm_suNExp_sub_sub_le hXs hXt hYs hYt hR_nn (by linarith) hX hY
  have hErr1 : matHSNorm (D.1 * E - E * D.1) ≤ 4 * R * matHSNorm (X - Y) := by
    have h1 := matHSNorm_sub_le (D.1 * E) (E * D.1)
    rw [matHSNorm_suN_mul D E, matHSNorm_mul_suN E D] at h1; linarith
  have hAB_bd : matHSNorm (A.1 - B.1) ≤ 2 * matHSNorm (X - Y) := by
    have h1 : A.1 - B.1 = (X - Y) + E := by dsimp only [E]; abel
    rw [h1]
    have h2 : matHSNorm ((X - Y) + E) ≤ matHSNorm (X - Y) + 2 * R * matHSNorm (X - Y) :=
      (matHSNorm_add_le (X - Y) E).trans (add_le_add le_rfl hE)
    nlinarith [matHSNorm_nonneg (X - Y)]
  have hConj_bd : matHSNorm (B⁻¹.1 * D.1 * B.1 - D.1) ≤ 4 * R := by
    have hBinv : B.1 * (B⁻¹.1 * D.1 * B.1 - D.1) = D.1 * B.1 - B.1 * D.1 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hBB, Matrix.one_mul]
    rw [← matHSNorm_suN_mul B, hBinv]
    have h2 : D.1 * B.1 - B.1 * D.1 = D.1 * (B.1 - 1) - (B.1 - 1) * D.1 := by noncomm_ring
    rw [h2]
    have h3 : matHSNorm (D.1 * (B.1 - 1) - (B.1 - 1) * D.1) ≤ 2 * matHSNorm (B.1 - 1) := by
      have := matHSNorm_sub_le (D.1 * (B.1 - 1)) ((B.1 - 1) * D.1)
      rw [matHSNorm_suN_mul D, matHSNorm_mul_suN _ D] at this; linarith
    have hB1 : matHSNorm (B.1 - 1) ≤ 2 * R := matHSNorm_suNExp_sub_one_le hYs hYt hR_nn (by linarith) hY
    linarith
  have hErr2 : matHSNorm ((A.1 - B.1) * (B⁻¹.1 * D.1 * B.1 - D.1)) ≤ 8 * R * matHSNorm (X - Y) := by
    have h1 := matHSNorm_mul_le (A.1 - B.1) (B⁻¹.1 * D.1 * B.1 - D.1)
    have h2 : matHSNorm (A.1 - B.1) * matHSNorm (B⁻¹.1 * D.1 * B.1 - D.1) ≤
        (2 * matHSNorm (X - Y)) * (4 * R) :=
      mul_le_mul hAB_bd hConj_bd (matHSNorm_nonneg _) (mul_nonneg (by norm_num) (matHSNorm_nonneg _))
    linarith
  have hTri : matHSNorm (D.1 * (X - Y) - (X - Y) * D.1) ≤
      matHSNorm (D.1 * A.1 - A.1 * B⁻¹.1 * D.1 * B.1) +
        matHSNorm (D.1 * E - E * D.1) +
        matHSNorm ((A.1 - B.1) * (B⁻¹.1 * D.1 * B.1 - D.1)) := by
    have hrev : D.1 * (X - Y) - (X - Y) * D.1 =
        (D.1 * A.1 - A.1 * B⁻¹.1 * D.1 * B.1) +
          (-(D.1 * E - E * D.1)) + (A.1 - B.1) * (B⁻¹.1 * D.1 * B.1 - D.1) := by
      rw [hId]; abel
    rw [hrev]
    have h1 := matHSNorm_add_le
      ((D.1 * A.1 - A.1 * B⁻¹.1 * D.1 * B.1) + -(D.1 * E - E * D.1))
      ((A.1 - B.1) * (B⁻¹.1 * D.1 * B.1 - D.1))
    have h2 := matHSNorm_add_le (D.1 * A.1 - A.1 * B⁻¹.1 * D.1 * B.1) (-(D.1 * E - E * D.1))
    rw [matHSNorm_neg] at h2; linarith
  nlinarith [matHSNorm_nonneg (X - Y)]

private lemma continuous_hsDist_comm (N : ℕ) (W : CompactSU N) :
    Continuous (fun V : CompactSU N => hsDist N (W * V) (V * W)) := by
  have hL : ∀ i j : Fin N, Continuous (fun V : CompactSU N => (W * V).1 i j) := fun i j => by
    change Continuous fun V : CompactSU N => ∑ k : Fin N, W.1 i k * V.1 k j
    exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_suN_entry N k j)
  have hR : ∀ i j : Fin N, Continuous (fun V : CompactSU N => (V * W).1 i j) := fun i j => by
    change Continuous fun V : CompactSU N => ∑ k : Fin N, V.1 i k * W.1 k j
    exact continuous_finsetSum _ fun k _ => (continuous_suN_entry N i k).mul continuous_const
  exact Real.continuous_sqrt.comp <| continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_norm.comp ((hL i j).sub (hR i j))).pow 2

/-- **All-`N` Commutator Haar-Ball Upper Bound (`N ≥ 2`):**
uniformly over all non-central `W ∈ badRegion N (sectorRadius2 N)` and `r > 0`,
`μ_Haar({ V | hsDist N (W * V) (V * W) < r }) ≤ (512 N / (commGap N)²)^{2(N - 1)} * r^{2(N - 1)}`. -/
theorem suN_commutator_ball_le {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {W : CompactSU N} (hW : W ∈ badRegion N (sectorRadius2 N)) {r : ℝ} (hr : 0 < r) :
    (suNHaarMeasure N { V : CompactSU N | hsDist N (W * V) (V * W) < r }).toReal ≤
      (512 * (N : ℝ) / (commGap N) ^ 2) ^ (2 * (N - 1)) * r ^ (2 * (N - 1)) := by
  classical
  obtain ⟨V₀, θ, S₁, P, hV₀, hPcard, hSep, hGap⟩ := exists_eigenvalue_gap_partition hN hW
  let D : CompactSU N := suNTorus N θ
  have hContD : Continuous (fun V : CompactSU N => hsDist N (D * V) (V * D)) :=
    continuous_hsDist_comm N D
  have hOpenD : MeasurableSet { V : CompactSU N | hsDist N (D * V) (V * D) < r } :=
    (isOpen_lt hContD continuous_const).measurableSet
  have hMeasEq : suNHaarMeasure N { V : CompactSU N | hsDist N (W * V) (V * W) < r } =
      suNHaarMeasure N { V : CompactSU N | hsDist N (D * V) (V * D) < r } := by
    have hmp := measurePreserving_left_right_mul_suN N V₀ V₀⁻¹
    have hset : (fun V : CompactSU N => V₀ * V * V₀⁻¹) ⁻¹'
        { V : CompactSU N | hsDist N (D * V) (V * D) < r } =
        { V : CompactSU N | hsDist N (W * V) (V * W) < r } := by
      ext V; change hsDist N (D * (V₀ * V * V₀⁻¹)) ((V₀ * V * V₀⁻¹) * D) < r ↔ hsDist N (W * V) (V * W) < r
      dsimp only [D]; rw [← hV₀]
      rw [group_conj_mul_left, group_conj_mul_right, hsDist_conj]
    rw [← hset, hmp.measure_preimage hOpenD.nullMeasurableSet]
  rw [hMeasEq]
  set δ : ℝ := commGap N
  have hδ_pos : 0 < δ := commGap_pos hN
  have hδ_le1 : δ ≤ 1 := commGap_le_one hN
  set d : ℕ := 2 * (N - 1)
  by_cases hbig : 1 ≤ 256 * (N : ℝ) * r / δ ^ 2
  · have h1 : (suNHaarMeasure N { V : CompactSU N | hsDist N (D * V) (V * D) < r }).toReal ≤ 1 := by
      have hle : suNHaarMeasure N { V : CompactSU N | hsDist N (D * V) (V * D) < r } ≤ 1 :=
        (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle
    have h2 : 1 ≤ 512 * (N : ℝ) / δ ^ 2 * r := by
      have h3 : 256 * (N : ℝ) * r / δ ^ 2 ≤ 512 * (N : ℝ) / δ ^ 2 * r := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity)
      linarith
    exact h1.trans (by rw [← mul_pow]; exact one_le_pow₀ h2)
  · push Not at hbig
    let K : ℕ := Nat.floor (δ ^ 2 / (256 * (N : ℝ) * r))
    have hK_ge1 : 1 ≤ K := by
      have h1 : (1 : ℝ) ≤ δ ^ 2 / (256 * (N : ℝ) * r) := by
        rw [one_le_div (by positivity)]
        have := (div_lt_one (by positivity : (0 : ℝ) < δ ^ 2)).mp hbig; linarith
      exact Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr h1).ne'
    have hK_gt : δ ^ 2 / (512 * (N : ℝ) * r) ≤ (K : ℝ) := by
      have hfl := Nat.lt_floor_add_one (δ ^ 2 / (256 * (N : ℝ) * r))
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge1
      have h3 : δ ^ 2 / (512 * (N : ℝ) * r) = (δ ^ 2 / (256 * (N : ℝ) * r)) / 2 := by ring
      linarith
    have hK_le : (K : ℝ) ≤ δ ^ 2 / (256 * (N : ℝ) * r) := Nat.floor_le (by positivity)
    have hd_eq : Fintype.card ({ p // p ∈ P } ⊕ { p // p ∈ P }) = d := by
      simp only [Fintype.card_sum, Fintype.card_coe, hPcard]; omega
    let eIdx : ({ p // p ∈ P } ⊕ { p // p ∈ P }) ≃ Fin d := Fintype.equivFinOfCardEq hd_eq
    let step : ℝ := 4 * r / δ
    have hstep_pos : 0 < step := by positivity
    let Xof : (Fin d → Fin K) → Matrix (Fin N) (Fin N) ℂ := fun m =>
      commLieElem P
        (fun p => step * ((m (eIdx (Sum.inl p))).1 : ℝ))
        (fun p => step * ((m (eIdx (Sum.inr p))).1 : ℝ))
    have hXnorm : ∀ m, matHSNorm (Xof m) ≤ δ / 32 := fun m => by
      have hbd : ∀ j : Fin K, |step * (j.1 : ℝ)| ≤ δ / (64 * (N : ℝ)) := fun j => by
        rw [abs_of_nonneg (by positivity)]
        have hjK : (j.1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast j.2.le
        have h1 : step * (j.1 : ℝ) ≤ step * (δ ^ 2 / (256 * (N : ℝ) * r)) :=
          mul_le_mul_of_nonneg_left (hjK.trans hK_le) hstep_pos.le
        have h2 : step * (δ ^ 2 / (256 * (N : ℝ) * r)) = δ / (64 * (N : ℝ)) := by
          dsimp only [step]
          have hN0 : (N : ℝ) ≠ 0 := by positivity
          field_simp [hδ_pos.ne', hr.ne', hN0]; ring
        linarith
      refine ((commLieElem_hsNorm_bounds hSep _ _).2 (δ / (64 * (N : ℝ))) (by positivity)
        (fun p => ⟨hbd _, hbd _⟩) (by omega)).trans_eq ?_
      have hN0 : (N : ℝ) ≠ 0 := by positivity
      field_simp [hN0]; ring
    let g : (Fin d → Fin K) → CompactSU N := fun m =>
      (suNExp (Xof m) (commLieElem_skew hSep _ _) (commLieElem_trace hSep _ _))⁻¹
    have hPack := haar_le_of_disjoint_translates
      { V : CompactSU N | hsDist N (D * V) (V * D) < r } hOpenD g fun m₁ m₂ hne U h1 h2 => by
      have hdiff : ∃ α : Fin d, m₁ α ≠ m₂ α := by
        by_contra h; push Not at h; exact hne (funext h)
      obtain ⟨α, hα⟩ := hdiff
      have hstep_le : step ≤ matHSNorm (Xof m₁ - Xof m₂) := by
        have hsub := commLieElem_sub (P := P)
          (fun p => step * ((m₁ (eIdx (Sum.inl p))).1 : ℝ))
          (fun p => step * ((m₁ (eIdx (Sum.inr p))).1 : ℝ))
          (fun p => step * ((m₂ (eIdx (Sum.inl p))).1 : ℝ))
          (fun p => step * ((m₂ (eIdx (Sum.inr p))).1 : ℝ))
        have hge1 : (1 : ℝ) ≤ |((m₁ α).1 : ℝ) - ((m₂ α).1 : ℝ)| := by
          have hv : (m₁ α).1 ≠ (m₂ α).1 := fun h => hα (Fin.ext h)
          rcases lt_or_gt_of_ne hv with hlt | hgt
          · have h1 : ((m₁ α).1 : ℝ) + 1 ≤ ((m₂ α).1 : ℝ) := by exact_mod_cast hlt
            rw [abs_of_neg (by linarith)]; linarith
          · have h1 : ((m₂ α).1 : ℝ) + 1 ≤ ((m₁ α).1 : ℝ) := by exact_mod_cast hgt
            rw [abs_of_pos (by linarith)]; linarith
        have hst : step ≤ |step * ((m₁ α).1 : ℝ) - step * ((m₂ α).1 : ℝ)| := by
          rw [← mul_sub, abs_mul, abs_of_pos hstep_pos]; nlinarith
        dsimp only [Xof]; rw [hsub]
        let da : { p // p ∈ P } → ℝ := fun p => step * ((m₁ (eIdx (Sum.inl p))).1 : ℝ) - step * ((m₂ (eIdx (Sum.inl p))).1 : ℝ)
        let db : { p // p ∈ P } → ℝ := fun p => step * ((m₁ (eIdx (Sum.inr p))).1 : ℝ) - step * ((m₂ (eIdx (Sum.inr p))).1 : ℝ)
        have hbd := (commLieElem_hsNorm_bounds hSep da db).1
        cases h : eIdx.symm α with
        | inl p =>
          have hαp : eIdx (Sum.inl p) = α := by rw [← h, Equiv.apply_symm_apply]
          exact hst.trans (by simpa [hαp, da, db] using (hbd p).1)
        | inr p =>
          have hαp : eIdx (Sum.inr p) = α := by rw [← h, Equiv.apply_symm_apply]
          exact hst.trans (by simpa [hαp, da, db] using (hbd p).2)
      let A := suNExp (Xof m₁) (commLieElem_skew hSep _ _) (commLieElem_trace hSep _ _)
      let B := suNExp (Xof m₂) (commLieElem_skew hSep _ _) (commLieElem_trace hSep _ _)
      have hdist_ge : 2 * r ≤ hsDist N (D * (A * B⁻¹)) ((A * B⁻¹) * D) := by
        have hsub := commLieElem_sub (P := P)
          (fun p => step * ((m₁ (eIdx (Sum.inl p))).1 : ℝ))
          (fun p => step * ((m₁ (eIdx (Sum.inr p))).1 : ℝ))
          (fun p => step * ((m₂ (eIdx (Sum.inl p))).1 : ℝ))
          (fun p => step * ((m₂ (eIdx (Sum.inr p))).1 : ℝ))
        have hComm : δ * matHSNorm (Xof m₁ - Xof m₂) ≤
            matHSNorm (D.1 * (Xof m₁ - Xof m₂) - (Xof m₁ - Xof m₂) * D.1) := by
          dsimp only [Xof]; rw [hsub]; exact matHSNorm_comm_diag_ge hSep hδ_pos.le hGap _ _
        have hG := hsDist_comm_suNExp_ge D (R := δ / 32) (by positivity) (by linarith) (by linarith)
          (commLieElem_skew hSep _ _) (commLieElem_trace hSep _ _)
          (commLieElem_skew hSep _ _) (commLieElem_trace hSep _ _)
          (hXnorm m₁) (hXnorm m₂) hComm
        have h2r : 2 * r = (δ / 2) * step := by dsimp only [step]; field_simp [hδ_pos.ne']; ring
        have hmul := mul_le_mul_of_nonneg_left hstep_le (by positivity : (0 : ℝ) ≤ δ / 2)
        linarith
      have hdist_lt : hsDist N (D * (A * B⁻¹)) ((A * B⁻¹) * D) < 2 * r := by
        have hA' : hsDist N (A⁻¹ * D * A) (U * D * U⁻¹) < r := by
          have h1' : hsDist N (D * (A * U)) ((A * U) * D) < r := by simpa [g, A, inv_inv] using h1
          have hL := hsDist_mul_left N A⁻¹ (D * (A * U)) ((A * U) * D)
          have hR := hsDist_mul_right N U⁻¹ (A⁻¹ * (D * (A * U))) (A⁻¹ * ((A * U) * D))
          rw [(group_comm_left_step A D U).1, (group_comm_left_step A D U).2] at hR; rw [hR, hL]; exact h1'
        have hB' : hsDist N (B⁻¹ * D * B) (U * D * U⁻¹) < r := by
          have h2' : hsDist N (D * (B * U)) ((B * U) * D) < r := by simpa [g, B, inv_inv] using h2
          have hL := hsDist_mul_left N B⁻¹ (D * (B * U)) ((B * U) * D)
          have hR := hsDist_mul_right N U⁻¹ (B⁻¹ * (D * (B * U))) (B⁻¹ * ((B * U) * D))
          rw [(group_comm_left_step B D U).1, (group_comm_left_step B D U).2] at hR; rw [hR, hL]; exact h2'
        have htri : hsDist N (A⁻¹ * D * A) (B⁻¹ * D * B) < 2 * r := by
          have := hsDist_triangle N (A⁻¹ * D * A) (U * D * U⁻¹) (B⁻¹ * D * B)
          rw [hsDist_symm N (U * D * U⁻¹) (B⁻¹ * D * B)] at this; linarith
        have hEq : hsDist N (D * (A * B⁻¹)) ((A * B⁻¹) * D) = hsDist N (A⁻¹ * D * A) (B⁻¹ * D * B) := by
          rw [← hsDist_mul_left N A (A⁻¹ * D * A) (B⁻¹ * D * B),
            ← hsDist_mul_right N B⁻¹ (A * (A⁻¹ * D * A)) (A * (B⁻¹ * D * B)),
            (group_comm_diff_step A B D).1, (group_comm_diff_step A B D).2]
        rw [hEq]; exact htri
      linarith
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hPack
    have hKpow : (δ ^ 2 / (512 * (N : ℝ) * r)) ^ d ≤ (K : ℝ) ^ d :=
      pow_le_pow_left₀ (by positivity) hK_gt d
    have hKpos : 0 < (K : ℝ) ^ d := pow_pos (by exact_mod_cast hK_ge1) d
    have h1 : (suNHaarMeasure N { V : CompactSU N | hsDist N (D * V) (V * D) < r }).toReal ≤ ((K : ℝ) ^ d)⁻¹ := by
      rw [← one_div, le_div_iff₀ hKpos, mul_comm]; exact hPack
    have h2 : ((K : ℝ) ^ d)⁻¹ ≤ ((δ ^ 2 / (512 * (N : ℝ) * r)) ^ d)⁻¹ :=
      inv_anti₀ (by positivity) hKpow
    refine h1.trans (h2.trans_eq ?_)
    rw [← inv_pow, inv_div, ← mul_pow]; congr 1; ring

/-- Explicit all-`N` (`N ≥ 2`) commutator Gaussian integral constant `suNCommIntegralConst N`. -/
def suNCommIntegralConst (N : ℕ) : ℝ :=
  5 * (2 : ℝ) ^ (2 * (N - 1)) * ((Nat.factorial (2 * (N - 1)) : ℕ) : ℝ) *
    ((512 * (N : ℝ) / (commGap N) ^ 2) ^ (2 * (N - 1)) * (2 * (N : ℝ)) ^ (N - 1))

lemma suNCommIntegralConst_pos {N : ℕ} (hN : 2 ≤ N) : 0 < suNCommIntegralConst N := by
  have := commGap_pos hN; unfold suNCommIntegralConst; positivity

/-- **All-`N` Off-Central Commutator Gaussian Integral Bound (`N ≥ 2`, `γ > 0`):**
uniformly for every `W ∈ badRegion N (sectorRadius2 N)` and `γ > 0`,
`∫ V, exp(-(γ / (2 N)) hsDistSq N (W * V) (V * W)) dV ≤ suNCommIntegralConst N * γ^{-(N - 1)}`. -/
theorem suN_commutator_integral_le {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {W : CompactSU N} (hW : W ∈ badRegion N (sectorRadius2 N)) {γ : ℝ} (hγ : 0 < γ) :
    (∫ V : CompactSU N,
      Real.exp (-(γ / (2 * (N : ℝ))) * hsDistSq N (W * V) (V * W)) ∂(suNHaarMeasure N)) ≤
      suNCommIntegralConst N * γ ^ (-((N - 1 : ℕ) : ℝ)) := by
  have hEq : (∫ V : CompactSU N,
      Real.exp (-(γ / (2 * (N : ℝ))) * hsDistSq N (W * V) (V * W)) ∂(suNHaarMeasure N)) =
      ∫ V : CompactSU N,
        Real.exp (-(γ / (2 * (N : ℝ))) * hsDist N (W * V) (V * W) ^ 2) ∂(suNHaarMeasure N) :=
    integral_congr_ae (Filter.Eventually.of_forall fun V => by dsimp only; rw [hsDist_sq])
  rw [hEq]
  have hContW : Continuous (fun V : CompactSU N => hsDist N (W * V) (V * W)) :=
    continuous_hsDist_comm N W
  have hInt := integral_exp_neg_sq_le_of_ball_bound (f := fun V : CompactSU N => hsDist N (W * V) (V * W))
    hContW (fun V => hsDist_nonneg N _ _)
    (by have := commGap_pos hN; positivity : (0 : ℝ) ≤ (512 * (N : ℝ) / (commGap N) ^ 2) ^ (2 * (N - 1)))
    (fun r hr => suN_commutator_ball_le hN hW hr) (by positivity : 0 < γ / (2 * (N : ℝ)))
  have hdiv : (γ / (2 * (N : ℝ))) ^ (-((2 * (N - 1) : ℕ) : ℝ) / 2) =
      (2 * (N : ℝ)) ^ (N - 1) * γ ^ (-((N - 1 : ℕ) : ℝ)) := by
    have hexp : -((2 * (N - 1) : ℕ) : ℝ) / 2 = -((N - 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.div_rpow hγ.le (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ)),
      div_eq_mul_inv, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ)), neg_neg,
      Real.rpow_natCast, mul_comm]
  rw [hdiv] at hInt
  exact hInt.trans_eq (by unfold suNCommIntegralConst; ring)

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
