/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDActionVarCore

/-!
# Lattice Half-Dirichlet Action `L²` Projection Error (Exact-Variance Intermediate)

Proves the Wick-orthogonality `L²` projection bound for `latDirWickActionHD - latHDActionProjVar`:

1. `integral_latDir_action_sub_projVar_sq_le`: exact Wick-orthogonality `L²` upper bound on
   `∫ (V_r - V_{r, K}^{var})² ∂μ_{D, r}` in terms of `G_δ`, `latCrossCov`, `latProjCov`, and
   `latticeWickShift`.
2. `eventually_latDir_action_sub_projVar_L2_le`: proves that for every `ε > 0`,
   `∫ (V_r - V_{r, K}^{var})² ∂μ_{D, r} ≤ ε` for all sufficiently large `K` and `r`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-- Exact Wick-orthogonality `L²` bound for `V_r - V_{r, K}^{var}` under `latDirGFFMeasure`. -/
theorem integral_latDir_action_sub_projVar_sq_le {L_T m θ L : ℝ} (hLT : 0 < L_T) (hm : 0 < m)
    (a : ℝ × ℝ) {N : ℕ} (hN4 : 4 ≤ N) (hNeven : N % 2 = 0) (K : ℕ)
    (hΩsub : dirSquare θ a L ⊆ Set.Ioo (0 : ℝ) (L_T / 2) ×ˢ Set.Ioo (0 : ℝ) (L_T / 2)) :
    let δ := latSpacing L_T N
    let Ωq := latQuarterSites L_T N (dirSquare θ a L)
    let Λ := latticeSites δ (dirSquare θ a L)
    let Δc := freeLatticeGreen δ m 0 - latFullVar L_T m N
    let μD := latDirGFFMeasure L_T hLT m hm N (le_trans (by norm_num) hN4) Ωq
    ∫ φ, (latDirWickActionHD L_T m N Δc Ωq φ - latHDActionProjVar L_T m N θ a L K Ωq φ) ^ 2 ∂μD ≤
      48 * (δ ^ 4 * ∑ z ∈ Λ, ∑ w ∈ Λ,
        ((latticeDirichletGreenRegion δ m (dirSquare θ a L) z w) ^ 4 -
          2 * (latCrossCov δ m θ a L K z w) ^ 4 + (latProjCov δ m θ a L K z w) ^ 4)) +
      144 * (δ ^ 4 * ∑ z ∈ Λ, ∑ w ∈ Λ,
        latticeWickShift δ m Λ z * latticeWickShift δ m Λ w *
          ((latticeDirichletGreenRegion δ m (dirSquare θ a L) z w) ^ 2 -
            2 * (latCrossCov δ m θ a L K z w) ^ 2 + (latProjCov δ m θ a L K z w) ^ 2)) := by
  intro δ Ωq Λ Δc μD
  have hN1 : 1 ≤ N := le_trans (by norm_num) hN4
  have hΩb : Bornology.IsBounded (dirSquare θ a L) :=
    ((Metric.isBounded_Ioo (0 : ℝ) (L_T / 2)).prod (Metric.isBounded_Ioo (0 : ℝ) (L_T / 2))).subset hΩsub
  let e := latQuarterSitesEquiv hLT hN4 hNeven hΩb hΩsub
  let C := latDirCovMat L_T m N hN1 Ωq
  let w : ↥Ωq → ℝ := fun i => latticeWickShift δ m Λ (finToInt2D i.1)
  let evec : ↥Ωq → ↥Ωq → ℝ := fun i => Pi.single i (1 : ℝ)
  let pvec : ↥Ωq → ↥Ωq → ℝ := fun i => latProjFieldVec L_T N θ a L K Ωq i
  have hevec_dot : ∀ (i : ↥Ωq) (φ : ↥Ωq → ℝ), ∑ j : ↥Ωq, evec i j * φ j = φ i := fun i φ => by
    simp only [evec, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hevec_cov : ∀ i j : ↥Ωq, evec i ⬝ᵥ (C *ᵥ evec j) =
      latticeDirichletGreenRegion δ m (dirSquare θ a L) (finToInt2D i.1) (finToInt2D j.1) := fun i j => by
    have h1 : evec i ⬝ᵥ (C *ᵥ evec j) = C i j := by
      simp only [evec, dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, mul_ite, one_mul, mul_one,
        zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [h1]; exact latDirCovMat_eq_latticeDirichletGreen hLT hm hN4 hNeven hΩb hΩsub i j
  have hpvec_cross : ∀ i j : ↥Ωq, evec i ⬝ᵥ (C *ᵥ pvec j) =
      latCrossCov δ m θ a L K (finToInt2D i.1) (finToInt2D j.1) := fun i j =>
    latProjFieldVec_cross_eq hLT hm a hN4 hNeven K hΩsub i j
  have hpvec_cross' : ∀ i j : ↥Ωq, pvec i ⬝ᵥ (C *ᵥ evec j) =
      latCrossCov δ m θ a L K (finToInt2D j.1) (finToInt2D i.1) := fun i j => by
    have hsym : Cᵀ = C := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (latDirCov_posSemidef hLT hm hN1 Ωq).isHermitian
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, dotProduct_comm]
    exact hpvec_cross j i
  have hpvec_cov : ∀ i j : ↥Ωq, pvec i ⬝ᵥ (C *ᵥ pvec j) =
      latProjCov δ m θ a L K (finToInt2D i.1) (finToInt2D j.1) := fun i j =>
    latProjFieldVec_cov_eq hLT hm a hN4 hNeven K hΩsub i j
  let U4 : ↥Ωq → (↥Ωq → ℝ) → ℝ := fun i φ => wickPoly 4 (evec i ⬝ᵥ (C *ᵥ evec i)) (∑ j, evec i j * φ j)
  let W4 : ↥Ωq → (↥Ωq → ℝ) → ℝ := fun i φ => wickPoly 4 (pvec i ⬝ᵥ (C *ᵥ pvec i)) (∑ j, pvec i j * φ j)
  let U2 : ↥Ωq → (↥Ωq → ℝ) → ℝ := fun i φ => wickPoly 2 (evec i ⬝ᵥ (C *ᵥ evec i)) (∑ j, evec i j * φ j)
  let W2 : ↥Ωq → (↥Ωq → ℝ) → ℝ := fun i φ => wickPoly 2 (pvec i ⬝ᵥ (C *ᵥ pvec i)) (∑ j, pvec i j * φ j)
  let A : (↥Ωq → ℝ) → ℝ := fun φ => δ ^ 2 * ∑ i : ↥Ωq, (U4 i φ - W4 i φ)
  let B : (↥Ωq → ℝ) → ℝ := fun φ => δ ^ 2 * ∑ i : ↥Ωq, w i * (U2 i φ - W2 i φ)
  have hdiff : ∀ φ, latDirWickActionHD L_T m N Δc Ωq φ - latHDActionProjVar L_T m N θ a L K Ωq φ =
      A φ - 6 * B φ := fun φ => by
    rw [latDirWickActionHD_expand hLT hm a hN4 hNeven hΩsub φ]
    dsimp only [latHDActionProjVar, A, B, U4, W4, U2, W2, w]
    have hdiag : ∀ i : ↥Ωq, evec i ⬝ᵥ (C *ᵥ evec i) = C i i := fun i => by
      simp only [evec, dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, mul_ite, one_mul, mul_one,
        zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hR : δ ^ 2 * ∑ i : ↥Ωq, (U4 i φ - W4 i φ) - 6 * (δ ^ 2 * ∑ i : ↥Ωq, w i * (U2 i φ - W2 i φ)) =
        δ ^ 2 * ∑ i : ↥Ωq, ((U4 i φ - W4 i φ) - 6 * (w i * (U2 i φ - W2 i φ))) := by
      rw [← mul_assoc 6 (δ ^ 2), mul_comm 6 (δ ^ 2), mul_assoc (δ ^ 2) 6, ← mul_sub, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
    change δ ^ 2 * ∑ i : ↥Ωq, _ - δ ^ 2 * ∑ i : ↥Ωq, _ = _
    rw [hR, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [U4, W4, U2, W2, w]
    rw [hevec_dot, hdiag, hpvec_cov]; ring
  -- Expand `∫ A²` via `integral_wickPoly_latDirGFF_mul`:
  have hA2_int_term : ∀ i j : ↥Ωq, Integrable (fun φ => (U4 i φ - W4 i φ) * (U4 j φ - W4 j φ)) μD ∧
      ∫ φ, (U4 i φ - W4 i φ) * (U4 j φ - W4 j φ) ∂μD =
        24 * ((latticeDirichletGreenRegion δ m (dirSquare θ a L) (finToInt2D i.1) (finToInt2D j.1)) ^ 4 -
          (latCrossCov δ m θ a L K (finToInt2D i.1) (finToInt2D j.1)) ^ 4 -
          (latCrossCov δ m θ a L K (finToInt2D j.1) (finToInt2D i.1)) ^ 4 +
          (latProjCov δ m θ a L K (finToInt2D i.1) (finToInt2D j.1)) ^ 4) := fun i j => by
    have h1 : Integrable (fun φ => U4 i φ * U4 j φ) μD := integrable_wickPoly4_mul_latDir hLT hm hN1 Ωq _ _ (evec i) (evec j)
    have h2 : Integrable (fun φ => U4 i φ * W4 j φ) μD := integrable_wickPoly4_mul_latDir hLT hm hN1 Ωq _ _ (evec i) (pvec j)
    have h3 : Integrable (fun φ => W4 i φ * U4 j φ) μD := integrable_wickPoly4_mul_latDir hLT hm hN1 Ωq _ _ (pvec i) (evec j)
    have h4 : Integrable (fun φ => W4 i φ * W4 j φ) μD := integrable_wickPoly4_mul_latDir hLT hm hN1 Ωq _ _ (pvec i) (pvec j)
    have h12 : Integrable (fun φ => U4 i φ * U4 j φ - U4 i φ * W4 j φ) μD := h1.sub h2
    have h123 : Integrable (fun φ => U4 i φ * U4 j φ - U4 i φ * W4 j φ - W4 i φ * U4 j φ) μD := h12.sub h3
    have hexp : (fun φ => (U4 i φ - W4 i φ) * (U4 j φ - W4 j φ)) =
        fun φ => U4 i φ * U4 j φ - U4 i φ * W4 j φ - W4 i φ * U4 j φ + W4 i φ * W4 j φ := funext fun _ => by ring
    rw [hexp]
    refine ⟨h123.add h4, ?_⟩
    rw [integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2]
    have i1 := integral_wickPoly_latDirGFF_mul hLT hm hN1 Ωq (evec i) (evec j) 4 4
    have i2 := integral_wickPoly_latDirGFF_mul hLT hm hN1 Ωq (evec i) (pvec j) 4 4
    have i3 := integral_wickPoly_latDirGFF_mul hLT hm hN1 Ωq (pvec i) (evec j) 4 4
    have i4 := integral_wickPoly_latDirGFF_mul hLT hm hN1 Ωq (pvec i) (pvec j) 4 4
    have h4f : ((4 : ℕ).factorial : ℝ) = 24 := by exact_mod_cast (rfl : Nat.factorial 4 = 24)
    simp only [↓reduceIte, h4f] at i1 i2 i3 i4
    change (∫ φ, wickPoly 4 (evec i ⬝ᵥ (C *ᵥ evec i)) (∑ k, evec i k * φ k) *
        wickPoly 4 (evec j ⬝ᵥ (C *ᵥ evec j)) (∑ k, evec j k * φ k) ∂μD) -
      (∫ φ, wickPoly 4 (evec i ⬝ᵥ (C *ᵥ evec i)) (∑ k, evec i k * φ k) *
        wickPoly 4 (pvec j ⬝ᵥ (C *ᵥ pvec j)) (∑ k, pvec j k * φ k) ∂μD) -
      (∫ φ, wickPoly 4 (pvec i ⬝ᵥ (C *ᵥ pvec i)) (∑ k, pvec i k * φ k) *
        wickPoly 4 (evec j ⬝ᵥ (C *ᵥ evec j)) (∑ k, evec j k * φ k) ∂μD) +
      (∫ φ, wickPoly 4 (pvec i ⬝ᵥ (C *ᵥ pvec i)) (∑ k, pvec i k * φ k) *
        wickPoly 4 (pvec j ⬝ᵥ (C *ᵥ pvec j)) (∑ k, pvec j k * φ k) ∂μD) = _
    rw [i1, i2, i3, i4, hevec_cov, hpvec_cross, hpvec_cross', hpvec_cov]; ring
  have hB2_int_term : ∀ i j : ↥Ωq, Integrable (fun φ => w i * w j * ((U2 i φ - W2 i φ) * (U2 j φ - W2 j φ))) μD ∧
      ∫ φ, w i * w j * ((U2 i φ - W2 i φ) * (U2 j φ - W2 j φ)) ∂μD =
        2 * (w i * w j * ((latticeDirichletGreenRegion δ m (dirSquare θ a L) (finToInt2D i.1) (finToInt2D j.1)) ^ 2 -
          (latCrossCov δ m θ a L K (finToInt2D i.1) (finToInt2D j.1)) ^ 2 -
          (latCrossCov δ m θ a L K (finToInt2D j.1) (finToInt2D i.1)) ^ 2 +
          (latProjCov δ m θ a L K (finToInt2D i.1) (finToInt2D j.1)) ^ 2)) := fun i j => by
    have h1 : Integrable (fun φ => U2 i φ * U2 j φ) μD := integrable_wickPoly2_mul_latDir hLT hm hN1 Ωq _ _ (evec i) (evec j)
    have h2 : Integrable (fun φ => U2 i φ * W2 j φ) μD := integrable_wickPoly2_mul_latDir hLT hm hN1 Ωq _ _ (evec i) (pvec j)
    have h3 : Integrable (fun φ => W2 i φ * U2 j φ) μD := integrable_wickPoly2_mul_latDir hLT hm hN1 Ωq _ _ (pvec i) (evec j)
    have h4 : Integrable (fun φ => W2 i φ * W2 j φ) μD := integrable_wickPoly2_mul_latDir hLT hm hN1 Ωq _ _ (pvec i) (pvec j)
    have h12 : Integrable (fun φ => U2 i φ * U2 j φ - U2 i φ * W2 j φ) μD := h1.sub h2
    have h123 : Integrable (fun φ => U2 i φ * U2 j φ - U2 i φ * W2 j φ - W2 i φ * U2 j φ) μD := h12.sub h3
    have hexp : (fun φ => (U2 i φ - W2 i φ) * (U2 j φ - W2 j φ)) =
        fun φ => U2 i φ * U2 j φ - U2 i φ * W2 j φ - W2 i φ * U2 j φ + W2 i φ * W2 j φ := funext fun _ => by ring
    have hint_w : Integrable (fun φ => w i * w j * ((U2 i φ - W2 i φ) * (U2 j φ - W2 j φ))) μD := by
      have h' : Integrable (fun φ => (U2 i φ - W2 i φ) * (U2 j φ - W2 j φ)) μD := by rw [hexp]; exact h123.add h4
      exact h'.const_mul (w i * w j)
    refine ⟨hint_w, ?_⟩
    rw [integral_const_mul, hexp, integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2]
    have i1 := integral_wickPoly_latDirGFF_mul hLT hm hN1 Ωq (evec i) (evec j) 2 2
    have i2 := integral_wickPoly_latDirGFF_mul hLT hm hN1 Ωq (evec i) (pvec j) 2 2
    have i3 := integral_wickPoly_latDirGFF_mul hLT hm hN1 Ωq (pvec i) (evec j) 2 2
    have i4 := integral_wickPoly_latDirGFF_mul hLT hm hN1 Ωq (pvec i) (pvec j) 2 2
    have h2f : ((2 : ℕ).factorial : ℝ) = 2 := by exact_mod_cast (rfl : Nat.factorial 2 = 2)
    simp only [↓reduceIte, h2f] at i1 i2 i3 i4
    change w i * w j * ((∫ φ, wickPoly 2 (evec i ⬝ᵥ (C *ᵥ evec i)) (∑ k, evec i k * φ k) *
        wickPoly 2 (evec j ⬝ᵥ (C *ᵥ evec j)) (∑ k, evec j k * φ k) ∂μD) -
      (∫ φ, wickPoly 2 (evec i ⬝ᵥ (C *ᵥ evec i)) (∑ k, evec i k * φ k) *
        wickPoly 2 (pvec j ⬝ᵥ (C *ᵥ pvec j)) (∑ k, pvec j k * φ k) ∂μD) -
      (∫ φ, wickPoly 2 (pvec i ⬝ᵥ (C *ᵥ pvec i)) (∑ k, pvec i k * φ k) *
        wickPoly 2 (evec j ⬝ᵥ (C *ᵥ evec j)) (∑ k, evec j k * φ k) ∂μD) +
      (∫ φ, wickPoly 2 (pvec i ⬝ᵥ (C *ᵥ pvec i)) (∑ k, pvec i k * φ k) *
        wickPoly 2 (pvec j ⬝ᵥ (C *ᵥ pvec j)) (∑ k, pvec j k * φ k) ∂μD)) = _
    rw [i1, i2, i3, i4, hevec_cov, hpvec_cross, hpvec_cross', hpvec_cov]; ring
  have hA2_eq : (fun φ => (A φ) ^ 2) = fun φ => δ ^ 4 * ∑ i : ↥Ωq, ∑ j : ↥Ωq, (U4 i φ - W4 i φ) * (U4 j φ - W4 j φ) :=
    funext fun φ => by
      dsimp only [A]; rw [mul_pow, show (δ ^ 2) ^ 2 = δ ^ 4 by ring, sq, Finset.sum_mul_sum]
  have hB2_eq : (fun φ => (B φ) ^ 2) = fun φ => δ ^ 4 * ∑ i : ↥Ωq, ∑ j : ↥Ωq,
      w i * w j * ((U2 i φ - W2 i φ) * (U2 j φ - W2 j φ)) := funext fun φ => by
    dsimp only [B]; rw [mul_pow, show (δ ^ 2) ^ 2 = δ ^ 4 by ring, sq, Finset.sum_mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hA2_int : Integrable (fun φ => (A φ) ^ 2) μD := by
    rw [hA2_eq]; exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hA2_int_term i j).1).const_mul _
  have hB2_int : Integrable (fun φ => (B φ) ^ 2) μD := by
    rw [hB2_eq]; exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hB2_int_term i j).1).const_mul _
  have hAB_dom : ∀ φ, (A φ - 6 * B φ) ^ 2 ≤ 2 * (A φ) ^ 2 + 72 * (B φ) ^ 2 := fun φ => by
    nlinarith [sq_nonneg (A φ + 6 * B φ)]
  have hAB_cont : Continuous (fun φ => (A φ - 6 * B φ) ^ 2) := by
    have hA_c : Continuous A := continuous_const.mul (continuous_finsetSum _ fun i _ =>
      ((continuous_wickPoly 4 _).comp (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))).sub
        ((continuous_wickPoly 4 _).comp (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))))
    have hB_c : Continuous B := continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (((continuous_wickPoly 2 _).comp (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))).sub
        ((continuous_wickPoly 2 _).comp (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)))))
    exact (hA_c.sub (continuous_const.mul hB_c)).pow 2
  have hAB_int : Integrable (fun φ => (A φ - 6 * B φ) ^ 2) μD :=
    ((hA2_int.const_mul 2).add (hB2_int.const_mul 72)).mono' hAB_cont.aestronglyMeasurable
      (Eventually.of_forall fun φ => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hAB_dom φ)
  have hA2_val : ∫ φ, (A φ) ^ 2 ∂μD =
      24 * (δ ^ 4 * ∑ z ∈ Λ, ∑ w' ∈ Λ,
        ((latticeDirichletGreenRegion δ m (dirSquare θ a L) z w') ^ 4 -
          2 * (latCrossCov δ m θ a L K z w') ^ 4 + (latProjCov δ m θ a L K z w') ^ 4)) := by
    rw [hA2_eq, integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hA2_int_term i j).1]
    simp_rw [integral_finsetSum _ fun j _ => (hA2_int_term _ j).1, (hA2_int_term _ _).2]
    have hswap : ∑ i : ↥Ωq, ∑ j : ↥Ωq, (latCrossCov δ m θ a L K (finToInt2D j.1) (finToInt2D i.1)) ^ 4 =
        ∑ i : ↥Ωq, ∑ j : ↥Ωq, (latCrossCov δ m θ a L K (finToInt2D i.1) (finToInt2D j.1)) ^ 4 := Finset.sum_comm
    have hsum_q : ∑ i : ↥Ωq, ∑ j : ↥Ωq,
          24 * ((latticeDirichletGreenRegion δ m (dirSquare θ a L) (finToInt2D i.1) (finToInt2D j.1)) ^ 4 -
            (latCrossCov δ m θ a L K (finToInt2D i.1) (finToInt2D j.1)) ^ 4 -
            (latCrossCov δ m θ a L K (finToInt2D j.1) (finToInt2D i.1)) ^ 4 +
            (latProjCov δ m θ a L K (finToInt2D i.1) (finToInt2D j.1)) ^ 4) =
        24 * ∑ i : ↥Ωq, ∑ j : ↥Ωq,
          ((latticeDirichletGreenRegion δ m (dirSquare θ a L) (finToInt2D i.1) (finToInt2D j.1)) ^ 4 -
            2 * (latCrossCov δ m θ a L K (finToInt2D i.1) (finToInt2D j.1)) ^ 4 +
            (latProjCov δ m θ a L K (finToInt2D i.1) (finToInt2D j.1)) ^ 4) := by
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hswap]
      congr 1; ring
    rw [hsum_q]
    have heq_Λ : ∑ i : ↥Ωq, ∑ j : ↥Ωq,
          ((latticeDirichletGreenRegion δ m (dirSquare θ a L) (finToInt2D i.1) (finToInt2D j.1)) ^ 4 -
            2 * (latCrossCov δ m θ a L K (finToInt2D i.1) (finToInt2D j.1)) ^ 4 +
            (latProjCov δ m θ a L K (finToInt2D i.1) (finToInt2D j.1)) ^ 4) =
        ∑ z ∈ Λ, ∑ w' ∈ Λ,
          ((latticeDirichletGreenRegion δ m (dirSquare θ a L) z w') ^ 4 -
            2 * (latCrossCov δ m θ a L K z w') ^ 4 + (latProjCov δ m θ a L K z w') ^ 4) := by
      calc _ = ∑ z : ↥Λ, ∑ w' : ↥Λ,
              ((latticeDirichletGreenRegion δ m (dirSquare θ a L) z.1 w'.1) ^ 4 -
                2 * (latCrossCov δ m θ a L K z.1 w'.1) ^ 4 + (latProjCov δ m θ a L K z.1 w'.1) ^ 4) :=
            Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => rfl
        _ = _ := by
            simp_rw [Finset.univ_eq_attach]
            rw [Finset.sum_attach Λ (fun z => ∑ w' ∈ Λ.attach,
              ((latticeDirichletGreenRegion δ m (dirSquare θ a L) z w'.1) ^ 4 -
                2 * (latCrossCov δ m θ a L K z w'.1) ^ 4 + (latProjCov δ m θ a L K z w'.1) ^ 4))]
            exact Finset.sum_congr rfl fun z _ => Finset.sum_attach Λ (fun w' =>
              (latticeDirichletGreenRegion δ m (dirSquare θ a L) z w') ^ 4 -
                2 * (latCrossCov δ m θ a L K z w') ^ 4 + (latProjCov δ m θ a L K z w') ^ 4)
    rw [heq_Λ]; ring
  have hB2_val : ∫ φ, (B φ) ^ 2 ∂μD =
      2 * (δ ^ 4 * ∑ z ∈ Λ, ∑ w' ∈ Λ,
        latticeWickShift δ m Λ z * latticeWickShift δ m Λ w' *
          ((latticeDirichletGreenRegion δ m (dirSquare θ a L) z w') ^ 2 -
            2 * (latCrossCov δ m θ a L K z w') ^ 2 + (latProjCov δ m θ a L K z w') ^ 2)) := by
    rw [hB2_eq, integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hB2_int_term i j).1]
    simp_rw [integral_finsetSum _ fun j _ => (hB2_int_term _ j).1, (hB2_int_term _ _).2]
    have hswap : ∑ i : ↥Ωq, ∑ j : ↥Ωq, w i * w j * (latCrossCov δ m θ a L K (finToInt2D j.1) (finToInt2D i.1)) ^ 2 =
        ∑ i : ↥Ωq, ∑ j : ↥Ωq, w i * w j * (latCrossCov δ m θ a L K (finToInt2D i.1) (finToInt2D j.1)) ^ 2 := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hsum_q : ∑ i : ↥Ωq, ∑ j : ↥Ωq,
          2 * (w i * w j * ((latticeDirichletGreenRegion δ m (dirSquare θ a L) (finToInt2D i.1) (finToInt2D j.1)) ^ 2 -
            (latCrossCov δ m θ a L K (finToInt2D i.1) (finToInt2D j.1)) ^ 2 -
            (latCrossCov δ m θ a L K (finToInt2D j.1) (finToInt2D i.1)) ^ 2 +
            (latProjCov δ m θ a L K (finToInt2D i.1) (finToInt2D j.1)) ^ 2)) =
        2 * ∑ i : ↥Ωq, ∑ j : ↥Ωq,
          w i * w j * ((latticeDirichletGreenRegion δ m (dirSquare θ a L) (finToInt2D i.1) (finToInt2D j.1)) ^ 2 -
            2 * (latCrossCov δ m θ a L K (finToInt2D i.1) (finToInt2D j.1)) ^ 2 +
            (latProjCov δ m θ a L K (finToInt2D i.1) (finToInt2D j.1)) ^ 2) := by
      have hexp : ∀ i j : ↥Ωq,
          w i * w j * ((latticeDirichletGreenRegion δ m (dirSquare θ a L) (finToInt2D i.1) (finToInt2D j.1)) ^ 2 -
            (latCrossCov δ m θ a L K (finToInt2D i.1) (finToInt2D j.1)) ^ 2 -
            (latCrossCov δ m θ a L K (finToInt2D j.1) (finToInt2D i.1)) ^ 2 +
            (latProjCov δ m θ a L K (finToInt2D i.1) (finToInt2D j.1)) ^ 2) =
          w i * w j * (latticeDirichletGreenRegion δ m (dirSquare θ a L) (finToInt2D i.1) (finToInt2D j.1)) ^ 2 -
          w i * w j * (latCrossCov δ m θ a L K (finToInt2D i.1) (finToInt2D j.1)) ^ 2 -
          w i * w j * (latCrossCov δ m θ a L K (finToInt2D j.1) (finToInt2D i.1)) ^ 2 +
          w i * w j * (latProjCov δ m θ a L K (finToInt2D i.1) (finToInt2D j.1)) ^ 2 := fun _ _ => by ring
      have hexp2 : ∀ i j : ↥Ωq,
          w i * w j * ((latticeDirichletGreenRegion δ m (dirSquare θ a L) (finToInt2D i.1) (finToInt2D j.1)) ^ 2 -
            2 * (latCrossCov δ m θ a L K (finToInt2D i.1) (finToInt2D j.1)) ^ 2 +
            (latProjCov δ m θ a L K (finToInt2D i.1) (finToInt2D j.1)) ^ 2) =
          w i * w j * (latticeDirichletGreenRegion δ m (dirSquare θ a L) (finToInt2D i.1) (finToInt2D j.1)) ^ 2 -
          2 * (w i * w j * (latCrossCov δ m θ a L K (finToInt2D i.1) (finToInt2D j.1)) ^ 2) +
          w i * w j * (latProjCov δ m θ a L K (finToInt2D i.1) (finToInt2D j.1)) ^ 2 := fun _ _ => by ring
      simp_rw [← Finset.mul_sum, hexp, hexp2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hswap]
      congr 1; ring
    rw [hsum_q]
    have heq_Λ : ∑ i : ↥Ωq, ∑ j : ↥Ωq,
          w i * w j * ((latticeDirichletGreenRegion δ m (dirSquare θ a L) (finToInt2D i.1) (finToInt2D j.1)) ^ 2 -
            2 * (latCrossCov δ m θ a L K (finToInt2D i.1) (finToInt2D j.1)) ^ 2 +
            (latProjCov δ m θ a L K (finToInt2D i.1) (finToInt2D j.1)) ^ 2) =
        ∑ z ∈ Λ, ∑ w' ∈ Λ,
          latticeWickShift δ m Λ z * latticeWickShift δ m Λ w' *
            ((latticeDirichletGreenRegion δ m (dirSquare θ a L) z w') ^ 2 -
              2 * (latCrossCov δ m θ a L K z w') ^ 2 + (latProjCov δ m θ a L K z w') ^ 2) := by
      calc _ = ∑ z : ↥Λ, ∑ w' : ↥Λ,
              latticeWickShift δ m Λ z.1 * latticeWickShift δ m Λ w'.1 *
                ((latticeDirichletGreenRegion δ m (dirSquare θ a L) z.1 w'.1) ^ 2 -
                  2 * (latCrossCov δ m θ a L K z.1 w'.1) ^ 2 + (latProjCov δ m θ a L K z.1 w'.1) ^ 2) :=
            Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => rfl
        _ = _ := by
            simp_rw [Finset.univ_eq_attach]
            rw [Finset.sum_attach Λ (fun z => ∑ w' ∈ Λ.attach,
              latticeWickShift δ m Λ z * latticeWickShift δ m Λ w'.1 *
                ((latticeDirichletGreenRegion δ m (dirSquare θ a L) z w'.1) ^ 2 -
                  2 * (latCrossCov δ m θ a L K z w'.1) ^ 2 + (latProjCov δ m θ a L K z w'.1) ^ 2))]
            exact Finset.sum_congr rfl fun z _ => Finset.sum_attach Λ (fun w' =>
              latticeWickShift δ m Λ z * latticeWickShift δ m Λ w' *
                ((latticeDirichletGreenRegion δ m (dirSquare θ a L) z w') ^ 2 -
                  2 * (latCrossCov δ m θ a L K z w') ^ 2 + (latProjCov δ m θ a L K z w') ^ 2))
    rw [heq_Λ]; ring
  simp_rw [hdiff]
  calc ∫ φ, (A φ - 6 * B φ) ^ 2 ∂μD
      ≤ ∫ φ, (2 * (A φ) ^ 2 + 72 * (B φ) ^ 2) ∂μD :=
        integral_mono hAB_int ((hA2_int.const_mul 2).add (hB2_int.const_mul 72)) hAB_dom
    _ = 2 * ∫ φ, (A φ) ^ 2 ∂μD + 72 * ∫ φ, (B φ) ^ 2 ∂μD := by
        rw [integral_add (hA2_int.const_mul 2) (hB2_int.const_mul 72), integral_const_mul, integral_const_mul]
    _ = _ := by rw [hA2_val, hB2_val]; ring

/-- For every `ε > 0`, `∫ (V_r - V_{r, K}^{var})² ∂μ_{D, r} ≤ ε` for all sufficiently large `K, r`. -/
theorem eventually_latDir_action_sub_projVar_L2_le {L_T m θ L : ℝ} (hLT : 0 < L_T) (hm : 0 < m)
    (a : ℝ × ℝ) (hL : 0 < L)
    (hΩsub : dirSquare θ a L ⊆ Set.Ioo (0 : ℝ) (L_T / 2) ×ˢ Set.Ioo (0 : ℝ) (L_T / 2))
    {N : ℕ → ℕ} (hN4 : ∀ r, 4 ≤ N r) (hNeven : ∀ r, N r % 2 = 0)
    (hδ0 : Tendsto (fun r => latSpacing L_T (N r)) atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ᶠ r in atTop,
      let δ := latSpacing L_T (N r)
      let Ωq := latQuarterSites L_T (N r) (dirSquare θ a L)
      let Δc := freeLatticeGreen δ m 0 - latFullVar L_T m (N r)
      ∫ φ, (latDirWickActionHD L_T m (N r) Δc Ωq φ - latHDActionProjVar L_T m (N r) θ a L K Ωq φ) ^ 2
        ∂latDirGFFMeasure L_T hLT m hm (N r) (le_trans (by norm_num) (hN4 r)) Ωq ≤ ε := by
  have hLm : 0 < L * m := mul_pos hL hm
  have hδp : ∀ r, 0 < latSpacing L_T (N r) := fun r => latSpacing_pos hLT (le_trans (by norm_num) (hN4 r))
  -- Continuum limit of the RHS bound as `r → ∞` for fixed `K`:
  let limK : ℕ → ℝ := fun K =>
    48 * ((L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare, (dirGreenKernelUnit (L * m) uv.1 uv.2) ^ 4) -
      2 * (L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare, (dirCov (L * m) K uv.1 uv.2) ^ 4) +
      L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare, (dirCov (L * m) K uv.1 uv.2) ^ 4) +
    144 * ((L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
        (dirGreenKernelUnit (L * m) uv.1 uv.2) ^ 2 * (dirWickShiftUnit (L * m) uv.1 * dirWickShiftUnit (L * m) uv.2)) -
      2 * (L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
        (dirCov (L * m) K uv.1 uv.2) ^ 2 * (dirWickShiftUnit (L * m) uv.1 * dirWickShiftUnit (L * m) uv.2)) +
      L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
        (dirCov (L * m) K uv.1 uv.2) ^ 2 * (dirWickShiftUnit (L * m) uv.1 * dirWickShiftUnit (L * m) uv.2))
  have hlimK_zero : Tendsto limK atTop (nhds 0) := by
    have h4 := (tendsto_integral_dirCov_pow4 hLm).const_mul (L ^ 4)
    have h2 := (tendsto_integral_dirWickShift_dirCov_sq hLm).const_mul (L ^ 4)
    have hA : Tendsto (fun K =>
        (L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare, (dirGreenKernelUnit (L * m) uv.1 uv.2) ^ 4) -
          2 * (L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare, (dirCov (L * m) K uv.1 uv.2) ^ 4) +
          L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare, (dirCov (L * m) K uv.1 uv.2) ^ 4) atTop (nhds 0) := by
      have h := ((tendsto_const_nhds (x := L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare, (dirGreenKernelUnit (L * m) uv.1 uv.2) ^ 4)).sub (h4.const_mul 2)).add h4
      have h0 : (L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare, (dirGreenKernelUnit (L * m) uv.1 uv.2) ^ 4) -
          2 * (L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare, (dirGreenKernelUnit (L * m) uv.1 uv.2) ^ 4) +
          L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare, (dirGreenKernelUnit (L * m) uv.1 uv.2) ^ 4 = 0 := by ring
      rwa [h0] at h
    have hB : Tendsto (fun K =>
        (L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
            (dirGreenKernelUnit (L * m) uv.1 uv.2) ^ 2 * (dirWickShiftUnit (L * m) uv.1 * dirWickShiftUnit (L * m) uv.2)) -
          2 * (L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
            (dirCov (L * m) K uv.1 uv.2) ^ 2 * (dirWickShiftUnit (L * m) uv.1 * dirWickShiftUnit (L * m) uv.2)) +
          L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
            (dirCov (L * m) K uv.1 uv.2) ^ 2 * (dirWickShiftUnit (L * m) uv.1 * dirWickShiftUnit (L * m) uv.2)) atTop (nhds 0) := by
      have h := ((tendsto_const_nhds (x := L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
          (dirGreenKernelUnit (L * m) uv.1 uv.2) ^ 2 * (dirWickShiftUnit (L * m) uv.1 * dirWickShiftUnit (L * m) uv.2))).sub (h2.const_mul 2)).add h2
      have h0 : (L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
            (dirGreenKernelUnit (L * m) uv.1 uv.2) ^ 2 * (dirWickShiftUnit (L * m) uv.1 * dirWickShiftUnit (L * m) uv.2)) -
          2 * (L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
            (dirGreenKernelUnit (L * m) uv.1 uv.2) ^ 2 * (dirWickShiftUnit (L * m) uv.1 * dirWickShiftUnit (L * m) uv.2)) +
          L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
            (dirGreenKernelUnit (L * m) uv.1 uv.2) ^ 2 * (dirWickShiftUnit (L * m) uv.1 * dirWickShiftUnit (L * m) uv.2) = 0 := by ring
      rwa [h0] at h
    simpa [limK] using (hA.const_mul 48).add (hB.const_mul 144)
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hlimK_zero.eventually (gt_mem_nhds hε))
  refine ⟨K₀, fun K hK => ?_⟩
  have h1 := tendsto_latSum_green_pow4 hm θ a hL hδp hδ0
  have h2 := tendsto_latSum_crossCov_pow4 hm θ a hL K hδp hδ0
  have h3 := tendsto_latSum_projCov_pow4 hm θ a hL K hδp hδ0
  have h4 := tendsto_latSum_wickShift_green_sq hm θ a hL hδp hδ0
  have h5 := tendsto_latSum_wickShift_crossCov_sq hm θ a hL K hδp hδ0
  have h6 := tendsto_latSum_wickShift_projCov_sq hm θ a hL K hδp hδ0
  have hRHS_lim : Tendsto (fun r =>
      let δ := latSpacing L_T (N r)
      let Λ := latticeSites δ (dirSquare θ a L)
      48 * (δ ^ 4 * ∑ z ∈ Λ, ∑ w ∈ Λ,
        ((latticeDirichletGreenRegion δ m (dirSquare θ a L) z w) ^ 4 -
          2 * (latCrossCov δ m θ a L K z w) ^ 4 + (latProjCov δ m θ a L K z w) ^ 4)) +
      144 * (δ ^ 4 * ∑ z ∈ Λ, ∑ w ∈ Λ,
        latticeWickShift δ m Λ z * latticeWickShift δ m Λ w *
          ((latticeDirichletGreenRegion δ m (dirSquare θ a L) z w) ^ 2 -
            2 * (latCrossCov δ m θ a L K z w) ^ 2 + (latProjCov δ m θ a L K z w) ^ 2)))
      atTop (nhds (limK K)) := by
    have hcomb := (((h1.sub (h2.const_mul 2)).add h3).const_mul 48).add
      (((h4.sub (h5.const_mul 2)).add h6).const_mul 144)
    refine hcomb.congr fun r => ?_
    dsimp only
    congr 1
    · congr 1
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    · congr 1
      have hre : ∀ z w : ℤ × ℤ,
          latticeWickShift (latSpacing L_T (N r)) m (latticeSites (latSpacing L_T (N r)) (dirSquare θ a L)) z *
          latticeWickShift (latSpacing L_T (N r)) m (latticeSites (latSpacing L_T (N r)) (dirSquare θ a L)) w *
            ((latticeDirichletGreenRegion (latSpacing L_T (N r)) m (dirSquare θ a L) z w) ^ 2 -
              2 * (latCrossCov (latSpacing L_T (N r)) m θ a L K z w) ^ 2 +
              (latProjCov (latSpacing L_T (N r)) m θ a L K z w) ^ 2) =
          latticeWickShift (latSpacing L_T (N r)) m (latticeSites (latSpacing L_T (N r)) (dirSquare θ a L)) z *
          latticeWickShift (latSpacing L_T (N r)) m (latticeSites (latSpacing L_T (N r)) (dirSquare θ a L)) w *
            (latticeDirichletGreenRegion (latSpacing L_T (N r)) m (dirSquare θ a L) z w) ^ 2 -
          2 * (latticeWickShift (latSpacing L_T (N r)) m (latticeSites (latSpacing L_T (N r)) (dirSquare θ a L)) z *
            latticeWickShift (latSpacing L_T (N r)) m (latticeSites (latSpacing L_T (N r)) (dirSquare θ a L)) w *
            (latCrossCov (latSpacing L_T (N r)) m θ a L K z w) ^ 2) +
          latticeWickShift (latSpacing L_T (N r)) m (latticeSites (latSpacing L_T (N r)) (dirSquare θ a L)) z *
          latticeWickShift (latSpacing L_T (N r)) m (latticeSites (latSpacing L_T (N r)) (dirSquare θ a L)) w *
            (latProjCov (latSpacing L_T (N r)) m θ a L K z w) ^ 2 := fun _ _ => by ring
      simp_rw [hre, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  filter_upwards [hRHS_lim.eventually (gt_mem_nhds (hK₀ K hK))] with r hr
  exact (integral_latDir_action_sub_projVar_sq_le hLT hm a (hN4 r) (hNeven r) K hΩsub).trans hr.le

end

end SymmetryPhysics.QFT2D.Phi42D
