/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.RegTubeConv
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.SchwartzExpDeriv

/-!
# Mollifier-Independence Consistency Theorem for `regTubeInvLaplace`

1. Exposes the continuity, orthant support, uniform polynomial-in-`(u, ε⁻¹)` growth bound, and
   exact Laplace-transform identity for `regTubeInvLaplace hm hlam k hε`.
2. Proves the exact Fourier–Laplace pairing formula `regTubeInvLaplace_pairing_eq_fourier` relating
   `(4 : ℂ)^(k * d_k) * ∫ u, regTubeInvLaplace_ε₁(u) * lcDiagDeriv d_k (regMultiplier_ε₂ * χ) u`
   to `∫ ξ, (𝓕 (chiToSchwartz χ)) ξ * regTubeConv_ε₁,ε₂ (lcToTube (fourierLC k ξ))`.
3. Deduces the **Deconvolution Consistency Theorem** `regTubeInvLaplace_consistency` from
   `regTubeConv_comm` for all `ε₁, ε₂ ∈ (0, 1]` and all `χ ∈ C_c^∞(ℝ^{2k}, ℂ)`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Topology Classical FourierTransform SchwartzMap
open MeasureTheory Filter Complex

noncomputable section

/-! ### 1. Properties of `regTubeInvLaplace` -/

section RegTubeInvLaplaceProps

variable {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)

private lemma regTube_div_diff (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    DifferentiableOn ℂ (fun z : LCIdx k → ℂ =>
      regTube hm hlam k ε hε (lcToTube z) / tubeDerivPoly (regTubeBoundP hm hlam k + 2) (lcToTube z))
      (RightPolytube (LCIdx k)) := fun z hz => by
  have h1 : DifferentiableAt ℂ (fun w => regTube hm hlam k ε hε (lcToTube w)) z :=
    ((regTube_differentiableOn hm hlam k hε hε1).differentiableAt
      ((isOpen_forwardTube2D k).mem_nhds (lcToTube_mem_forwardTube hz))).comp z (differentiable_lcToTube k z)
  have h2 : DifferentiableAt ℂ (fun w => tubeDerivPoly (regTubeBoundP hm hlam k + 2) (lcToTube w)) z :=
    ((differentiable_tubeDerivPoly _).comp (differentiable_lcToTube k)) z
  have hne : tubeDerivPoly (regTubeBoundP hm hlam k + 2) (lcToTube z) ≠ 0 := by
    rw [tubeDerivPoly_lcToTube]
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (Finset.prod_ne_zero_iff.mpr fun ι _ => ?_)
    exact pow_ne_zero _ fun h0 => by have := congr_arg Complex.re h0; simp at this; linarith [hz ι]
  have hdiv : DifferentiableAt ℂ (fun w => regTube hm hlam k ε hε (lcToTube w) *
      (tubeDerivPoly (regTubeBoundP hm hlam k + 2) (lcToTube w))⁻¹) z :=
    h1.mul ((differentiableAt_inv hne).comp z h2)
  simpa only [div_eq_mul_inv] using hdiv.differentiableWithinAt

private lemma regTube_div_bound (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (σ t : LCIdx k → ℝ) (hσ : ∀ ι, 0 < σ ι) :
    let z : LCIdx k → ℂ := fun ι => (σ ι : ℂ) + (t ι : ℂ) * I
    ‖regTube hm hlam k ε hε (lcToTube z) / tubeDerivPoly (regTubeBoundP hm hlam k + 2) (lcToTube z)‖ ≤
      (regTubeBoundC hm hlam k * ε⁻¹ ^ regTubeBoundN hm hlam k) *
        ∏ ι : LCIdx k, (1 + (σ ι)⁻¹) ^ (regTubeBoundP hm hlam k + regTubeBoundQ hm hlam k) *
          ((σ ι) ^ 2 + (t ι) ^ 2)⁻¹ := by
  intro z
  let P := regTubeBoundP hm hlam k
  let Q := regTubeBoundQ hm hlam k
  let C := regTubeBoundC hm hlam k * ε⁻¹ ^ regTubeBoundN hm hlam k
  have hC : 0 ≤ C := mul_nonneg (le_trans zero_le_one (regTubeBoundC_ge_one hm hlam k))
    (pow_nonneg (inv_nonneg.mpr hε.le) _)
  have hz : z ∈ RightPolytube (LCIdx k) := fun ι => by simp [z, hσ ι]
  have hW_z := regTube_norm_le hm hlam k hε hε1 (lcToTube_mem_forwardTube hz)
  have h1norm (j : Fin k) : 1 + ‖lcToTube z j‖ ≤ (1 + ‖z (j, false)‖) * (1 + ‖z (j, true)‖) := by
    have hfst : ‖(lcToTube z j).1‖ ≤ ‖z (j, false)‖ + ‖z (j, true)‖ := norm_add_le _ _
    have hsnd : ‖(lcToTube z j).2‖ ≤ ‖z (j, false)‖ + ‖z (j, true)‖ := by
      dsimp only [lcToTube]; rw [norm_mul, Complex.norm_I, one_mul]; exact norm_sub_le _ _
    have hmax : ‖lcToTube z j‖ ≤ ‖z (j, false)‖ + ‖z (j, true)‖ := max_le hfst hsnd
    nlinarith [norm_nonneg (z (j, false)), norm_nonneg (z (j, true))]
  have h1marg (j : Fin k) :
      1 + ((lcToTube z j).1.re - |(lcToTube z j).2.im|)⁻¹ ≤
        (1 + (σ (j, false))⁻¹) * (1 + (σ (j, true))⁻¹) := by
    rw [lcToTube_margin]
    have hre1 : (z (j, false)).re = σ (j, false) := by simp [z]
    have hre2 : (z (j, true)).re = σ (j, true) := by simp [z]
    rw [hre1, hre2]
    have ha := hσ (j, false); have hb := hσ (j, true)
    have hmin_pos : 0 < min (σ (j, false)) (σ (j, true)) := lt_min ha hb
    have h2le : (2 * min (σ (j, false)) (σ (j, true)))⁻¹ ≤ (min (σ (j, false)) (σ (j, true)))⁻¹ :=
      inv_anti₀ hmin_pos (by linarith)
    have hmin_inv : (min (σ (j, false)) (σ (j, true)))⁻¹ ≤ (σ (j, false))⁻¹ + (σ (j, true))⁻¹ := by
      rcases le_total (σ (j, false)) (σ (j, true)) with h | h
      · rw [min_eq_left h]; linarith [inv_pos.mpr hb]
      · rw [min_eq_right h]; linarith [inv_pos.mpr ha]
    nlinarith [inv_pos.mpr ha, inv_pos.mpr hb]
  have hnum : ‖regTube hm hlam k ε hε (lcToTube z)‖ ≤
      C * ∏ ι : LCIdx k, (1 + ‖z ι‖) ^ P * (1 + (σ ι)⁻¹) ^ Q := by
    refine hW_z.trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [Fintype.prod_prod_type]
    refine Finset.prod_le_prod (fun j _ => by
      have hpos : 0 < (lcToTube z j).1.re - |(lcToTube z j).2.im| := sub_pos.mpr (lcToTube_mem_forwardTube hz j)
      positivity) fun j _ => ?_
    rw [Fintype.prod_bool]
    have hP := pow_le_pow_left₀ (by positivity) (h1norm j) P
    have hQ := pow_le_pow_left₀ (by
      have hpos : 0 < (lcToTube z j).1.re - |(lcToTube z j).2.im| := sub_pos.mpr (lcToTube_mem_forwardTube hz j)
      positivity) (h1marg j) Q
    rw [mul_pow] at hP hQ
    calc (1 + ‖lcToTube z j‖) ^ P * (1 + ((lcToTube z j).1.re - |(lcToTube z j).2.im|)⁻¹) ^ Q
        ≤ ((1 + ‖z (j, false)‖) ^ P * (1 + ‖z (j, true)‖) ^ P) *
            ((1 + (σ (j, false))⁻¹) ^ Q * (1 + (σ (j, true))⁻¹) ^ Q) :=
          mul_le_mul hP hQ (by
            have hpos : 0 < (lcToTube z j).1.re - |(lcToTube z j).2.im| := sub_pos.mpr (lcToTube_mem_forwardTube hz j)
            positivity) (by positivity)
      _ = _ := by ring
  have hden : ∏ ι : LCIdx k, ‖z ι‖ ^ (P + 2) ≤ ‖tubeDerivPoly (P + 2) (lcToTube z)‖ := by
    rw [tubeDerivPoly_lcToTube, norm_mul, norm_pow, Complex.norm_ofNat, norm_prod]
    simp_rw [norm_pow]
    exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => by positivity) (one_le_pow₀ (by norm_num))
  have hden_pos : 0 < ∏ ι : LCIdx k, ‖z ι‖ ^ (P + 2) :=
    Finset.prod_pos fun ι _ => pow_pos (norm_pos_iff.mpr (fun h0 => by
      have := congr_arg Complex.re h0; simp [z] at this; linarith [hσ ι])) _
  rw [norm_div]
  calc ‖regTube hm hlam k ε hε (lcToTube z)‖ / ‖tubeDerivPoly (P + 2) (lcToTube z)‖
      ≤ (C * ∏ ι : LCIdx k, (1 + ‖z ι‖) ^ P * (1 + (σ ι)⁻¹) ^ Q) / ∏ ι : LCIdx k, ‖z ι‖ ^ (P + 2) :=
        div_le_div₀ (mul_nonneg hC (Finset.prod_nonneg fun ι _ => by have := hσ ι; positivity))
          hnum hden_pos hden
    _ = C * ∏ ι : LCIdx k, ((1 + ‖z ι‖) ^ P * (1 + (σ ι)⁻¹) ^ Q / ‖z ι‖ ^ (P + 2)) := by
        rw [mul_div_assoc, Finset.prod_div_distrib]
    _ ≤ C * ∏ ι : LCIdx k, (1 + (σ ι)⁻¹) ^ (P + Q) * ((σ ι) ^ 2 + (t ι) ^ 2)⁻¹ := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun ι _ => by have := hσ ι; positivity) fun ι _ => ?_) hC
        have hnz_pos : 0 < ‖z ι‖ := norm_pos_iff.mpr fun h0 => by
          have := congr_arg Complex.re h0; simp [z] at this; linarith [hσ ι]
        have hσ_le : σ ι ≤ ‖z ι‖ := by simpa [z] using Complex.re_le_norm (z ι)
        have h1z : 1 + ‖z ι‖ ≤ (1 + (σ ι)⁻¹) * ‖z ι‖ := by
          have h1 : 1 ≤ (σ ι)⁻¹ * ‖z ι‖ := (inv_mul_eq_div (σ ι) ‖z ι‖).symm ▸ (one_le_div (hσ ι)).mpr hσ_le
          linarith
        have h1zP : (1 + ‖z ι‖) ^ P ≤ (1 + (σ ι)⁻¹) ^ P * ‖z ι‖ ^ P := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1z P
        have hsq_eq : ‖z ι‖ ^ 2 = (σ ι) ^ 2 + (t ι) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [z, sq]
        rw [pow_add (1 + (σ ι)⁻¹) P Q, div_le_iff₀ (pow_pos hnz_pos (P + 2)), pow_add ‖z ι‖ P 2, hsq_eq]
        have hpos_sq : 0 < (σ ι) ^ 2 + (t ι) ^ 2 := by have := hσ ι; positivity
        calc (1 + ‖z ι‖) ^ P * (1 + (σ ι)⁻¹) ^ Q
            ≤ ((1 + (σ ι)⁻¹) ^ P * ‖z ι‖ ^ P) * (1 + (σ ι)⁻¹) ^ Q :=
              mul_le_mul_of_nonneg_right h1zP (by have := hσ ι; positivity)
          _ = (1 + (σ ι)⁻¹) ^ P * (1 + (σ ι)⁻¹) ^ Q * ((σ ι) ^ 2 + (t ι) ^ 2)⁻¹ *
                (‖z ι‖ ^ P * ((σ ι) ^ 2 + (t ι) ^ 2)) := by field_simp [hpos_sq.ne']

lemma regTubeInvLaplace_continuous (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Continuous (regTubeInvLaplace hm hlam k hε) :=
  polytubeInvLaplace_continuous (regTube_div_diff hm hlam k hε hε1) (regTube_div_bound hm hlam k hε hε1)

lemma regTubeInvLaplace_eq_zero_of_neg (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {u : LCIdx k → ℝ} {ι₀ : LCIdx k} (hu : u ι₀ < 0) :
    regTubeInvLaplace hm hlam k hε u = 0 :=
  polytubeInvLaplace_eq_zero_of_neg (regTube_div_diff hm hlam k hε hε1)
    (mul_nonneg (le_trans zero_le_one (regTubeBoundC_ge_one hm hlam k)) (pow_nonneg (inv_nonneg.mpr hε.le) _))
    (regTube_div_bound hm hlam k hε hε1) hu

/-- Uniform `ε`-explicit polynomial bound on `regTubeInvLaplace hm hlam k hε u` over `[0, ∞)^{2k}`. -/
theorem regTubeInvLaplace_poly_bound (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {u : LCIdx k → ℝ} (hu : ∀ ι, 0 ≤ u ι) :
    ‖regTubeInvLaplace hm hlam k hε u‖ ≤
      (regTubeBoundC hm hlam k * (Real.exp 1 * (2 : ℝ) ^ (regTubeBoundP hm hlam k + regTubeBoundQ hm hlam k)) ^ (2 * k)) *
        ε⁻¹ ^ regTubeBoundN hm hlam k *
        ∏ ι : LCIdx k, (1 + u ι) ^ (regTubeBoundP hm hlam k + regTubeBoundQ hm hlam k + 1) := by
  have hpb := polytubeInvLaplace_poly_bound (regTube_div_diff hm hlam k hε hε1)
    (mul_nonneg (le_trans zero_le_one (regTubeBoundC_ge_one hm hlam k)) (pow_nonneg (inv_nonneg.mpr hε.le) _))
    (regTube_div_bound hm hlam k hε hε1) hu
  have hcard : Fintype.card (LCIdx k) = 2 * k := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
  rw [hcard] at hpb
  exact hpb.trans_eq (by ring)

/-- Exact Laplace transform identity for `regTubeInvLaplace`. -/
theorem regTubeInvLaplace_laplace_eq (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {z : LCIdx k → ℂ} (hz : z ∈ RightPolytube (LCIdx k)) :
    ∫ u : LCIdx k → ℝ, regTubeInvLaplace hm hlam k hε u * Complex.exp (-∑ ι : LCIdx k, z ι * (u ι : ℂ)) =
      regTube hm hlam k ε hε (lcToTube z) / tubeDerivPoly (regTubeBoundP hm hlam k + 2) (lcToTube z) :=
  (polytube_eq_laplace_of_invLaplace (regTube_div_diff hm hlam k hε hε1)
    (mul_nonneg (le_trans zero_le_one (regTubeBoundC_ge_one hm hlam k)) (pow_nonneg (inv_nonneg.mpr hε.le) _))
    (regTube_div_bound hm hlam k hε hε1) hz).symm

end RegTubeInvLaplaceProps

/-! ### 2. Exact Fourier–Laplace Pairing and Deconvolution Consistency Theorem -/

section ConsistencyMain

variable {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)

private lemma integrable_orthant_poly_exp (M : ℕ) :
    Integrable (fun r : ℝ => if 0 ≤ r then (1 + r) ^ (M + 1) * Real.exp (-r) else 0) volume := by
  let A : ℝ := (2 : ℝ) ^ (M + 1) * (1 + ((M + 1).factorial : ℝ) / (1 / 2 : ℝ) ^ (M + 1))
  have hpos : IntegrableOn (fun r : ℝ => (1 + r) ^ (M + 1) * Real.exp (-r)) (Set.Ici 0) volume := by
    have hdom : IntegrableOn (fun r : ℝ => A * Real.exp (-(1 / 2 : ℝ) * r)) (Set.Ici 0) volume :=
      IntegrableOn.congr_set_ae ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul A)
        Ioi_ae_eq_Ici.symm
    refine hdom.mono' (by fun_prop) ((ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ fun r (hr : 0 ≤ r) => ?_))
    rw [Real.norm_of_nonneg (by positivity)]
    have hpow : (1 + r) ^ (M + 1) ≤ (2 : ℝ) ^ (M + 1) * (1 + r ^ (M + 1)) := by
      rcases le_total r 1 with h | h
      · have : (1 + r) ^ (M + 1) ≤ (2 : ℝ) ^ (M + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
        linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (M + 1) * r ^ (M + 1) by positivity]
      · have : (1 + r) ^ (M + 1) ≤ (2 * r) ^ (M + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
        rw [mul_pow] at this; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (M + 1) by positivity]
    have hfac : r ^ (M + 1) * Real.exp (-(1 / 2 : ℝ) * r) ≤ ((M + 1).factorial : ℝ) / (1 / 2 : ℝ) ^ (M + 1) := by
      have h1 := Real.pow_div_factorial_le_exp ((1 / 2 : ℝ) * r) (by positivity) (M + 1)
      have h2 : r ^ (M + 1) ≤ ((M + 1).factorial : ℝ) / (1 / 2 : ℝ) ^ (M + 1) * Real.exp ((1 / 2 : ℝ) * r) := by
        calc r ^ (M + 1) = ((M + 1).factorial : ℝ) / (1 / 2 : ℝ) ^ (M + 1) *
              (((1 / 2 : ℝ) * r) ^ (M + 1) / ((M + 1).factorial : ℝ)) := by
              rw [mul_pow]; field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos (M + 1))).ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
      have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(1 / 2 : ℝ) * r)).le
      rw [mul_assoc, ← Real.exp_add, show (1 / 2 : ℝ) * r + -(1 / 2 : ℝ) * r = 0 by ring,
        Real.exp_zero, mul_one] at hmul
      exact hmul
    have hsplit : Real.exp (-r) = Real.exp (-(1 / 2 : ℝ) * r) * Real.exp (-(1 / 2 : ℝ) * r) := by
      rw [← Real.exp_add]; congr 1; ring
    have he1 : Real.exp (-(1 / 2 : ℝ) * r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [hsplit]
    calc (1 + r) ^ (M + 1) * (Real.exp (-(1 / 2 : ℝ) * r) * Real.exp (-(1 / 2 : ℝ) * r))
        ≤ ((2 : ℝ) ^ (M + 1) * (1 + r ^ (M + 1))) * (Real.exp (-(1 / 2 : ℝ) * r) * Real.exp (-(1 / 2 : ℝ) * r)) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (2 : ℝ) ^ (M + 1) * (Real.exp (-(1 / 2 : ℝ) * r) + r ^ (M + 1) * Real.exp (-(1 / 2 : ℝ) * r)) *
            Real.exp (-(1 / 2 : ℝ) * r) := by ring
      _ ≤ A * Real.exp (-(1 / 2 : ℝ) * r) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (Real.exp_pos _).le
  rw [← integrable_indicator_iff measurableSet_Ici] at hpos
  exact hpos.congr (ae_of_all _ fun r => by by_cases hr : 0 ≤ r <;> simp [hr])

/-- **Exact Fourier–Laplace Pairing Formula:** relates the distribution pairing of
`regTubeInvLaplace_ε₁` against `lcDiagDeriv d_k (regMultiplier_ε₂ * χ)` directly to the
double-mollified holomorphic tube `regTubeConv_ε₁,ε₂`. -/
theorem regTubeInvLaplace_pairing_eq_fourier (k : ℕ) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂ : 0 < ε₂) (hε₂1 : ε₂ ≤ 1)
    {χ : (LCIdx k → ℝ) → ℂ} (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ_cs : HasCompactSupport χ) :
    (4 : ℂ) ^ (k * (regTubeBoundP hm hlam k + 2)) *
        ∫ u : LCIdx k → ℝ, regTubeInvLaplace hm hlam k hε₁ u *
          lcDiagDeriv (regTubeBoundP hm hlam k + 2) (fun v => regMultiplier k ε₂ hε₂ v * χ v) u =
      ∫ ξ : EuclideanSpace ℝ (LCIdx k), (𝓕 (chiToSchwartz hχ_cd hχ_cs)) ξ *
        regTubeConv hm hlam k hε₁ hε₂ (lcToTube (fourierLC k ξ)) := by
  let d := regTubeBoundP hm hlam k + 2
  let M := regTubeBoundP hm hlam k + regTubeBoundQ hm hlam k
  let Φ := 𝓕 (chiToSchwartz hχ_cd hχ_cs)
  let F₁ := regTubeInvLaplace hm hlam k hε₁
  let Wx : (Fin (k + 1) → ℝ × ℝ) → ℂ := fun x =>
    ∏ i : Fin (k + 1), ((gevreyScaledBump ε₂ hε₂).fn.toFun (x i) : ℂ)
  let G : (LCIdx k → ℝ) → EuclideanSpace ℝ (LCIdx k) → (Fin (k + 1) → ℝ × ℝ) → ℂ := fun u ξ x =>
    F₁ u * Φ ξ * Wx x * (∏ ι : LCIdx k, (fourierLC k ξ ι + regShiftLC ε₂ x ι) ^ d) *
      Complex.exp (-∑ ι : LCIdx k, (fourierLC k ξ ι + regShiftLC ε₂ x ι) * (u ι : ℂ))
  let C_F₁ : ℝ := (regTubeBoundC hm hlam k * (Real.exp 1 * (2 : ℝ) ^ M) ^ (2 * k)) * ε₁⁻¹ ^ regTubeBoundN hm hlam k
  let domU : (LCIdx k → ℝ) → ℝ := fun u => C_F₁ * ∏ ι : LCIdx k, if 0 ≤ u ι then (1 + u ι) ^ (M + 1) * Real.exp (-u ι) else 0
  have hdomU_int : Integrable domU volume := (Integrable.fintype_prod fun _ : LCIdx k => integrable_orthant_poly_exp M).const_mul C_F₁
  let C_p : ℝ := (3 + 2 * Real.pi) ^ (2 * k * d)
  let domXi : EuclideanSpace ℝ (LCIdx k) → ℝ := fun ξ => C_p * ((1 + ‖ξ‖) ^ (2 * k * d) * ‖Φ ξ‖)
  have hdomXi_int : Integrable domXi volume := (schwartz_integrable_one_add_norm_pow Φ (2 * k * d)).const_mul C_p
  let domX : (Fin (k + 1) → ℝ × ℝ) → ℝ := fun x => ∏ i : Fin (k + 1), |(gevreyScaledBump ε₂ hε₂).fn.toFun (x i)|
  have hdomX_int : Integrable domX volume := Integrable.fintype_prod fun _ : Fin (k + 1) =>
    (gevreyScaledBump ε₂ hε₂).fn.continuous.abs.integrable_of_hasCompactSupport
      ((gevreyScaledBump ε₂ hε₂).fn.hasCompactSupport.comp_left abs_zero)
  have hG_bd (u : LCIdx k → ℝ) (ξ : EuclideanSpace ℝ (LCIdx k)) (x : Fin (k + 1) → ℝ × ℝ) :
      ‖G u ξ x‖ ≤ domU u * domXi ξ * domX x := by
    by_cases hu : ∀ ι : LCIdx k, 0 ≤ u ι
    · by_cases hx : ∀ i : Fin (k + 1), (gevreyScaledBump ε₂ hε₂).fn.toFun (x i) ≠ 0
      · have hWx_n : ‖Wx x‖ = domX x := by
          dsimp only [Wx, domX]; rw [norm_prod]
          exact Finset.prod_congr rfl fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs]
        have hF1_n := regTubeInvLaplace_poly_bound hm hlam k hε₁ hε₁1 hu
        have hsh_bd (ι : LCIdx k) := regShiftLC_bounds hε₂ (fun i => gevreyScaledBump_abs_le_half hε₂ (hx i)) ι
        have hre_ge (ι : LCIdx k) : 1 ≤ (fourierLC k ξ ι + regShiftLC ε₂ x ι).re := by
          rw [Complex.add_re, fourierLC_re]; linarith [(hsh_bd ι).1]
        have hexp_le : ‖Complex.exp (-∑ ι : LCIdx k, (fourierLC k ξ ι + regShiftLC ε₂ x ι) * (u ι : ℂ))‖ ≤
            ∏ ι : LCIdx k, Real.exp (-u ι) := by
          rw [Complex.norm_exp, ← Real.exp_sum]
          refine Real.exp_le_exp.mpr ?_
          rw [Complex.neg_re, Complex.re_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun ι _ => ?_
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
          nlinarith [hre_ge ι, hu ι]
        have hpoly_le : ‖∏ ι : LCIdx k, (fourierLC k ξ ι + regShiftLC ε₂ x ι) ^ d‖ ≤
            C_p * (1 + ‖ξ‖) ^ (2 * k * d) := by
          rw [norm_prod]
          have hcard : Fintype.card (LCIdx k) = 2 * k := by
            rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
          calc (∏ ι : LCIdx k, ‖(fourierLC k ξ ι + regShiftLC ε₂ x ι) ^ d‖)
              ≤ ∏ _ι : LCIdx k, ((3 + 2 * Real.pi) * (1 + ‖ξ‖)) ^ d := by
                refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun ι _ => ?_
                rw [norm_pow]
                refine pow_le_pow_left₀ (norm_nonneg _) ?_ d
                have hsh2 : ‖regShiftLC ε₂ x ι‖ ≤ 2 := by linarith [(hsh_bd ι).2]
                calc ‖fourierLC k ξ ι + regShiftLC ε₂ x ι‖
                    ≤ ‖fourierLC k ξ ι‖ + ‖regShiftLC ε₂ x ι‖ := norm_add_le _ _
                  _ ≤ (1 + 2 * Real.pi) * (1 + ‖ξ‖) + 2 := add_le_add (fourierLC_norm_le k ξ ι) hsh2
                  _ ≤ (3 + 2 * Real.pi) * (1 + ‖ξ‖) := by nlinarith [norm_nonneg ξ]
            _ = (((3 + 2 * Real.pi) * (1 + ‖ξ‖)) ^ d) ^ (2 * k) := by
                rw [Finset.prod_const, Finset.card_univ, hcard]
            _ = C_p * (1 + ‖ξ‖) ^ (2 * k * d) := by
                rw [← pow_mul, mul_comm d (2 * k), mul_pow]
        have hdomU_eq : domU u = C_F₁ * (∏ ι : LCIdx k, (1 + u ι) ^ (M + 1)) * ∏ ι : LCIdx k, Real.exp (-u ι) := by
          dsimp only [domU]; rw [mul_assoc C_F₁, ← Finset.prod_mul_distrib]
          congr 1; exact Finset.prod_congr rfl fun ι _ => by simp [hu ι]
        dsimp only [G]
        rw [norm_mul, norm_mul, norm_mul, norm_mul, hWx_n, hdomU_eq]
        dsimp only [domXi]
        have hCF1_nn : 0 ≤ C_F₁ := mul_nonneg (mul_nonneg
          (le_trans zero_le_one (regTubeBoundC_ge_one hm hlam k)) (by positivity))
          (pow_nonneg (inv_nonneg.mpr hε₁.le) _)
        have hpu_nn : 0 ≤ ∏ ι : LCIdx k, (1 + u ι) ^ (M + 1) :=
          Finset.prod_nonneg fun ι _ => pow_nonneg (by linarith [hu ι]) _
        have hdx_nn : 0 ≤ domX x := Finset.prod_nonneg fun _ _ => abs_nonneg _
        have hCp_nn : 0 ≤ C_p := by dsimp only [C_p]; positivity
        calc ‖F₁ u‖ * ‖Φ ξ‖ * domX x * ‖∏ ι : LCIdx k, (fourierLC k ξ ι + regShiftLC ε₂ x ι) ^ d‖ *
              ‖Complex.exp (-∑ ι : LCIdx k, (fourierLC k ξ ι + regShiftLC ε₂ x ι) * (u ι : ℂ))‖
            ≤ (C_F₁ * ∏ ι : LCIdx k, (1 + u ι) ^ (M + 1)) * ‖Φ ξ‖ * domX x *
                (C_p * (1 + ‖ξ‖) ^ (2 * k * d)) * (∏ ι : LCIdx k, Real.exp (-u ι)) := by
              have h1 : ‖F₁ u‖ * ‖Φ ξ‖ * domX x ≤ (C_F₁ * ∏ ι : LCIdx k, (1 + u ι) ^ (M + 1)) * ‖Φ ξ‖ * domX x :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF1_n (norm_nonneg _)) hdx_nn
              have h2 := mul_le_mul h1 hpoly_le (norm_nonneg _)
                (mul_nonneg (mul_nonneg (mul_nonneg hCF1_nn hpu_nn) (norm_nonneg _)) hdx_nn)
              exact mul_le_mul h2 hexp_le (norm_nonneg _)
                (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCF1_nn hpu_nn) (norm_nonneg _)) hdx_nn)
                  (mul_nonneg hCp_nn (pow_nonneg (by positivity) _)))
          _ = _ := by ring
      · push Not at hx; rcases hx with ⟨i, hi⟩
        have h0c : Wx x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
        have h0r : domX x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
        simp [G, h0c, h0r]
    · push Not at hu; rcases hu with ⟨ι₀, hι₀⟩
      have hF0 : F₁ u = 0 := regTubeInvLaplace_eq_zero_of_neg hm hlam k hε₁ hε₁1 hι₀
      rw [show G u ξ x = 0 by simp [G, hF0], norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (le_trans zero_le_one (regTubeBoundC_ge_one hm hlam k)) (by positivity))
        (pow_nonneg (inv_nonneg.mpr hε₁.le) _))
        (Finset.prod_nonneg fun ι _ => by split_ifs <;> positivity)) (by positivity))
        (Finset.prod_nonneg fun _ _ => abs_nonneg _)
  have hG_cont : Continuous (fun p : ((LCIdx k → ℝ) × EuclideanSpace ℝ (LCIdx k)) × (Fin (k + 1) → ℝ × ℝ) =>
      G p.1.1 p.1.2 p.2) := by
    have hflc (ι : LCIdx k) : Continuous (fun ξ : EuclideanSpace ℝ (LCIdx k) => fourierLC k ξ ι) := by
      unfold fourierLC; fun_prop
    have hrs (ι : LCIdx k) : Continuous (fun x : Fin (k + 1) → ℝ × ℝ => regShiftLC ε₂ x ι) := by
      rcases ι with ⟨j, b⟩
      cases b <;> unfold regShiftLC tubeToLC <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
    have hWx_c : Continuous Wx := continuous_finsetProd Finset.univ fun i _ =>
      Complex.continuous_ofReal.comp ((gevreyScaledBump ε₂ hε₂).fn.continuous.comp (continuous_apply i))
    have hF1_c : Continuous F₁ := regTubeInvLaplace_continuous hm hlam k hε₁ hε₁1
    exact (((((hF1_c.comp (continuous_fst.comp continuous_fst)).mul
        (Φ.continuous.comp (continuous_snd.comp continuous_fst))).mul
        (hWx_c.comp continuous_snd)).mul
        (continuous_finsetProd Finset.univ fun ι _ =>
          ((hflc ι).comp (continuous_snd.comp continuous_fst) |>.add ((hrs ι).comp continuous_snd)).pow d)).mul
        (Complex.continuous_exp.comp (continuous_finsetSum Finset.univ fun ι _ =>
          (((hflc ι).comp (continuous_snd.comp continuous_fst)).add ((hrs ι).comp continuous_snd)).mul
            (Complex.continuous_ofReal.comp ((continuous_apply ι).comp (continuous_fst.comp continuous_fst)))).neg))
  have hG_int_ux : ∀ ξ, Integrable (Function.uncurry fun u x => G u ξ x) (volume.prod volume) := fun ξ => by
    have hdom : Integrable (fun p : (LCIdx k → ℝ) × (Fin (k + 1) → ℝ × ℝ) => (domU p.1 * domXi ξ) * domX p.2)
        (volume.prod volume) := (hdomU_int.mul_const (domXi ξ)).mul_prod hdomX_int
    refine hdom.mono' (hG_cont.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)).aestronglyMeasurable
      (ae_of_all _ fun p => hG_bd p.1 ξ p.2)
  have hG_int_uxi : Integrable (Function.uncurry fun u ξ => ∫ x : Fin (k + 1) → ℝ × ℝ, G u ξ x)
      (volume.prod volume) := by
    have hdom : Integrable (fun p : (LCIdx k → ℝ) × EuclideanSpace ℝ (LCIdx k) =>
        (domU p.1 * domXi p.2) * ∫ x : Fin (k + 1) → ℝ × ℝ, domX x) (volume.prod volume) :=
      (hdomU_int.mul_prod hdomXi_int).mul_const _
    refine hdom.mono' (hG_cont.aestronglyMeasurable.integral_prod_right') (ae_of_all _ fun p => ?_)
    calc ‖∫ x : Fin (k + 1) → ℝ × ℝ, G p.1 p.2 x‖
        ≤ ∫ x : Fin (k + 1) → ℝ × ℝ, ‖G p.1 p.2 x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x : Fin (k + 1) → ℝ × ℝ, (domU p.1 * domXi p.2) * domX x :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hdomX_int.const_mul _)
            (ae_of_all _ fun x => hG_bd p.1 p.2 x)
      _ = (domU p.1 * domXi p.2) * ∫ x : Fin (k + 1) → ℝ × ℝ, domX x := integral_const_mul _ _
  have hstep1 : ∫ u : LCIdx k → ℝ, F₁ u * lcDiagDeriv d (fun v => regMultiplier k ε₂ hε₂ v * χ v) u =
      ∫ u : LCIdx k → ℝ, ∫ ξ : EuclideanSpace ℝ (LCIdx k), ∫ x : Fin (k + 1) → ℝ × ℝ, G u ξ x := by
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    rw [lcDiagDeriv_regMultiplier_mul_eq hε₂ hχ_cd hχ_cs u, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only
    rw [← mul_assoc, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by dsimp only [G, Wx]; ring)
  rw [show (4 : ℂ) ^ (k * (regTubeBoundP hm hlam k + 2)) *
      ∫ u : LCIdx k → ℝ, F₁ u * lcDiagDeriv d (fun v => regMultiplier k ε₂ hε₂ v * χ v) u =
      (4 : ℂ) ^ (k * d) * ∫ u : LCIdx k → ℝ, F₁ u * lcDiagDeriv d (fun v => regMultiplier k ε₂ hε₂ v * χ v) u from rfl,
    hstep1, integral_integral_swap hG_int_uxi, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only
  rw [integral_integral_swap (hG_int_ux ξ), ← integral_const_mul]
  unfold regTubeConv
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  by_cases hx : ∀ i : Fin (k + 1), (gevreyScaledBump ε₂ hε₂).fn.toFun (x i) ≠ 0
  · let z : LCIdx k → ℂ := fun ι => fourierLC k ξ ι + regShiftLC ε₂ x ι
    have hz : z ∈ RightPolytube (LCIdx k) := fun ι => by
      have hsh := (regShiftLC_bounds hε₂ (fun i => gevreyScaledBump_abs_le_half hε₂ (hx i)) ι).1
      change 0 < (fourierLC k ξ ι + regShiftLC ε₂ x ι).re
      rw [Complex.add_re, fourierLC_re]; linarith
    have hlhs : (4 : ℂ) ^ (k * d) * ∫ u : LCIdx k → ℝ, G u ξ x =
        Φ ξ * Wx x * tubeDerivPoly d (lcToTube z) *
          ∫ u : LCIdx k → ℝ, F₁ u * Complex.exp (-∑ ι : LCIdx k, z ι * (u ι : ℂ)) := by
      rw [tubeDerivPoly_lcToTube, ← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun u => by dsimp only [G, z]; ring)
    rw [hlhs, regTubeInvLaplace_laplace_eq hm hlam k hε₁ hε₁1 hz]
    have htube_ne : tubeDerivPoly d (lcToTube z) ≠ 0 := by
      rw [tubeDerivPoly_lcToTube]
      refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (Finset.prod_ne_zero_iff.mpr fun ι _ => ?_)
      exact pow_ne_zero _ fun h0 => by have := congr_arg Complex.re h0; simp at this; linarith [hz ι]
    have hshift_eq : lcToTube z = regTubeShift ε₂ x (lcToTube (fourierLC k ξ)) := by
      rw [← lcToTube_tubeToLC (regTubeShift ε₂ x (lcToTube (fourierLC k ξ)))]
      congr 1; funext ι; rw [tubeToLC_regTubeShift, tubeToLC_lcToTube]
    rw [mul_assoc (Φ ξ * Wx x), mul_div_cancel₀ _ htube_ne, hshift_eq]; dsimp only [Wx]; ring
  · push Not at hx; rcases hx with ⟨i, hi⟩
    have h0c : Wx x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    have hG0 : (fun u => G u ξ x) = fun _ => 0 := funext fun u => by simp [G, h0c]
    rw [hG0, integral_zero, mul_zero]; dsimp only [Wx] at h0c; simp [h0c]

/-- **Deconvolution Consistency Theorem:** for EVERY `k : ℕ`, EVERY `m > 0, lam ≥ 0`,
EVERY `ε₁, ε₂ ∈ (0, 1]`, and EVERY smooth compactly supported `χ : (LCIdx k → ℝ) → ℂ`,
the regularized inverse-Laplace densities satisfy exact convolution compatibility. -/
theorem regTubeInvLaplace_consistency (k : ℕ) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂ : 0 < ε₂) (hε₂1 : ε₂ ≤ 1)
    {χ : (LCIdx k → ℝ) → ℂ} (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ_cs : HasCompactSupport χ) :
    (4 : ℂ) ^ (k * (regTubeBoundP hm hlam k + 2)) *
        ∫ u : LCIdx k → ℝ, regTubeInvLaplace hm hlam k hε₁ u *
          lcDiagDeriv (regTubeBoundP hm hlam k + 2) (fun v => regMultiplier k ε₂ hε₂ v * χ v) u =
      (4 : ℂ) ^ (k * (regTubeBoundP hm hlam k + 2)) *
        ∫ u : LCIdx k → ℝ, regTubeInvLaplace hm hlam k hε₂ u *
          lcDiagDeriv (regTubeBoundP hm hlam k + 2) (fun v => regMultiplier k ε₁ hε₁ v * χ v) u := by
  rw [regTubeInvLaplace_pairing_eq_fourier hm hlam k hε₁ hε₁1 hε₂ hε₂1 hχ_cd hχ_cs,
    regTubeInvLaplace_pairing_eq_fourier hm hlam k hε₂ hε₂1 hε₁ hε₁1 hχ_cd hχ_cs]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only; congr 1
  exact regTubeConv_comm hm hlam k hε₁ hε₁1 hε₂ hε₂1
    (lcToTube_mem_forwardTube (fourierLC_mem_rightPolytube k ξ))

end ConsistencyMain

end

end SymmetryPhysics.QFT2D.Phi42D
