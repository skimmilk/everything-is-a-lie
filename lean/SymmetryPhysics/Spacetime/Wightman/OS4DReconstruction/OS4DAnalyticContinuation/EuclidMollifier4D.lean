/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.EuclidRegMatch4D

/-!
# Gevrey Mollifier Scaling, Convergence, and Regularized Schwinger Integral

Establishes the Schwinger-side half of the `ε → 0⁺` Euclidean matching argument:
1. Exact scaling `nPointMinkFourierPosCLE_gevreyBump_scale`: `(ℱ B_ε) p = (ℱ B_1) (ε • p)`.
2. Schwartz-space convergence `tendsto_fourier_gevreyBump_smul`: `smulLeftCLM (ℱ B_ε) Ψ → Ψ`
   as `ε → 0⁺`.
3. `schwinger_regConv_eq_integral`: for `0 < ε ≤ min 1 (δ / 4)` and compactly-supported `G`
   supported in `∀ j, δ ≤ ξ j 0`, the Fourier-mollified Schwinger evaluation equals
   `∫ ξ, G ξ * regTube4D E m ε hε (fun j => ((ξ j 0 - ε : ℝ) : ℂ)) (fun j a => ξ j a.succ)`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
open SymmetryPhysics.QFT2D.Phi42D
open MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical Matrix

noncomputable section

/-- Exact scaling of `nPointMinkFourierPosCLE` on `prodSchwartz fun _ => gevreyBump4D ε hε`:
`(ℱ B_ε)(p) = (ℱ B_1)(ε • p)`. -/
lemma nPointMinkFourierPosCLE_gevreyBump_scale (n : ℕ) {ε : ℝ} (hε : 0 < ε) (p : Fin n → Momentum) :
    nPointMinkFourierPosCLE n (prodSchwartz fun _ : Fin n => gevreyBump4D ε hε) p =
      nPointMinkFourierPosCLE n (prodSchwartz fun _ : Fin n => gevreyBump4D 1 zero_lt_one) (ε • p) := by
  rw [nPointMinkFourierPosCLE_apply, nPointMinkFourierPosCLE_apply, nPointMinkFourierPos, nPointMinkFourierPos]
  have hcomp : ∫ x : Fin n → Momentum,
      (prodSchwartz fun _ : Fin n => gevreyBump4D ε hε) x *
        Complex.exp (I * ∑ k : Fin n, (minkowskiBilin (p k) (x k) : ℂ)) =
      (ε ^ (4 * n) : ℝ) • ∫ y : Fin n → Momentum,
        (prodSchwartz fun _ : Fin n => gevreyBump4D ε hε) (ε • y) *
          Complex.exp (I * ∑ k : Fin n, (minkowskiBilin (p k) ((ε • y) k) : ℂ)) := by
    have hsmul := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Fin n → Momentum)))
      (fun x : Fin n → Momentum =>
        (prodSchwartz fun _ : Fin n => gevreyBump4D ε hε) x *
          Complex.exp (I * ∑ k : Fin n, (minkowskiBilin (p k) (x k) : ℂ))) ε (hR := hε.le)
    have hdim : Module.finrank ℝ (Fin n → Momentum) = 4 * n := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      have h4 : Module.finrank ℝ Momentum = 4 := by rw [Module.finrank_pi_fintype]; simp
      rw [h4, smul_eq_mul, mul_comm]
    rw [hdim] at hsmul
    have h1 := congrArg ((ε ^ (4 * n)) • ·) hsmul
    rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul] at h1
    exact h1.symm
  rw [hcomp, Complex.real_smul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  have hB_scale : ((ε ^ (4 * n) : ℝ) : ℂ) * (prodSchwartz fun _ : Fin n => gevreyBump4D ε hε) (ε • y) =
      (prodSchwartz fun _ : Fin n => gevreyBump4D 1 zero_lt_one) y := by
    change ((ε ^ (4 * n) : ℝ) : ℂ) * (∏ k : Fin n, ∏ μ : Fin 4, (gevreyScaled1D ε (ε * y k μ) : ℂ)) =
      ∏ k : Fin n, ∏ μ : Fin 4, (gevreyScaled1D 1 (y k μ) : ℂ)
    have h1 (k : Fin n) (μ : Fin 4) : (gevreyScaled1D ε (ε * y k μ) : ℂ) =
        ((ε⁻¹ : ℝ) : ℂ) * (gevreyScaled1D 1 (y k μ) : ℂ) := by
      simp [gevreyScaled1D, mul_div_cancel_left₀ _ hε.ne']
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow : (((ε⁻¹ : ℝ) : ℂ) ^ 4) ^ n = (((ε ^ (4 * n) : ℝ) : ℂ))⁻¹ := by
      push_cast; rw [← pow_mul, inv_pow]
    rw [hpow, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast (by positivity : (0 : ℝ) < ε ^ (4 * n)).ne'), one_mul]
  have hpair : ∑ k : Fin n, (minkowskiBilin (p k) ((ε • y) k) : ℂ) =
      ∑ k : Fin n, (minkowskiBilin ((ε • p) k) (y k) : ℂ) := by
    refine Finset.sum_congr rfl fun k _ => congrArg Complex.ofReal ?_
    change minkDot (p k) (ε • y k) = minkDot (ε • p k) (y k)
    simp only [minkDot, Pi.smul_apply, smul_eq_mul]; ring
  rw [← mul_assoc, hB_scale, hpair]

/-- Value at `0` of `nPointMinkFourierPosCLE n (prodSchwartz fun _ => gevreyBump4D 1 zero_lt_one)` is `1`. -/
lemma nPointMinkFourierPosCLE_gevreyBump_zero (n : ℕ) :
    nPointMinkFourierPosCLE n (prodSchwartz fun _ : Fin n => gevreyBump4D 1 zero_lt_one) 0 = 1 := by
  rw [nPointMinkFourierPosCLE_apply, nPointMinkFourierPos]
  have hzero : (fun x : Fin n → Momentum =>
      (prodSchwartz fun _ : Fin n => gevreyBump4D 1 zero_lt_one) x *
        Complex.exp (I * ∑ k : Fin n, (minkowskiBilin ((0 : Fin n → Momentum) k) (x k) : ℂ))) =
      fun x => ∏ k : Fin n, gevreyBump4D 1 zero_lt_one (x k) := funext fun x => by
    have h0 : ∑ k : Fin n, (minkowskiBilin ((0 : Fin n → Momentum) k) (x k) : ℂ) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [minkowskiBilin, minkDot]
    rw [h0, mul_zero, Complex.exp_zero, mul_one]; rfl
  rw [hzero, volume_pi, MeasureTheory.integral_fintype_prod_eq_prod]
  have h1 : ∫ u : Momentum, gevreyBump4D 1 zero_lt_one u = 1 := by
    have hprod : (fun u : Fin 4 → ℝ => gevreyBump4D 1 zero_lt_one u) =
        fun u => ∏ μ : Fin 4, (gevreyScaled1D 1 (u μ) : ℂ) := rfl
    change ∫ u : Fin 4 → ℝ, gevreyBump4D 1 zero_lt_one u = 1
    rw [hprod, volume_pi, MeasureTheory.integral_fintype_prod_eq_prod (f := fun _ : Fin 4 => fun t : ℝ => (gevreyScaled1D 1 t : ℂ))]
    refine Finset.prod_eq_one fun μ _ => ?_
    have hint1 : Integrable (gevreyScaled1D 1) volume :=
      gevreyScaled1D_contDiff.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2)) fun t ht => by
          by_contra hnot; rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
          refine ht (gevreyScaled1D_eq_zero_of_abs_ge zero_lt_one ?_)
          rcases hnot with h | h
          · exact le_trans (by linarith) (neg_le_abs t)
          · exact le_trans h.le (le_abs_self t))
    exact (Complex.ofRealCLM.integral_comp_comm hint1).trans
      (by rw [Complex.ofRealCLM_apply, gevreyScaled1D_integral zero_lt_one, Complex.ofReal_one])
  simp [h1]

private lemma norm_iteratedFDeriv_scale_sub_one_le {n : ℕ} (F1 : SchwartzConfig n) (hF1_0 : F1 0 = 1)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (p : Fin n → Momentum) :
    (‖F1 (ε • p) - 1‖ ≤ ε * SchwartzMap.seminorm ℂ 0 1 F1 * ‖p‖) ∧
    (∀ i : ℕ, i ≠ 0 → ‖iteratedFDeriv ℝ i (fun q => F1 (ε • q) - 1) p‖ ≤ ε * SchwartzMap.seminorm ℂ 0 i F1) := by
  refine ⟨?_, fun i hi0 => ?_⟩
  · rw [← hF1_0]
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := ⇑F1) (C := SchwartzMap.seminorm ℂ 0 1 F1)
      (fun x _ => (F1.smooth ⊤).differentiable (by simp) x)
      (fun x _ => by
        simpa [pow_zero, one_mul, norm_iteratedFDeriv_one] using SchwartzMap.le_seminorm ℂ 0 1 F1 x)
      convex_univ (Set.mem_univ 0) (Set.mem_univ (ε • p))
    simpa [norm_smul, Real.norm_of_nonneg hε.le, mul_assoc, mul_left_comm] using hmvt
  · have hsub : iteratedFDeriv ℝ i (fun q => F1 (ε • q) - 1) p = iteratedFDeriv ℝ i (fun q => F1 (ε • q)) p := by
      have h1 : iteratedFDeriv ℝ i (fun _ : Fin n → Momentum => (1 : ℂ)) p = 0 := by
        rw [iteratedFDeriv_const_of_ne hi0 (1 : ℂ), Pi.zero_apply]
      have h2 := iteratedFDeriv_sub_apply (f := fun q : Fin n → Momentum => F1 (ε • q))
        (g := fun _ : Fin n → Momentum => (1 : ℂ))
        (((F1.smooth ⊤).comp ((contDiff_const (c := ε)).smul contDiff_id)).contDiffAt.of_le (by exact_mod_cast le_top))
        (contDiffAt_const (c := (1 : ℂ))) (x := p) (i := i)
      change iteratedFDeriv ℝ i ((fun q => F1 (ε • q)) - fun _ => (1 : ℂ)) p = _
      rw [h2, h1, sub_zero]
    rw [hsub]
    let Scl : (Fin n → Momentum) →L[ℝ] (Fin n → Momentum) := ε • ContinuousLinearMap.id ℝ (Fin n → Momentum)
    have hScl_norm : ‖Scl‖ ≤ ε := ContinuousLinearMap.opNorm_le_bound _ hε.le fun v => by
      simp [Scl, norm_smul, Real.norm_of_nonneg hε.le]
    have hder : iteratedFDeriv ℝ i (fun q => F1 (ε • q)) p =
        (iteratedFDeriv ℝ i (⇑F1) (ε • p)).compContinuousLinearMap fun _ => Scl :=
      Scl.iteratedFDeriv_comp_right (F1.smooth ⊤) p (by exact_mod_cast le_top)
    rw [hder]
    refine ((iteratedFDeriv ℝ i (⇑F1) (ε • p)).norm_compContinuousLinearMap_le _).trans ?_
    have hp_le : ∏ _j : Fin i, ‖Scl‖ ≤ ε ^ i := by
      calc ∏ _j : Fin i, ‖Scl‖ ≤ ∏ _j : Fin i, ε := Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => hScl_norm
        _ = ε ^ i := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hε_pow : ε ^ i ≤ ε := by
      calc ε ^ i ≤ ε ^ 1 := pow_le_pow_of_le_one hε.le hε1 (Nat.one_le_iff_ne_zero.mpr hi0)
        _ = ε := pow_one ε
    have hF1_le : ‖iteratedFDeriv ℝ i (⇑F1) (ε • p)‖ ≤ SchwartzMap.seminorm ℂ 0 i F1 := by
      simpa [pow_zero, one_mul] using SchwartzMap.le_seminorm ℂ 0 i F1 (ε • p)
    calc ‖iteratedFDeriv ℝ i (⇑F1) (ε • p)‖ * ∏ _j : Fin i, ‖Scl‖
        ≤ SchwartzMap.seminorm ℂ 0 i F1 * ε := mul_le_mul hF1_le (hp_le.trans hε_pow)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _) (apply_nonneg _ _)
      _ = ε * SchwartzMap.seminorm ℂ 0 i F1 := mul_comm _ _

private lemma seminorm_scale_sub_one_mul_le {n : ℕ} (F1 Ψ : SchwartzConfig n) (hF1_0 : F1 0 = 1)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (k N : ℕ) (φ : SchwartzConfig n)
    (hφ : ∀ q, φ q = (F1 (ε • q) - 1) * Ψ q) :
    SchwartzMap.seminorm ℂ k N φ ≤
      ε * ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
        (if i = 0 then SchwartzMap.seminorm ℂ 0 1 F1 * SchwartzMap.seminorm ℂ (k + 1) N Ψ
         else SchwartzMap.seminorm ℂ 0 i F1 * SchwartzMap.seminorm ℂ k (N - i) Ψ) := by
  have hC_nn : 0 ≤ ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
      (if i = 0 then SchwartzMap.seminorm ℂ 0 1 F1 * SchwartzMap.seminorm ℂ (k + 1) N Ψ
       else SchwartzMap.seminorm ℂ 0 i F1 * SchwartzMap.seminorm ℂ k (N - i) Ψ) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (by
      split_ifs <;> exact mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
  refine SchwartzMap.seminorm_le_bound ℂ k N φ (mul_nonneg hε.le hC_nn) fun p => ?_
  let g (q : Fin n → Momentum) : ℂ := F1 (ε • q) - 1
  have hdiff_eq : (⇑φ : (Fin n → Momentum) → ℂ) = fun q => g q * Ψ q := funext hφ
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g :=
    ((F1.smooth ⊤).comp ((contDiff_const (c := ε)).smul contDiff_id)).sub (contDiff_const (c := (1 : ℂ)))
  rw [hdiff_eq]
  have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := N) (N := (⊤ : ℕ∞)) hg_smooth (Ψ.smooth ⊤) p (by exact_mod_cast le_top)
  refine (mul_le_mul_of_nonneg_left hleib (pow_nonneg (norm_nonneg p) k)).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  have hbd := norm_iteratedFDeriv_scale_sub_one_le F1 hF1_0 hε hε1 p
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi0 : i = 0
  · subst hi0; simp only [↓reduceIte, Nat.sub_zero, norm_iteratedFDeriv_zero]
    have hΨ_le := SchwartzMap.le_seminorm ℂ (k + 1) N Ψ p
    calc ‖p‖ ^ k * ((N.choose 0 : ℝ) * ‖g p‖ * ‖iteratedFDeriv ℝ N (⇑Ψ) p‖)
        ≤ ‖p‖ ^ k * ((N.choose 0 : ℝ) * (ε * SchwartzMap.seminorm ℂ 0 1 F1 * ‖p‖) * ‖iteratedFDeriv ℝ N (⇑Ψ) p‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hbd.1 (Nat.cast_nonneg _)) (norm_nonneg _)) (pow_nonneg (norm_nonneg p) k)
      _ = ε * ((N.choose 0 : ℝ) * (SchwartzMap.seminorm ℂ 0 1 F1 * (‖p‖ ^ (k + 1) * ‖iteratedFDeriv ℝ N (⇑Ψ) p‖))) := by
          rw [pow_succ]; ring
      _ ≤ ε * ((N.choose 0 : ℝ) * (SchwartzMap.seminorm ℂ 0 1 F1 * SchwartzMap.seminorm ℂ (k + 1) N Ψ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hΨ_le (apply_nonneg _ _)) (Nat.cast_nonneg _)) hε.le
  · simp only [if_neg hi0]
    have hΨ_le := SchwartzMap.le_seminorm ℂ k (N - i) Ψ p
    calc ‖p‖ ^ k * ((N.choose i : ℝ) * ‖iteratedFDeriv ℝ i g p‖ * ‖iteratedFDeriv ℝ (N - i) (⇑Ψ) p‖)
        ≤ ‖p‖ ^ k * ((N.choose i : ℝ) * (ε * SchwartzMap.seminorm ℂ 0 i F1) * ‖iteratedFDeriv ℝ (N - i) (⇑Ψ) p‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hbd.2 i hi0) (Nat.cast_nonneg _)) (norm_nonneg _)) (pow_nonneg (norm_nonneg p) k)
      _ = ε * ((N.choose i : ℝ) * (SchwartzMap.seminorm ℂ 0 i F1 * (‖p‖ ^ k * ‖iteratedFDeriv ℝ (N - i) (⇑Ψ) p‖))) := by ring
      _ ≤ ε * ((N.choose i : ℝ) * (SchwartzMap.seminorm ℂ 0 i F1 * SchwartzMap.seminorm ℂ k (N - i) Ψ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hΨ_le (apply_nonneg _ _)) (Nat.cast_nonneg _)) hε.le

/-- **Schwartz-Space Convergence of Fourier Mollifier Multiplier:**
as `ε → 0⁺`, `smulLeftCLM (ℱ (B ε)) Ψ → Ψ` in `SchwartzConfig n`. -/
theorem tendsto_fourier_gevreyBump_smul (n : ℕ) (Ψ : SchwartzConfig n) :
    Tendsto (fun ε : { t : ℝ // 0 < t } =>
      SchwartzMap.smulLeftCLM ℂ
        (nPointMinkFourierPosCLE n (prodSchwartz fun _ : Fin n => gevreyBump4D ε.1 ε.2)) Ψ)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 Ψ) := by
  let F1 : SchwartzConfig n := nPointMinkFourierPosCLE n (prodSchwartz fun _ : Fin n => gevreyBump4D 1 zero_lt_one)
  have hF1_0 : F1 0 = 1 := nPointMinkFourierPosCLE_gevreyBump_zero n
  rw [(schwartz_withSeminorms ℂ (Fin n → Momentum) ℂ).tendsto_nhds _ _]
  intro ⟨k, N⟩ r hr
  let C_bnd : ℝ := ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
    (if i = 0 then SchwartzMap.seminorm ℂ 0 1 F1 * SchwartzMap.seminorm ℂ (k + 1) N Ψ
     else SchwartzMap.seminorm ℂ 0 i F1 * SchwartzMap.seminorm ℂ k (N - i) Ψ)
  have hC_nn : 0 ≤ C_bnd := Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (by
    split_ifs <;> exact mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
  let δ₀ : ℝ := min 1 (r / (C_bnd + 1))
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (div_pos hr (by linarith))
  have hmem : Set.Ioo (0 : ℝ) δ₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ₀_pos
  refine Filter.mem_of_superset (preimage_mem_comap hmem) fun ⟨ε, hε⟩ hε_mem => ?_
  have hε1 : ε ≤ 1 := hε_mem.2.le.trans (min_le_left _ _)
  have hεr : ε < r / (C_bnd + 1) := lt_of_lt_of_le hε_mem.2 (min_le_right _ _)
  have hle := seminorm_scale_sub_one_mul_le F1 Ψ hF1_0 hε hε1 k N
    (SchwartzMap.smulLeftCLM ℂ (nPointMinkFourierPosCLE n (prodSchwartz fun _ : Fin n => gevreyBump4D ε hε)) Ψ - Ψ)
    fun q => by
      simp only [sub_apply, SchwartzMap.smulLeftCLM_apply_apply
        (nPointMinkFourierPosCLE n _).hasTemperateGrowth, smul_eq_mul, F1,
        nPointMinkFourierPosCLE_gevreyBump_scale n hε q]; ring
  calc SchwartzMap.seminorm ℂ k N _ ≤ ε * C_bnd := hle
    _ < (r / (C_bnd + 1)) * (C_bnd + 1) := by nlinarith
    _ = r := div_mul_cancel₀ r (by linarith)

/-- **Exact Gevrey-Mollified Schwinger Integral Formula:**
for any continuous linear extension `Wext` of `E.S (m + 1)` to `SchwartzConfig (m + 1)`,
`G : SchwartzConfig m` with `∀ j, δ ≤ ξ j 0`, and `0 < ε ≤ min 1 (δ / 4)`,
the Fourier-mollified evaluation equals
`∫ ξ, G ξ * regTube4D E m ε hε (fun j => ((ξ j 0 - ε : ℝ) : ℂ)) (fun j a => ξ j a.succ)`. -/
theorem schwinger_regConv_eq_integral (E : OS1975SchwingerSystem4D) {m : ℕ}
    (Wext : SchwartzConfig (m + 1) →L[ℂ] ℂ)
    (hWext : ∀ Φ : S0Config (m + 1), Wext Φ.1 = E.S (m + 1) Φ)
    (G : SchwartzConfig m) {δ : ℝ} (_hδ : 0 < δ)
    (hsupp : ∀ ξ, G ξ ≠ 0 → ∀ j : Fin m, δ ≤ ξ j 0)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hεδ : ε ≤ δ / 4) :
    Wext ((nPointMinkFourierPosCLE (m + 1)).symm
      (SchwartzMap.smulLeftCLM ℂ
        (nPointMinkFourierPosCLE (m + 1) (prodSchwartz fun _ : Fin (m + 1) => gevreyBump4D ε hε))
        (nPointMinkFourierPosCLE (m + 1) (diffLift m unitGauss4D G)))) =
      ∫ ξ : Fin m → Momentum, G ξ *
        regTube4D E m ε hε (fun j => ((ξ j 0 - ε : ℝ) : ℂ)) (fun j a => ξ j a.succ) := by
  let B : SchwartzConfig (m + 1) := prodSchwartz fun _ : Fin (m + 1) => gevreyBump4D ε hε
  let A₀ : SchwartzConfig (m + 1) := nPointMinkFourierPosCLE (m + 1) B
  let T_hat : SchwartzConfig (m + 1) →L[ℂ] ℂ :=
    Wext.comp (nPointMinkFourierPosCLE (m + 1)).symm.toContinuousLinearMap
  have hcomm : SchwartzMap.smulLeftCLM ℂ A₀ (nPointMinkFourierPosCLE (m + 1) (diffLift m unitGauss4D G)) =
      SchwartzMap.smulLeftCLM ℂ (nPointMinkFourierPosCLE (m + 1) (diffLift m unitGauss4D G)) A₀ := by
    ext p
    rw [SchwartzMap.smulLeftCLM_apply_apply A₀.hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply (nPointMinkFourierPosCLE (m + 1) (diffLift m unitGauss4D G)).hasTemperateGrowth,
      smul_eq_mul, smul_eq_mul, mul_comm]
  change T_hat _ = _
  rw [hcomm, ← integral_schwartz_mul_apply_modulateSchwartz T_hat A₀ (diffLift m unitGauss4D G)]
  have hmp := (measurePreserving_diffCoordEquiv m).symm (diffCoordEquiv m).toHomeomorph.toMeasurableEquiv
  rw [← hmp.integral_comp']
  have hint_uξ : Integrable (fun q : Momentum × (Fin m → Momentum) =>
      diffLift m unitGauss4D G ((diffCoordEquiv m).symm q) *
        T_hat (modulateSchwartz A₀ ((diffCoordEquiv m).symm q))) (volume.prod volume) := by
    change Integrable ((fun a => diffLift m unitGauss4D G a * T_hat (modulateSchwartz A₀ a)) ∘ (diffCoordEquiv m).symm) _
    refine (hmp.integrable_comp_emb (diffCoordEquiv m).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr ?_
    obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ (Fin (m + 1) → Momentum) ℂ)
      ((normSeminorm ℂ ℂ).comp T_hat.toLinearMap) (continuous_norm.comp T_hat.continuous)
    choose Bkn hBkn_nn hBkn using fun kn : ℕ × ℕ => seminorm_modulateSchwartz_le A₀ kn.1 kn.2
    let N_max : ℕ := s.sup Prod.snd
    let M : ℝ := (C : ℝ) * ∑ kn ∈ s, Bkn kn
    have hM_nn : 0 ≤ M := mul_nonneg C.coe_nonneg (Finset.sum_nonneg fun kn _ => hBkn_nn kn)
    have hT_bd (a : Fin (m + 1) → Momentum) : ‖T_hat (modulateSchwartz A₀ a)‖ ≤ M * (1 + ‖a‖) ^ N_max := by
      have h1 : ‖T_hat (modulateSchwartz A₀ a)‖ ≤
          (C : ℝ) * (s.sup (schwartzSeminormFamily ℂ (Fin (m + 1) → Momentum) ℂ)) (modulateSchwartz A₀ a) :=
        hC (modulateSchwartz A₀ a)
      have hsup (s' : Finset (ℕ × ℕ)) : (s'.sup (schwartzSeminormFamily ℂ (Fin (m + 1) → Momentum) ℂ)) (modulateSchwartz A₀ a) ≤
          ∑ kn ∈ s', SchwartzMap.seminorm ℂ kn.1 kn.2 (modulateSchwartz A₀ a) := by
        induction s' using Finset.induction_on with
        | empty => simp
        | @insert x t hx ih =>
          rw [Finset.sup_insert, Seminorm.sup_apply, Finset.sum_insert hx]
          exact sup_le (le_add_of_le_of_nonneg le_rfl (Finset.sum_nonneg fun _ _ => apply_nonneg _ _))
            (le_add_of_nonneg_of_le (apply_nonneg _ _) ih)
      refine h1.trans ((mul_le_mul_of_nonneg_left (hsup s) C.coe_nonneg).trans ?_)
      have hsum : ∑ kn ∈ s, SchwartzMap.seminorm ℂ kn.1 kn.2 (modulateSchwartz A₀ a) ≤
          ∑ kn ∈ s, Bkn kn * (1 + ‖a‖) ^ N_max := Finset.sum_le_sum fun kn hkn =>
        (hBkn kn a).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by linarith [norm_nonneg a]) (Finset.le_sup (f := Prod.snd) hkn)) (hBkn_nn kn))
      rw [← Finset.sum_mul] at hsum
      exact (mul_le_mul_of_nonneg_left hsum C.coe_nonneg).trans_eq (by dsimp only [M]; ring)
    have hdom : Integrable (fun a : Fin (m + 1) → Momentum =>
        (M * (2 : ℝ) ^ N_max) * (‖diffLift m unitGauss4D G a‖ + ‖a‖ ^ N_max * ‖diffLift m unitGauss4D G a‖)) volume :=
      ((schwartz_config_integrable (diffLift m unitGauss4D G)).norm.add
        (schwartz_config_integrable_pow_mul (diffLift m unitGauss4D G) N_max)).const_mul (M * (2 : ℝ) ^ N_max)
    refine hdom.mono' ((diffLift m unitGauss4D G).continuous.mul (continuous_apply_modulateSchwartz T_hat A₀)).aestronglyMeasurable
      (ae_of_all _ fun a => ?_)
    rw [norm_mul]
    have hpow : (1 + ‖a‖) ^ N_max ≤ (2 : ℝ) ^ N_max * (1 + ‖a‖ ^ N_max) := by
      have h1 : 1 + ‖a‖ ≤ 2 * max 1 ‖a‖ := by linarith [le_max_left 1 ‖a‖, le_max_right 1 ‖a‖]
      have h2 : (max 1 ‖a‖) ^ N_max ≤ 1 + ‖a‖ ^ N_max := by
        rcases le_total 1 ‖a‖ with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg a) N_max]
      calc (1 + ‖a‖) ^ N_max ≤ (2 * max 1 ‖a‖) ^ N_max := pow_le_pow_left₀ (by positivity) h1 _
        _ = (2 : ℝ) ^ N_max * (max 1 ‖a‖) ^ N_max := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    calc ‖diffLift m unitGauss4D G a‖ * ‖T_hat (modulateSchwartz A₀ a)‖
        ≤ ‖diffLift m unitGauss4D G a‖ * (M * (1 + ‖a‖) ^ N_max) :=
          mul_le_mul_of_nonneg_left (hT_bd a) (norm_nonneg _)
      _ ≤ ‖diffLift m unitGauss4D G a‖ * (M * ((2 : ℝ) ^ N_max * (1 + ‖a‖ ^ N_max))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hM_nn) (norm_nonneg _)
      _ = _ := by ring
  change (∫ q : Momentum × (Fin m → Momentum),
      diffLift m unitGauss4D G ((diffCoordEquiv m).symm q) *
        T_hat (modulateSchwartz A₀ ((diffCoordEquiv m).symm q)) ∂(volume.prod volume)) = _
  rw [MeasureTheory.integral_prod_symm _ hint_uξ]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only
  have hdiff_symm (u : Momentum) (ξ : Fin m → Momentum) :
      diffLift m unitGauss4D G ((diffCoordEquiv m).symm (u, ξ)) = unitGauss4D u * G ξ := by
    rw [diffLift_apply]
    have heq := (diffCoordEquiv m).apply_symm_apply (u, ξ)
    have h1 : ((diffCoordEquiv m).symm (u, ξ)) 0 = u := congrArg Prod.fst heq
    have h2 : (fun j : Fin m => (diffCoordEquiv m).symm (u, ξ) j.succ - (diffCoordEquiv m).symm (u, ξ) j.castSucc) = ξ :=
      congrArg Prod.snd heq
    rw [h1, h2]
  by_cases hG0 : G ξ = 0
  · simp_rw [hdiff_symm, hG0, mul_zero, zero_mul, integral_zero]
  · have hτ_pos : ∀ j : Fin m, 0 < ξ j 0 - ε := fun j => by linarith [hsupp ξ hG0 j, hεδ]
    have heq_u (u : Momentum) :
        T_hat (modulateSchwartz A₀ ((diffCoordEquiv m).symm (u, ξ))) =
          regTube4D E m ε hε (fun j => ((ξ j 0 - ε : ℝ) : ℂ)) (fun j a => ξ j a.succ) := by
      dsimp only [T_hat, A₀]
      rw [← nPointMinkFourierPosCLE_compSubConst _ B, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
        regTube4D_ofReal_eq_schwinger E m hε hε1 (fun j => ξ j 0 - ε) hτ_pos (fun j a => ξ j a.succ)]
      have htrans : SchwartzMap.compSubConstCLM ℂ ((diffCoordEquiv m).symm (u, ξ)) B =
          transConfigSchwartz (m + 1) u
            (prodSchwartz (shiftedGevreyBumps4D ε hε m (fun j => ξ j 0 - ε) (fun j a => ξ j a.succ))) := by
        ext x; rw [transConfigSchwartz_apply]
        change (∏ k : Fin (m + 1), gevreyBump4D ε hε ((x - (diffCoordEquiv m).symm (u, ξ)) k)) =
          ∏ k : Fin (m + 1), shiftedGevreyBumps4D ε hε m (fun j => ξ j 0 - ε) (fun j a => ξ j a.succ) k (x k - u)
        simp only [shiftedGevreyBumps4D, euclidTransTestFn_apply]
        refine Finset.prod_congr rfl fun k _ => ?_
        congr 1; ext μ
        have hsymm : (diffCoordEquiv m).symm (u, ξ) k = u + ∑ j : Fin m, if j.1 < k.1 then ξ j else 0 := rfl
        have hsum_eps : (k.1 : ℝ) * ε + ∑ j : Fin m, (if j.1 < k.1 then ξ j 0 - ε else 0) =
            ∑ j : Fin m, if j.1 < k.1 then ξ j 0 else 0 := by
          have hsp : ∀ j : Fin m, (if j.1 < k.1 then ξ j 0 - ε else 0) =
              (if j.1 < k.1 then ξ j 0 else 0) - (if j.1 < k.1 then ε else 0) := fun j => by split_ifs <;> ring
          have hcard : (∑ j : Fin m, if j.1 < k.1 then ε else 0) = (k.1 : ℝ) * ε := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            congr 1; exact_mod_cast (by
              have hbij : (Finset.univ.filter fun j : Fin m => j.1 < k.1).card = (Finset.range k.1).card :=
                Finset.card_bij (fun j _ => j.1) (fun j hj => by simp at hj ⊢; exact hj)
                  (fun _ _ _ _ h => Fin.ext h) (fun i hi => ⟨⟨i, by have := Finset.mem_range.mp hi; omega⟩,
                    by simp [Finset.mem_range.mp hi], rfl⟩)
              simpa using hbij)
          simp_rw [hsp, Finset.sum_sub_distrib, hcard]; ring
        change x k μ - (diffCoordEquiv m).symm (u, ξ) k μ = _
        rw [hsymm]; simp only [Pi.add_apply, Finset.sum_apply]
        have hsp_a (a : Fin 3) : (∑ j : Fin m, (if j.1 < k.1 then (fun b : Fin 3 => ξ j b.succ) else 0) a) =
            ∑ j : Fin m, (if j.1 < k.1 then ξ j else 0) a.succ :=
          Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl
        have h0_eq : (∑ j : Fin m, (if j.1 < k.1 then ξ j else 0) 0) =
            ∑ j : Fin m, if j.1 < k.1 then ξ j 0 else 0 :=
          Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl
        fin_cases μ
        · simp [euclidTimeVec, euclidSpaceVec, hsum_eps, h0_eq]; ring
        · have h1 := hsp_a 0; simp [euclidTimeVec, euclidSpaceVec, Finset.sum_apply, h1]; ring
        · have h2 := hsp_a 1; simp [euclidTimeVec, euclidSpaceVec, Finset.sum_apply, h2]; ring
        · have h3 := hsp_a 2; simp [euclidTimeVec, euclidSpaceVec, Finset.sum_apply, h3]; ring
      have hmem_s0 := shiftedGevreyBumps4D_mem_zeroAtCoincidences hε hτ_pos (fun j a => ξ j a.succ)
      rw [htrans]
      change Wext (transS0Config (m + 1) u ⟨_, hmem_s0⟩).1 = _
      rw [hWext, E.trans_inv]
    simp_rw [hdiff_symm, heq_u, mul_assoc]
    rw [integral_mul_const, integral_unitGauss4D, one_mul]

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
