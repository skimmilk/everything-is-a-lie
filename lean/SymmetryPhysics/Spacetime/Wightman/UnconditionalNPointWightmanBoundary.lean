/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.UnconditionalNPointWightmanRiemann
import SymmetryPhysics.Spacetime.Wightman.WightmanNPointDistributionalCPT

/-!
# Distributional Boundary Value and Modulated Gaussian Probe Recovery

Proves the distributional boundary-value theorem and forward-tube Gaussian-probe recovery for
arbitrary tempered distributions `T : SchwartzConfig m →L[ℂ] ℂ` with forward-cone Fourier
support (`HasForwardConeFourierSupport m T`), without any positive-measure spectral-density
hypothesis:

1. **Exact Schwartz–Laplace Pairing (`temperedLaplace_schwartz_pairing`):**
   For any `η ∈ (V₊)^m`, `ε > 0`, and `φ ∈ SchwartzConfig m`,
   `∫ x, φ x * temperedLaplace m T (ofRealConfig x + (ε * I) • ofRealConfig η) = T_hat (φ̂ * laplaceSchwartz (i ε η))`.
2. **Distributional Boundary Value (`tendsto_temperedLaplace_schwartz`):**
   As `ε → 0⁺`, `∫ x, φ x * temperedLaplace m T (ofRealConfig x + (ε * I) • ofRealConfig η) → T φ`
   for every `η ∈ (V₊)^m` and every `φ ∈ SchwartzConfig m`.
3. **Modulated Gaussian Probe Recovery (`tendsto_temperedDist_gaussProbe`):**
   For every `z ∈ ForwardTube m`,
   `T (prodSchwartz fun k => gaussProbe1 ε (z k)) → temperedLaplace m T z` as `ε → 0⁺`.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix ENNReal Classical

noncomputable section

/-! ### Section 1: Exact Schwartz–Laplace Pairing and Distributional Boundary Value -/

private lemma imag_ray_mem_forwardTube {m : ℕ} {η : Fin m → Momentum}
    (hη : ∀ k, η k ∈ Spacetime.WightmanTube.ForwardCone) {ε : ℝ} (hε : 0 < ε) :
    ((ε : ℂ) * I) • ofRealConfig η ∈ Spacetime.WightmanTube.ForwardTube m := by
  have h := ofReal_add_imag_mem_forwardTube (0 : Fin m → Momentum) hη hε
  have h0 : ofRealConfig (0 : Fin m → Momentum) = 0 := by ext k μ; simp [ofRealConfig, ofRealVec]
  simpa [h0] using h

/-- Exact pairing identity between `temperedLaplace m T (x + i ε η)` and any Schwartz test
function `φ : SchwartzConfig m`. -/
theorem temperedLaplace_schwartz_pairing {m : ℕ} (T : SchwartzConfig m →L[ℂ] ℂ)
    {η : Fin m → Momentum} (hη : ∀ k, η k ∈ Spacetime.WightmanTube.ForwardCone)
    {ε : ℝ} (hε : 0 < ε) (φ : SchwartzConfig m) :
    (∫ x : Fin m → Momentum,
        φ x * temperedLaplace m T (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig η)) =
      T ((nPointMinkFourierPosCLE m).symm
        (SchwartzMap.smulLeftCLM ℂ (nPointMinkFourierPosCLE m φ)
          (laplaceSchwartz m (((ε : ℂ) * I) • ofRealConfig η) (imag_ray_mem_forwardTube hη hε)))) := by
  let T_hat : SchwartzConfig m →L[ℂ] ℂ := T.comp (nPointMinkFourierPosCLE m).symm.toContinuousLinearMap
  let A : SchwartzConfig m := laplaceSchwartz m (((ε : ℂ) * I) • ofRealConfig η) (imag_ray_mem_forwardTube hη hε)
  have hmod (x : Fin m → Momentum) :
      temperedLaplace m T (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig η) =
        T_hat (modulateSchwartz A x) := by
    have hz := ofReal_add_imag_mem_forwardTube x hη hε
    rw [temperedLaplace, dif_pos hz]
    change T_hat (laplaceSchwartz m _ hz) = T_hat (modulateSchwartz A x)
    congr 1; ext p
    rw [laplaceSchwartz_apply, modulateSchwartz_apply, laplaceSchwartz_apply,
      phaseCLM_add, Complex.exp_add]; ring
  simp_rw [hmod]
  exact integral_schwartz_mul_apply_modulateSchwartz T_hat A φ

/-- **Exact Schwartz Distributional Boundary Value Theorem:** For any tempered distribution
`T : SchwartzConfig m →L[ℂ] ℂ` with forward-cone Fourier support, any open forward-cone direction
`η ∈ (V₊)^m`, and any Schwartz test function `φ : SchwartzConfig m`,
`∫ x, φ x * temperedLaplace m T (ofRealConfig x + (ε * I) • ofRealConfig η) → T φ` as `ε → 0⁺`. -/
theorem tendsto_temperedLaplace_schwartz {m : ℕ} {T : SchwartzConfig m →L[ℂ] ℂ}
    (hsupp : HasForwardConeFourierSupport m T)
    {η : Fin m → Momentum} (hη : ∀ k, η k ∈ Spacetime.WightmanTube.ForwardCone)
    (φ : SchwartzConfig m) :
    Tendsto (fun ε : ℝ =>
      ∫ x : Fin m → Momentum,
        φ x * temperedLaplace m T (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig η))
      (𝓝[>] 0) (𝓝 (T φ)) := by
  let T_hat : SchwartzConfig m →L[ℂ] ℂ := T.comp (nPointMinkFourierPosCLE m).symm.toContinuousLinearMap
  obtain ⟨s, C_T, -, hT_bd⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ (Fin m → Momentum) ℂ)
    ((normSeminorm ℂ ℂ).comp T_hat.toLinearMap) (continuous_norm.comp T_hat.continuous)
  have hT_sum (ψ : SchwartzConfig m) : ‖T_hat ψ‖ ≤ (C_T : ℝ) * ∑ kn ∈ s, SchwartzMap.seminorm ℂ kn.1 kn.2 ψ := by
    refine (hT_bd ψ).trans (mul_le_mul_of_nonneg_left ?_ C_T.coe_nonneg)
    clear hT_bd; induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sup_insert, Finset.sum_insert ha, Seminorm.sup_apply]
      exact max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => apply_nonneg _ _))
        (ih.trans (le_add_of_nonneg_left (apply_nonneg _ _)))
  -- Base Schwartz function `ψ₀ := coneCutoff m * φ̂`, which satisfies `T_hat ψ₀ = T φ`.
  let ψ₀ : SchwartzConfig m := SchwartzMap.smulLeftCLM ℂ (coneCutoff m) (nPointMinkFourierPosCLE m φ)
  have hT_ψ₀ : T_hat ψ₀ = T φ := by
    change T ((nPointMinkFourierPosCLE m).symm (SchwartzMap.smulLeftCLM ℂ (coneCutoff m) (nPointMinkFourierPosCLE m φ))) = T φ
    unfold coneCutoff
    rw [temperedDist_fourier_eq_cutoff hsupp zero_lt_one (nPointMinkFourierPosCLE m φ)]
    simp
  let L_η : (Fin m → Momentum) →L[ℝ] ℂ := phaseCLM (I • ofRealConfig η)
  let R_η : ℝ := 3 * ∑ k : Fin m, η k 0
  have hR_η_nn : 0 ≤ R_η := mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => (hη k).1.le)
  have hL_η_re : ∀ p ∈ tsupport (coneCutoff m), (L_η p).re ≤ R_η := by
    have hclosed : IsClosed { q : Fin m → Momentum | (L_η q).re ≤ R_η } :=
      isClosed_le (Complex.continuous_re.comp L_η.continuous) continuous_const
    refine closure_minimal (fun p hp => ?_) hclosed
    have hall : ∀ k : Fin m, coneCutoff1 1 (p k) ≠ 0 := fun k hk => hp (by
      unfold coneCutoff coneCutoffScale
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hk, Complex.ofReal_zero]))
    have hre_eq : (L_η p).re = -∑ k : Fin m, minkowskiBilin (p k) (η k) := by
      change (I * ∑ k : Fin m, minkowskiBilinC (ofRealVec (p k)) (I • ofRealVec (η k))).re = _
      rw [Finset.mul_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [minkowskiBilinC, minkowskiBilin, minkDot, ofRealVec]
    change (L_η p).re ≤ R_η
    rw [hre_eq, neg_le]
    have hsum : ∑ k : Fin m, (-3 * η k 0) ≤ ∑ k : Fin m, minkowskiBilin (p k) (η k) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hshift := add_shift_mem_closedForwardCone_of_coneCutoff1_ne_zero zero_lt_one (hall k)
      have hpos := (minkowski_im_pos_of_forwardCone_closedForwardCone hshift (hη k)).2
      have hnn : 0 ≤ minkowskiBilin (p k + ![3 * 1, 0, 0, 0]) (η k) :=
        le_trans (mul_nonneg (minkowski_im_pos_of_forwardCone_closedForwardCone hshift (hη k)).1.le (norm_nonneg _)) hpos
      have hexp : minkowskiBilin (p k + ![3 * 1, 0, 0, 0]) (η k) = minkowskiBilin (p k) (η k) + 3 * η k 0 := by
        simp [minkowskiBilin, minkDot]; ring
      linarith
    have hneg : ∑ k : Fin m, (-3 * η k 0) = -R_η := by
      dsimp only [R_η]; rw [← Finset.mul_sum]; ring
    linarith
  have hsem_diff (K N : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ 1 →
      SchwartzMap.seminorm ℂ K N
        (SchwartzMap.smulLeftCLM ℂ (nPointMinkFourierPosCLE m φ)
            (laplaceSchwartz m (((ε : ℂ) * I) • ofRealConfig η) (imag_ray_mem_forwardTube hη hε)) - ψ₀) ≤ B * ε := by
    let M : ℝ := ‖L_η‖ + 1
    refine ⟨∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
        (M ^ (N - i) * SchwartzMap.seminorm ℂ (K + 1) i ψ₀ +
          ((N - i : ℕ) : ℝ) * M ^ (N - i - 1) * SchwartzMap.seminorm ℂ K i ψ₀) *
        Real.exp R_η * ‖L_η‖,
      Finset.sum_nonneg fun _ _ => by positivity, fun {ε} hε hε1 => ?_⟩
    refine SchwartzMap.seminorm_le_bound ℂ K N _ (by positivity) fun p => ?_
    have hdiff_fn : (⇑(SchwartzMap.smulLeftCLM ℂ (nPointMinkFourierPosCLE m φ)
          (laplaceSchwartz m (((ε : ℂ) * I) • ofRealConfig η) (imag_ray_mem_forwardTube hη hε)) - ψ₀) :
        (Fin m → Momentum) → ℂ) =
        fun q => ψ₀ q * (Complex.exp ((ε • L_η) q) - 1) := by
      funext q
      change (SchwartzMap.smulLeftCLM ℂ (nPointMinkFourierPosCLE m φ)
          (laplaceSchwartz m (((ε : ℂ) * I) • ofRealConfig η) (imag_ray_mem_forwardTube hη hε))) q - ψ₀ q = _
      rw [SchwartzMap.smulLeftCLM_apply_apply (nPointMinkFourierPosCLE m φ).hasTemperateGrowth, smul_eq_mul,
        laplaceSchwartz_apply]
      have hψ₀q : ψ₀ q = coneCutoff m q * (nPointMinkFourierPosCLE m φ) q := by
        dsimp only [ψ₀]
        rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coneCutoff m), smul_eq_mul]
      have hph : phaseCLM (((ε : ℂ) * I) • ofRealConfig η) q = (ε • L_η) q := by
        rw [mul_smul, phaseCLM_smul_left]; simp [L_η, Complex.real_smul]
      rw [hψ₀q, hph]; ring
    by_cases hsupp_p : p ∈ tsupport (coneCutoff m)
    · rw [hdiff_fn]
      have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (ψ₀.smooth ⊤)
        ((contDiff_cexp_real.comp (ε • L_η).contDiff).sub (contDiff_const (c := (1 : ℂ)))) p (n := N)
        (WithTop.coe_le_coe.mpr le_top)
      refine (mul_le_mul_of_nonneg_left hleib (pow_nonneg (norm_nonneg p) K)).trans ?_
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ => ?_
      have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (((1 - t : ℝ) : ℂ) * (0 : (Fin m → Momentum) →L[ℝ] ℂ) p + (t : ℂ) * (ε • L_η) p).re ≤ R_η := by
        intro t ht
        have hre1 : (((1 - t : ℝ) : ℂ) * (0 : (Fin m → Momentum) →L[ℝ] ℂ) p + (t : ℂ) * (ε • L_η) p).re =
            (t * ε) * (L_η p).re := by
          simp [Complex.mul_re, Complex.real_smul]; ring
        rw [hre1]
        have hte_nn : 0 ≤ t * ε := mul_nonneg ht.1 hε.le
        have hte_le1 : t * ε ≤ 1 := by nlinarith [ht.1, ht.2, hε.le, hε1]
        have hp_re := hL_η_re p hsupp_p
        nlinarith [hR_η_nn]
      have hsub_bd := norm_iteratedFDeriv_cexp_sub_le (N - i) (L₁ := ε • L_η) (L₂ := 0) (p := p) (R := R_η) hseg
      simp only [_root_.zero_apply, Complex.exp_zero, sub_zero, norm_zero, max_eq_left (norm_nonneg _)] at hsub_bd
      have hLε_norm : ‖ε • L_η‖ = ε * ‖L_η‖ := by rw [norm_smul, Real.norm_of_nonneg hε.le]
      have hLε_le_M : ‖ε • L_η‖ ≤ M := by rw [hLε_norm]; dsimp only [M]; nlinarith [norm_nonneg L_η]
      have hsub_bd2 : ‖iteratedFDeriv ℝ (N - i) (fun q => Complex.exp ((ε • L_η) q) - 1) p‖ ≤
          (M ^ (N - i) * ‖p‖ + ((N - i : ℕ) : ℝ) * M ^ (N - i - 1)) * Real.exp R_η * ‖L_η‖ * ε := by
        refine hsub_bd.trans ?_
        rw [hLε_norm]
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hLε_le_M (N - i)
        have h2 := pow_le_pow_left₀ (norm_nonneg _) hLε_le_M (N - i - 1)
        have hsum_le : ‖ε • L_η‖ ^ (N - i) * ‖p‖ + ((N - i : ℕ) : ℝ) * ‖ε • L_η‖ ^ (N - i - 1) ≤
            M ^ (N - i) * ‖p‖ + ((N - i : ℕ) : ℝ) * M ^ (N - i - 1) :=
          add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg p)) (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
        rw [hLε_norm] at hsum_le
        calc _ ≤ (M ^ (N - i) * ‖p‖ + ((N - i : ℕ) : ℝ) * M ^ (N - i - 1)) * Real.exp R_η * (ε * ‖L_η‖) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le) (by positivity)
          _ = _ := by ring
      calc ‖p‖ ^ K * ((N.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ₀ p‖ *
            ‖iteratedFDeriv ℝ (N - i) (fun q => Complex.exp ((ε • L_η) q) - 1) p‖)
          ≤ ‖p‖ ^ K * ((N.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ₀ p‖ *
            ((M ^ (N - i) * ‖p‖ + ((N - i : ℕ) : ℝ) * M ^ (N - i - 1)) * Real.exp R_η * ‖L_η‖ * ε)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub_bd2 (by positivity)) (pow_nonneg (norm_nonneg p) K)
        _ = (N.choose i : ℝ) * (M ^ (N - i) * (‖p‖ ^ (K + 1) * ‖iteratedFDeriv ℝ i ψ₀ p‖) +
              ((N - i : ℕ) : ℝ) * M ^ (N - i - 1) * (‖p‖ ^ K * ‖iteratedFDeriv ℝ i ψ₀ p‖)) *
              Real.exp R_η * ‖L_η‖ * ε := by rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (add_le_add
                (mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ (K + 1) i ψ₀ p) (by positivity))
                (mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ K i ψ₀ p) (by positivity)))
                (Nat.cast_nonneg _)) (Real.exp_pos _).le) (norm_nonneg _)) hε.le
    · have hopen : IsOpen (tsupport (coneCutoff m))ᶜ := isClosed_closure.isOpen_compl
      have hev : (⇑(SchwartzMap.smulLeftCLM ℂ (nPointMinkFourierPosCLE m φ)
          (laplaceSchwartz m (((ε : ℂ) * I) • ofRealConfig η) (imag_ray_mem_forwardTube hη hε)) - ψ₀) :
          (Fin m → Momentum) → ℂ) =ᶠ[𝓝 p] (fun _ => (0 : ℂ)) :=
        Filter.eventually_of_mem (hopen.mem_nhds hsupp_p) fun q hq => by
          have h0 : coneCutoff m q = 0 := by by_contra hne; exact hq (subset_closure hne)
          have hψ0 : ψ₀ q = 0 := by
            dsimp only [ψ₀]
            rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coneCutoff m), smul_eq_mul, h0, zero_mul]
          change (⇑(SchwartzMap.smulLeftCLM ℂ (nPointMinkFourierPosCLE m φ)
            (laplaceSchwartz m (((ε : ℂ) * I) • ofRealConfig η) (imag_ray_mem_forwardTube hη hε)) - ψ₀)) q = 0
          rw [hdiff_fn]; dsimp only; rw [hψ0, zero_mul]
      rw [(hev.iteratedFDeriv ℝ N).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
      exact mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) hε.le
  choose B hB_nn hB using hsem_diff
  let B_tot : ℝ := (C_T : ℝ) * ∑ kn ∈ s, B kn.1 kn.2
  have hB_tot_nn : 0 ≤ B_tot := mul_nonneg C_T.coe_nonneg (Finset.sum_nonneg fun kn _ => hB_nn kn.1 kn.2)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  refine ⟨min 1 (δ / (B_tot + 1)), lt_min zero_lt_one (by positivity), fun ε hε_pos hε_lt => ?_⟩
  rw [Set.mem_Ioi] at hε_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε_lt
  have hε1 : ε ≤ 1 := (hε_lt.trans_le (min_le_left _ _)).le
  have hεδ : ε < δ / (B_tot + 1) := hε_lt.trans_le (min_le_right _ _)
  rw [dist_eq_norm, temperedLaplace_schwartz_pairing T hη hε_pos φ, ← hT_ψ₀]
  change ‖T_hat _ - T_hat ψ₀‖ < δ
  rw [← map_sub]
  have hbd := (hT_sum _).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun kn _ => hB kn.1 kn.2 hε_pos hε1) C_T.coe_nonneg)
  rw [← Finset.sum_mul, ← mul_assoc] at hbd
  have hlt := (lt_div_iff₀ (by positivity : 0 < B_tot + 1)).mp hεδ
  calc ‖T_hat _‖ ≤ B_tot * ε := hbd
    _ < δ := by nlinarith [hε_pos.le]

/-! ### Section 2: Modulated Gaussian Probe Forward-Tube Recovery -/

/-- **Modulated Gaussian Probe Forward-Tube Recovery:** For any tempered distribution
`T : SchwartzConfig m →L[ℂ] ℂ` with forward-cone Fourier support and any `z ∈ ForwardTube m`,
evaluating `T` on the modulated Gaussian probe `prodSchwartz fun k => gaussProbe1 ε (z k)`
converges to `temperedLaplace m T z` as `ε → 0⁺`. -/
theorem tendsto_temperedDist_gaussProbe {m : ℕ} {T : SchwartzConfig m →L[ℂ] ℂ}
    (hsupp : HasForwardConeFourierSupport m T)
    {z : Fin m → (Fin 4 → ℂ)} (hz : z ∈ Spacetime.WightmanTube.ForwardTube m) :
    Tendsto (fun ε : ℝ => T (prodSchwartz fun k => gaussProbe1 ε (z k)))
      (𝓝[>] 0) (𝓝 (temperedLaplace m T z)) := by
  let T_hat : SchwartzConfig m →L[ℂ] ℂ := T.comp (nPointMinkFourierPosCLE m).symm.toContinuousLinearMap
  obtain ⟨s, C_T, -, hT_bd⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ (Fin m → Momentum) ℂ)
    ((normSeminorm ℂ ℂ).comp T_hat.toLinearMap) (continuous_norm.comp T_hat.continuous)
  have hT_sum (ψ : SchwartzConfig m) : ‖T_hat ψ‖ ≤ (C_T : ℝ) * ∑ kn ∈ s, SchwartzMap.seminorm ℂ kn.1 kn.2 ψ := by
    refine (hT_bd ψ).trans (mul_le_mul_of_nonneg_left ?_ C_T.coe_nonneg)
    clear hT_bd; induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sup_insert, Finset.sum_insert ha, Seminorm.sup_apply]
      exact max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => apply_nonneg _ _))
        (ih.trans (le_add_of_nonneg_left (apply_nonneg _ _)))
  let G : SchwartzConfig m := prodSchwartz fun _ : Fin m => gaussChi0
  let L_z : SchwartzConfig m := laplaceSchwartz m z hz
  have hG_apply (r : ℝ) (p : Fin m → Momentum) :
      G (r • p) = ((Real.exp (-(r ^ 2 / 2) * ∑ k : Fin m, eucNormSq (p k)) : ℝ) : ℂ) := by
    change (∏ k : Fin m, gaussChi0 (r • p k)) = _
    have h1 (k : Fin m) : gaussChi0 (r • p k) = ((Real.exp (-(r ^ 2 / 2) * eucNormSq (p k)) : ℝ) : ℂ) := by
      simp only [gaussChi0_apply, eucNormSq, Pi.smul_apply, smul_eq_mul]; congr 2; ring
    simp_rw [h1, ← Complex.ofReal_prod, ← Real.exp_sum, Finset.mul_sum]
  have hprobe_eq {ε : ℝ} (hε : 0 < ε) :
      T (prodSchwartz fun k => gaussProbe1 ε (z k)) =
        T_hat (SchwartzMap.smulLeftCLM ℂ (coneCutoff m)
          (nPointMinkFourierPosCLE m (prodSchwartz fun k => gaussProbe1 ε (z k)))) := by
    change T (prodSchwartz fun k => gaussProbe1 ε (z k)) =
      T ((nPointMinkFourierPosCLE m).symm (SchwartzMap.smulLeftCLM ℂ (coneCutoff m)
        (nPointMinkFourierPosCLE m (prodSchwartz fun k => gaussProbe1 ε (z k)))))
    unfold coneCutoff
    rw [temperedDist_fourier_eq_cutoff hsupp zero_lt_one]; simp
  have hsem_diff (K N : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ 1 →
      SchwartzMap.seminorm ℂ K N
        (SchwartzMap.smulLeftCLM ℂ (coneCutoff m)
          (nPointMinkFourierPosCLE m (prodSchwartz fun k => gaussProbe1 ε (z k))) - L_z) ≤ B * Real.sqrt ε := by
    let M (j : ℕ) : ℝ := SchwartzMap.seminorm ℂ 0 j G + 2 * (m : ℝ)
    refine ⟨∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * M (N - i) *
        (SchwartzMap.seminorm ℂ K i L_z + SchwartzMap.seminorm ℂ (K + 2) i L_z),
      Finset.sum_nonneg fun _ _ => by positivity, fun {ε} hε hε1 => ?_⟩
    set r : ℝ := Real.sqrt ε
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hε
    have hr_le1 : r ≤ 1 := Real.sqrt_le_one.mpr hε1
    have hr2 : r ^ 2 = ε := Real.sq_sqrt hε.le
    let S_r : (Fin m → Momentum) →L[ℝ] (Fin m → Momentum) := r • ContinuousLinearMap.id ℝ _
    have hS_norm : ‖S_r‖ ≤ r := ContinuousLinearMap.opNorm_le_bound _ hr_pos.le fun q => by
      change ‖r • q‖ ≤ r * ‖q‖; rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
    have hdiff_fn : (⇑(SchwartzMap.smulLeftCLM ℂ (coneCutoff m)
          (nPointMinkFourierPosCLE m (prodSchwartz fun k => gaussProbe1 ε (z k))) - L_z) :
        (Fin m → Momentum) → ℂ) =
        fun q => L_z q * (G (S_r q) - 1) := by
      funext q
      change (SchwartzMap.smulLeftCLM ℂ (coneCutoff m)
          (nPointMinkFourierPosCLE m (prodSchwartz fun k => gaussProbe1 ε (z k)))) q - L_z q = _
      rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coneCutoff m), smul_eq_mul,
        nPointMinkFourierPosCLE_apply, nPointMinkFourierPos_prodSchwartz]
      simp_rw [minkFourierPos_gaussProbe1 hε]
      rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Real.exp_sum, ← Finset.mul_sum,
        ← Complex.exp_sum, ← Finset.mul_sum]
      change coneCutoff m q * (((Real.exp (-(ε / 2) * ∑ k : Fin m, eucNormSq (q k)) : ℝ) : ℂ) *
        Complex.exp (phaseCLM z q)) - coneCutoff m q * Complex.exp (phaseCLM z q) = _
      have hGq : G (S_r q) = ((Real.exp (-(ε / 2) * ∑ k : Fin m, eucNormSq (q k)) : ℝ) : ℂ) := by
        change G (r • q) = _; rw [hG_apply r q, hr2]
      rw [hGq]; dsimp only [L_z]; rw [laplaceSchwartz_apply]; ring
    refine SchwartzMap.seminorm_le_bound ℂ K N _ (by positivity) fun p => ?_
    rw [hdiff_fn]
    have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (L_z.smooth ⊤)
      (((G.smooth ⊤).comp S_r.contDiff).sub (contDiff_const (c := (1 : ℂ)))) p (n := N) (WithTop.coe_le_coe.mpr le_top)
    refine (mul_le_mul_of_nonneg_left hleib (pow_nonneg (norm_nonneg p) K)).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ => ?_
    have hder_G (j : ℕ) : ‖iteratedFDeriv ℝ j (fun q => G (S_r q) - 1) p‖ ≤ M j * (1 + ‖p‖ ^ 2) * r := by
      cases j with
      | zero =>
        rw [norm_iteratedFDeriv_zero]
        have hGp : G (S_r p) = ((Real.exp (-(ε / 2) * ∑ k : Fin m, eucNormSq (p k)) : ℝ) : ℂ) := by
          change G (r • p) = _; rw [hG_apply r p, hr2]
        rw [hGp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        set u : ℝ := (ε / 2) * ∑ k : Fin m, eucNormSq (p k)
        have hu_nn : 0 ≤ u := mul_nonneg (by positivity)
          (Finset.sum_nonneg fun k _ => by unfold eucNormSq; positivity)
        have habs : |Real.exp (-u) - 1| ≤ u := by
          have h1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have h2 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
          rw [abs_of_nonpos (by linarith)]; linarith
        have heuc : ∑ k : Fin m, eucNormSq (p k) ≤ 4 * (m : ℝ) * ‖p‖ ^ 2 := by
          calc ∑ k : Fin m, eucNormSq (p k)
              ≤ ∑ _k : Fin m, (4 * ‖p‖ ^ 2) := Finset.sum_le_sum fun k _ => by
                unfold eucNormSq
                have hc (μ : Fin 4) : p k μ ^ 2 ≤ ‖p‖ ^ 2 := by
                  have hle : |p k μ| ≤ ‖p‖ := (norm_le_pi_norm (p k) μ).trans (norm_le_pi_norm p k)
                  nlinarith [abs_nonneg (p k μ), sq_abs (p k μ)]
                linarith [hc 0, hc 1, hc 2, hc 3]
            _ = 4 * (m : ℝ) * ‖p‖ ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        have hε_le_r : ε ≤ r := by rw [← hr2, sq]; nlinarith
        have hu_le : u ≤ 2 * (m : ℝ) * ‖p‖ ^ 2 * r := by
          dsimp only [u]
          calc ε / 2 * ∑ k : Fin m, eucNormSq (p k)
              ≤ r / 2 * (4 * (m : ℝ) * ‖p‖ ^ 2) :=
                mul_le_mul (by linarith) heuc (Finset.sum_nonneg fun _ _ => by unfold eucNormSq; positivity) (by positivity)
            _ = 2 * (m : ℝ) * ‖p‖ ^ 2 * r := by ring
        rw [show -(ε / 2) * ∑ k : Fin m, eucNormSq (p k) = -u by dsimp only [u]; ring]
        refine habs.trans (hu_le.trans ?_)
        dsimp only [M]
        have hG0 : 0 ≤ SchwartzMap.seminorm ℂ 0 0 G := apply_nonneg _ _
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith [sq_nonneg ‖p‖, hr_pos.le, mul_nonneg hm_nn hr_pos.le, mul_nonneg hG0 hr_pos.le]
      | succ j' =>
        have hsub_eq : (fun q => G (S_r q) - (1 : ℂ)) = (⇑G ∘ ⇑S_r) - fun _ => (1 : ℂ) := rfl
        rw [hsub_eq, iteratedFDeriv_sub_apply
          (((G.smooth ⊤).comp S_r.contDiff).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
          (contDiff_const.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
          iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j'), Pi.zero_apply, sub_zero,
          S_r.iteratedFDeriv_comp_right (n := ((j' + 1 : ℕ) : ℕ∞)) ((G.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) p (by rfl)]
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hG_bd : ‖iteratedFDeriv ℝ (j' + 1) G (S_r p)‖ ≤ SchwartzMap.seminorm ℂ 0 (j' + 1) G := by
          simpa using SchwartzMap.le_seminorm ℂ 0 (j' + 1) G (S_r p)
        have hr_pow : ‖S_r‖ ^ (j' + 1) ≤ r :=
          (pow_le_pow_left₀ (norm_nonneg _) hS_norm (j' + 1)).trans (pow_le_of_le_one hr_pos.le hr_le1 (Nat.succ_ne_zero j'))
        calc ‖iteratedFDeriv ℝ (j' + 1) G (S_r p)‖ * ‖S_r‖ ^ (j' + 1)
            ≤ SchwartzMap.seminorm ℂ 0 (j' + 1) G * r := mul_le_mul hG_bd hr_pow (by positivity) (apply_nonneg _ _)
          _ ≤ M (j' + 1) * (1 + ‖p‖ ^ 2) * r := by
              dsimp only [M]
              have hG_nn : 0 ≤ SchwartzMap.seminorm ℂ 0 (j' + 1) G := apply_nonneg _ _
              have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
              have hp2 : 0 ≤ ‖p‖ ^ 2 := sq_nonneg ‖p‖
              have h1 : SchwartzMap.seminorm ℂ 0 (j' + 1) G ≤
                  (SchwartzMap.seminorm ℂ 0 (j' + 1) G + 2 * (m : ℝ)) * (1 + ‖p‖ ^ 2) := by
                nlinarith [mul_nonneg hG_nn hp2, mul_nonneg hm_nn hp2]
              exact mul_le_mul_of_nonneg_right h1 hr_pos.le
    calc ‖p‖ ^ K * ((N.choose i : ℝ) * ‖iteratedFDeriv ℝ i L_z p‖ *
          ‖iteratedFDeriv ℝ (N - i) (fun q => G (S_r q) - 1) p‖)
        ≤ ‖p‖ ^ K * ((N.choose i : ℝ) * ‖iteratedFDeriv ℝ i L_z p‖ * (M (N - i) * (1 + ‖p‖ ^ 2) * r)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hder_G (N - i)) (by positivity)) (pow_nonneg (norm_nonneg p) K)
      _ = (N.choose i : ℝ) * M (N - i) *
            (‖p‖ ^ K * ‖iteratedFDeriv ℝ i L_z p‖ + ‖p‖ ^ (K + 2) * ‖iteratedFDeriv ℝ i L_z p‖) * r := by
            rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (add_le_add (SchwartzMap.le_seminorm ℂ K i L_z p) (SchwartzMap.le_seminorm ℂ (K + 2) i L_z p))
            (by positivity)) hr_pos.le
  choose B hB_nn hB using hsem_diff
  let B_tot : ℝ := (C_T : ℝ) * ∑ kn ∈ s, B kn.1 kn.2
  have hB_tot_nn : 0 ≤ B_tot := mul_nonneg C_T.coe_nonneg (Finset.sum_nonneg fun kn _ => hB_nn kn.1 kn.2)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  refine ⟨min 1 ((δ / (B_tot + 1)) ^ 2), lt_min zero_lt_one (by positivity), fun ε hε_pos hε_lt => ?_⟩
  rw [Set.mem_Ioi] at hε_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε_lt
  have hε1 : ε ≤ 1 := (hε_lt.trans_le (min_le_left _ _)).le
  have hε_sq : Real.sqrt ε < δ / (B_tot + 1) := by
    have hlt := hε_lt.trans_le (min_le_right _ _)
    rw [Real.sqrt_lt' (by positivity)]; exact hlt
  rw [dist_eq_norm, hprobe_eq hε_pos, temperedLaplace, dif_pos hz]
  change ‖T_hat _ - T_hat L_z‖ < δ
  rw [← map_sub]
  have hbd := (hT_sum _).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun kn _ => hB kn.1 kn.2 hε_pos hε1) C_T.coe_nonneg)
  rw [← Finset.sum_mul, ← mul_assoc] at hbd
  have hlt := (lt_div_iff₀ (by positivity : 0 < B_tot + 1)).mp hε_sq
  calc ‖T_hat _‖ ≤ B_tot * Real.sqrt ε := hbd
    _ < δ := by nlinarith [Real.sqrt_nonneg ε]

end
end SymmetryPhysics.Spacetime.Wightman
