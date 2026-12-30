/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.TubeSliceMatch4D

/-!
# Uniform `O(ε)` Regularization Bounds and `euclidWaveSchwartz` Slice Bounds

Provides the two uniform Schwartz-seminorm bounds powering compact positive-time Euclidean-to-tube
matching:

1. `norm_osMomDist4D_regMult4DCLM_sub_le`: uniform `O(ε)` operator bound for
   `osMomDist4D E m (regMult4DCLM m hε ψ) - osMomDist4D E m ψ` on `ε ∈ (0, 1]`.
2. `uniform_seminorm_euclidWave_sliceSpace4D`: uniform seminorm bound for
   `smulLeftCLM (halfSpaceCutoff m) (euclidWaveSchwartz m (fun j => (τ j : ℂ)) _ (sliceSpace4D G τ))`
   over all `τ` with `∀ j, δ ≤ τ j` and `‖τ‖ ≤ R`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
open SymmetryPhysics.QFT2D.Phi42D
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical

noncomputable section

/-! ### Uniform `O(ε)` Error Bound for `regMult4DCLM m hε` -/

private lemma regMult4D_zero {m : ℕ} {ε : ℝ} (hε : 0 < ε) : regMult4D m ε 0 = 1 := by
  unfold regMult4D
  have hint : (∫ u : Fin (m + 1) → Momentum, (regBumpWeight m ε u : ℂ) * Complex.exp (regMultPhase m ε u 0)) =
      ∫ u : Fin (m + 1) → Momentum, Complex.ofRealCLM (regBumpWeight m ε u) :=
    integral_congr_ae (ae_of_all _ fun u => by dsimp only; rw [map_zero, Complex.exp_zero, mul_one]; rfl)
  rw [hint, Complex.ofRealCLM.integral_comp_comm (regBumpWeight_integrable (m := m) hε),
    Complex.ofRealCLM_apply, regBumpWeight_integral (m := m) hε, Complex.ofReal_one]

private lemma norm_regMult4D_sub_one_halfSpace_le {m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {p : Fin m → Momentum} (hp : ∀ j : Fin m, -2 ≤ p j 0) :
    ‖regMult4D m ε p - 1‖ ≤ (5 * (m : ℝ) * ε) * Real.exp (4 * (m : ℝ) * ε) * ‖p‖ := by
  rw [← regMult4D_zero (m := m) hε]
  have hbd : ∀ q ∈ segment ℝ (0 : Fin m → Momentum) p,
      ‖fderiv ℝ (regMult4D m ε) q‖ ≤ (5 * (m : ℝ) * ε) * Real.exp (4 * (m : ℝ) * ε) := by
    intro q ⟨a, b, ha, hb, hab, hq⟩
    rw [← hq, smul_zero, zero_add]
    have hq_hs : ∀ j : Fin m, -2 ≤ (b • p) j 0 := fun j => by
      simp only [Pi.smul_apply, smul_eq_mul]; nlinarith [hp j]
    simpa [norm_iteratedFDeriv_one, pow_one] using norm_iteratedFDeriv_regMult4D_halfSpace_le hε 1 hq_hs
  simpa [sub_zero] using (convex_segment (0 : Fin m → Momentum) p).norm_image_sub_le_of_norm_fderiv_le
    (fun q _ => (contDiff_regMult4D hε).differentiable (by simp) q) hbd
    (left_mem_segment ℝ 0 p) (right_mem_segment ℝ 0 p)

private lemma seminorm_regMult4DCLM_sub_le {m : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (k N : ℕ) (ψ : SchwartzConfig m) :
    let ψ₀ := SchwartzMap.smulLeftCLM ℂ (halfSpaceCutoff m) ψ
    SchwartzMap.seminorm ℂ k N (regMult4DCLM m hε ψ - ψ₀) ≤
      ε * (Real.exp (4 * (m : ℝ)) * ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
        (if i = 0 then (5 * (m : ℝ)) * SchwartzMap.seminorm ℂ (k + 1) N ψ₀
         else (5 * (m : ℝ)) ^ i * SchwartzMap.seminorm ℂ k (N - i) ψ₀)) := by
  intro ψ₀
  have hC_nn : 0 ≤ Real.exp (4 * (m : ℝ)) * ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
      (if i = 0 then (5 * (m : ℝ)) * SchwartzMap.seminorm ℂ (k + 1) N ψ₀
       else (5 * (m : ℝ)) ^ i * SchwartzMap.seminorm ℂ k (N - i) ψ₀) :=
    mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _)
      (by split_ifs <;> exact mul_nonneg (by positivity) (apply_nonneg _ _)))
  refine SchwartzMap.seminorm_le_bound ℂ k N _ (mul_nonneg hε.le hC_nn) fun p => ?_
  have hpt : (⇑(regMult4DCLM m hε ψ - ψ₀) : (Fin m → Momentum) → ℂ) =
      fun q => (regMult4D m ε q - 1) * ψ₀ q := funext fun q => by
    rw [_root_.sub_apply, regMult4DCLM_apply hε,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_halfSpaceCutoff m), smul_eq_mul]; ring
  rw [hpt]
  by_cases hp : ∀ j : Fin m, -2 ≤ p j 0
  · have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := N) (N := (⊤ : ℕ∞))
      ((contDiff_regMult4D hε).sub (contDiff_const (c := (1 : ℂ)))) (ψ₀.smooth ⊤) p (WithTop.coe_le_coe.mpr le_top)
    refine (mul_le_mul_of_nonneg_left hleib (pow_nonneg (norm_nonneg p) k)).trans ?_
    rw [Finset.mul_sum, mul_assoc, Finset.mul_sum, Finset.mul_sum]
    have hexp_le : Real.exp (4 * (m : ℝ) * ε) ≤ Real.exp (4 * (m : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi0 : i = 0
    · subst hi0; simp only [↓reduceIte, Nat.sub_zero, norm_iteratedFDeriv_zero]
      have h0 : ‖regMult4D m ε p - 1‖ ≤ ε * (Real.exp (4 * (m : ℝ)) * (5 * (m : ℝ))) * ‖p‖ :=
        (norm_regMult4D_sub_one_halfSpace_le hε hp).trans (by
          have := mul_le_mul_of_nonneg_left hexp_le (show 0 ≤ 5 * (m : ℝ) * ε by positivity)
          calc 5 * (m : ℝ) * ε * Real.exp (4 * (m : ℝ) * ε) * ‖p‖
              ≤ 5 * (m : ℝ) * ε * Real.exp (4 * (m : ℝ)) * ‖p‖ :=
                mul_le_mul_of_nonneg_right this (norm_nonneg p)
            _ = _ := by ring)
      have hs := SchwartzMap.le_seminorm ℂ (k + 1) N ψ₀ p
      calc ‖p‖ ^ k * ((N.choose 0 : ℝ) * ‖regMult4D m ε p - 1‖ * ‖iteratedFDeriv ℝ N (⇑ψ₀) p‖)
          ≤ ‖p‖ ^ k * ((N.choose 0 : ℝ) * (ε * (Real.exp (4 * (m : ℝ)) * (5 * (m : ℝ))) * ‖p‖) *
              ‖iteratedFDeriv ℝ N (⇑ψ₀) p‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg _)) (norm_nonneg _)) (pow_nonneg (norm_nonneg p) k)
        _ = ε * (Real.exp (4 * (m : ℝ)) * ((N.choose 0 : ℝ) * (5 * (m : ℝ)))) *
              (‖p‖ ^ (k + 1) * ‖iteratedFDeriv ℝ N (⇑ψ₀) p‖) := by rw [pow_succ]; ring
        _ ≤ ε * (Real.exp (4 * (m : ℝ)) * ((N.choose 0 : ℝ) * (5 * (m : ℝ)))) *
              SchwartzMap.seminorm ℂ (k + 1) N ψ₀ := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = _ := by ring
    · simp only [if_neg hi0]
      have hsub : iteratedFDeriv ℝ i (fun q => regMult4D m ε q - 1) p =
          iteratedFDeriv ℝ i (regMult4D m ε) p := by
        have h1 : iteratedFDeriv ℝ i (fun _ : Fin m → Momentum => (1 : ℂ)) p = 0 := by
          rw [iteratedFDeriv_const_of_ne hi0 (1 : ℂ), Pi.zero_apply]
        have h2 := iteratedFDeriv_sub_apply (f := regMult4D m ε) (g := fun _ => (1 : ℂ))
          ((contDiff_regMult4D hε).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
          (contDiffAt_const (c := (1 : ℂ))) (x := p) (i := i)
        change iteratedFDeriv ℝ i (regMult4D m ε - fun _ => (1 : ℂ)) p = _
        rw [h2, h1, sub_zero]
      have hεi : ε ^ i ≤ ε := (pow_le_pow_of_le_one hε.le hε1 (Nat.one_le_iff_ne_zero.mpr hi0)).trans_eq (pow_one ε)
      have hbd : ‖iteratedFDeriv ℝ i (fun q => regMult4D m ε q - 1) p‖ ≤
          ε * (Real.exp (4 * (m : ℝ)) * (5 * (m : ℝ)) ^ i) := by
        rw [hsub]
        have h1 := norm_iteratedFDeriv_regMult4D_halfSpace_le hε i hp
        rw [mul_pow] at h1
        have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hεi (show 0 ≤ (5 * (m : ℝ)) ^ i by positivity))
          hexp_le (Real.exp_pos _).le (by positivity)
        exact h1.trans (h2.trans_eq (by ring))
      have hs := SchwartzMap.le_seminorm ℂ k (N - i) ψ₀ p
      calc ‖p‖ ^ k * ((N.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun q => regMult4D m ε q - 1) p‖ *
              ‖iteratedFDeriv ℝ (N - i) (⇑ψ₀) p‖)
          ≤ ‖p‖ ^ k * ((N.choose i : ℝ) * (ε * (Real.exp (4 * (m : ℝ)) * (5 * (m : ℝ)) ^ i)) *
              ‖iteratedFDeriv ℝ (N - i) (⇑ψ₀) p‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hbd (Nat.cast_nonneg _)) (norm_nonneg _)) (pow_nonneg (norm_nonneg p) k)
        _ = ε * (Real.exp (4 * (m : ℝ)) * ((N.choose i : ℝ) * (5 * (m : ℝ)) ^ i)) *
              (‖p‖ ^ k * ‖iteratedFDeriv ℝ (N - i) (⇑ψ₀) p‖) := by ring
        _ ≤ ε * (Real.exp (4 * (m : ℝ)) * ((N.choose i : ℝ) * (5 * (m : ℝ)) ^ i)) *
              SchwartzMap.seminorm ℂ k (N - i) ψ₀ := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = _ := by ring
  · push Not at hp; rcases hp with ⟨j₀, hj₀⟩
    have hopen : IsOpen {q : Fin m → Momentum | q j₀ 0 < -2} :=
      isOpen_lt ((continuous_apply 0).comp (continuous_apply j₀)) continuous_const
    have hev : (fun q => (regMult4D m ε q - 1) * ψ₀ q) =ᶠ[𝓝 p] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hj₀) fun q hq => by
        simp [ψ₀, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_halfSpaceCutoff m),
          halfSpaceCutoff_eq_zero_of_le hq.le]
    rw [(hev.iteratedFDeriv ℝ N).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
    exact mul_nonneg hε.le hC_nn

/-- Uniform `O(ε)` operator bound for `osMomDist4D E m (regMult4DCLM m hε ψ) - osMomDist4D E m ψ`. -/
lemma norm_osMomDist4D_regMult4DCLM_sub_le (E : OS1975SchwingerSystem4D) (m : ℕ) :
    ∃ (C_d : ℝ) (S_d : Finset (ℕ × ℕ)), 0 ≤ C_d ∧
      ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ 1 → ∀ (ψ : SchwartzConfig m),
        ‖osMomDist4D E m (regMult4DCLM m hε ψ) - osMomDist4D E m ψ‖ ≤
          ε * C_d * ∑ kl ∈ S_d, SchwartzMap.seminorm ℂ kl.1 kl.2
            (SchwartzMap.smulLeftCLM ℂ (halfSpaceCutoff m) ψ) := by
  obtain ⟨S, ⟨C, hC_nn⟩, _, hbd⟩ :=
    Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ (Fin m → Momentum) ℂ)
      ((normSeminorm ℂ ℂ).comp (osMomDist4D E m).toLinearMap)
      (continuous_norm.comp (osMomDist4D E m).continuous)
  let S_d : Finset (ℕ × ℕ) := S.biUnion fun kn =>
    (Finset.range (kn.2 + 1)).biUnion fun i => {(kn.1 + 1, kn.2), (kn.1, kn.2 - i)}
  let M_fac : ℝ := Real.exp (4 * (m : ℝ)) * (∑ kn ∈ S, ∑ i ∈ Finset.range (kn.2 + 1),
    (kn.2.choose i : ℝ) * (if i = 0 then 5 * (m : ℝ) else (5 * (m : ℝ)) ^ i))
  have hM_nn : 0 ≤ M_fac := mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> positivity))
  refine ⟨C * M_fac, S_d, mul_nonneg hC_nn hM_nn, fun {ε} hε hε1 ψ => ?_⟩
  let ψ₀ : SchwartzConfig m := SchwartzMap.smulLeftCLM ℂ (halfSpaceCutoff m) ψ
  have hψ₀ : osMomDist4D E m ψ₀ = osMomDist4D E m ψ :=
    halfSpace_dist_smulLeft_cutoff (fun χ h => osMomDist4D_eq_zero_of_disjoint_halfSpace E m h) ψ
  rw [← hψ₀, ← map_sub]
  have h1 : ‖osMomDist4D E m (regMult4DCLM m hε ψ - ψ₀)‖ ≤
      C * (S.sup (schwartzSeminormFamily ℂ (Fin m → Momentum) ℂ)) (regMult4DCLM m hε ψ - ψ₀) := by
    have hb := Seminorm.le_def.mp hbd (regMult4DCLM m hε ψ - ψ₀)
    change ‖osMomDist4D E m (regMult4DCLM m hε ψ - ψ₀)‖ ≤
      C * (S.sup (schwartzSeminormFamily ℂ (Fin m → Momentum) ℂ)) (regMult4DCLM m hε ψ - ψ₀) at hb
    exact hb
  refine h1.trans ?_
  have hsup : (S.sup (schwartzSeminormFamily ℂ (Fin m → Momentum) ℂ)) (regMult4DCLM m hε ψ - ψ₀) ≤
      ε * M_fac * ∑ kl ∈ S_d, SchwartzMap.seminorm ℂ kl.1 kl.2 ψ₀ := by
    rw [Seminorm.finset_sup_apply]
    have hnn_rhs : 0 ≤ ε * M_fac * ∑ kl ∈ S_d, SchwartzMap.seminorm ℂ kl.1 kl.2 ψ₀ :=
      mul_nonneg (mul_nonneg hε.le hM_nn) (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)
    change ((S.sup fun kn => ⟨SchwartzMap.seminorm ℂ kn.1 kn.2 (regMult4DCLM m hε ψ - ψ₀), apply_nonneg _ _⟩ : NNReal) : ℝ) ≤
      (⟨ε * M_fac * ∑ kl ∈ S_d, SchwartzMap.seminorm ℂ kl.1 kl.2 ψ₀, hnn_rhs⟩ : NNReal)
    refine NNReal.coe_le_coe.mpr (Finset.sup_le fun kn hkn => NNReal.coe_le_coe.mp ?_)
    change SchwartzMap.seminorm ℂ kn.1 kn.2 (regMult4DCLM m hε ψ - ψ₀) ≤ _
    refine (seminorm_regMult4DCLM_sub_le hε hε1 kn.1 kn.2 ψ).trans ?_
    have hsum_le : ∑ i ∈ Finset.range (kn.2 + 1), (kn.2.choose i : ℝ) *
        (if i = 0 then (5 * (m : ℝ)) * SchwartzMap.seminorm ℂ (kn.1 + 1) kn.2 ψ₀
         else (5 * (m : ℝ)) ^ i * SchwartzMap.seminorm ℂ kn.1 (kn.2 - i) ψ₀) ≤
        (∑ i ∈ Finset.range (kn.2 + 1), (kn.2.choose i : ℝ) *
          (if i = 0 then 5 * (m : ℝ) else (5 * (m : ℝ)) ^ i)) *
        ∑ kl ∈ S_d, SchwartzMap.seminorm ℂ kl.1 kl.2 ψ₀ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      have hmem1 : (kn.1 + 1, kn.2) ∈ S_d :=
        Finset.mem_biUnion.mpr ⟨kn, hkn, Finset.mem_biUnion.mpr ⟨i, hi, by simp⟩⟩
      have hmem2 : (kn.1, kn.2 - i) ∈ S_d :=
        Finset.mem_biUnion.mpr ⟨kn, hkn, Finset.mem_biUnion.mpr ⟨i, hi, by simp⟩⟩
      by_cases hi0 : i = 0
      · simp only [hi0, ↓reduceIte]
        have hle := Finset.single_le_sum (f := fun kl : ℕ × ℕ => SchwartzMap.seminorm ℂ kl.1 kl.2 ψ₀)
          (fun _ _ => apply_nonneg _ _) hmem1
        calc (kn.2.choose 0 : ℝ) * (5 * (m : ℝ) * SchwartzMap.seminorm ℂ (kn.1 + 1) kn.2 ψ₀)
            = ((kn.2.choose 0 : ℝ) * (5 * (m : ℝ))) * SchwartzMap.seminorm ℂ (kn.1 + 1) kn.2 ψ₀ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)
      · simp only [if_neg hi0]
        have hle := Finset.single_le_sum (f := fun kl : ℕ × ℕ => SchwartzMap.seminorm ℂ kl.1 kl.2 ψ₀)
          (fun _ _ => apply_nonneg _ _) hmem2
        calc (kn.2.choose i : ℝ) * ((5 * (m : ℝ)) ^ i * SchwartzMap.seminorm ℂ kn.1 (kn.2 - i) ψ₀)
            = ((kn.2.choose i : ℝ) * (5 * (m : ℝ)) ^ i) * SchwartzMap.seminorm ℂ kn.1 (kn.2 - i) ψ₀ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)
    have hsingle : ∑ i ∈ Finset.range (kn.2 + 1), (kn.2.choose i : ℝ) *
        (if i = 0 then 5 * (m : ℝ) else (5 * (m : ℝ)) ^ i) ≤
        ∑ pq ∈ S, ∑ i ∈ Finset.range (pq.2 + 1), (pq.2.choose i : ℝ) *
          (if i = 0 then 5 * (m : ℝ) else (5 * (m : ℝ)) ^ i) :=
      Finset.single_le_sum (f := fun pq : ℕ × ℕ => ∑ i ∈ Finset.range (pq.2 + 1), (pq.2.choose i : ℝ) *
        (if i = 0 then 5 * (m : ℝ) else (5 * (m : ℝ)) ^ i))
        (fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> positivity)) hkn
    have htot := hsum_le.trans (mul_le_mul_of_nonneg_right hsingle
      (Finset.sum_nonneg fun _ _ => apply_nonneg _ _))
    calc ε * (Real.exp (4 * (m : ℝ)) * _) ≤ ε * (Real.exp (4 * (m : ℝ)) * _) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htot (Real.exp_pos _).le) hε.le
      _ = ε * M_fac * ∑ kl ∈ S_d, SchwartzMap.seminorm ℂ kl.1 kl.2 ψ₀ := by dsimp only [M_fac]; ring
  calc C * (S.sup (schwartzSeminormFamily ℂ (Fin m → Momentum) ℂ)) (regMult4DCLM m hε ψ - ψ₀)
      ≤ C * (ε * M_fac * ∑ kl ∈ S_d, SchwartzMap.seminorm ℂ kl.1 kl.2 ψ₀) :=
        mul_le_mul_of_nonneg_left hsup hC_nn
    _ = ε * (C * M_fac) * ∑ kl ∈ S_d, SchwartzMap.seminorm ℂ kl.1 kl.2 ψ₀ := by ring

/-! ### Uniform Seminorm Bound on `euclidWaveSchwartz` Slices -/

/-- Uniform seminorm bound on `smulLeftCLM (halfSpaceCutoff m) (euclidWaveSchwartz ... (sliceSpace4D G τ))`
over `τ` with `∀ j, δ ≤ τ j` and `‖τ‖ ≤ R`. -/
lemma uniform_seminorm_euclidWave_sliceSpace4D {m : ℕ} (G : SchwartzConfig m)
    {δ R : ℝ} (hδ : 0 < δ) (hR0 : 0 ≤ R) (k N : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (τ : Fin m → ℝ) (hτ : ∀ j : Fin m, δ ≤ τ j), ‖τ‖ ≤ R →
      SchwartzMap.seminorm ℂ k N (SchwartzMap.smulLeftCLM ℂ (halfSpaceCutoff m)
        (euclidWaveSchwartz m (fun j => (τ j : ℂ)) (fun j => by simpa using lt_of_lt_of_le hδ (hτ j))
          (sliceSpace4D G τ))) ≤ M := by
  have hcut_tg := hasTemperateGrowth_halfSpaceCutoff m
  have hcut2_tg : Function.HasTemperateGrowth (fun p : Fin m → Momentum => halfSpaceCutoff m p * halfSpaceCutoff m p) :=
    hcut_tg.mul hcut_tg
  choose d_c C_c hC_c_nn hC_c using fun i => hcut2_tg.norm_iteratedFDeriv_le_uniform i
  let K_tot : ℕ := k + (Finset.range (N + 1)).sup d_c + 2
  have hexp_cd (τ : Fin m → ℝ) : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : Fin m → Momentum => Complex.exp (-∑ j : Fin m, (τ j : ℂ) * (p j 0 : ℂ))) :=
    Complex.contDiff_exp.comp (ContDiff.sum fun j _ =>
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        ((contDiff_apply ℝ ℝ (0 : Fin 4)).comp (contDiff_apply ℝ Momentum j)))).neg
  have hexp_bd (τ : Fin m → ℝ) (hτ : ∀ j, δ ≤ τ j) (hτR : ‖τ‖ ≤ R) (i : ℕ)
      (p : Fin m → Momentum) (hp : ∀ j, -2 ≤ p j 0) :
      ‖iteratedFDeriv ℝ i (fun q : Fin m → Momentum => Complex.exp (-∑ j : Fin m, (τ j : ℂ) * (q j 0 : ℂ))) p‖ ≤
        ((m : ℝ) * R) ^ i * Real.exp (2 * (m : ℝ) * R) * Real.exp (-δ * ∑ j : Fin m, p j 0) := by
    let L : (Fin m → Momentum) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun q => -∑ j : Fin m, τ j * q j 0
        map_add' := fun q₁ q₂ => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, neg_add]
        map_smul' := fun r q => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          have h1 : ∑ j : Fin m, τ j * (r * q j 0) = r * ∑ j : Fin m, τ j * q j 0 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          rw [h1]; ring }
    have hL_norm : ‖L‖ ≤ (m : ℝ) * R := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => by
      change ‖-∑ j : Fin m, τ j * q j 0‖ ≤ _
      rw [norm_neg, Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j : Fin m, |τ j * q j 0| ≤ ∑ _j : Fin m, (R * ‖q‖) := Finset.sum_le_sum fun j _ => by
            rw [abs_mul]
            exact mul_le_mul (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm τ j).trans hτR)
              (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm (q j) 0).trans (norm_le_pi_norm q j))
              (abs_nonneg _) hR0
        _ = (m : ℝ) * R * ‖q‖ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hfun : (fun q : Fin m → Momentum => Complex.exp (-∑ j : Fin m, (τ j : ℂ) * (q j 0 : ℂ))) =
        Complex.ofRealCLM ∘ (Real.exp ∘ L) := funext fun q => by
      simp only [Function.comp_apply, Complex.ofRealCLM_apply, L, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_sum,
        Complex.ofReal_mul]
    rw [hfun, Complex.ofRealCLM.iteratedFDeriv_comp_left ((Real.contDiff_exp.comp L.contDiff).contDiffAt)
      (WithTop.coe_le_coe.mpr le_top)]
    refine (Complex.ofRealCLM.norm_compContinuousMultilinearMap_le _).trans ?_
    have hclm1 : ‖Complex.ofRealCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      simp [Complex.norm_real]
    refine (mul_le_mul_of_nonneg_right hclm1 (norm_nonneg _)).trans ?_
    rw [one_mul, L.iteratedFDeriv_comp_right Real.contDiff_exp p (WithTop.coe_le_coe.mpr le_top)]
    refine ((iteratedFDeriv ℝ i Real.exp (L p)).norm_compContinuousLinearMap_le _).trans ?_
    have hiter_exp : iteratedDeriv i Real.exp = Real.exp := by
      induction i with
      | zero => rfl
      | succ n ih => rw [iteratedDeriv_succ, ih]; exact funext fun x => (Real.hasDerivAt_exp x).deriv
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hiter_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hprod_L : ∏ _j : Fin i, ‖L‖ ≤ ((m : ℝ) * R) ^ i :=
      (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => hL_norm).trans_eq
        (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    have hexp_Lp : Real.exp (L p) ≤ Real.exp (2 * (m : ℝ) * R) * Real.exp (-δ * ∑ j : Fin m, p j 0) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      change -∑ j : Fin m, τ j * p j 0 ≤ 2 * (m : ℝ) * R + -δ * ∑ j : Fin m, p j 0
      rw [neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
      have hterm (j : Fin m) : -(τ j * p j 0) ≤ 2 * R + -(δ * p j 0) := by
        have hτle : τ j ≤ R := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm τ j).trans hτR)
        nlinarith [hτ j, hp j]
      calc ∑ j : Fin m, -(τ j * p j 0)
          ≤ ∑ j : Fin m, (2 * R + -(δ * p j 0)) := Finset.sum_le_sum fun j _ => hterm j
        _ = 2 * (m : ℝ) * R + ∑ j : Fin m, -(δ * p j 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ = _ := by rw [Finset.sum_neg_distrib]
    exact (mul_le_mul hexp_Lp hprod_L (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hsp_bd : ∀ a b : ℕ, ∃ C_s : ℝ, 0 ≤ C_s ∧ ∀ τ : Fin m → ℝ,
      SchwartzMap.seminorm ℂ a b (spatialFT4DCLE m (sliceSpace4D G τ)) ≤ C_s := fun a b => by
    obtain ⟨S_ft, ⟨C_ft, hCft_nn⟩, _, hbd_ft⟩ :=
      Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ (Fin m → Fin 3 → ℝ) ℂ)
        ((schwartzSeminormFamily ℂ (Fin m → Fin 3 → ℝ) ℂ (a, b)).comp (spatialFT4DCLE m).toLinearMap)
        (((schwartz_withSeminorms ℂ (Fin m → Fin 3 → ℝ) ℂ).continuous_seminorm (a, b)).comp
          (spatialFT4DCLE m).continuous)
    refine ⟨C_ft * ∑ kl ∈ S_ft, SchwartzMap.seminorm ℂ kl.1 kl.2 G,
      mul_nonneg hCft_nn (Finset.sum_nonneg fun _ _ => apply_nonneg _ _), fun τ => ?_⟩
    have h1 : SchwartzMap.seminorm ℂ a b (spatialFT4DCLE m (sliceSpace4D G τ)) ≤
        C_ft * (S_ft.sup (schwartzSeminormFamily ℂ (Fin m → Fin 3 → ℝ) ℂ)) (sliceSpace4D G τ) := by
      have hb := Seminorm.le_def.mp hbd_ft (sliceSpace4D G τ)
      change SchwartzMap.seminorm ℂ a b (spatialFT4DCLE m (sliceSpace4D G τ)) ≤
        C_ft * (S_ft.sup (schwartzSeminormFamily ℂ (Fin m → Fin 3 → ℝ) ℂ)) (sliceSpace4D G τ) at hb
      exact hb
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hCft_nn)
    rw [Seminorm.finset_sup_apply]
    have hnn_s : 0 ≤ ∑ kl ∈ S_ft, SchwartzMap.seminorm ℂ kl.1 kl.2 G :=
      Finset.sum_nonneg fun _ _ => apply_nonneg _ _
    change ((S_ft.sup fun kl => ⟨SchwartzMap.seminorm ℂ kl.1 kl.2 (sliceSpace4D G τ), apply_nonneg _ _⟩ : NNReal) : ℝ) ≤
      (⟨∑ kl ∈ S_ft, SchwartzMap.seminorm ℂ kl.1 kl.2 G, hnn_s⟩ : NNReal)
    exact NNReal.coe_le_coe.mpr (Finset.sup_le fun kl hkl => NNReal.coe_le_coe.mp
      ((seminorm_sliceSpace4D_le G τ kl.1 kl.2).trans
        (Finset.single_le_sum (f := fun pq : ℕ × ℕ => SchwartzMap.seminorm ℂ pq.1 pq.2 G)
          (fun _ _ => apply_nonneg _ _) hkl)))
  choose C_sp hCsp_nn hCsp using fun i => hsp_bd K_tot i
  choose C_sp0 hCsp0_nn hCsp0 using fun i => hsp_bd 0 i
  let C_e : ℝ := (2 : ℝ) ^ K_tot * (1 + (Nat.factorial K_tot : ℝ) / δ ^ K_tot)
  have hCe (x : ℝ) : (1 + |x|) ^ K_tot * Real.exp (-(δ * |x|)) ≤ C_e := by
    set u := |x|
    have hu : 0 ≤ u := abs_nonneg x
    have hpow_le : (1 + u) ^ K_tot ≤ (2 : ℝ) ^ K_tot * (1 + u ^ K_tot) := by
      have hmax : 1 + u ≤ 2 * max 1 u := by linarith [le_max_left 1 u, le_max_right 1 u]
      calc (1 + u) ^ K_tot ≤ (2 * max 1 u) ^ K_tot := pow_le_pow_left₀ (by positivity) hmax K_tot
        _ = (2 : ℝ) ^ K_tot * (max 1 u) ^ K_tot := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ K_tot * (1 + u ^ K_tot) := mul_le_mul_of_nonneg_left (by
            rcases le_total 1 u with h | h
            · rw [max_eq_right h]; linarith
            · rw [max_eq_left h, one_pow]; linarith [pow_nonneg hu K_tot]) (by positivity)
    have hfact : (δ * u) ^ K_tot / (Nat.factorial K_tot : ℝ) ≤ Real.exp (δ * u) :=
      Real.pow_div_factorial_le_exp (δ * u) (mul_nonneg hδ.le hu) K_tot
    have huK : u ^ K_tot * Real.exp (-(δ * u)) ≤ (Nat.factorial K_tot : ℝ) / δ ^ K_tot := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hδ K_tot)]
      have h1 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos K_tot))).mp hfact
      rw [mul_pow] at h1
      nlinarith
    have hexp1 : Real.exp (-(δ * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc (1 + u) ^ K_tot * Real.exp (-(δ * u))
        ≤ (2 : ℝ) ^ K_tot * (1 + u ^ K_tot) * Real.exp (-(δ * u)) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
      _ = (2 : ℝ) ^ K_tot * (Real.exp (-(δ * u)) + u ^ K_tot * Real.exp (-(δ * u))) := by ring
      _ ≤ (2 : ℝ) ^ K_tot * (1 + (Nat.factorial K_tot : ℝ) / δ ^ K_tot) :=
          mul_le_mul_of_nonneg_left (add_le_add hexp1 huK) (by positivity)
  let projSp : (Fin m → Momentum) →L[ℝ] (Fin m → Fin 3 → ℝ) :=
    (ContinuousLinearMap.snd ℝ (Fin m → ℝ) (Fin m → Fin 3 → ℝ)).comp (splitTimeSpace4D m).toContinuousLinearMap
  have hproj_norm : ‖projSp‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg p)).mpr fun j =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg p)).mpr fun a =>
        (norm_le_pi_norm (p j) a.succ).trans (norm_le_pi_norm p j)
  let M_tot : ℝ := ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * C_c i *
    ∑ j ∈ Finset.range (N - i + 1), ((N - i).choose j : ℝ) * (C_sp j + C_sp0 j) *
      (((m : ℝ) * R) ^ (N - i - j) * Real.exp (2 * (m : ℝ) * R) *
        (2 : ℝ) ^ K_tot * (C_e ^ m * Real.exp (4 * (m : ℝ) * δ)))
  have hMtot_nn : 0 ≤ M_tot := Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC_c_nn i))
    (Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (hCsp_nn j) (hCsp0_nn j)))
      (by positivity))
  refine ⟨M_tot, hMtot_nn, fun τ hτ hτR => SchwartzMap.seminorm_le_bound ℂ k N _ hMtot_nn fun p => ?_⟩
  have hτ_pt : (fun j : Fin m => (τ j : ℂ)) ∈ RightPolytube (Fin m) := fun j => by
    simpa using lt_of_lt_of_le hδ (hτ j)
  have hpt : (⇑(SchwartzMap.smulLeftCLM ℂ (halfSpaceCutoff m)
        (euclidWaveSchwartz m (fun j => (τ j : ℂ)) hτ_pt (sliceSpace4D G τ))) : (Fin m → Momentum) → ℂ) =
      fun q => (halfSpaceCutoff m q * halfSpaceCutoff m q) *
        ((spatialFT4DCLE m (sliceSpace4D G τ) (projSp q)) *
          Complex.exp (-∑ j : Fin m, (τ j : ℂ) * (q j 0 : ℂ))) := funext fun q => by
    rw [SchwartzMap.smulLeftCLM_apply_apply hcut_tg, smul_eq_mul, euclidWaveSchwartz_apply]
    have hproj : projSp q = (fun j a => q j a.succ) := rfl
    rw [hproj]; ring
  change ‖p‖ ^ k * ‖iteratedFDeriv ℝ N (⇑(SchwartzMap.smulLeftCLM ℂ (halfSpaceCutoff m)
        (euclidWaveSchwartz m (fun j => (τ j : ℂ)) hτ_pt (sliceSpace4D G τ)))) p‖ ≤ M_tot
  rw [hpt]
  have hone_le_prod (s : Finset (Fin m)) (f : Fin m → ℝ) (hf : ∀ x ∈ s, 1 ≤ f x) :
      (1 : ℝ) ≤ ∏ x ∈ s, f x := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have h1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
      have h2 : 1 ≤ ∏ x ∈ s, f x := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
      nlinarith
  have hsingle_le_prod (s : Finset (Fin m)) (f : Fin m → ℝ) (hf : ∀ x ∈ s, 1 ≤ f x) {a : Fin m} (ha : a ∈ s) :
      f a ≤ ∏ x ∈ s, f x := by
    rw [← Finset.mul_prod_erase s f ha]
    have h1 : 1 ≤ ∏ x ∈ s.erase a, f x := hone_le_prod _ f fun x hx => hf x (Finset.mem_of_mem_erase hx)
    have ha1 : 0 ≤ f a := le_trans zero_le_one (hf a ha)
    nlinarith
  by_cases hp : ∀ j : Fin m, -2 ≤ p j 0
  · have hsp_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin m → Momentum => spatialFT4DCLE m (sliceSpace4D G τ) (projSp q)) :=
      ((spatialFT4DCLE m (sliceSpace4D G τ)).smooth ⊤).comp projSp.contDiff
    have hleib1 := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := N) (N := (⊤ : ℕ∞))
      hcut2_tg.1 (hsp_cd.mul (hexp_cd τ)) p (WithTop.coe_le_coe.mpr le_top)
    refine (mul_le_mul_of_nonneg_left hleib1 (pow_nonneg (norm_nonneg p) k)).trans ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi => ?_
    have hleib2 := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := N - i) (N := (⊤ : ℕ∞))
      hsp_cd (hexp_cd τ) p (WithTop.coe_le_coe.mpr le_top)
    have hpow_c : ‖p‖ ^ k * (1 + ‖p‖) ^ (d_c i) ≤ (1 + ‖p‖) ^ K_tot := by
      have h1 : ‖p‖ ^ k ≤ (1 + ‖p‖) ^ k := pow_le_pow_left₀ (norm_nonneg p) (by linarith) k
      have h2 : (1 + ‖p‖) ^ k * (1 + ‖p‖) ^ (d_c i) = (1 + ‖p‖) ^ (k + d_c i) := (pow_add _ _ _).symm
      exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans
        (h2 ▸ pow_le_pow_right₀ (by linarith [norm_nonneg p]) (by
          have := Finset.le_sup (f := d_c) hi; dsimp only [K_tot]; omega))
    have hprod_exp_le : (∏ j : Fin m, (1 + |p j 0|) ^ K_tot) * Real.exp (-δ * ∑ j : Fin m, p j 0) ≤
        C_e ^ m * Real.exp (4 * (m : ℝ) * δ) := by
      rw [neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
      calc ∏ j : Fin m, ((1 + |p j 0|) ^ K_tot * Real.exp (-(δ * p j 0)))
          ≤ ∏ _j : Fin m, (C_e * Real.exp (4 * δ)) := Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => by
            have h1 := hCe (p j 0)
            have h2 : Real.exp (-(δ * p j 0)) ≤ Real.exp (4 * δ) * Real.exp (-(δ * |p j 0|)) := by
              rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
              rcases le_total 0 (p j 0) with h0 | h0
              · rw [abs_of_nonneg h0]; nlinarith
              · rw [abs_of_nonpos h0]; nlinarith [hp j]
            calc (1 + |p j 0|) ^ K_tot * Real.exp (-(δ * p j 0))
                ≤ (1 + |p j 0|) ^ K_tot * (Real.exp (4 * δ) * Real.exp (-(δ * |p j 0|))) :=
                  mul_le_mul_of_nonneg_left h2 (by positivity)
              _ = Real.exp (4 * δ) * ((1 + |p j 0|) ^ K_tot * Real.exp (-(δ * |p j 0|))) := by ring
              _ ≤ Real.exp (4 * δ) * C_e := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
              _ = C_e * Real.exp (4 * δ) := mul_comm _ _
        _ = C_e ^ m * Real.exp (4 * (m : ℝ) * δ) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    have hexp_1 : Real.exp (-δ * ∑ j : Fin m, p j 0) ≤ C_e ^ m * Real.exp (4 * (m : ℝ) * δ) := by
      have h1 : (1 : ℝ) ≤ ∏ j : Fin m, (1 + |p j 0|) ^ K_tot :=
        hone_le_prod Finset.univ _ fun j _ => one_le_pow₀ (by linarith [abs_nonneg (p j 0)])
      exact (le_mul_of_one_le_left (Real.exp_pos _).le h1).trans hprod_exp_le
    have hsp_norm (j : ℕ) :
        ‖iteratedFDeriv ℝ j (fun q => spatialFT4DCLE m (sliceSpace4D G τ) (projSp q)) p‖ ≤
          ‖iteratedFDeriv ℝ j (⇑(spatialFT4DCLE m (sliceSpace4D G τ))) (projSp p)‖ := by
      change ‖iteratedFDeriv ℝ j (⇑(spatialFT4DCLE m (sliceSpace4D G τ)) ∘ ⇑projSp) p‖ ≤ _
      rw [projSp.iteratedFDeriv_comp_right (((spatialFT4DCLE m (sliceSpace4D G τ)).smooth ⊤).of_le
        (WithTop.coe_le_coe.mpr le_top)) p le_rfl]
      exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
        ((mul_le_mul_of_nonneg_left (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hproj_norm)
          (norm_nonneg _)).trans_eq (mul_one _))
    have hsp_kill (j : ℕ) :
        (1 + ‖p‖) ^ K_tot * ‖iteratedFDeriv ℝ j (fun q => spatialFT4DCLE m (sliceSpace4D G τ) (projSp q)) p‖ *
          Real.exp (-δ * ∑ r : Fin m, p r 0) ≤
        (C_sp j + C_sp0 j) * ((2 : ℝ) ^ K_tot * (C_e ^ m * Real.exp (4 * (m : ℝ) * δ))) := by
      have h0_raw : ‖iteratedFDeriv ℝ j (⇑(spatialFT4DCLE m (sliceSpace4D G τ))) (projSp p)‖ ≤
          SchwartzMap.seminorm ℂ 0 j (spatialFT4DCLE m (sliceSpace4D G τ)) := by
        simpa using SchwartzMap.le_seminorm ℂ 0 j (spatialFT4DCLE m (sliceSpace4D G τ)) (projSp p)
      have h0 := (hsp_norm j).trans (h0_raw.trans (hCsp0 j τ))
      have hK := (mul_le_mul_of_nonneg_left (hsp_norm j) (pow_nonneg (norm_nonneg (projSp p)) K_tot)).trans
        ((SchwartzMap.le_seminorm ℂ K_tot j (spatialFT4DCLE m (sliceSpace4D G τ)) (projSp p)).trans (hCsp j τ))
      have hsplit2 : (1 + ‖p‖) ^ K_tot ≤
          (2 : ℝ) ^ K_tot * (‖projSp p‖ ^ K_tot + ∏ r : Fin m, (1 + |p r 0|) ^ K_tot) := by
        have hsum2 : 1 + ‖p‖ ≤ ‖projSp p‖ + ∏ r : Fin m, (1 + |p r 0|) := by
          have hp_le : ‖p‖ ≤ max ‖projSp p‖ (∏ r : Fin m, (1 + |p r 0|) - 1) := by
            refine (pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg _) (le_max_left _ _))).mpr fun r =>
              (pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg _) (le_max_left _ _))).mpr fun μ => ?_
            refine Fin.cases ?_ (fun a => ?_) μ
            · refine le_trans ?_ (le_max_right _ _)
              have := hsingle_le_prod Finset.univ (fun s : Fin m => 1 + |p s 0|)
                (fun s _ => by linarith [abs_nonneg (p s 0)]) (Finset.mem_univ r)
              rw [Real.norm_eq_abs]; linarith
            · exact ((norm_le_pi_norm (projSp p r) a).trans (norm_le_pi_norm (projSp p) r)).trans (le_max_left _ _)
          have hge1 : (1 : ℝ) ≤ ∏ r : Fin m, (1 + |p r 0|) :=
            hone_le_prod Finset.univ _ fun r _ => by linarith [abs_nonneg (p r 0)]
          rcases le_total ‖projSp p‖ (∏ r : Fin m, (1 + |p r 0|) - 1) with h | h
          · rw [max_eq_right h] at hp_le; linarith [norm_nonneg (projSp p)]
          · rw [max_eq_left h] at hp_le; linarith
        have hprod_pow : (∏ r : Fin m, (1 + |p r 0|)) ^ K_tot = ∏ r : Fin m, (1 + |p r 0|) ^ K_tot :=
          (Finset.prod_pow Finset.univ K_tot (fun r : Fin m => 1 + |p r 0|)).symm
        rw [← hprod_pow]
        set A := ‖projSp p‖
        set B := ∏ r : Fin m, (1 + |p r 0|)
        have hB_nn : 0 ≤ B := Finset.prod_nonneg fun _ _ => by positivity
        have hmax : A + B ≤ 2 * max A B := by linarith [le_max_left A B, le_max_right A B]
        calc (1 + ‖p‖) ^ K_tot ≤ (2 * max A B) ^ K_tot := pow_le_pow_left₀ (by positivity) (hsum2.trans hmax) K_tot
          _ = (2 : ℝ) ^ K_tot * (max A B) ^ K_tot := mul_pow _ _ _
          _ ≤ (2 : ℝ) ^ K_tot * (A ^ K_tot + B ^ K_tot) := mul_le_mul_of_nonneg_left (by
              rcases le_total A B with h | h
              · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg (projSp p)) K_tot]
              · rw [max_eq_left h]; linarith [pow_nonneg hB_nn K_tot])
              (by positivity)
      calc (1 + ‖p‖) ^ K_tot * ‖iteratedFDeriv ℝ j (fun q => spatialFT4DCLE m (sliceSpace4D G τ) (projSp q)) p‖ *
              Real.exp (-δ * ∑ r : Fin m, p r 0)
          ≤ (2 : ℝ) ^ K_tot * (‖projSp p‖ ^ K_tot + ∏ r : Fin m, (1 + |p r 0|) ^ K_tot) *
              ‖iteratedFDeriv ℝ j (fun q => spatialFT4DCLE m (sliceSpace4D G τ) (projSp q)) p‖ *
              Real.exp (-δ * ∑ r : Fin m, p r 0) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsplit2 (norm_nonneg _)) (Real.exp_pos _).le
        _ = (2 : ℝ) ^ K_tot *
              ((‖projSp p‖ ^ K_tot * ‖iteratedFDeriv ℝ j (fun q => spatialFT4DCLE m (sliceSpace4D G τ) (projSp q)) p‖) *
                Real.exp (-δ * ∑ r : Fin m, p r 0) +
               ‖iteratedFDeriv ℝ j (fun q => spatialFT4DCLE m (sliceSpace4D G τ) (projSp q)) p‖ *
                ((∏ r : Fin m, (1 + |p r 0|) ^ K_tot) * Real.exp (-δ * ∑ r : Fin m, p r 0))) := by ring
        _ ≤ (2 : ℝ) ^ K_tot * (C_sp j * (C_e ^ m * Real.exp (4 * (m : ℝ) * δ)) +
              C_sp0 j * (C_e ^ m * Real.exp (4 * (m : ℝ) * δ))) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul hK hexp_1 (Real.exp_pos _).le (hCsp_nn j))
              (mul_le_mul h0 hprod_exp_le (by positivity) (hCsp0_nn j))) (by positivity)
        _ = _ := by ring
    have hci := hC_c i i le_rfl p
    have hstep1 : ‖p‖ ^ k * ((N.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun q => halfSpaceCutoff m q * halfSpaceCutoff m q) p‖ *
        ‖iteratedFDeriv ℝ (N - i) (fun q => spatialFT4DCLE m (sliceSpace4D G τ) (projSp q) *
          Complex.exp (-∑ j : Fin m, (τ j : ℂ) * (q j 0 : ℂ))) p‖) ≤
        (N.choose i : ℝ) * C_c i * ((1 + ‖p‖) ^ K_tot *
          ∑ j ∈ Finset.range (N - i + 1), ((N - i).choose j : ℝ) *
            ‖iteratedFDeriv ℝ j (fun q => spatialFT4DCLE m (sliceSpace4D G τ) (projSp q)) p‖ *
            ‖iteratedFDeriv ℝ (N - i - j) (fun q => Complex.exp (-∑ r : Fin m, (τ r : ℂ) * (q r 0 : ℂ))) p‖) := by
      calc ‖p‖ ^ k * ((N.choose i : ℝ) * _ * _)
          ≤ ‖p‖ ^ k * ((N.choose i : ℝ) * (C_c i * (1 + ‖p‖) ^ (d_c i)) * _) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hci (Nat.cast_nonneg _)) hleib2
              (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hC_c_nn i) (by positivity))))
              (pow_nonneg (norm_nonneg p) k)
        _ = (N.choose i : ℝ) * C_c i * ((‖p‖ ^ k * (1 + ‖p‖) ^ (d_c i)) * _) := by ring
        _ ≤ (N.choose i : ℝ) * C_c i * ((1 + ‖p‖) ^ K_tot * _) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_c (Finset.sum_nonneg fun _ _ => by positivity))
              (mul_nonneg (Nat.cast_nonneg _) (hC_c_nn i))
    refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) (hC_c_nn i)))
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
    have he := hexp_bd τ hτ hτR (N - i - j) p hp
    calc (1 + ‖p‖) ^ K_tot * (((N - i).choose j : ℝ) *
            ‖iteratedFDeriv ℝ j (fun q => spatialFT4DCLE m (sliceSpace4D G τ) (projSp q)) p‖ *
            ‖iteratedFDeriv ℝ (N - i - j) (fun q => Complex.exp (-∑ r : Fin m, (τ r : ℂ) * (q r 0 : ℂ))) p‖)
        ≤ (1 + ‖p‖) ^ K_tot * (((N - i).choose j : ℝ) *
            ‖iteratedFDeriv ℝ j (fun q => spatialFT4DCLE m (sliceSpace4D G τ) (projSp q)) p‖ *
            (((m : ℝ) * R) ^ (N - i - j) * Real.exp (2 * (m : ℝ) * R) * Real.exp (-δ * ∑ r : Fin m, p r 0))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
            (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))) (by positivity)
      _ = ((N - i).choose j : ℝ) * (((m : ℝ) * R) ^ (N - i - j) * Real.exp (2 * (m : ℝ) * R)) *
            ((1 + ‖p‖) ^ K_tot * ‖iteratedFDeriv ℝ j (fun q => spatialFT4DCLE m (sliceSpace4D G τ) (projSp q)) p‖ *
              Real.exp (-δ * ∑ r : Fin m, p r 0)) := by ring
      _ ≤ ((N - i).choose j : ℝ) * (((m : ℝ) * R) ^ (N - i - j) * Real.exp (2 * (m : ℝ) * R)) *
            ((C_sp j + C_sp0 j) * ((2 : ℝ) ^ K_tot * (C_e ^ m * Real.exp (4 * (m : ℝ) * δ)))) :=
          mul_le_mul_of_nonneg_left (hsp_kill j) (by positivity)
      _ = _ := by ring
  · push Not at hp; rcases hp with ⟨j₀, hj₀⟩
    have hopen : IsOpen {q : Fin m → Momentum | q j₀ 0 < -2} :=
      isOpen_lt ((continuous_apply 0).comp (continuous_apply j₀)) continuous_const
    have hev : (fun q => (halfSpaceCutoff m q * halfSpaceCutoff m q) *
        ((spatialFT4DCLE m (sliceSpace4D G τ) (projSp q)) *
          Complex.exp (-∑ j : Fin m, (τ j : ℂ) * (q j 0 : ℂ)))) =ᶠ[𝓝 p] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hj₀) fun q hq => by
        simp [halfSpaceCutoff_eq_zero_of_le hq.le]
    rw [(hev.iteratedFDeriv ℝ N).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
    exact hMtot_nn

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
