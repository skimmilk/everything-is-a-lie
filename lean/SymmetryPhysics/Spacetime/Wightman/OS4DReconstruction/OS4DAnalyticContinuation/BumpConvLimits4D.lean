/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.BumpConvTube4D

/-!
# Uniform Bounds and Small-Width Limit of `bumpConvTube4D`

Proves two analytic estimates for the Gevrey-bump-convolved forward-tube kernel `bumpConvTube4D`:

1. `norm_bumpConvTube4D_le`: uniform polynomial growth bound on `RightPolytube (Fin m)` completely
   independent of the bump widths `ε_vec ∈ (0, 1]^{m + 1}`.
2. `tendsto_bumpConvTube4D`: pointwise convergence of `bumpConvTube4D E m (ε_vec a) _ w y` to
   `tubeLaplace m (osWightmanDiff4D E m) (wickOfRightPolytube m w y)` as `ε_vec a → 0`.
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

/-- Uniform polynomial growth bound on `bumpConvTube4D` completely independent of `ε_vec ∈ (0, 1]^{m+1}`. -/
theorem norm_bumpConvTube4D_le (E : OS1975SchwingerSystem4D) (m : ℕ) :
    ∃ (C : ℝ) (P Q : ℕ), 0 ≤ C ∧
      ∀ {ε_vec : Fin (m + 1) → ℝ} (hε_vec : ∀ k, 0 < ε_vec k), (∀ k, ε_vec k ≤ 1) →
        ∀ {w : Fin m → ℂ} (_hw : w ∈ RightPolytube (Fin m)) (y : Fin m → Fin 3 → ℝ)
          {δ : ℝ} (_hδ : 0 < δ), (∀ j, δ ≤ (w j).re) →
          ‖bumpConvTube4D E m ε_vec hε_vec w y‖ ≤
            C * (3 + ‖w‖ + ‖y‖) ^ P * (1 + (min δ 1)⁻¹) ^ Q := by
  obtain ⟨C_tub, P_tub, Q_tub, hCtub_nn, htub_bd⟩ :=
    tubeLaplace_poly_growth (osWightmanDiff4D_forwardConeSupport E m)
  refine ⟨C_tub, P_tub, Q_tub, hCtub_nn, fun {ε_vec} hε_vec hε1 {w} hw y {δ} hδ hwδ => ?_⟩
  let B : ℝ := C_tub * (3 + ‖w‖ + ‖y‖) ^ P_tub * (1 + (min δ 1)⁻¹) ^ Q_tub
  have hB_nn : 0 ≤ B := by positivity
  let bR (u : Fin (m + 1) → Momentum) : ℝ := ∏ k : Fin (m + 1), ∏ μ : Fin 4, gevreyScaled1D (ε_vec k) (u k μ)
  have hbR_int : Integrable bR volume := by
    rw [volume_pi]
    refine Integrable.fintype_prod (f := fun k (v : Momentum) => ∏ μ : Fin 4, gevreyScaled1D (ε_vec k) (v μ)) fun k => ?_
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun (_ : Fin 4) (t : ℝ) => gevreyScaled1D (ε_vec k) t) fun _ =>
      integrable_gevreyScaled1D (hε_vec k)
  have hbR_eq : ∫ u, bR u = 1 := by
    have hC := integral_prod_gevreyBump4D ε_vec hε_vec
    have hcoe : (∫ u : Fin (m + 1) → Momentum, (∏ k : Fin (m + 1), gevreyBump4D (ε_vec k) (hε_vec k) (u k))) =
        ((∫ u : Fin (m + 1) → Momentum, bR u : ℝ) : ℂ) := by
      change _ = Complex.ofRealCLM (∫ u : Fin (m + 1) → Momentum, bR u)
      rw [← Complex.ofRealCLM.integral_comp_comm hbR_int]
      exact integral_congr_ae (ae_of_all _ fun u => by
        dsimp only [bR, Complex.ofRealCLM_apply]; push_cast
        exact Finset.prod_congr rfl fun k _ => gevreyBump4D_apply (hε_vec k) (u k))
    exact Complex.ofReal_injective (hcoe.symm.trans hC)
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hbR_int.mul_const B)
    (ae_of_all _ fun u => ?_)).trans_eq ?_
  · dsimp only
    by_cases hu : u ∈ bumpSupportBox ε_vec
    · have hnorm_b : ‖∏ k : Fin (m + 1), gevreyBump4D (ε_vec k) (hε_vec k) (u k)‖ = bR u := by
        obtain ⟨r, hr_nn, hr_eq⟩ := prod_gevreyBump4D_eq_ofReal_nonneg ε_vec hε_vec u
        have hrb : r = bR u := by
          apply Complex.ofReal_injective; rw [← hr_eq]
          dsimp only [bR]; push_cast; exact Finset.prod_congr rfl fun k _ => gevreyBump4D_apply (hε_vec k) (u k)
        rw [hr_eq, hrb, Complex.norm_real, Real.norm_of_nonneg (hrb ▸ hr_nn)]
      rw [norm_mul, hnorm_b]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun k _ => Finset.prod_nonneg fun _ _ => gevreyScaled1D_nonneg (hε_vec k) _)
      let w' : Fin m → ℂ := fun j => w j + (((ε_vec j.castSucc + ε_vec j.succ) / 2 + (u j.succ 0 - u j.castSucc 0) : ℝ) : ℂ)
      let y' : Fin m → Fin 3 → ℝ := fun j a => y j a + (u j.succ a.succ - u j.castSucc a.succ)
      have hw'_re (j : Fin m) : δ ≤ (w' j).re := by
        have hre : (w' j).re = (w j).re + ((ε_vec j.castSucc + ε_vec j.succ) / 2 + (u j.succ 0 - u j.castSucc 0)) := by simp [w']
        rw [hre]; linarith [hwδ j, bumpShift_nonneg hu j]
      have hz := wickOfRightPolytube_mem_forwardTube (fun j => lt_of_lt_of_le hδ (hw'_re j)) y'
      have h1 := htub_bd _ hz
      have hnz : 1 + ‖wickOfRightPolytube m w' y'‖ ≤ 3 + ‖w‖ + ‖y‖ := by
        have hle : ‖wickOfRightPolytube m w' y'‖ ≤ 2 + ‖w‖ + ‖y‖ :=
          (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k =>
            (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun μ => by
              have hu1 : ‖u k.castSucc‖ ≤ 1 / 2 := (hu k.castSucc).trans (by linarith [hε1 k.castSucc])
              have hu2 : ‖u k.succ‖ ≤ 1 / 2 := (hu k.succ).trans (by linarith [hε1 k.succ])
              refine Fin.cases ?_ (fun a => ?_) μ
              · change ‖I * w' k‖ ≤ 2 + ‖w‖ + ‖y‖
                rw [norm_mul, Complex.norm_I, one_mul]
                have hdiff : |(ε_vec k.castSucc + ε_vec k.succ) / 2 + (u k.succ 0 - u k.castSucc 0)| ≤ 2 := by
                  have ha1 : |u k.castSucc 0| ≤ 1 / 2 := (show |u k.castSucc 0| ≤ ‖u k.castSucc‖ by
                    simpa [Real.norm_eq_abs] using norm_le_pi_norm (u k.castSucc) 0).trans hu1
                  have ha2 : |u k.succ 0| ≤ 1 / 2 := (show |u k.succ 0| ≤ ‖u k.succ‖ by
                    simpa [Real.norm_eq_abs] using norm_le_pi_norm (u k.succ) 0).trans hu2
                  rw [abs_le]; constructor
                  · linarith [bumpShift_nonneg hu k]
                  · linarith [hε1 k.castSucc, hε1 k.succ, (abs_le.mp ha1).1, (abs_le.mp ha2).2]
                calc ‖w' k‖ ≤ ‖w k‖ + ‖(((ε_vec k.castSucc + ε_vec k.succ) / 2 + (u k.succ 0 - u k.castSucc 0) : ℝ) : ℂ)‖ :=
                      norm_add_le _ _
                  _ ≤ ‖w‖ + 2 := add_le_add (norm_le_pi_norm w k) (by rwa [Complex.norm_real, Real.norm_eq_abs])
                  _ ≤ 2 + ‖w‖ + ‖y‖ := by linarith [norm_nonneg y]
              · have hval : wickOfRightPolytube m w' y' k a.succ = (y' k a : ℂ) := by
                  fin_cases a <;> rfl
                rw [hval, Complex.norm_real, Real.norm_eq_abs]
                have ha1 : |u k.castSucc a.succ| ≤ 1 / 2 := (show |u k.castSucc a.succ| ≤ ‖u k.castSucc‖ by
                  simpa [Real.norm_eq_abs] using norm_le_pi_norm (u k.castSucc) a.succ).trans hu1
                have ha2 : |u k.succ a.succ| ≤ 1 / 2 := (show |u k.succ a.succ| ≤ ‖u k.succ‖ by
                  simpa [Real.norm_eq_abs] using norm_le_pi_norm (u k.succ) a.succ).trans hu2
                have hyk : |y k a| ≤ ‖y‖ := by
                  simpa [Real.norm_eq_abs] using (norm_le_pi_norm (y k) a).trans (norm_le_pi_norm y k)
                have htri : |y k a + (u k.succ a.succ - u k.castSucc a.succ)| ≤ |y k a| + |u k.succ a.succ| + |u k.castSucc a.succ| := by
                  calc _ ≤ |y k a| + |u k.succ a.succ - u k.castSucc a.succ| := abs_add_le _ _
                    _ ≤ |y k a| + (|u k.succ a.succ| + |u k.castSucc a.succ|) := by linarith [abs_sub (u k.succ a.succ) (u k.castSucc a.succ)]
                    _ = _ := by ring
                change |y k a + (u k.succ a.succ - u k.castSucc a.succ)| ≤ 2 + ‖w‖ + ‖y‖
                linarith [norm_nonneg w]
        linarith
      have hmargin : min δ 1 ≤ configConeMargin (wickOfRightPolytube m w' y') := by
        unfold configConeMargin; split_ifs with hm
        · exact min_le_right δ 1
        · refine Finset.le_inf' _ _ fun k _ => ?_
          have him : imVec (wickOfRightPolytube m w' y' k) = ![(w' k).re, 0, 0, 0] := by
            ext μ; fin_cases μ <;> simp [imVec, wickOfRightPolytube]
          unfold coneMargin; rw [him]; simp; exact Or.inl (hw'_re k)
      have hcm_inv_nn : 0 ≤ (configConeMargin (wickOfRightPolytube m w' y'))⁻¹ :=
        inv_nonneg.mpr ((lt_min hδ zero_lt_one).le.trans hmargin)
      have hinv := inv_anti₀ (lt_min hδ zero_lt_one) hmargin
      exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnz P_tub) hCtub_nn)
        (pow_le_pow_left₀ (by linarith) (by linarith) Q_tub) (pow_nonneg (by linarith) Q_tub) (by positivity))
    · rw [prod_gevreyBump4D_eq_zero_of_notMem hε_vec hu, zero_mul, norm_zero]
      exact mul_nonneg (Finset.prod_nonneg fun k _ => Finset.prod_nonneg fun _ _ => gevreyScaled1D_nonneg (hε_vec k) _) hB_nn
  · rw [integral_mul_const, hbR_eq, one_mul]

/-- Pointwise convergence of `bumpConvTube4D` to `tubeLaplace` as all bump widths tend to `0⁺`. -/
theorem tendsto_bumpConvTube4D (E : OS1975SchwingerSystem4D) (m : ℕ)
    {w : Fin m → ℂ} (hw : w ∈ RightPolytube (Fin m)) (y : Fin m → Fin 3 → ℝ)
    {α : Type*} {l : Filter α} {ε_vec : α → Fin (m + 1) → ℝ}
    (hε_vec : ∀ a k, 0 < ε_vec a k) (hlim : Tendsto ε_vec l (𝓝 0)) :
    Tendsto (fun a => bumpConvTube4D E m (ε_vec a) (hε_vec a) w y)
      l (𝓝 (tubeLaplace m (osWightmanDiff4D E m) (wickOfRightPolytube m w y))) := by
  have hT_cont : ContinuousAt (tubeLaplace m (osWightmanDiff4D E m)) (wickOfRightPolytube m w y) :=
    (differentiableOn_tubeLaplace m (osWightmanDiff4D E m)).continuousOn.continuousAt
      ((isOpen_forwardTube m).mem_nhds (wickOfRightPolytube_mem_forwardTube hw y))
  rw [Metric.tendsto_nhds]
  intro r hr
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hT_cont (r / 2) (half_pos hr)
  have hev : ∀ᶠ a in l, ‖ε_vec a‖ < η / 2 := by
    have h0 : Tendsto (fun a => ‖ε_vec a‖) l (𝓝 0) := by
      simpa using hlim.norm
    exact (tendsto_order.mp h0).2 (η / 2) (half_pos hη_pos)
  filter_upwards [hev] with a ha
  rw [dist_eq_norm]
  have hsub : bumpConvTube4D E m (ε_vec a) (hε_vec a) w y -
      tubeLaplace m (osWightmanDiff4D E m) (wickOfRightPolytube m w y) =
      ∫ u : Fin (m + 1) → Momentum,
        (∏ k : Fin (m + 1), gevreyBump4D (ε_vec a k) (hε_vec a k) (u k)) *
          (tubeLaplace m (osWightmanDiff4D E m)
            (wickOfRightPolytube m
              (fun j => w j + (((ε_vec a j.castSucc + ε_vec a j.succ) / 2 + (u j.succ 0 - u j.castSucc 0) : ℝ) : ℂ))
              (fun j b => y j b + (u j.succ b.succ - u j.castSucc b.succ))) -
           tubeLaplace m (osWightmanDiff4D E m) (wickOfRightPolytube m w y)) := by
    let K : Set (Fin (m + 1) → Momentum) := bumpSupportBox (ε_vec a)
    have hK_comp : IsCompact K := isCompact_bumpSupportBox (ε_vec a)
    have hK_meas : MeasurableSet K := hK_comp.measurableSet
    have hint1 : Integrable (fun u : Fin (m + 1) → Momentum =>
        (∏ k : Fin (m + 1), gevreyBump4D (ε_vec a k) (hε_vec a k) (u k)) *
          tubeLaplace m (osWightmanDiff4D E m)
            (wickOfRightPolytube m
              (fun j => w j + (((ε_vec a j.castSucc + ε_vec a j.succ) / 2 + (u j.succ 0 - u j.castSucc 0) : ℝ) : ℂ))
              (fun j b => y j b + (u j.succ b.succ - u j.castSucc b.succ)))) volume := by
      have hcont : ContinuousOn (fun u : Fin (m + 1) → Momentum =>
          (∏ k : Fin (m + 1), gevreyBump4D (ε_vec a k) (hε_vec a k) (u k)) *
            tubeLaplace m (osWightmanDiff4D E m)
              (wickOfRightPolytube m
                (fun j => w j + (((ε_vec a j.castSucc + ε_vec a j.succ) / 2 + (u j.succ 0 - u j.castSucc 0) : ℝ) : ℂ))
                (fun j b => y j b + (u j.succ b.succ - u j.castSucc b.succ)))) K := by
        refine (continuous_finsetProd _ fun k _ => (gevreyBump4D (ε_vec a k) (hε_vec a k)).continuous.comp (continuous_apply k)).continuousOn.mul ?_
        have hmap : Continuous fun u : Fin (m + 1) → Momentum =>
            wickOfRightPolytube m
              (fun j => w j + (((ε_vec a j.castSucc + ε_vec a j.succ) / 2 + (u j.succ 0 - u j.castSucc 0) : ℝ) : ℂ))
              (fun j b => y j b + (u j.succ b.succ - u j.castSucc b.succ)) := by
          have h1 : Continuous (fun u : Fin (m + 1) → Momentum =>
              ((fun j : Fin m => w j + (((ε_vec a j.castSucc + ε_vec a j.succ) / 2 + (u j.succ 0 - u j.castSucc 0) : ℝ) : ℂ)),
               (fun j (b : Fin 3) => y j b + (u j.succ b.succ - u j.castSucc b.succ)))) :=
            (continuous_pi fun j => by fun_prop).prodMk (continuous_pi fun j => continuous_pi fun b => by fun_prop)
          exact (continuous_wickOfRightPolytube m).comp h1
        exact (differentiableOn_tubeLaplace m (osWightmanDiff4D E m)).continuousOn.comp hmap.continuousOn fun u hu =>
          wickOfRightPolytube_mem_forwardTube (fun j => by simp; linarith [hw j, bumpShift_nonneg hu j]) _
      obtain ⟨B1, hB1⟩ := hK_comp.exists_bound_of_continuousOn hcont
      have hind : (fun u : Fin (m + 1) → Momentum =>
          (∏ k : Fin (m + 1), gevreyBump4D (ε_vec a k) (hε_vec a k) (u k)) *
            tubeLaplace m (osWightmanDiff4D E m)
              (wickOfRightPolytube m
                (fun j => w j + (((ε_vec a j.castSucc + ε_vec a j.succ) / 2 + (u j.succ 0 - u j.castSucc 0) : ℝ) : ℂ))
                (fun j b => y j b + (u j.succ b.succ - u j.castSucc b.succ)))) = K.indicator _ := funext fun u => by
        by_cases hu : u ∈ K
        · rw [Set.indicator_of_mem hu]
        · rw [Set.indicator_of_notMem hu, prod_gevreyBump4D_eq_zero_of_notMem (hε_vec a) hu, zero_mul]
      exact ((integrableOn_const (C := max B1 0) (hs := hK_comp.measure_lt_top.ne)).integrable_indicator hK_meas).mono'
        (by rw [hind]; exact (aestronglyMeasurable_indicator_iff hK_meas).mpr (hcont.aestronglyMeasurable hK_meas))
        (ae_of_all _ fun u => by
          by_cases hu : u ∈ K
          · rw [Set.indicator_of_mem hu]; exact (hB1 u hu).trans (le_max_left B1 0)
          · rw [Set.indicator_of_notMem hu, prod_gevreyBump4D_eq_zero_of_notMem (hε_vec a) hu, zero_mul, norm_zero])
    have hint2 : Integrable (fun u : Fin (m + 1) → Momentum =>
        (∏ k : Fin (m + 1), gevreyBump4D (ε_vec a k) (hε_vec a k) (u k)) *
          tubeLaplace m (osWightmanDiff4D E m) (wickOfRightPolytube m w y)) volume := by
      refine Integrable.mul_const ?_ _
      rw [volume_pi]
      refine Integrable.fintype_prod (f := fun k (v : Momentum) => gevreyBump4D (ε_vec a k) (hε_vec a k) v) fun k => ?_
      exact (gevreyBump4D (ε_vec a k) (hε_vec a k)).integrable
    have h2 : (∫ u : Fin (m + 1) → Momentum,
        (∏ k : Fin (m + 1), gevreyBump4D (ε_vec a k) (hε_vec a k) (u k)) *
          tubeLaplace m (osWightmanDiff4D E m) (wickOfRightPolytube m w y)) =
        tubeLaplace m (osWightmanDiff4D E m) (wickOfRightPolytube m w y) := by
      rw [integral_mul_const, integral_prod_gevreyBump4D, one_mul]
    unfold bumpConvTube4D
    conv_lhs => rw [← h2]
    rw [← integral_sub hint1 hint2]
    exact integral_congr_ae (ae_of_all _ fun _ => by ring)
  rw [hsub]
  let bR (u : Fin (m + 1) → Momentum) : ℝ := ∏ k : Fin (m + 1), ∏ μ : Fin 4, gevreyScaled1D (ε_vec a k) (u k μ)
  have hbR_int : Integrable bR volume := by
    rw [volume_pi]
    refine Integrable.fintype_prod (f := fun k (v : Momentum) => ∏ μ : Fin 4, gevreyScaled1D (ε_vec a k) (v μ)) fun k => ?_
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun (_ : Fin 4) (t : ℝ) => gevreyScaled1D (ε_vec a k) t) fun _ =>
      integrable_gevreyScaled1D (hε_vec a k)
  have hbR_eq : ∫ u, bR u = 1 := by
    have hC := integral_prod_gevreyBump4D (ε_vec a) (hε_vec a)
    have hcoe : (∫ u : Fin (m + 1) → Momentum, (∏ k : Fin (m + 1), gevreyBump4D (ε_vec a k) (hε_vec a k) (u k))) =
        ((∫ u : Fin (m + 1) → Momentum, bR u : ℝ) : ℂ) := by
      change _ = Complex.ofRealCLM (∫ u : Fin (m + 1) → Momentum, bR u)
      rw [← Complex.ofRealCLM.integral_comp_comm hbR_int]
      exact integral_congr_ae (ae_of_all _ fun u => by
        dsimp only [bR, Complex.ofRealCLM_apply]; push_cast
        exact Finset.prod_congr rfl fun k _ => gevreyBump4D_apply (hε_vec a k) (u k))
    exact Complex.ofReal_injective (hcoe.symm.trans hC)
  have hle : ‖∫ u : Fin (m + 1) → Momentum,
      (∏ k : Fin (m + 1), gevreyBump4D (ε_vec a k) (hε_vec a k) (u k)) *
        (tubeLaplace m (osWightmanDiff4D E m)
          (wickOfRightPolytube m
            (fun j => w j + (((ε_vec a j.castSucc + ε_vec a j.succ) / 2 + (u j.succ 0 - u j.castSucc 0) : ℝ) : ℂ))
            (fun j b => y j b + (u j.succ b.succ - u j.castSucc b.succ))) -
         tubeLaplace m (osWightmanDiff4D E m) (wickOfRightPolytube m w y))‖ ≤ r / 2 := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hbR_int.mul_const (r / 2))
      (ae_of_all _ fun u => ?_)).trans_eq (by rw [integral_mul_const, hbR_eq, one_mul])
    dsimp only
    by_cases hu : u ∈ bumpSupportBox (ε_vec a)
    · have hnorm_b : ‖∏ k : Fin (m + 1), gevreyBump4D (ε_vec a k) (hε_vec a k) (u k)‖ = bR u := by
        obtain ⟨s, hs_nn, hs_eq⟩ := prod_gevreyBump4D_eq_ofReal_nonneg (ε_vec a) (hε_vec a) u
        have hsb : s = bR u := by
          apply Complex.ofReal_injective; rw [← hs_eq]
          dsimp only [bR]; push_cast; exact Finset.prod_congr rfl fun k _ => gevreyBump4D_apply (hε_vec a k) (u k)
        rw [hs_eq, hsb, Complex.norm_real, Real.norm_of_nonneg (hsb ▸ hs_nn)]
      rw [norm_mul, hnorm_b]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun k _ => Finset.prod_nonneg fun _ _ => gevreyScaled1D_nonneg (hε_vec a k) _)
      have hdist : dist
          (wickOfRightPolytube m
            (fun j => w j + (((ε_vec a j.castSucc + ε_vec a j.succ) / 2 + (u j.succ 0 - u j.castSucc 0) : ℝ) : ℂ))
            (fun j b => y j b + (u j.succ b.succ - u j.castSucc b.succ)))
          (wickOfRightPolytube m w y) < η := by
        rw [dist_pi_lt_iff hη_pos]; intro j; rw [dist_pi_lt_iff hη_pos]; intro μ
        have he1 : ε_vec a j.castSucc < η / 2 := (le_abs_self _).trans_lt
          ((show |ε_vec a j.castSucc| ≤ ‖ε_vec a‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm (ε_vec a) j.castSucc).trans_lt ha)
        have he2 : ε_vec a j.succ < η / 2 := (le_abs_self _).trans_lt
          ((show |ε_vec a j.succ| ≤ ‖ε_vec a‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm (ε_vec a) j.succ).trans_lt ha)
        have hu1 : ‖u j.castSucc‖ < η / 4 := (hu j.castSucc).trans_lt (by linarith)
        have hu2 : ‖u j.succ‖ < η / 4 := (hu j.succ).trans_lt (by linarith)
        rw [dist_eq_norm]
        refine Fin.cases ?_ (fun b => ?_) μ
        · have hsub0 : wickOfRightPolytube m
              (fun j => w j + (((ε_vec a j.castSucc + ε_vec a j.succ) / 2 + (u j.succ 0 - u j.castSucc 0) : ℝ) : ℂ))
              (fun j b => y j b + (u j.succ b.succ - u j.castSucc b.succ)) j 0 - wickOfRightPolytube m w y j 0 =
              I * (((ε_vec a j.castSucc + ε_vec a j.succ) / 2 + (u j.succ 0 - u j.castSucc 0) : ℝ) : ℂ) := by
            simp [wickOfRightPolytube]; ring
          rw [hsub0, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          have ha1 : |u j.castSucc 0| < η / 4 := (show |u j.castSucc 0| ≤ ‖u j.castSucc‖ by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (u j.castSucc) 0).trans_lt hu1
          have ha2 : |u j.succ 0| < η / 4 := (show |u j.succ 0| ≤ ‖u j.succ‖ by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (u j.succ) 0).trans_lt hu2
          rw [abs_lt]; constructor
          · linarith [bumpShift_nonneg hu j]
          · linarith [(abs_lt.mp ha1).1, (abs_lt.mp ha2).2]
        · have hsubμ : wickOfRightPolytube m
              (fun j => w j + (((ε_vec a j.castSucc + ε_vec a j.succ) / 2 + (u j.succ 0 - u j.castSucc 0) : ℝ) : ℂ))
              (fun j b => y j b + (u j.succ b.succ - u j.castSucc b.succ)) j b.succ - wickOfRightPolytube m w y j b.succ =
              ((u j.succ b.succ - u j.castSucc b.succ : ℝ) : ℂ) := by
            fin_cases b <;> simp [wickOfRightPolytube]
          rw [hsubμ, Complex.norm_real, Real.norm_eq_abs]
          have ha1 : |u j.castSucc b.succ| < η / 4 := (show |u j.castSucc b.succ| ≤ ‖u j.castSucc‖ by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (u j.castSucc) b.succ).trans_lt hu1
          have ha2 : |u j.succ b.succ| < η / 4 := (show |u j.succ b.succ| ≤ ‖u j.succ‖ by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (u j.succ) b.succ).trans_lt hu2
          exact (abs_sub _ _).trans_lt (by linarith)
      have hdist_r := hη hdist
      rw [dist_eq_norm] at hdist_r
      exact hdist_r.le
    · rw [prod_gevreyBump4D_eq_zero_of_notMem (hε_vec a) hu, zero_mul, norm_zero]
      exact mul_nonneg (Finset.prod_nonneg fun k _ => Finset.prod_nonneg fun _ _ => gevreyScaled1D_nonneg (hε_vec a k) _) (half_pos hr).le
  linarith

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
