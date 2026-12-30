/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.WightmanPositivityInner

/-!
# Regularized Minkowski Smeared `ε → 0⁺` Convergence (`regTube` to `uncondTube`)

Defines `appendRevTest` and `minkRegDiff`, and proves `regTube_smear_tendsto_uncondTube`:
at any fixed Minkowski regulator `δ > 0` and any `g : Fin (k + 1) → TestFnR2`, the smeared
`regTube hm hlam k (1 / (n + 1))` integral converges to the smeared `uncondTube hm hlam k`
integral as `n → ∞`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory Filter Complex

noncomputable section

section WightmanSmearLimit

variable {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)

/-- Concatenation `(f_{a-1}, …, f_0, g_0, …, g_{b-1})` used in the Wightman positivity form. -/
def appendRevTest {a b : ℕ} (f : Fin a → TestFnR2) (g : Fin b → TestFnR2) : Fin (a + b) → TestFnR2 :=
  Fin.append (fun i => f (Fin.rev i)) g

/-- Regularized Minkowski difference tuple `ζ_j = (δ + i (t_{j+1} - t_j), x_{j+1} - x_j)`. -/
def minkRegDiff {k : ℕ} (δ : ℝ) (x : Fin (k + 1) → ℝ × ℝ) : Fin k → ℂ × ℂ :=
  fun j => (((δ : ℝ) : ℂ) + I * (((x j.succ).1 - (x j.castSucc).1 : ℝ) : ℂ),
    (((x j.succ).2 - (x j.castSucc).2 : ℝ) : ℂ))

lemma minkRegDiff_mem_forwardTube {k : ℕ} {δ : ℝ} (hδ : 0 < δ) (x : Fin (k + 1) → ℝ × ℝ) :
    minkRegDiff δ x ∈ ForwardTube2D k := fun j => by
  change |(((x j.succ).2 - (x j.castSucc).2 : ℝ) : ℂ).im| <
    (((δ : ℝ) : ℂ) + I * (((x j.succ).1 - (x j.castSucc).1 : ℝ) : ℂ)).re
  simp only [Complex.ofReal_im, abs_zero, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]
  exact hδ

lemma minkRegDiff_continuous {k : ℕ} (δ : ℝ) : Continuous (minkRegDiff (k := k) δ) :=
  continuous_pi fun j => by unfold minkRegDiff; fun_prop

/-- Smeared `ε → 0⁺` convergence of `regTube` to `uncondTube` at fixed Minkowski regulator `δ > 0`. -/
theorem regTube_smear_tendsto_uncondTube (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (g : Fin (k + 1) → TestFnR2) :
    Tendsto (fun n : ℕ =>
        let ε : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
        have hε : 0 < ε := by positivity
        ∫ x : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), ((g i).toFun (x i) : ℂ)) *
          regTube hm hlam k ε hε (minkRegDiff δ x))
      atTop
      (𝓝 (∫ x : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), ((g i).toFun (x i) : ℂ)) *
        uncondTube hm hlam k (minkRegDiff δ x))) := by
  let S : Set (Fin (k + 1) → ℝ × ℝ) := Set.univ.pi fun i => tsupport (g i).toFun
  have hS_comp : IsCompact S := isCompact_univ_pi fun i => (g i).hasCompactSupport
  let εSeq (n : ℕ) : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < εSeq n := by dsimp only [εSeq]; positivity
  have hε_le1 (n : ℕ) : εSeq n ≤ 1 := by
    dsimp only [εSeq]; exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  let K_in : Set ((Fin (k + 1) → ℝ × ℝ) × (Fin (k + 1) → ℝ × ℝ) × ℝ) :=
    S ×ˢ (Set.univ.pi fun _ : Fin (k + 1) => Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) ×ˢ Set.Icc (0 : ℝ) 1
  let Φ_sh : (Fin (k + 1) → ℝ × ℝ) × (Fin (k + 1) → ℝ × ℝ) × ℝ → (Fin k → ℂ × ℂ) := fun p =>
    regTubeShift p.2.2 (fun i => (p.2.2 * (p.2.1 i).1, p.2.2 * (p.2.1 i).2)) (minkRegDiff δ p.1)
  have hΦ_cont : Continuous Φ_sh := continuous_pi fun j => by unfold Φ_sh regTubeShift minkRegDiff; fun_prop
  have hK_in_comp : IsCompact K_in :=
    hS_comp.prod ((isCompact_univ_pi fun _ => isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
  have hΦ_mem : ∀ p ∈ K_in, Φ_sh p ∈ ForwardTube2D k := fun p hp =>
    regTubeShift_mem_forwardTube (fun i => by
      change |p.2.2 * (p.2.1 i).1| ≤ p.2.2 / 2
      rw [abs_mul, abs_of_nonneg hp.2.2.1]
      nlinarith [abs_le.mpr (hp.2.1 i (Set.mem_univ i)).1, hp.2.2.1]) (minkRegDiff_mem_forwardTube hδ p.1)
  have hW_comp_cont : ContinuousOn (fun p => uncondTube hm hlam k (Φ_sh p)) K_in :=
    (uncondTube_differentiableOn hm hlam k).continuousOn.comp hΦ_cont.continuousOn hΦ_mem
  obtain ⟨M_K, hMK⟩ := hK_in_comp.exists_bound_of_continuousOn hW_comp_cont
  let M' : ℝ := max M_K 0
  have hbd_int : Integrable (fun y : Fin (k + 1) → ℝ × ℝ => (∏ i : Fin (k + 1), |(g i).toFun (y i)|) * M') volume :=
    (Integrable.fintype_prod fun i => (g i).continuous.abs.integrable_of_hasCompactSupport
      ((g i).hasCompactSupport.comp_left abs_zero)).mul_const M'
  refine tendsto_integral_of_dominated_convergence
    (bound := fun y => (∏ i : Fin (k + 1), |(g i).toFun (y i)|) * M')
    (fun n => by
      have hcont : Continuous (fun y : Fin (k + 1) → ℝ × ℝ =>
          (∏ i : Fin (k + 1), ((g i).toFun (y i) : ℂ)) * regTube hm hlam k (εSeq n) (hε_pos n) (minkRegDiff δ y)) :=
        (continuous_finsetProd Finset.univ fun i _ =>
          Complex.continuous_ofReal.comp ((g i).continuous.comp (continuous_apply i))).mul
        ((regTube_differentiableOn hm hlam k (hε_pos n) (hε_le1 n)).continuousOn.comp_continuous
          (minkRegDiff_continuous δ) fun y => minkRegDiff_mem_forwardTube hδ y)
      exact hcont.aestronglyMeasurable)
    hbd_int
    (fun n => ae_of_all _ fun y => by
      by_cases hy : y ∈ S
      · rw [norm_mul, norm_prod]
        have hpn : (∏ i : Fin (k + 1), ‖((g i).toFun (y i) : ℂ)‖) = ∏ i : Fin (k + 1), |(g i).toFun (y i)| :=
          Finset.prod_congr rfl fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs]
        rw [hpn, ← uncondTube_conv_eq_regTube hm hlam k (hε_pos n) (hε_le1 n) (minkRegDiff_mem_forwardTube hδ y)]
        refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _)
        have hdom_x : Integrable (fun x : Fin (k + 1) → ℝ × ℝ =>
            (∏ i : Fin (k + 1), (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i)) * M') volume :=
          (Integrable.fintype_prod fun _ => (gevreyScaledBump (εSeq n) (hε_pos n)).fn.integrable).mul_const M'
        calc ‖∫ x : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) : ℂ)) *
                uncondTube hm hlam k (regTubeShift (εSeq n) x (minkRegDiff δ y))‖
            ≤ ∫ x : Fin (k + 1) → ℝ × ℝ, ‖(∏ i : Fin (k + 1), ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) : ℂ)) *
                uncondTube hm hlam k (regTubeShift (εSeq n) x (minkRegDiff δ y))‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ x : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i)) * M' := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hdom_x (ae_of_all _ fun x => ?_)
              dsimp only
              by_cases hx : ∀ i : Fin (k + 1), (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) ≠ 0
              · rw [norm_mul, norm_prod]
                have hpx : (∏ i : Fin (k + 1), ‖((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) : ℂ)‖) =
                    ∏ i : Fin (k + 1), (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) :=
                  Finset.prod_congr rfl fun i _ => by
                    rw [Complex.norm_real, Real.norm_of_nonneg (gevreyScaledBump_nonneg (hε_pos n) (x i))]
                rw [hpx]
                refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => gevreyScaledBump_nonneg (hε_pos n) (x i))
                let z : Fin (k + 1) → ℝ × ℝ := fun i => ((εSeq n)⁻¹ * (x i).1, (εSeq n)⁻¹ * (x i).2)
                have hz_mem : z ∈ Set.univ.pi (fun _ : Fin (k + 1) =>
                    Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) := fun i _ => by
                  have habs := gevreyScaledBump_abs_le_half (hε_pos n) (hx i)
                  exact ⟨abs_le.mp (by rw [abs_mul, abs_of_pos (inv_pos.mpr (hε_pos n)), inv_mul_le_iff₀ (hε_pos n)]; linarith [habs.1]),
                    abs_le.mp (by rw [abs_mul, abs_of_pos (inv_pos.mpr (hε_pos n)), inv_mul_le_iff₀ (hε_pos n)]; linarith [habs.2])⟩
                have hΦ_eq : Φ_sh (y, z, εSeq n) = regTubeShift (εSeq n) x (minkRegDiff δ y) := by
                  funext j; dsimp only [Φ_sh, regTubeShift, z]
                  have hc (r : ℝ) : εSeq n * ((εSeq n)⁻¹ * r) = r := mul_inv_cancel_left₀ (hε_pos n).ne' r
                  simp only [hc]
                rw [← hΦ_eq]
                exact (hMK (y, z, εSeq n) ⟨hy, hz_mem, (hε_pos n).le, hε_le1 n⟩).trans (le_max_left _ _)
              · push Not at hx; rcases hx with ⟨i, hi⟩
                have h0c : (∏ j : Fin (k + 1), ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x j) : ℂ)) = 0 :=
                  Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
                have h0r : (∏ j : Fin (k + 1), (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x j)) = 0 :=
                  Finset.prod_eq_zero (Finset.mem_univ i) hi
                rw [h0c, h0r]; simp
          _ = M' := by
              rw [integral_mul_const]
              have hint1 : (∫ x : Fin (k + 1) → ℝ × ℝ, ∏ i : Fin (k + 1),
                  (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i)) = 1 := by
                change (∫ x : Fin (k + 1) → ℝ × ℝ, ∏ i : Fin (k + 1),
                  (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) ∂Measure.pi fun _ => volume) = 1
                rw [integral_fintype_prod_eq_prod fun (_ : Fin (k + 1)) (u : ℝ × ℝ) =>
                  (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun u]
                exact Finset.prod_eq_one fun _ _ => gevreyScaledBump_integral (hε_pos n)
              rw [hint1, one_mul]
      · have : ∃ i, y i ∉ tsupport (g i).toFun := by
          by_contra hall; push Not at hall; exact hy fun i _ => hall i
        rcases this with ⟨i, hi⟩
        have h0c : (∏ j : Fin (k + 1), ((g j).toFun (y j) : ℂ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by rw [image_eq_zero_of_notMem_tsupport hi, Complex.ofReal_zero])
        have h0r : (∏ j : Fin (k + 1), |(g j).toFun (y j)|) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by rw [image_eq_zero_of_notMem_tsupport hi, abs_zero])
        rw [h0c, h0r]; simp)
    (ae_of_all _ fun y => by
      refine tendsto_const_nhds.mul ?_
      rw [Metric.tendsto_atTop]; intro γ hγ
      have hcont_at : ContinuousAt (uncondTube hm hlam k) (minkRegDiff δ y) :=
        (uncondTube_differentiableOn hm hlam k).continuousOn.continuousAt
          ((isOpen_forwardTube2D k).mem_nhds (minkRegDiff_mem_forwardTube hδ y))
      obtain ⟨η, hη, hball_η⟩ := Metric.continuousAt_iff.mp hcont_at (γ / 2) (half_pos hγ)
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / η)
      refine ⟨N, fun n hn => ?_⟩
      rw [← uncondTube_conv_eq_regTube hm hlam k (hε_pos n) (hε_le1 n) (minkRegDiff_mem_forwardTube hδ y)]
      have hint1r : (∫ x : Fin (k + 1) → ℝ × ℝ, ∏ i : Fin (k + 1),
          (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i)) = 1 := by
        change (∫ x : Fin (k + 1) → ℝ × ℝ, ∏ i : Fin (k + 1),
          (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) ∂Measure.pi fun _ => volume) = 1
        rw [integral_fintype_prod_eq_prod fun (_ : Fin (k + 1)) (u : ℝ × ℝ) =>
          (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun u]
        exact Finset.prod_eq_one fun _ _ => gevreyScaledBump_integral (hε_pos n)
      have hint1 : (∫ x : Fin (k + 1) → ℝ × ℝ,
          (∏ i : Fin (k + 1), ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) : ℂ)) *
            uncondTube hm hlam k (minkRegDiff δ y)) = uncondTube hm hlam k (minkRegDiff δ y) := by
        rw [integral_mul_const]
        have h1 : (∫ x : Fin (k + 1) → ℝ × ℝ, ∏ i : Fin (k + 1),
            ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) : ℂ)) = 1 := by
          change (∫ x : Fin (k + 1) → ℝ × ℝ, ∏ i : Fin (k + 1),
            ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) : ℂ) ∂Measure.pi fun _ => volume) = 1
          rw [integral_fintype_prod_eq_prod fun (_ : Fin (k + 1)) (u : ℝ × ℝ) =>
            ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun u : ℂ)]
          refine Finset.prod_eq_one fun _ _ => ?_
          have hc : (∫ u : ℝ × ℝ, ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun u : ℂ)) =
              ((∫ u : ℝ × ℝ, (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun u : ℝ) : ℂ) :=
            Complex.ofRealCLM.integral_comp_comm (gevreyScaledBump (εSeq n) (hε_pos n)).fn.integrable
          rw [hc, gevreyScaledBump_integral (hε_pos n), Complex.ofReal_one]
        rw [h1, one_mul]
      have hsub_int : (∫ x : Fin (k + 1) → ℝ × ℝ,
            (∏ i : Fin (k + 1), ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) : ℂ)) *
              uncondTube hm hlam k (regTubeShift (εSeq n) x (minkRegDiff δ y))) -
            uncondTube hm hlam k (minkRegDiff δ y) =
          ∫ x : Fin (k + 1) → ℝ × ℝ,
            (∏ i : Fin (k + 1), ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) : ℂ)) *
              (uncondTube hm hlam k (regTubeShift (εSeq n) x (minkRegDiff δ y)) -
                uncondTube hm hlam k (minkRegDiff δ y)) := by
        conv_lhs => rw [← hint1]
        rw [← integral_sub]
        · exact integral_congr_ae (ae_of_all _ fun x => by ring)
        · let K_x : Set (Fin (k + 1) → ℝ × ℝ) :=
            Set.univ.pi fun _ => tsupport (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun
          have hK_x : IsCompact K_x := isCompact_univ_pi fun _ => (gevreyScaledBump (εSeq n) (hε_pos n)).fn.hasCompactSupport
          have hcont_x : ContinuousOn (fun x => (∏ i : Fin (k + 1), ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) : ℂ)) *
              uncondTube hm hlam k (regTubeShift (εSeq n) x (minkRegDiff δ y))) K_x :=
            (continuous_finsetProd Finset.univ fun i _ =>
              Complex.continuous_ofReal.comp ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.continuous.comp (continuous_apply i))).continuousOn.mul
            ((uncondTube_differentiableOn hm hlam k).continuousOn.comp
              ((regTubeShift_continuous (εSeq n)).comp (continuous_id.prodMk continuous_const)).continuousOn fun x hx =>
                regTubeShift_mem_forwardTube (fun i => by
                  have hsub : tsupport (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun ⊆
                      Set.Icc (-(εSeq n / 2)) (εSeq n / 2) ×ˢ Set.Icc (-(εSeq n / 2)) (εSeq n / 2) :=
                    closure_minimal (fun u hu => ⟨abs_le.mp (gevreyScaledBump_abs_le_half (hε_pos n) hu).1,
                      abs_le.mp (gevreyScaledBump_abs_le_half (hε_pos n) hu).2⟩) (isClosed_Icc.prod isClosed_Icc)
                  exact abs_le.mpr (hsub (hx i (Set.mem_univ i))).1) (minkRegDiff_mem_forwardTube hδ y))
          obtain ⟨B0, hB0⟩ := hK_x.exists_bound_of_continuousOn hcont_x
          have hion : IntegrableOn (fun x => (∏ i : Fin (k + 1), ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) : ℂ)) *
              uncondTube hm hlam k (regTubeShift (εSeq n) x (minkRegDiff δ y))) K_x volume :=
            (integrableOn_const (hs := hK_x.measure_lt_top.ne) (C := max B0 0)).mono'
              (hcont_x.aestronglyMeasurable hK_x.isClosed.measurableSet)
              ((ae_restrict_iff' hK_x.isClosed.measurableSet).mpr (ae_of_all _ fun x hx =>
                (hB0 x hx).trans (le_max_left _ _)))
          refine (hion.integrable_indicator hK_x.isClosed.measurableSet).congr (ae_of_all _ fun x => ?_)
          dsimp only; by_cases hx : x ∈ K_x
          · exact Set.indicator_of_mem hx _
          · rw [Set.indicator_of_notMem hx]
            have : ∃ i, x i ∉ tsupport (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun := by
              by_contra hall; push Not at hall; exact hx fun i _ => hall i
            rcases this with ⟨i, hi⟩
            rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [image_eq_zero_of_notMem_tsupport hi, Complex.ofReal_zero]), zero_mul]
        · exact (Integrable.fintype_prod fun _ =>
            Complex.ofRealCLM.integrable_comp (gevreyScaledBump (εSeq n) (hε_pos n)).fn.integrable).mul_const _
      rw [dist_eq_norm, hsub_int]
      have h2ε : 2 * εSeq n < η := by
        have h1 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have h2 : 2 / η < (n : ℝ) + 1 := by linarith
        have h3 := (div_lt_iff₀ hη).mp h2
        dsimp only [εSeq]; rw [mul_one_div, div_lt_iff₀ (by positivity)]; linarith
      have hdom_γ : Integrable (fun x : Fin (k + 1) → ℝ × ℝ =>
          (∏ i : Fin (k + 1), (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i)) * (γ / 2)) volume :=
        (Integrable.fintype_prod fun _ => (gevreyScaledBump (εSeq n) (hε_pos n)).fn.integrable).mul_const _
      have hbd_γ : ‖∫ x : Fin (k + 1) → ℝ × ℝ,
          (∏ i : Fin (k + 1), ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) : ℂ)) *
            (uncondTube hm hlam k (regTubeShift (εSeq n) x (minkRegDiff δ y)) -
              uncondTube hm hlam k (minkRegDiff δ y))‖ ≤ γ / 2 := by
        calc ‖∫ x : Fin (k + 1) → ℝ × ℝ, _‖
            ≤ ∫ x : Fin (k + 1) → ℝ × ℝ, ‖(∏ i : Fin (k + 1), ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) : ℂ)) *
                (uncondTube hm hlam k (regTubeShift (εSeq n) x (minkRegDiff δ y)) -
                  uncondTube hm hlam k (minkRegDiff δ y))‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ x : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i)) * (γ / 2) := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hdom_γ (ae_of_all _ fun x => ?_)
              dsimp only
              by_cases hx : ∀ i : Fin (k + 1), (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) ≠ 0
              · rw [norm_mul, norm_prod]
                have hpx : (∏ i : Fin (k + 1), ‖((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) : ℂ)‖) =
                    ∏ i : Fin (k + 1), (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) :=
                  Finset.prod_congr rfl fun i _ => by
                    rw [Complex.norm_real, Real.norm_of_nonneg (gevreyScaledBump_nonneg (hε_pos n) (x i))]
                rw [hpx]
                refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => gevreyScaledBump_nonneg (hε_pos n) (x i))
                have hdist : dist (regTubeShift (εSeq n) x (minkRegDiff δ y)) (minkRegDiff δ y) < η := by
                  rw [dist_pi_lt_iff hη]; intro j; rw [Prod.dist_eq, max_lt_iff]
                  have h1 := gevreyScaledBump_abs_le_half (hε_pos n) (hx j.succ)
                  have h2 := gevreyScaledBump_abs_le_half (hε_pos n) (hx j.castSucc)
                  constructor
                  · rw [dist_eq_norm]; simp only [regTubeShift, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
                    have hle : |εSeq n + (x j.succ).1 - (x j.castSucc).1| ≤ 2 * εSeq n :=
                      abs_le.mpr ⟨by linarith [(abs_le.mp h1.1).1, (abs_le.mp h2.1).2, hε_pos n],
                        by linarith [(abs_le.mp h1.1).2, (abs_le.mp h2.1).1]⟩
                    linarith
                  · rw [dist_eq_norm]; simp only [regTubeShift, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
                    have hle : |(x j.succ).2 - (x j.castSucc).2| ≤ εSeq n :=
                      abs_le.mpr ⟨by linarith [(abs_le.mp h1.2).1, (abs_le.mp h2.2).2],
                        by linarith [(abs_le.mp h1.2).2, (abs_le.mp h2.2).1]⟩
                    linarith [hε_pos n]
                have hbd := hball_η hdist; rw [dist_eq_norm] at hbd; exact hbd.le
              · push Not at hx; rcases hx with ⟨i, hi⟩
                have h0c : (∏ j : Fin (k + 1), ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x j) : ℂ)) = 0 :=
                  Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
                have h0r : (∏ j : Fin (k + 1), (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x j)) = 0 :=
                  Finset.prod_eq_zero (Finset.mem_univ i) hi
                rw [h0c, h0r]; simp
          _ = γ / 2 := by rw [integral_mul_const, hint1r, one_mul]
      linarith)

end WightmanSmearLimit

end

end SymmetryPhysics.QFT2D.Phi42D
