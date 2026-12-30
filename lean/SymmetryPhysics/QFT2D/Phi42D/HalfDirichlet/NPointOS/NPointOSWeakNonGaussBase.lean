/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.NPointOSFreeWick

/-!
# Connected 4-Point Vanishing Criterion and Time-Ordered Euclidean Reduction

Proves that if the connected 4-point Minkowski Wightman distribution `phi4R2HDWightman4Conn hm hlam`
vanishes identically on all `TestFnR2` tuples, then:
1. `uncondTube hm hlam 3 ζ = wickTube4 hm hlam ζ` identically on `ForwardTube2D 3`
   (`uncondTube_eq_wickTube4_of_conn4_zero`), via Jost-point evaluation (`wightman_eq_bhwExtend2D_of_jost_supp`),
   bump convergence (`tendsto_jost_bump_integral`), and `extendedTube2D_eqOn_of_jost`;
2. `u₄^{HD, ∞}(g) = 0` for every 4-tuple `g : Fin 4 → TestFnR2` whose supports admit a strict time
   ordering (`phi4R2HD_u4_eq_zero_of_timeOrdered_of_conn4_zero`).
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

section NPointOSWeakNonGaussBase

variable {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)

/-! ### 1. Direct Jost-Support Evaluation of `phi4R2HDWightman` -/

/-- Whenever all points in the product support of `g : Fin (k + 1) → TestFnR2` have Jost-point
Minkowski differences, `phi4R2HDWightman hm hlam (k + 1) g` equals the direct position-space
integral against `bhwExtend2D (uncondTube hm hlam k)`. -/
theorem wightman_eq_bhwExtend2D_of_jost_supp {k : ℕ} (g : Fin (k + 1) → TestFnR2)
    (hjost : ∀ x : Fin (k + 1) → ℝ × ℝ, (∀ i, x i ∈ tsupport (g i).toFun) →
      IsJostPoint2D k (fun l => ((x l.succ).1 - (x l.castSucc).1, (x l.succ).2 - (x l.castSucc).2))) :
    phi4R2HDWightman hm hlam (k + 1) g =
      ∫ x : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), ((g i).toFun (x i) : ℂ)) *
        bhwExtend2D (uncondTube hm hlam k) (fun l =>
          (I * (((x l.succ).1 - (x l.castSucc).1 : ℝ) : ℂ),
           (((x l.succ).2 - (x l.castSucc).2 : ℝ) : ℂ))) := by
  let R_rep := unconditionalDirHDNPointOSLaplaceRep hm hlam k
  let D := R_rep.data
  let W := uncondTube hm hlam k
  have hW_diff := uncondTube_differentiableOn hm hlam k
  have hW_so2 := uncondTube_so2_invariant hm hlam k
  have hBHW_diff := bhwExtend2D_differentiableOn hW_diff hW_so2
  let S : Set (Fin (k + 1) → ℝ × ℝ) := Set.univ.pi fun i => tsupport (g i).toFun
  have hS_comp : IsCompact S := isCompact_univ_pi fun i => (g i).hasCompactSupport
  let Φ : (Fin (k + 1) → ℝ × ℝ) × ℝ → (Fin k → ℂ × ℂ) := fun q l =>
    (((q.2 : ℝ) : ℂ) + I * (((q.1 l.succ).1 - (q.1 l.castSucc).1 : ℝ) : ℂ),
     (((q.1 l.succ).2 - (q.1 l.castSucc).2 : ℝ) : ℂ))
  have hΦ_cont : Continuous Φ := continuous_pi fun l => by dsimp only [Φ]; fun_prop
  have hU_open : IsOpen (Φ ⁻¹' ExtendedTube2D k) := (isOpen_extendedTube2D k).preimage hΦ_cont
  have hS0 : S ×ˢ ({(0 : ℝ)} : Set ℝ) ⊆ Φ ⁻¹' ExtendedTube2D k := by
    rintro ⟨x, ε⟩ ⟨hx, hε0⟩
    rw [Set.mem_singleton_iff] at hε0; subst hε0
    have hmem := jostPoint2D_mem_extendedTube2D (hjost x fun i => hx i (Set.mem_univ _))
    change Φ (x, 0) ∈ ExtendedTube2D k
    convert hmem using 1; funext l; ext <;> simp [Φ, jostToMink2D]
  obtain ⟨U, V, _, hV_op, hSU, h0V, hUV⟩ := generalized_tube_lemma hS_comp isCompact_singleton hU_open hS0
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV_op 0 (h0V (Set.mem_singleton 0))
  let ε₀ : ℝ := r / 2
  have hε₀ : 0 < ε₀ := half_pos hr
  have hSε : S ×ˢ Set.Icc 0 ε₀ ⊆ Φ ⁻¹' ExtendedTube2D k := fun ⟨x, ε⟩ ⟨hx, hε⟩ =>
    hUV ⟨hSU hx, hball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hε.1]
      have hle : ε ≤ ε₀ := hε.2; dsimp only [ε₀] at hle; linarith)⟩
  have hBHW_cont : ContinuousOn (fun q : (Fin (k + 1) → ℝ × ℝ) × ℝ => bhwExtend2D W (Φ q))
      (S ×ˢ Set.Icc 0 ε₀) := hBHW_diff.continuousOn.comp hΦ_cont.continuousOn fun q hq => hSε hq
  obtain ⟨M, hM⟩ := (hS_comp.prod isCompact_Icc).exists_bound_of_continuousOn hBHW_cont
  let M' : ℝ := max M 0
  obtain ⟨N, hN⟩ := exists_nat_gt ε₀⁻¹
  let εSeq (n : ℕ) : ℝ := 1 / (((n + N : ℕ) : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < εSeq n := by dsimp only [εSeq]; positivity
  have hε_le (n : ℕ) : εSeq n ≤ ε₀ := by
    dsimp only [εSeq]
    have h1 : ε₀⁻¹ < (((n + N : ℕ) : ℝ) + 1) := by
      have : (N : ℝ) ≤ ((n + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N n
      linarith
    rw [one_div, ← inv_inv ε₀]; exact (inv_le_inv₀ (by positivity) (inv_pos.mpr hε₀)).mpr h1.le
  have hε_zero : Tendsto εSeq atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat N)
  -- LHS limit via `dirHDTemperedWightman_boundary_value` along `n ↦ n + N`
  have hlim_lhs : Tendsto (fun n : ℕ =>
      ∫ x : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), ((g i).toFun (x i) : ℂ)) *
        bhwExtend2D W (Φ (x, εSeq n)))
      atTop (𝓝 (phi4R2HDWightman hm hlam (k + 1) g)) := by
    have hbv := (dirHDTemperedWightman_boundary_value D g).comp (tendsto_add_atTop_nat N)
    refine hbv.congr fun n => ?_
    dsimp only [Function.comp_apply]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hft : Φ (x, εSeq n) ∈ ForwardTube2D k := fun l => by
      change |(((x l.succ).2 - (x l.castSucc).2 : ℝ) : ℂ).im| <
        (((εSeq n : ℝ) : ℂ) + I * (((x l.succ).1 - (x l.castSucc).1 : ℝ) : ℂ)).re
      simp only [Complex.ofReal_im, abs_zero, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]; exact hε_pos n
    dsimp only; congr 1
    rw [bhwExtend2D_eq_on_tube hW_diff hW_so2 hft]
    exact unconditionalDirHDNPointOSLaplaceRep_tube_eq hm hlam k hft
  -- RHS limit via DCT on `S × [0, ε₀]`
  have hdom : Integrable (fun x : Fin (k + 1) → ℝ × ℝ => M' * ∏ i : Fin (k + 1), |(g i).toFun (x i)|) := by
    refine Integrable.const_mul ?_ M'
    rw [show (volume : Measure (Fin (k + 1) → ℝ × ℝ)) = Measure.pi (fun _ => volume) from rfl]
    exact Integrable.fintype_prod fun i => (g i).integrable.abs
  have hlim_rhs : Tendsto (fun n : ℕ =>
      ∫ x : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), ((g i).toFun (x i) : ℂ)) *
        bhwExtend2D W (Φ (x, εSeq n)))
      atTop (𝓝 (∫ x : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), ((g i).toFun (x i) : ℂ)) *
        bhwExtend2D W (Φ (x, 0)))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => M' * ∏ i : Fin (k + 1), |(g i).toFun (x i)|)
      (fun n => ?_) hdom (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · have hcont_n : Continuous (fun x : Fin (k + 1) → ℝ × ℝ =>
          (∏ i : Fin (k + 1), ((g i).toFun (x i) : ℂ)) * bhwExtend2D W (Φ (x, εSeq n))) :=
        (continuous_finsetProd _ fun i _ =>
          Complex.continuous_ofReal.comp ((g i).continuous.comp (continuous_apply i))).mul
          (continuous_iff_continuousAt.mpr fun x =>
            (hBHW_diff.continuousOn.continuousAt ((isOpen_extendedTube2D k).mem_nhds
              (forwardTube2D_subset_extendedTube2D k fun l => by
                change |(((x l.succ).2 - (x l.castSucc).2 : ℝ) : ℂ).im| <
                  (((εSeq n : ℝ) : ℂ) + I * (((x l.succ).1 - (x l.castSucc).1 : ℝ) : ℂ)).re
                simp only [Complex.ofReal_im, abs_zero, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
                  Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]; exact hε_pos n))).comp
              (hΦ_cont.comp (continuous_id.prodMk continuous_const)).continuousAt)
      exact hcont_n.aestronglyMeasurable
    · by_cases hx : x ∈ S
      · rw [norm_mul, norm_prod]
        have hnp : (∏ i : Fin (k + 1), ‖((g i).toFun (x i) : ℂ)‖) = ∏ i : Fin (k + 1), |(g i).toFun (x i)| :=
          Finset.prod_congr rfl fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs]
        rw [hnp, mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((hM (x, εSeq n) ⟨hx, (hε_pos n).le, hε_le n⟩).trans (le_max_left M 0))
          (Finset.prod_nonneg fun i _ => abs_nonneg _)
      · have hnot : ¬ ∀ i : Fin (k + 1), x i ∈ tsupport (g i).toFun := fun h => hx fun i _ => h i
        push Not at hnot; rcases hnot with ⟨i, hi⟩
        have h0 : (∏ r : Fin (k + 1), ((g r).toFun (x r) : ℂ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i)
            (by rw [image_eq_zero_of_notMem_tsupport hi, Complex.ofReal_zero])
        rw [h0, zero_mul, norm_zero]
        exact mul_nonneg (le_max_right M 0) (Finset.prod_nonneg fun r _ => abs_nonneg _)
    · by_cases hx : x ∈ S
      · have hcat : ContinuousAt (fun q : (Fin (k + 1) → ℝ × ℝ) × ℝ => bhwExtend2D W (Φ q)) (x, 0) :=
          (hBHW_diff.continuousOn.continuousAt ((isOpen_extendedTube2D k).mem_nhds
            (hS0 ⟨hx, Set.mem_singleton 0⟩))).comp hΦ_cont.continuousAt
        exact tendsto_const_nhds.mul (hcat.tendsto.comp (tendsto_const_nhds.prodMk_nhds hε_zero))
      · have hnot : ¬ ∀ i : Fin (k + 1), x i ∈ tsupport (g i).toFun := fun h => hx fun i _ => h i
        push Not at hnot; rcases hnot with ⟨i, hi⟩
        have h0 : (∏ r : Fin (k + 1), ((g r).toFun (x r) : ℂ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i)
            (by rw [image_eq_zero_of_notMem_tsupport hi, Complex.ofReal_zero])
        simp [h0]
  have heq := tendsto_nhds_unique hlim_lhs hlim_rhs
  simpa only [Φ, Complex.ofReal_zero, zero_add] using heq

/-! ### 2. Shrinking-Bump Limit at Real Jost Points -/

private lemma tendsto_jost_bump_integral (F : (Fin 3 → ℂ × ℂ) → ℂ)
    (hFc : ContinuousOn F (ExtendedTube2D 3)) (ξ : Fin 3 → ℝ × ℝ) (hξ : IsJostPoint2D 3 ξ) :
    Tendsto (fun n : ℕ =>
      let ε : ℝ := 1 / ((n : ℝ) + 1); have hε : 0 < ε := by positivity
      ∫ x : Fin 4 → ℝ × ℝ,
        (∏ i : Fin 4, (((gevreyScaledBump ε hε).fn.translate
          (cumEuclidPt (fun l => (ξ l).1) (fun l => (ξ l).2) i)).toFun (x i) : ℂ)) *
          F (fun l => (I * (((x l.succ).1 - (x l.castSucc).1 : ℝ) : ℂ),
            (((x l.succ).2 - (x l.castSucc).2 : ℝ) : ℂ))))
      atTop (𝓝 (F (jostToMink2D ξ))) := by
  let c (i : Fin 4) : ℝ × ℝ := cumEuclidPt (fun l => (ξ l).1) (fun l => (ξ l).2) i
  have hc_diff (l : Fin 3) : c l.succ - c l.castSucc = ξ l := by
    ext; · exact (cumEuclidPt_diff _ _ l).1
    · exact (cumEuclidPt_diff _ _ l).2
  have hopen : IsOpen (ExtendedTube2D 3) := isOpen_extendedTube2D 3
  have hmem : jostToMink2D ξ ∈ ExtendedTube2D 3 := jostPoint2D_mem_extendedTube2D hξ
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hopen (jostToMink2D ξ) hmem
  rw [Metric.tendsto_atTop]
  intro η hη
  have hcat : ContinuousAt F (jostToMink2D ξ) := hFc.continuousAt (hopen.mem_nhds hmem)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.continuousAt_iff.mp hcat (η / 2) (half_pos hη)
  let r : ℝ := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 / r)
  refine ⟨N₁, fun n hn => ?_⟩
  dsimp only
  let ε : ℝ := 1 / ((n : ℝ) + 1); have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε_r : 2 * ε < r := by
    have h1 : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 := (div_lt_iff₀ hr).mp (lt_of_lt_of_le hN₁ h1)
    dsimp only [ε]; rw [mul_one_div, div_lt_iff₀ (by positivity)]; linarith
  let g (i : Fin 4) : TestFnR2 := (gevreyScaledBump ε hε).fn.translate (c i)
  let S : Set (Fin 4 → ℝ × ℝ) := Set.univ.pi fun i => tsupport (g i).toFun
  have hS_comp : IsCompact S := isCompact_univ_pi fun i => (g i).hasCompactSupport
  let ψ (x : Fin 4 → ℝ × ℝ) : Fin 3 → ℂ × ℂ := fun l =>
    (I * (((x l.succ).1 - (x l.castSucc).1 : ℝ) : ℂ), (((x l.succ).2 - (x l.castSucc).2 : ℝ) : ℂ))
  have hψ_cont : Continuous ψ := continuous_pi fun l => by dsimp only [ψ]; fun_prop
  have hsupp_dist (x : Fin 4 → ℝ × ℝ) (hx : x ∈ S) : dist (ψ x) (jostToMink2D ξ) < r := by
    have habs (i : Fin 4) : |(x i).1 - (c i).1| ≤ ε / 2 ∧ |(x i).2 - (c i).2| ≤ ε / 2 :=
      ⟨(closure_minimal (fun u hu => (gevreyScaledBump_abs_le_half hε hu).1)
          (isClosed_le (continuous_fst.sub continuous_const).abs continuous_const)) (hx i (Set.mem_univ _)),
       (closure_minimal (fun u hu => (gevreyScaledBump_abs_le_half hε hu).2)
          (isClosed_le (continuous_snd.sub continuous_const).abs continuous_const)) (hx i (Set.mem_univ _))⟩
    rw [dist_pi_lt_iff hr]; intro l; rw [Prod.dist_eq, max_lt_iff]
    have h1 : (x l.succ).1 - (x l.castSucc).1 - (ξ l).1 =
        ((x l.succ).1 - (c l.succ).1) - ((x l.castSucc).1 - (c l.castSucc).1) := by
      have := congr_arg Prod.fst (hc_diff l); dsimp only [Prod.fst_sub] at this; linarith
    have h2 : (x l.succ).2 - (x l.castSucc).2 - (ξ l).2 =
        ((x l.succ).2 - (c l.succ).2) - ((x l.castSucc).2 - (c l.castSucc).2) := by
      have := congr_arg Prod.snd (hc_diff l); dsimp only [Prod.snd_sub] at this; linarith
    constructor
    · rw [dist_eq_norm]; dsimp only [ψ, jostToMink2D]
      rw [show I * (((x l.succ).1 - (x l.castSucc).1 : ℝ) : ℂ) - I * ((ξ l).1 : ℂ) =
          I * (((x l.succ).1 - (x l.castSucc).1 - (ξ l).1 : ℝ) : ℂ) by push_cast; ring,
        norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, h1]
      linarith [abs_sub ((x l.succ).1 - (c l.succ).1) ((x l.castSucc).1 - (c l.castSucc).1),
        (habs l.succ).1, (habs l.castSucc).1]
    · rw [dist_eq_norm]; dsimp only [ψ, jostToMink2D]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, h2]
      linarith [abs_sub ((x l.succ).2 - (c l.succ).2) ((x l.castSucc).2 - (c l.castSucc).2),
        (habs l.succ).2, (habs l.castSucc).2]
  have hint_g_real (i : Fin 4) : ∫ u : ℝ × ℝ, (g i).toFun u = 1 := by
    have hpt : (fun u : ℝ × ℝ => (g i).toFun u) = fun u => (gevreyScaledBump ε hε).fn.toFun (u - c i) :=
      funext fun u => by simp [g, TestFnR2.translate_toFun, Prod.sub_def]
    rw [hpt, integral_sub_right_eq_self]
    exact gevreyScaledBump_integral hε
  have hint_g (i : Fin 4) : ∫ u : ℝ × ℝ, ((g i).toFun u : ℂ) = 1 := by
    change ∫ u : ℝ × ℝ, Complex.ofRealCLM ((g i).toFun u) = 1
    rw [Complex.ofRealCLM.integral_comp_comm (g i).integrable, hint_g_real i]; simp
  have hprod_one : ∫ x : Fin 4 → ℝ × ℝ, (∏ i : Fin 4, ((g i).toFun (x i) : ℂ)) = 1 := by
    rw [show (volume : Measure (Fin 4 → ℝ × ℝ)) = Measure.pi (fun _ => volume) from rfl,
      integral_fintype_prod_eq_prod (f := fun i u => ((g i).toFun u : ℂ))]
    exact Finset.prod_eq_one fun i _ => hint_g i
  have hprod_one_real : ∫ x : Fin 4 → ℝ × ℝ, (∏ i : Fin 4, (g i).toFun (x i)) = 1 := by
    rw [show (volume : Measure (Fin 4 → ℝ × ℝ)) = Measure.pi (fun _ => volume) from rfl,
      integral_fintype_prod_eq_prod (f := fun i u => (g i).toFun u)]
    exact Finset.prod_eq_one fun i _ => hint_g_real i
  have hint_p : Integrable (fun x : Fin 4 → ℝ × ℝ => (∏ i : Fin 4, ((g i).toFun (x i) : ℂ))) := by
    have hcs : HasCompactSupport (fun x : Fin 4 → ℝ × ℝ => (∏ i : Fin 4, ((g i).toFun (x i) : ℂ))) :=
      HasCompactSupport.of_support_subset_isCompact hS_comp fun x hx i _ => by
        by_contra hi; exact hx (Finset.prod_eq_zero (Finset.mem_univ i)
          (by rw [image_eq_zero_of_notMem_tsupport hi, Complex.ofReal_zero]))
    exact (continuous_finsetProd _ fun i _ =>
      Complex.continuous_ofReal.comp ((g i).continuous.comp (continuous_apply i))).integrable_of_hasCompactSupport hcs
  have hint_F : Integrable (fun x : Fin 4 → ℝ × ℝ => (∏ i : Fin 4, ((g i).toFun (x i) : ℂ)) * F (ψ x)) := by
    have hcont_S : ContinuousOn (fun x : Fin 4 → ℝ × ℝ => (∏ i : Fin 4, ((g i).toFun (x i) : ℂ)) * F (ψ x)) S :=
      (continuous_finsetProd _ fun i _ =>
        Complex.continuous_ofReal.comp ((g i).continuous.comp (continuous_apply i))).continuousOn.mul
        (hFc.comp hψ_cont.continuousOn fun x hx => hball₀ ((hsupp_dist x hx).trans_le (min_le_left _ _)))
    have hio : IntegrableOn (fun x : Fin 4 → ℝ × ℝ => (∏ i : Fin 4, ((g i).toFun (x i) : ℂ)) * F (ψ x)) S volume :=
      hcont_S.integrableOn_compact hS_comp
    rw [← integrable_indicator_iff hS_comp.measurableSet] at hio
    refine hio.congr (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ S
    · simp [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      have hnot : ¬ ∀ i : Fin 4, x i ∈ tsupport (g i).toFun := fun h => hx fun i _ => h i
      push Not at hnot; rcases hnot with ⟨i, hi⟩
      have h0 : (∏ r : Fin 4, ((g r).toFun (x r) : ℂ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [image_eq_zero_of_notMem_tsupport hi, Complex.ofReal_zero])
      dsimp only; rw [h0, zero_mul]
  have hsub : (∫ x : Fin 4 → ℝ × ℝ, (∏ i : Fin 4, ((g i).toFun (x i) : ℂ)) * F (ψ x)) - F (jostToMink2D ξ) =
      ∫ x : Fin 4 → ℝ × ℝ, (∏ i : Fin 4, ((g i).toFun (x i) : ℂ)) * (F (ψ x) - F (jostToMink2D ξ)) := by
    have hconst : (∫ x : Fin 4 → ℝ × ℝ, (∏ i : Fin 4, ((g i).toFun (x i) : ℂ)) * F (jostToMink2D ξ)) = F (jostToMink2D ξ) := by
      rw [integral_mul_const, hprod_one, one_mul]
    conv_lhs => rw [← hconst]
    rw [← integral_sub hint_F (hint_p.mul_const _)]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [dist_eq_norm]; change ‖(∫ x, (∏ i, ((g i).toFun (x i) : ℂ)) * F (ψ x)) - F (jostToMink2D ξ)‖ < η
  rw [hsub]
  have hg_nn (i : Fin 4) (u : ℝ × ℝ) : 0 ≤ (g i).toFun u := by
    dsimp only [g]; rw [TestFnR2.translate_toFun]; exact gevreyScaledBump_nonneg hε _
  have hbd_int : ‖∫ x : Fin 4 → ℝ × ℝ, (∏ i : Fin 4, ((g i).toFun (x i) : ℂ)) * (F (ψ x) - F (jostToMink2D ξ))‖ ≤
      ∫ x : Fin 4 → ℝ × ℝ, (∏ i : Fin 4, (g i).toFun (x i)) * (η / 2) := by
    refine norm_integral_le_of_norm_le ((hint_p.norm.congr (ae_of_all _ fun x => by
      dsimp only; rw [norm_prod]; exact Finset.prod_congr rfl fun i _ => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg_nn i _)])).mul_const (η / 2))
      (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ S
    · rw [norm_mul, norm_prod]
      have hnp : (∏ i : Fin 4, ‖((g i).toFun (x i) : ℂ)‖) = ∏ i : Fin 4, (g i).toFun (x i) :=
        Finset.prod_congr rfl fun i _ => by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg_nn i _)]
      rw [hnp]
      have hd := hball₁ ((hsupp_dist x hx).trans_le (min_le_right _ _))
      rw [dist_eq_norm] at hd
      exact mul_le_mul_of_nonneg_left hd.le (Finset.prod_nonneg fun i _ => hg_nn i _)
    · have hnot : ¬ ∀ i : Fin 4, x i ∈ tsupport (g i).toFun := fun h => hx fun i _ => h i
      push Not at hnot; rcases hnot with ⟨i, hi⟩
      have h0 : (∏ r : Fin 4, ((g r).toFun (x r) : ℂ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [image_eq_zero_of_notMem_tsupport hi, Complex.ofReal_zero])
      rw [h0, zero_mul, norm_zero]
      exact mul_nonneg (Finset.prod_nonneg fun r _ => hg_nn r _) (half_pos hη).le
  rw [integral_mul_const, hprod_one_real, one_mul] at hbd_int
  linarith

/-! ### 3. Connected 4-Point Vanishing Implies Tube-Level & Time-Ordered Wick Factorization -/

/-- If `phi4R2HDWightman4Conn hm hlam f = 0` for all `f : Fin 4 → TestFnR2`, then
`uncondTube hm hlam 3 ζ = wickTube4 hm hlam ζ` identically on `ForwardTube2D 3`. -/
theorem uncondTube_eq_wickTube4_of_conn4_zero
    (hzero : ∀ f : Fin 4 → TestFnR2, phi4R2HDWightman4Conn hm hlam f = 0) :
    ∀ ζ ∈ ForwardTube2D 3, uncondTube hm hlam 3 ζ = wickTube4 hm hlam ζ := by
  have hBHW3 := bhwExtend2D_differentiableOn (uncondTube_differentiableOn hm hlam 3)
    (uncondTube_so2_invariant hm hlam 3)
  have hBHWw := bhwExtend2D_differentiableOn (wickTube4_differentiableOn hm hlam)
    (wickTube4_so2_invariant hm hlam)
  have hBHW1 := bhwExtend2D_differentiableOn (uncondTube_differentiableOn hm hlam 1)
    (uncondTube_so2_invariant hm hlam 1)
  have hjost : ∀ ξ : Fin 3 → ℝ × ℝ, IsJostPoint2D 3 ξ →
      bhwExtend2D (uncondTube hm hlam 3) (jostToMink2D ξ) =
      bhwExtend2D (wickTube4 hm hlam) (jostToMink2D ξ) := by
    intro ξ hξ
    let c (i : Fin 4) : ℝ × ℝ := cumEuclidPt (fun l => (ξ l).1) (fun l => (ξ l).2) i
    have hc_diff (l : Fin 3) : c l.succ - c l.castSucc = ξ l := by
      ext; · exact (cumEuclidPt_diff _ _ l).1
      · exact (cumEuclidPt_diff _ _ l).2
    let M₀ : ℝ := Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ fun l : Fin 3 => (ξ l).2 - |(ξ l).1|
    have hM₀_pos : 0 < M₀ := (Finset.lt_inf'_iff _).mpr fun l _ => sub_pos.mpr (hξ l)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 / M₀)
    have hlim3 := tendsto_jost_bump_integral (bhwExtend2D (uncondTube hm hlam 3)) hBHW3.continuousOn ξ hξ
    have hlimw := tendsto_jost_bump_integral (bhwExtend2D (wickTube4 hm hlam)) hBHWw.continuousOn ξ hξ
    have hev : ∀ᶠ n : ℕ in atTop,
        (let ε : ℝ := 1 / ((n : ℝ) + 1); have hε : 0 < ε := by positivity
         ∫ x : Fin 4 → ℝ × ℝ,
           (∏ i : Fin 4, (((gevreyScaledBump ε hε).fn.translate (c i)).toFun (x i) : ℂ)) *
             bhwExtend2D (uncondTube hm hlam 3) (fun l =>
               (I * (((x l.succ).1 - (x l.castSucc).1 : ℝ) : ℂ),
                (((x l.succ).2 - (x l.castSucc).2 : ℝ) : ℂ)))) =
        (let ε : ℝ := 1 / ((n : ℝ) + 1); have hε : 0 < ε := by positivity
         ∫ x : Fin 4 → ℝ × ℝ,
           (∏ i : Fin 4, (((gevreyScaledBump ε hε).fn.translate (c i)).toFun (x i) : ℂ)) *
             bhwExtend2D (wickTube4 hm hlam) (fun l =>
               (I * (((x l.succ).1 - (x l.castSucc).1 : ℝ) : ℂ),
                (((x l.succ).2 - (x l.castSucc).2 : ℝ) : ℂ)))) := by
      refine eventually_atTop.mpr ⟨N₀, fun n hn => ?_⟩
      dsimp only
      let ε : ℝ := 1 / ((n : ℝ) + 1); have hε : 0 < ε := by dsimp only [ε]; positivity
      have hε_small : 4 * ε < M₀ := by
        have h1 : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have h2 := (div_lt_iff₀ hM₀_pos).mp (lt_of_lt_of_le hN₀ h1)
        dsimp only [ε]; rw [mul_one_div, div_lt_iff₀ (by positivity)]; linarith
      let g (i : Fin 4) : TestFnR2 := (gevreyScaledBump ε hε).fn.translate (c i)
      have habs (i : Fin 4) {u : ℝ × ℝ} (hu : u ∈ tsupport (g i).toFun) :
          |u.1 - (c i).1| ≤ ε / 2 ∧ |u.2 - (c i).2| ≤ ε / 2 :=
        ⟨(closure_minimal (fun v hv => (gevreyScaledBump_abs_le_half hε hv).1)
            (isClosed_le (continuous_fst.sub continuous_const).abs continuous_const)) hu,
         (closure_minimal (fun v hv => (gevreyScaledBump_abs_le_half hε hv).2)
            (isClosed_le (continuous_snd.sub continuous_const).abs continuous_const)) hu⟩
      have hjost_step (l : Fin 3) {u v : ℝ × ℝ} (hu : u ∈ tsupport (g l.castSucc).toFun)
          (hv : v ∈ tsupport (g l.succ).toFun) : |v.1 - u.1| < v.2 - u.2 := by
        have hMl : M₀ ≤ (ξ l).2 - |(ξ l).1| := Finset.inf'_le _ (Finset.mem_univ l)
        have h1 : v.1 - u.1 = (ξ l).1 + ((v.1 - (c l.succ).1) - (u.1 - (c l.castSucc).1)) := by
          have := congr_arg Prod.fst (hc_diff l); dsimp only [Prod.fst_sub] at this; linarith
        have h2 : v.2 - u.2 = (ξ l).2 + ((v.2 - (c l.succ).2) - (u.2 - (c l.castSucc).2)) := by
          have := congr_arg Prod.snd (hc_diff l); dsimp only [Prod.snd_sub] at this; linarith
        have ha1 : |v.1 - u.1| ≤ |(ξ l).1| + ε := by
          rw [h1]
          calc |(ξ l).1 + ((v.1 - (c l.succ).1) - (u.1 - (c l.castSucc).1))|
              ≤ |(ξ l).1| + |(v.1 - (c l.succ).1) - (u.1 - (c l.castSucc).1)| := abs_add_le _ _
            _ ≤ |(ξ l).1| + (|v.1 - (c l.succ).1| + |u.1 - (c l.castSucc).1|) := by
                linarith [abs_sub (v.1 - (c l.succ).1) (u.1 - (c l.castSucc).1)]
            _ ≤ |(ξ l).1| + ε := by linarith [(habs l.succ hv).1, (habs l.castSucc hu).1]
        have ha2 : (ξ l).2 - ε ≤ v.2 - u.2 := by
          rw [h2]; linarith [(abs_le.mp (habs l.succ hv).2).1, (abs_le.mp (habs l.castSucc hu).2).2]
        linarith
      have hjost_pair {i j : Fin 4} (hij : i < j) {u v : ℝ × ℝ}
          (hu : u ∈ tsupport (g i).toFun) (hv : v ∈ tsupport (g j).toFun) : |v.1 - u.1| < v.2 - u.2 := by
        have hM (l : Fin 3) : M₀ ≤ (ξ l).2 - |(ξ l).1| := Finset.inf'_le _ (Finset.mem_univ l)
        have hd0 := hc_diff 0; have hd1 := hc_diff 1; have hd2 := hc_diff 2
        have hcum : |(c j).1 - (c i).1| + M₀ ≤ (c j).2 - (c i).2 := by
          have h0f : (c 1).1 - (c 0).1 = (ξ 0).1 := (cumEuclidPt_diff _ _ 0).1
          have h1f : (c 2).1 - (c 1).1 = (ξ 1).1 := (cumEuclidPt_diff _ _ 1).1
          have h2f : (c 3).1 - (c 2).1 = (ξ 2).1 := (cumEuclidPt_diff _ _ 2).1
          have h0s : (c 1).2 - (c 0).2 = (ξ 0).2 := (cumEuclidPt_diff _ _ 0).2
          have h1s : (c 2).2 - (c 1).2 = (ξ 1).2 := (cumEuclidPt_diff _ _ 1).2
          have h2s : (c 3).2 - (c 2).2 = (ξ 2).2 := (cumEuclidPt_diff _ _ 2).2
          fin_cases i <;> fin_cases j <;> simp at hij ⊢
          · rw [h0f, h0s]; linarith [hM 0]
          · rw [show (c 2).1 - (c 0).1 = (ξ 0).1 + (ξ 1).1 by linarith,
                show (c 2).2 - (c 0).2 = (ξ 0).2 + (ξ 1).2 by linarith]
            linarith [abs_add_le (ξ 0).1 (ξ 1).1, hM 0, hM 1]
          · rw [show (c 3).1 - (c 0).1 = (ξ 0).1 + (ξ 1).1 + (ξ 2).1 by linarith,
                show (c 3).2 - (c 0).2 = (ξ 0).2 + (ξ 1).2 + (ξ 2).2 by linarith]
            linarith [abs_add_le ((ξ 0).1 + (ξ 1).1) (ξ 2).1, abs_add_le (ξ 0).1 (ξ 1).1, hM 0, hM 1, hM 2]
          · rw [h1f, h1s]; linarith [hM 1]
          · rw [show (c 3).1 - (c 1).1 = (ξ 1).1 + (ξ 2).1 by linarith,
                show (c 3).2 - (c 1).2 = (ξ 1).2 + (ξ 2).2 by linarith]
            linarith [abs_add_le (ξ 1).1 (ξ 2).1, hM 1, hM 2]
          · rw [h2f, h2s]; linarith [hM 2]
        have ha1 : |v.1 - u.1| ≤ |(c j).1 - (c i).1| + ε := by
          rw [show v.1 - u.1 = ((c j).1 - (c i).1) + ((v.1 - (c j).1) - (u.1 - (c i).1)) by ring]
          calc |((c j).1 - (c i).1) + ((v.1 - (c j).1) - (u.1 - (c i).1))|
              ≤ |(c j).1 - (c i).1| + |(v.1 - (c j).1) - (u.1 - (c i).1)| := abs_add_le _ _
            _ ≤ |(c j).1 - (c i).1| + (|v.1 - (c j).1| + |u.1 - (c i).1|) := by
                linarith [abs_sub (v.1 - (c j).1) (u.1 - (c i).1)]
            _ ≤ |(c j).1 - (c i).1| + ε := by linarith [(habs j hv).1, (habs i hu).1]
        have ha2 : (c j).2 - (c i).2 - ε ≤ v.2 - u.2 := by
          linarith [(abs_le.mp (habs j hv).2).1, (abs_le.mp (habs i hu).2).2]
        linarith
      have hW4 := wightman_eq_bhwExtend2D_of_jost_supp hm hlam g fun x hx l =>
        hjost_step l (hx l.castSucc) (hx l.succ)
      have hW2 (i j : Fin 4) (hij : i < j) :
          phi4R2HDWightman hm hlam 2 ![g i, g j] =
            ∫ u : Fin 2 → ℝ × ℝ, (((g i).toFun (u 0) : ℂ) * ((g j).toFun (u 1) : ℂ)) *
              bhwExtend2D (uncondTube hm hlam 1)
                ![(I * (((u 1).1 - (u 0).1 : ℝ) : ℂ), (((u 1).2 - (u 0).2 : ℝ) : ℂ))] := by
        have h2 := wightman_eq_bhwExtend2D_of_jost_supp hm hlam ![g i, g j] fun u hu l => by
          fin_cases l; exact hjost_pair hij (hu 0) (hu 1)
        rw [h2]; refine integral_congr_ae (ae_of_all _ fun u => ?_)
        have hpr : (∏ r : Fin 2, ((![g i, g j] r).toFun (u r) : ℂ)) =
            ((g i).toFun (u 0) : ℂ) * ((g j).toFun (u 1) : ℂ) := by rw [Fin.prod_univ_two]; rfl
        have harg : (fun l : Fin 1 => (I * (((u l.succ).1 - (u l.castSucc).1 : ℝ) : ℂ),
            (((u l.succ).2 - (u l.castSucc).2 : ℝ) : ℂ))) =
            ![(I * (((u 1).1 - (u 0).1 : ℝ) : ℂ), (((u 1).2 - (u 0).2 : ℝ) : ℂ))] := by
          funext l; fin_cases l; rfl
        dsimp only; rw [hpr, harg]
      have hW_prod (e : Fin 2 ⊕ Fin 2 ≃ Fin 4)
          (h1 : e (Sum.inl 0) < e (Sum.inl 1)) (h2 : e (Sum.inr 0) < e (Sum.inr 1)) :
          phi4R2HDWightman hm hlam 2 ![g (e (Sum.inl 0)), g (e (Sum.inl 1))] *
          phi4R2HDWightman hm hlam 2 ![g (e (Sum.inr 0)), g (e (Sum.inr 1))] =
          ∫ x : Fin 4 → ℝ × ℝ, (∏ i : Fin 4, ((g i).toFun (x i) : ℂ)) *
            (bhwExtend2D (uncondTube hm hlam 1) ![(I * (((x (e (Sum.inl 1))).1 - (x (e (Sum.inl 0))).1 : ℝ) : ℂ),
                (((x (e (Sum.inl 1))).2 - (x (e (Sum.inl 0))).2 : ℝ) : ℂ))] *
             bhwExtend2D (uncondTube hm hlam 1) ![(I * (((x (e (Sum.inr 1))).1 - (x (e (Sum.inr 0))).1 : ℝ) : ℂ),
                (((x (e (Sum.inr 1))).2 - (x (e (Sum.inr 0))).2 : ℝ) : ℂ))]) := by
        rw [hW2 _ _ h1, hW2 _ _ h2, ← integral_fin4_pair_factor e]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        have hprod : (∏ i : Fin 4, ((g i).toFun (x i) : ℂ)) =
            ((g (e (Sum.inl 0))).toFun (x (e (Sum.inl 0))) : ℂ) *
            ((g (e (Sum.inl 1))).toFun (x (e (Sum.inl 1))) : ℂ) *
            ((g (e (Sum.inr 0))).toFun (x (e (Sum.inr 0))) : ℂ) *
            ((g (e (Sum.inr 1))).toFun (x (e (Sum.inr 1))) : ℂ) := by
          rw [← Equiv.prod_comp e (fun i => ((g i).toFun (x i) : ℂ)), Fintype.prod_sum_type,
            Fin.prod_univ_two, Fin.prod_univ_two]; ring
        dsimp only; rw [hprod]; ring
      have hint_term (i j : Fin 4) (hij : i < j) (r s : Fin 4) (hrs : r < s) :
          Integrable (fun x : Fin 4 → ℝ × ℝ => (∏ q : Fin 4, ((g q).toFun (x q) : ℂ)) *
            (bhwExtend2D (uncondTube hm hlam 1) ![(I * (((x j).1 - (x i).1 : ℝ) : ℂ), (((x j).2 - (x i).2 : ℝ) : ℂ))] *
             bhwExtend2D (uncondTube hm hlam 1) ![(I * (((x s).1 - (x r).1 : ℝ) : ℂ), (((x s).2 - (x r).2 : ℝ) : ℂ))])) := by
        let S := Set.univ.pi fun q : Fin 4 => tsupport (g q).toFun
        have hS_comp : IsCompact S := isCompact_univ_pi fun q => (g q).hasCompactSupport
        have hc_pair (a b : Fin 4) (hab : a < b) : ContinuousOn (fun x : Fin 4 → ℝ × ℝ =>
            bhwExtend2D (uncondTube hm hlam 1) ![(I * (((x b).1 - (x a).1 : ℝ) : ℂ), (((x b).2 - (x a).2 : ℝ) : ℂ))]) S := by
          have heq : (fun x : Fin 4 → ℝ × ℝ =>
              bhwExtend2D (uncondTube hm hlam 1) ![(I * (((x b).1 - (x a).1 : ℝ) : ℂ), (((x b).2 - (x a).2 : ℝ) : ℂ))]) =
              fun x => bhwExtend2D (uncondTube hm hlam 1) (fun _ : Fin 1 =>
                (I * (((x b).1 - (x a).1 : ℝ) : ℂ), (((x b).2 - (x a).2 : ℝ) : ℂ))) :=
            funext fun x => congr_arg _ (funext fun l => by fin_cases l; rfl)
          rw [heq]
          exact hBHW1.continuousOn.comp (continuous_pi fun _ => by fun_prop).continuousOn fun x hx =>
            jostPoint2D_mem_extendedTube2D (ξ := fun _ : Fin 1 => ((x b).1 - (x a).1, (x b).2 - (x a).2))
              fun _ => hjost_pair hab (hx a (Set.mem_univ _)) (hx b (Set.mem_univ _))
        have hcont_S : ContinuousOn (fun x : Fin 4 → ℝ × ℝ => (∏ q : Fin 4, ((g q).toFun (x q) : ℂ)) *
            (bhwExtend2D (uncondTube hm hlam 1) ![(I * (((x j).1 - (x i).1 : ℝ) : ℂ), (((x j).2 - (x i).2 : ℝ) : ℂ))] *
             bhwExtend2D (uncondTube hm hlam 1) ![(I * (((x s).1 - (x r).1 : ℝ) : ℂ), (((x s).2 - (x r).2 : ℝ) : ℂ))])) S :=
          (continuous_finsetProd _ fun q _ =>
            Complex.continuous_ofReal.comp ((g q).continuous.comp (continuous_apply q))).continuousOn.mul
            ((hc_pair i j hij).mul (hc_pair r s hrs))
        have hio : IntegrableOn (fun x : Fin 4 → ℝ × ℝ => (∏ q : Fin 4, ((g q).toFun (x q) : ℂ)) *
            (bhwExtend2D (uncondTube hm hlam 1) ![(I * (((x j).1 - (x i).1 : ℝ) : ℂ), (((x j).2 - (x i).2 : ℝ) : ℂ))] *
             bhwExtend2D (uncondTube hm hlam 1) ![(I * (((x s).1 - (x r).1 : ℝ) : ℂ), (((x s).2 - (x r).2 : ℝ) : ℂ))])) S volume :=
          hcont_S.integrableOn_compact hS_comp
        rw [← integrable_indicator_iff hS_comp.measurableSet] at hio
        refine hio.congr (ae_of_all _ fun x => ?_)
        by_cases hx : x ∈ S
        · simp [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]
          have hnot : ¬ ∀ q : Fin 4, x q ∈ tsupport (g q).toFun := fun h => hx fun q _ => h q
          push Not at hnot; rcases hnot with ⟨q, hq⟩
          have h0 : (∏ r : Fin 4, ((g r).toFun (x r) : ℂ)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ q) (by rw [image_eq_zero_of_notMem_tsupport hq, Complex.ofReal_zero])
          dsimp only; rw [h0, zero_mul]
      have hconn0 : phi4R2HDWightman hm hlam 4 g = wick4 hm hlam g := sub_eq_zero.mp (hzero g)
      change (∫ x : Fin 4 → ℝ × ℝ, (∏ i : Fin 4, ((g i).toFun (x i) : ℂ)) *
          bhwExtend2D (uncondTube hm hlam 3) (fun l =>
            (I * (((x l.succ).1 - (x l.castSucc).1 : ℝ) : ℂ), (((x l.succ).2 - (x l.castSucc).2 : ℝ) : ℂ)))) =
        ∫ x : Fin 4 → ℝ × ℝ, (∏ i : Fin 4, ((g i).toFun (x i) : ℂ)) *
          bhwExtend2D (wickTube4 hm hlam) (fun l =>
            (I * (((x l.succ).1 - (x l.castSucc).1 : ℝ) : ℂ), (((x l.succ).2 - (x l.castSucc).2 : ℝ) : ℂ)))
      rw [← hW4, hconn0]; unfold wick4
      have hP1 := hW_prod pairEquiv12 (by decide) (by decide)
      have hP2 := hW_prod pairEquiv13 (by decide) (by decide)
      have hP3 := hW_prod pairEquiv14 (by decide) (by decide)
      simp only [pairEquiv12, Equiv.coe_fn_mk] at hP1
      simp only [pairEquiv13, Equiv.coe_fn_mk] at hP2
      simp only [pairEquiv14, Equiv.coe_fn_mk] at hP3
      rw [hP1, hP2, hP3]
      have h12 := (integral_add (hint_term 0 1 (by decide) 2 3 (by decide)) (hint_term 0 2 (by decide) 1 3 (by decide))).symm
      have h123 := (integral_add ((hint_term 0 1 (by decide) 2 3 (by decide)).add (hint_term 0 2 (by decide) 1 3 (by decide)))
        (hint_term 0 3 (by decide) 1 2 (by decide))).symm
      dsimp only [Pi.add_apply] at h12 h123
      rw [h12, h123]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : ∀ q : Fin 4, x q ∈ tsupport (g q).toFun
      · let ζ_x : Fin 3 → ℂ × ℂ := fun l =>
          (I * (((x l.succ).1 - (x l.castSucc).1 : ℝ) : ℂ), (((x l.succ).2 - (x l.castSucc).2 : ℝ) : ℂ))
        have hζ_mem : ζ_x ∈ ExtendedTube2D 3 :=
          jostPoint2D_mem_extendedTube2D (ξ := fun l => ((x l.succ).1 - (x l.castSucc).1, (x l.succ).2 - (x l.castSucc).2))
            fun l => hjost_step l (hx l.castSucc) (hx l.succ)
        have hbw := bhwExtend2D_wickTube4_eq hm hlam hζ_mem
        have h01 : ζ_x 0 + ζ_x 1 = (I * (((x 2).1 - (x 0).1 : ℝ) : ℂ), (((x 2).2 - (x 0).2 : ℝ) : ℂ)) := by
          ext; (simp [ζ_x]; ring); (simp [ζ_x])
        have h12 : ζ_x 1 + ζ_x 2 = (I * (((x 3).1 - (x 1).1 : ℝ) : ℂ), (((x 3).2 - (x 1).2 : ℝ) : ℂ)) := by
          ext; (simp [ζ_x]; ring); (simp [ζ_x])
        have h012 : ζ_x 0 + ζ_x 1 + ζ_x 2 = (I * (((x 3).1 - (x 0).1 : ℝ) : ℂ), (((x 3).2 - (x 0).2 : ℝ) : ℂ)) := by
          rw [h01]; ext; (simp [ζ_x]; ring); (simp [ζ_x])
        have h0 : ζ_x 0 = (I * (((x 1).1 - (x 0).1 : ℝ) : ℂ), (((x 1).2 - (x 0).2 : ℝ) : ℂ)) := rfl
        have h1 : ζ_x 1 = (I * (((x 2).1 - (x 1).1 : ℝ) : ℂ), (((x 2).2 - (x 1).2 : ℝ) : ℂ)) := rfl
        have h2 : ζ_x 2 = (I * (((x 3).1 - (x 2).1 : ℝ) : ℂ), (((x 3).2 - (x 2).2 : ℝ) : ℂ)) := rfl
        change _ = (∏ i : Fin 4, ((g i).toFun (x i) : ℂ)) * bhwExtend2D (wickTube4 hm hlam) ζ_x
        dsimp only; rw [hbw, h012, h01, h12, h0, h1, h2]; ring
      · push Not at hx; rcases hx with ⟨q, hq⟩
        have h0 : (∏ i : Fin 4, ((g i).toFun (x i) : ℂ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ q) (by rw [image_eq_zero_of_notMem_tsupport hq, Complex.ofReal_zero])
        dsimp only; simp [h0]
    exact tendsto_nhds_unique (hlim3.congr' hev) hlimw
  intro ζ hζ
  have hEq := extendedTube2D_eqOn_of_jost hBHW3 hBHWw hjost (forwardTube2D_subset_extendedTube2D 3 hζ)
  rw [bhwExtend2D_eq_on_tube (uncondTube_differentiableOn hm hlam 3) (uncondTube_so2_invariant hm hlam 3) hζ,
      bhwExtend2D_eq_on_tube (wickTube4_differentiableOn hm hlam) (wickTube4_so2_invariant hm hlam) hζ] at hEq
  exact hEq

/-- If `phi4R2HDWightman4Conn hm hlam` vanishes identically, then `u₄^{HD, ∞}(g) = 0` for every
strictly time-ordered 4-tuple `g : Fin 4 → TestFnR2`. -/
theorem phi4R2HD_u4_eq_zero_of_timeOrdered_of_conn4_zero
    (hzero : ∀ f : Fin 4 → TestFnR2, phi4R2HDWightman4Conn hm hlam f = 0)
    (g : Fin 4 → TestFnR2)
    (hord : ∀ {i j : Fin 4}, i < j → ∀ {u v : ℝ × ℝ}, u ∈ tsupport (g i).toFun →
      v ∈ tsupport (g j).toFun → u.1 < v.1) :
    phi4R2HDSchwinger m hm lam hlam 4 g -
      phi4R2HDSchwinger m hm lam hlam 2 ![g 0, g 1] * phi4R2HDSchwinger m hm lam hlam 2 ![g 2, g 3] -
      phi4R2HDSchwinger m hm lam hlam 2 ![g 0, g 2] * phi4R2HDSchwinger m hm lam hlam 2 ![g 1, g 3] -
      phi4R2HDSchwinger m hm lam hlam 2 ![g 0, g 3] * phi4R2HDSchwinger m hm lam hlam 2 ![g 1, g 2] = 0 := by
  have htube := uncondTube_eq_wickTube4_of_conn4_zero hm hlam hzero
  have hord4 : ∀ x : Fin 4 → ℝ × ℝ, (∀ i, x i ∈ tsupport (g i).toFun) →
      ∀ l : Fin 3, (x l.castSucc).1 < (x l.succ).1 := fun x hx l =>
    hord (Fin.castSucc_lt_succ (i := l)) (hx l.castSucc) (hx l.succ)
  have hm4 := uncondTube_euclid_match hm hlam 3 g hord4
  have hsw : (phi4R2HDSchwinger m hm lam hlam 4 g : ℂ) =
      (phi4R2HDSchwinger m hm lam hlam 2 ![g 0, g 1] : ℂ) *
        (phi4R2HDSchwinger m hm lam hlam 2 ![g 2, g 3] : ℂ) +
      (phi4R2HDSchwinger m hm lam hlam 2 ![g 0, g 2] : ℂ) *
        (phi4R2HDSchwinger m hm lam hlam 2 ![g 1, g 3] : ℂ) +
      (phi4R2HDSchwinger m hm lam hlam 2 ![g 0, g 3] : ℂ) *
        (phi4R2HDSchwinger m hm lam hlam 2 ![g 1, g 2] : ℂ) := by
    rw [hm4, ← wickTube4_euclid_smear_eq hm hlam g hord]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : ∀ i : Fin 4, x i ∈ tsupport (g i).toFun
    · dsimp only; congr 1
      exact htube (euclidDiffC x) fun l => by
        change |(((x l.succ).2 - (x l.castSucc).2 : ℝ) : ℂ).im| <
          (((x l.succ).1 - (x l.castSucc).1 : ℝ) : ℂ).re
        simp only [Complex.ofReal_im, abs_zero, Complex.ofReal_re, sub_pos]
        exact hord4 x hx l
    · push Not at hx; rcases hx with ⟨i, hi⟩
      have h0 : (∏ r : Fin 4, ((g r).toFun (x r) : ℂ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [image_eq_zero_of_notMem_tsupport hi, Complex.ofReal_zero])
      simp [h0]
  have hreal : phi4R2HDSchwinger m hm lam hlam 4 g =
      phi4R2HDSchwinger m hm lam hlam 2 ![g 0, g 1] * phi4R2HDSchwinger m hm lam hlam 2 ![g 2, g 3] +
      phi4R2HDSchwinger m hm lam hlam 2 ![g 0, g 2] * phi4R2HDSchwinger m hm lam hlam 2 ![g 1, g 3] +
      phi4R2HDSchwinger m hm lam hlam 2 ![g 0, g 3] * phi4R2HDSchwinger m hm lam hlam 2 ![g 1, g 2] := by
    exact_mod_cast hsw
  linarith

end NPointOSWeakNonGaussBase

end

end SymmetryPhysics.QFT2D.Phi42D
