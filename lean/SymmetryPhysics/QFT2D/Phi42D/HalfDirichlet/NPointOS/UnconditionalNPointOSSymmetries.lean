/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.UnconditionalNPointOSLaplaceRep

/-!
# Point-Evaluation Recovery and Unconditional `SO(2)` Invariance of `uncondTube`

Proves for EVERY `k : ℕ`, EVERY `m > 0`, and EVERY `lam ≥ 0`:
1. `tendsto_euclid_bump_integral`: point-evaluation recovery for any function continuous on an open
   neighborhood `U ⊆ (ℂ × ℂ)^k` of a real Euclidean point `(τ, y)` via shrinking Gevrey-bump tuples.
2. `uncondTube_so2_invariant`: global `SO(2)` invariance of `uncondTube hm hlam k` on
   `ForwardTube2D k`, from `phi4R2HDSchwinger_rotate` and `uncondTube_euclid_match`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Topology Classical
open MeasureTheory Filter Complex

noncomputable section

section SymmetriesBase

variable {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)

def euclidDiffC {k : ℕ} (x : Fin (k + 1) → ℝ × ℝ) : Fin k → ℂ × ℂ :=
  fun j => ((((x j.succ).1 - (x j.castSucc).1 : ℝ) : ℂ), (((x j.succ).2 - (x j.castSucc).2 : ℝ) : ℂ))

def cumEuclidPt {k : ℕ} (τ y : Fin k → ℝ) (i : Fin (k + 1)) : ℝ × ℝ :=
  (∑ j : Fin k, if j.1 < i.1 then τ j else 0, ∑ j : Fin k, if j.1 < i.1 then y j else 0)

lemma cumEuclidPt_diff {k : ℕ} (τ y : Fin k → ℝ) (j : Fin k) :
    (cumEuclidPt τ y j.succ).1 - (cumEuclidPt τ y j.castSucc).1 = τ j ∧
    (cumEuclidPt τ y j.succ).2 - (cumEuclidPt τ y j.castSucc).2 = y j := by
  have hdiff (f : Fin k → ℝ) :
      (∑ l : Fin k, if l.1 < j.1 + 1 then f l else 0) - (∑ l : Fin k, if l.1 < j.1 then f l else 0) = f j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have h1 : (if j.1 < j.1 + 1 then f j else 0) = f j := by simp
    have h2 : (if j.1 < j.1 then f j else 0) = 0 := by simp
    have hrest : (∑ l ∈ Finset.univ.erase j, if l.1 < j.1 + 1 then f l else 0) =
        ∑ l ∈ Finset.univ.erase j, if l.1 < j.1 then f l else 0 := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hne : l.1 ≠ j.1 := fun h => (Finset.mem_erase.mp hl).1 (Fin.ext h)
      have hiff : (l.1 < j.1 + 1) ↔ (l.1 < j.1) := by omega
      simp [hiff]
    rw [h1, h2, hrest]; ring
  exact ⟨hdiff τ, hdiff y⟩

lemma rot2D_neg_cancel (θ : ℝ) (u : ℝ × ℝ) : rot2D θ (rot2D (-θ) u) = u := by
  ext
  · simp only [rot2D, Real.cos_neg, Real.sin_neg]
    linear_combination u.1 * Real.cos_sq_add_sin_sq θ
  · simp only [rot2D, Real.cos_neg, Real.sin_neg]
    linear_combination u.2 * Real.cos_sq_add_sin_sq θ

lemma rot2D_cancel_neg (θ : ℝ) (u : ℝ × ℝ) : rot2D (-θ) (rot2D θ u) = u := by
  simpa [neg_neg] using rot2D_neg_cancel (-θ) u

/-- Point-evaluation recovery for any function continuous on an open neighborhood `U` of `(τ, y)`
via shrinking Gevrey-bump tuples centered at `cumEuclidPt τ y`. -/
theorem tendsto_euclid_bump_integral {k : ℕ} {H : (Fin k → ℂ × ℂ) → ℂ} {U : Set (Fin k → ℂ × ℂ)}
    (hU_open : IsOpen U) (hH_cont : ContinuousOn H U)
    (τ y : Fin k → ℝ) (hmem : (fun j => ((τ j : ℂ), (y j : ℂ))) ∈ U) :
    let ζ₀ : Fin k → ℂ × ℂ := fun j => ((τ j : ℂ), (y j : ℂ))
    Tendsto (fun n : ℕ =>
      let ε : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
      have hε : 0 < ε := by positivity
      ∫ x : Fin (k + 1) → ℝ × ℝ,
        (∏ i : Fin (k + 1), (((gevreyScaledBump ε hε).fn.translate (cumEuclidPt τ y i)).toFun (x i) : ℂ)) *
          H (euclidDiffC x))
      atTop (𝓝 (H ζ₀)) := by
  intro ζ₀
  have hcont_at : ContinuousAt H ζ₀ := hH_cont.continuousAt (hU_open.mem_nhds hmem)
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp hcont_at (δ / 2) (half_pos hδ)
  obtain ⟨r_u, hr_u, hu_ball⟩ := Metric.isOpen_iff.mp hU_open ζ₀ hmem
  let η' : ℝ := min η r_u
  have hη' : 0 < η' := lt_min hη hr_u
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η')
  refine ⟨N, fun n hn => ?_⟩
  let ε : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε_lt : ε < η' := by
    have h1 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : 1 / η' < (n : ℝ) + 1 := by linarith
    have h3 := (div_lt_iff₀ hη').mp h2
    dsimp only [ε]; rw [div_lt_iff₀ (by positivity)]; linarith
  let ρ : TestFnR2 := (gevreyScaledBump ε hε).fn
  have htr_int (i : Fin (k + 1)) : (∫ u : ℝ × ℝ, (ρ.translate (cumEuclidPt τ y i)).toFun u) = 1 := by
    change (∫ u : ℝ × ℝ, ρ.toFun (u - cumEuclidPt τ y i)) = 1
    rw [integral_sub_right_eq_self ρ.toFun (cumEuclidPt τ y i), gevreyScaledBump_integral hε]
  have hint1 : (∫ x : Fin (k + 1) → ℝ × ℝ,
      (∏ i : Fin (k + 1), ((ρ.translate (cumEuclidPt τ y i)).toFun (x i) : ℂ)) * H ζ₀) = H ζ₀ := by
    rw [integral_mul_const]
    have h1 : (∫ x : Fin (k + 1) → ℝ × ℝ, ∏ i : Fin (k + 1), ((ρ.translate (cumEuclidPt τ y i)).toFun (x i) : ℂ)) = 1 := by
      change (∫ x : Fin (k + 1) → ℝ × ℝ, ∏ i : Fin (k + 1),
        ((ρ.translate (cumEuclidPt τ y i)).toFun (x i) : ℂ) ∂Measure.pi fun _ => volume) = 1
      rw [integral_fintype_prod_eq_prod fun (i : Fin (k + 1)) (u : ℝ × ℝ) => ((ρ.translate (cumEuclidPt τ y i)).toFun u : ℂ)]
      refine Finset.prod_eq_one fun i _ => ?_
      have hc : (∫ u : ℝ × ℝ, ((ρ.translate (cumEuclidPt τ y i)).toFun u : ℂ)) =
          ((∫ u : ℝ × ℝ, (ρ.translate (cumEuclidPt τ y i)).toFun u : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm (ρ.translate (cumEuclidPt τ y i)).integrable
      rw [hc, htr_int i, Complex.ofReal_one]
    rw [h1, one_mul]
  have hdist_x : ∀ x : Fin (k + 1) → ℝ × ℝ,
      (∀ i, x i ∈ tsupport (ρ.translate (cumEuclidPt τ y i)).toFun) → dist (euclidDiffC x) ζ₀ < η' := by
    intro x hx
    have habs_i (i : Fin (k + 1)) : |(x i).1 - (cumEuclidPt τ y i).1| ≤ ε / 2 ∧
        |(x i).2 - (cumEuclidPt τ y i).2| ≤ ε / 2 := by
      have hcl : tsupport (ρ.translate (cumEuclidPt τ y i)).toFun ⊆
          {u : ℝ × ℝ | |u.1 - (cumEuclidPt τ y i).1| ≤ ε / 2 ∧ |u.2 - (cumEuclidPt τ y i).2| ≤ ε / 2} :=
        closure_minimal (fun u hu => gevreyScaledBump_abs_le_half hε hu)
          ((isClosed_le (continuous_fst.sub continuous_const).abs continuous_const).inter
            (isClosed_le (continuous_snd.sub continuous_const).abs continuous_const))
      exact hcl (hx i)
    rw [dist_pi_lt_iff hη']; intro j
    rw [Prod.dist_eq, max_lt_iff]
    have hcd := cumEuclidPt_diff τ y j
    constructor
    · rw [dist_eq_norm]; simp only [euclidDiffC, ζ₀, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have heq : (x j.succ).1 - (x j.castSucc).1 - τ j =
          ((x j.succ).1 - (cumEuclidPt τ y j.succ).1) - ((x j.castSucc).1 - (cumEuclidPt τ y j.castSucc).1) := by
        rw [← hcd.1]; ring
      rw [heq]
      calc |_ - _| ≤ |(x j.succ).1 - (cumEuclidPt τ y j.succ).1| + |(x j.castSucc).1 - (cumEuclidPt τ y j.castSucc).1| :=
            abs_sub _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add (habs_i j.succ).1 (habs_i j.castSucc).1
        _ < η' := by linarith
    · rw [dist_eq_norm]; simp only [euclidDiffC, ζ₀, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have heq : (x j.succ).2 - (x j.castSucc).2 - y j =
          ((x j.succ).2 - (cumEuclidPt τ y j.succ).2) - ((x j.castSucc).2 - (cumEuclidPt τ y j.castSucc).2) := by
        rw [← hcd.2]; ring
      rw [heq]
      calc |_ - _| ≤ |(x j.succ).2 - (cumEuclidPt τ y j.succ).2| + |(x j.castSucc).2 - (cumEuclidPt τ y j.castSucc).2| :=
            abs_sub _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add (habs_i j.succ).2 (habs_i j.castSucc).2
        _ < η' := by linarith
  let K_x : Set (Fin (k + 1) → ℝ × ℝ) := Set.univ.pi fun i => tsupport (ρ.translate (cumEuclidPt τ y i)).toFun
  have hK_x_comp : IsCompact K_x := isCompact_univ_pi fun i => (ρ.translate (cumEuclidPt τ y i)).hasCompactSupport
  have hdiff_cont : Continuous (euclidDiffC (k := k)) := continuous_pi fun j =>
    (Complex.continuous_ofReal.comp ((continuous_fst.comp (continuous_apply j.succ)).sub
      (continuous_fst.comp (continuous_apply j.castSucc)))).prodMk
    (Complex.continuous_ofReal.comp ((continuous_snd.comp (continuous_apply j.succ)).sub
      (continuous_snd.comp (continuous_apply j.castSucc))))
  have hF_int : Integrable (fun x : Fin (k + 1) → ℝ × ℝ =>
      (∏ i : Fin (k + 1), ((ρ.translate (cumEuclidPt τ y i)).toFun (x i) : ℂ)) * H (euclidDiffC x)) volume := by
    have hcont_on : ContinuousOn (fun x : Fin (k + 1) → ℝ × ℝ =>
        (∏ i : Fin (k + 1), ((ρ.translate (cumEuclidPt τ y i)).toFun (x i) : ℂ)) * H (euclidDiffC x)) K_x :=
      (continuous_finsetProd Finset.univ fun i _ =>
        Complex.continuous_ofReal.comp ((ρ.translate (cumEuclidPt τ y i)).continuous.comp (continuous_apply i))).continuousOn.mul
      (hH_cont.comp hdiff_cont.continuousOn fun x hx =>
        hu_ball (Metric.mem_ball.mpr ((hdist_x x fun i => hx i (Set.mem_univ i)).trans_le (min_le_right _ _))))
    obtain ⟨B0, hB0⟩ := hK_x_comp.exists_bound_of_continuousOn hcont_on
    have hion : IntegrableOn (fun x : Fin (k + 1) → ℝ × ℝ =>
        (∏ i : Fin (k + 1), ((ρ.translate (cumEuclidPt τ y i)).toFun (x i) : ℂ)) * H (euclidDiffC x)) K_x volume :=
      (integrableOn_const (hs := hK_x_comp.measure_lt_top.ne) (C := max B0 0)).mono'
        (hcont_on.aestronglyMeasurable hK_x_comp.isClosed.measurableSet)
        ((ae_restrict_iff' hK_x_comp.isClosed.measurableSet).mpr (ae_of_all _ fun x hx =>
          (hB0 x hx).trans (le_max_left _ _)))
    refine (hion.integrable_indicator hK_x_comp.isClosed.measurableSet).congr (ae_of_all _ fun x => ?_)
    dsimp only
    by_cases hx : x ∈ K_x
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx]
      have : ∃ i, x i ∉ tsupport (ρ.translate (cumEuclidPt τ y i)).toFun := by
        by_contra hall; push Not at hall; exact hx fun i _ => hall i
      rcases this with ⟨i, hi⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [image_eq_zero_of_notMem_tsupport hi, Complex.ofReal_zero]), zero_mul]
  have hconst_int : Integrable (fun x : Fin (k + 1) → ℝ × ℝ =>
      (∏ i : Fin (k + 1), ((ρ.translate (cumEuclidPt τ y i)).toFun (x i) : ℂ)) * H ζ₀) volume :=
    (Integrable.fintype_prod fun i => Complex.ofRealCLM.integrable_comp (ρ.translate (cumEuclidPt τ y i)).integrable).mul_const _
  rw [dist_eq_norm]
  have hsub : (∫ x : Fin (k + 1) → ℝ × ℝ,
        (∏ i : Fin (k + 1), ((ρ.translate (cumEuclidPt τ y i)).toFun (x i) : ℂ)) * H (euclidDiffC x)) - H ζ₀ =
      ∫ x : Fin (k + 1) → ℝ × ℝ,
        (∏ i : Fin (k + 1), ((ρ.translate (cumEuclidPt τ y i)).toFun (x i) : ℂ)) * (H (euclidDiffC x) - H ζ₀) := by
    conv_lhs => rw [← hint1]
    rw [← integral_sub hF_int hconst_int]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [hsub]
  have hdom : Integrable (fun x : Fin (k + 1) → ℝ × ℝ =>
      (∏ i : Fin (k + 1), (ρ.translate (cumEuclidPt τ y i)).toFun (x i)) * (δ / 2)) volume :=
    (Integrable.fintype_prod fun i => (ρ.translate (cumEuclidPt τ y i)).integrable).mul_const _
  have hle : ‖∫ x : Fin (k + 1) → ℝ × ℝ,
      (∏ i : Fin (k + 1), ((ρ.translate (cumEuclidPt τ y i)).toFun (x i) : ℂ)) * (H (euclidDiffC x) - H ζ₀)‖ ≤ δ / 2 := by
    calc ‖∫ x : Fin (k + 1) → ℝ × ℝ, _‖
        ≤ ∫ x : Fin (k + 1) → ℝ × ℝ, ‖(∏ i : Fin (k + 1), ((ρ.translate (cumEuclidPt τ y i)).toFun (x i) : ℂ)) *
            (H (euclidDiffC x) - H ζ₀)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), (ρ.translate (cumEuclidPt τ y i)).toFun (x i)) * (δ / 2) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hdom (ae_of_all _ fun x => ?_)
          dsimp only
          by_cases hx : x ∈ K_x
          · rw [norm_mul, norm_prod]
            have hpx : (∏ i : Fin (k + 1), ‖((ρ.translate (cumEuclidPt τ y i)).toFun (x i) : ℂ)‖) =
                ∏ i : Fin (k + 1), (ρ.translate (cumEuclidPt τ y i)).toFun (x i) :=
              Finset.prod_congr rfl fun i _ => by
                rw [Complex.norm_real, Real.norm_of_nonneg (by change 0 ≤ (gevreyScaledBump ε hε).fn.toFun _; exact gevreyScaledBump_nonneg hε _)]
            rw [hpx]
            refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => gevreyScaledBump_nonneg hε _)
            have hd := hball ((hdist_x x fun i => hx i (Set.mem_univ i)).trans_le (min_le_left _ _))
            rw [dist_eq_norm] at hd; exact hd.le
          · have : ∃ i, x i ∉ tsupport (ρ.translate (cumEuclidPt τ y i)).toFun := by
              by_contra hall; push Not at hall; exact hx fun i _ => hall i
            rcases this with ⟨i, hi⟩
            have h0c : (∏ j : Fin (k + 1), ((ρ.translate (cumEuclidPt τ y j)).toFun (x j) : ℂ)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i) (by rw [image_eq_zero_of_notMem_tsupport hi, Complex.ofReal_zero])
            have h0r : (∏ j : Fin (k + 1), (ρ.translate (cumEuclidPt τ y j)).toFun (x j)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i) (image_eq_zero_of_notMem_tsupport hi)
            rw [h0c, h0r]; simp
      _ = δ / 2 := by
          rw [integral_mul_const]
          have h1r : (∫ x : Fin (k + 1) → ℝ × ℝ, ∏ i : Fin (k + 1), (ρ.translate (cumEuclidPt τ y i)).toFun (x i)) = 1 := by
            change (∫ x : Fin (k + 1) → ℝ × ℝ, ∏ i : Fin (k + 1),
              (ρ.translate (cumEuclidPt τ y i)).toFun (x i) ∂Measure.pi fun _ => volume) = 1
            rw [integral_fintype_prod_eq_prod fun (i : Fin (k + 1)) (u : ℝ × ℝ) => (ρ.translate (cumEuclidPt τ y i)).toFun u]
            exact Finset.prod_eq_one fun i _ => htr_int i
          rw [h1r, one_mul]
  linarith

/-! ### 2. Global `SO(2)` Invariance `uncondTube_so2_invariant` -/

/-- **Global `SO(2)` Invariance of `uncondTube hm hlam k`** on `ForwardTube2D k`. -/
theorem uncondTube_so2_invariant (k : ℕ) (θ : ℝ) (ζ : Fin k → ℂ × ℂ)
    (hζ : ζ ∈ ForwardTube2D k) (hrot : rot2DCVec k (θ : ℂ) ζ ∈ ForwardTube2D k) :
    uncondTube hm hlam k (rot2DCVec k (θ : ℂ) ζ) = uncondTube hm hlam k ζ := by
  by_cases hk : k = 0
  · subst hk; congr 1; funext j; exact Fin.elim0 j
  by_cases hcos : Real.cos (θ / 2) = 0
  · have hcos_θ : Real.cos θ = -1 := by
      have h1 : Real.cos θ = 2 * (Real.cos (θ / 2)) ^ 2 - 1 := by
        simpa [two_mul, add_halves] using Real.cos_two_mul (θ / 2)
      rw [h1, hcos]; ring
    have hsin_θ : Real.sin θ = 0 := by
      have h1 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        simpa [two_mul, add_halves] using Real.sin_two_mul (θ / 2)
      rw [h1, hcos]; ring
    let j₀ : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    have h1 : |(ζ j₀).2.im| < (ζ j₀).1.re := hζ j₀
    have h2 : |(rot2DC (θ : ℂ) (ζ j₀)).2.im| < (rot2DC (θ : ℂ) (ζ j₀)).1.re := hrot j₀
    have hneg : rot2DC (θ : ℂ) (ζ j₀) = -(ζ j₀) := by
      ext <;> simp [rot2DC, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_θ, hsin_θ]
    rw [hneg] at h2
    have hre : (-(ζ j₀)).1.re = -(ζ j₀).1.re := by simp
    rw [hre] at h2
    linarith [abs_nonneg (ζ j₀).2.im, abs_nonneg (-(ζ j₀)).2.im]
  · let s : ℝ := if 0 < Real.cos (θ / 2) then 1 else -1
    have hs_pos : 0 < s * Real.cos (θ / 2) := by
      dsimp only [s]; split_ifs with h
      · linarith
      · exact mul_pos_of_neg_of_neg (by norm_num) (lt_of_le_of_ne (not_lt.mp h) hcos)
    let τ₀ : Fin k → ℝ := fun _ => s * Real.cos (θ / 2)
    let y₀ : Fin k → ℝ := fun _ => -s * Real.sin (θ / 2)
    have hrot_pt (j : Fin k) : rot2D θ (τ₀ j, y₀ j) = (s * Real.cos (θ / 2), s * Real.sin (θ / 2)) := by
      ext
      · dsimp only [rot2D, τ₀, y₀]
        have h1 : Real.cos θ * (s * Real.cos (θ / 2)) - Real.sin θ * (-s * Real.sin (θ / 2)) =
            s * (Real.cos θ * Real.cos (θ / 2) + Real.sin θ * Real.sin (θ / 2)) := by ring
        rw [h1, ← Real.cos_sub, show θ - θ / 2 = θ / 2 by ring]
      · dsimp only [rot2D, τ₀, y₀]
        have h1 : Real.sin θ * (s * Real.cos (θ / 2)) + Real.cos θ * (-s * Real.sin (θ / 2)) =
            s * (Real.sin θ * Real.cos (θ / 2) - Real.cos θ * Real.sin (θ / 2)) := by ring
        rw [h1, ← Real.sin_sub, show θ - θ / 2 = θ / 2 by ring]
    let Ω_tube : Set (Fin k → ℂ × ℂ) :=
      ForwardTube2D k ∩ (rot2DCVec k (θ : ℂ)) ⁻¹' ForwardTube2D k
    have hΩt_open : IsOpen Ω_tube :=
      (isOpen_forwardTube2D k).inter ((isOpen_forwardTube2D k).preimage (rot2DCVec_differentiable_arg k (θ : ℂ)).continuous)
    let Ω : Set (LCIdx k → ℂ) :=
      RightPolytube (LCIdx k) ∩ (fun w => tubeToLC (rot2DCVec k (θ : ℂ) (lcToTube w))) ⁻¹' RightPolytube (LCIdx k)
    have hlin_diff : Differentiable ℂ (fun w : LCIdx k → ℂ => tubeToLC (rot2DCVec k (θ : ℂ) (lcToTube w))) :=
      (differentiable_tubeToLC k).comp ((rot2DCVec_differentiable_arg k (θ : ℂ)).comp (differentiable_lcToTube k))
    have hΩ_open : IsOpen Ω := isOpen_rightPolytube.inter (isOpen_rightPolytube.preimage hlin_diff.continuous)
    have hΩ_conv : Convex ℝ Ω := by
      have hconv_rp : Convex ℝ (RightPolytube (LCIdx k)) := fun w₁ hw₁ w₂ hw₂ a b ha hb hab ι => by
        change 0 < ((a • w₁ + b • w₂) ι).re
        simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hw₂ ι
        · linarith [mul_pos ha' (hw₁ ι), mul_nonneg hb (hw₂ ι).le]
      let L : (LCIdx k → ℂ) →ₗ[ℝ] (LCIdx k → ℂ) :=
        { toFun := fun w => tubeToLC (rot2DCVec k (θ : ℂ) (lcToTube w))
          map_add' := fun w₁ w₂ => by
            funext ι; rcases ι with ⟨j, b⟩
            cases b <;> simp only [tubeToLC, rot2DCVec, rot2DC, lcToTube, Pi.add_apply, Bool.false_eq_true, ↓reduceIte] <;> ring
          map_smul' := fun r w => by
            funext ι; rcases ι with ⟨j, b⟩
            cases b <;> simp only [tubeToLC, rot2DCVec, rot2DC, lcToTube, Pi.smul_apply, Complex.real_smul,
              RingHom.id_apply, Bool.false_eq_true, ↓reduceIte] <;> ring }
      exact hconv_rp.inter (hconv_rp.linear_preimage L)
    let F₁ : (LCIdx k → ℂ) → ℂ := fun w => uncondTube hm hlam k (rot2DCVec k (θ : ℂ) (lcToTube w))
    let F₂ : (LCIdx k → ℂ) → ℂ := fun w => uncondTube hm hlam k (lcToTube w)
    have hF₁_diff : DifferentiableOn ℂ F₁ Ω := fun w hw => by
      have hmem : rot2DCVec k (θ : ℂ) (lcToTube w) ∈ ForwardTube2D k := by
        rw [← lcToTube_tubeToLC (rot2DCVec k (θ : ℂ) (lcToTube w))]
        exact lcToTube_mem_forwardTube hw.2
      exact ((uncondTube_differentiableOn hm hlam k).differentiableAt ((isOpen_forwardTube2D k).mem_nhds hmem)).comp w
        (((rot2DCVec_differentiable_arg k (θ : ℂ)).comp (differentiable_lcToTube k)) w) |>.differentiableWithinAt
    have hF₂_diff : DifferentiableOn ℂ F₂ Ω := fun w hw =>
      ((uncondTube_differentiableOn hm hlam k).differentiableAt
        ((isOpen_forwardTube2D k).mem_nhds (lcToTube_mem_forwardTube hw.1))).comp w
        (differentiable_lcToTube k w) |>.differentiableWithinAt
    let δ : ℝ := (s * Real.cos (θ / 2)) / 4
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hmem_box (τ y : Fin k → ℝ) (hty : ∀ j, |τ j - τ₀ j| < δ ∧ |y j - y₀ j| < δ) :
        (fun j => ((τ j : ℂ), (y j : ℂ))) ∈ Ω_tube ∧ (∀ j, 0 < τ j ∧ 0 < (rot2D θ (τ j, y j)).1) := by
      have hτ_pos (j : Fin k) : 0 < τ j := by
        have h1 := (abs_lt.mp (hty j).1).1; dsimp only [τ₀, δ] at h1; linarith
      have hrot_pos (j : Fin k) : 0 < (rot2D θ (τ j, y j)).1 := by
        have h1 : (rot2D θ (τ j, y j)).1 - (rot2D θ (τ₀ j, y₀ j)).1 =
            Real.cos θ * (τ j - τ₀ j) - Real.sin θ * (y j - y₀ j) := by simp [rot2D]; ring
        have h2 : |(rot2D θ (τ j, y j)).1 - (rot2D θ (τ₀ j, y₀ j)).1| ≤ |τ j - τ₀ j| + |y j - y₀ j| := by
          rw [h1]
          calc |Real.cos θ * (τ j - τ₀ j) - Real.sin θ * (y j - y₀ j)|
              ≤ |Real.cos θ * (τ j - τ₀ j)| + |Real.sin θ * (y j - y₀ j)| := abs_sub _ _
            _ = |Real.cos θ| * |τ j - τ₀ j| + |Real.sin θ| * |y j - y₀ j| := by rw [abs_mul, abs_mul]
            _ ≤ 1 * |τ j - τ₀ j| + 1 * |y j - y₀ j| :=
                add_le_add (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (abs_nonneg _))
                  (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (abs_nonneg _))
            _ = _ := by ring
        rw [hrot_pt j] at h2
        have hlo := (abs_le.mp h2).1
        have ha := (hty j).1; have hb := (hty j).2
        dsimp only [δ] at ha hb; linarith
      refine ⟨⟨fun j => by change |((y j : ℝ) : ℂ).im| < ((τ j : ℝ) : ℂ).re; simp [hτ_pos j],
        fun j => by
          have hr : rot2DC (θ : ℂ) (((τ j : ℝ) : ℂ), ((y j : ℝ) : ℂ)) =
              (((rot2D θ (τ j, y j)).1 : ℂ), ((rot2D θ (τ j, y j)).2 : ℂ)) := by
            ext <;> simp [rot2DC, rot2D, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          change |(rot2DC (θ : ℂ) (((τ j : ℝ) : ℂ), ((y j : ℝ) : ℂ))).2.im| <
            (rot2DC (θ : ℂ) (((τ j : ℝ) : ℂ), ((y j : ℝ) : ℂ))).1.re
          rw [hr]; simp [hrot_pos j]⟩, fun j => ⟨hτ_pos j, hrot_pos j⟩⟩
    have hH1_cont : ContinuousOn (fun w => uncondTube hm hlam k (rot2DCVec k (θ : ℂ) w)) Ω_tube :=
      (uncondTube_differentiableOn hm hlam k).continuousOn.comp
        (rot2DCVec_differentiable_arg k (θ : ℂ)).continuous.continuousOn fun _ hw => hw.2
    have hH2_cont : ContinuousOn (uncondTube hm hlam k) Ω_tube :=
      (uncondTube_differentiableOn hm hlam k).continuousOn.mono Set.inter_subset_left
    have heq_box : ∀ τ y : Fin k → ℝ, (∀ j, |τ j - τ₀ j| < δ ∧ |y j - y₀ j| < δ) →
        F₁ (tubeToLC (fun j => ((τ j : ℂ), (y j : ℂ)))) = F₂ (tubeToLC (fun j => ((τ j : ℂ), (y j : ℂ)))) := by
      intro τ y hty
      rcases hmem_box τ y hty with ⟨hmem_t, hpos⟩
      have hlim1 := tendsto_euclid_bump_integral hΩt_open hH1_cont τ y hmem_t
      have hlim2 := tendsto_euclid_bump_integral hΩt_open hH2_cont τ y hmem_t
      have hmin_pos : 0 < min (Finset.univ.inf' ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_univ _⟩ τ)
          (Finset.univ.inf' ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_univ _⟩ fun j => (rot2D θ (τ j, y j)).1) :=
        lt_min ((Finset.lt_inf'_iff _).mpr fun j _ => (hpos j).1) ((Finset.lt_inf'_iff _).mpr fun j _ => (hpos j).2)
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / min (Finset.univ.inf' ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_univ _⟩ τ)
          (Finset.univ.inf' ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_univ _⟩ fun j => (rot2D θ (τ j, y j)).1))
      have hev_eq : ∀ᶠ n : ℕ in atTop,
          (let ε : ℝ := (1 : ℝ) / ((n : ℝ) + 1); have hε : 0 < ε := by positivity
           ∫ x : Fin (k + 1) → ℝ × ℝ,
             (∏ i : Fin (k + 1), (((gevreyScaledBump ε hε).fn.translate (cumEuclidPt τ y i)).toFun (x i) : ℂ)) *
               uncondTube hm hlam k (rot2DCVec k (θ : ℂ) (euclidDiffC x))) =
          (let ε : ℝ := (1 : ℝ) / ((n : ℝ) + 1); have hε : 0 < ε := by positivity
           ∫ x : Fin (k + 1) → ℝ × ℝ,
             (∏ i : Fin (k + 1), (((gevreyScaledBump ε hε).fn.translate (cumEuclidPt τ y i)).toFun (x i) : ℂ)) *
               uncondTube hm hlam k (euclidDiffC x)) := by
        refine eventually_atTop.mpr ⟨N₀, fun n hn => ?_⟩
        dsimp only
        let ε : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
        have hε : 0 < ε := by dsimp only [ε]; positivity
        let ρ : TestFnR2 := (gevreyScaledBump ε hε).fn
        let g₁ (i : Fin (k + 1)) : TestFnR2 := ρ.translate (cumEuclidPt τ y i)
        let g₂ (i : Fin (k + 1)) : TestFnR2 := (g₁ i).rotate θ
        have hε_small (j : Fin k) : 2 * ε < τ j ∧ 2 * ε < (rot2D θ (τ j, y j)).1 := by
          have h1 : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have h2 : 2 / min (Finset.univ.inf' ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_univ _⟩ τ)
              (Finset.univ.inf' ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_univ _⟩ fun j => (rot2D θ (τ j, y j)).1) <
              (n : ℝ) + 1 := by linarith
          have h3 := (div_lt_iff₀ hmin_pos).mp h2
          have h4 : 2 * ε < min (Finset.univ.inf' ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_univ _⟩ τ)
              (Finset.univ.inf' ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_univ _⟩ fun j => (rot2D θ (τ j, y j)).1) := by
            dsimp only [ε]; rw [mul_one_div, div_lt_iff₀ (by positivity)]; linarith
          exact ⟨lt_of_lt_of_le (lt_of_lt_of_le h4 (min_le_left _ _)) (Finset.inf'_le _ (Finset.mem_univ j)),
            lt_of_lt_of_le (lt_of_lt_of_le h4 (min_le_right _ _)) (Finset.inf'_le (f := fun j => (rot2D θ (τ j, y j)).1) (Finset.mem_univ j))⟩
        have hord1 : ∀ x : Fin (k + 1) → ℝ × ℝ, (∀ i, x i ∈ tsupport (g₁ i).toFun) →
            ∀ j : Fin k, (x j.castSucc).1 < (x j.succ).1 := fun x hx j => by
          have habs (i : Fin (k + 1)) : |(x i).1 - (cumEuclidPt τ y i).1| ≤ ε / 2 :=
            (closure_minimal (fun u hu => (gevreyScaledBump_abs_le_half hε hu).1)
              (isClosed_le (continuous_fst.sub continuous_const).abs continuous_const)) (hx i)
          have hcd := (cumEuclidPt_diff τ y j).1
          linarith [(abs_le.mp (habs j.succ)).1, (abs_le.mp (habs j.castSucc)).2, (hε_small j).1]
        have hord2 : ∀ x : Fin (k + 1) → ℝ × ℝ, (∀ i, x i ∈ tsupport (g₂ i).toFun) →
            ∀ j : Fin k, (x j.castSucc).1 < (x j.succ).1 := fun x hx j => by
          have habs (i : Fin (k + 1)) : |(x i).1 - (rot2D θ (cumEuclidPt τ y i)).1| ≤ ε :=
            (closure_minimal (fun u hu => by
              have hraw := gevreyScaledBump_abs_le_half hε hu
              have hdiff : u.1 - (rot2D θ (cumEuclidPt τ y i)).1 =
                  Real.cos θ * ((rot2D (-θ) u).1 - (cumEuclidPt τ y i).1) -
                  Real.sin θ * ((rot2D (-θ) u).2 - (cumEuclidPt τ y i).2) := by
                have hu_eq : u.1 = (rot2D θ (rot2D (-θ) u)).1 := congr_arg Prod.fst (rot2D_neg_cancel θ u).symm
                rw [hu_eq]; simp [rot2D]; ring
              change |u.1 - (rot2D θ (cumEuclidPt τ y i)).1| ≤ ε
              rw [hdiff]
              calc |_ - _| ≤ |Real.cos θ| * |(rot2D (-θ) u).1 - (cumEuclidPt τ y i).1| +
                    |Real.sin θ| * |(rot2D (-θ) u).2 - (cumEuclidPt τ y i).2| := by
                      rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
                _ ≤ 1 * (ε / 2) + 1 * (ε / 2) := add_le_add
                    (mul_le_mul (Real.abs_cos_le_one θ) hraw.1 (abs_nonneg _) zero_le_one)
                    (mul_le_mul (Real.abs_sin_le_one θ) hraw.2 (abs_nonneg _) zero_le_one)
                _ = ε := by ring)
              (isClosed_le (continuous_fst.sub continuous_const).abs continuous_const)) (hx i)
          have hcd : (rot2D θ (cumEuclidPt τ y j.succ)).1 - (rot2D θ (cumEuclidPt τ y j.castSucc)).1 =
              (rot2D θ (τ j, y j)).1 := by
            simp only [rot2D]; have h1 := (cumEuclidPt_diff τ y j).1; have h2 := (cumEuclidPt_diff τ y j).2
            rw [← h1, ← h2]; ring
          linarith [(abs_le.mp (habs j.succ)).1, (abs_le.mp (habs j.castSucc)).2, (hε_small j).2]
        have hrot_S : phi4R2HDSchwinger m hm lam hlam (k + 1) g₂ = phi4R2HDSchwinger m hm lam hlam (k + 1) g₁ :=
          phi4R2HDSchwinger_rotate hm hlam θ (k + 1) g₁
        have hm1 : ((phi4R2HDSchwinger m hm lam hlam (k + 1) g₁ : ℝ) : ℂ) =
            ∫ x : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), ((g₁ i).toFun (x i) : ℂ)) *
              uncondTube hm hlam k (euclidDiffC x) := uncondTube_euclid_match hm hlam k g₁ hord1
        have hm2 : ((phi4R2HDSchwinger m hm lam hlam (k + 1) g₂ : ℝ) : ℂ) =
            ∫ x : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), ((g₂ i).toFun (x i) : ℂ)) *
              uncondTube hm hlam k (euclidDiffC x) := uncondTube_euclid_match hm hlam k g₂ hord2
        have hEqInt : ∫ x : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), ((g₂ i).toFun (x i) : ℂ)) *
              uncondTube hm hlam k (euclidDiffC x) =
            ∫ x : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), ((g₁ i).toFun (x i) : ℂ)) *
              uncondTube hm hlam k (euclidDiffC x) := by
          rw [← hm2, ← hm1, hrot_S]
        let eRot : (Fin (k + 1) → ℝ × ℝ) ≃ᵐ (Fin (k + 1) → ℝ × ℝ) :=
          MeasurableEquiv.piCongrRight fun _ => (rot2DHomeomorph θ).toMeasurableEquiv
        have hmp : MeasurePreserving eRot volume volume :=
          MeasureTheory.measurePreserving_pi _ _ fun _ => measurePreserving_rot2D θ
        rw [← hEqInt]; symm; rw [← hmp.integral_comp' (f := eRot)]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        dsimp only
        have heRot (i : Fin (k + 1)) : eRot z i = rot2D θ (z i) := rfl
        have hg2_apply (i : Fin (k + 1)) : (g₂ i).toFun (eRot z i) = (g₁ i).toFun (z i) := by
          rw [heRot i]; change (g₁ i).toFun (rot2D (-θ) (rot2D θ (z i))) = (g₁ i).toFun (z i)
          rw [rot2D_cancel_neg]
        have heuclid_rot : euclidDiffC (eRot z) = rot2DCVec k (θ : ℂ) (euclidDiffC z) := by
          funext j; ext <;> simp only [euclidDiffC, rot2DCVec, rot2DC, heRot, rot2D,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin] <;> push_cast <;> ring
        rw [show (∏ i : Fin (k + 1), ((g₂ i).toFun (eRot z i) : ℂ)) =
            ∏ i : Fin (k + 1), ((g₁ i).toFun (z i) : ℂ) from
            Finset.prod_congr rfl fun i _ => by rw [hg2_apply i], heuclid_rot]
      have hEqLim := tendsto_nhds_unique (hlim1.congr' hev_eq) hlim2
      simpa only [F₁, F₂, lcToTube_tubeToLC] using hEqLim
    have hmem₀ : tubeToLC (fun j => ((τ₀ j : ℂ), (y₀ j : ℂ))) ∈ Ω := by
      have h0 := (hmem_box τ₀ y₀ fun j => ⟨by simpa using hδ, by simpa using hδ⟩).1
      refine ⟨tubeToLC_mem_rightPolytube h0.1, ?_⟩
      change tubeToLC (rot2DCVec k (θ : ℂ) (lcToTube (tubeToLC (fun j => ((τ₀ j : ℂ), (y₀ j : ℂ)))))) ∈ RightPolytube (LCIdx k)
      rw [lcToTube_tubeToLC]; exact tubeToLC_mem_rightPolytube h0.2
    have hF_eq := lc_eqOn_of_realBox hΩ_open hΩ_conv hF₁_diff hF₂_diff hδ hmem₀ heq_box
    have hζ_mem : tubeToLC ζ ∈ Ω := ⟨tubeToLC_mem_rightPolytube hζ, by
      change tubeToLC (rot2DCVec k (θ : ℂ) (lcToTube (tubeToLC ζ))) ∈ RightPolytube (LCIdx k)
      rw [lcToTube_tubeToLC]; exact tubeToLC_mem_rightPolytube hrot⟩
    simpa only [F₁, F₂, lcToTube_tubeToLC] using hF_eq hζ_mem

end SymmetriesBase

end

end SymmetryPhysics.QFT2D.Phi42D
