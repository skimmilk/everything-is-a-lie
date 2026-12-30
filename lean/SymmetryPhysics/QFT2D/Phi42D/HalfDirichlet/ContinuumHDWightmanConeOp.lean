/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDWightmanConeOpBase

/-!
# Semigroup Law, Sharp Contraction, and Strong Continuity on the 2D Forward Tube

Establishes the full operator-semigroup properties of `dirHDConeClosedC hMB w hw` on
`closedEuclidTube2D = {(w₀, w₁) ∈ ℂ² | |Im w₁| ≤ Re w₀}`:

1. `eqOn_euclidTube2D_of_minkowski`: general 2D forward-tube identity theorem from the Minkowski
   boundary `{(i t, a) | t, a ∈ ℝ}`.
2. `dirHDConeClosedC_add`: semigroup law `T(w₁ + w₂) = T(w₁) ∘L T(w₂)` on all of `closedEuclidTube2D`.
3. `dirHDConeClosedC_norm_sq`, `dirHDConeClosedC_norm_le`, `dirHDForwardCone_contraction`:
   exact spectral norm-squared formula, sharp contraction bound `‖dirHDConeClosedC hMB w hw‖ ≤ 1`,
   and real forward-cone contraction `‖e^{-t H - s P} u‖ ≤ ‖u‖` for all `|s| ≤ t`.
4. `dirHDConeClosedC_strongContinuous`, `dirHDConeClosedC_inner_differentiableOn`,
   `dirHDConeClosedC_vacuum`: strong continuity up to the entire closed cone and Minkowski boundary
   `e^{-i t H} U_a^ℂ`, Fréchet holomorphy on `euclidTube2D`, and vacuum invariance.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

/-- **2D Forward-Tube Identity Theorem from the Minkowski Boundary:**
two functions holomorphic on `euclidTube2D` and continuous on `closedEuclidTube2D` that agree on
all Minkowski points `(i t, a)` (`t, a ∈ ℝ`) agree everywhere on `euclidTube2D`. -/
theorem eqOn_euclidTube2D_of_minkowski {F G : ℂ × ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F euclidTube2D)
    (hG_diff : DifferentiableOn ℂ G euclidTube2D)
    (hF_cont : ContinuousOn F closedEuclidTube2D)
    (hG_cont : ContinuousOn G closedEuclidTube2D)
    (hmink : ∀ t a : ℝ, F (I * (t : ℂ), (a : ℂ)) = G (I * (t : ℂ), (a : ℂ))) :
    Set.EqOn F G euclidTube2D := by
  have hreal_a {s : ℂ} (hs : 0 < s.re) (a : ℝ) : F (s, (a : ℂ)) = G (s, (a : ℂ)) := by
    let H : ℂ → ℂ := fun ζ => F (-I * ζ, (a : ℂ)) - G (-I * ζ, (a : ℂ))
    have hH_diff : DifferentiableOn ℂ H SymmetryPhysics.Spacetime.Wightman.upperHalfPlaneSet := fun ζ hζ => by
      have hm : (-I * ζ, (a : ℂ)) ∈ euclidTube2D := by
        change |(a : ℂ).im| < (-I * ζ).re; simpa using (show 0 < ζ.im from hζ)
      have hmap : DifferentiableAt ℂ (fun z : ℂ => (-I * z, (a : ℂ))) ζ := by fun_prop
      have hdF := (hF_diff.differentiableAt (isOpen_euclidTube2D.mem_nhds hm)).comp ζ hmap
      have hdG := (hG_diff.differentiableAt (isOpen_euclidTube2D.mem_nhds hm)).comp ζ hmap
      exact (hdF.sub hdG).differentiableWithinAt
    have hH_cont : ContinuousOn H {ζ : ℂ | 0 ≤ ζ.im} := by
      have h1 := hF_cont.comp ((continuous_const.mul continuous_id).prodMk continuous_const).continuousOn
        fun ζ hζ => by change |(a : ℂ).im| ≤ (-I * ζ).re; simpa using (show 0 ≤ ζ.im from hζ)
      have h2 := hG_cont.comp ((continuous_const.mul continuous_id).prodMk continuous_const).continuousOn
        fun ζ hζ => by change |(a : ℂ).im| ≤ (-I * ζ).re; simpa using (show 0 ≤ ζ.im from hζ)
      exact h1.sub h2
    have hH_real (t : ℝ) : H (t : ℂ) = 0 := by
      dsimp only [H]
      have heq : -I * (t : ℂ) = I * ((-t : ℝ) : ℂ) := by push_cast; ring
      rw [heq, hmink (-t) a, sub_self]
    have h0 := SymmetryPhysics.Spacetime.Wightman.eqOn_zero_upperHalfPlane_of_real_interval_zero
      (g := H) (a := -1) (b := 1) (by norm_num) hH_diff
      (hH_cont.mono fun ζ hζ => by rcases hζ with h | h; exact (show 0 < ζ.im from h).le; exact h.1.ge)
      (fun t _ => hH_real t) (I * s) (by simpa [SymmetryPhysics.Spacetime.Wightman.upperHalfPlaneSet] using hs)
    have hrot : -I * (I * s) = s := by rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    dsimp only [H] at h0; rw [hrot] at h0; exact sub_eq_zero.mp h0
  intro w hw
  have hs : 0 < w.1.re := (abs_nonneg _).trans_lt hw
  let S : Set ℂ := {ζ : ℂ | |ζ.im| < w.1.re}
  have hS_open : IsOpen S := isOpen_lt Complex.continuous_im.abs continuous_const
  have hS_conv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    change |(a • x + b • y).im| < w.1.re
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    have h1 : |a * x.im + b * y.im| ≤ a * |x.im| + b * |y.im| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    have h2 : a * |x.im| + b * |y.im| < a * w.1.re + b * w.1.re := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp only [zero_add] at hab; subst hab; simpa using (show |y.im| < w.1.re from hy)
      · nlinarith [show |x.im| < w.1.re from hx, show |y.im| < w.1.re from hy]
    linarith [show a * w.1.re + b * w.1.re = w.1.re by nlinarith]
  have hF1 : DifferentiableOn ℂ (fun ζ => F (w.1, ζ)) S := fun ζ hζ =>
    ((hF_diff.differentiableAt (isOpen_euclidTube2D.mem_nhds hζ)).comp ζ
      (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => (w.1, z)) ζ)).differentiableWithinAt
  have hG1 : DifferentiableOn ℂ (fun ζ => G (w.1, ζ)) S := fun ζ hζ =>
    ((hG_diff.differentiableAt (isOpen_euclidTube2D.mem_nhds hζ)).comp ζ
      (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => (w.1, z)) ζ)).differentiableWithinAt
  have hfreq : ∃ᶠ ζ in 𝓝[≠] (0 : ℂ), F (w.1, ζ) = G (w.1, ζ) := by
    rw [Filter.frequently_iff]; intro U hU
    rw [nhdsWithin, Filter.mem_inf_principal] at hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨((ε / 2 : ℝ) : ℂ), hball ?_ ?_, hreal_a hs (ε / 2)⟩
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
    · exact Complex.ofReal_ne_zero.mpr (by positivity)
  exact (hF1.analyticOnNhd hS_open).eqOn_of_preconnected_of_frequently_eq
    (hG1.analyticOnNhd hS_open) hS_conv.isPreconnected (by simpa [S] using hs) hfreq hw

section ConeSemigroup

variable {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
variable (hMB : DirichletHDMonotoneAndBounded m hm lam hlam)

private lemma minkowski_mem_closedEuclidTube2D (t a : ℝ) :
    (I * (t : ℂ), (a : ℂ)) ∈ closedEuclidTube2D := by
  change |(a : ℂ).im| ≤ (I * (t : ℂ)).re; simp

open Classical in
/-- Fréchet holomorphy of `w ↦ ⟪u, dirHDConeClosedC hMB w h v⟫_ℂ` on `euclidTube2D`. -/
theorem dirHDConeClosedC_inner_differentiableOn (u v : DirHDOSHilbertC m hm lam hlam hMB) :
    DifferentiableOn ℂ (fun w : ℂ × ℂ => if h : w ∈ closedEuclidTube2D then
      ⟪u, dirHDConeClosedC hMB w h v⟫_ℂ else 0) euclidTube2D :=
  (dirHDConeForm_differentiableOn hMB u v).congr fun w hw => by
    rw [dif_pos (euclidTube2D_subset_closed hw), dirHDConeClosedC_inner]

/-- **Semigroup Law on `closedEuclidTube2D`:** `T(w₁ + w₂) = T(w₁) ∘L T(w₂)`. -/
theorem dirHDConeClosedC_add {w₁ w₂ : ℂ × ℂ} (h₁ : w₁ ∈ closedEuclidTube2D)
    (h₂ : w₂ ∈ closedEuclidTube2D) :
    dirHDConeClosedC hMB (w₁ + w₂) (closedEuclidTube2D_add h₁ h₂) =
      (dirHDConeClosedC hMB w₁ h₁).comp (dirHDConeClosedC hMB w₂ h₂) := by
  have hstep1 {z₁ : ℂ × ℂ} (hz₁ : z₁ ∈ euclidTube2D) (t₂ a₂ : ℝ) :
      dirHDConeClosedC hMB (z₁ + (I * (t₂ : ℂ), (a₂ : ℂ)))
        (closedEuclidTube2D_add (euclidTube2D_subset_closed hz₁) (minkowski_mem_closedEuclidTube2D t₂ a₂)) =
      (dirHDConeClosedC hMB z₁ (euclidTube2D_subset_closed hz₁)).comp
        (dirHDConeClosedC hMB (I * (t₂ : ℂ), (a₂ : ℂ)) (minkowski_mem_closedEuclidTube2D t₂ a₂)) := by
    refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => ?_
    set v' := dirHDConeClosedC hMB (I * (t₂ : ℂ), (a₂ : ℂ)) (minkowski_mem_closedEuclidTube2D t₂ a₂) v
    have heq := eqOn_euclidTube2D_of_minkowski
      (F := fun z => dirHDConeForm hMB (z + (I * (t₂ : ℂ), (a₂ : ℂ))) u v)
      (G := fun z => dirHDConeForm hMB z u v')
      ((dirHDConeForm_differentiableOn hMB u v).comp (differentiableOn_id.add (differentiableOn_const _))
        fun z hz => by change |(z.2 + (a₂ : ℂ)).im| < (z.1 + I * (t₂ : ℂ)).re; simpa using (show |z.2.im| < z.1.re from hz))
      (dirHDConeForm_differentiableOn hMB u v')
      ((dirHDConeForm_continuousOn hMB u v).comp (continuousOn_id.add continuousOn_const)
        fun z hz => closedEuclidTube2D_add hz (minkowski_mem_closedEuclidTube2D t₂ a₂))
      (dirHDConeForm_continuousOn hMB u v')
      (fun t₁ a₁ => by
        have hadd_p : (I * (t₁ : ℂ), (a₁ : ℂ)) + (I * (t₂ : ℂ), (a₂ : ℂ)) =
            (I * ((t₁ + t₂ : ℝ) : ℂ), ((a₁ + a₂ : ℝ) : ℂ)) := by
          ext
          · simp; ring
          · simp
        rw [hadd_p, ← dirHDConeClosedC_inner hMB (minkowski_mem_closedEuclidTube2D (t₁ + t₂) (a₁ + a₂)),
          ← dirHDConeClosedC_inner hMB (minkowski_mem_closedEuclidTube2D t₁ a₁),
          dirHDConeClosedC_minkowski_eq, dirHDConeClosedC_minkowski_eq]
        dsimp only [v']; rw [dirHDConeClosedC_minkowski_eq]
        have hu := dirHDSpacetimeUnitaryC_add hMB t₁ a₁ t₂ a₂ v
        change ⟪u, dirHDSpacetimeUnitaryC m hm lam hlam hMB (t₁ + t₂) (a₁ + a₂) v⟫_ℂ =
          ⟪u, dirHDSpacetimeUnitaryC m hm lam hlam hMB t₁ a₁
            (dirHDSpacetimeUnitaryC m hm lam hlam hMB t₂ a₂ v)⟫_ℂ
        exact congr_arg (fun x => ⟪u, x⟫_ℂ) hu) hz₁
    rw [ContinuousLinearMap.comp_apply, dirHDConeClosedC_inner, dirHDConeClosedC_inner]
    exact heq
  have hadj_move {z₁ : ℂ × ℂ} (hz₁ : z₁ ∈ closedEuclidTube2D) (u x : DirHDOSHilbertC m hm lam hlam hMB) :
      ⟪u, dirHDConeClosedC hMB z₁ hz₁ x⟫_ℂ =
        ⟪dirHDConeClosedC hMB (starRingEnd ℂ z₁.1, -(starRingEnd ℂ z₁.2))
          (closedEuclidTube2D_adj hz₁) u, x⟫_ℂ := by
    have h1 := dirHDConeClosedC_adjoint hMB (closedEuclidTube2D_adj hz₁) u x
    have hinv : (starRingEnd ℂ (starRingEnd ℂ z₁.1), -(starRingEnd ℂ (-(starRingEnd ℂ z₁.2)))) = z₁ := by
      ext <;> simp
    have hT : dirHDConeClosedC hMB (starRingEnd ℂ (starRingEnd ℂ z₁.1), -(starRingEnd ℂ (-(starRingEnd ℂ z₁.2))))
        (closedEuclidTube2D_adj (closedEuclidTube2D_adj hz₁)) = dirHDConeClosedC hMB z₁ hz₁ := by
      congr 1
    rw [hT] at h1; exact h1.symm
  have hstep2 {z₁ z₂ : ℂ × ℂ} (hz₁ : z₁ ∈ euclidTube2D) (hz₂ : z₂ ∈ euclidTube2D) :
      dirHDConeClosedC hMB (z₁ + z₂)
        (closedEuclidTube2D_add (euclidTube2D_subset_closed hz₁) (euclidTube2D_subset_closed hz₂)) =
      (dirHDConeClosedC hMB z₁ (euclidTube2D_subset_closed hz₁)).comp
        (dirHDConeClosedC hMB z₂ (euclidTube2D_subset_closed hz₂)) := by
    refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => ?_
    set u' := dirHDConeClosedC hMB (starRingEnd ℂ z₁.1, -(starRingEnd ℂ z₁.2))
      (closedEuclidTube2D_adj (euclidTube2D_subset_closed hz₁)) u
    have hinner_rhs (z : ℂ × ℂ) (hz : z ∈ closedEuclidTube2D) :
        ⟪u, dirHDConeClosedC hMB z₁ (euclidTube2D_subset_closed hz₁) (dirHDConeClosedC hMB z hz v)⟫_ℂ =
          dirHDConeForm hMB z u' v := by
      rw [hadj_move, dirHDConeClosedC_inner]
    have heq := eqOn_euclidTube2D_of_minkowski
      (F := fun z => dirHDConeForm hMB (z₁ + z) u v)
      (G := fun z => dirHDConeForm hMB z u' v)
      ((dirHDConeForm_differentiableOn hMB u v).comp ((differentiableOn_const _).add differentiableOn_id)
        fun z hz => by
          change |(z₁.2 + z.2).im| < (z₁.1 + z.1).re
          rw [Complex.add_im, Complex.add_re]
          exact (abs_add_le _ _).trans_lt (add_lt_add hz₁ hz))
      (dirHDConeForm_differentiableOn hMB u' v)
      ((dirHDConeForm_continuousOn hMB u v).comp (continuousOn_const.add continuousOn_id)
        fun z hz => closedEuclidTube2D_add (euclidTube2D_subset_closed hz₁) hz)
      (dirHDConeForm_continuousOn hMB u' v)
      (fun t₂ a₂ => by
        have h := congr_arg (fun T => ⟪u, T v⟫_ℂ) (hstep1 hz₁ t₂ a₂)
        simp only [ContinuousLinearMap.comp_apply] at h
        rw [dirHDConeClosedC_inner, hinner_rhs] at h; exact h) hz₂
    rw [ContinuousLinearMap.comp_apply, dirHDConeClosedC_inner, hinner_rhs]; exact heq
  -- Extend from `euclidTube2D` to `closedEuclidTube2D` by sending `ε → 0⁺`
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => ?_
  have h1_open (n : ℕ) : (w₁.1 + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ), w₁.2) ∈ euclidTube2D := by
    change |w₁.2.im| < (w₁.1 + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)).re
    simp only [Complex.add_re, Complex.ofReal_re]
    have : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    linarith [show |w₁.2.im| ≤ w₁.1.re from h₁]
  have h2_open (n : ℕ) : (w₂.1 + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ), w₂.2) ∈ euclidTube2D := by
    change |w₂.2.im| < (w₂.1 + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)).re
    simp only [Complex.add_re, Complex.ofReal_re]
    have : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    linarith [show |w₂.2.im| ≤ w₂.1.re from h₂]
  have ht2 : Tendsto (fun n : ℕ => (w₂.1 + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ), w₂.2)) atTop (𝓝 w₂) := by
    have h0 : Tendsto (fun n : ℕ => w₂.1 + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 w₂.1) := by
      simpa using tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)
    exact h0.prodMk_nhds tendsto_const_nhds
  have ht1 : Tendsto (fun m' : ℕ => (w₁.1 + ((1 / ((m' : ℝ) + 1) : ℝ) : ℂ), w₁.2)) atTop (𝓝 w₁) := by
    have h0 : Tendsto (fun m' : ℕ => w₁.1 + ((1 / ((m' : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 w₁.1) := by
      simpa using tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)
    exact h0.prodMk_nhds tendsto_const_nhds
  have hfix1 (m' : ℕ) :
      dirHDConeForm hMB ((w₁.1 + ((1 / ((m' : ℝ) + 1) : ℝ) : ℂ), w₁.2) + w₂) u v =
      dirHDConeForm hMB (w₁.1 + ((1 / ((m' : ℝ) + 1) : ℝ) : ℂ), w₁.2) u (dirHDConeClosedC hMB w₂ h₂ v) := by
    set u_m := dirHDConeClosedC hMB (starRingEnd ℂ (w₁.1 + ((1 / ((m' : ℝ) + 1) : ℝ) : ℂ)), -(starRingEnd ℂ w₁.2))
      (closedEuclidTube2D_adj (euclidTube2D_subset_closed (h1_open m'))) u
    have hseq (n : ℕ) :
        dirHDConeForm hMB ((w₁.1 + ((1 / ((m' : ℝ) + 1) : ℝ) : ℂ), w₁.2) +
            (w₂.1 + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ), w₂.2)) u v =
        dirHDConeForm hMB (w₂.1 + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ), w₂.2) u_m v := by
      have h := congr_arg (fun T => ⟪u, T v⟫_ℂ) (hstep2 (h1_open m') (h2_open n))
      simp only [ContinuousLinearMap.comp_apply] at h
      rw [dirHDConeClosedC_inner, hadj_move, dirHDConeClosedC_inner] at h
      exact h
    have hL := ((dirHDConeForm_continuousOn hMB u v).continuousWithinAt
      (closedEuclidTube2D_add (euclidTube2D_subset_closed (h1_open m')) h₂)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_const_nhds.add ht2)
        (Eventually.of_forall fun n => closedEuclidTube2D_add (euclidTube2D_subset_closed (h1_open m'))
          (euclidTube2D_subset_closed (h2_open n))))
    have hR := ((dirHDConeForm_continuousOn hMB u_m v).continuousWithinAt h₂).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht2
        (Eventually.of_forall fun n => euclidTube2D_subset_closed (h2_open n)))
    have heq := tendsto_nhds_unique (hL.congr hseq) hR
    rw [heq, ← dirHDConeClosedC_inner hMB h₂]
    dsimp only [u_m]
    rw [← hadj_move (z₁ := (w₁.1 + ((1 / ((m' : ℝ) + 1) : ℝ) : ℂ), w₁.2))
      (euclidTube2D_subset_closed (h1_open m')), dirHDConeClosedC_inner]
  have hL := ((dirHDConeForm_continuousOn hMB u v).continuousWithinAt (closedEuclidTube2D_add h₁ h₂)).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (ht1.add tendsto_const_nhds)
      (Eventually.of_forall fun m' => closedEuclidTube2D_add (euclidTube2D_subset_closed (h1_open m')) h₂))
  have hR := ((dirHDConeForm_continuousOn hMB u (dirHDConeClosedC hMB w₂ h₂ v)).continuousWithinAt h₁).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht1
      (Eventually.of_forall fun m' => euclidTube2D_subset_closed (h1_open m')))
  rw [ContinuousLinearMap.comp_apply, dirHDConeClosedC_inner, dirHDConeClosedC_inner]
  exact tendsto_nhds_unique (hL.congr hfix1) hR

/-- **Exact Norm-Squared Identity:** `‖dirHDConeClosedC hMB w hw u‖² = ∫ exp(-2 Re w₀ E - 2 Im w₁ p) ∂μ_u`. -/
theorem dirHDConeClosedC_norm_sq {w : ℂ × ℂ} (hw : w ∈ closedEuclidTube2D)
    (u : DirHDOSHilbertC m hm lam hlam hMB) :
    ‖dirHDConeClosedC hMB w hw u‖ ^ 2 =
      ∫ z, Real.exp (-2 * w.1.re * z.re - 2 * w.2.im * z.im) ∂(dirHDDiagMeasure hMB u) := by
  have hnorm : ((‖dirHDConeClosedC hMB w hw u‖ ^ 2 : ℝ) : ℂ) =
      ⟪dirHDConeClosedC hMB w hw u, dirHDConeClosedC hMB w hw u⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; simp [Complex.ofReal_pow]
  rw [dirHDConeClosedC_adjoint, ← ContinuousLinearMap.comp_apply, ← dirHDConeClosedC_add,
    dirHDConeClosedC_inner_self] at hnorm
  have hker (z : ℂ) : coneExpKernel ((starRingEnd ℂ w.1, -(starRingEnd ℂ w.2)) + w) z =
      ((Real.exp (-2 * w.1.re * z.re - 2 * w.2.im * z.im) : ℝ) : ℂ) := by
    unfold coneExpKernel; rw [Complex.ofReal_exp]; congr 1
    have h1 : starRingEnd ℂ w.1 + w.1 = ((2 * w.1.re : ℝ) : ℂ) := by
      rw [add_comm, Complex.add_conj]
    have h2 : -(starRingEnd ℂ w.2) + w.2 = ((2 * w.2.im : ℝ) : ℂ) * I := by
      have := Complex.sub_conj w.2; linear_combination this
    simp only [Prod.fst_add, Prod.snd_add, h1, h2]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  simp_rw [hker] at hnorm
  have hint : Integrable (fun z : ℂ => Real.exp (-2 * w.1.re * z.re - 2 * w.2.im * z.im))
      (dirHDDiagMeasure hMB u) := by
    have : IsFiniteMeasure (dirHDDiagMeasure hMB u) := inferInstance
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop)
      ((dirHDSpectralMeasure_ae_forward_cone hMB u).mono fun z hz => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        have h1 : -(w.2.im * z.im) ≤ |w.2.im| * |z.im| := by rw [← abs_mul]; exact neg_le_abs _
        have h2 : |w.2.im| * |z.im| ≤ w.1.re * z.re :=
          mul_le_mul hw hz (abs_nonneg _) ((abs_nonneg _).trans hw)
        linarith)
  change ((‖dirHDConeClosedC hMB w hw u‖ ^ 2 : ℝ) : ℂ) =
    ∫ z, Complex.ofRealCLM (Real.exp (-2 * w.1.re * z.re - 2 * w.2.im * z.im)) ∂(dirHDDiagMeasure hMB u) at hnorm
  rw [Complex.ofRealCLM.integral_comp_comm hint] at hnorm
  exact Complex.ofReal_injective hnorm

/-- **Sharp Contraction Bound:** `‖dirHDConeClosedC hMB w hw‖ ≤ 1` on all of `closedEuclidTube2D`. -/
theorem dirHDConeClosedC_norm_le {w : ℂ × ℂ} (hw : w ∈ closedEuclidTube2D) :
    ‖dirHDConeClosedC hMB w hw‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul]
  have hsq : ‖dirHDConeClosedC hMB w hw u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [dirHDConeClosedC_norm_sq]
    have : IsFiniteMeasure (dirHDDiagMeasure hMB u) := inferInstance
    have hae_le : ∀ᵐ z ∂(dirHDDiagMeasure hMB u), Real.exp (-2 * w.1.re * z.re - 2 * w.2.im * z.im) ≤ 1 :=
      (dirHDSpectralMeasure_ae_forward_cone hMB u).mono fun z hz => by
        rw [Real.exp_le_one_iff]
        have h1 : -(w.2.im * z.im) ≤ |w.2.im| * |z.im| := by rw [← abs_mul]; exact neg_le_abs _
        have h2 : |w.2.im| * |z.im| ≤ w.1.re * z.re :=
          mul_le_mul hw hz (abs_nonneg _) ((abs_nonneg _).trans hw)
        linarith
    calc _ ≤ ∫ _ : ℂ, (1 : ℝ) ∂(dirHDDiagMeasure hMB u) := integral_mono_ae
          ((integrable_const (1 : ℝ)).mono' (by fun_prop)
            (hae_le.mono fun z hz => by rwa [Real.norm_of_nonneg (Real.exp_pos _).le]))
          (integrable_const 1) hae_le
      _ = ‖u‖ ^ 2 := by simp [dirHDDiagMeasure_univ_real]
  nlinarith [norm_nonneg (dirHDConeClosedC hMB w hw u), norm_nonneg u]

/-- **Real Forward Light-Cone Contraction:** for all `t, s ∈ ℝ` with `|s| ≤ t`,
`e^{-t H - s P} = dirHDConeClosedC hMB (t, i s)` is a contraction on `DirHDOSHilbertC`. -/
theorem dirHDForwardCone_contraction {t s : ℝ} (hts : |s| ≤ t)
    (u : DirHDOSHilbertC m hm lam hlam hMB) :
    ‖dirHDConeClosedC hMB ((t : ℂ), I * (s : ℂ)) (by simpa [closedEuclidTube2D] using hts) u‖ ≤ ‖u‖ :=
  ((dirHDConeClosedC hMB _ _).le_opNorm u).trans
    (mul_le_of_le_one_left (norm_nonneg u) (dirHDConeClosedC_norm_le hMB _))

/-- **Strong Continuity up to the Closed Cone and Minkowski Boundary:**
`w ↦ dirHDConeClosedC hMB w.1 w.2 u` is continuous on `{w : ℂ × ℂ // |w.2.im| ≤ w.1.re}`. -/
theorem dirHDConeClosedC_strongContinuous (u : DirHDOSHilbertC m hm lam hlam hMB) :
    Continuous (fun w : {w : ℂ × ℂ // w ∈ closedEuclidTube2D} => dirHDConeClosedC hMB w.1 w.2 u) := by
  rw [continuous_iff_continuousAt]; intro w₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  set μ := dirHDDiagMeasure hMB u
  have : IsFiniteMeasure μ := inferInstance
  have hsq (w : {w : ℂ × ℂ // w ∈ closedEuclidTube2D}) :
      ‖dirHDConeClosedC hMB w.1 w.2 u - dirHDConeClosedC hMB w₀.1 w₀.2 u‖ ^ 2 =
        ∫ z, ‖coneExpKernel w.1 z - coneExpKernel w₀.1 z‖ ^ 2 ∂μ := by
    have hnorm : ((‖dirHDConeClosedC hMB w.1 w.2 u - dirHDConeClosedC hMB w₀.1 w₀.2 u‖ ^ 2 : ℝ) : ℂ) =
        ⟪dirHDConeClosedC hMB w.1 w.2 u - dirHDConeClosedC hMB w₀.1 w₀.2 u,
          dirHDConeClosedC hMB w.1 w.2 u - dirHDConeClosedC hMB w₀.1 w₀.2 u⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; simp [Complex.ofReal_pow]
    rw [inner_sub_left, inner_sub_right, inner_sub_right] at hnorm
    have hcross (a b : {w : ℂ × ℂ // w ∈ closedEuclidTube2D}) :
        ⟪dirHDConeClosedC hMB a.1 a.2 u, dirHDConeClosedC hMB b.1 b.2 u⟫_ℂ =
          ∫ z, starRingEnd ℂ (coneExpKernel a.1 z) * coneExpKernel b.1 z ∂μ := by
      rw [dirHDConeClosedC_adjoint, ← ContinuousLinearMap.comp_apply, ← dirHDConeClosedC_add,
        dirHDConeClosedC_inner_self]
      refine integral_congr_ae (ae_of_all _ fun z => ?_); dsimp only
      rw [coneExpKernel_add, ← coneExpKernel_conj]
    rw [hcross w w, hcross w w₀, hcross w₀ w, hcross w₀ w₀] at hnorm
    have hi (a b : {w : ℂ × ℂ // w ∈ closedEuclidTube2D}) :
        Integrable (fun z => starRingEnd ℂ (coneExpKernel a.1 z) * coneExpKernel b.1 z) μ :=
      (integrable_const (1 : ℝ)).mono' (by unfold coneExpKernel; fun_prop)
        ((dirHDSpectralMeasure_ae_forward_cone hMB u).mono fun z hz => by
          rw [norm_mul, RCLike.norm_conj]
          exact mul_le_one₀ (coneExpKernel_norm_le_one a.2 hz) (norm_nonneg _) (coneExpKernel_norm_le_one b.2 hz))
    have hsub3 :
        (∫ z, (starRingEnd ℂ (coneExpKernel w.1 z) * coneExpKernel w.1 z -
            starRingEnd ℂ (coneExpKernel w.1 z) * coneExpKernel w₀.1 z) ∂μ) -
          (∫ z, (starRingEnd ℂ (coneExpKernel w₀.1 z) * coneExpKernel w.1 z -
            starRingEnd ℂ (coneExpKernel w₀.1 z) * coneExpKernel w₀.1 z) ∂μ) =
        ∫ z, ((starRingEnd ℂ (coneExpKernel w.1 z) * coneExpKernel w.1 z -
            starRingEnd ℂ (coneExpKernel w.1 z) * coneExpKernel w₀.1 z) -
          (starRingEnd ℂ (coneExpKernel w₀.1 z) * coneExpKernel w.1 z -
            starRingEnd ℂ (coneExpKernel w₀.1 z) * coneExpKernel w₀.1 z)) ∂μ :=
      (integral_sub ((hi w w).sub (hi w w₀)) ((hi w₀ w).sub (hi w₀ w₀))).symm
    rw [← integral_sub (hi w w) (hi w w₀), ← integral_sub (hi w₀ w) (hi w₀ w₀), hsub3] at hnorm
    have hpt (z : ℂ) :
        (starRingEnd ℂ (coneExpKernel w.1 z) * coneExpKernel w.1 z -
          starRingEnd ℂ (coneExpKernel w.1 z) * coneExpKernel w₀.1 z) -
        (starRingEnd ℂ (coneExpKernel w₀.1 z) * coneExpKernel w.1 z -
          starRingEnd ℂ (coneExpKernel w₀.1 z) * coneExpKernel w₀.1 z) =
        ((‖coneExpKernel w.1 z - coneExpKernel w₀.1 z‖ ^ 2 : ℝ) : ℂ) := by
      have h1 := RCLike.conj_mul (coneExpKernel w.1 z - coneExpKernel w₀.1 z)
      rw [map_sub] at h1
      simpa [RCLike.ofReal_eq_complex_ofReal] using (by linear_combination h1)
    simp_rw [hpt] at hnorm
    have hint_r : Integrable (fun z : ℂ => ‖coneExpKernel w.1 z - coneExpKernel w₀.1 z‖ ^ 2) μ :=
      (integrable_const (4 : ℝ)).mono' (by unfold coneExpKernel; fun_prop)
        ((dirHDSpectralMeasure_ae_forward_cone hMB u).mono fun z hz => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h1 : ‖coneExpKernel w.1 z - coneExpKernel w₀.1 z‖ ≤ 2 :=
            (norm_sub_le _ _).trans (by linarith [coneExpKernel_norm_le_one w.2 hz, coneExpKernel_norm_le_one w₀.2 hz])
          nlinarith [norm_nonneg (coneExpKernel w.1 z - coneExpKernel w₀.1 z)])
    change ((‖dirHDConeClosedC hMB w.1 w.2 u - dirHDConeClosedC hMB w₀.1 w₀.2 u‖ ^ 2 : ℝ) : ℂ) =
      ∫ z, Complex.ofRealCLM (‖coneExpKernel w.1 z - coneExpKernel w₀.1 z‖ ^ 2) ∂μ at hnorm
    rw [Complex.ofRealCLM.integral_comp_comm hint_r] at hnorm
    exact Complex.ofReal_injective hnorm
  have hcont_sq : Continuous (fun w : {w : ℂ × ℂ // w ∈ closedEuclidTube2D} =>
      ∫ z, ‖coneExpKernel w.1 z - coneExpKernel w₀.1 z‖ ^ 2 ∂μ) :=
    continuous_of_dominated (bound := fun _ => (4 : ℝ))
      (fun w => by unfold coneExpKernel; fun_prop)
      (fun w => (dirHDSpectralMeasure_ae_forward_cone hMB u).mono fun z hz => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 : ‖coneExpKernel w.1 z - coneExpKernel w₀.1 z‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by linarith [coneExpKernel_norm_le_one w.2 hz, coneExpKernel_norm_le_one w₀.2 hz])
        nlinarith [norm_nonneg (coneExpKernel w.1 z - coneExpKernel w₀.1 z)])
      (integrable_const 4) (ae_of_all _ fun z => by unfold coneExpKernel; fun_prop)
  have ht_sq : Tendsto (fun w : {w : ℂ × ℂ // w ∈ closedEuclidTube2D} =>
      ‖dirHDConeClosedC hMB w.1 w.2 u - dirHDConeClosedC hMB w₀.1 w₀.2 u‖ ^ 2) (𝓝 w₀) (𝓝 0) := by
    simp_rw [hsq]; simpa using hcont_sq.tendsto w₀
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp ht_sq

/-- **Vacuum Invariance** under the full 2D forward-tube contraction semigroup. -/
theorem dirHDConeClosedC_vacuum {w : ℂ × ℂ} (hw : w ∈ closedEuclidTube2D) :
    dirHDConeClosedC hMB w hw (dirHDOSVacuumC m hm lam hlam hMB) = dirHDOSVacuumC m hm lam hlam hMB := by
  set Ω := dirHDOSVacuumC m hm lam hlam hMB
  have hΩ_norm : ‖Ω‖ = 1 := dirHDOSVacuumC_norm hMB
  have hΩ_mu : dirHDDiagMeasure hMB Ω = Measure.dirac (0 : ℂ) := by
    refine Spacetime.Wigner.measure_eq_of_complexFourier_eq fun ζ => ?_
    rw [← dirHDDiagMeasure_fourier, integral_dirac]
    have hfix : dirHDSpacetimeU hMB ζ Ω = Ω := by
      dsimp only [dirHDSpacetimeU, dirHDSpacetimeUnitaryC]
      change dirHDTimeUnitaryC m hm lam hlam hMB (-ζ.re)
        (dirHDSpaceUnitaryC m hm lam hlam hMB ζ.im Ω) = Ω
      have hsp : dirHDSpaceUnitaryC m hm lam hlam hMB ζ.im Ω = Ω := by
        change HilbertComplexification.complexifyCLM (dirHDSpaceCLM m hm lam hlam hMB ζ.im)
            (HilbertComplexification.ofReal (dirHDOSVacuum m hm lam hlam hMB)) =
          HilbertComplexification.ofReal (dirHDOSVacuum m hm lam hlam hMB)
        rw [HilbertComplexification.complexifyCLM_ofReal]
        congr 1; exact dirHDSpaceUnitary_vacuum hMB ζ.im
      rw [hsp]; exact dirHDTimeUnitaryC_vacuum hMB (-ζ.re)
    rw [hfix, inner_self_eq_norm_sq_to_K, hΩ_norm]; simp
  have hinner : ⟪Ω, dirHDConeClosedC hMB w hw Ω⟫_ℂ = 1 := by
    rw [dirHDConeClosedC_inner_self, hΩ_mu, integral_dirac]; simp [coneExpKernel]
  have hnorm_le : ‖dirHDConeClosedC hMB w hw Ω‖ ≤ 1 := by
    have := ((dirHDConeClosedC hMB w hw).le_opNorm Ω).trans
      (mul_le_of_le_one_left (norm_nonneg Ω) (dirHDConeClosedC_norm_le hMB hw))
    rwa [hΩ_norm] at this
  have hsq : ‖dirHDConeClosedC hMB w hw Ω - Ω‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), hΩ_norm, one_pow, show RCLike.re ⟪dirHDConeClosedC hMB w hw Ω, Ω⟫_ℂ = 1 by
      rw [← inner_conj_symm, hinner]; simp]
    nlinarith [norm_nonneg (dirHDConeClosedC hMB w hw Ω)]
  have hzero : ‖dirHDConeClosedC hMB w hw Ω - Ω‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

end ConeSemigroup

end

end SymmetryPhysics.QFT2D.Phi42D
