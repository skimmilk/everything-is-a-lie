/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDWightmanTwoPoint

/-!
# 2D Real Jost Points, Multivariable Identity Theorem, and Total-Reversal Symmetry

Establishes the 2D real Jost-point identity theorem and total-reversal (`CPT`-type) symmetry on
the `m`-variable Bargmann–Hall–Wightman extended tube `ExtendedTube2D m`:

1. **2D Real Jost Points (`IsJostPoint2D`, `jostToMink2D`, `jostPoint2D_rot_mem_forwardTube`,
   `jostPoint2D_mem_extendedTube2D`, `isPreconnected_extendedTube2D`):**
   proves that `rot2DC (-π / 2)` maps every right-spacelike 2D Jost tuple `|t_k| < a_k` into
   `ForwardTube2D m` (sending purely spatial tuples `(0, a_k)` directly to positive Euclidean times
   `(a_k, 0)`), and proves that `ExtendedTube2D m` is preconnected.
2. **Multivariable Jost-Point Identity Theorem (`extendedTube2D_eqOn_of_jost`):**
   proves via complex-slice connectedness and polydisc real-imaginary uniqueness that any two
   Fréchet-holomorphic functions on `ExtendedTube2D m` agreeing on all 2D real Jost points agree
   identically on `ExtendedTube2D m`.
3. **Total-Reversal (`CPT`-Type) Symmetry on `ExtendedTube2D m` (`totalReversal2D`,
   `bhwExtend2D_total_reversal_symmetry`):**
   proves unconditionally that total reversal `z_k ↦ -z_{m-1-k}` preserves `ExtendedTube2D m`
   (matching the 2-point swap `z ↦ -z` at `m = 1`, whereas non-reversal permutations of `n ≥ 3`
   points mix signs of difference coordinates and map into permuted extended tubes) and lifts
   Jost-point total-reversal invariance to all of `ExtendedTube2D m`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

/-! ### 1. 2D Real Jost Points and Connectedness of `ExtendedTube2D m` -/

/-- A real 1+1D Minkowski separation tuple `ξ : Fin m → ℝ × ℝ` (`ξ k = (t_k, a_k)`) is a
right-spacelike **2D Jost point** iff `∀ k, |t_k| < a_k`. -/
def IsJostPoint2D (m : ℕ) (ξ : Fin m → ℝ × ℝ) : Prop :=
  ∀ k : Fin m, |(ξ k).1| < (ξ k).2

/-- Embeds a real Minkowski separation tuple `ξ : Fin m → ℝ × ℝ` as `(i t_k, a_k) ∈ (ℂ × ℂ)^m`. -/
def jostToMink2D {m : ℕ} (ξ : Fin m → ℝ × ℝ) : Fin m → ℂ × ℂ :=
  fun k => (I * ((ξ k).1 : ℂ), ((ξ k).2 : ℂ))

lemma rot2DC_neg_half_pi_mink (t a : ℝ) :
    rot2DC (-(Real.pi / 2 : ℝ) : ℂ) (I * (t : ℂ), (a : ℂ)) = ((a : ℂ), -I * (t : ℂ)) := by
  unfold rot2DC
  have hc : Complex.cos (-((Real.pi / 2 : ℝ) : ℂ)) = 0 := by
    rw [Complex.cos_neg, ← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
  have hs : Complex.sin (-((Real.pi / 2 : ℝ) : ℂ)) = -1 := by
    rw [Complex.sin_neg, ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
  rw [hc, hs]; apply Prod.ext <;> ring

/-- Every 2D real Jost point is rotated into `ForwardTube2D m` by `rot2DC (-π / 2)` (with purely
spatial tuples `(0, a_k)` landing directly on positive Euclidean times `(a_k, 0)`), hence lies in
`ExtendedTube2D m`. -/
theorem jostPoint2D_rot_mem_forwardTube {m : ℕ} {ξ : Fin m → ℝ × ℝ} (hξ : IsJostPoint2D m ξ) :
    rot2DCVec m (-(Real.pi / 2 : ℝ) : ℂ) (jostToMink2D ξ) ∈ ForwardTube2D m := fun k => by
  change rot2DC (-(Real.pi / 2 : ℝ) : ℂ) (I * ((ξ k).1 : ℂ), ((ξ k).2 : ℂ)) ∈ euclidTube2D
  rw [rot2DC_neg_half_pi_mink]
  change |(-I * ((ξ k).1 : ℂ)).im| < ((ξ k).2 : ℂ).re
  simpa using hξ k

theorem jostPoint2D_mem_extendedTube2D {m : ℕ} {ξ : Fin m → ℝ × ℝ} (hξ : IsJostPoint2D m ξ) :
    jostToMink2D ξ ∈ ExtendedTube2D m :=
  ⟨(-(Real.pi / 2 : ℝ) : ℂ), jostPoint2D_rot_mem_forwardTube hξ⟩

lemma isPreconnected_extendedTube2D (m : ℕ) : IsPreconnected (ExtendedTube2D m) := by
  have hFT_conv : Convex ℝ (ForwardTube2D m) := by
    intro x hx y hy a b ha hb hab k
    change |((a • x + b • y) k).2.im| < ((a • x + b • y) k).1.re
    simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Complex.add_im, Complex.add_re, Complex.real_smul, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]
    have h1 : |a * (x k).2.im + b * (y k).2.im| ≤ a * |(x k).2.im| + b * |(y k).2.im| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab; subst hab; simpa using (show |(y k).2.im| < (y k).1.re from hy k)
    · nlinarith [show |(x k).2.im| < (x k).1.re from hx k, show |(y k).2.im| < (y k).1.re from hy k]
  have himg : ExtendedTube2D m = (fun p : ℂ × (Fin m → ℂ × ℂ) => rot2DCVec m (-p.1) p.2) ''
      ((Set.univ : Set ℂ) ×ˢ ForwardTube2D m) := by
    ext z; constructor
    · rintro ⟨α, hα⟩
      refine ⟨(α, rot2DCVec m α z), ⟨Set.mem_univ _, hα⟩, ?_⟩
      simp [rot2DCVec_add, rot2DCVec_zero]
    · rintro ⟨⟨α, ζ⟩, ⟨_, hζ⟩, rfl⟩
      exact ⟨α, by simpa [rot2DCVec_add, rot2DCVec_zero] using hζ⟩
  rw [himg]
  have hcont : Continuous (fun p : ℂ × (Fin m → ℂ × ℂ) => rot2DCVec m (-p.1) p.2) :=
    continuous_pi fun k => by
      unfold rot2DCVec rot2DC
      exact (((Complex.continuous_cos.comp continuous_fst.neg).mul (continuous_fst.comp ((continuous_apply k).comp continuous_snd))).sub
        ((Complex.continuous_sin.comp continuous_fst.neg).mul (continuous_snd.comp ((continuous_apply k).comp continuous_snd)))).prodMk
        (((Complex.continuous_sin.comp continuous_fst.neg).mul (continuous_fst.comp ((continuous_apply k).comp continuous_snd))).add
        ((Complex.continuous_cos.comp continuous_fst.neg).mul (continuous_snd.comp ((continuous_apply k).comp continuous_snd))))
  exact (convex_univ.prod hFT_conv).isPreconnected.image _ hcont.continuousOn

/-! ### 2. Multivariable Identity Theorem and 2D Real Jost-Point Identity Theorem -/

/-- Multivariable identity theorem on any open preconnected set `U` in a complex normed space `E`:
a Fréchet-holomorphic function `H : E → ℂ` vanishing on a neighborhood of a point `z₀ ∈ U`
vanishes identically on `U`. -/
private lemma eqOn_zero_of_eventuallyEq_zero_normed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hU_open : IsOpen U) (hU_conn : IsPreconnected U) {H : E → ℂ}
    (hH : DifferentiableOn ℂ H U) {z₀ : E} (hz₀ : z₀ ∈ U) (hev : H =ᶠ[𝓝 z₀] 0) :
    Set.EqOn H 0 U := by
  let Z : Set E := {z ∈ U | H =ᶠ[𝓝 z] 0}
  have hZ_open : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]; intro z ⟨hzU, hz0⟩
    have hmem : {w | H w = 0} ∩ U ∈ 𝓝 z := Filter.inter_mem hz0 (hU_open.mem_nhds hzU)
    obtain ⟨V, hV_sub, hV_open, hzV⟩ := mem_nhds_iff.mp hmem
    refine Filter.mem_of_superset (hV_open.mem_nhds hzV) fun w hw => ⟨(hV_sub hw).2, ?_⟩
    exact Filter.eventually_of_mem (hV_open.mem_nhds hw) fun y hy => (hV_sub hy).1
  have hZ_closed_in : ∀ z ∈ U, z ∈ closure Z → z ∈ Z := by
    intro z hzU hzcl
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open z hzU
    obtain ⟨z₁, hz₁Z, hz₁B⟩ := Metric.mem_closure_iff.mp hzcl r hr
    have hball_zero : ∀ z₂ ∈ Metric.ball z r, H z₂ = 0 := by
      intro z₂ hz₂B
      let line : ℂ → E := fun t => z₁ + t • (z₂ - z₁)
      have hline_diff : Differentiable ℂ line :=
        (differentiable_const z₁).add (differentiable_id.smul_const (z₂ - z₁))
      let W : Set ℂ := line ⁻¹' Metric.ball z r
      have hW_open : IsOpen W := Metric.isOpen_ball.preimage hline_diff.continuous
      have hW_conv : Convex ℝ W := by
        intro s₁ hs₁ s₂ hs₂ a b ha hb hab
        change line (a • s₁ + b • s₂) ∈ Metric.ball z r
        have hlin : line (a • s₁ + b • s₂) = a • line s₁ + b • line s₂ := by
          dsimp only [line]
          have h1 : (a • s₁ + b • s₂) • (z₂ - z₁) = a • (s₁ • (z₂ - z₁)) + b • (s₂ • (z₂ - z₁)) := by
            simp only [add_smul, Complex.real_smul, mul_smul]; rfl
          rw [h1, smul_add, smul_add]
          have hsum : a • z₁ + b • z₁ = z₁ := by rw [← add_smul, hab, one_smul]
          calc z₁ + (a • (s₁ • (z₂ - z₁)) + b • (s₂ • (z₂ - z₁)))
              = (a • z₁ + b • z₁) + (a • (s₁ • (z₂ - z₁)) + b • (s₂ • (z₂ - z₁))) := by rw [hsum]
            _ = _ := by abel
        rw [hlin]
        exact (convex_ball z r) hs₁ hs₂ ha hb hab
      have h0W : (0 : ℂ) ∈ W := by simpa [W, line, dist_comm] using hz₁B
      have h1W : (1 : ℂ) ∈ W := by simpa [W, line] using hz₂B
      have hg_diff : DifferentiableOn ℂ (H ∘ line) W :=
        hH.comp hline_diff.differentiableOn fun t ht => hball ht
      have hg_ev : (H ∘ line) =ᶠ[𝓝 (0 : ℂ)] 0 := by
        have hcont : ContinuousAt line 0 := hline_diff.continuous.continuousAt
        have h0 : line 0 = z₁ := by simp [line]
        rw [← h0] at hz₁Z
        exact hcont.eventually hz₁Z.2
      have h1eq := (hg_diff.analyticOnNhd hW_open).eqOn_of_preconnected_of_eventuallyEq
        (analyticOnNhd_const (v := 0)) hW_conv.isPreconnected h0W hg_ev h1W
      simpa [line] using h1eq
    exact ⟨hzU, Filter.eventually_of_mem (Metric.ball_mem_nhds z hr) hball_zero⟩
  have hcompl_open : IsOpen (U \ Z) := by
    rw [isOpen_iff_mem_nhds]; intro z ⟨hzU, hznZ⟩
    have hnotcl : z ∉ closure Z := fun hcl => hznZ (hZ_closed_in z hzU hcl)
    refine Filter.mem_of_superset (Filter.inter_mem (hU_open.mem_nhds hzU)
      (isClosed_closure.isOpen_compl.mem_nhds hnotcl)) fun w ⟨hwU, hwncl⟩ =>
      ⟨hwU, fun hwZ => hwncl (subset_closure hwZ)⟩
  have hsub : U ⊆ Z := by
    have hdisj : (U ∩ (Z ∩ (U \ Z))).Nonempty → False := by
      rintro ⟨_, _, h1, _, h2⟩; exact h2 h1
    by_contra hnot
    obtain ⟨w, hwU, hwnZ⟩ := Set.not_subset.mp hnot
    have hcov : U ⊆ Z ∪ (U \ Z) := fun x hx => by by_cases hxZ : x ∈ Z; exact Or.inl hxZ; exact Or.inr ⟨hx, hxZ⟩
    exact hdisj (hU_conn Z (U \ Z) hZ_open hcompl_open hcov ⟨z₀, hz₀, hz₀, hev⟩ ⟨w, hwU, hwU, hwnZ⟩)
  intro z hz; exact (hsub hz).2.self_of_nhds

private lemma analytic_zero_on_polydisc_of_real_imag {m : ℕ} {f : (Fin m → ℂ × ℂ) → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hf : DifferentiableOn ℂ f {w | ∀ k, ‖(w k).1 - 1‖ < δ ∧ ‖(w k).2‖ < δ})
    (hreal : ∀ w : Fin m → ℂ × ℂ, (∀ k, ‖(w k).1 - 1‖ < δ ∧ ‖(w k).2‖ < δ) →
      (∀ k, (w k).1.im = 0 ∧ (w k).2.re = 0) → f w = 0) :
    ∀ w : Fin m → ℂ × ℂ, (∀ k, ‖(w k).1 - 1‖ < δ ∧ ‖(w k).2‖ < δ) → f w = 0 := by
  have hind : ∀ j : ℕ, j ≤ m → ∀ w : Fin m → ℂ × ℂ,
      (∀ k, ‖(w k).1 - 1‖ < δ ∧ ‖(w k).2‖ < δ) →
      (∀ k : Fin m, j ≤ k.1 → (w k).1.im = 0 ∧ (w k).2.re = 0) → f w = 0 := by
    intro j
    induction j with
    | zero => intro _ w hw hr; exact hreal w hw fun k => hr k (Nat.zero_le _)
    | succ j ih =>
      intro hjm w hw hr
      let k₀ : Fin m := ⟨j, hjm⟩
      have hstep1 : ∀ y : ℝ, |y| < δ → f (Function.update w k₀ ((w k₀).1, I * (y : ℂ))) = 0 := by
        intro y hy
        let w_y (s : ℂ) : Fin m → ℂ × ℂ := Function.update w k₀ (s, I * (y : ℂ))
        have hwy_in (s : ℂ) (hs : ‖s - 1‖ < δ) : ∀ k, ‖(w_y s k).1 - 1‖ < δ ∧ ‖(w_y s k).2‖ < δ := fun k => by
          by_cases hk : k = k₀
          · subst hk; simp [w_y, hs, hy]
          · simp [w_y, hk, hw k]
        have hopen : IsOpen (Metric.ball (1 : ℂ) δ) := Metric.isOpen_ball
        have hdiff_s : DifferentiableOn ℂ (fun s => f (w_y s)) (Metric.ball (1 : ℂ) δ) := fun s hs => by
          have hs' : ‖s - 1‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
          have hP_open : IsOpen {u : Fin m → ℂ × ℂ | ∀ k, ‖(u k).1 - 1‖ < δ ∧ ‖(u k).2‖ < δ} := by
            have : {u : Fin m → ℂ × ℂ | ∀ k, ‖(u k).1 - 1‖ < δ ∧ ‖(u k).2‖ < δ} =
                ⋂ k : Fin m, {u | ‖(u k).1 - 1‖ < δ} ∩ {u | ‖(u k).2‖ < δ} := by ext u; simp
            rw [this]
            exact isOpen_iInter_of_finite fun k =>
              (isOpen_lt (((continuous_fst.comp (continuous_apply k)).sub continuous_const).norm) continuous_const).inter
              (isOpen_lt ((continuous_snd.comp (continuous_apply k)).norm) continuous_const)
          have hmap : DifferentiableAt ℂ w_y s := differentiableAt_pi.mpr fun k => by
            by_cases hk : k = k₀
            · subst hk; simp only [w_y, Function.update_self]; fun_prop
            · simp only [w_y, Function.update_of_ne hk]; fun_prop
          exact ((hf.differentiableAt (hP_open.mem_nhds (hwy_in s hs'))).comp s hmap).differentiableWithinAt
        have hfreq : ∃ᶠ s in 𝓝[≠] (1 : ℂ), f (w_y s) = 0 := by
          rw [Filter.frequently_iff]; intro U hU
          rw [nhdsWithin, Filter.mem_inf_principal] at hU
          obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
          let t := min (ε / 2) (δ / 2)
          have ht : 0 < t := lt_min (half_pos hε) (half_pos hδ)
          refine ⟨((1 + t : ℝ) : ℂ), hball ?_ ?_, ?_⟩
          · rw [Metric.mem_ball, dist_eq_norm, show ((1 + t : ℝ) : ℂ) - 1 = (t : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_of_nonneg ht.le]
            exact (min_le_left _ _).trans_lt (half_lt_self hε)
          · intro h1; have := congr_arg Complex.re h1; simp at this; linarith
          · refine ih (by omega) (w_y ((1 + t : ℝ) : ℂ)) (hwy_in _ ?_) (fun k hk => ?_)
            · rw [show ((1 + t : ℝ) : ℂ) - 1 = (t : ℂ) by push_cast; ring, Complex.norm_real,
                Real.norm_of_nonneg ht.le]
              exact (min_le_right _ _).trans_lt (half_lt_self hδ)
            · by_cases heq : k = k₀
              · subst heq; simp [w_y]
              · have hge : j + 1 ≤ k.1 := by have : k.1 ≠ j := fun h => heq (Fin.ext h); omega
                simpa [w_y, heq] using hr k hge
        exact (hdiff_s.analyticOnNhd hopen).eqOn_of_preconnected_of_frequently_eq
          (analyticOnNhd_const (v := 0)) (convex_ball (1 : ℂ) δ).isPreconnected
          (Metric.mem_ball_self hδ) hfreq (by simpa [Metric.mem_ball, dist_eq_norm] using (hw k₀).1)
      let w_z (z : ℂ) : Fin m → ℂ × ℂ := Function.update w k₀ ((w k₀).1, z)
      have hwz_in (z : ℂ) (hz : ‖z‖ < δ) : ∀ k, ‖(w_z z k).1 - 1‖ < δ ∧ ‖(w_z z k).2‖ < δ := fun k => by
        by_cases hk : k = k₀
        · subst hk; simp [w_z, (hw k₀).1, hz]
        · simp [w_z, hk, hw k]
      have hopen : IsOpen (Metric.ball (0 : ℂ) δ) := Metric.isOpen_ball
      have hdiff_z : DifferentiableOn ℂ (fun z => f (w_z z)) (Metric.ball (0 : ℂ) δ) := fun z hz => by
        have hz' : ‖z‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hz
        have hP_open : IsOpen {u : Fin m → ℂ × ℂ | ∀ k, ‖(u k).1 - 1‖ < δ ∧ ‖(u k).2‖ < δ} := by
          have : {u : Fin m → ℂ × ℂ | ∀ k, ‖(u k).1 - 1‖ < δ ∧ ‖(u k).2‖ < δ} =
              ⋂ k : Fin m, {u | ‖(u k).1 - 1‖ < δ} ∩ {u | ‖(u k).2‖ < δ} := by ext u; simp
          rw [this]
          exact isOpen_iInter_of_finite fun k =>
            (isOpen_lt (((continuous_fst.comp (continuous_apply k)).sub continuous_const).norm) continuous_const).inter
            (isOpen_lt ((continuous_snd.comp (continuous_apply k)).norm) continuous_const)
        have hmap : DifferentiableAt ℂ w_z z := differentiableAt_pi.mpr fun k => by
          by_cases hk : k = k₀
          · subst hk; simp only [w_z, Function.update_self]; fun_prop
          · simp only [w_z, Function.update_of_ne hk]; fun_prop
        exact ((hf.differentiableAt (hP_open.mem_nhds (hwz_in z hz'))).comp z hmap).differentiableWithinAt
      have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f (w_z z) = 0 := by
        rw [Filter.frequently_iff]; intro U hU
        rw [nhdsWithin, Filter.mem_inf_principal] at hU
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
        let y := min (ε / 2) (δ / 2)
        have hy : 0 < y := lt_min (half_pos hε) (half_pos hδ)
        refine ⟨I * (y : ℂ), hball ?_ ?_, hstep1 y (by rw [abs_of_pos hy]; exact (min_le_right _ _).trans_lt (half_lt_self hδ))⟩
        · rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg hy.le]
          exact (min_le_left _ _).trans_lt (half_lt_self hε)
        · exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne')
      have heq := (hdiff_z.analyticOnNhd hopen).eqOn_of_preconnected_of_frequently_eq
        (analyticOnNhd_const (v := 0)) (convex_ball (0 : ℂ) δ).isPreconnected
        (Metric.mem_ball_self hδ) hfreq (by simpa [Metric.mem_ball, dist_zero_right] using (hw k₀).2)
      simpa [w_z] using heq
  exact fun w hw => hind m le_rfl w hw fun k hk => absurd k.2 (not_lt.mpr hk)

/-- **2D Real Jost-Point Identity Theorem:**
two holomorphic functions `F, G` on `ExtendedTube2D m` that agree on all real right-spacelike 2D
Jost points `jostToMink2D ξ` (`IsJostPoint2D m ξ`) agree identically everywhere on `ExtendedTube2D m`. -/
theorem extendedTube2D_eqOn_of_jost {m : ℕ} {F G : (Fin m → ℂ × ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (ExtendedTube2D m)) (hG : DifferentiableOn ℂ G (ExtendedTube2D m))
    (hjost : ∀ ξ : Fin m → ℝ × ℝ, IsJostPoint2D m ξ → F (jostToMink2D ξ) = G (jostToMink2D ξ)) :
    Set.EqOn F G (ExtendedTube2D m) := by
  let H : (Fin m → ℂ × ℂ) → ℂ := fun z => F z - G z
  have hH_diff : DifferentiableOn ℂ H (ExtendedTube2D m) := hF.sub hG
  let w₀ : Fin m → ℂ × ℂ := fun _ => ((1 : ℂ), (0 : ℂ))
  let z₀ : Fin m → ℂ × ℂ := rot2DCVec m ((Real.pi / 2 : ℝ) : ℂ) w₀
  have hz₀_mem : z₀ ∈ ExtendedTube2D m := by
    refine ⟨(-(Real.pi / 2 : ℝ) : ℂ), ?_⟩
    simp only [z₀, rot2DCVec_add, neg_add_cancel, rot2DCVec_zero]
    intro k; simp [w₀, euclidTube2D]
  let P : Set (Fin m → ℂ × ℂ) := {w | ∀ k, ‖(w k).1 - 1‖ < (1 / 4 : ℝ) ∧ ‖(w k).2‖ < (1 / 4 : ℝ)}
  have hP_sub : P ⊆ ForwardTube2D m := fun w hw k => by
    change |(w k).2.im| < (w k).1.re
    have h1 := (Complex.abs_re_le_norm ((w k).1 - 1)).trans_lt (hw k).1
    have h2 := (Complex.abs_im_le_norm (w k).2).trans_lt (hw k).2
    have hre : 3 / 4 < (w k).1.re := by
      have := (abs_lt.mp h1).1; simp at this; linarith
    linarith
  let H' : (Fin m → ℂ × ℂ) → ℂ := fun w => H (rot2DCVec m ((Real.pi / 2 : ℝ) : ℂ) w)
  have hH'_diff : DifferentiableOn ℂ H' P := fun w hw => by
    have hm : rot2DCVec m ((Real.pi / 2 : ℝ) : ℂ) w ∈ ExtendedTube2D m :=
      rot2DCVec_mem_extendedTube2D _ (forwardTube2D_subset_extendedTube2D m (hP_sub hw))
    exact ((hH_diff.differentiableAt ((isOpen_extendedTube2D m).mem_nhds hm)).comp w
      (rot2DCVec_differentiable_arg m _).differentiableAt).differentiableWithinAt
  have hH'_zero : ∀ w ∈ P, H' w = 0 := analytic_zero_on_polydisc_of_real_imag (by norm_num) hH'_diff fun w hw hri => by
    let ξ : Fin m → ℝ × ℝ := fun k => (-(w k).2.im, (w k).1.re)
    have hξ : IsJostPoint2D m ξ := fun k => by
      dsimp only [ξ]; rw [abs_neg]
      have h1 := (Complex.abs_re_le_norm ((w k).1 - 1)).trans_lt (hw k).1
      have h2 := (Complex.abs_im_le_norm (w k).2).trans_lt (hw k).2
      have hre : 3 / 4 < (w k).1.re := by
        have := (abs_lt.mp h1).1; simp at this; linarith
      linarith
    have hrot : rot2DCVec m ((Real.pi / 2 : ℝ) : ℂ) w = jostToMink2D ξ := by
      funext k
      have hw1 : (w k).1 = ((w k).1.re : ℂ) := Complex.ext rfl (hri k).1
      have hw2 : (w k).2 = -I * ((-(w k).2.im : ℝ) : ℂ) := Complex.ext (by simp [(hri k).2]) (by simp)
      change rot2DC ((Real.pi / 2 : ℝ) : ℂ) (w k) = (I * ((-(w k).2.im : ℝ) : ℂ), ((w k).1.re : ℂ))
      rw [show w k = ((w k).1, (w k).2) from rfl, hw1, hw2, ← rot2DC_neg_half_pi_mink, rot2DC_add]
      simp [rot2DC_zero]
    dsimp only [H', H]; rw [hrot, hjost ξ hξ, sub_self]
  have hP_open : IsOpen P := by
    have : P = ⋂ k : Fin m, {u : Fin m → ℂ × ℂ | ‖(u k).1 - 1‖ < (1 / 4 : ℝ)} ∩
        {u : Fin m → ℂ × ℂ | ‖(u k).2‖ < (1 / 4 : ℝ)} := by ext u; simp [P]
    rw [this]
    exact isOpen_iInter_of_finite fun k =>
      (isOpen_lt (((continuous_fst.comp (continuous_apply k)).sub continuous_const).norm) continuous_const).inter
      (isOpen_lt ((continuous_snd.comp (continuous_apply k)).norm) continuous_const)
  have hV_nhds : (rot2DCVec m (-(Real.pi / 2 : ℝ) : ℂ) ⁻¹' P) ∈ 𝓝 z₀ :=
    (hP_open.preimage (rot2DCVec_differentiable_arg m _).continuous).mem_nhds (by
      change rot2DCVec m (-(Real.pi / 2 : ℝ) : ℂ) z₀ ∈ P
      simp only [z₀, rot2DCVec_add, neg_add_cancel, rot2DCVec_zero]
      intro k; simp [w₀])
  have hev : H =ᶠ[𝓝 z₀] 0 := Filter.eventually_of_mem hV_nhds fun z hz => by
    have h1 := hH'_zero (rot2DCVec m (-(Real.pi / 2 : ℝ) : ℂ) z) hz
    dsimp only [H'] at h1
    simpa [rot2DCVec_add, rot2DCVec_zero] using h1
  have hH_zero : Set.EqOn H 0 (ExtendedTube2D m) :=
    eqOn_zero_of_eventuallyEq_zero_normed (isOpen_extendedTube2D m) (isPreconnected_extendedTube2D m)
      hH_diff hz₀_mem hev
  intro z hz; exact sub_eq_zero.mp (hH_zero hz)

/-! ### 3. Total-Reversal (`CPT`-Type) Symmetry on `ExtendedTube2D m` -/

/-- Total-reversal map `z_k ↦ -z_{m-1-k}` on `(ℂ × ℂ)^m`, induced on difference variables
`ζ_k = x_{k+1} - x_k` by reversing all `n = m + 1` points `(x_1, …, x_n) ↦ (x_n, …, x_1)`.
At `m = 1` (`n = 2`), this is the two-point swap `z ↦ -z`. -/
def totalReversal2D (m : ℕ) (z : Fin m → ℂ × ℂ) : Fin m → ℂ × ℂ :=
  fun k => -(z (Fin.rev k))

lemma totalReversal2D_maps_extendedTube2D (m : ℕ) :
    Set.MapsTo (totalReversal2D m) (ExtendedTube2D m) (ExtendedTube2D m) := by
  rintro z ⟨α, hα⟩
  refine ⟨α + (Real.pi : ℂ), fun k => ?_⟩
  change rot2DC (α + (Real.pi : ℂ)) (-(z (Fin.rev k))) ∈ euclidTube2D
  rw [← rot2DC_add, rot2DC_pi, neg_neg]
  exact hα (Fin.rev k)

lemma totalReversal2D_differentiable (m : ℕ) : Differentiable ℂ (totalReversal2D m) :=
  differentiable_pi.mpr fun k => (differentiable_apply (Fin.rev k)).neg

/-- **Total-Reversal (`CPT`-Type) Symmetry on `ExtendedTube2D m`:**
if a holomorphic `SO(2)`-invariant `m`-variable Wightman tube function `W` on `ForwardTube2D m`
leaves `bhwExtend2D W` invariant under `totalReversal2D m` on all real 2D Jost points, then
`bhwExtend2D W (totalReversal2D m z) = bhwExtend2D W z` identically on `ExtendedTube2D m`.
(Note: for `n ≥ 3` points, non-reversal point permutations mix the signs of difference variables
and map `ExtendedTube2D m` into permuted extended tubes rather than into itself.) -/
theorem bhwExtend2D_total_reversal_symmetry {m : ℕ} {W : (Fin m → ℂ × ℂ) → ℂ}
    (hW_diff : DifferentiableOn ℂ W (ForwardTube2D m))
    (hW_so2 : ∀ (θ : ℝ) (ζ : Fin m → ℂ × ℂ), ζ ∈ ForwardTube2D m →
      rot2DCVec m (θ : ℂ) ζ ∈ ForwardTube2D m → W (rot2DCVec m (θ : ℂ) ζ) = W ζ)
    (hrev_jost : ∀ ξ : Fin m → ℝ × ℝ, IsJostPoint2D m ξ →
      bhwExtend2D W (totalReversal2D m (jostToMink2D ξ)) = bhwExtend2D W (jostToMink2D ξ))
    {z : Fin m → ℂ × ℂ} (hz : z ∈ ExtendedTube2D m) :
    bhwExtend2D W (totalReversal2D m z) = bhwExtend2D W z := by
  have hBHW := bhwExtend2D_differentiableOn hW_diff hW_so2
  exact extendedTube2D_eqOn_of_jost
    (hBHW.comp (totalReversal2D_differentiable m).differentiableOn
      (totalReversal2D_maps_extendedTube2D m))
    hBHW hrev_jost hz

end

end SymmetryPhysics.QFT2D.Phi42D
