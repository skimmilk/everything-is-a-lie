/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact

/-!
# 1-Dimensional Smooth Gluing and Inverse Helpers

Provides elementary 1-dimensional real analysis and `C^∞` gluing lemmas used in smooth arc
extension and loop closing on 1-manifolds:
- `frequently_of_clusterPt'`, `strictMonoOn_or_strictAntiOn_Ioo'`, `tendsto_sSup_nhdsLT'`,
  `tendsto_sInf_nhdsGT'`;
- `contDiffOn_inv_of_deriv_pos`: 1D smooth inverse function theorem on open intervals;
- `smooth_glue_linear`: `Real.smoothTransition`-based smooth splicing of a strictly increasing
  `C^∞` map onto an affine map `t ↦ t - P` while maintaining positive derivative everywhere.
-/

noncomputable section

open Set Function Filter Topology ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism

lemma frequently_of_clusterPt' {α β : Type*} [TopologicalSpace β]
    {l : Filter α} {f : α → β} {q : β}
    (hcl : ClusterPt q (Filter.map f l)) {U : Set β} (hU : U ∈ 𝓝 q) :
    ∃ᶠ n in l, f n ∈ U := by
  intro hev
  have h1 : U ∈ 𝓝 q ⊓ Filter.map f l := Filter.mem_inf_of_left hU
  have h2 : Uᶜ ∈ 𝓝 q ⊓ Filter.map f l := Filter.mem_inf_of_right (Filter.mem_map.mpr hev)
  exact hcl.ne (Filter.empty_mem_iff_bot.mp (by simpa using Filter.inter_mem h1 h2))

private lemma not_opposite_order_Ioo {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo a b)) (hinj : InjOn f (Ioo a b))
    {x₁ y₁ x₂ y₂ : ℝ} (hx₁ : x₁ ∈ Ioo a b) (hy₁ : y₁ ∈ Ioo a b)
    (hx₂ : x₂ ∈ Ioo a b) (hy₂ : y₂ ∈ Ioo a b)
    (hxy₁ : x₁ < y₁) (hxy₂ : x₂ < y₂) (h1 : f x₁ < f y₁) (h2 : f y₂ < f x₂) : False := by
  let p : ℝ → ℝ := fun t ↦ (1 - t) * x₁ + t * x₂
  let q : ℝ → ℝ := fun t ↦ (1 - t) * y₁ + t * y₂
  have hp_mem : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ Ioo a b := fun t ⟨ht0, ht1⟩ ↦ by
    dsimp only [p]; rcases eq_or_lt_of_le ht0 with rfl | hpos
    exacts [by simpa using hx₁, ⟨by nlinarith [hx₁.1, hx₂.1], by nlinarith [hx₁.2, hx₂.2]⟩]
  have hq_mem : ∀ t ∈ Icc (0 : ℝ) 1, q t ∈ Ioo a b := fun t ⟨ht0, ht1⟩ ↦ by
    dsimp only [q]; rcases eq_or_lt_of_le ht0 with rfl | hpos
    exacts [by simpa using hy₁, ⟨by nlinarith [hy₁.1, hy₂.1], by nlinarith [hy₁.2, hy₂.2]⟩]
  have hlt : ∀ t ∈ Icc (0 : ℝ) 1, p t < q t := fun t ⟨ht0, ht1⟩ ↦ by
    dsimp only [p, q]; rcases eq_or_lt_of_le ht0 with rfl | hpos
    exacts [by simpa using hxy₁, by nlinarith]
  have hcont_g : ContinuousOn (fun t ↦ f (p t) - f (q t)) (Icc 0 1) :=
    (hf.comp (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)).continuousOn hp_mem).sub
    (hf.comp (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)).continuousOn hq_mem)
  have hg0 : (fun t ↦ f (p t) - f (q t)) 0 ≤ 0 := by simp only [p, q]; ring_nf; linarith
  have hg1 : 0 ≤ (fun t ↦ f (p t) - f (q t)) 1 := by simp only [p, q]; ring_nf; linarith
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc zero_le_one hcont_g ⟨hg0, hg1⟩
  exact (hlt t ht).ne (hinj (hp_mem t ht) (hq_mem t ht) (sub_eq_zero.mp hgt))

/-- Every continuous injective function on an open real interval is strictly monotone or antitone. -/
lemma strictMonoOn_or_strictAntiOn_Ioo' {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo a b)) (hinj : InjOn f (Ioo a b)) :
    StrictMonoOn f (Ioo a b) ∨ StrictAntiOn f (Ioo a b) := by
  by_cases h : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x < y → f x < f y
  · exact Or.inl h
  · push Not at h; obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀, hle⟩ := h
    have hlt₀ : f y₀ < f x₀ := lt_of_le_of_ne hle (fun heq ↦ hxy₀.ne (hinj hy₀ hx₀ heq).symm)
    refine Or.inr fun x hx y hy hxy ↦ ?_
    rcases lt_trichotomy (f x) (f y) with hlt | heq | hgt
    exacts [False.elim (not_opposite_order_Ioo hf hinj hx hy hx₀ hy₀ hxy hxy₀ hlt hlt₀),
      False.elim (hxy.ne (hinj hx hy heq)), hgt]

lemma tendsto_sSup_nhdsLT' {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hmono : StrictMonoOn f (Ioo a b)) (hbdd : BddAbove (f '' Ioo a b)) :
    Tendsto f (𝓝[<] b) (𝓝 (sSup (f '' Ioo a b))) := by
  have hne : (f '' Ioo a b).Nonempty := ⟨f ((a + b) / 2), (a + b) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  rw [tendsto_order]; refine ⟨fun y hy ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hyx⟩ := (lt_csSup_iff hbdd hne).mp hy
    filter_upwards [Ioo_mem_nhdsLT hx₀.2] with t ht
    exact hyx.trans (hmono hx₀ ⟨hx₀.1.trans ht.1, ht.2⟩ ht.1)
  · filter_upwards [Ioo_mem_nhdsLT hab] with t ht
    exact (le_csSup hbdd ⟨t, ht, rfl⟩).trans_lt hz

lemma tendsto_sInf_nhdsGT' {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hmono : StrictMonoOn f (Ioo a b)) (hbdd : BddBelow (f '' Ioo a b)) :
    Tendsto f (𝓝[>] a) (𝓝 (sInf (f '' Ioo a b))) := by
  have hne : (f '' Ioo a b).Nonempty := ⟨f ((a + b) / 2), (a + b) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  rw [tendsto_order]; refine ⟨fun y hy ↦ ?_, fun z hz ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hab] with t ht
    exact hy.trans_le (csInf_le hbdd ⟨t, ht, rfl⟩)
  · obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hxz⟩ := (csInf_lt_iff hbdd hne).mp hz
    filter_upwards [Ioo_mem_nhdsGT hx₀.1] with t ht
    exact (hmono ⟨ht.1, ht.2.trans hx₀.2⟩ hx₀ ht.2).trans hxz

private lemma deriv_nonneg_of_monotone {f : ℝ → ℝ} (hf : Monotone f) (x : ℝ) :
    0 ≤ deriv f x := by
  by_cases hd : DifferentiableAt ℝ f x
  · have hlim : Tendsto (slope f x) (𝓝[>] x) (𝓝 (deriv f x)) :=
      (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).mono_left
        (nhdsWithin_mono x fun t (ht : x < t) ↦ ht.ne')
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : x < t)
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hf ht.le)) (sub_nonneg.mpr ht.le)
  · rw [deriv_zero_of_not_differentiableAt hd]

/-- 1D smooth inverse function theorem on open intervals: if `h : (a, b) → (c, d)` is `C^∞` with
positive derivative everywhere and continuous right-inverse `hinv : (c, d) → (a, b)`, then
`hinv` is `C^∞` on `(c, d)`. -/
lemma contDiffOn_inv_of_deriv_pos {a b c d : ℝ} {h hinv : ℝ → ℝ}
    (hh : ContDiffOn ℝ ∞ h (Ioo a b)) (hderiv : ∀ t ∈ Ioo a b, 0 < deriv h t)
    (hmaps : MapsTo hinv (Ioo c d) (Ioo a b))
    (hright : RightInvOn hinv h (Ioo c d))
    (hcont : ContinuousOn hinv (Ioo c d)) :
    ContDiffOn ℝ ∞ hinv (Ioo c d) := by
  intro y hy
  let x := hinv y
  have hx : x ∈ Ioo a b := hmaps hy
  have hfx : ContDiffAt ℝ ∞ h x := hh.contDiffAt (isOpen_Ioo.mem_nhds hx)
  have hd : HasDerivAt h (deriv h x) x := (hfx.differentiableAt (by simp)).hasDerivAt
  have hne : deriv h x ≠ 0 := (hderiv x hx).ne'
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv h x) hne)
  have heq : (e : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv h x) := by
    ext; simp [e]
  have hf' : HasFDerivAt h (e : ℝ →L[ℝ] ℝ) x := heq ▸ hd.hasFDerivAt
  have hinv_diff : ContDiffAt ℝ ∞ (hfx.localInverse hf' (by simp)) (h x) :=
    hfx.to_localInverse hf' (by simp)
  have hhx : h x = y := hright hy
  have hcont_at : ContinuousAt hinv y := hcont.continuousAt (isOpen_Ioo.mem_nhds hy)
  have hev_left : ∀ᶠ z in 𝓝 x, hfx.localInverse hf' (by simp) (h z) = z :=
    (hfx.hasStrictFDerivAt' hf' (by simp)).eventually_left_inverse
  have hev_y : hinv =ᶠ[𝓝 y] hfx.localInverse hf' (by simp) := by
    filter_upwards [hcont_at.eventually hev_left, isOpen_Ioo.mem_nhds hy] with y' hy'1 hy'2
    rw [hright hy'2] at hy'1; exact hy'1.symm
  exact ((hhx ▸ hinv_diff).congr_of_eventuallyEq hev_y).contDiffWithinAt

/-- Universal 1D smooth gluing lemma: given `g : (r, T) → ℝ` which is `C^∞` with positive derivative,
`g(t) → -1` as `t → r⁺`, and `g(t₁) < B` for some `t₁ ∈ (r, T)`, smoothly splices `g` onto
`t ↦ t - P` while maintaining positive derivative everywhere on `(r, ∞)`. -/
lemma smooth_glue_linear {r T B : ℝ} {g : ℝ → ℝ}
    (hg_diff : ContDiffOn ℝ ∞ g (Ioo r T))
    (hg_deriv : ∀ t ∈ Ioo r T, 0 < deriv g t)
    (hg_mono : StrictMonoOn g (Ioo r T))
    (hg_tend : Tendsto g (𝓝[>] r) (𝓝 (-1)))
    (ht₁_ex : ∃ t₁ ∈ Ioo r T, g t₁ < B) :
    ∃ (t₁ t₂ P : ℝ) (h : ℝ → ℝ),
      r < t₁ ∧ t₁ < t₂ ∧ t₂ < T ∧ t₂ - P < B ∧
      ContDiffOn ℝ ∞ h (Ioi r) ∧
      (∀ t ∈ Ioi r, 0 < deriv h t) ∧
      StrictMonoOn h (Ioi r) ∧
      (∀ t ∈ Ioc r t₁, h t = g t) ∧
      (∀ t, t₂ ≤ t → h t = t - P) ∧
      Tendsto h (𝓝[>] r) (𝓝 (-1)) := by
  obtain ⟨t₁, ht₁, hgt₁⟩ := ht₁_ex
  have hε : 0 < B - g t₁ := by linarith
  have hg_cont : ContinuousAt g t₁ := (hg_diff.contDiffAt (isOpen_Ioo.mem_nhds ht₁)).continuousAt
  obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := Metric.continuousAt_iff.mp hg_cont ((B - g t₁) / 2) (by linarith)
  let δ := min (min (δ₀ / 2) ((T - t₁) / 2)) ((B - g t₁) / 4)
  have hδpos : 0 < δ := lt_min (lt_min (by linarith) (by linarith [ht₁.2])) (by linarith)
  have hδ_lt_δ₀ : δ < δ₀ := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hδ_lt_T : δ < T - t₁ := (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith [ht₁.2]))
  have hδ_lt_B : δ < (B - g t₁) / 2 := (min_le_right _ _).trans_lt (by linarith)
  let t₂ := t₁ + δ
  have ht₁₂ : t₁ < t₂ := by dsimp only [t₂]; linarith
  have ht₂T : t₂ < T := by dsimp only [t₂]; linarith
  have hgt₂ : g t₂ < g t₁ + (B - g t₁) / 2 := by
    have hdist : dist (g t₂) (g t₁) < (B - g t₁) / 2 := hδ₀ (by
      rw [Real.dist_eq]; dsimp only [t₂]; rwa [add_sub_cancel_left, abs_of_pos hδpos])
    rw [Real.dist_eq, abs_lt] at hdist; linarith
  let P := t₁ - g t₂
  have ht₂P : t₂ - P < B := by dsimp only [t₂, P]; linarith
  let a := t₁ + δ / 3
  let b := t₁ + 2 * δ / 3
  have hba : 0 < b - a := by dsimp only [a, b]; linarith
  let ρ : ℝ → ℝ := fun t ↦ Real.smoothTransition ((t - a) / (b - a))
  have hρ_diff : ContDiff ℝ ∞ ρ :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp ((contDiff_id.sub contDiff_const).div_const (b - a))
  have hρ_mono : Monotone ρ := fun x y hxy ↦
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hba.le)
  have hρ_zero : ∀ t ≤ a, ρ t = 0 := fun t ht ↦
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le)
  have hρ_one : ∀ t, b ≤ t → ρ t = 1 := fun t ht ↦
    Real.smoothTransition.one_of_one_le ((one_le_div hba).mpr (by linarith))
  let h : ℝ → ℝ := fun t ↦ if t < t₂ then (1 - ρ t) * g t + ρ t * (t - P) else t - P
  have hh_eq_lin : ∀ t, b < t → h t = t - P := fun t ht ↦ by
    by_cases hlt : t < t₂
    · simp only [h, if_pos hlt, hρ_one t ht.le]; ring
    · simp only [h, if_neg hlt]
  have hh_eq_g : ∀ t ∈ Ioo r a, h t = g t := fun t ht ↦ by
    have hlt : t < t₂ := ht.2.trans (by dsimp only [a, t₂]; linarith)
    simp only [h, if_pos hlt, hρ_zero t ht.2.le]; ring
  have hh_diff : ContDiffOn ℝ ∞ h (Ioi r) := fun t ht ↦ by
    by_cases hlt : t < t₂
    · have h1 : ContDiffOn ℝ ∞ (fun s ↦ (1 - ρ s) * g s + ρ s * (s - P)) (Ioo r t₂) :=
        ((contDiffOn_const.sub hρ_diff.contDiffOn).mul (hg_diff.mono fun _ hs ↦ ⟨hs.1, hs.2.trans ht₂T⟩)).add
          (hρ_diff.contDiffOn.mul (contDiffOn_id.sub contDiffOn_const))
      have hAt : ContDiffAt ℝ ∞ h t := (h1.contDiffAt (isOpen_Ioo.mem_nhds ⟨ht, hlt⟩)).congr_of_eventuallyEq
        (by filter_upwards [isOpen_Ioo.mem_nhds ⟨ht, hlt⟩] with s hs; exact if_pos hs.2)
      exact hAt.contDiffWithinAt
    · have hbt : b < t := by dsimp only [b, t₂] at *; linarith
      have hAt : ContDiffAt ℝ ∞ h t := ((contDiff_id.sub contDiff_const).contDiffAt (x := t)).congr_of_eventuallyEq
        (by filter_upwards [isOpen_Ioi.mem_nhds hbt] with s hs; exact hh_eq_lin s hs)
      exact hAt.contDiffWithinAt
  have hh_deriv : ∀ t ∈ Ioi r, 0 < deriv h t := fun t ht ↦ by
    by_cases hbt : b < t
    · have hev : h =ᶠ[𝓝 t] (fun s ↦ s - P) := by
        filter_upwards [isOpen_Ioi.mem_nhds hbt] with s hs; exact hh_eq_lin s hs
      rw [hev.deriv_eq]; simp
    · push Not at hbt
      have htt₂ : t < t₂ := hbt.trans_lt (by dsimp only [b, t₂]; linarith)
      by_cases hta : t < a
      · have hev : h =ᶠ[𝓝 t] g := by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨ht, hta⟩] with s hs; exact hh_eq_g s hs
        rw [hev.deriv_eq]; exact hg_deriv t ⟨ht, htt₂.trans ht₂T⟩
      · push Not at hta
        have ht₁_le : t₁ ≤ t := by dsimp only [a] at hta; linarith
        have hev : h =ᶠ[𝓝 t] (fun s ↦ (1 - ρ s) * g s + ρ s * (s - P)) := by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨ht, htt₂⟩] with s hs; exact if_pos hs.2
        rw [hev.deriv_eq]
        have hdρ : HasDerivAt ρ (deriv ρ t) t := (hρ_diff.differentiable (by simp) t).hasDerivAt
        have hdg : HasDerivAt g (deriv g t) t :=
          ((hg_diff.contDiffAt (isOpen_Ioo.mem_nhds ⟨ht, htt₂.trans ht₂T⟩)).differentiableAt (by simp)).hasDerivAt
        have hdlin : HasDerivAt (fun s ↦ s - P) 1 t := (hasDerivAt_id t).sub_const P
        have hdsum : HasDerivAt (fun s ↦ (1 - ρ s) * g s + ρ s * (s - P))
            ((-deriv ρ t) * g t + (1 - ρ t) * deriv g t + (deriv ρ t * (t - P) + ρ t * 1)) t :=
          ((hdρ.const_sub 1).mul hdg).add (hdρ.mul hdlin)
        rw [hdsum.deriv]
        have hcomb : 0 < (1 - ρ t) * deriv g t + ρ t := by
          have h0 : 0 ≤ ρ t := Real.smoothTransition.nonneg _
          have h1 : ρ t ≤ 1 := Real.smoothTransition.le_one _
          have hgp : 0 < deriv g t := hg_deriv t ⟨ht, htt₂.trans ht₂T⟩
          rcases eq_or_lt_of_le h0 with hzero | hpos
          · rw [← hzero]; linarith
          · nlinarith
        have hdiff_nonneg : 0 ≤ (t - P) - g t := by
          have hgle : g t ≤ g t₂ := hg_mono.monotoneOn ⟨ht, htt₂.trans ht₂T⟩ ⟨ht₁.1.trans ht₁₂, ht₂T⟩ htt₂.le
          dsimp only [P]; linarith
        have hρ'_nonneg : 0 ≤ deriv ρ t := deriv_nonneg_of_monotone hρ_mono t
        nlinarith
  have hh_mono : StrictMonoOn h (Ioi r) :=
    strictMonoOn_of_deriv_pos (convex_Ioi r) hh_diff.continuousOn fun t ht ↦ by
      rw [interior_Ioi] at ht; exact hh_deriv t ht
  refine ⟨t₁, t₂, P, h, ht₁.1, ht₁₂, ht₂T, ht₂P, hh_diff, hh_deriv, hh_mono, ?_, ?_, ?_⟩
  · intro t ⟨hrt, htt₁⟩
    exact hh_eq_g t ⟨hrt, htt₁.trans_lt (by dsimp only [a]; linarith)⟩
  · intro t ht; exact hh_eq_lin t (lt_of_lt_of_le (by dsimp only [b, t₂]; linarith) ht)
  · refine hg_tend.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (ht₁.1.trans (by dsimp only [a]; linarith : t₁ < a))] with t ht
    exact (hh_eq_g t ht).symm

end SymmetryPhysics.Topology.GeometricBordism
