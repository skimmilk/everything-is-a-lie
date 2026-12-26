/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Topological Obstruction for Compact Hausdorff 1-Manifolds with Single Boundary Point

Proves `no_compact_t2_single_boundary`: no compact Hausdorff space `W` can be covered by a
half-open arc `γ₀ : [0, T) ↪ W` starting at `p₀` together with finitely many open interval charts
`(-1, 1) ≃ₜ V_i` avoiding `p₀`.
-/

noncomputable section

open Set Function Filter Topology

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1-Dimensional Real Analysis Helpers -/

section RealHelpers

private lemma frequently_of_clusterPt {α β : Type*} [TopologicalSpace β]
    {l : Filter α} {f : α → β} {q : β}
    (hcl : ClusterPt q (Filter.map f l)) {U : Set β} (hU : U ∈ 𝓝 q) :
    ∃ᶠ n in l, f n ∈ U := by
  intro hev
  have h1 : U ∈ 𝓝 q ⊓ Filter.map f l := Filter.mem_inf_of_left hU
  have h2 : Uᶜ ∈ 𝓝 q ⊓ Filter.map f l := Filter.mem_inf_of_right (Filter.mem_map.mpr hev)
  exact hcl.ne (Filter.empty_mem_iff_bot.mp (by simpa using Filter.inter_mem h1 h2))

private lemma not_opposite_order_of_continuousOn_injOn {a b : ℝ} {f : ℝ → ℝ}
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
    (hf.comp (((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)).continuousOn hp_mem).sub
      (hf.comp (((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)).continuousOn hq_mem)
  have hg0 : (fun t ↦ f (p t) - f (q t)) 0 ≤ 0 := by simp only [p, q]; ring_nf; linarith
  have hg1 : 0 ≤ (fun t ↦ f (p t) - f (q t)) 1 := by simp only [p, q]; ring_nf; linarith
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc zero_le_one hcont_g (show (0 : ℝ) ∈ Icc _ _ from ⟨hg0, hg1⟩)
  exact (hlt t ht).ne (hinj (hp_mem t ht) (hq_mem t ht) (sub_eq_zero.mp hgt))

private lemma strictMonoOn_or_strictAntiOn_Ioo {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo a b)) (hinj : InjOn f (Ioo a b)) :
    StrictMonoOn f (Ioo a b) ∨ StrictAntiOn f (Ioo a b) := by
  by_cases h : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x < y → f x < f y
  · exact Or.inl h
  · push Not at h; obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀, hle⟩ := h
    have hlt₀ : f y₀ < f x₀ := lt_of_le_of_ne hle (fun heq ↦ hxy₀.ne (hinj hy₀ hx₀ heq).symm)
    refine Or.inr fun x hx y hy hxy ↦ ?_
    rcases lt_trichotomy (f x) (f y) with hlt | heq | hgt
    exacts [False.elim (not_opposite_order_of_continuousOn_injOn hf hinj hx hy hx₀ hy₀ hxy hxy₀ hlt hlt₀),
      False.elim (hxy.ne (hinj hx hy heq)), hgt]

private lemma tendsto_sSup_nhdsLT {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hmono : StrictMonoOn f (Ioo a b)) (hbdd : BddAbove (f '' Ioo a b)) :
    Tendsto f (𝓝[<] b) (𝓝 (sSup (f '' Ioo a b))) := by
  have hne : (f '' Ioo a b).Nonempty := ⟨f ((a + b) / 2), (a + b) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  rw [tendsto_order]; refine ⟨fun y hy ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hyx⟩ := (lt_csSup_iff hbdd hne).mp hy
    filter_upwards [Ioo_mem_nhdsLT hx₀.2] with t ht
    exact hyx.trans (hmono hx₀ ⟨hx₀.1.trans ht.1, ht.2⟩ ht.1)
  · filter_upwards [Ioo_mem_nhdsLT hab] with t ht
    exact (le_csSup hbdd ⟨t, ht, rfl⟩).trans_lt hz

private lemma tendsto_sInf_nhdsGT {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hmono : StrictMonoOn f (Ioo a b)) (hbdd : BddBelow (f '' Ioo a b)) :
    Tendsto f (𝓝[>] a) (𝓝 (sInf (f '' Ioo a b))) := by
  have hne : (f '' Ioo a b).Nonempty := ⟨f ((a + b) / 2), (a + b) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  rw [tendsto_order]; refine ⟨fun y hy ↦ ?_, fun z hz ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hab] with t ht
    exact hy.trans_le (csInf_le hbdd ⟨t, ht, rfl⟩)
  · obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hxz⟩ := (csInf_lt_iff hbdd hne).mp hz
    filter_upwards [Ioo_mem_nhdsGT hx₀.1] with t ht
    exact (hmono ⟨ht.1, ht.2.trans hx₀.2⟩ hx₀ ht.2).trans hxz

private def negIooHomeo : Ioo (-1 : ℝ) 1 ≃ₜ Ioo (-1 : ℝ) 1 where
  toFun := fun x ↦ ⟨-x.1, by linarith [x.2.2], by linarith [x.2.1]⟩
  invFun := fun x ↦ ⟨-x.1, by linarith [x.2.2], by linarith [x.2.1]⟩
  left_inv := fun _ ↦ Subtype.ext (neg_neg _)
  right_inv := fun _ ↦ Subtype.ext (neg_neg _)
  continuous_toFun := (continuous_neg.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_neg.comp continuous_subtype_val).subtype_mk _

end RealHelpers

/-! ### Interval Charts and Half-Open Arcs -/

/-- An open chart on `W` homeomorphic to `(-1, 1)` and avoiding `p₀`. -/
structure OpenIntervalChart (W : Type*) [TopologicalSpace W] (p₀ : W) where
  carrier : Set W
  isOpen_carrier : IsOpen carrier
  not_mem_p₀ : p₀ ∉ carrier
  homeo : Ioo (-1 : ℝ) 1 ≃ₜ carrier

/-- Flip the orientation of an `OpenIntervalChart` via `u ↦ -u`. -/
def OpenIntervalChart.flip {W : Type*} [TopologicalSpace W] {p₀ : W}
    (V : OpenIntervalChart W p₀) : OpenIntervalChart W p₀ where
  carrier := V.carrier
  isOpen_carrier := V.isOpen_carrier
  not_mem_p₀ := V.not_mem_p₀
  homeo := negIooHomeo.trans V.homeo

/-- A half-open embedded arc `γ : [0, T) ↪ W` starting at `p₀`. -/
structure HalfArc (W : Type*) [TopologicalSpace W] (p₀ : W) where
  T : ℝ
  hT : 0 < T
  toFun : Ico (0 : ℝ) T → W
  isOpenEmbedding : IsOpenEmbedding toFun
  map_zero : toFun ⟨0, le_rfl, hT⟩ = p₀

private def HalfArc.extFun {W : Type*} [TopologicalSpace W] {p₀ : W} (γ : HalfArc W p₀) (t : ℝ) : W :=
  open Classical in if ht : t ∈ Ico 0 γ.T then γ.toFun ⟨t, ht⟩ else p₀

private lemma HalfArc.continuousOn_extFun {W : Type*} [TopologicalSpace W] {p₀ : W} (γ : HalfArc W p₀) :
    ContinuousOn γ.extFun (Ico 0 γ.T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact γ.isOpenEmbedding.continuous.congr fun ⟨t, ht⟩ ↦ by
    change γ.toFun ⟨t, ht⟩ = if ht' : t ∈ Ico 0 γ.T then γ.toFun ⟨t, ht'⟩ else p₀; rw [dif_pos ht]

private lemma OpenIntervalChart.tendsto_ext {W : Type*} [TopologicalSpace W] {p₀ : W}
    (V : OpenIntervalChart W p₀) {l : Filter ℝ} {g : ℝ → ℝ} {u : Ioo (-1 : ℝ) 1}
    (hg : Tendsto g l (𝓝 u.1)) :
    Tendsto (fun t ↦ open Classical in if hu : g t ∈ Ioo (-1 : ℝ) 1 then (V.homeo ⟨g t, hu⟩).1 else p₀)
      l (𝓝 (V.homeo u).1) := by
  let F : ℝ → W := fun x ↦ open Classical in if hx : x ∈ Ioo (-1 : ℝ) 1 then (V.homeo ⟨x, hx⟩).1 else p₀
  have hF_on : ContinuousOn F (Ioo (-1 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp V.homeo.continuous).congr fun ⟨x, hx⟩ ↦ by
      change (V.homeo ⟨x, hx⟩).1 = if hx' : x ∈ Ioo (-1 : ℝ) 1 then (V.homeo ⟨x, hx'⟩).1 else p₀; rw [dif_pos hx]
  have hcomp : Tendsto (F ∘ g) l (𝓝 (F u.1)) := (hF_on.continuousAt (isOpen_Ioo.mem_nhds u.2)).tendsto.comp hg
  simpa only [F, dif_pos u.2, Function.comp_def] using hcomp

private lemma sInf_eq_neg_one_of_exit {W : Type*} [TopologicalSpace W] [T2Space W]
    {p₀ : W} (γ : HalfArc W p₀) (V : OpenIntervalChart W p₀)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hbT : b ≤ γ.T)
    (haV : γ.toFun ⟨a, ha0, hab.trans_le hbT⟩ ∉ V.carrier)
    (hIoo : ∀ t (ht : t ∈ Ioo a b), γ.toFun ⟨t, ha0.trans ht.1.le, ht.2.trans_le hbT⟩ ∈ V.carrier)
    {g : ℝ → ℝ} (hg : ∀ t (ht : t ∈ Ioo a b),
      g t = (V.homeo.symm ⟨γ.toFun ⟨t, ha0.trans ht.1.le, ht.2.trans_le hbT⟩, hIoo t ht⟩).1)
    (hmono : StrictMonoOn g (Ioo a b)) : sInf (g '' Ioo a b) = -1 := by
  have hrange : ∀ t ∈ Ioo a b, g t ∈ Ioo (-1 : ℝ) 1 := fun t ht ↦ by rw [hg t ht]; exact (V.homeo.symm _).2
  have hbddB : BddBelow (g '' Ioo a b) := ⟨-1, by rintro _ ⟨t, ht, rfl⟩; exact (hrange t ht).1.le⟩
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hge : -1 ≤ sInf (g '' Ioo a b) := le_csInf ⟨_, ⟨_, hmid, rfl⟩⟩ (by rintro _ ⟨t, ht, rfl⟩; exact (hrange t ht).1.le)
  have hlt1 : sInf (g '' Ioo a b) < 1 := (csInf_le hbddB ⟨_, hmid, rfl⟩).trans_lt (hrange _ hmid).2
  by_contra hne
  let m : Ioo (-1 : ℝ) 1 := ⟨sInf (g '' Ioo a b), lt_of_le_of_ne hge (Ne.symm hne), hlt1⟩
  have ht1 : Tendsto γ.extFun (𝓝[>] a) (𝓝 (V.homeo m).1) :=
    (V.tendsto_ext (tendsto_sInf_nhdsGT hab hmono hbddB)).congr' (by
      filter_upwards [Ioo_mem_nhdsGT hab] with t ht
      have htIco : t ∈ Ico 0 γ.T := ⟨ha0.trans ht.1.le, ht.2.trans_le hbT⟩
      simp only [HalfArc.extFun, dif_pos (hrange t ht), dif_pos htIco]
      rw [show (⟨g t, hrange t ht⟩ : Ioo (-1 : ℝ) 1) = V.homeo.symm ⟨γ.toFun ⟨t, htIco⟩, hIoo t ht⟩ from
        Subtype.ext (hg t ht), V.homeo.apply_symm_apply])
  have haIco : a ∈ Ico 0 γ.T := ⟨ha0, hab.trans_le hbT⟩
  have ht2 : Tendsto γ.extFun (𝓝[>] a) (𝓝 (γ.toFun ⟨a, haIco⟩)) := by
    have h := (γ.continuousOn_extFun a haIco).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hab) fun t ht ↦ ⟨ha0.trans ht.1.le, ht.2.trans_le hbT⟩))
    rwa [HalfArc.extFun, dif_pos haIco] at h
  exact haV ((tendsto_nhds_unique ht2 ht1) ▸ (V.homeo m).2)

private lemma sSup_eq_one_of_exit {W : Type*} [TopologicalSpace W] [T2Space W]
    {p₀ : W} (γ : HalfArc W p₀) (V : OpenIntervalChart W p₀)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hbT : b < γ.T)
    (hbV : γ.toFun ⟨b, ha0.trans hab.le, hbT⟩ ∉ V.carrier)
    (hIoo : ∀ t (ht : t ∈ Ioo a b), γ.toFun ⟨t, ha0.trans ht.1.le, ht.2.trans hbT⟩ ∈ V.carrier)
    {g : ℝ → ℝ} (hg : ∀ t (ht : t ∈ Ioo a b),
      g t = (V.homeo.symm ⟨γ.toFun ⟨t, ha0.trans ht.1.le, ht.2.trans hbT⟩, hIoo t ht⟩).1)
    (hmono : StrictMonoOn g (Ioo a b)) : sSup (g '' Ioo a b) = 1 := by
  have hrange : ∀ t ∈ Ioo a b, g t ∈ Ioo (-1 : ℝ) 1 := fun t ht ↦ by rw [hg t ht]; exact (V.homeo.symm _).2
  have hbddA : BddAbove (g '' Ioo a b) := ⟨1, by rintro _ ⟨t, ht, rfl⟩; exact (hrange t ht).2.le⟩
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hle1 : sSup (g '' Ioo a b) ≤ 1 := csSup_le ⟨_, ⟨_, hmid, rfl⟩⟩ (by rintro _ ⟨t, ht, rfl⟩; exact (hrange t ht).2.le)
  have hgt : -1 < sSup (g '' Ioo a b) := (hrange _ hmid).1.trans_le (le_csSup hbddA ⟨_, hmid, rfl⟩)
  by_contra hne
  let M : Ioo (-1 : ℝ) 1 := ⟨sSup (g '' Ioo a b), hgt, lt_of_le_of_ne hle1 hne⟩
  have ht1 : Tendsto γ.extFun (𝓝[<] b) (𝓝 (V.homeo M).1) :=
    (V.tendsto_ext (tendsto_sSup_nhdsLT hab hmono hbddA)).congr' (by
      filter_upwards [Ioo_mem_nhdsLT hab] with t ht
      have htIco : t ∈ Ico 0 γ.T := ⟨ha0.trans ht.1.le, ht.2.trans hbT⟩
      simp only [HalfArc.extFun, dif_pos (hrange t ht), dif_pos htIco]
      rw [show (⟨g t, hrange t ht⟩ : Ioo (-1 : ℝ) 1) = V.homeo.symm ⟨γ.toFun ⟨t, htIco⟩, hIoo t ht⟩ from
        Subtype.ext (hg t ht), V.homeo.apply_symm_apply])
  have hbIco : b ∈ Ico 0 γ.T := ⟨ha0.trans hab.le, hbT⟩
  have ht2 : Tendsto γ.extFun (𝓝[<] b) (𝓝 (γ.toFun ⟨b, hbIco⟩)) := by
    have h := (γ.continuousOn_extFun b hbIco).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hab) fun t ht ↦ ⟨ha0.trans ht.1.le, ht.2.trans hbT⟩))
    rwa [HalfArc.extFun, dif_pos hbIco] at h
  exact hbV ((tendsto_nhds_unique ht2 ht1) ▸ (V.homeo M).2)

private lemma chart_subset_range_mono {W : Type*} [TopologicalSpace W] [T2Space W]
    {p₀ : W} (γ : HalfArc W p₀) (V : OpenIntervalChart W p₀)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hbT : b < γ.T)
    (haV : γ.toFun ⟨a, ha0, hab.trans hbT⟩ ∉ V.carrier)
    (hbV : γ.toFun ⟨b, ha0.trans hab.le, hbT⟩ ∉ V.carrier)
    (hIoo : ∀ t (ht : t ∈ Ioo a b), γ.toFun ⟨t, ha0.trans ht.1.le, ht.2.trans hbT⟩ ∈ V.carrier)
    {g : ℝ → ℝ}
    (hg : ∀ t (ht : t ∈ Ioo a b), g t = (V.homeo.symm ⟨γ.toFun ⟨t, ha0.trans ht.1.le, ht.2.trans hbT⟩, hIoo t ht⟩).1)
    (hg_cont : ContinuousOn g (Ioo a b)) (hmono : StrictMonoOn g (Ioo a b)) :
    V.carrier ⊆ Set.range γ.toFun := by
  have hrange : ∀ t ∈ Ioo a b, g t ∈ Ioo (-1 : ℝ) 1 := fun t ht ↦ by rw [hg t ht]; exact (V.homeo.symm _).2
  have hbddA : BddAbove (g '' Ioo a b) := ⟨1, by rintro _ ⟨t, ht, rfl⟩; exact (hrange t ht).2.le⟩
  have hbddB : BddBelow (g '' Ioo a b) := ⟨-1, by rintro _ ⟨t, ht, rfl⟩; exact (hrange t ht).1.le⟩
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hInf := sInf_eq_neg_one_of_exit γ V ha0 hab hbT.le haV hIoo hg hmono
  have hSup := sSup_eq_one_of_exit γ V ha0 hab hbT hbV hIoo hg hmono
  intro w hw
  let u := V.homeo.symm ⟨w, hw⟩
  obtain ⟨_, ⟨t₁, ht₁, rfl⟩, h1⟩ := (csInf_lt_iff hbddB ⟨_, ⟨_, hmid, rfl⟩⟩).mp (by rw [hInf]; exact u.2.1)
  obtain ⟨_, ⟨t₂, ht₂, rfl⟩, h2⟩ := (lt_csSup_iff hbddA ⟨_, ⟨_, hmid, rfl⟩⟩).mp (by rw [hSup]; exact u.2.2)
  have ht12 : t₁ ≤ t₂ := le_of_not_gt fun hgt ↦ not_le_of_gt (h1.trans h2) (hmono ht₂ ht₁ hgt).le
  have hsub : Icc t₁ t₂ ⊆ Ioo a b := fun t ⟨h1', h2'⟩ ↦ ⟨ht₁.1.trans_le h1', h2'.trans_lt ht₂.2⟩
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc ht12 (hg_cont.mono hsub) ⟨h1.le, h2.le⟩
  have htIoo := hsub ht
  refine ⟨⟨t, ha0.trans htIoo.1.le, htIoo.2.trans hbT⟩, ?_⟩
  have hval := congrArg (fun z : Ioo (-1 : ℝ) 1 ↦ (V.homeo z).1)
    (Subtype.ext ((hg t htIoo).symm.trans hgt) :
      V.homeo.symm ⟨γ.toFun ⟨t, ha0.trans htIoo.1.le, htIoo.2.trans hbT⟩, hIoo t htIoo⟩ = u)
  simpa [u] using hval

private lemma chart_subset_range_of_bounded_component {W : Type*} [TopologicalSpace W] [T2Space W]
    {p₀ : W} (γ : HalfArc W p₀) (V : OpenIntervalChart W p₀)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hbT : b < γ.T)
    (haV : γ.toFun ⟨a, ha0, hab.trans hbT⟩ ∉ V.carrier)
    (hbV : γ.toFun ⟨b, ha0.trans hab.le, hbT⟩ ∉ V.carrier)
    (hIoo : ∀ t (ht : t ∈ Ioo a b), γ.toFun ⟨t, ha0.trans ht.1.le, ht.2.trans hbT⟩ ∈ V.carrier) :
    V.carrier ⊆ Set.range γ.toFun := by
  let g : ℝ → ℝ := fun t ↦ open Classical in
    if ht : t ∈ Ioo a b then (V.homeo.symm ⟨γ.toFun ⟨t, ha0.trans ht.1.le, ht.2.trans hbT⟩, hIoo t ht⟩).1 else 0
  have hg_cont : ContinuousOn g (Ioo a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (V.homeo.symm.continuous.comp
      ((γ.isOpenEmbedding.continuous.comp (continuous_subtype_val.subtype_mk
        fun t : Ioo a b ↦ ⟨ha0.trans t.2.1.le, t.2.2.trans hbT⟩)).subtype_mk fun t ↦ hIoo t.1 t.2))).congr
      fun ⟨t, ht⟩ ↦ by simp only [Set.domRestrict, Function.comp_apply, g, dif_pos ht]
  have hg_inj : InjOn g (Ioo a b) := fun x hx y hy hxy ↦ by
    simp only [g, dif_pos hx, dif_pos hy] at hxy
    have h1 := congrArg (fun u : Ioo (-1 : ℝ) 1 ↦ (V.homeo u).1) (Subtype.ext hxy)
    simp only [Homeomorph.apply_symm_apply] at h1
    exact congrArg Subtype.val (γ.isOpenEmbedding.injective h1)
  rcases strictMonoOn_or_strictAntiOn_Ioo hg_cont hg_inj with hmono | hanti
  · exact chart_subset_range_mono γ V ha0 hab hbT haV hbV hIoo (fun t ht ↦ dif_pos ht) hg_cont hmono
  · exact chart_subset_range_mono γ V.flip ha0 hab hbT haV hbV hIoo
      (fun t ht ↦ by simp only [Pi.neg_apply, g, dif_pos ht, OpenIntervalChart.flip]; rfl)
      hg_cont.neg (fun x hx y hy hxy ↦ neg_lt_neg (hanti hx hy hxy))

private lemma extend_halfArc_mono {W : Type*} [TopologicalSpace W] [T2Space W]
    {p₀ : W} (γ : HalfArc W p₀) (V : OpenIntervalChart W p₀)
    {r : ℝ} (hr0 : 0 ≤ r) (hrT : r < γ.T)
    (hS_eq : {t : ℝ | ∃ ht : t ∈ Ico 0 γ.T, γ.toFun ⟨t, ht⟩ ∈ V.carrier} = Ioo r γ.T)
    (hIoo : ∀ t (ht : t ∈ Ioo r γ.T), γ.toFun ⟨t, hr0.trans ht.1.le, ht.2⟩ ∈ V.carrier)
    (hrV : γ.toFun ⟨r, hr0, hrT⟩ ∉ V.carrier)
    {tSeq : ℕ → ℝ} (htSeq_mem : ∀ n, tSeq n ∈ Ico 0 γ.T) (htSeq_tend : Tendsto tSeq atTop (𝓝[<] γ.T))
    {q : W} (hqV : q ∈ V.carrier)
    (hq_cl : ClusterPt q (Filter.map (fun n ↦ γ.toFun ⟨tSeq n, htSeq_mem n⟩) atTop))
    {g : ℝ → ℝ}
    (hg : ∀ t (ht : t ∈ Ioo r γ.T), g t = (V.homeo.symm ⟨γ.toFun ⟨t, hr0.trans ht.1.le, ht.2⟩, hIoo t ht⟩).1)
    (hg_cont : ContinuousOn g (Ioo r γ.T)) (hmono : StrictMonoOn g (Ioo r γ.T)) :
    ∃ γ' : HalfArc W p₀, Set.range γ.toFun ⊆ Set.range γ'.toFun ∧ V.carrier ⊆ Set.range γ'.toFun := by
  have hrange : ∀ t ∈ Ioo r γ.T, g t ∈ Ioo (-1 : ℝ) 1 := fun t ht ↦ by rw [hg t ht]; exact (V.homeo.symm _).2
  have hbddA : BddAbove (g '' Ioo r γ.T) := ⟨1, by rintro _ ⟨t, ht, rfl⟩; exact (hrange t ht).2.le⟩
  have hbddB : BddBelow (g '' Ioo r γ.T) := ⟨-1, by rintro _ ⟨t, ht, rfl⟩; exact (hrange t ht).1.le⟩
  have hmid : (r + γ.T) / 2 ∈ Ioo r γ.T := ⟨by linarith, by linarith⟩
  have hInf := sInf_eq_neg_one_of_exit γ V hr0 hrT le_rfl hrV hIoo hg hmono
  let L : ℝ := sSup (g '' Ioo r γ.T)
  have htendL : Tendsto g (𝓝[<] γ.T) (𝓝 L) := tendsto_sSup_nhdsLT hrT hmono hbddA
  have htend_seq : Tendsto (fun n ↦ g (tSeq n)) atTop (𝓝 L) := htendL.comp htSeq_tend
  have hL_eq : L = (V.homeo.symm ⟨q, hqV⟩).1 := by
    by_contra hne
    obtain ⟨U₁, U₂, hU₁o, hU₂o, hLU₁, huqU₂, hdisj⟩ := t2_separation hne
    have hVopen : IsOpen ((Subtype.val : V.carrier → W) ''
        ((fun x : V.carrier ↦ (V.homeo.symm x).1) ⁻¹' U₂)) :=
      V.isOpen_carrier.isOpenEmbedding_subtypeVal.isOpenMap _
        (hU₂o.preimage (continuous_subtype_val.comp V.homeo.symm.continuous))
    have hfreq := frequently_of_clusterPt hq_cl (hVopen.mem_nhds ⟨⟨q, hqV⟩, huqU₂, rfl⟩)
    have hev1 : ∀ᶠ n in atTop, g (tSeq n) ∈ U₁ := htend_seq.eventually (hU₁o.mem_nhds hLU₁)
    have hev2 : ∀ᶠ n in atTop, tSeq n ∈ Ioo r γ.T := htSeq_tend.eventually (Ioo_mem_nhdsLT hrT)
    obtain ⟨n, ⟨⟨w, hw⟩, hwU₂, hwEq⟩, h1, h2⟩ := (hfreq.and_eventually (hev1.and hev2)).exists
    have hval : g (tSeq n) = (V.homeo.symm ⟨w, hw⟩).1 :=
      (hg (tSeq n) h2).trans (congrArg (fun z : V.carrier ↦ (V.homeo.symm z).1) (Subtype.ext hwEq.symm))
    exact Set.disjoint_left.mp hdisj h1 (hval ▸ hwU₂)
  have hL_mem : L ∈ Ioo (-1 : ℝ) 1 := hL_eq ▸ (V.homeo.symm ⟨q, hqV⟩).2
  have hL_pos : 0 < 1 - L := by linarith [hL_mem.2]
  have hltL : ∀ t ∈ Ioo r γ.T, g t < L := fun t ht ↦
    (hmono ht ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith [ht.2])).trans_le
      (le_csSup hbddA ⟨(t + γ.T) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩)
  have hlin_mem : ∀ {t : ℝ}, γ.T ≤ t → t < γ.T + 1 → L + (1 - L) * (t - γ.T) ∈ Ioo (-1 : ℝ) 1 :=
    fun {t} h1 h2 ↦ ⟨by nlinarith [hL_mem.1, hL_pos], by nlinarith [hL_pos]⟩
  have hlin_ge : ∀ {t : ℝ}, γ.T ≤ t → L ≤ L + (1 - L) * (t - γ.T) :=
    fun h1 ↦ by linarith [mul_nonneg hL_pos.le (sub_nonneg.mpr h1)]
  let h : ℝ → ℝ := fun t ↦ if t < γ.T then g t else L + (1 - L) * (t - γ.T)
  have hh_mem : ∀ t ∈ Ioo r (γ.T + 1), h t ∈ Ioo (-1 : ℝ) 1 := fun t ⟨ht1, ht2⟩ ↦ by
    by_cases hlt : t < γ.T
    · simp only [h, if_pos hlt]; exact hrange t ⟨ht1, hlt⟩
    · simp only [h, if_neg hlt]; exact hlin_mem (not_lt.mp hlt) ht2
  have hh_mono : StrictMonoOn h (Ioo r (γ.T + 1)) := fun x hx y hy hxy ↦ by
    by_cases hxT : x < γ.T <;> by_cases hyT : y < γ.T
    · simp only [h, if_pos hxT, if_pos hyT]; exact hmono ⟨hx.1, hxT⟩ ⟨hy.1, hyT⟩ hxy
    · simp only [h, if_pos hxT, if_neg hyT]; exact (hltL x ⟨hx.1, hxT⟩).trans_le (hlin_ge (not_lt.mp hyT))
    · linarith
    · simp only [h, if_neg hxT, if_neg hyT]; nlinarith [hL_pos]
  have hh_cont : ContinuousOn h (Ioo r (γ.T + 1)) := fun t ht ↦ by
    have haff : Continuous (fun s : ℝ ↦ L + (1 - L) * (s - γ.T)) :=
      continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
    rcases lt_trichotomy t γ.T with hlt | rfl | hgt
    · have hopen : Ioo r γ.T ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨ht.1, hlt⟩
      exact ((hg_cont.continuousAt hopen).congr (by filter_upwards [hopen] with s hs; exact (if_pos hs.2).symm)).continuousWithinAt
    · have hL_left : Tendsto h (𝓝[<] γ.T) (𝓝 L) := htendL.congr'
        (by filter_upwards [self_mem_nhdsWithin] with s (hs : s < γ.T); exact (if_pos hs).symm)
      have hL_right : Tendsto h (𝓝[≥] γ.T) (𝓝 L) :=
        ((by convert haff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds; ring :
          Tendsto (fun s : ℝ ↦ L + (1 - L) * (s - γ.T)) (𝓝[≥] γ.T) (𝓝 L)).congr'
          (by filter_upwards [self_mem_nhdsWithin] with s (hs : γ.T ≤ s); exact (if_neg (not_lt.mpr hs)).symm))
      exact (show ContinuousAt h γ.T by rw [ContinuousAt, show h γ.T = L by simp [h], ← nhdsLT_sup_nhdsGE]; exact hL_left.sup hL_right).continuousWithinAt
    · have hopen : Ioo γ.T (γ.T + 1) ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨hgt, ht.2⟩
      exact (haff.continuousAt.congr (by filter_upwards [hopen] with s hs; exact (if_neg (not_lt.mpr hs.1.le)).symm)).continuousWithinAt
  have hh_surj : ∀ u ∈ Ioo (-1 : ℝ) 1, ∃ t ∈ Ioo r (γ.T + 1), h t = u := fun u hu ↦ by
    by_cases huL : u < L
    · obtain ⟨_, ⟨t₁, ht₁, rfl⟩, h1⟩ := (csInf_lt_iff hbddB ⟨_, ⟨_, hmid, rfl⟩⟩).mp (by rw [hInf]; exact hu.1)
      obtain ⟨_, ⟨t₂, ht₂, rfl⟩, h2⟩ := (lt_csSup_iff hbddA ⟨_, ⟨_, hmid, rfl⟩⟩).mp huL
      have ht12 : t₁ ≤ t₂ := le_of_not_gt fun hgt ↦ not_le_of_gt (h1.trans h2) (hmono ht₂ ht₁ hgt).le
      have hsub : Icc t₁ t₂ ⊆ Ioo r γ.T := fun t ⟨h1', h2'⟩ ↦ ⟨ht₁.1.trans_le h1', h2'.trans_lt ht₂.2⟩
      obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc ht12 (hg_cont.mono hsub) ⟨h1.le, h2.le⟩
      exact ⟨t, ⟨(hsub ht).1, (hsub ht).2.trans (by linarith)⟩, by simp [h, (hsub ht).2, hgt]⟩
    · push Not at huL
      let t := γ.T + (u - L) / (1 - L)
      have ht_ge : γ.T ≤ t := by dsimp only [t]; linarith [div_nonneg (sub_nonneg.mpr huL) hL_pos.le]
      have ht_lt : t < γ.T + 1 := by dsimp only [t]; linarith [(div_lt_one hL_pos).mpr (show u - L < 1 - L by linarith [hu.2])]
      exact ⟨t, ⟨hrT.trans_le ht_ge, ht_lt⟩, by
        simp only [h, if_neg (not_lt.mpr ht_ge), t, add_sub_cancel_left, mul_div_cancel₀ _ hL_pos.ne', add_sub_cancel]⟩
  let γ'Fun : Ico (0 : ℝ) (γ.T + 1) → W := fun x ↦
    if hlt : x.1 < γ.T then γ.toFun ⟨x.1, x.2.1, hlt⟩
    else (V.homeo ⟨L + (1 - L) * (x.1 - γ.T), hlin_mem (not_lt.mp hlt) x.2.2⟩).1
  have hγ'_tail : ∀ (x : Ico (0 : ℝ) (γ.T + 1)) (hrt : r < x.1),
      γ'Fun x = (V.homeo ⟨h x.1, hh_mem x.1 ⟨hrt, x.2.2⟩⟩).1 := fun ⟨t, ht⟩ hrt ↦ by
    by_cases hlt : t < γ.T
    · simp only [γ'Fun, dif_pos hlt]
      rw [show (⟨h t, hh_mem t ⟨hrt, ht.2⟩⟩ : Ioo (-1 : ℝ) 1) =
        V.homeo.symm ⟨γ.toFun ⟨t, ht.1, hlt⟩, hIoo t ⟨hrt, hlt⟩⟩ from
          Subtype.ext (by simp only [h, if_pos hlt]; exact hg t ⟨hrt, hlt⟩), V.homeo.apply_symm_apply]
    · simp only [γ'Fun, dif_neg hlt]; congr 1; exact Subtype.ext (by simp [h, hlt])
  have hγ'_inj : Injective γ'Fun := fun ⟨x, hx⟩ ⟨y, hy⟩ hxy ↦ by
    by_cases hxT : x < γ.T <;> by_cases hyT : y < γ.T
    · simp only [γ'Fun, dif_pos hxT, dif_pos hyT] at hxy
      exact Subtype.ext (show x = y from congrArg Subtype.val (γ.isOpenEmbedding.injective hxy))
    · simp only [γ'Fun, dif_pos hxT, dif_neg hyT] at hxy
      have hxS : x ∈ Ioo r γ.T := hS_eq ▸ ⟨⟨hx.1, hxT⟩, hxy ▸ (V.homeo _).2⟩
      have hval := congrArg (fun z : V.carrier ↦ (V.homeo.symm z).1)
        (Subtype.ext hxy : (⟨γ.toFun ⟨x, hx.1, hxT⟩, hIoo x hxS⟩ : V.carrier) =
          V.homeo ⟨L + (1 - L) * (y - γ.T), hlin_mem (not_lt.mp hyT) hy.2⟩)
      simp only [Homeomorph.symm_apply_apply] at hval
      linarith [hltL x hxS, (hg x hxS).trans hval, hlin_ge (not_lt.mp hyT)]
    · simp only [γ'Fun, dif_neg hxT, dif_pos hyT] at hxy
      have hyS : y ∈ Ioo r γ.T := hS_eq ▸ ⟨⟨hy.1, hyT⟩, hxy.symm ▸ (V.homeo _).2⟩
      have hval := congrArg (fun z : V.carrier ↦ (V.homeo.symm z).1)
        (Subtype.ext hxy.symm : (⟨γ.toFun ⟨y, hy.1, hyT⟩, hIoo y hyS⟩ : V.carrier) =
          V.homeo ⟨L + (1 - L) * (x - γ.T), hlin_mem (not_lt.mp hxT) hx.2⟩)
      simp only [Homeomorph.symm_apply_apply] at hval
      linarith [hltL y hyS, (hg y hyS).trans hval, hlin_ge (not_lt.mp hxT)]
    · simp only [γ'Fun, dif_neg hxT, dif_neg hyT] at hxy
      have hval := congrArg Subtype.val (V.homeo.injective (Subtype.ext hxy))
      exact Subtype.ext (by nlinarith [hL_pos])
  have hγ'_cont : Continuous γ'Fun := by
    rw [continuous_iff_continuousAt]; intro ⟨t, ht⟩
    by_cases hlt : t < γ.T
    · let O : Set (Ico (0 : ℝ) (γ.T + 1)) := {x | x.1 < γ.T}
      have hcontO : ContinuousOn γ'Fun O := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact (γ.isOpenEmbedding.continuous.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
            fun x : O ↦ ⟨x.1.2.1, x.2⟩)).congr fun ⟨⟨s, hs⟩, hsT⟩ ↦ by
              have hsT' : s < γ.T := hsT
              change γ.toFun ⟨s, hs.1, hsT'⟩ = γ'Fun ⟨s, hs⟩; dsimp only [γ'Fun]; rw [dif_pos hsT']
      exact hcontO.continuousAt ((isOpen_lt continuous_subtype_val continuous_const).mem_nhds hlt)
    · have hrt : r < t := hrT.trans_le (not_lt.mp hlt)
      let O : Set (Ico (0 : ℝ) (γ.T + 1)) := {x | r < x.1}
      have hcontO : ContinuousOn γ'Fun O := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact (continuous_subtype_val.comp (V.homeo.continuous.comp
          (((continuousOn_iff_continuous_domRestrict.mp hh_cont).comp
            ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
              fun x : O ↦ ⟨x.2, x.1.2.2⟩)).subtype_mk fun x ↦ hh_mem x.1.1 ⟨x.2, x.1.2.2⟩))).congr
          fun ⟨x, hx⟩ ↦ (hγ'_tail x hx).symm
      exact hcontO.continuousAt ((isOpen_lt continuous_const continuous_subtype_val).mem_nhds hrt)
  have hγ'_open : IsOpenMap γ'Fun := fun U hU ↦ by
    rw [isOpen_iff_forall_mem_open]; rintro _ ⟨⟨t, ht⟩, htU, rfl⟩
    by_cases hlt : t < γ.T
    · let U₁ : Set (Ico (0 : ℝ) γ.T) :=
        (fun x : Ico (0 : ℝ) γ.T ↦ (⟨x.1, x.2.1, x.2.2.trans (by linarith)⟩ : Ico (0 : ℝ) (γ.T + 1))) ⁻¹' U
      refine ⟨γ.toFun '' U₁, ?_, γ.isOpenEmbedding.isOpenMap U₁ (hU.preimage (continuous_subtype_val.subtype_mk _)),
        ⟨⟨t, ht.1, hlt⟩, htU, by dsimp only [γ'Fun]; rw [dif_pos hlt]⟩⟩
      rintro _ ⟨⟨s, hs⟩, hsU, rfl⟩
      exact ⟨⟨s, hs.1, hs.2.trans (by linarith)⟩, hsU, by dsimp only [γ'Fun]; rw [dif_pos hs.2]⟩
    · have hrt : r < t := hrT.trans_le (not_lt.mp hlt)
      obtain ⟨Uℝ, hUℝo, hUℝeq⟩ := isOpen_induced_iff.mp hU
      have htUℝ : t ∈ Uℝ := by change (⟨t, ht⟩ : Ico 0 (γ.T + 1)) ∈ Subtype.val ⁻¹' Uℝ; rwa [hUℝeq]
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hUℝo.inter isOpen_Ioo) t ⟨htUℝ, hrt, ht.2⟩
      let u := t - ε / 2; let v := t + ε / 2
      have huv_sub : Icc u v ⊆ Uℝ ∩ Ioo r (γ.T + 1) := fun s ⟨hs1, hs2⟩ ↦
        hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; dsimp only [u, v] at hs1 hs2; constructor <;> linarith)
      have huIoo : u ∈ Ioo r (γ.T + 1) := (huv_sub ⟨le_rfl, by dsimp only [u, v]; linarith⟩).2
      have hvIoo : v ∈ Ioo r (γ.T + 1) := (huv_sub ⟨by dsimp only [u, v]; linarith, le_rfl⟩).2
      refine ⟨(Subtype.val : V.carrier → W) '' (V.homeo '' {z : Ioo (-1 : ℝ) 1 | z.1 ∈ Ioo (h u) (h v)}),
        ?_, V.isOpen_carrier.isOpenEmbedding_subtypeVal.isOpenMap _
          (V.homeo.isOpenMap _ (isOpen_Ioo.preimage continuous_subtype_val)), ?_⟩
      · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc (by dsimp only [u, v]; linarith : u ≤ v)
          (hh_cont.mono fun x hx ↦ (huv_sub hx).2) ⟨hz.1.le, hz.2.le⟩
        have hsIco : s ∈ Ico 0 (γ.T + 1) := ⟨hr0.trans (huv_sub hs).2.1.le, (huv_sub hs).2.2⟩
        refine ⟨⟨s, hsIco⟩, by rw [← hUℝeq]; exact (huv_sub hs).1, ?_⟩
        rw [hγ'_tail ⟨s, hsIco⟩ (huv_sub hs).2.1]
        exact congrArg (fun z' : Ioo (-1 : ℝ) 1 ↦ (V.homeo z').1) (Subtype.ext hgs)
      · rw [hγ'_tail ⟨t, ht⟩ hrt]
        exact ⟨V.homeo ⟨h t, hh_mem t ⟨hrt, ht.2⟩⟩, ⟨⟨h t, hh_mem t ⟨hrt, ht.2⟩⟩,
          ⟨hh_mono huIoo ⟨hrt, ht.2⟩ (by dsimp only [u]; linarith),
           hh_mono ⟨hrt, ht.2⟩ hvIoo (by dsimp only [v]; linarith)⟩, rfl⟩, rfl⟩
  let γ' : HalfArc W p₀ :=
    { T := γ.T + 1, hT := by linarith [γ.hT], toFun := γ'Fun
      isOpenEmbedding := isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr ⟨hγ'_cont, hγ'_inj, hγ'_open⟩
      map_zero := by dsimp only [γ'Fun]; rw [dif_pos γ.hT]; exact γ.map_zero }
  refine ⟨γ', ?_, ?_⟩
  · rintro _ ⟨⟨t, ht⟩, rfl⟩
    exact ⟨⟨t, ht.1, ht.2.trans (by linarith)⟩, by change γ'Fun _ = _; dsimp only [γ'Fun]; rw [dif_pos ht.2]⟩
  · intro w hw
    obtain ⟨t, ht, hht⟩ := hh_surj (V.homeo.symm ⟨w, hw⟩).1 (V.homeo.symm ⟨w, hw⟩).2
    refine ⟨⟨t, hr0.trans ht.1.le, ht.2⟩, ?_⟩
    change γ'Fun ⟨t, hr0.trans ht.1.le, ht.2⟩ = w
    rw [hγ'_tail ⟨t, hr0.trans ht.1.le, ht.2⟩ ht.1,
      show (⟨h t, hh_mem t ht⟩ : Ioo (-1 : ℝ) 1) = V.homeo.symm ⟨w, hw⟩ from Subtype.ext hht,
      V.homeo.apply_symm_apply]

private lemma extend_halfArc_across_chart {W : Type*} [TopologicalSpace W] [T2Space W]
    {p₀ : W} (γ : HalfArc W p₀) (V : OpenIntervalChart W p₀)
    {r : ℝ} (hr0 : 0 ≤ r) (hrT : r < γ.T)
    (hS_eq : {t : ℝ | ∃ ht : t ∈ Ico 0 γ.T, γ.toFun ⟨t, ht⟩ ∈ V.carrier} = Ioo r γ.T)
    {tSeq : ℕ → ℝ} (htSeq_mem : ∀ n, tSeq n ∈ Ico 0 γ.T) (htSeq_tend : Tendsto tSeq atTop (𝓝[<] γ.T))
    {q : W} (hqV : q ∈ V.carrier)
    (hq_cl : ClusterPt q (Filter.map (fun n ↦ γ.toFun ⟨tSeq n, htSeq_mem n⟩) atTop)) :
    ∃ γ' : HalfArc W p₀, Set.range γ.toFun ⊆ Set.range γ'.toFun ∧ V.carrier ⊆ Set.range γ'.toFun := by
  have hIoo : ∀ t (ht : t ∈ Ioo r γ.T), γ.toFun ⟨t, hr0.trans ht.1.le, ht.2⟩ ∈ V.carrier := fun t ht ↦
    (hS_eq ▸ ht : t ∈ {t : ℝ | ∃ ht : t ∈ Ico 0 γ.T, γ.toFun ⟨t, ht⟩ ∈ V.carrier}).2
  have hrV : γ.toFun ⟨r, hr0, hrT⟩ ∉ V.carrier := fun h ↦
    lt_irrefl r (hS_eq ▸ ⟨⟨hr0, hrT⟩, h⟩ : r ∈ Ioo r γ.T).1
  let g0 : ℝ → ℝ := fun t ↦ open Classical in
    if ht : t ∈ Ioo r γ.T then (V.homeo.symm ⟨γ.toFun ⟨t, hr0.trans ht.1.le, ht.2⟩, hIoo t ht⟩).1 else 0
  have hg0_cont : ContinuousOn g0 (Ioo r γ.T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (V.homeo.symm.continuous.comp
      ((γ.isOpenEmbedding.continuous.comp (continuous_subtype_val.subtype_mk
        fun t : Ioo r γ.T ↦ ⟨hr0.trans t.2.1.le, t.2.2⟩)).subtype_mk fun t ↦ hIoo t.1 t.2))).congr
      fun ⟨t, ht⟩ ↦ by simp only [Set.domRestrict, Function.comp_apply, g0, dif_pos ht]
  have hg0_inj : InjOn g0 (Ioo r γ.T) := fun x hx y hy hxy ↦ by
    simp only [g0, dif_pos hx, dif_pos hy] at hxy
    have h1 := congrArg (fun u : Ioo (-1 : ℝ) 1 ↦ (V.homeo u).1) (Subtype.ext hxy)
    simp only [Homeomorph.apply_symm_apply] at h1
    exact congrArg Subtype.val (γ.isOpenEmbedding.injective h1)
  rcases strictMonoOn_or_strictAntiOn_Ioo hg0_cont hg0_inj with hmono | hanti
  · exact extend_halfArc_mono γ V hr0 hrT hS_eq hIoo hrV htSeq_mem htSeq_tend hqV hq_cl
      (fun t ht ↦ dif_pos ht) hg0_cont hmono
  · exact extend_halfArc_mono γ V.flip hr0 hrT hS_eq hIoo hrV htSeq_mem htSeq_tend hqV hq_cl
      (fun t ht ↦ by simp only [Pi.neg_apply, g0, dif_pos ht, OpenIntervalChart.flip]; rfl)
      hg0_cont.neg (fun x hx y hy hxy ↦ neg_lt_neg (hanti hx hy hxy))

/-- No compact Hausdorff space can be covered by a half-open arc `γ₀ : [0, T) ↪ W` starting at `p₀`
together with finitely many open interval charts `V_i ≃ₜ (-1, 1)` avoiding `p₀`. -/
theorem no_compact_t2_single_boundary {W : Type*} [TopologicalSpace W] [CompactSpace W]
    [T2Space W] {p₀ : W} (γ₀ : HalfArc W p₀) {m : ℕ} (V : Fin m → OpenIntervalChart W p₀)
    (hcov : Set.range γ₀.toFun ∪ ⋃ i : Fin m, (V i).carrier = univ) : False := by
  classical
  have hstep : ∀ (k : ℕ) (γ : HalfArc W p₀), Set.range γ₀.toFun ⊆ Set.range γ.toFun →
      (Finset.univ.filter fun i : Fin m ↦ ¬ (V i).carrier ⊆ Set.range γ.toFun).card ≤ k → False := by
    intro k; induction k with
    | zero =>
      intro γ hU₀ hk
      have hall : ∀ i : Fin m, (V i).carrier ⊆ Set.range γ.toFun := fun i ↦ by
        by_contra h
        have hpos : 0 < (Finset.univ.filter fun j : Fin m ↦ ¬ (V j).carrier ⊆ Set.range γ.toFun).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩; omega
      have hsurj : Set.range γ.toFun = univ := eq_univ_of_forall fun w ↦ by
        rcases (by rw [hcov]; exact mem_univ w : w ∈ Set.range γ₀.toFun ∪ ⋃ i : Fin m, (V i).carrier) with
          h0 | ⟨_, ⟨i, rfl⟩, hi⟩
        exacts [hU₀ h0, hall i hi]
      have hcompIco : IsCompact (Ico (0 : ℝ) γ.T) := by
        have h1 : IsCompact (univ : Set (Ico (0 : ℝ) γ.T)) := by
          rw [γ.isOpenEmbedding.isInducing.isCompact_iff, image_univ, hsurj]; exact isCompact_univ
        have h2 := h1.image continuous_subtype_val; rwa [image_univ, Subtype.range_coe] at h2
      exact not_le_of_gt γ.hT (isCompact_Ico_iff.mp hcompIco)
    | succ k ih =>
      intro γ hU₀ hk
      let tSeq : ℕ → ℝ := fun n ↦ γ.T * (1 - 1 / ((n : ℝ) + 2))
      have htSeq_mem : ∀ n, tSeq n ∈ Ico (0 : ℝ) γ.T := fun n ↦ by
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        have h2 : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hpos
        exact ⟨by nlinarith [γ.hT], by nlinarith [γ.hT]⟩
      have htSeq_tend : Tendsto tSeq atTop (𝓝[<] γ.T) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Filter.Eventually.of_forall fun n ↦ (htSeq_mem n).2)
        have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
            fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
        simpa [tSeq] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).const_mul γ.T
      obtain ⟨q, hq_cl⟩ := exists_clusterPt_of_compactSpace (Filter.map (fun n ↦ γ.toFun ⟨tSeq n, htSeq_mem n⟩) atTop)
      have hq_not_mem : q ∉ Set.range γ.toFun := by
        rintro ⟨⟨s, hs⟩, rfl⟩
        let s' := (s + γ.T) / 2
        have hOo : IsOpen (γ.toFun '' {x : Ico (0 : ℝ) γ.T | x.1 < s'}) :=
          γ.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_subtype_val continuous_const)
        have hfreq := frequently_of_clusterPt hq_cl (hOo.mem_nhds ⟨⟨s, hs⟩, by dsimp [s']; linarith [hs.2], rfl⟩)
        have hev : ∀ᶠ n in atTop, s' < tSeq n :=
          (tendsto_order.mp (htSeq_tend.mono_right nhdsWithin_le_nhds)).1 s' (by dsimp [s']; linarith [hs.2])
        obtain ⟨n, ⟨⟨x, _⟩, hxlt, hxeq⟩, hsn⟩ := (hfreq.and_eventually hev).exists
        have hxlt' : x < s' := hxlt
        have : x = tSeq n := congrArg Subtype.val (γ.isOpenEmbedding.injective hxeq); linarith
      obtain ⟨i, hqV⟩ : ∃ i : Fin m, q ∈ (V i).carrier := by
        rcases (by rw [hcov]; exact mem_univ q : q ∈ Set.range γ₀.toFun ∪ ⋃ i : Fin m, (V i).carrier) with
          h0 | ⟨_, ⟨i, rfl⟩, hi⟩
        exacts [False.elim (hq_not_mem (hU₀ h0)), ⟨i, hi⟩]
      have hi_not_sub : ¬ (V i).carrier ⊆ Set.range γ.toFun := fun hsub ↦ hq_not_mem (hsub hqV)
      let S : Set ℝ := {t | ∃ ht : t ∈ Ico 0 γ.T, γ.toFun ⟨t, ht⟩ ∈ (V i).carrier}
      have h0S : 0 ∉ S := fun ⟨_, h0⟩ ↦ (V i).not_mem_p₀ (by convert h0; exact γ.map_zero.symm)
      have hS_open : IsOpen S := by
        obtain ⟨Uℝ, hUℝo, hUℝeq⟩ := isOpen_induced_iff.mp ((V i).isOpen_carrier.preimage γ.isOpenEmbedding.continuous)
        have hSeq : S = Ioo 0 γ.T ∩ Uℝ := by
          ext t; constructor
          · rintro ⟨ht, htV⟩
            exact ⟨⟨lt_of_le_of_ne ht.1 (Ne.symm fun h0 ↦ h0S (h0 ▸ ⟨ht, htV⟩)), ht.2⟩,
              show (⟨t, ht⟩ : Ico 0 γ.T) ∈ Subtype.val ⁻¹' Uℝ by rw [hUℝeq]; exact htV⟩
          · rintro ⟨⟨ht0, htT⟩, htU⟩
            exact ⟨⟨ht0.le, htT⟩, by
              have h : (⟨t, ⟨ht0.le, htT⟩⟩ : Ico 0 γ.T) ∈ Subtype.val ⁻¹' Uℝ := htU; rwa [hUℝeq] at h⟩
        rw [hSeq]; exact isOpen_Ioo.inter hUℝo
      have hno_right_exit : ∀ t₁ ∈ S, ∀ t₂ ∈ Ico t₁ γ.T, t₂ ∈ S := fun t₁ ⟨ht₁Ico, ht₁V⟩ t₂ ⟨h12, h2T⟩ ↦ by
        by_contra ht₂
        have hbddR : BddBelow (Icc t₁ t₂ ∩ Sᶜ) := ⟨t₁, fun _ hx ↦ hx.1.1⟩
        have hbddL : BddAbove (Icc 0 t₁ ∩ Sᶜ) := ⟨t₁, fun _ hx ↦ hx.1.2⟩
        let b := sInf (Icc t₁ t₂ ∩ Sᶜ)
        have hb_mem : b ∈ Icc t₁ t₂ ∩ Sᶜ := (isClosed_Icc.inter hS_open.isClosed_compl).csInf_mem ⟨t₂, ⟨h12, le_rfl⟩, ht₂⟩ hbddR
        have ht₁b : t₁ < b := lt_of_le_of_ne hb_mem.1.1 (fun heq ↦ hb_mem.2 (heq ▸ ⟨ht₁Ico, ht₁V⟩))
        let a := sSup (Icc 0 t₁ ∩ Sᶜ)
        have ha_mem : a ∈ Icc 0 t₁ ∩ Sᶜ := (isClosed_Icc.inter hS_open.isClosed_compl).csSup_mem ⟨0, ⟨le_rfl, ht₁Ico.1⟩, h0S⟩ hbddL
        have hat₁ : a < t₁ := lt_of_le_of_ne ha_mem.1.2 (fun heq ↦ ha_mem.2 (heq ▸ ⟨ht₁Ico, ht₁V⟩))
        have hIoo_sub : ∀ t ∈ Ioo a b, t ∈ S := fun t ⟨hat, htb⟩ ↦ by
          by_contra htS; rcases le_total t t₁ with hle | hge
          · exact not_lt_of_ge (le_csSup hbddL ⟨⟨ha_mem.1.1.trans hat.le, hle⟩, htS⟩) hat
          · exact not_lt_of_ge (csInf_le hbddR ⟨⟨hge, htb.le.trans hb_mem.1.2⟩, htS⟩) htb
        exact hi_not_sub (chart_subset_range_of_bounded_component γ (V i) ha_mem.1.1 (hat₁.trans ht₁b)
          (hb_mem.1.2.trans_lt h2T)
          (fun h ↦ ha_mem.2 ⟨⟨ha_mem.1.1, (hat₁.trans ht₁b).trans (hb_mem.1.2.trans_lt h2T)⟩, h⟩)
          (fun h ↦ hb_mem.2 ⟨⟨ha_mem.1.1.trans (hat₁.trans ht₁b).le, hb_mem.1.2.trans_lt h2T⟩, h⟩)
          (fun t ht ↦ (hIoo_sub t ht).2))
      obtain ⟨n₀, hn₀⟩ := (frequently_of_clusterPt hq_cl ((V i).isOpen_carrier.mem_nhds hqV)).exists
      let t₁ := tSeq n₀; have ht₁Ico : t₁ ∈ Ico 0 γ.T := htSeq_mem n₀; have ht₁ : t₁ ∈ S := ⟨ht₁Ico, hn₀⟩
      have hbddL : BddAbove (Icc 0 t₁ ∩ Sᶜ) := ⟨t₁, fun _ hx ↦ hx.1.2⟩
      let r := sSup (Icc 0 t₁ ∩ Sᶜ)
      have hr_mem : r ∈ Icc 0 t₁ ∩ Sᶜ := (isClosed_Icc.inter hS_open.isClosed_compl).csSup_mem ⟨0, ⟨le_rfl, ht₁Ico.1⟩, h0S⟩ hbddL
      have hrt₁ : r < t₁ := lt_of_le_of_ne hr_mem.1.2 (fun heq ↦ hr_mem.2 (heq ▸ ht₁))
      have hS_eq : S = Ioo r γ.T := by
        ext t; constructor
        · intro ht; refine ⟨?_, ht.1.2⟩
          by_contra hle; push Not at hle
          rcases eq_or_lt_of_le hle with rfl | hlt
          exacts [hr_mem.2 ht, hr_mem.2 (hno_right_exit t ht r ⟨hlt.le, hrt₁.trans ht₁Ico.2⟩)]
        · rintro ⟨hrt, htT⟩; rcases le_total t t₁ with hle | hge
          · by_contra htS; exact not_lt_of_ge (le_csSup hbddL ⟨⟨hr_mem.1.1.trans hrt.le, hle⟩, htS⟩) hrt
          · exact hno_right_exit t₁ ht₁ t ⟨hge, htT⟩
      obtain ⟨γ', hsub, hVi⟩ := extend_halfArc_across_chart γ (V i) hr_mem.1.1 (hrt₁.trans ht₁Ico.2)
        hS_eq htSeq_mem htSeq_tend hqV hq_cl
      have hssub : (Finset.univ.filter fun j : Fin m ↦ ¬ (V j).carrier ⊆ Set.range γ'.toFun) ⊂
          (Finset.univ.filter fun j : Fin m ↦ ¬ (V j).carrier ⊆ Set.range γ.toFun) := by
        rw [Finset.ssubset_iff_of_subset fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact fun h ↦ hj (h.trans hsub)]
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_not_sub⟩, fun h ↦ (Finset.mem_filter.mp h).2 hVi⟩
      exact ih γ' (hU₀.trans hsub) (Nat.le_of_lt_succ ((Finset.card_lt_card hssub).trans_le hk))
  exact hstep m γ₀ Subset.rfl (by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin m)) _)

end SymmetryPhysics.Topology.GeometricBordism
